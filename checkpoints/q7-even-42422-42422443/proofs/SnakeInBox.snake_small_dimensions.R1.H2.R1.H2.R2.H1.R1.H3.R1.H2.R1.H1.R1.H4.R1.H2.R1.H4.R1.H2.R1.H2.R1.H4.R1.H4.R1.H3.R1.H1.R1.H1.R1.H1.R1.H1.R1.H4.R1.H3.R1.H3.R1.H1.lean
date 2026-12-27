import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1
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
private def s39145 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3227925) (lf 8707709967489032486944) (lf 155655)) (node (lf 15369314437) (lf 16644964472) (lf 15369314437) (lf 15369314437)) (node (lf 35737953509409) (lf 12013699092) (lf 35737953509409) (lf 35737953509409)) (node (lf 132506789404873) (lf 7305793433487435923464) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11745353871) (lf 3342663) (lf 8781713125362212110384) (lf 11745353871)) (node (lf 59927477755949) (lf 9150611967044938924060) (lf 59927477755949) (lf 59927477755949)) (node (lf 1044949476249731208) (lf 11811577904) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507191877809) (lf 87970459942926) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715094446217) (lf 3219847) (lf 9445669823322025230406) (lf 101715094446217)) (node (lf 33538930286613) (lf 9297996778346138517550) (lf 33538930286613) (lf 33538930286613)) (node (lf 8255152219) (lf 1044943972181000243) (lf 8255152219) (lf 8255152219)) (node (lf 2089207) (lf 7305604288900155785236) (lf 2089207) (lf 2089207))) (node (node (lf 86441664369572614550765582) (lf 126455380754476) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 35738222026805) (lf 135805256138803) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890896033) (lf 1112519965414375528) (lf 123709890896033) (lf 123709890896033)) (node (lf 9445881518900173848766) (lf 8781695095570539806740) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 13221568645) (lf 3490079) (lf 8707800039481580060704) (lf 13221568645)) (node (lf 11342766215) (lf 900812294920142876) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728417) (lf 846775146571595802) (lf 141300197728417) (lf 141300197728417)) (node (lf 9150666052579047833768) (lf 8781587002582412951560) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 46731190542357) (lf 3490133) (lf 129754989428796) (lf 46731190542357)) (node (lf 7449600047) (lf 1080990365010149406) (lf 7449600047) (lf 7449600047)) (node (lf 1712209) (lf 1112496872717058108) (lf 1712209) (lf 1712209)) (node (lf 9445818463007429755056) (lf 8117414147233648443406) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10404369013426501148690) (lf 123155503644696) (lf 9445777909713082318918) (lf 10404369013426501148690)) (node (lf 1564857) (lf 1035937877941076026) (lf 1564857) (lf 1564857)) (node (lf 68725987057693) (lf 1112511167710609488) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 7231916391796985692180) (lf 8389615707) (lf 8389615707))) (node (node (lf 7010483411371519295630) (lf 105565196386356) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 95509714830349899919687724) (lf 12013600776) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1876069) (lf 7674485120582419595272) (lf 1876069) (lf 1876069)) (node (lf 141304359002361) (lf 8707655920994969059354) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11208351879) (lf 3211569) (lf 8707709976285125509168) (lf 11208351879)) (node (lf 11342766217) (lf 6862972507520915324956) (lf 11342766217) (lf 11342766217)) (node (lf 1459221260487139394) (lf 846764694902824992) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 13429788191944845590572) (lf 8781695088973470040072) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822122132367603810436) (lf 3457381) (lf 8781541999571487998020) (lf 7822122132367603810436)) (node (lf 26941189365801) (lf 9298167911833444024360) (lf 26941189365801) (lf 26941189365801)) (node (lf 14430150867) (lf 1062952873400696883) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 8560181040999756775438) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521685) (lf 138548935098396) (lf 9445732879214366670928) (lf 51129505521685)) (node (lf 3825639449) (lf 1135030264822464608) (lf 3825639449) (lf 3825639449)) (node (lf 1826911) (lf 16577708126) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419772) (lf 107762072190996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87046201075363972919820312) (lf 13423345728) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 7084401006900703232156) (lf 846775145766289422) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16443580645) (lf 8781316786604770230280) (lf 16443580645) (lf 16443580645)) (node (lf 9482770506747171700960) (lf 9445615755937240875034) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 900803497552822404) (lf 3309885) (lf 8117504237917893689392) (lf 900803497552822404)) (node (lf 3154485283) (lf 1035937875927810076) (lf 3154485283) (lf 3154485283)) (node (lf 1035945575462789254) (lf 1044923081459916832) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1648386740300103782) (lf 8707529813608332689422) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 14429708439) (lf 3309935) (lf 8560280149878373056580) (lf 14429708439)) (node (lf 864788446912544936) (lf 1026930677746794540) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 134705007206549) (lf 1112518863486812228) (lf 134705007206549) (lf 134705007206549)) (node (lf 16980582645) (lf 8560280120191559106574) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506840682645) (lf 94569274638376) (lf 130857453863016) (lf 121506840682645)) (node (lf 9150449853405299277976) (lf 9298276029010826690656) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332690051105) (lf 1112511168515915868) (lf 53332690051105) (lf 53332690051105)) (node (lf 9445872513900345131228) (lf 8707800032884510294036) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1008911880453079192) (lf 16107864148) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12953575611) (lf 1071955127135223822) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 8560009900915381501960) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227913) (lf 130852219371546) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548883) (lf 3473689) (lf 8117450185926272122912) (lf 548883)) (node (lf 810742502202294404) (lf 139654620758136) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 96718788228421268288176160) (lf 1062930883168067604) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 128108608430249) (lf 8560172030501967134728) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 82814444134824463330082835) (lf 3260747) (lf 8560172059089269456956) (lf 82814444134824463330082835)) (node (lf 15906250925) (lf 9298194926834138529820) (lf 15906250925) (lf 15906250925)) (node (lf 181426532859970) (lf 990888681219186736) (lf 181426532859970) (lf 181426532859970)) (node (lf 141303419347153) (lf 9445453619753585475598) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 828750302635278484) (lf 3441021) (lf 129755660517446) (lf 828750302635278484)) (node (lf 12685090997) (lf 9298023799943902789678) (lf 12685090997) (lf 12685090997)) (node (lf 6376087579) (lf 1153030364848504883) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515496) (lf 8559982885914686996500) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 122606352326811) (lf 139649520484396) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064504349) (lf 720650710592782344) (lf 33539064504349) (lf 33539064504349)) (node (lf 1013431976714698912) (lf 1071986465699643500) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 70927023841377) (lf 6936696432321592819738) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 1105927) (lf 3375401) (lf 127554087092256) (lf 1105927)) (node (lf 11745419399) (lf 9371702679952213475356) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 10335182874) (lf 141300197630113) (lf 141300197630113)) (node (lf 893035) (lf 127552476479496) (lf 893035) (lf 893035))) (node (node (lf 10182981046451145187346) (lf 3359067) (lf 8707854098070271393852) (lf 10182981046451145187346)) (node (lf 97318524477583) (lf 9150368779262130241576) (lf 97318524477583) (lf 97318524477583)) (node (lf 22549364817) (lf 12616958003) (lf 22549364817) (lf 22549364817)) (node (lf 111830139851395718072385586) (lf 7305793436785970806798) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102265185861787) (lf 92369446043676) (lf 127557308317776) (lf 102265185861787)) (node (lf 1564851) (lf 9298194943326812946490) (lf 1564851) (lf 1564851)) (node (lf 12839492374438441861148) (lf 1112516665268830288) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 8117360107336654782484) (lf 17114833147) (lf 17114833147))) (node (node (lf 8191210140627843072142) (lf 16107601972) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557187765) (lf 999873892053663752) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930430971973) (lf 8559928836122088685576) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358904033) (lf 8117414153830718210074) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 8117450194722365145136) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 1080962877084827676) (lf 128104447402121) (lf 128104447402121)) (node (lf 125357748953220) (lf 891800691847618592) (lf 125357748953220) (lf 125357748953220)) (node (lf 139104396091565) (lf 9445804897225986129928) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7822230220957885309060) (lf 3457383) (lf 8191291225207982391364) (lf 7822230220957885309060)) (node (lf 1369121227842879528) (lf 9298275998224501112872) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1744981) (lf 1071960077420576828) (lf 1744981) (lf 1744981)) (node (lf 9224480056518695862450) (lf 8117504219226196017166) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4093878293) (lf 95668115193886) (lf 8781713142954398154832) (lf 4093878293)) (node (lf 3825541145) (lf 1117018065336205412) (lf 3825541145) (lf 3825541145)) (node (lf 53332690001951) (lf 16577790056) (lf 53332690001951) (lf 53332690001951)) (node (lf 139105067180253) (lf 8707745989688981749780) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 106113677910173) (lf 136352327729216) (lf 106113677910173) (lf 106113677910173)) (node (lf 9298010295745849426076) (lf 936847138313863182) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 15906676933) (lf 7674539163777948139528) (lf 15906676933) (lf 15906676933)) (node (lf 9482761497348356702400) (lf 9445624763136495632410) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 900812294652502148) (lf 3522881) (lf 8781587024572645507120) (lf 900812294652502148)) (node (lf 1342130966160048162) (lf 1080980469271134236) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 128107132035271) (lf 1062937480237834272) (lf 128107132035271) (lf 128107132035271)) (node (lf 17114734831) (lf 7231817309306648477710) (lf 17114734831) (lf 17114734831))) (node (node (lf 18143619768341) (lf 3473779) (lf 8707863109667572662340) (lf 18143619768341)) (node (lf 1080969475564880040) (lf 1144024268058640428) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1098999269653364884) (lf 1112519962998456388) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 8560289127390813863950) (lf 16980549861) (lf 16980549861))) (node (node (lf 990879889489084564) (lf 125355600674856) (lf 140753461313646) (lf 990879889489084564)) (node (lf 67624059232283) (lf 1117024664285020260) (lf 67624059232283) (lf 67624059232283)) (node (lf 70925010313297) (lf 1153042459476590643) (lf 70925010313297) (lf 70925010313297)) (node (lf 9335178535360133824700) (lf 122055723565076) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 811043) (lf 125359358771296) (lf 811043) (lf 811043)) (node (lf 12819325103) (lf 720657307662549012) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394278) (lf 7674638242969750470664) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244301) (lf 8707854079378573721626) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204357) (lf 3195163) (lf 8781532972581023940640) (lf 1204357)) (node (lf 1026919682631024772) (lf 7895918118056491204636) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 141300197744829) (lf 1071955127537877012) (lf 141300197744829) (lf 141300197744829)) (node (lf 136904835899593) (lf 108860778528776) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403111059) (lf 3211601) (lf 8117459208518689669180) (lf 10403111059)) (node (lf 1433647) (lf 9298275991627431346204) (lf 1433647) (lf 1433647)) (node (lf 1712271) (lf 1044933531652653104) (lf 1712271) (lf 1712271)) (node (lf 141303419314353) (lf 96766553096206) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1269787) (lf 3408255) (lf 8560280150977884684358) (lf 1269787)) (node (lf 16443220149) (lf 9150620984139798331438) (lf 16443220149) (lf 16443220149)) (node (lf 1810525) (lf 13960110160) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 6493974571253223391252) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 122608365609119) (lf 13423198254) (lf 122608365609119) (lf 122608365609119)) (node (lf 68723570860061) (lf 1112485874110955528) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214430625952) (lf 1153057310265835630) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 70927023611969) (lf 8560009910810986151962) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1543626759) (lf 3506473) (lf 8560280130087163756576) (lf 1543626759)) (node (lf 1384489) (lf 7822194192156302082076) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595480224) (lf 1112510064575086618) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 876643) (lf 8191345235418162102280) (lf 876643) (lf 876643))) (node (node (lf 117108257235091) (lf 3277149) (lf 8781695117560772362300) (lf 117108257235091)) (node (lf 131403519221903) (lf 7822257249148155150376) (lf 131403519221903) (lf 131403519221903)) (node (lf 16175079633) (lf 990895278289027123) (lf 16175079633) (lf 16175079633)) (node (lf 2007251) (lf 8560172033800502018062) (lf 2007251) (lf 2007251))) (node (node (lf 2214830107) (lf 13423050780) (lf 8191345275000580702288) (lf 2214830107)) (node (lf 1564823) (lf 9150593972437638709312) (lf 1564823) (lf 1564823)) (node (lf 123709890928797) (lf 1112518864292118608) (lf 123709890928797) (lf 123709890928797)) (node (lf 2072701) (lf 7305757411287486660628) (lf 2072701) (lf 2072701))) (node (node (lf 53328528793629) (lf 13423296570) (lf 53328528793629) (lf 53328528793629)) (node (lf 139100906021045) (lf 1112518859460280328) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474425541) (lf 6936642379230459625480) (lf 128108474425541) (lf 128108474425541)) (node (lf 141304224751809) (lf 7305793443383040573466) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 145138219417609) (lf 3359031) (lf 7674737344151785357360) (lf 145138219417609)) (node (lf 12416524425) (lf 8412553052910864777244) (lf 12416524425) (lf 12416524425)) (node (lf 1468229559387742274) (lf 936847139521822752) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 131957302001836) (lf 6936642382528994508814) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 5838725143) (lf 3244397) (lf 9445669822222513602628) (lf 5838725143)) (node (lf 132503030849709) (lf 8486285994806401679404) (lf 132503030849709) (lf 132503030849709)) (node (lf 51132995510293) (lf 936856486645727300) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121131093) (lf 8781587005880947834894) (lf 8121131093) (lf 8121131093))) (node (node (lf 85837127663781805736280084) (lf 116558836432926) (lf 129757136912476) (lf 85837127663781805736280084)) (node (lf 12416622745) (lf 138554572865660) (lf 12416622745) (lf 12416622745)) (node (lf 69825364451359) (lf 16577822828) (lf 69825364451359) (lf 69825364451359)) (node (lf 141304224719069) (lf 108861583835156) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 106113677893785) (lf 15034024032) (lf 106113677893785) (lf 106113677893785)) (node (lf 4362592303) (lf 9530433550) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 8707556831907562078216) (lf 61029942616135) (lf 61029942616135)) (node (lf 3252619) (lf 8560226083593100328986) (lf 3252619) (lf 3252619)))) (node (node (node (lf 17985536028) (lf 3227973) (lf 129754184122416) (lf 17985536028)) (node (lf 1417261) (lf 9371909845535072895004) (lf 1417261) (lf 1417261)) (node (lf 114912455598217) (lf 1071944679626792992) (lf 114912455598217) (lf 114912455598217)) (node (lf 1144046262788341934) (lf 8117261024846317568014) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 31338296188949) (lf 3375481) (lf 8781713136357328388164) (lf 31338296188949)) (node (lf 483379) (lf 9371954890327439704108) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 936857582130823238) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 8781695092272004923406) (lf 16443547829) (lf 16443547829))) (node (node (lf 18144022454287) (lf 95669054717996) (lf 9445777921807710224476) (lf 18144022454287)) (node (lf 105016045559963) (lf 1144050660901109880) (lf 105016045559963) (lf 105016045559963)) (node (lf 12987084341976450695200) (lf 1071978769118249054) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 115457138711704186634747966) (lf 140747421515796) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 12148088995) (lf 138553498501216) (lf 12148088995) (lf 12148088995)) (node (lf 17114325167) (lf 882786895388893204) (lf 17114325167) (lf 17114325167)) (node (lf 1908841) (lf 7231970428395444469768) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 7674638256163890004000) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1335443) (lf 3326235) (lf 114359947362336) (lf 1335443)) (node (lf 6912548903) (lf 9297870667660967264284) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 806232304564568090) (lf 106115557171377) (lf 106115557171377)) (node (lf 9150666052579048063176) (lf 114358336749576) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220629) (lf 3342673) (lf 114361826410556) (lf 1220629)) (node (lf 61026184060967) (lf 7895981169550786134046) (lf 61026184060967) (lf 61026184060967)) (node (lf 1958111) (lf 1071955129416925232) (lf 1958111) (lf 1958111)) (node (lf 9445818464107210014896) (lf 8781442890692871716878) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10404224882845128286226) (lf 1638467) (lf 8560289158177139441734) (lf 10404224882845128286226)) (node (lf 516147) (lf 9298276001523035996206) (lf 516147) (lf 516147)) (node (lf 68725718605909) (lf 990906275217506384) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153058410315284664) (lf 8117288049742616723476) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 122606218076303) (lf 136351119769646) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221912093) (lf 936823494652878856) (lf 35738221912093) (lf 35738221912093)) (node (lf 15504023779) (lf 6493893499862860808200) (lf 15504023779) (lf 15504023779)) (node (lf 14167680482238421467232) (lf 7674638252865355120666) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 10134560903) (lf 3244331) (lf 9445732852826087604256) (lf 10134560903)) (node (lf 10920940896786848227366) (lf 1080958479038251036) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 581699) (lf 1071955127940530202) (lf 581699) (lf 581699)) (node (lf 68726792429613) (lf 9445723832432693313544) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 99516071190661) (lf 3490145) (lf 8117459212916736180292) (lf 99516071190661)) (node (lf 1071961176731410574) (lf 1026930677478359080) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 6107603027) (lf 1044938474622779443) (lf 6107603027) (lf 6107603027)) (node (lf 2023635) (lf 7674737325460087685134) (lf 2023635) (lf 2023635))) (node (node (lf 4093878299) (lf 125354795368476) (lf 9445723872015111913552) (lf 4093878299)) (node (lf 2023575) (lf 1117024661869101120) (lf 2023575) (lf 2023575)) (node (lf 123160135106716) (lf 14764703795) (lf 123160135106716) (lf 123160135106716)) (node (lf 70926889361469) (lf 8707709960891962720276) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 53328528777241) (lf 16107651130) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115557138589) (lf 1112470481350590478) (lf 106115557138589) (lf 106115557138589)) (node (lf 15369789637) (lf 8117233999950018412552) (lf 15369789637) (lf 15369789637)) (node (lf 141303956250849) (lf 8191237158922709663770) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 92919001325701) (lf 3359035) (lf 8560181059691454447664) (lf 92919001325701)) (node (lf 128105521225897) (lf 1080969474154692636) (lf 128105521225897) (lf 128105521225897)) (node (lf 13490512007) (lf 16577200160) (lf 13490512007) (lf 13490512007)) (node (lf 1957999) (lf 81373390077966) (lf 1957999) (lf 1957999))) (node (node (lf 14429659287) (lf 3162479) (lf 129755526299716) (lf 14429659287)) (node (lf 106114751766697) (lf 8265006130714777223212) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510330785941) (lf 13154312260) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566517) (lf 127552879132686) (lf 8389566517) (lf 8389566517))) (node (node (lf 103914386186389) (lf 16107421726) (lf 129757271130206) (lf 103914386186389)) (node (lf 16711688377) (lf 9371981940512506298464) (lf 16711688377) (lf 16711688377)) (node (lf 1144037465621446814) (lf 16577839214) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 139104664527069) (lf 114359142055956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 864779649745649816) (lf 16644636792) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 8523341883) (lf 1112516660839645198) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563847118798886) (lf 7674566185375712411656) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3547567) (lf 120956614574106) (lf 3547567) (lf 3547567)))) (node (node (node (lf 148437156880390) (lf 3162439) (lf 8707854091473201627184) (lf 148437156880390)) (node (lf 499757) (lf 9298167905236374257692) (lf 499757) (lf 499757)) (node (lf 936859236700815496) (lf 891811144321777712) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 132507192107185) (lf 8781343811501069385742) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 3473785) (lf 8191291226307494019142) (lf 84122774184073)) (node (lf 1532083) (lf 9150395804158429397038) (lf 1532083) (lf 1532083)) (node (lf 1108007568553853078) (lf 990900775847247923) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1040503) (lf 5903651739295679725588) (lf 1040503) (lf 1040503))) (node (node (lf 52229017165839) (lf 13423181868) (lf 9445804944504986124382) (lf 52229017165839)) (node (lf 1126004373065261234) (lf 98416223772692) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123710025212065) (lf 1062977067421630568) (lf 123710025212065) (lf 123710025212065)) (node (lf 141304358887615) (lf 8781641052375011262484) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12148121769) (lf 136354743648356) (lf 12148121769) (lf 12148121769)) (node (lf 35738222010401) (lf 936830091722645524) (lf 35738222010401) (lf 35738222010401)) (node (lf 66527500738601) (lf 8191201120230085984264) (lf 66527500738601) (lf 66527500738601)) (node (lf 3326223) (lf 7231970441589584003104) (lf 3326223) (lf 3326223)))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 8781496943784004911136) (lf 286727)) (node (lf 12148121733) (lf 16913399932) (lf 12148121733) (lf 12148121733)) (node (lf 70922862469153) (lf 990873288056397844) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789404841) (lf 7674728314962298044424) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 95668115988614) (lf 3162443) (lf 7305793462074738245692) (lf 95668115988614)) (node (lf 7315267629) (lf 9298185919634883772444) (lf 7315267629) (lf 7315267629)) (node (lf 745539) (lf 12013928496) (lf 745539) (lf 745539)) (node (lf 141303419347177) (lf 8117288046444081840142) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715631349897) (lf 3375485) (lf 120959567364166) (lf 101715631349897)) (node (lf 11363716799950966136882) (lf 8265006131814288850990) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869851) (lf 1044943977214443590) (lf 6241869851) (lf 6241869851)) (node (lf 2023655) (lf 7674539170375017906196) (lf 2023655) (lf 2023655))) (node (node (lf 88521357615255) (lf 16107536428) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738222026797) (lf 135805658841139) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 1153049056546455603) (lf 141302345474209) (lf 141302345474209)) (node (lf 9408965512754617893054) (lf 9445777882225291624468) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1220741) (lf 3178785) (lf 9445669802431304302624) (lf 1220741)) (node (lf 15503532199) (lf 8412471988117571960860) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 1112492472388780058) (lf 106115288670369) (lf 106115288670369)) (node (lf 9150666052578913616040) (lf 9445669789237164769288) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 46732801155093) (lf 3359063) (lf 130854501072956) (lf 46732801155093)) (node (lf 7449468943) (lf 900814494748737576) (lf 7449468943) (lf 7449468943)) (node (lf 22549364817) (lf 891816085010481203) (lf 22549364817) (lf 22549364817)) (node (lf 958515) (lf 8560136005003482988558) (lf 958515) (lf 958515))) (node (node (lf 102815008792731) (lf 16107372568) (lf 9445804931310846591046) (lf 102815008792731)) (node (lf 1515687) (lf 8412670162993851039802) (lf 1515687) (lf 1515687)) (node (lf 68725718556701) (lf 1044949469739221043) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615675) (lf 7305703368091958116372) (lf 8389615675) (lf 8389615675))) (node (node (lf 8191075032088930599054) (lf 13423247412) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 95509714830349899919622172) (lf 9127780360) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 57731139264581) (lf 78074452492296) (lf 57731139264581) (lf 57731139264581)) (node (lf 141304359002305) (lf 7231970438291049119770) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13355835527) (lf 3309873) (lf 7305793455477668479024) (lf 13355835527)) (node (lf 15637749927) (lf 7084333436405832597532) (lf 15637749927) (lf 15637749927)) (node (lf 125908377215173) (lf 846775146974248992) (lf 125908377215173) (lf 125908377215173)) (node (lf 1639378441399468076) (lf 9445777875628221857800) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7822230220957885309074) (lf 3539301) (lf 9445624786226239815748) (lf 7822230220957885309074)) (node (lf 35737416622125) (lf 1080989266169593896) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1062952874139287612) (lf 14295916691) (lf 14295916691)) (node (lf 1859795) (lf 8781541969884674048014) (lf 1859795) (lf 1859795))) (node (node (lf 4093911069) (lf 139648446742556) (lf 8707908152260916215888) (lf 4093911069)) (node (lf 8120639541) (lf 1144037464077221984) (lf 8120639541) (lf 8120639541)) (node (lf 53332690034775) (lf 15570108467) (lf 53332690034775) (lf 53332690034775)) (node (lf 114852675792889672658288700) (lf 8117450179329202356244) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10625756967207516225564) (lf 123158187999296) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 9298023808194401697964) (lf 1112492471583473678) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15638241477) (lf 9445399573259522048008) (lf 15638241477) (lf 15638241477)) (node (lf 9482770506747171700928) (lf 7674737332057157451802) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 900812293645844612) (lf 3350935) (lf 8191291214212866113584) (lf 900812293645844612)) (node (lf 3959808045) (lf 1117002669220626460) (lf 3959808045) (lf 3959808045)) (node (lf 114912455614661) (lf 1044933530578911264) (lf 114912455614661) (lf 114912455614661)) (node (lf 1648378493627318318) (lf 8781316789903305113614) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14429642887) (lf 3482023) (lf 8707854102468317904964) (lf 14429642887)) (node (lf 8855301943827497320616) (lf 1035937877001551916) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 134704470204565) (lf 1071964470836232243) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712114405) (lf 8707854072781503954958) (lf 16712114405) (lf 16712114405))) (node (node (lf 121508719763613) (lf 95668786282536) (lf 140753058660456) (lf 121508719763613)) (node (lf 1531963) (lf 9372063005305799114848) (lf 1531963) (lf 1531963)) (node (lf 70925010329681) (lf 1112516666074136668) (lf 70925010329681) (lf 70925010329681)) (node (lf 9445872513900345131196) (lf 8781587009179482718228) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1008911880453062808) (lf 138552693194836) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 12953575599) (lf 1112519959374577678) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 8707583853505326350344) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326217) (lf 140747824168986) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 548899) (lf 3490073) (lf 8191237162221244547104) (lf 548899)) (node (lf 1026919682631073954) (lf 139654889193596) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 96718788228421268019740704) (lf 1062947928283119636) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136905372803301) (lf 8707745983091911983112) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 10134659219) (lf 3293515) (lf 8707746011679214305340) (lf 10134659219)) (node (lf 130304812916909) (lf 1117024659453181980) (lf 130304812916909) (lf 130304812916909)) (node (lf 1712327) (lf 990888683031461936) (lf 1712327) (lf 1712327)) (node (lf 141303419347121) (lf 7231916388498450808846) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 828746454143238280) (lf 3539325) (lf 130855172161606) (lf 828746454143238280)) (node (lf 103916265447573) (lf 1026930677881012270) (lf 103916265447573) (lf 103916265447573)) (node (lf 6107586587) (lf 1153030368271532102) (lf 6107586587) (lf 6107586587)) (node (lf 113643749955258445950943288) (lf 8707556838504631844884) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88521357582479) (lf 98967723868206) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860085) (lf 806232303356608520) (lf 68723570860085) (lf 68723570860085)) (node (lf 1153045214564941984) (lf 1112519965682810988) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 70927023841345) (lf 7674566195271317061658) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 1006706695) (lf 3408169) (lf 129753110380576) (lf 1006706695)) (node (lf 15503581351) (lf 6420241642551826022428) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 12013748250) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449960547) (lf 129751499767816) (lf 7449960547) (lf 7449960547))) (node (node (lf 10182981059645553156114) (lf 3178845) (lf 8781641074365243818044) (lf 10182981059645553156114)) (node (lf 131403519221927) (lf 9297942731852075089960) (lf 131403519221927) (lf 131403519221927)) (node (lf 22549364817) (lf 12617932860) (lf 22549364817) (lf 22549364817)) (node (lf 2023669) (lf 7674728318260832927758) (lf 2023669) (lf 2023669))) (node (node (lf 102265051635858) (lf 94568469331996) (lf 129756331606096) (lf 102265051635858)) (node (lf 1466535) (lf 131954818678848) (lf 1466535) (lf 1466535)) (node (lf 12839492372788973043740) (lf 1062963868517138483) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980598971) (lf 8707655917696434176020) (lf 16980598971) (lf 16980598971))) (node (node (lf 8191210140077751713934) (lf 138550545711156) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472891) (lf 1044933528968298504) (lf 139101174472891) (lf 139101174472891)) (node (lf 64328745918533) (lf 8707502788712033533960) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358904001) (lf 8560136011600552755226) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1122313) (lf 3473717) (lf 8191237171017337569328) (lf 1122313)) (node (lf 12416589993) (lf 900822190524940316) (lf 12416589993) (lf 12416589993)) (node (lf 1026937276696404100) (lf 891811143248035872) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 139104127590573) (lf 5682263785514463297550) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1677910035) (lf 3309929) (lf 8560226106682844512324) (lf 1677910035)) (node (lf 1369129474381430828) (lf 9372080988917983051816) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 51132995625029) (lf 1112519962461585468) (lf 51132995625029) (lf 51132995625029)) (node (lf 2007157) (lf 8191291195521168441358) (lf 2007157) (lf 2007157))) (node (node (lf 6241361941) (lf 98966650126366) (lf 9445804936808404729936) (lf 6241361941)) (node (lf 8120639529) (lf 131956832010342) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701855) (lf 15838576691) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180221) (lf 8781532965983954173972) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 106113677910169) (lf 138551351017536) (lf 106113677910169) (lf 106113677910169)) (node (lf 9298023808193998979228) (lf 1112503466699915278) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443547845) (lf 84671522357256) (lf 16443547845) (lf 16443547845)) (node (lf 3162371) (lf 114359544709146) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2195484) (lf 3547567) (lf 120958090969136) (lf 2195484)) (node (lf 1342130966965370924) (lf 9150539909450900865052) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 114912455614601) (lf 1062947929088426016) (lf 114912455614601) (lf 114912455614601)) (node (lf 140203907735727) (lf 7305604285601620901902) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 13745439023113) (lf 3506547) (lf 8781650085962545086532) (lf 13745439023113)) (node (lf 1080969475564863656) (lf 8265105209906579554348) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1098995421161226388) (lf 1153057307447263300) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16980549845) (lf 8781650056275731136526) (lf 16980549845) (lf 16980549845))) (node (node (lf 990895282853224602) (lf 126455112319016) (lf 9445732885811436437596) (lf 990895282853224602)) (node (lf 8254906427) (lf 1117024664419237990) (lf 8254906427) (lf 8254906427)) (node (lf 53332555735073) (lf 1153042462899437660) (lf 53332555735073) (lf 53332555735073)) (node (lf 9445872510601273245884) (lf 127553281785876) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1368227) (lf 126458870415456) (lf 1368227) (lf 1368227)) (node (lf 12819325087) (lf 792714901700608020) (lf 12819325087) (lf 12819325087)) (node (lf 9076843046387410583718) (lf 96766150443016) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3260685) (lf 8781641055673546145818) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1335429) (lf 3244315) (lf 7674737335355692335136) (lf 1335429)) (node (lf 1026919682631073924) (lf 8264852999531353325596) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 106115691323553) (lf 1071938083161489428) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835899561) (lf 8560181037701221892104) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161207443) (lf 3244369) (lf 8560181066288524214332) (lf 14161207443)) (node (lf 3288719375) (lf 9372062967922403770396) (lf 3288719375) (lf 3288719375)) (node (lf 1827015) (lf 1062946276330856496) (lf 1827015) (lf 1827015)) (node (lf 132506789224625) (lf 8117360104038119899150) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 32437673631771) (lf 3441023) (lf 8707854103567829532742) (lf 32437673631771)) (node (lf 16443154581) (lf 9298194936729743179822) (lf 16443154581) (lf 16443154581)) (node (lf 53332555817045) (lf 13959618640) (lf 53332555817045) (lf 53332555817045)) (node (lf 141303956185273) (lf 7231844334202947633172) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 87421577519247) (lf 116559910174766) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738221977645) (lf 846775145363636232) (lf 35738221977645) (lf 35738221977645)) (node (lf 6913040483) (lf 5460875831733246869512) (lf 6913040483) (lf 6913040483)) (node (lf 70926889590881) (lf 8707583863400931000346) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764852231) (lf 3522857) (lf 8707854082677108604960) (lf 4764852231)) (node (lf 26940786663433) (lf 8264916049926136627228) (lf 26940786663433) (lf 26940786663433)) (node (lf 9445602264933327044768) (lf 999897533902471194) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007723) (lf 8560280116893024223240) (lf 1007723) (lf 1007723))) (node (node (lf 117110136283283) (lf 3342685) (lf 8781713131959281877052) (lf 117110136283283)) (node (lf 855780697969049742) (lf 9297996775047603634216) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 132506252353737) (lf 990895284127760444) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 8707745986390446866446) (lf 2007219) (lf 2007219))) (node (node (lf 33537319477275) (lf 116558702215196) (lf 8560280156475442823248) (lf 33537319477275)) (node (lf 2023615) (lf 9298167925027583557696) (lf 2023615) (lf 2023615)) (node (lf 139103322218653) (lf 1071971067906097203) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732019261) (lf 103364025614356) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 35736342749209) (lf 116560715481146) (lf 35736342749209) (lf 35736342749209)) (node (lf 139100906021037) (lf 1071955126732570632) (lf 139100906021037) (lf 139100906021037)) (node (lf 15638241507) (lf 7231790284410349322248) (lf 15638241507) (lf 15638241507)) (node (lf 141304224686305) (lf 7674728324857902694426) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 92919001325703) (lf 3408183) (lf 108863462883376) (lf 92919001325703)) (node (lf 15637881001) (lf 9150422815860589019164) (lf 15637881001) (lf 15637881001)) (node (lf 1468220762288046086) (lf 936836691409895456) (lf 1468220762288046086) (lf 1468220762288046086)) (node (lf 138554573168812) (lf 7231790287708884205582) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 10268893331) (lf 3260781) (lf 120959433146436) (lf 10268893331)) (node (lf 106114751783081) (lf 900818893063749676) (lf 106114751783081) (lf 106114751783081)) (node (lf 64327135043605) (lf 1112503470323793988) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131061) (lf 9445669792535699652622) (lf 8121131061) (lf 8121131061))) (node (node (lf 88521223397525) (lf 117658348077086) (lf 130856648556636) (lf 88521223397525)) (node (lf 16711622837) (lf 139654084493438) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418591) (lf 15972810803) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224653533) (lf 8117459186528457113620) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 123705863938201) (lf 15302459492) (lf 123705863938201) (lf 123705863938201)) (node (lf 4362592287) (lf 999897533097164814) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 6936696422425988169736) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 8707800036183045177370) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171471) (lf 3260741) (lf 130853695766576) (lf 1171471)) (node (lf 4094042157) (lf 8412724189696705167388) (lf 4094042157) (lf 4094042157)) (node (lf 128106595131529) (lf 846773490995847216) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507192107241) (lf 8191048001141289992206) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759285257) (lf 3408249) (lf 9445804930211334963268) (lf 31337759285257)) (node (lf 417827) (lf 9298194935630231552044) (lf 417827) (lf 417827)) (node (lf 1108007568553951430) (lf 1112503470458011718) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443416757) (lf 9445777878926756741134) (lf 16443416757) (lf 16443416757))) (node (node (lf 52229017165851) (lf 98967589650476) (lf 8781713149551467921500) (lf 52229017165851)) (node (lf 138001528627387) (lf 1144052859924365436) (lf 138001528627387) (lf 138001528627387)) (node (lf 12987084341976450596896) (lf 1153043562411065438) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 115457138711704186634616894) (lf 8191345242015231868948) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 15369314467) (lf 139653010145376) (lf 15369314467) (lf 15369314467)) (node (lf 17114325151) (lf 882786898811584532) (lf 17114325151) (lf 17114325151)) (node (lf 66527500755045) (lf 7305757404690416893960) (lf 66527500755045) (lf 66527500755045)) (node (lf 3211535) (lf 96767761055776) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 89070240841860) (lf 3490077) (lf 8117504229121800667168) (lf 89070240841860)) (node (lf 6912598055) (lf 9371657643955939688476) (lf 6912598055) (lf 6912598055)) (node (lf 106115557171361) (lf 792718200235491354) (lf 106115557171361) (lf 106115557171361)) (node (lf 9150666052579048063144) (lf 8117504215927661133832) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 15944596496403) (lf 3375445) (lf 120958896275516) (lf 15944596496403)) (node (lf 61026184060943) (lf 8264916051025648255006) (lf 61026184060943) (lf 61026184060943)) (node (lf 1826959) (lf 1112519961656279088) (lf 1826959) (lf 1826959)) (node (lf 8892402629997261095088) (lf 7231970431693979353102) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10404368998033204142098) (lf 1026943867054456899) (lf 8707863110767084290118) (lf 10404368998033204142098)) (node (lf 417815) (lf 1080969475765305396) (lf 417815) (lf 417815)) (node (lf 51133398294557) (lf 1112510068198965328) (lf 51133398294557) (lf 51133398294557)) (node (lf 1121531563521933496) (lf 8560009907512451268628) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 122608365592731) (lf 138550143057966) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570810909) (lf 936847137911209992) (lf 68723570810909) (lf 68723570810909)) (node (lf 15369789603) (lf 6936615357632695353352) (lf 15369789603) (lf 15369789603)) (node (lf 14167680482238421467200) (lf 96767358402586) (lf 14167680482238421467200) (lf 14167680482238421467200)))) (node (node (node (lf 11208302727) (lf 3309867) (lf 8707908125872637149216) (lf 11208302727)) (node (lf 10920940896786378440712) (lf 9150359765465805717532) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1613893) (lf 1112519960179884058) (lf 1613893) (lf 1613893)) (node (lf 1639378441399517284) (lf 8707863076682223829000) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 117110136316053) (lf 3514795) (lf 8191246189211708604484) (lf 117110136316053)) (node (lf 8781505959783715618958) (lf 1035937876733116456) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5704933395) (lf 1044938479656304700) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 108861181181966) (lf 2023603) (lf 2023603))) (node (node (lf 6241361947) (lf 126454307012636) (lf 8560289163674697580624) (lf 6241361947)) (node (lf 9076653869361316282518) (lf 1135039060378615872) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232471708) (lf 14765416540) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 68727329366109) (lf 8781496937186935144468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 53330676293661) (lf 136351925076026) (lf 53330676293661) (lf 53330676293661)) (node (lf 139101174472885) (lf 806232303759261710) (lf 139101174472885) (lf 139101174472885)) (node (lf 130307766132933) (lf 8191020976244990836744) (lf 130307766132933) (lf 130307766132933)) (node (lf 141303956250817) (lf 8560172040397571784730) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 110511187370117) (lf 3506491) (lf 8707755012281399296048) (lf 110511187370117)) (node (lf 128104984289417) (lf 954873082634993692) (lf 128104984289417) (lf 128104984289417)) (node (lf 127008023060679) (lf 990879885126164512) (lf 127008023060679) (lf 127008023060679)) (node (lf 61030076833839) (lf 8117234003248553295886) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671546515) (lf 3211631) (lf 130855037943876) (lf 10671546515)) (node (lf 132503030833321) (lf 9150449846254446313516) (lf 132503030833321) (lf 132503030833321)) (node (lf 117112149942421) (lf 16577495108) (lf 117112149942421) (lf 117112149942421)) (node (lf 7852564565) (lf 129751902421006) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506572230805) (lf 136350046027806) (lf 130856782774366) (lf 121506572230805)) (node (lf 12416524441) (lf 1117024664016584800) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 17181335680) (lf 1843297) (lf 1843297)) (node (lf 139104664527037) (lf 8117504222524730900500) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1008894837821505688) (lf 16913072252) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 4228243487) (lf 1062927584633184270) (lf 4228243487) (lf 4228243487)) (node (lf 108203214755541699262988326) (lf 87970057289736) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3383707) (lf 122056126218266) (lf 3383707) (lf 3383707)))) (node (node (node (lf 148437157003279) (lf 3211591) (lf 8781641067768174051376) (lf 148437157003279)) (node (lf 7315365933) (lf 9371954881531346681884) (lf 7315365933) (lf 7315365933)) (node (lf 8560226109437932765320) (lf 936845484885434416) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 141303419363561) (lf 6936696425724523053070) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 88520954929289) (lf 3506553) (lf 8560226107782356140102) (lf 88520954929289)) (node (lf 1466531) (lf 9297969756748374245422) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 1112510067527876678) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974951) (lf 6493947549655459119124) (lf 974951) (lf 974951))) (node (node (lf 52231030448159) (lf 116559775957036) (lf 9445795942803289505896) (lf 52231030448159)) (node (lf 1126003273486450842) (lf 135802974158899) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 141302345490641) (lf 1062977063395098728) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445881521099734106334) (lf 9445723839029763080212) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11611218053) (lf 139653278580836) (lf 11611218053) (lf 11611218053)) (node (lf 35738221944865) (lf 936830094340128788) (lf 35738221944865) (lf 35738221944865)) (node (lf 1621353597059760168) (lf 8560136001704948105224) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3358995) (lf 103364830920736) (lf 3358995) (lf 3358995)))))) (node (node (node (node (node (lf 548871) (lf 3375385) (lf 7674728328156437577760) (lf 548871)) (node (lf 15369412781) (lf 17047617662) (lf 15369412781) (lf 15369412781)) (node (lf 96718788228421268288241712) (lf 1112511163684077588) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835915977) (lf 107761266884616) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1204243) (lf 3195211) (lf 107764756545596) (lf 1204243)) (node (lf 7315365933) (lf 9371972895929856196636) (lf 7315365933) (lf 7315365933)) (node (lf 876611) (lf 11812134960) (lf 876611) (lf 876611)) (node (lf 132507057856721) (lf 8560009904213916385294) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6789122479188201341064) (lf 3391869) (lf 122059079008326) (lf 6789122479188201341064)) (node (lf 93091568025198314593337364) (lf 8486367060699206123566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087635) (lf 1112516664597741638) (lf 6376087635) (lf 6376087635)) (node (lf 2023639) (lf 84672327663636) (lf 2023639) (lf 2023639))) (node (node (lf 88521357615247) (lf 136350985551916) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311931) (lf 806222407751811080) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345375905) (lf 1153049059969204328) (lf 141302345375905) (lf 141302345375905)) (node (lf 2105473) (lf 8781713109969049321492) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13221666949) (lf 3211553) (lf 120957017227296) (lf 13221666949)) (node (lf 11745419427) (lf 1080956280014962716) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 936833390257528858) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449976939) (lf 120955406614536) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801187861) (lf 3408215) (lf 140750105870396) (lf 46732801187861)) (node (lf 61026049777679) (lf 6641611585233067819048) (lf 61026049777679) (lf 61026049777679)) (node (lf 22549364817) (lf 891816092325429308) (lf 22549364817) (lf 22549364817)) (node (lf 1007715) (lf 8707709957593427836942) (lf 1007715) (lf 1007715))) (node (node (lf 837756402579759250) (lf 139648178307096) (lf 120960238452816) (lf 837756402579759250)) (node (lf 1515671) (lf 8486457139288823463994) (lf 1515671) (lf 1515671)) (node (lf 12839492374438441861204) (lf 1044949474772582480) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523833403) (lf 7674638249566820237332) (lf 8523833403) (lf 8523833403))) (node (node (lf 8191210140627843104918) (lf 123157382692916) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 95509714816837451367415836) (lf 990866690986631176) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 59930162520133) (lf 8117206978352254140424) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358969585) (lf 7305757414586021543962) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 7674728336952530599984) (lf 13355901063)) (node (lf 97318121824393) (lf 8412499009715336232988) (lf 97318121824393) (lf 97318121824393)) (node (lf 125358554284229) (lf 846764698862321696) (lf 125358554284229) (lf 125358554284229)) (node (lf 139104396091621) (lf 8781713103371979554824) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 7822230218758660702340) (lf 3359079) (lf 114362363281476) (lf 7822230218758660702340)) (node (lf 35737416622121) (lf 1080990365681238056) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430134419) (lf 1112518862949941308) (lf 14430134419) (lf 14430134419)) (node (lf 1859763) (lf 9445624756539425865742) (lf 1859763) (lf 1859763))) (node (node (lf 6241394717) (lf 92369580261406) (lf 8781695128555888640080) (lf 6241394717)) (node (lf 4362543145) (lf 1035953272043389028) (lf 4362543145) (lf 4362543145)) (node (lf 53332690034719) (lf 15570722920) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224768237) (lf 8191237155624174780436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 10625756967207516209176) (lf 125357211287616) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 9298023808194401697948) (lf 882803942785318926) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 134706081079493) (lf 6936669400828223897608) (lf 134706081079493) (lf 134706081079493)) (node (lf 9482770506747171569856) (lf 108861986488346) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 7379454317793297612932) (lf 3408193) (lf 8560226095687728234544) (lf 7379454317793297612932)) (node (lf 7181033517) (lf 1135017067730141212) (lf 7181033517) (lf 7181033517)) (node (lf 128106595147973) (lf 1044923082466983968) (lf 128106595147973) (lf 128106595147973)) (node (lf 1648386740300103726) (lf 9445399576558056931342) (lf 1648386740300103726) (lf 1648386740300103726))) (node (node (lf 7895918115861830975622) (lf 3359091) (lf 8781641078763290329156) (lf 7895918115861830975622)) (node (lf 1080961229026328744) (lf 131954818514988) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1098999269653364932) (lf 1071964475467087940) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712114389) (lf 8781641049076476379150) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730837) (lf 102265856147496) (lf 130857722298476) (lf 121508719730837)) (node (lf 4228358203) (lf 9372081019704308629600) (lf 4228358203) (lf 4228358203)) (node (lf 53332689952801) (lf 1112518865097424988) (lf 53332689952801) (lf 53332689952801)) (node (lf 9445872513900345000124) (lf 9445669795834234535956) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1335331) (lf 123159664394326) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 1153019920428040206) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 8781370829800298774536) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178765) (lf 8191345245313766752282) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1161964990027153414) (lf 3522841) (lf 8560172043696106668064) (lf 1161964990027153414)) (node (lf 1026915284316078212) (lf 1080949682676662296) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115691421873) (lf 1062930883906732052) (lf 106115691421873) (lf 106115691421873)) (node (lf 132506789388489) (lf 8781532959386884407304) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 10403094675) (lf 3342667) (lf 8781532987974186729532) (lf 10403094675)) (node (lf 15906349229) (lf 1135039057962696732) (lf 15906349229) (lf 15906349229)) (node (lf 1827025) (lf 999895880608145456) (lf 1827025) (lf 1827025)) (node (lf 132507057660081) (lf 7305703364793423233038) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 828750302635278472) (lf 3359103) (lf 140750776959046) (lf 828750302635278472)) (node (lf 12416622741) (lf 1035937877135769646) (lf 12416622741) (lf 12416622741)) (node (lf 8255135771) (lf 1153030364848906310) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259515448) (lf 8781343814799604269076) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 105014166282383) (lf 102266258800686) (lf 105014166282383) (lf 105014166282383)) (node (lf 33539064438813) (lf 792708304630841352) (lf 33539064438813) (lf 33539064438813)) (node (lf 9445746397716005126304) (lf 1153051258992459884) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 70927023808609) (lf 87971265249306) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 2617319431) (lf 3424553) (lf 130852622024736) (lf 2617319431)) (node (lf 15503515783) (lf 6862963500321660567580) (lf 15503515783) (lf 15503515783)) (node (lf 9445602264933595545776) (lf 16577151002) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8255299691) (lf 130851011411976) (lf 8255299691) (lf 8255299691))) (node (node (lf 10182981059645553180693) (lf 3195229) (lf 8560289152679581302844) (lf 10182981059645553180693)) (node (lf 105015240155279) (lf 9371729708147047514152) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101206729) (lf 12617441340) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 107761669537806) (lf 2056437) (lf 2056437))) (node (node (lf 102265185853586) (lf 95667980976156) (lf 130855843250256) (lf 102265185853586)) (node (lf 1466519) (lf 1117002671636545600) (lf 1466519) (lf 1466519)) (node (lf 12839492374438441811996) (lf 1062963873282097232) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 17114816699) (lf 8781442893991406600212) (lf 17114816699) (lf 17114816699))) (node (node (lf 1318945) (lf 139650057355316) (lf 1318945) (lf 1318945)) (node (lf 103916399665325) (lf 1112516660436992008) (lf 103916399665325) (lf 103916399665325)) (node (lf 13134604257418583777378) (lf 5903624711100845686792) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 141304224751857) (lf 8707709964190497603610) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 145137145552902) (lf 3506485) (lf 8707746005082144538672) (lf 145137145552902)) (node (lf 11879653513) (lf 7822257242551085383708) (lf 11879653513) (lf 11879653513)) (node (lf 125358554259588) (lf 1112497970349654048) (lf 125358554259588) (lf 125358554259588)) (node (lf 138554573168868) (lf 5903624714399380570126) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 2080579607) (lf 3178861) (lf 8707800059272789360708) (lf 2080579607)) (node (lf 1369129474381414440) (lf 900815594528817196) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 46734814781461) (lf 891820490371940420) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389599349) (lf 8560226076996030562318) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384569877) (lf 102265185058846) (lf 122060555403356) (lf 51131384569877)) (node (lf 12953526453) (lf 1117019164847833190) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451415) (lf 15839158380) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067049149) (lf 9445615752638705991700) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 123705863954585) (lf 139650862661696) (lf 123705863954585) (lf 123705863954585)) (node (lf 1564735) (lf 9529876494) (lf 1564735) (lf 1564735)) (node (lf 9003074085041039229124) (lf 8117261021547782684680) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195139) (lf 8117504225823265783834) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2195500) (lf 3178821) (lf 122057602613296) (lf 2195500)) (node (lf 1342130966965354530) (lf 9298113862040845713436) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 128106595147913) (lf 1062937480976498720) (lf 128106595147913) (lf 128106595147913)) (node (lf 16175194287) (lf 7674539167076483022862) (lf 16175194287) (lf 16175194287))) (node (node (lf 18143619768329) (lf 3539315) (lf 9445732872617296904260) (lf 18143619768329)) (node (lf 1466419) (lf 9371909854331165917228) (lf 1466419) (lf 1466419)) (node (lf 1098999269653250196) (lf 936857579513495603) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16980549813) (lf 9445732842930482954254) (lf 16980549813) (lf 16980549813))) (node (node (lf 990895282853224596) (lf 16107503656) (lf 8707908158857985982556) (lf 990895282853224596)) (node (lf 8254873627) (lf 1144046262183510118) (lf 8254873627) (lf 8254873627)) (node (lf 70925010313249) (lf 1044957166320730163) (lf 70925010313249) (lf 70925010313249)) (node (lf 2089087) (lf 129752305074196) (lf 2089087) (lf 2089087))) (node (node (lf 1859747) (lf 16107962464) (lf 1859747) (lf 1859747)) (node (lf 17114325179) (lf 846758097833058324) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266164902) (lf 8117360100739585015816) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293453) (lf 9445723842328297963546) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1204359) (lf 3277083) (lf 108862389141536) (lf 1204359)) (node (lf 2751782947) (lf 8412426952121298173980) (lf 2751782947) (lf 2751782947)) (node (lf 141300197744817) (lf 1112519959777230868) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789159081) (lf 8707754990291166740488) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 14161240211) (lf 3260753) (lf 8707755018878469062716) (lf 14161240211)) (node (lf 7449485359) (lf 9372080982320913285148) (lf 7449485359) (lf 7449485359)) (node (lf 1958087) (lf 1062947930162167856) (lf 1958087) (lf 1958087)) (node (lf 141303419117745) (lf 8191147080333092323342) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 50029859676187) (lf 3277185) (lf 8781641079862801956934) (lf 50029859676187)) (node (lf 9002857885867424759956) (lf 9371981913024715604014) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 68725987057755) (lf 16577593424) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 7674566191972782178324) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 122606218076311) (lf 123156980039726) (lf 122606218076311) (lf 122606218076311)) (node (lf 35738221977629) (lf 882803942382665736) (lf 35738221977629) (lf 35738221977629)) (node (lf 7181475939) (lf 5682236760618164142088) (lf 7181475939) (lf 7181475939)) (node (lf 70926889590849) (lf 6936768489915630878746) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 8781641058972081029152) (lf 4764917767)) (node (lf 31339370061833) (lf 8412490002516081475612) (lf 31339370061833) (lf 31339370061833)) (node (lf 9445602263833815416992) (lf 1112511164086730778) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941613) (lf 8707854069482969071624) (lf 1941613) (lf 1941613))) (node (node (lf 99516339658901) (lf 3162463) (lf 7674737355146901635140) (lf 99516339658901)) (node (lf 1071961176731410598) (lf 8265006128515753967656) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 131956429430984) (lf 1112510066856788028) (lf 131956429430984) (lf 131956429430984)) (node (lf 2056439) (lf 8781532962685419290638) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 117658213859356) (lf 8707854109065387671632) (lf 51129505521691)) (node (lf 1368215) (lf 9371954901322555981888) (lf 1368215) (lf 1368215)) (node (lf 139103053717661) (lf 1071971072536854608) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889492573) (lf 8117414150532183326740) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 53328528793625) (lf 123157785346106) (lf 53328528793625) (lf 53328528793625)) (node (lf 139100906021021) (lf 1153019920025387016) (lf 139100906021021) (lf 139100906021021)) (node (lf 130307497681093) (lf 7674512142180183867400) (lf 130307497681093) (lf 130307497681093)) (node (lf 141304224686273) (lf 107762474844186) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 110511187370119) (lf 3424567) (lf 8117459201921619902512) (lf 110511187370119)) (node (lf 15637749897) (lf 9297996768450533867548) (lf 15637749897) (lf 15637749897)) (node (lf 1468229558381068294) (lf 10737836064) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 138554371768492) (lf 7305577264003856629774) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 10671562903) (lf 3309933) (lf 122058944790596) (lf 10671562903)) (node (lf 132503030849705) (lf 900822191598682156) (lf 132503030849705) (lf 132503030849705)) (node (lf 12544308438262509879316) (lf 13153894451) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8389566565) (lf 120955809267726) (lf 8389566565) (lf 8389566565))) (node (node (lf 103914654638235) (lf 123155906297886) (lf 140752253354076) (lf 103914654638235)) (node (lf 12953526441) (lf 1080989269927690336) (lf 12953526441) (lf 12953526441)) (node (lf 12913288357932669026334) (lf 15973376110) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 141304224653501) (lf 8707754996888236507156) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 123708011454621) (lf 15436677222) (lf 123708011454621) (lf 123708011454621)) (node (lf 8523358271) (lf 1112511163281424398) (lf 8523358271) (lf 8523358271)) (node (lf 61029808136231) (lf 7231844327605877866504) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326211) (lf 8781587012478017601562) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1215997190170861574) (lf 3293509) (lf 140749300564016) (lf 1215997190170861574)) (node (lf 401453) (lf 1080987066340999196) (lf 401453) (lf 401453)) (node (lf 128107132035209) (lf 882803945067020336) (lf 128107132035209) (lf 128107132035209)) (node (lf 141303419363565) (lf 8559982882616152113166) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10330428900450345598996) (lf 3424633) (lf 114362497499206) (lf 10330428900450345598996)) (node (lf 417811) (lf 6862999539014284247086) (lf 417811) (lf 417811)) (node (lf 1108007568553951382) (lf 13288128563) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 8781713106670514438158) (lf 2023543) (lf 2023543))) (node (node (lf 18144022421519) (lf 102266124582956) (lf 9445804943405474496604) (lf 18144022421519)) (node (lf 138001394393243) (lf 135798813253640) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025212113) (lf 1153057309192093790) (lf 123710025212113) (lf 123710025212113)) (node (lf 141304358985919) (lf 8560280123490093989908) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 12148121763) (lf 126459138850916) (lf 12148121763) (lf 12148121763)) (node (lf 1581121) (lf 1112496870032703508) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 103363220307976) (lf 57731273498665) (lf 57731273498665)) (node (lf 3244303) (lf 8707655924293503942688) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 10000343173) (lf 3408159) (lf 8191291205416773091360) (lf 10000343173)) (node (lf 11342766243) (lf 6346436651858344083484) (lf 11342766243) (lf 11342766243)) (node (lf 106115557105825) (lf 1112485875318915098) (lf 106115557105825) (lf 106115557105825)) (node (lf 8855486620552901755048) (lf 8560226073697495678984) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 46730922074131) (lf 3391829) (lf 122058407919676) (lf 46730922074131)) (node (lf 3154436111) (lf 9371720695450234617886) (lf 3154436111) (lf 3154436111)) (node (lf 1958031) (lf 882808885621522483) (lf 1958031) (lf 1958031)) (node (lf 9445818464107209818288) (lf 7305757407988951777294) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 10404369013426501156891) (lf 1117015860944044099) (lf 9445732873716808532038) (lf 10404369013426501156891)) (node (lf 93696104730989123072213014) (lf 1144024268595511348) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 999913472794427443) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410315186360) (lf 8707583860102396117012) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 122606218043535) (lf 139649654702126) (lf 122606218043535) (lf 122606218043535)) (node (lf 68723570745373) (lf 936823497270362120) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504007331) (lf 7231763262812585050120) (lf 15504007331) (lf 15504007331)) (node (lf 14167680482238421270592) (lf 8117360110635189665818) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 13355786375) (lf 3326251) (lf 8781695102167609573408) (lf 13355786375)) (node (lf 89464347826477860678582280) (lf 9297933718055750565916) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 178126521409602) (lf 1153006175592538138) (lf 178126521409602) (lf 178126521409602)) (node (lf 1639370194860933164) (lf 9445732839631948070920) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 117110136348821) (lf 3375461) (lf 8560181070686570725444) (lf 117110136348821)) (node (lf 1071961176664227982) (lf 131954818482216) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6107619411) (lf 1044938475629772860) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 8117459183229922230286) (lf 2056419) (lf 2056419))) (node (node (lf 51131384569883) (lf 16107405340) (lf 8707863116264642429008) (lf 51131384569883)) (node (lf 4362543157) (lf 1144046259633373248) (lf 4362543157) (lf 4362543157)) (node (lf 138553499295900) (lf 16577691740) (lf 138553499295900) (lf 138553499295900)) (node (lf 68726792364093) (lf 7305793440084505690132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10625612834976808796184) (lf 138550948364346) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 139100905971869) (lf 806241099852414990) (lf 139100905971869) (lf 139100905971869)) (node (lf 15906709733) (lf 8559955857719852957704) (lf 15906709733) (lf 15906709733)) (node (lf 141303956119745) (lf 8707745992987516633114) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 110512261243017) (lf 3522875) (lf 8781541988576371720240) (lf 110512261243017)) (node (lf 128105521160329) (lf 1008916278163537948) (lf 128105521160329) (lf 128105521160329)) (node (lf 127007083520135) (lf 1112510064977739808) (lf 127007083520135) (lf 127007083520135)) (node (lf 69826438324271) (lf 8191020979543525720078) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429642899) (lf 3244399) (lf 140750642741316) (lf 14429642899)) (node (lf 132504104607917) (lf 9371810775139363586092) (lf 132504104607917) (lf 132504104607917)) (node (lf 134705007206597) (lf 1112510067393658948) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564533) (lf 130851414065166) (lf 7852564533) (lf 7852564533))) (node (node (lf 121508719730843) (lf 138549069316126) (lf 140752387571806) (lf 121508719730843)) (node (lf 16711622825) (lf 1135039062526099552) (lf 16711622825) (lf 16711622825)) (node (lf 53332690051153) (lf 17181892736) (lf 53332690051153) (lf 53332690051153)) (node (lf 139104664395965) (lf 8191291198819703324692) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8265006124671624773784) (lf 17047289982) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8523341871) (lf 1062947927880466446) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777123) (lf 8117288043145546956808) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178761) (lf 127553684439066) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1215997190170861574) (lf 3227975) (lf 8707863098672456384560) (lf 1215997190170861574)) (node (lf 892973) (lf 8486529180390187106332) (lf 892973) (lf 892973)) (node (lf 1044945627757707400) (lf 936847140595564592) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192074417) (lf 7231844330904412749838) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 88520954912905) (lf 3539321) (lf 8707800060372300988486) (lf 88520954912905)) (node (lf 1466515) (lf 7084387489496965791790) (lf 1466515) (lf 1466515)) (node (lf 6376104027) (lf 999907980940656710) (lf 6376104027) (lf 6376104027)) (node (lf 974935) (lf 6936669407425293664276) (lf 974935) (lf 974935))) (node (node (lf 52228882915343) (lf 123156845821996) (lf 9445804950002544263272) (lf 52228882915343)) (node (lf 1126004372998078618) (lf 135803645329459) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490593) (lf 1112518865902731368) (lf 141302345490593) (lf 141302345490593)) (node (lf 9445881521099734106302) (lf 8707863083279293595668) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 15369347241) (lf 16108011622) (lf 15369347241) (lf 15369347241)) (node (lf 70922862567473) (lf 1112503467102568468) (lf 70922862567473) (lf 70922862567473)) (node (lf 132506789404901) (lf 8707709954294892953608) (lf 132506789404901) (lf 132506789404901)) (node (lf 3391763) (lf 8117414157129253093408) (lf 3391763) (lf 3391763)))))) (node (node (node (node (node (lf 286739) (lf 3408153) (lf 107762877497376) (lf 286739)) (node (lf 15369412741) (lf 138555109113976) (lf 15369412741) (lf 15369412741)) (node (lf 96718788228421268288241696) (lf 1112516661242298388) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 136904835915945) (lf 8117450172732132589576) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1812111379) (lf 3244363) (lf 8117450201319434911804) (lf 1812111379)) (node (lf 12685025453) (lf 1080990364875931676) (lf 12685025453) (lf 12685025453)) (node (lf 876635) (lf 16577331248) (lf 876635) (lf 876635)) (node (lf 132507057856689) (lf 8707583856803861233678) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 720660063086346376) (lf 3416479) (lf 127556637229126) (lf 720660063086346376)) (node (lf 11363716797751741530132) (lf 1080969475362652206) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8255168603) (lf 1062958375723958342) (lf 8255168603) (lf 8255168603)) (node (lf 2039929) (lf 8117261028144852451348) (lf 2039929) (lf 2039929))) (node (node (lf 105014166282395) (lf 138550008840236) (lf 105014166282395) (lf 105014166282395)) (node (lf 33539064504365) (lf 806225706286743560) (lf 33539064504365) (lf 33539064504365)) (node (lf 1153045214564942032) (lf 1153057309863182440) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841401) (lf 9445804903823055896596) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 1613957) (lf 3277089) (lf 122056528871456) (lf 1613957)) (node (lf 15503515811) (lf 9297915703657241051164) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 936833392875012122) (lf 141300197695649) (lf 141300197695649)) (node (lf 8255283307) (lf 122054918258696) (lf 8255283307) (lf 8255283307))) (node (node (lf 10182836931263069331474) (lf 3473751) (lf 8560280145480326545468) (lf 10182836931263069331474)) (node (lf 61027123585039) (lf 8264925063722461151272) (lf 61027123585039) (lf 61027123585039)) (node (lf 2752593) (lf 891816088298897468) (lf 2752593) (lf 2752593)) (node (lf 1007667) (lf 8781496933888400261134) (lf 1007667) (lf 1007667))) (node (node (lf 86871888846994) (lf 86871887822876) (lf 122059750096976) (lf 86871888846994)) (node (lf 2023609) (lf 9150539925943575281722) (lf 2023609) (lf 2023609)) (node (lf 12839366271999406669852) (lf 1044949470746050640) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255135803) (lf 96766955749396) (lf 8255135803) (lf 8255135803))) (node (node (lf 8191210140627843104910) (lf 126455917625396) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 95509714830349899516968988) (lf 999873890375589896) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 64328745951333) (lf 8190993954647226564616) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358969537) (lf 103364428267546) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 107763951239216) (lf 13356032135)) (node (lf 128104984289447) (lf 9297942725255005323292) (lf 128104984289447) (lf 128104984289447)) (node (lf 116561655931012) (lf 1112492472791433248) (lf 116561655931012) (lf 116561655931012)) (node (lf 132507057823917) (lf 9445795890026731372552) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 7822230220957683957892) (lf 3408231) (lf 8117504248913009967172) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 1117024660258488360) (lf 35737416605737) (lf 35737416605737)) (node (lf 117661972979858) (lf 1071960072789655603) (lf 117661972979858) (lf 117661972979858)) (node (lf 1728691) (lf 114358739402766) (lf 1728691) (lf 1728691))) (node (node (lf 51131384602653) (lf 94568603549726) (lf 9445777915210640457808) (lf 51131384602653)) (node (lf 8120705081) (lf 131956697792612) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701911) (lf 15570231400) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 8560172037099036901396) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88521357631641) (lf 16107700288) (lf 88521357631641) (lf 88521357631641)) (node (lf 9298023808194401632412) (lf 891811142040076302) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 16443613413) (lf 7231817306008113594376) (lf 16443613413) (lf 16443613413)) (node (lf 9482770504547611443392) (lf 8707755000186771390490) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 900812294652502150) (lf 3440961) (lf 8707800048277673082928) (lf 900812294652502150)) (node (lf 1342104577880981538) (lf 8412670146501176623132) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 110514274869385) (lf 1112516662047604768) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175194343) (lf 6936669404126758780942) (lf 16175194343) (lf 16175194343))) (node (node (lf 1253401) (lf 3391859) (lf 9445723865418042146884) (lf 1253401)) (node (lf 1080969475564880044) (lf 1117002670294368300) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 990909030104334484) (lf 1071964471440556100) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712114357) (lf 9445723835731228196878) (lf 16712114357) (lf 16712114357))) (node (node (lf 846764701413228692) (lf 13423149096) (lf 140753327095916) (lf 846764701413228692)) (node (lf 4094124059) (lf 1080990369707769956) (lf 4094124059) (lf 4094124059)) (node (lf 70925010329633) (lf 1071977664975962163) (lf 70925010329633) (lf 70925010329633)) (node (lf 9445872513899808129212) (lf 120956211920916) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 319523) (lf 139652339056726) (lf 319523) (lf 319523)) (node (lf 17114341567) (lf 806229005626982420) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394310) (lf 7231916385199915925512) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195149) (lf 8560280126788628873242) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1106053) (lf 3162395) (lf 8707745996286051516448) (lf 1106053)) (node (lf 1026919682362589316) (lf 6346391615862070296604) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 106115691421857) (lf 1071938082557026324) (lf 106115691421857) (lf 106115691421857)) (node (lf 132506789388457) (lf 9445615746041636225032) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14161191059) (lf 3178833) (lf 108864268189756) (lf 14161191059)) (node (lf 129754989985965) (lf 1144046257217454108) (lf 129754989985965) (lf 129754989985965)) (node (lf 1958097) (lf 999897535378866224) (lf 1958097) (lf 1958097)) (node (lf 141303419314385) (lf 7674638246268285353998) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 828750302635262088) (lf 3383707) (lf 8191345269503022563398) (lf 828750302635262088)) (node (lf 12685058197) (lf 1117002670428586030) (lf 12685058197) (lf 12685058197)) (node (lf 104576584825608357357961242) (lf 13959299123) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872496543863466164280) (lf 9445426601454356086804) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 122606352326799) (lf 105564793733166) (lf 122606352326799) (lf 122606352326799)) (node (lf 68723570860077) (lf 806241099449761800) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214564843680) (lf 1153052358504087662) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 70927023808577) (lf 8117288053041151606810) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4764803079) (lf 3457321) (lf 8191345248612301635616) (lf 4764803079)) (node (lf 8486285992611741450374) (lf 900814493943431196) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545760) (lf 990876586591281178) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 909419) (lf 140746616209416) (lf 909419) (lf 909419))) (node (node (lf 99516071190675) (lf 3244381) (lf 8707908141265799938108) (lf 99516071190675)) (node (lf 131404458762415) (lf 900822191330246696) (lf 131404458762415) (lf 131404458762415)) (node (lf 16174948553) (lf 16577429564) (lf 16174948553) (lf 16174948553)) (node (lf 2007267) (lf 8191237152325639897102) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 102265050841116) (lf 140751448047696) (lf 1286173)) (node (lf 1564839) (lf 1080987068756918336) (lf 1564839) (lf 1564839)) (node (lf 139103322218709) (lf 1062963869255565392) (lf 139103322218709) (lf 139103322218709)) (node (lf 139654890217658) (lf 7231970434992514236436) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 18144022470681) (lf 105565599039546) (lf 18144022470681) (lf 18144022470681)) (node (lf 103916399665309) (lf 1062947927477813256) (lf 103916399665309) (lf 103916399665309)) (node (lf 13134604255219359170628) (lf 6493920521460625080328) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304224751841) (lf 8781496940485470027802) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 145138219294726) (lf 3522869) (lf 8781532981377116962864) (lf 145138219294726)) (node (lf 15637815465) (lf 8264979100320919928860) (lf 15637815465) (lf 15637815465)) (node (lf 1630279) (lf 936836688792412192) (lf 1630279) (lf 1630279)) (node (lf 1135039063399366828) (lf 6493920524759159963662) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 5838675991) (lf 3195245) (lf 8781587035567761784900) (lf 5838675991)) (node (lf 106114751783085) (lf 7822203208151649861676) (lf 106114751783085) (lf 106114751783085)) (node (lf 64327672045637) (lf 1112497972765573188) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121131109) (lf 8707800029585975410702) (lf 8121131109) (lf 8121131109))) (node (node (lf 6241624093) (lf 13423067166) (lf 127558113624156) (lf 6241624093)) (node (lf 12416622761) (lf 136355549610104) (lf 12416622761) (lf 12416622761)) (node (lf 52232909938719) (lf 15838666860) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304224719085) (lf 7674737328758622568468) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 123708011454623) (lf 14362935382) (lf 123708011454623) (lf 123708011454623)) (node (lf 4362592315) (lf 12013649934) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 8559982879317617229832) (lf 1892455) (lf 1892455)) (node (lf 3227907) (lf 8191291202118238208026) (lf 3227907) (lf 3227907)))) (node (node (node (lf 17985536028) (lf 3195205) (lf 127555160834096) (lf 17985536028)) (node (lf 1342130966965370914) (lf 8265105201110486532124) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 128107132035269) (lf 1112518861070893088) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718439) (lf 84671925010446) (lf 17114718439) (lf 17114718439))) (node (node (lf 18143619751945) (lf 3252619) (lf 9445777908613570691140) (lf 18143619751945)) (node (lf 434227) (lf 9150593961442522431532) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 936857586157355078) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 8707908115977032499214) (lf 16443547861) (lf 16443547861))) (node (node (lf 1302559) (lf 136350717116456) (lf 8781695135152958406748) (lf 1302559)) (node (lf 94905178124558541550665754) (lf 1135043461646352504) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010214945) (lf 1062971569863491678) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023726687) (lf 130851816718356) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 11611218083) (lf 136354475212896) (lf 11611218083) (lf 11611218083)) (node (lf 12819226783) (lf 846775146168942612) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 8707655911099364409352) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326221) (lf 9445777885523826507802) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1335431) (lf 3293467) (lf 9445624766435030515744) (lf 1335431)) (node (lf 3154452519) (lf 1080950782456741916) (lf 3154452519) (lf 3154452519)) (node (lf 141300197744801) (lf 720660606197432346) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835670185) (lf 9445624753240890982408) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 7748434236364146507923) (lf 3293521) (lf 8781541995173441486908) (lf 7748434236364146507923)) (node (lf 26941189316623) (lf 7822176178857304195102) (lf 26941189316623) (lf 26941189316623)) (node (lf 1630351) (lf 1062946277069520944) (lf 1630351) (lf 1630351)) (node (lf 9445818464107210014928) (lf 8707655914397899292686) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 50029725442067) (lf 3309953) (lf 9445723866517553774662) (lf 50029725442067)) (node (lf 516153) (lf 1144046258425413678) (lf 516153) (lf 516153)) (node (lf 53332555816989) (lf 990906273405468723) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 87970862596116) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 105014032031887) (lf 16107552814) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311925) (lf 891787497708085256) (lf 68723839311925) (lf 68723839311925)) (node (lf 6778806307) (lf 5903597689503081414664) (lf 6778806307) (lf 6778806307)) (node (lf 70926620958785) (lf 7231916395095520575514) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 9597689991) (lf 3195179) (lf 9445723845626832846880) (lf 9597689991)) (node (lf 57727649128457) (lf 8486276978811053899804) (lf 57727649128457) (lf 57727649128457)) (node (lf 565315) (lf 1112516661644951578) (lf 565315) (lf 565315)) (node (lf 68726792478821) (lf 8781641045777941495816) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 117108525703317) (lf 3318163) (lf 108864805060676) (lf 117108525703317)) (node (lf 1071953480082833550) (lf 1080969474959999016) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5839167571) (lf 999902477677985843) (lf 5839167571) (lf 5839167571)) (node (lf 2023651) (lf 9445615749340171108366) (lf 2023651) (lf 2023651))) (node (node (lf 1946378261) (lf 123155772080156) (lf 8781641085360360095824) (lf 1946378261)) (node (lf 2023591) (lf 1080989267780206656) (lf 2023591) (lf 2023591)) (node (lf 138553499295956) (lf 1112519963803762768) (lf 138553499295956) (lf 138553499295956)) (node (lf 70926889492541) (lf 8560136008302017871892) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 53330676293663) (lf 125356808634426) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557138605) (lf 806225706689396750) (lf 106115557138605) (lf 106115557138605)) (node (lf 15906676963) (lf 81372987424776) (lf 15906676963) (lf 15906676963)) (node (lf 141304224555201) (lf 8117450182627737239578) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261111943) (lf 3473719) (lf 8191246178216592326704) (lf 110512261111943)) (node (lf 101716705222793) (lf 9371783744745506291740) (lf 101716705222793) (lf 101716705222793)) (node (lf 15503794375) (lf 12013797408) (lf 15503794375) (lf 15503794375)) (node (lf 1135039063399366828) (lf 7674512145478718750734) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10268893319) (lf 3342701) (lf 127556503011396) (lf 10268893319)) (node (lf 132504104607919) (lf 900825490133614636) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785989) (lf 13154803780) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566549) (lf 122055320911886) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682651) (lf 125354929586206) (lf 127558247841886) (lf 121506840682651)) (node (lf 12953526425) (lf 1080990369439334496) (lf 12953526425) (lf 12953526425)) (node (lf 15101321375) (lf 15972884590) (lf 15101321375) (lf 15101321375)) (node (lf 141304224522429) (lf 9445624759837960749076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 123708011454617) (lf 1966280) (lf 123708011454617) (lf 123708011454617)) (node (lf 4228341791) (lf 1044933529370951694) (lf 4228341791) (lf 4228341791)) (node (lf 108203214782563847118798918) (lf 7305631303900850290696) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3514795) (lf 9445669799132769419290) (lf 3514795) (lf 3514795)))) (node (node (node (lf 148436083138566) (lf 3342661) (lf 8560280138883256778800) (lf 148436083138566)) (node (lf 7315267629) (lf 9150593952646429409308) (lf 7315267629) (lf 7315267629)) (node (lf 1044949476249747652) (lf 891809487940640816) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 132507192107217) (lf 8707556835206096961550) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954929301) (lf 3449251) (lf 8117504250012521594950) (lf 88520954929301)) (node (lf 1482931) (lf 7084360467899201519662) (lf 1482931) (lf 1482931)) (node (lf 1108003719927611542) (lf 16577511494) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 991351) (lf 9445804900524521013262) (lf 991351) (lf 991351))) (node (node (lf 52229017165847) (lf 105564659515436) (lf 8707908159957497610334) (lf 52229017165847)) (node (lf 855787295844221082) (lf 135799618560020) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 141302345490653) (lf 1062977062656868403) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304358887647) (lf 8707854076080038838292) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 15369412771) (lf 16107995236) (lf 15369412771) (lf 15369412771)) (node (lf 35738356260897) (lf 891811142442729492) (lf 35738356260897) (lf 35738356260897)) (node (lf 66527500754985) (lf 8117414143935113560072) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293455) (lf 8781442900588476366880) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1122437) (lf 3440927) (lf 8560226086891635212320) (lf 1122437)) (node (lf 11745435815) (lf 6862945485923151052828) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 846761396367941658) (lf 141300197728433) (lf 141300197728433)) (node (lf 9150634525732254580904) (lf 8707800026287440527368) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46731190509587) (lf 3473749) (lf 127555966140476) (lf 46731190509587)) (node (lf 4228243471) (lf 9150539910550412492830) (lf 4228243471) (lf 4228243471)) (node (lf 1071978771065127054) (lf 882808889044140092) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9445818464106941382832) (lf 103363622961166) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10404369013426366930962) (lf 98966247473176) (lf 8781695123058330501190) (lf 10404369013426366930962)) (node (lf 1515699) (lf 1080969476167958586) (lf 1515699) (lf 1515699)) (node (lf 53332555767837) (lf 999913478498795600) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523849851) (lf 8781370836397368541204) (lf 8523849851) (lf 8523849851))) (node (node (lf 122608365592719) (lf 102266661453876) (lf 122608365592719) (lf 122608365592719)) (node (lf 95507501207548606221221916) (lf 9127223304) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 126459139874978) (lf 7305550239107557474312) (lf 126459139874978) (lf 126459139874978)) (node (lf 14167680482238152835136) (lf 8560081968405024210970) (lf 14167680482238152835136) (lf 14167680482238152835136)))) (node (node (node (lf 10134610055) (lf 3178801) (lf 103365904662576) (lf 10134610055)) (node (lf 11879653543) (lf 9371720694350722990108) (lf 11879653543) (lf 11879653543)) (node (lf 178127595151426) (lf 792721498770374688) (lf 178127595151426) (lf 178127595151426)) (node (lf 1639378441399517228) (lf 8707908112678497615880) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 6641530511650192507012) (lf 3391845) (lf 8707755023276515573828) (lf 6641530511650192507012)) (node (lf 1450033) (lf 1117002670025932840) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 1112516663926652988) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 8191246159524894654478) (lf 2056403) (lf 2056403))) (node (node (lf 2214830101) (lf 136349911810076) (lf 8781650092559614853200) (lf 2214830101)) (node (lf 3825639465) (lf 1117015866312949856) (lf 3825639465) (lf 3825639465)) (node (lf 138553297895580) (lf 14899634270) (lf 138553297895580) (lf 138553297895580)) (node (lf 114852675792889672658419804) (lf 7674728321559367811092) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10625756950164884652056) (lf 139650460008506) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 139100905906333) (lf 1112485874513608718) (lf 139100905906333) (lf 139100905906333)) (node (lf 134705812644037) (lf 8707529810309797806088) (lf 134705812644037) (lf 134705812644037)) (node (lf 141303419248833) (lf 8781532969282489057306) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 756688309476966532) (lf 3277117) (lf 114361021104176) (lf 756688309476966532)) (node (lf 8560118009301034123400) (lf 1026930676673052700) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 127008023044231) (lf 999887084515123232) (lf 127008023044231) (lf 127008023044231)) (node (lf 69826438291503) (lf 8559955861018387841038) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546503) (lf 3285391) (lf 8191345268403510935620) (lf 10671546503)) (node (lf 132504104607913) (lf 1008916279237279788) (lf 132504104607913) (lf 132504104607913)) (node (lf 121510330671253) (lf 1062957276212330564) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 140747018862606) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914654638229) (lf 139648580960286) (lf 129757942218856) (lf 103914654638229)) (node (lf 16711622809) (lf 1144046261780856928) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329693) (lf 999920075568562268) (lf 70925010329693) (lf 70925010329693)) (node (lf 139104127525053) (lf 8560226080294565445652) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1008911880453079196) (lf 123159530176596) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 8523341855) (lf 1112518859862933518) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643271) (lf 8191075019440519381000) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211529) (lf 129752707727386) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11745222791) (lf 3293511) (lf 8781650074967428808752) (lf 11745222791)) (node (lf 4094042157) (lf 1080989265364287516) (lf 4094042157) (lf 4094042157)) (node (lf 1044949476249747592) (lf 936845487502917680) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 141303419363505) (lf 7674566188674247294990) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 101715631349909) (lf 3187075) (lf 8781587036667273412678) (lf 101715631349909)) (node (lf 1482805) (lf 9150422825756193669166) (lf 1482805) (lf 1482805)) (node (lf 6241869907) (lf 1112511167039520838) (lf 6241869907) (lf 6241869907)) (node (lf 2040055) (lf 7231817312605183361044) (lf 2040055) (lf 2040055))) (node (node (lf 86441664369572614550798358) (lf 125355869110316) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1548349) (lf 114361222750288) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 1071984266676387944) (lf 141302345474257) (lf 141302345474257)) (node (lf 9445881521099733975230) (lf 8707908119275567382548) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15369412777) (lf 136354877866086) (lf 15369412777) (lf 15369412777)) (node (lf 70922862567457) (lf 9932529684) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659625) (lf 8781496930589865377800) (lf 128108608659625) (lf 128108608659625)) (node (lf 3473683) (lf 8560136014899087638560) (lf 3473683) (lf 3473683)))))))
set_option maxRecDepth 524288 in
private def p39145 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c40a28fa89f133ff409d8f88a5c31f7c3f3c9010fcd4b7e6598cb506754b760138448a5b7100c85248b19162237c4394fe58272053c7f252b3830a4a4a565c28f25b52b2611b806d23a20b32560cac915821e345654835a56620d296dc28113054b668e882caa5af00dc00e805ea5ab4a8c29e52d38286053c09c8f8ea5a31ce48a852cf939a270c3c689c8a59b15b429452cb87f60b2a964c01100320832963c11f000e09b2962c2372361239e47386a8a587005c10652c1802e082295fc7bf1471208645d8820a57b168431e51bf8b5246fa1adc0d506b54aee4568890919f233c4808890a573132429f523fa39a16a491f47d381aa1f4a95bc0ab100323bc40052b5810e047a959c8ff10d94ac610f82b486f30be41bc52af87f6070a956c00f002e0a3c10652ab8462083a44ec30d0675201e403889ca553058429c52a781ce0302952c01f0206094403452a38e560de2932c4e124c94a861ab842aa53f157c294529d81fa018294dc47124e9217e46f885e8fdf218c3f7482791be209a456c901115913de38284f6a5331bac3b15297828e14a294ac14300dd4a4e0468126a5230cac36285e88bf717ec21f528f82c6078a40ac8df10294a360108064a5170a0c93ed27d00d94a2614382e0a50f1cf4142814f250b18fc941d18b00dd4a0620b8427067549fe17e82fb003549f68c5863ea4f745342b59026a3ab08dc8ea52498b5e101c92488bea4f30d9c4ba52778ad24372421c8b7108549d601284df088d49ce09f806a86b7018c030835b021149c60c5818d067549be10c917ea4db15ac255526b80e2462c31e48d5916e2352934c0270895499e1ad810c81bb037427a52098e020fb4904477f8e021dfa932c72b0ec5498e046801aa4c30bdc05a83510629497e02687f18fe223fc3ee525d864a0c840d5525b8af214f2446c88d091149664378890a4af01b492ac4a524a71fbc43188988e331bfc38c521f80da1fa402787e191de1f8238ec6ff0e39243690f890ca4a3240446751ad8dfe46b2927c35f23590dbe178811306dd4936178836ea497243c4865249920e2192923c6ff06ba1c5a922c50902fa046a921c1d5086149063f9886f920221ba91fd1ed087d48f63af853ca477046c91cc80f0fc948de035843d246b1fbc431887691ef21f447787f4909323dc4244859921e2162919c13b1dfd48c61d891f4a45f088c2f5522d87c648b2903c6ff06ba481a916c21f05a60aca915c6ff0c261c5a914c6ff240d1ba637486450ec1485637b83432429489e10f82bca42f1ba490b51a186aa0f9c16f842c90ab08e418e91a11051213e2e0820e903f05fc18e8855103d1f663ec884e860b0bbc18252258e021ca43bd5223920e2272910c2f707760d343768314a43f243c478423d86961bdc11e482f91c620ba90ec86711eb23dc47a521b8dd21d9211ec23d0e1e23e641788e311f1486617b834d06293bf60988efca42f19143b152158e1e0c0c0d3c84711e5068e0d18331034d20963f3890110493cd677e813b1e69484e376876490d31f6443452118b321732453c8a71193238c46448e58dfe1b9c1a98716900f241c40347db8fb62394354520f908e201a906c5990bd5482e4328847920e211a904c72d0efd21463ed8851063920b643388f71059231648788c4900b03d418e91a11009481e37087169df3051477c52058d820cea78cc2ab0675202e09d81311e311f5e3eb880aa40723144878828a40309f4314863e9147243c45142b98e521df215bc2b7065e0ae28ffc16103c547e68fc80a8a3fb034c08551fb83d608ba8fcc8731007237c40151f7830e060c095876b85f20de435a833a8ecf1dac3568766a3eb0be4395837aa3c31c1406c84c109e9476e37f86e323c10dde17c837696e31bfc8ed44358e06089c2ce85e8821f1ab435f84e8820f043c1928106886310d4190843096df2ce45b7878b16e147ce0b084df0a7147c637785cca3df2b643c78af091970d6c12f4191821a064419d47d386ae072c0864425884a105419d45fb90ea17ec3e988caa3db2344438c8ef10e147ae1aa825f23d30cbc21651e786b21c7242ac8f710a913b637f835d0e39139e27386b109d9479635686bf09c9478e11185eca3c30d7438d51df817613aa8eec35f0e39476e1af871aa3b308ac2cc85e8a3af1b8c38a51d580da474e16491d18fce240442051cf91fe20d28e6c5a90c79472e1a6842ea393053c39e806f0a52471e3f591c591be22c28e1c171238300cc03b483b8fa620ea8dfc43f0fa31f4443851bd891e124415e51bba31a09a241bc901106d46e601991b7853601e28c6d18d106d46d6246858aa3671cf432051b1805e013a8d7c62f052a09a28d6c6e10e3146ae00b80132353096c03151a789e21aa4452890711cd1f463e887e900d921e647f8878a34b005c0098062a34718a431e51a1921e21428cfc3e3057946761268062a33720d447f87e4a33300cc03c519784aa018a8cac7e5232723fc3f8519181f60cea407c8ff101d463e408918d92021fca8c5c8d5116e1fb28c4c51d0dae1d0a45cc8bb1171461e25b84f0a30b1c0c111833a840307cc100801a96d70d5c0e88108958f2dac2fa8ac6a307088c2f44b57867a0bbc1c9830296ab2d542f98b56a303036427a424784b2091c19d517f8b2617620fdc1ef03f6006a384c6f70e11) (ReplayFast.packedGroup 6 0x4fb6118804ea7d717d422a45df83da177c2cf53e986a61c629f3c08f098d4c362e492dc81934c3418a40c38192004406153e584e201b29f1c7490d914f862c982190bb21b6c9efc8c7116e16b29eec289049e4f6e011820d003203029ecc3e910c54f5e9e892c4a79b4f34035538985124e229ead2e100d54f4e1449394a7a34b8403653cf8296134491b53cd8fd21f8402653cb82fa01da9e4c7e523264e729e3c16f26a94f168ca9198a6d700849b553c38cc6236c46e883710fa46bc9e0c00308a94efe122805ea77b1d3c36453bb8ea6193247fc7ed0fca20ec8c988fea773000c03c53b788ce172491753b5a33646ba9d9c4d108794ec61449214a75f4e9c9ce53ad8fce01ba9d5c34f0de60c529cbd3970c994ea601385c908994e9e8ca8070a74b1f243e387290f054e8e1f6872d0f054e862cc85e8a73f16b44608884a73b0a4c8cc539b8f421d929ccc2a3230d0c76464831ca72f1cc429553958cf219429c9c81509114e462d08650a71f19cc328538d846e013c9c5d31f08794e26343824f0b7a195c175820b0eb248629c3c503023d485600f8679049a0b9498282eb0556464490a538589fa149a8c8c10323214e0e3f7806aa70310f49bfc87910d94df60f582bca6f71a1c2de8650a6f3171432a86eb08994dde979887aa6eb1bac3b2537390f21f729b8c6870b7619429b7c6550a6a11329b6c25500bd4dae233803d00c14da606d80df00354d9e8c98076a6cb061c095837910c64d8e35f93618d5a13ac29f51bba37601f29afc7350c8518de31b852aa6bb463c03e535b807a006a9acc7350c7d4d5e14993570fe601e29abc8370c520a4c42b800b04d14d561488082a6a74c0402f5351849e0baa9a7c02b236d46fe0f691bea69b005400b9301061a083c22180c4a69710a40f0534991b2231a9a3c15325254d1612d82e8a6871f94037534189fa223299fc1eb00354cf626d86c8a67710a433f82e8a673052c0385337804a113299ac15322fd172e2dc85cb0d9121a626884408d5321a4354533381f60912990c02326414cc64708662a65f008401e846700c54ca640785032652046a996c4fd0ffd4cae4078503023e4ca600487fea64f174422a532588aa4c3e33192d591c221fa951c01f049a017a948c413261d49be01284df0899493e0158076a42b4c3c02f51df850601b207fc0f701fe0cea8dfc5b30bbb17742cf5187805601e28bfc08d0181245e149826a922b1cb41f68378921f05f49228907800201da482c019017d095e312829b0cc9091612282570675240601587e5232601e247fc079000609a2477c2f925a917ee21b85fa832303540c848ed886e46fa475c6d3242923a637d926e901704dc40548e78de6477a471c6fb22fd176e37d85da8baf1bec2eb45d98df6176221ec4370879110621b8440887f10dc21f44f18dfa13c246fc6fd230d1c3637b870c8e171bdc385470f8dee1c3a3b9c6f90ee51dc637c877088a310e422844558872115245dc5f3169d0c0e1778302860f0bbc18344538872114a435c1532565218e17c92a290bb21ac42e483390d620ca406c86b10191f5643187d4907b218c41e481990c620623fcc8630ff1215e4808856801b240400648a19176228240dc8bb1035230647188c091b3241c47347cd920e1f3245fc907120922de48388be8a1f243c2874089921e022245ac8b7122d218645b88609153237c48a47cf91de1f3a43ec8ef10f91ffe47f87fe8f9723fc3e5488b91fe2362444c8ff11691aa647686a8910f23ac354488591d21aa2287c8a90a1d122644484889107221c2444857910a1222429c88b09111ffe4418488863b215c18e47fb90a60c72044c7fb01111ff63ff80888f9b1ff4044400d8f9a00323eac7d500191f3e3e7800c8f971f2c006523f886e48fa917c021089148ae37f924ea41b1c0c91740dd898a037215cc70105710d761ae922aa3cf1c0c90651a18f5646828eec6ff23b9475e37f91d6a3c71bfc8f351d98e0647625abc70323c51dee380877a86fb0be41be437b85f20dea3c1c7010f051df6380877c8e371bfc38d47178dfe1c5a38ac6ff0e291e063808780812f0bf404b431585ee0c522f5c7030bd517be38185ee8bcf1c0c2f346dd8dba2d5a8c1c703230517a638185e88bdb1c0c2f651818e0a4602279c70509e513ee38284fa89eb1c1427a44f98e0a13e28edc6bb2521184e30991daa647132429c523b826e021c91d8070a6430cec07f830d017d4c7e43787de89bb009c26e85cb08994c7615491faa637061409381df002a0244209842301060aa419d48e1916e238298cc5b10b7e1b2298bc47f08914c56314827d24d54c4e3b78664a6230cec01f8082a5f703f497d530f88464c02986c02304194c2e01984390fbe1fcc43d804d009e01dc03c8453019e0f6c984c21725f94c1e3ef87f3009a01dc073816f03b54c0601c9300a60b104c15782e8a607173c30e530180760cea97dd2fb01814bfe07381daa5fb013c026834910a94bee00a805ea407480c11c52f9a3da18f23f1c8630fc54bde25392f591224bce3f3806a80d3096c033c067001e01a2109c73d0a51082e109801304154bc60c9833a84bb097419d52ef828604e47c552ed9076205a408c90110214bae00c80c4a5d3188c31085990bdd4b9e38887c8a5cb11e430e52e3803e09541094f899f12)) (q (ReplayFast.packedGroup 6 0x1fb4036552d8c5209b2a95c14b00d554a60178452aa4f496421e5525827601aaa91c06100c603541225521905e2212a8fc7810ef60c843568718905b006c93f82250675102e416840a87bb0f743b84b4d801e005c1084b49852a09aa5a2c71f0ee12afe3c583d5080d1016368878f080a1c3255dc0a301e92ae65a28abf157617cc55c4b45969217e42fb8b4496932d342fa8b48aa3b21c4a8dc893094d546625394d300f1545e394877ea53f13f494f54a982fa1424a548076914b1fa43f38871114a10faa63c027298d533e21c94ceaa2b534c8cc55138aba128aa88c02f2a1f4c9ca86d4c5094d542e1f98782aa1315a42515507825e09c403855058e6214daa81c1e7043609a2a80c1e903ce4872a6cd4d90419229601787df10f60134027845506922292953c7e1254d13fe01784fd09fd53fe417884aa8fb51f4949521d847248742d654f9805e513421b87df10f622440268453094a03b42b281b900d648dc3f484f110e21b6c21f531b82ae4c6aa7ac1570a71487645b882a903f207c6fa4405a43a101299ec4e32679207e23c9099103e11fca7a94f9213653f693688910fce53ee0a2806aa9f349bc26f85a10b764284314827d00da1fb43f388d51122190425287310ab614daa7ad08f005e53d2a7bd4cd094953d6a268f32a9e71cc429e54f1a6ce1f7240fc81f1be953be3f3938984fa01b240fd08f103e4e22a76c15303124a4a40fd09908fe207c23c53dd8b7a4f7240fc81f1ff5538e37f861aa9b3079400652ff8b8649ba40fc5f1195240fc65694ed1f4e054c40f94e325663a7a40fcfa702a6129440f806d04e209f4a6c481f8ab63e9c6568ca9005e1fa440f87e11d3e01340c292fea9db00bc04c85f129da1f943f488790fc2114c22a91b1009a033c10c834901ea202441782388c6318c42ec54ed80d601b409d827d213642842dd926ea7134e246fa54eb849e53a614482eaa9cf1f3c3f454e58b764e3a9c4d08f08fe4e2481f418f831e077aa70c75328194e2684c94db2712538232bc7530cad207e01787e50fd2464c43c87e1230e01dc229804d009e0a7414f80d10a920d2440f53899ff6426401794e7195e32ac799814b21364e2403687e7112212942ad930729c94e2613e9388a9cf00bc97a806b094a1f9c2ad9307195e32aca72d31b1d3d538e017888f1126464c43c87e1230e01dc229829d053e034497e54e1a5ee3e9c09b8f32a9bf135c36454dda32a4e62a6dc12f25ed4e269c490a0a9b34dc485054d788520baaa6ac56b02e25346a6884a4a9a71fe444c54d1911e464c92754cfa64e189444154cd8fc622623e6c7cd0ff552eea5d8454a99700bca2654c98ea614da911c5c92445531e2e49316a98b21f444952bba57614b2a61c63d231601b2a60c4a7297f494c03654bd8a06215aa5dc5f5236120fe8c9883ea97315dc29e54b782f201eaa5ac003291d52ce24991e0a9630d4408454afa3264702a56c01500c952ae437843ca9531fe444654a783324a4aa52c251048207ec045833aa6634cc442954a3a726047aa50c7310ca9527e13b9466a93b08c4172549b802a0312a4cc86f087d525e46a8852a92b18a43ff488390fa220a953c43d254e013227fc50109fe114c02680cf29294a9e26492a6a92b10f421f845308aa133c2c991a6a83311cca0c549388fe49d2a48c29b00f5523e314827704d152363148268a91704aca1a8126a9130d0c38554878546466241ac835087d02a60548001009952163ea8877087d520e29c9481899210f2396c72d07da1df2443c8b9110d51fe1fa82e8a8fb0fac09545b58b6a1714364547b805e4c9c9b99424a8f34944a35547791c21fda1adc35b00c151d62e1820e902721f4409547388ce49d2a38c871087951be3f78070a8db0cec08092d681c3038427c546b8c4a18f212ec24904b951a63f39272a8cf18a48e654658a121ffaa31c08d003607ac19d8197055a020aa30c4c70d91517e1a88314a8bb501c038545b87d20de2a2cc7e510f21fb441d932728af000c8d7419f806e4a8a0cec19d033e0ceaa2ac01f006e4672262c4c509ed4e162b09384a8a7056c046812aa8a307dc00d544f82e6142408d544d827e4f54a1252f1832e4bc2901c08d24064a4a286c12b032e218a285c50b0a1a50de26a88a19142221a911c2890415480e0958197286d23a62d688c1113d229610c920311d113c625b84f109aa488c452544b89b6172aa24c1012601511e00b820ea88b18a413e826d233601ba8bfc15b22fd510e023833aa88305e403b543f87d60de2a1ec03302e204c4a1dc07728734654035543790c614faa1ac3eb10c550ce2e493d2a8631724937542f84fa23b2a16c467004a137c06080c701aa50ae1a8810ca85300ac0265427a80e01aaa12c0ef0099508e22a88f700ed50862af8524a83f48d4434541d90061faaa0dc75323594fa637393e8a47705f491d54198b7648baa0bd40523314db600f936ca82b018ca09c01727fd50460be807aa81f07c400d540d8b0614f2a05c5d108a150260369407a46a10faa02c7f328071f9c0365401810e04dc92253ff841208342e38314a7fb1a2c3a98652a7f700842e48289049a1134105820d0de6005c02f80fd02060c529fcc2750c5e01b43f7888ca7ef09d403653f58c5e1ffa9f9c62f10ad4fc62d0843ea7df194432a87530d3d) (q (ReplayFast.packedGroup 6 0x1abc37185ef0c395ab61af8718ad57008423991a8ad53007497d56a78ba227f2aa7c0870536553ab52c5d105462c32a5ac88f2326224441b8293296a57bab51c02b260d5a8606692fcad3f02bc00d569d8992556a44ec04711395a6e0159440ad334fa4311569789fa14a23a1c7db12061d0ab4ac28311d95a4e3728714ad2311bcb47549d85225272b47c5c325b95a362e889d4ad174b1497091dead1310e499656878b421112b42c465103d5a0e40f930ca62f009498b568188de16ec22448958a4e471444a567f8042119c223567da76603d2b3dc565094959e69f88650acef1a4c25a44f3898213ca922c087248952260e5959c87670ecc9ec41a7acca069ca4454a386ce18bca515675811a0492023c047267d59ce0a581491bed59c606c8108acdf1e0490483e7078d59b639187429f134b4c7c4566b8de602eca2f566986961c2ab33c90911ea1c32b32c6d30605598e3d883592359598605a810882cf02d40b354438da6510ab2fc24d0419482e370871490cb075c17543f187e21e023b9c71f0ee5211e1f4837c880f0c0c9058406908b552403547d98e3e0f5442288470fb2492c432890b0ee6101c2b08742acbb473c407826b04ce121c003811eacb71a449a85659a9a65042b2bc7570a79595619a82bcaca71c943b9565182f23f6ab27c02b27aa013aabfc6792afd593613a964b84f240fab24c5a1284d59163739644ac8f0f94217440b868a102c11c435386a60c52b22c3530e35590e09c83672c8301c41d2885f90be1faab1fc29105d158f6a6e806aac7758ec7c6813b204958ee09881451fb158e634587550ca558de13a8e90ac6b58d474081731dad58d60be8171204d58ce3af8652ac6309d414995ef00f6000c0898266ac5f001403c523d82c648f2b16c27d00e14ebe13a93aeac570b2c8e88070ac531b945b848f791ee4c9ab13d1dd09da019a922c17d248a463c03e5625828a01bab11c01f061209441045515aa2a129ab10c2c9068a0b2ab0fd2731e915876030861500bd586e015823726e517962f291fa8ebb1d7436456198ad257a2b0bc16f16895856021801aac2757bcab9d1932ae520feaf7883f05912d263178b48ac231ed40f15605ac0a01e2b07c03d00c55836019932682eb00c40ba8076a4bf00ac073816f24bd582e01584a71122223c44987e723261f840358077009a04bcb04c16f01ce0772845c2792115581e2e885ed13a92cb63c88b2ca587003c96156058fee238433256038f221992987d30f2ba5580699388810ff201e2affc5990bcd57ee0159373894e5334027528f894e53348d84817805e46c49b99326890b1fcc3f3952a8907107494740098906002424295fb06ce205cafec83b04d957ee1b3813d023d208e0b881c31046464c03d55f98122060c09355f7861e0822afac159294d57ce0af8421079557c612081eb041157be1498078abdb093417555bd8c5e56f2af5c5c70b6e1b22af4d2552a55579e1519576abcb008422555e38902122c23e55e18e7a189494255dfa7664964a8455dd86a202ec08555db8432176aaecc1eb2641176e2c985daa9e305e4a7854bb9122223c449886f10f21f84a5d843eabaf1d7c2c081630a794e7e312862d273d5756a8e956c902b18a413d83670912214c40a883b023e001ca96411b8a0604d408d4213828e158427e8212a69311cc91746278b2616a4313934911c5540ea8188e2aba700bc22a55d1887a573e0979322ab9b16f432755cb88c6111aae4c145270714a49c188b2ab8f1bac27455c58eaa193aae1c41904960baaa64c57729915706aa1806e95770d0455d544386861c32022c045288556fe48787e4ab7b1dbc33055bb893217baadcc1c5104a49caadbc6930c4556d601587e50fd2464c3f095b380f201dc027804d019a0f6c10b8349100956c601594f700994bae01192eb042156be11c95ad91f21c3aad5c4b709a956a61bc812a912b225425255a78fce4f92ad2c13725e9568e92a806aab4300ac92fd25f249d567e098806aab3b0d5c217559b81b213daaccc33106420432acbc00f288d56562fc85f513fd564e0d38306a87f04aca1f8126ab23008c062958f8032083aa4dc01d2936017a1c1c383134156360be924eab170524035558982ca030aac3c6d10e1913d627b849309e956162e59580ab0726a44e3838113715606013844caaff0a2432954f1805653c4027557d84fa09e48575561810e558408f52e78ea24b9aabdc163078d55e606a81aa81af035c069801aaaef00ac92f8078aaeb058c3ab853aaae7223c253490f901e464c48755718fce55be44884a6aadb16a421f556b8cea194aab4d3a72821559e2fb89d8aacb083cab1c6af0629558640a87eb00e12d16015807492231c7c5a28743117e244203ec03300f952263699488aabf1f644854a878bee2a1aaaec8591205556e3e8843caab300ac0275557804602faaaac08b017d554e024927eaaa3464c8cc554fa822463c922554d91da44a25a3cabd168e17e45a7554b8c4a1ffaaa4c02b26cf4d9c3f25547850618faaa2c14b2a56550e8e38526aa8313f442b553f80661152a9ec0df01aa0182a9dc41d05cd54e60ab8126aa6f00cc2295535a3224efa458c8b10a5554ce4588526a6cb4d9409353098056461c03b804f009a0f6c06682c126110c2e080830b017d54c613a8266aa5f) (ReplayFast.packedGroup 6 0x2dd44d0894b067606cc01f891f01a608025c0c651093a5c74b778081092e0b94173823106aa10345ba8b7b85da08fc19d80df01b608025bacb7517022e0c40b8b7a982f0bc417795da97d30dfc62d8be92472008c60b808d02b25ba4a53843d2cca317a41ac2f105e6466c317883504dd5c962c7853c9acf359cb678c0e82470f0c09183caa9c71c0ca71571dae3a0bc42de824f0c9e0b94156886313715c762de93cf049e193c1dd820aae2b0bd4178971500d61f943f3880f11220464617926d1849347617a813100d61f943f3880f1122513c24d84a71a395c560a28131185d5c2e3af816324b52fa662d96cf17d132de07c92d6931326242538891112e20dc4709719214a328c65b8d6d8ba256f24c4ccb91b0635b413c876f13115bfeb8a9098adf71dbc502519b85e20bcc663827900da466c13356f3a70e34cab77c7d5179a10ec248849725f211dca2a56dfad12223ab37c43f2ccb4964a895653861e082ab21c4a7184957c62538c4eabc30bc417782eb2bb70eac1dd899e8fb31e243ec557584f2590aab0c2852bc110161a38404a85b50b493a5531a44a59ba91dc5092475522609b9560a90b0a24b7951a988ea46a20d3c343034d002600580088617007418553cf8d0e53aa97cc28926f54ae621b93ce81130bd404447fd85ea1ff2475c2ef11d546ae23a91aa9ad30f94a444cf98686599263bc01f2be10f661ec9652974b17d4aed4b978b0655d25c6d2f9087d214e3d7922a81bb1c1406e435d8dc60d723eacb97086e0bd417987d510a609c4145806d171a1f9401587ca90a71f545cb843710a65bec3af8b8d00565b7c6a986530caa19dc2d08d68971b54c45c648538faa33d463b85a110a610dc17a82f3290a2e9263bc7d519ea10dc9ca8d5310a65bbc5d247d5972e0a345cb87d52df61d7c3298cf90b421f5421b8d690cee354cb6f8033091631da6b4d531270e31ea67ccb972e3a1f5642987d497ff04bc95c4853972e1d7c145843705e20bcc32a86530b421a3433c8d53054618bc1378839107621c43f687f710a61104035807b022a1324b5d970e8fab33d45ff85a10faa1a349c38d168fab33d45ff85a1049a2e5c14584370ca648543aa8c5b1ad21f546a9938705465c2c01996fe8fab33d424a848f19f2345c2b787d497ff2e5c1458cf517fe345c346865097ff33d45cb828b2e4a129c44887e700d609341059215061e316c09f8bfeae4b0bc41798679094e354c44882a32e4718bc41b826eae43354cb8fc2f105e618bc136571dadf65c6e3af86548fab10dc17a82f300661f54252548580565212b8bc76f139b28244e6879514155c269c38ceca42b10741754b97972e5c2463b97171951465e00f919698ef54c463b40c98192082a5cbd2152e1232a421b82f505e609e403687ed0fca20ec3e597190056354c24a8b96a42b0a2490a57198c5e5c1290acca92e124854b8bd715092a354ab8ac2f105e609e4317806d2e27466c1365711807a11ac8ce521585da0bc417982ef16f609e403687ed1076218413382a31aa64854abf8c490e62050c1d2570fa70e3092b86d259087d5c2e17a82f30f9e1fd403c55fd8fda18bcafe5709995210dc17a82f300661f2c3f2827900d95bce12d8687003e16f410593d3041a07ac0f6864f0ea65c2400b96f2ae1311b42f79707a7d2186ab79d6f300c95c1617882f304f209b2b81c68704b611d403382e505d612d443283e32b3a1edc329570181aa06a2b7fccf90916345ab7ec5a10ca95bee67a953119115be60ab853cadef13241d287310a7d5bce9158622a56f0bd417792b700d554c6a98919b27ed5b8e20182caadb31d7cb5d5387aa3a10fa67ad38719ea21cc40196d917fd4e1e67a886d101e4e1c6148cf510ee1fbca7d886d23265b8c6a98c55268e05bcb78c2a300f5520612a806699eb5bc491c96f519ea520421e56dfade63202a40c4c92dbd33d621b814529ce00cc67a848b29015bce17a82f32de5197632e8554a9035204b7ad6cf17fd520668792392de230a4a7e8c5529025b72b6cc4d12db15bce3e787f5236d5bc65cf96e31aa610dcb77c2f505e600ac3e787f527314e1e09d9386ad7f09fcb5f56ed82a6061cb3a83e103b95bae1468650adc7123cb7156e98992031c1878ca8adc7343cb71843705ea0bcc01987cb29ce5b9e43696e5911e10f428f84a4adc7125467a56e182de4d1a91cc13b2a4a48e49c356df98523154b6ec01d01fa4cd29c3c2f505e24e1aa73c2f505e6539c035565f803e597a432c47500d21a4c12d886509695b6e0c3841303bd460e2cc9182adb30bd4177814b0155460e2ff9182adaf15e429c53bf811a04ac94983eb003a03f4afc93bead9f0bd4177952b09a25b3aafbc0232bed5b56a0f952aada703fcaab56d18b8649a2a98c2f105e60a4ca9856cf82964ade95b87e8ab9f10f4ae7806aad9b10dc91b4899886e0bd4179802b094e1f563ea8898ad971a2432956c985ea0bbcb63c0ef014d5b160ad9292ad87119c91756c188e248baa0ed41d014d5afe17882ef02860fec1cf56bd805e0132b5dc15d0a7d5ae60aa8371030e0492999d6b900c24ccc03156b9807600e48c8824500cd0ed61d583b503b15ade0c48155024d5ad627e954491df15d4477529d803a4a72b59c0fd254523de01988f72371467600f919cad6348d499c56af8e32)))) (q (q (ReplayFast.packedGroup 6 0x2a9aaf8c0d5067557861869556a5970a0496555db8ba22d2a072c0f901160392099c173026556264709230aa6718945c654a18a0604f440a54518aca49eaa03c3e9056948c63179230a56f007c12892b6a55f0064104489d861e5622099c133255d065e0ad96c5011a031c0c981971139468e13b91a2a7db0a54332538b81aa024409353858806159c0e15361812204b2988c5e323f54ade18682088283050495b52eb811a0564aab52b789a24e1291cc30f021148c614a8662a337057429d503986c60f22818c14303853fae1ff81c29f1f050c0a48f149dfb00dc77cc01f24fd202e4058ef9027e052c7c74ef990163be47834d83840e51426b3c20b24420baa69cc2f705f60842699c24b061a082a68ec02927da4b0a68bc143027e3bf20b6c143029e406a069c16d01a605aa663c13b191a32c68e38070991b140c09d852898e30c3c6384c7384f237fa638c15f18bf10741e54c5b830a04a262acc550272053c7f54c559f5e04ec8554c49a006053c81a4c3f89a254cc9d94c3d830a21ac0ab81270252005404a8c2506f2218c9b04c2f80e248d421e4c2982720d9cafe8070984b0ab40c68082983f15742b48e3c84b3108c12c82ea983734ec2688c00982f03f496b4c0f85161d7c3274c03ad624eca5ffc55d0ad240e25f6d03102963c6a5f5c037003a2fa623b806296fb0a2cb194b7b828a4e124d6c02f2975269e13c8dfa931309e46fb450d811a1434949494bae1a59ea48fc30f25d6082c42fc0e70462014241ac4fd27e9207607794250002029a3eac6872b991f3e01793268367092c0d9473f85ee0be41e446a785fa0be409540db81b60354aab46a38046082c10882310032555c06380e709924e2c02843a18aca15bc8b5439f8faa2f3403f827100da12743f6883b2e410c6e2d0864c80ff1f5403f8bcc8633094402f407f892201fa177c08d02b20bba178c08d05df008c18780c6830300dc94e407f8302168403f8c81280e4fda0c0c07f135a0604640831b063209fc03687ed10c2195413f82f105de1cc43a983a5074204e41fe8c3c863301fc64083190fda20ec48f82f3235e1274663431b80fe060418d8c8105e20bbc0ab886b073e09fc03687ed1076218435181492dee4ada351d719093a303a1cfc9ad19510c6603f8318863726b403f8c81195209fc03687ed10c25afc62a4319923e01b20c0c8350f9e20d44d6807f10be060491c8319183e09fc03687e71122590a18cd6cf10d62fb4a50894a830306b43ea831b05ea1a9c18c86a305e20bbc31a8cb104fe01b43f687e510c2203c4c48c2f0272046408f83a5073e14241fe81810e7e22fc40e4989996209fc03687ed10c20bc4177886b18060524a5083a490bf31cc6448b7d17d6053ca7689a700d520d64d6807f106a262463d9099189e53ec42f96be931301fc4d694a1131126b6b8d89ad17d201fc5f58b7b0c5e12746b34beb97d65b3c6444be980fe057c4358b7d00460c3c1088019018e2e0e2648b8184ea556a5becc1b247232224d6d71b13592dee17882f304ea5c4c9fb49ad80fe26b468b8c4f24725b3c0a28c2517f2056463d8275125526b669c92392dea30a403f89ad02b2529ca7e8c5f16ef544c5bad25327ed26b6b678beb187e0564a7d94a7134f1f9c64688912a25252e17882ef1295262617882ef106a53f461f8c41129709fc0a79640923f09d413c8c72906b32c46448c5b04fe5afc42f806c8f9f345c91c96cf184a21ac5fc43b5830e011c990407f8faa01fc5e64081845646b430d407f810201fc34686790f9e5bfc9c385a100fe1a1cb77843b0d1a0ed424b847b01021a2c48f8321106a0fac0418655169a1cac37692310eca5b1418a491f810201fc34686870cf2125c3e796ff0d16126c3c089888f9f331c69983ed84f253021dac08100fe1a3433c829123365bfc148919b05e20bcc253972311210206040849700fe1a3433c86872dde0bbc3e782e116ae0ed448f85a10c8a07fcb7983c31316269c32f83ed1359247e21d849708f620d41f580830caa0ec45a6483585e226c21dad6ef00fe1a1c33c8081092e1f3c170823116ea092c11f868d05da0cec01f808302de2dec0c581930caa0ed43af97148f9f020424b807f0d1a19e434382ed05be103420c841d182e0ed468e8835010619542d095ff2e1e4e1c8fd819316fa0cea040c07f0d161a3433c86872dde0b5415682d7052202042d0849705ea0bc417984372de618bc13788390f9e4e1cb84802f17310206178820b11ca020448f89b712ca26bc4dd89bf0bf21e3c6c1491f8762195241ac2ed086e003c00b8029007e0104afb820929ce0c2409f8b7706750ed6af8894b11221d7c3f3886f00d62ffc21e41b38612082a069c08d025901fe03f88348103126c3c0407f83661274b8e96ef00fe125c17282e7046210746388c611712205c624407f8922247cb77971d05da12740d9865105520ab417882ef046207fc125899f0102125c5ba807f067658cc32982011296034c1da494b97d2313a0d9c1b3106b0bb424e971d2dde0bc417786510b4220d4148849705ca0b9c118823f03fe092c5ba899f07c22dec98841b385da1274b8e96ef1702125c0d982e505ce020c118824b047e103401f8b75067506ce5c08651093a5c74b7781b3123f578432941b3855a0aa424b82ed05de08c416981ff0496) (q (ReplayFast.packedGroup 6 0x10a421b97ad2f6a12d417582e9050e0a442469795016204bc0ab80710fca372c31494a328ca37e2bdad3512f565eb403687e523261fb441d94c11c420a8c9dcd3b929195eb624797acaf5f09f412793510d2210a421b97af0b0a12d417582e908ea0a1c148848f1c5a38946fa86251806528c0a78db71b9601c4a7687e5265a389abd9c16f03bd5ebe34884292f5a4d14af68291050e530484c97af22495ec6236960eaf5f300caad84c91eb2528cb6e8fcaaf5b530470c57aba6a21a44bd48585096a11d46d157a984fa55e2bd3c6290c8147fe07e91feaf4746449a955cf850e0baaab0c14f2ac14d46bd193512b9e09f4015806d0fd21f8402680e70fce2244438955b099250242d084a72e1e008cb9a933505fe0c3c84c91250e7a55d47e555cf84fa573abd2c5c10dda082abd1c27d2b9e10a434897a18b065e76bce806c968b05bc1488b44af3f05bc0ee4ced80561fa43f087e5232633b467890ff00ee461cbcdc0cd07b60a9497e565da73244b2ae7d3512af301b43f38891094e3b1aa51c367027259749a153518d2210a42c2979b26a2528ca85c7e710de573aa51c02b0fbe1fcc0279187046258fa9a8c69108524d44348979b091a123c2c284b500965e543ab80b1025e05840ab84371dba3b5c74f8e591cde021ca5140b18e8e1a4421481df03c614e4a8580d50f8e1c4c30b810b05d20bac05883ef076604acabc55d18fce21bcae88070af37123cbcd56178522585c0f0579b8d2210a4bcd935184e24d42bcdc6910b0a10a4036979b2f3b1f943f4802b23261f84027804d0462039c17481e1052201d60b78074af371a442c284b508d23aec21b8edd1daa300c72c979b0fca21b4038843d025e04ec0a784c91cde0bc474f579b8c4a5a24aa58ed70a0653b47375799845220b2966c14525994e16098817327094b3639a92ccaf2f300c88157958a6e14f4264812f185d1be637c86fb0cc15e4e0ae853c9f0f3e1c2689174af1337042688e36a5d70c3c975520382b6480ab95c15b0a7d5c7609b806a82ef05dc838827d02ee530482f55fd887e10f42d0972a8d5307946144177af1a44ac24e81772f1a44b4141806d0fda2354a3585a50b561f9441d88e11086344c0d684370d52556aa2bc13728ca4d0a965c49522591d0e24d85392f1214fa399d6c51f8505debc690192256477c3f487e10fda20ec14194092ab61684264849d225a05dc70c87331eb21d0c84c830f28ae5cd23a1d12b225a40648ef87ed10865c72399d1df0fd21f843f6883b0506515ca124177af1a1274896912b0506502447691292ab6477c3f6883b11aa09543998f59257205da399c01f2bfa44aa0bbd0190506477c3f6884311aa1894aa39793009616942d587eb104e218447087e51a1e344c21b813f099a126c89385070ffe23643a181770e664b2abc9c2952dc55a5e2b09696a3371d5c8cd5791806e465abc7c3672cb95e3613a94c0af170a0ca6054a782b6529abc4c7570b1d5e1e09c813120015e1617f820aa39b18948e6450b8a06142abc1cf5d28ca3c0abc0c15702510eae1f083ab10c55dfe0b0853a8a8b15147af577d82ae316aac4c14b0e6a4a1255fcabf0099151687d901f29963872200c237102d0a66ac487ec82f707b400d417782f605dc2a885450cca0a643fd840101e20712399c3fb037a03c405183a70e660b3446c8217105608eabbdc13f02623d740cc8f028c5b0c2419d45078c5a141c3ff4a7f8bf229faa27c131289d4e7e3989200a3a7474c8ef462b8c564e7a403c0f5100e56aabbcc34d06755ddea778890aeeb1684a0455a7a70e129c2d088912b4e0832bb9c56f09555dc604784e4aedf0d9c5a4576d8c4a198abb5c62917195da624d8e26aecf125c23b425da322097402f57658e0a1c042ac428185021cf4321576383f2030a998c62f26615d8612e919100cd5d7e42b88daaebb057c18780c2aeb70d9c5165759830a54e2babd66b062a1bb429d56f5806e007cb7a4319803e040c18c575587c610b2ba9c509299d5d4600f803701fa5bd624b96f4ae9f49c424e808303c247b61f182b48c8310fc8f68640ae9b1894996574b892e43d2ba4c37106755d1e148948cae8b03bc7ac5743a84a3d62ba0c43710f213fc3ff573f8032555ab9ec62510ad469e26784cb234d5cee3df8430ae73271c502973787ce1e02b9ac04d009e039c1189590ae67008c0cb55418aba128caa08890aa0715ac83548a791be229ca8157318c525a222aac1730a1215529f0c02f1122223c44989ad10de21e43f0843d087e574c9f0804eae5f134481246a984ee5c7c354459f83da167ab96c6292a8d5c761fd971cae571324ac85729a2b251947ef57278aba377ab91c4b7114256aab90c6250c7d5c7614a827305954f7e063801904212afe04e87ca8bb3164c9ef85d88d53189413b829516921ffc31f82cb2c421994391838509721aa455f5719a98a59eab8ac7690f855c4e2848814ae1f3d649d99124abc30404af0570d91aa190ab84c295132d528e28494a2adff0e5c0d356f783ca5232b7ac06126da11dab79c03726d95bbe17b82fb041d5ba69369150ad9f4ecc8a856bf8ba248c2b58c2f705f61acc36285cd041d022e00e80f901160302b32c25104820ceab21c36304dd59060ac812aabfb09dc8d191af0b420794106820f061e0a3a161c2c70586) (ReplayFast.packedGroup 6 0x5a661d8812aaba3006400980c6ab231f7c3f99308a957156c252430d84fa0c32983c4c929564c1a932c2f705f20f027c3c4a729a601ea427c149029e3dea186d2650be202c4127830d0d265e5c247884f1f0e38bc03697cb0fca039c43c95912d32173c234953f22193e1e717806d2ab61f94ae888871f0d574671782bf0b02122cae897d90fe64e62bcbc24f061a1a4c1d2926501620afc31a848f109e5e5cbd587672fba5f4c6638df4afbb428c2f887371c5a01b44ed88a508d2442abd5d69d2f995e5e247824f0d260e9415f86352fba1d9cbe997ab00da1f948c993992f2d213e349824f08ea46ac00f9711232e12d495280670076075c17482bd06664ba49f4884f0e315f762f88581096a122c23a97950e625f64a41c6250c7e4a14468812f10e2520abecce2d00da229488557d38e6e280abcbc5f12f2e5eac03688a51406275c39a846921215f460469320af5737dc6018db0af2f17c439b97ab00da22944ed84692f2e3d42bd5cdb718063892abcd73f2bed0e8e92888370c7e09ac39883632af50c36a6080b1225e55e400f830d298219f412783a32fa2426420e828705c20a44be997ab0c4a54cc2d0820d03ca5f6431f97db8e6a4492becc8cd239e5232be9c24f2b9e03f43068068afa3530433e912d2ac244921d1c24f2af2007cbd8830d298219f41d193bf0b4254cc89653bf850e107417081632cbe07ac15e83ef277e077a1d1c24f2af2007cbd8830d0cfa0e8c07e806900be183496182dd23fe4efe2bc849e874753049df9098861b093c1d29265016255e4be883a3049e0c34be957d7a9463f5a186c3a52982426418693bfa25a3d6478cc62528fd0c361d290990e6e007c0b080fd25f6017c2648015007610f443a887711aa1fbc186807102725c847ea43a3849e0e9498297d12fa6530484c87371a2a344431486410b420e8c097814902723d647e5808d277e57e401d93208747093c00f97b121ea344468a83a5213201c41d187e51f9621e40ab95f92a7e3c642e7805f0c36005c9f4820eafab058497d4f19803e093c9829333020601548c88f1926215f4ea60912eafa35f44a6090990e6e4494601814f00e21fac8e2929f224e3d641d194ed1f955f468529155029e01c43f38891094e44ba932c27d24ca5ea2be7c0fd00d151fe39b814925090e8e03887ed10c2528c1b3829128fe0e8a186c0fd02c2555c18691f72d894996349824f074a02c431a92652f9e01c43f688d51dbe3a7c39b848f2e423b72be7c43b025e5f3c2c085390a7a1bac3b186bf09d55f3ebe78e5118063a82be7c149029e396a932c693049e0e9405886351d3e5f3c43b87ef00e204bc09c814f1cde3b54a2985812f9a499429e57cf81621a4c12783a51dbe3a7c39b843d09925f3476a814f2f835f0403857cd8b024aa2abcc27d2af15b4e1f496d2af93052403856998fa210fcafe85a12d3155e605894c12f9255e2be5c06d25c250a2be4c24f225e386403697c50fca1cdc8c990992f8f1074143918705220b821dad5f907695f1603697c18fda5ebe46a9200af3b15cc03657078c4a49f2ac8d4092ab6168426497072b21573e1439652876b05840119347011a0ed267ac73702724a121d2c41d2b9d0da601e919c81630da4058979d2f5e09f4bdf846b0b0a1a54214824d2bda0ba41438291074a300c67a85a9087e21b443b91930fde01c4097814f03c6077c07e816f00fa3cc267ac291213e300c0a780710fd221c421e84c91ed6528cb6e8fdc874b10a434a824d05d20a44af682872f7e11ac2c2848f2f8216a421f887510da21dc41d91930fde01c409781df074a05bc03e862904d633d484857c1852216148a783a5025e01c4be0909e874b16140f181df07de0e92be0c7e910e210f4264853902ae528c7ee57a1a4fe46421d2c3a5091a1d443a3878316e21f1aa37c877025e51babcec0b104fa5e7235bc6b70b995e76476979ba98244a2b11d6232f4533d61c886408f9300f423b4075af3a09c417582e704620a4403a4369af5e5edc05887c906d1331ea6e806c910f464c9cc47c98cfe1a54a1782bf1a4638746939145271215ce01587e50fd2464c3f0807700f25e6c02644cfaf82078a1b4c0b12f6e5ebca178368874b1f2429d436984fa0da203ac02b2c9e013c09787dd03be464c03a4369af4210a43c283690b0a5e747144369980633d40d68e1d1a4e3d7c036802b00461fb43f287e92ab6502443087e10992133c26585a10b4a0134b9a80e705fe0c3c99a90991fa2053c39e83a5198e243c1b488870ae555d6aba8fd09e334c1478c57a188765e84be1d5e32f7d5e862148e1d2f4244cabe0c0d503bd5efe34a9350af7b189491f47c9ac521f22bddc28718e15ee6151934aaf6f09f4a6056a1a30e01dc026829d053e5a82a22c14901460e04026800328895ebe05897af10ee1fbc9c457b58902275abd7d56d1db15eb689284d11eb15eae89b8c031ec5549e15188ff00d94ee6a518fcaa6a3161425a534b80da1fb43f2883b23264ee2058c24f0d2210a4058827105d537e6a9384a681635ebc2c197ab0d2202c46fc92e788ea12d26fcc4290d2257b414393450522093c00f97b10b0647fc97394c1213237e403881491eb137e600f87ed0fca1fa441d919310e2523421f81e521ea1684107807d28be05bc9a540b1af5e160c12793510d22))) (q (ReplayFast.packedGroup 6 0x349c6de87030dfe11e43104dbd8162061421d8c3d1b7a45f617e82f9025936f6058886b055a0aa419d95f928de5c3a693c29127712b7e1938ade99eb093c0588291038e10ec21b8d27074a33d4852849b298245046b08c3d2271358641a814f2685349e1278625038e02c421b82d1171a1684964849b1a4e573ca6091411eca300ca2b91392eb23f5a693c0b10522071c67a90a52eb2558468dd4c1227133d685294c12fad2c762c1931a95bf1c4c23c92e891a710a434a82e691a3054cbe841c7816212440e380b1087620e4058849d04fa5edc0e388d111da4512468c1c72f6e09f43c286350d2e02c421d86252a6616a424b847b15ca0a1c84c947f19ea3d7c4358fd0902b142409c881490735d9ca2a479b8e6e5c8231fc28703650e8e2d095ce872b0d2cad741c7816212440e380b1072a127412d8c1704fa300c7b78735086e1894b909285119a23443ff88710a3610f21cac0b1093a10ec0e3827d072a357c23c87350a221e1431a83a30b0e456c2af8b4115be0a1c3b343a3893602c21cac1c704fa300c1278735016210dc31295332ac25c842d094c1119a126c84c932d2b9e3d720e3c0b1093a02c4248827d2ed6093c058843b0b420e5401b94552dea007c61280fb2dde22a430081c7263a356412e41c7816210ecba896f5006e093c13e86250c7e071c1d18f81010642640c28d2687471894127801f2dde22a407d8037184a0a4416882a905ae1e6c989825d11b60e8c68d41c78162093c00f96ef115200dc612849b1a42071c8c882a91f0118fe058824f003e5bbc454803704fa20e431f48a9806e3094a71919105524d140e580829073189405884371a46224444b888f24a22384a32972126261cdc1488f81010606147d3463f84fa02c431f81c7816200dc61294550936093c300879b010647ec0e681c7107253cca41479b806e309400f82d10552082c69c91910d56517a31fc037184a007c24d824f050e3e0469c82a91a8246421cac27d0f36093c0588395074a10ec2d0849b04fa1894a6090990e6e51fc31f8dbd119a1dbc44586610b9e125c972439584fa0e543cdd4c122590e56058824f04fa168421d87850936357c23c8d611f021894a6090990e6e51fc942863f119a234c44588a91b7a1dbc33085cf0c3e1c1c9f4951f0f360e5458e4dbd9b7a3d727c0c41d251136f643595cf1f9e33d484c4d618f0a0b4415682d704161e0456b93e915d21e3c5734d5f892e02c2693d47f19ea3c0a691c563094530eea0f9338975b1894a6148fd987230ec19d48399ac2357c8c848038e6a5c82056c873100602b235bc01700260182244c4890a57471429546418a124e4ca004461849e007cbd84311807a1182186c6bf0ec108563b79604816309f447686b7091e1adc10a827d0c820c340589163107223f418890b091fb300c312947f214e1604a4188758e625e5241ccf811e6e1cdcab097e91ee91ade13e830d2f350c46314947e842b09f44768287083a09f4320830d016218d441c8215062204bc0b180710fda1fa441d8871087e168435b8bad049a597c17081e52e8d1ade691964f0d0208c41d24311842a20e4143841d04fa190418680b10c6a0c4412697112bda0b8434082910d6e21d4601911122de00cc31295330b42597c96181e5233a46ecbec97b290eb3e047c18f750c5254cc39a863f0b422334b2f91cf2ded1ade10a841d050e0c44af68681049a0b8413e85810356077c39883ef057a07acb2f85a12f4d0c4613e841d050e20e410a88fd0c820c346de8c031c66123c2c081ab1c821cc4a41421590720a1c13e8641061a02c415f8635087621d46938c03062245f410a8163298244ca188c287083a093417082ab055e53041888d291a4a1ada8bed4c11c39349ea608f5e842b10dc015806d2f965024aad87e50fd21f9c2d085ab0fc2224402782310692082c4728d2701422afc51d82152b5d349e2538f5e9a4701c43f29193050e1074be5964f12f2039c11883a505c25f64b0b4bad9b7a300c71948fd80da1f943f491930fc22d1243ac287083a0afc31a86972bda530470e8d271a465e748a246b7a322005c9514311803e0934b2f820905ee0c4435b801f049a588a419c57300d51c3e5d68bab067506ae20e858103be0f1cbc983eb0b02133c0ef925b0355190618680b104fa51c4476917d0c821c3c24791468e1f18a421b806d2ab6495c3f284c90ab61ffc28992a922e119068be8641298220cc387940890671cdc24790988e1f1c3c09797c08e1f530432080230e1e38a412692fb099210f4bd788748e1f16ac15f8635086e00ac03697cb2ab61f943f480e709921f8406193350182013c17f88e5010a0d243e58215047220cc47e95752f9a1d9c3878a06aaeb55d484c517d8c825c1cbdc917cae0f5304b8387310e6e1cd484c90a72fd70584bef5707ae0e4582bf4c581290551c613e88ed10730c3476c4641883a0a1c0af830f18be0f043988363004618a432085a1042200640f280c704da1324a388838afcf32e465e8271094e2244447889310de464c3f0843f26121684b2f8dfaafcb008c07e824d25824a8abf1c3e905795f86312863aafbf160429e484f909e42925a2c02b2852013c073823103b22d1417057dd8e0219c2292c4fd0a495f662598696afa71e5c4fc57ab9cda04dc72b579782de0462abcc30f2af1) (q (ReplayFast.packedGroup 6 0x50a2016d42f2f6e00b4894433f850e247a180c8ed056302c481441b580da1f9c44887e523265f2c92781b5094906f6011830f2b9e57dc00c81ed23e2031a0cec28702ba03c6964812681d303a407883650ff50666ae7945309b213842d9819786ea1b22016d7b71c325edc217827d005a0afc2f8806d114a125c24e90fe805b10bc67a827d281201b43f487e12f6e065c2f8824f0332125c40087ed10761f942d285ab2ab60afc21b86250ffe12e40ce813f01de5134b64881d00a2000c017802d067e09b467882390e4e54820ced55b086e01b43f286250ffe12e43f4887110021f843f6883b281216942d585a12e3e06749968507037a2feca1b41bda8ca4cb443c82bf2b9e42640de95d30df60c020dec73321ed067687c802f09e203b40264199893610ba0cbc24f00da1fac8e288270fd220043f0955b099250242d085f1057e05bc0cc819d0bca426415886590cfa538c0de86f5224e084c4528f5900465bbc87a819722491bd60a1806d0fca203c3f6883b1abd0ac60b7806d0fd6471441387e910021f843f6883b0fca556c26494090b4a16ac15f8437056218a4b8281bd0dea34dc69a913f1ec6084c45291372e6643fa37ac87909920afc21b912704260c0468c86f50df62dfc5fd97332ba633c22f2c24f0fd220043f087ed11c21f942f882bf086e0a1cae7863f0a32347410582f705fe219c7b285e5114a3d8c7a7867d0bc2313c30d45e597fa3d74314978325e256f42e7931c833b01b43f487e10fda20eca0485a1057e10dc148819d213218a4b82948d04d6000c0f38365009a03b445442b1828601b43f488010fc21f9440787ed107618a4b8287a71faa309c1808fce833b0aa4148806d0fda20ec3f282872b9e18fc1058629291a0bdc001944d17fa4bc4bc1419982de093c03687e910021f843f2880f0fda20eca0485a1033206741588b8d1b790676a0485a12ab601b43f2880f0fd21f84400819902de1fb441d85a50b5610dc77e8d910332150412782872b9e067468e820b2ef6179417f881d17f22fec7818f6310563d3a77ed4090b4201b43f2880f0fd21f84400824f033205bc3f6883b055236f60ce8d91a132050c6af44f190f2574c37d84f09abf1e9c7e5419d8a820a1cae7863f04165dec17b82ff033a20745fe44f190f21894a94974109e120ae017954b289a142a180c143265a1ffc283850511b21f6c415889b09aa03bca26881d00a200b418082389abb04c409f8f029a4f21e43f245198d22146268dc2872bed33d6bdb80b1203133b6bba95ce999316849c34c53a89a3d420dec13f01de2074a2281bc989f0a1c10582e3083e4fa25c6c0412621219e09f881c8f4f0d9ca9680070231146620f82e2885f5edc70c97b70be20afc21b8ec7005609f4be5806d2812556c3f285ab232610bc3d3944d01da510428c88a521e914663f288792f960afc32c862519da54a43ff84f10a325f123d3c06d01620afc6278c5320265e74452442faf6e02c44338ec704fa00ac03687e90fc2013c11887e5232650242d0965d0cfa178417282e90ce2186c14387a707ce0d642174ae9ab9e2b7e43793f0835f224444788930fce464c3f0806b249e06bca1447a78bc219c43d3861a91fb1cdc1ff83a69153344c97e4867af6e3864148827d1d8e24040364791ae8a4062385c76d259e1e3c3c889ee838f14d43b4418b849a007c5f440b1838e02c40c5840b8876515424b83d3892211da0e3c0b1031600dc61281c704b60f4c041840b2f224db477e81cb268a18048fd8d5d2321102e214869126890f4e0c5825b016200dc612849d093618d415483d32f224db41d2840b08521c2c9d28583102a3bf48c848158d561ad438097148e17007c37f86112dde4642205c3d3031602c401b936d038e0aa413e8efd04b600dc612849d232222a46c885a12a6510260aa81d887a702c4154818b04b600dc61281c70d225e449b6801f0632183407d96ef1aba0cea0c5c0b1093a02c4248818a85ab00bc90f418b84fa0b540c580b1057e18a491f8e4100da229424b911e83170b5413e81c701620afc2f8818b049e346c204418b8be20b5413e81c701620afc21d82a9049e102434883a51abe2b7c058827d05aa0a4415482ad03160afc0e38409085206b421d847900da253c4e089670fda0f4c205883b0cbf079ca46418b830a062c47e94a31996332493844099c9201b4452849722450b56058849119ea02c416a849704fa5ef431281c7035a0afc21d8d2708f610a440a837f050e3e041738ad7159a2d5c1e8840915c62e34433865f0b5623d457487a515ce0d1c38548158162126cbde843b086e205461e94c12512426240ad7bd086e530489d9099102a3f4267ac0b109220b5413e824f1f0233d468dc4290d220ba267ac0b10936071c21d90a519ea30f44358d1b180653047b24cf5886e53048a088151fad2c760a781391f990b56058849119ea02c4148827d2f7a071c21d84371a4e0b546af847b2376530484c8d251a5236f424d8b1d251344ec6b09132a3770a1c5724dbd8c4a530484c94a3247e3f4216ac1c704fa33d4693842901620aa431281ad057e10ec16882d5171a16a424d8d5f0bda11ec5718aa315ae086420583cf07aa2b549d18ae89a4f18945c685a92982451a67ac0b10922093c05882a904fa10ec6af8cf50d220e94a60909915be) (ReplayFast.packedGroup 6 0x1f8c32f479b84e20c3c433879b1d0a37846328c612b221f9c437806b087e04bc2d086a28f370c3c138817502be31c420e83c124ca229c3aa875f0f361cac6d48bd90d461914af582eb05ce023c11f96d28f371e6c70e9133085e260411887df2c9e21bc09d843d1fa21324178479b82be0c3c47685a1087e21dc43887e3112612943cd8981885e08c4aac48ed8d4638a2453c2711c7e35dc6bd8eef0d461684a4c959090cf0c3c1388175049e082c2d085bd087e21b443b887123261f8c44987fb10c231b46f18c69261121861878023049e08240f5815f074a3e0420e83c10cfa5f8a3fdc175094e3b3a3d3d429094a01dc073855b2f3d1e6e71985691c85197eaac949d230d150e13287fe83831ae427241b38d0e2df20bac301092209f4476802d06025c442a1827d038206cc32f814300e21fb43f287e91076464c43c8871087e10f43cd91070c5205d23cdc1c11db1197e75190930c5201b4a04955b0fda1f9441d919310f205d22a1c0b1038240a2180c27d038206cc18097b72132050c03887e910e210fc2d4912889df0074031944900cd0c0613e8301038306cc01680b104b6007c3d381c10d2611d48d4806717f200ec01c83f704e20fe4bba95b687f30d7c08443f796fe0b9417583e3084a56720e0c7a7005a007c12d81b3016210dc430849d033e5ec407397b7047a426414280710fda1f943f487eb11aa20ec4388827087e10f42d585a5225a43d431497052a961e6c25c90191eb2344c89786910936449c28388d910ce153c27783f70a8607021fbc3f507f20fdc17487fb0522197a433c629050a01c43f488010fca21e43f6883b08a6000c000826d014e0e2c9424861836602c4bdb90992f52406414288a68f4f00b400f825b036609f4bdb886110ce127401b819f2352040484c814300e21fb43f487eb11aa20ec43891c5087e1684b778981225a1e6c3d38c2729c6126c629808d003607940f5948d25e24d52629cfcd04263f3a613c6912ac244e24c0c02d003e09f443081b32f6e219c01b91a92132050c03887e910e210f426492031f961e9e03887e5101e1fb441d94a3278e1e9a433c867091e219c24a88612f6e09f42f881b32132050c03887ed0fca1fa441d919310f221c421f843d0c523b1c0ba90f490cf00b4433869308ea275a433d7b7225a09f431295272f512186bdb802d003e02c4430803723524062430c861091e33d2430c27d2eea02c4816802d003e096cb7788612f6e09f40d980b11d02406462c869308ea46ac8d495b70546019c1078015007600e4a518101062649849f484251f1a4c0417483e9025521860d980b11ff5102e21f843d075f168426493da847b3e3c84c41b3805a08f4205802d047a127413e8c272f6e515423a81b30b4210fc43b87ef00e204fc43395331ec506ce016823d050e23f412d945508ea067cbdb8c2704fa02c40d9820b2592573c08480d50936163c43083bd075e5e54096816890c3049c6ae892a8e8705943a1423d84fa00b402582bf003e0934143886111da50242d085ab041a082c0f581ed2f6e5534b8889610bd62604b228219047a2612430c287005a093400f827d184e2184a0485a1258646a4bdb88a780da1f9443c91930fda20ecaad94090be218a40ba9527259643d2430c27d2eea00b414380b110c2229c763827d005a09341438c27003e08340f2806d0fda20ec3f388912ee6523414885191dbd313e09f8070984f2184058802d050e229c67a4861805a09344304bfd82b24a4a5fdc57b09692fe638186ff0c412fae20f82ea971b125c5f54b7f85ee0bec10448fd883e596a454c46b2c1d229e126801f0d2611d48d495c300ce00e408448a586760dc4a2948a181b604322f0c13f028636c2016c02d0922178240ec43f087a1684264881c90cf093c430c27d19d920ae187903882eb00cca9f9537290e05d4a2088a6903b008c143830f02ca4f7a399c145027e36e22f0c27d0bc11c9e0a181451bed178601682b11b464d2c151848f1c5913c604a86c8856350bc15843a7ad8a514ca1a972a856300b424884f1074e0ac476c802b289a3daa1d3c27d09e200b4158806d0fd21f84aad84c92812168419f87e523261fb443082bf0bc2427c76c8d471a86050c015979d28825cd48b0915705fe591447e91630eee15ec3e387c107ea1cc41d345e180da1fa43f0955b099250242d0833f0fda218446a86810d2a1784015973505fe427c41591628bc33bc4751879b1de513c60168491049e00b4349827d00da1f9443c94090b421784399861d0b9e13c4393881d005654fc6294727891600b2278c24f04fa50242d0802d0d261ccc30e85cf0bc201b43f288792326122c278802b2a7e5104393482b828623f2393c7e523264e6439344f18916178415f84f08e67178403687e523260afc2348733103a00aca269399114a3d4240ece5929963aea399c4690bc201b43f29193057e13c4015944127322294393d10b0deb126488244f1813201b43f488710fc21f94aad94090b4a16ac5e68ebb17a218a4017804d01da13c445245e1849e50242d086930e4e187403680b10dea01b43f291930bc23a049cc902c8e4f01b423486f58fca464c05882bf1d0240549cc88a489e321e421b954b2a5213c4ba084b92b56141c45045e585ee5de2217d5cf061e57dc2d08019087e555c43b80e70fc6))))) (q (q (q (ReplayFast.packedGroup 6 0xd24a80889f118220bc2d682390b2a085c13441b5853e4bf20cac06d036a56d2091c0cd07b62012040c1751c5501fe13c8271032a0204091821f0d1a0c2c751807f1bf6102c2bad391284d102e00e8cbb197e04c40a2840b1f56429c014803328a65b1484983eb08d6548a03fccbd04e201fc15f802b0816509c2d09395106642c2205c68d025e04c40a28fab214e514cb6283eb0ff623bc2d090ad087e4904a20430ba5f2087e6328123832a09c4091821f0d1a093418782e505d631dc20691bc843f048c0ca82710876087c12681bd05e3573c0cbc12f2c91048e0408195086e065c178868d0816048c91b942700d613242d087e90fc20cfc714412384e204bc098814500460c3c18588770fc626046e781231c6510be3e983ca861710fc18585a1181e3f9a205c2f1032e020413884371b52102c91b942700d613242d087e90fc2247a205c27111d90bc60cb8081032a05d471f8eef05e208c4a7895592c9e45dc3ef812f028a21bc8b6843d0aea4c8a178c2f104e204bc2174197849e309c040827102ea0664011830f16fe57dcae780190b3616842e09427025e04c40a2842f018e374471a8bb109b2065ca2942e782623fa20ccc1751db502060ca827102ea066404082e71ffe311c621825b0d2611d417282eb07c613ba173c01d04e203f443290af197e32ec346824d10cd09660468153017d02060cc8081049e427a040c19904e205d415f80811ba639ec8008c41188a0964097942700d616842b99395200509660ba8199200239ec6228c411ffe09c42de939520060a8cabb959101ce21bc2054081832a09c40ba80811bf63a8c857868d0cbe59e2040c2710d26096417282eb082610a463285bd272a193c04082bc833306540ba8199049a09c4173815f0fb90b9e00e82e704e2318c633903b0d1a0b94175840d08324d4c07c833b044a57da3eec0fd083a485403384b303c50b9e138821f84b646acafb4199832a066410f812f02be37846308e84843f06540cc8c53197206641388ced0462087c6f095590fbe1f744379193087e16849ca93992079087e346841d05ce087c18783c107d246f2676c68d04e248542178de099731a341388e8517ae2f6420e921505ce087c1878c7107821d2c1f4837d01fe4baa629c195033221860ba915e8333093c613819902ea2184097815f18c2378a452d03302763e4a430c199049e1a4c1388175242a10bc6f1419982ea06643cdc24f184d066613888611d0d06563cd8199032a427c452912904e22ba4a7e914e95d33324b8d48a582ea450c126817529fa45b40b28271087606f20cac175032a426485094fd290a426a3fdc8630c9d06560ca825b184d0c2e046843f087a1684264864f0256066e1d880c6832b05d40ca812f02ca01ac3f388912dd244aa0cac25b003a09c40ba81951a5a34c418795cf2bee31dc2d08019284e0c2c05f8131028a03e47e988a52269065612d819502ea573c2d0843f24b25ba20cac25b032a04c4178419584b6007413881750ff659ec1878b7f2bee31dc00c8fdf22b2354418596c5032a066a3fdc25b15d222421d1c3a3087d06660cc879b0876314c3fd8cb91ffd1fee21d87fb203e32e612687c981fa007403387c900bd1fee814827102be09343fd4c5384e2096c6298c650d0e3fec00e80fd05ca017c148802900f21fcc3f3886f00d610f409784c925f531960ba90a098a7096c138817518a6309c00e90211a5a34c40af80fd083a0b8402f81d9002a00ec01c83ef06160cea629c25b184e314a62cc7f3232621bcb724c5398a6509c12d83a298a7096c1388175025e40ac3fdc0fd083a0764170816f05223e1a0ccc79b04e21fec0cc8ecd1d462f5c5ec824d061e573cafb8c770b4200644a594271dd204bc09881450616555c73a8ee101f25b140cdc19b0675066674f825b0332309e2de95ce8333096c0ba819905e30e8ca13419997be2f740978131028a39dc771819905e11fee3cd82710ff63a14751830f2fc91fee00e827102ea096c3fd8e7b17863a945e080fd0d0e219e02f929105d51fee0ba827104b6573cafb85bd002e5acc743479b8f361fec43390991bf63a8c65c8cbd18a5219e3fd879b04e2309c4338e1d18b23186a13964f0b4208c4ae74c599c3a06b40978131085e3f44975938b24cd219e1388c5925ee04c40a288671b9e38cc187812298b305d471f8d771af6314a613c7fb0f3609c40ba84371b523bbc476942700d648dc2d087e909921f8419f48ed861e04c40a28e751dc2048e97596c50ebe1f4c09147fb8f3609c40ba87fb2132008c1278c2711da330c6fe8cc118a7219c9799590984f093c0118ea511db1a1c2de93cf05ca08341f181eb27a60af2433c1af036212923fdc27102ea093c47e95cf0b4216f421f887111261feca13812f085e387cbb98e468ff7093cae785a1087e21c444985bd0ff506c60d881b9837256823cdc79b2132219c6fd8ea3197232f4ac887e700d604bc43780230056129cbf3889300324a9a433c79b04e205d412788671cf640046e98c41188a1a1cac882e50cbe1f9c148843d00d655dc264812f01ce4f72433ce9f04e24dec43348a78a2e1ffa433c2710046093c5bf8175198a330c6fe8cc12b221f9c437806b087e04bc2d0840b041a4b2407380f703d6579cabb932121660a44209867d05c5197e43688772326) (q (ReplayFast.packedGroup 6 0x46a19fc33f1981347668e8143029e40ca68ed001028a42a24c0cde3028637f2450d0990286408219fc175086e22844c0942700d648dc2d087e909921f8419f8e2a93030c3c0118175025e234c4c087df10de31c621f843d0b4213249ef48d39bc6051471a48a1861e05d421d8165103a06f443b823104961fbc3f1955900d6378c0988dd12d8a228497546a380ea06641388cc1004617c40ba843b02be1074638830f00fe06f493283c1046208fc39586a31a3a44ac4698e2b22a20234b27813b1fbd234e05f80c70dd613943b086b90b0a234c07f83ef03bd34760af841d061e0f049328175103a21dc3f189811762387c2c081df09060fac07f46a3887617c40af807f061e10740ba8e2b0f4e4fc43514085a4be077a03fc24d037901d6042807500fe3dac95c914e90c30fa4abd40859af6218403a807f1a3a36a404282711b7a1684a138dcf027e40a26e7cf1b028658cc79b4dbd84e219426d4c0850d1a36f489494c1094e09c444887e724e6562c5748ffe810b021468ec28900da1fa4438843f0b424e540da9160810b02146078279213d02163468679010a1a347b582711b9e347425388910fce36a26e7c68b0cf21a343af8163083a496c62f8ae9227654c447291452e2e451a6dec68d1ebe53041388ae904f23cda6d4d58b213d3646b7e843e981f058c20e828b0ebe0f2c60781ff242935ee03a8ed890c3218403ac07500fe35de1448d5e9acf17840a48dd29abf1a1c12785bd1ace1f526aec2791d4134de1718c538646314a432c20b25925a620cbc64f032e14f232fc4a51122223c449886f0fc24f8421f843d2e821b6c265862a853f09e4728407580fe05d403a825b03320a7c349865f08ea01b43f287e910f221c421f85a10c3a173ca9f848b2211197e349825b04e20b9417583e308ea019c1ab83f5096a156c0738bf902ea34dc32f813f2b71197e349847504b60b9417583e300ce0d5c4328bf918d6197a69bcc0b0cbf4c048ce429f82ea0a7c0ba865f2255347613c90988cbf01fc65e81752572330432f9150998305d455f465f80fe01d40cc82710cbe096c0ba8437196248dc03584c90fca1f9c8c98891094a156c815856f22ce14648cd82911fbe05c403d4cb1997a05d409f902a8cbf01fc03a8175197a0a7c32f8c6382ea44aa32fc27104b605d432f9215157f09e4850465f84b605d433e84a711221f9c437958b087e5b3c85085a108c24efa03ac1751c5601fc03a819901e700ac0ba8cbd289a40aa03ac07f02ea0afc631819900ea38ac21b97cb00da00ac3f287e92ab61f84438804f087e0d2436d8abf1ed901d60ba8e2b04e21a4c0ba8437057e32f495c91510b0201d432f841d087e10f4850814901e5318e03f8c63033206b40ba82bf1c5601b4aad87e910e210fc36d87e10fca10dcbe5802b2ab20d246588abfaa022afa658cc09181a56d2631c07f033205d46318cc119623d8495c9134996300ac0ba8437057e32c4a13923700d6539c07987e7181a5642658c1751962107467accf5257205248544cf59e72053c7bb4cc19b7e4ae471a4cb1825e10dc01587a7087a34646048c0d1eee316428f94f72611318e6588175086e0afc6609427246e01ac3f287e923261f8463180f3198709e46fe40f380d61fa43f087e50db603ca660c175198237f40a48dbe998305d421b802b19e205246608cc319ea10f468cc0a1013e50a4abb87df04c2003267ac86f2b2133c60ba8ced84f23ce2658c175196233b2079c02b2c9e50a455f80f32a0133b603587e90fc21f948c98e2b1a9e352c98447a7805621b443b887123261f8c44987a6996332c40ba8e2b083a09c40ba8cbd1a9e352cac8824f10de0b8c21e8291014255da65ec1751ed932c60ba8cb100d61f943f487e723261f8444884a71a5e34ac9848e1e996319f40ba8cb11a5e34ac70f8f6122920a8cac8957710de32e6050843c996319f40ba84a71122223c449886f23261f8421f843d0b42318c09b80a1285239146e882a300f6093c0b7819c98c736fc6048c0d2611318601e846b25390216a6081b5228901fe631808500fe5e6c3468c6098cf0a2cb8d4c63810a1a1c03f8c6180da1fa443882892cf1314e19082bc988b4e648ad4c438c66469a091c3490056461c03b82170245310604681530255247e60f8e310ac638e2480d1f7024d23be19b82bc91db096c343828b242922a62c08867abc612d2419c56324ad20360b096d6901305140a78e7a900b0a2432847fd829e32c43ee47fb82be10740f140f5901a03d23eec739253d12eea2996c507d612ea2e0c4790c45166e34385958516194225dcc0f10c61932205c28b2b89021603f8175010a06648af801d02ea096c185869308ea46a445497cf00ce00ec884902b0202087c03691510fca051443c94272a7e1684981430b82ea0a7ea60912a853b124c8ac421f896a2fe42bf848f2d5e4ba20dac62f2a4d032e00e97d4810b01fc0ba8437057e02146bb8d7b1dde38fcbe5806d00561f943f4955b0fc221c4aac843f06921b6ca8087cb1202032c14e81b4810b01fc0cc8081049e008c04c8175086e0afcbe5806d0056039c3f687e50fd2556c41d87e110e21324aac843f2bfa0d2436d830f2a021f2c04284bb0196030410f84d50a220c2c07a81ad02d6044414f87fc86170afc404829f905e08e410b8900843f) (ReplayFast.packedGroup 6 0x128441c4cb784ba128412680f3196e2e3497c90d8996f0974b3d88910fce49cc25080f310723d22627d7b704bb515412e8c4f08ce124487a4c4f84ba1244079849721692d669d482890b9202ec105425d84ba124424d91268e87093465b463f96fe0a24b5843d3a7520a242e4820b2e3659aa12ec49120320f4c2e8825d006e1244b558541049a007c0cf849d0e8609c413e8279225642642e48e470c7e573c106912f0b1e042421a876f0ace0cc43c08b588e87097424883d3189e1d0c3f281011f9604c40384101833e040407c80371f1e007ca3147438c5e10e4a32932d1f961d0c8924c4f8c5e174421c8f59189e1fb43f288e110f23a143ff4cf599ea020a1e9c25d006e1244b55912884bb113ca2a825d0be20f4a12ec0f3218a097486b4fcd86c65df266dc0f319b53eb61458e3f27fa163a7c9c0f3093a436a7c7c02124fd3ce6098806b0fce3ce279acf35203132de15482ad196d3cd621c90251e6a544a3a1c4df0e860e9a7add2ed25693bbe09b8fca82d30f0c1e0875f02d13a962a6866099eb017c67a82e09cf7036427c4de1919e51aa300c24d033e515401b931d055218047794d31803e2dfa41ccd771071331609b8fa881e7124407942e7828a0b9a12ec47528a903ce69880f3182e125c21d8ea528a903cea2a843b2ece03cc1388d31198a1074777817504b60b841548d51006e30940cf801f16fe4642079c25d1dde05d4079425da8aa10ecbb38d31198a107412e827104b60b84154816324ca3bbc01b8c2502ea067c6a8919084bb515421d97671dde05d424e91651cf634c4662841d1dde00dc612945502ea061420497591bc2020c02d82fd0552354412e4e7b89363bbc0ba8fdf1eda10dc09b80710fca18bcb944cc582ea3bbc6628abf01e5331677780371a623094a2a81750876067c00f824d01f6125c23b8f5b04e22dfc73d82a904ba09e46624f5b887634c461e8eef02ea12748b281751dde00dc7ef90a102720d9c61494a300e2001c14887e50106203cbcb4d8b9b12362c19d4409830a102279ac835111d3c1e02d97a09de700dc04181cb05d13bc6214858303c5357e79a8139029e3c1a698c1751de60aa41568d5f033e007c1268ef101f20404698827116fe354419d4ef19abe05d48958ef11abe05d424d8f6d24e61f9c8ac8f39912259ea778cd5f0f4d32de65b946c9a63125c6af8ef3055a0aa4a2a8175087611dc12d8cb725ae04046378ef11a5a34c419d4ef19abe05d424d8ef098df31ac637833a9e6f21bc6c84d5fa8aa10ec6af84971d49357e779945508760a2479b8d5f2ecd3cde144801f16fe067c15682a9171a32dc08085bd0d0e538c19d4e478516391a785d72f1e2d3bcea2a843b092e3a947798271006e020c24b945508760b94170819f08ee0d5c06a860d0d220424ae796469dfb23843304ef39dde126c0ba902b22563bc692b856522b13bbe24b945508764be423b4ea584b611da742c6610a9a502a73dc0370106072c1704e478d162faa721d57124e538fe3af97929c631d4cbca4dfb8eae5e4a3aec74d0eb937860ae938a874315ac1d04dd38ada44c26e7c13f1b7b05147ad4da98d6a48126b3c539253214f268cd1ef15dd33d606a8357021133c60af830f078117862f08d671b5933b613c8dd29013202474181431d41330626c808f018131c61878198957b2d3c5a585f7157910be097813f028a04c46da8e1b1b920c3c3af96c5085e4baa2abd6c528a60fac43186530a7a1a2c2ab858e8617386c95c8db48333008c638411d82320474003848704d901fe0cc807f061605d424781b522c932f665e8139029e3fa265ecfad027642a2658d7871f5a050c7c9430b80fe0c2a62cc02b28493036a609098876b24ec96441ab82c20ed2079cf6d1806454203fc07f01e606640d58cb100d61f948c9817525ee40ac0ba912b2e224424019848d288245623d3c175205506ae0cc80f302ea06ac03587e50fce464c4488abf02ea129c1268f8105224664884848b225506ae0cc80f300fe01d40ba812f197a4ae40a481370f4e06ac84c90a9091616042479095216614e401984c927024c9a0d5c07501e60664097807f197a052409b87a7257209c40ba824d1f020e9414881ab226a5c44340911322e600ccb0041ab849a0e947c08291083a44acb888581091e06ac34a9109090645949159167006618bc38596048f4f05d4850824d02ea3e04a8e8291087e3e1c2d0816f2d9e06747ef40f380fe05d40cc87a701e638aa3d3c1751c561e9c660806b168b1f94b27823123265f1a3d3c08102ea1e9c5a28cf5005604bc6788149213216049838538968b05d4676951d086e346421e47a782ea1e9c5a28cbd257245425a2c12f04e210740ba8c0d026e3f7c62c85a1087e21b443b91930fc62d1262cd5f9083a18fc89585810216078a606cf610b02302604281e28f4f107409781ad02ea10dc3d3843d1a3230246068da91eee316428f84a52b62224c09187e12ab134660158d189b5310743d3843f0b4200ac0ba95fb094e08c4447889323261f8403b942902de039c0ce81dd1e1615e40be8f7c9af70c8c085493b849608fc19d4907830e0dc4bc0433f84f2400203fc0750be205d419f824d00fe509c2d095cf19811a8e49485f5127501fe21d8271025e01fc55f433f8d46066413880750be20cfa08dc171120e))) (q (ReplayFast.packedGroup 6 0x57d47d944d5889e13549c48193219913560b282870fd20e8e3f08365861e008c01791b1009a08c407389052bed0ac612785c32b9d0a8684c82bf01d9064e93a926f0b8611fa076c62f005e09e494a87ed0fca1fa441d88790fc25c143e795d3009a1bec2ea80ed25fa0a841b2826a82db05b40168193050e0ac401794f910de12e2158d26d11224a3c43782310745064e0b6802d01e6064c1588287005e1354a7d923509711356143802f097221b443b88790fc61f3c02791330462309a25cc30f087e10f463885a1099204bc9ea9734856318bc1588175087234ac69784ff29f50ac6158913483270a1c631875f0faa207443688790f9e44a20b6c193005a03cc0b6951129fa0ac427d94f904e209e43f390a9214e01ac3ea812f0a1a3e220b6c1930c5e00bc0168099087203cc84c82b102da539c91b806b284e1f943f486db10f21f8443887cf2ba654a437d85d32e8222820c9c02d03265444288862f013210e407982b129f21f9c437885700d610f421f81310db612e426a889b113e23042d686a50b26143cb8c95d2832705d484c81930a2200b404c84390a164bbc91b806b284e1f9436d88790f9e574ca9485d3114323a4ad5450ba13210ec22780f302b6050c13c8479145d064e0c9851104e213ee03687e729f1064e84c817504e200b404c819325de0a2431784391a5634bc7e99295185248dca1387e503d21b6c28587fe832705d4317802d2d8a064c22794a728a60fac1bc86bf09f624540ad909904e210e4144913d11424a544a189350fca15343ff45458ade15ac71c43398d224b92185c3512ead00b6016844f01e6237419c8dd91b6a387409f85d10a8a380c23d83011c3e0c2cb2482890cae03cc14486591c46319c84c83ff04f22b5c5728ae305be17b42f3820b0646558a2a2c0f31b6a04fc22794c7189e387c2d0931486732374016844f01e600bc61282b10a8a0ce43e7828910f61f9c4378cdb00d63cdc3af823c99b7336c6e7806a99b73c549d9901a984b00bc46e802d01e6334c6128f5f0f9e22043f1974299a7113c802901f0f9e21ec92894c72042189462785a104fa18f2627c47f25b93096a3d912889ff1f943f488790ffe1f8443884fe91bb00b43a188dd005e00b46128d771ec209f403687e90fc25d0a612d4cb11bb00b480c4839a7a20132016c83901e600b462788dd184a0a24669873325ed237662788dc8caf1a2c32b4cd3894e4bdc4488cb70bc1313ea888c4f29963daa65bc75f1e6d313ea888c4f1e3500b641c8cb701e600b46bb8e2a996f03cc016802f196e51346bb8f6c996f3c5c627c4a7171b224444987e710de1f84035843d01425af2467c75305121724345864e9073233c5c68838984b129c44887e724e65edc6df4c05889e531a41cc0f31b6e49cc3f3889110712e36a6595111ed6532c6bb97b71ed9233e46788dc91fb0a1c47e48cf919e5edc81548cfaa22113c0798d77298e4032401d509119e200a5acd26d1c4923760798dda907303ccb3d9768888b16ec22247c591c256f23a1c0f31c310f4ea658f5886734084a268f6084bb00bca6741a58e6a5f820cfc34b0471040641a88ab2d2d03ce24e81011ab209743e28101049a067c24e80f316b24592079c33901e6040424e849b0e8640b2079c10101e612741e98ce503491f16bdb83388e87456cb3d88910fce49cc7b7433982021274248912c84bb3e4c080c101092e33dc080825d0e8635441268339006e5acc08086b90d6a1aac19993a9051217249fd84e9259210743af975906fa55ea3a1c7430942040424b824d003e03cc01b8be925f2338212ec03704ba5aac3a184a10c4a18d421c824d0672067cb59849b02021c0437f849d1072174413e86010522020c7798185039a072c34b87c50e62480446688d710f2222caa587ef281619842a6962d180a04dc61a4839806e0974b558d4902011d0e08094550e8611c468a4743820203cc2488cd28673067c126825d02020c9c19c810916b23544a2a810104ba11c4bdb8d148c03189433188db11ba20dc43e93c12919097666d8101820209741e9c19f092e00dcb598319184a093400f9455093a5aac783931d055207acaff85e71f02559212ec10101e6335c0d2c19f092e00dc612824d003e4644300849117d10406a2a83d31072119c80a9455107200dc7c7846707a60974126819f189e129c4488b8d0fce126c07c81010e86020c0d283e505c209c41448287196201ba5c6c8910fce49cc7a8483981e6401c1e9825d094209340798cb719ea2e3425388910fce20e4b0f4cf5a8aa03cc23692f9217d32de12680f3094e22443f39251092e49cc79e827d00de51ac0a185a12b9e420a1e9c25d033e093465b8c4f19ea3f5c2508f3507a640aa67ac037196e3e3c12e824d033e33d424d80f902021d0c04181a507ca0b84742c271298133d612e8cb71d0a18bc67a849b1e1133d6126801f006e1744a6084a704e2225c4708663052233d2784c0372d56455a742c25d189e32dc21c84a10a8259ec4488897111e1f9c470887924e618bc9f9883528ca3c242e88e849e1300dcb55824d033e3dfc7848f7527520a242e48fad2cd6082a7ebc49b204d32de12e84a1189e32dc7eb824d01e6126c5c692f921d13f5e22784a128aa03cc23b8d7721b132de12e84a1049a03cc65b900f1fae4be45c64fd784ba) (q (ReplayFast.packedGroup 6 0xafc037812f051a1c9a569c28d078526861469632931316ec326494785262f820b4c03518ae32ac1fd82bf128e0ca418f842b02d219244e34981805657ba4a3ccab006a315c49a82bf06520c7c21583fb12ed24d613a80349143009c14688d290470a342de92e28e4f0ca418f82f905ee0f041e4875508650c06a5a84a6836308dc947416985f20bdc08dc9a1135e0e2c4e541198526545201acc83006a315c08c8bcf0362046c098806f02d205c43f2919300ee00a477c4169823605c409888451741046e0b481b1006630ac17c82fd0d4e04bc03787e52326046a0d8c271036209f444d8bae836306bcab884a5036201aa0b4cc2b02d21a9c0978ba105f20bf4450884482d305a43f283010d4e04bc46e806e8603226c1438271252a30820b4d19302d224d403b416982d2007c3544169805212846838f8f0602333208dc8a100ed046662b803519061c9c5e7813102e2046c44d8271051601bc3f29193101e01dc000811906ce32aa08dc13102e2211408d8329065a04440d082f905ee249c4a6836717260a2c0b28169128e0fd420f8263176a15bc411411b979e04c403587e52326203c08d8d3a926b30ac0b7917c8e4f00d462b872706520cb417c82fd185604b40b781a9093249cc3f29193179e01ec1518d54920b09e40da472785f21c9c48294531855241617c82fd176e2f9c353812f02ba04b45f7816f04f201bc3f29193238201ec5fb82a3092a3042474d4af0fc92376138889a91a70bec17b85c904212306144889a914305bc096489f85f60bdca3a489b849a34c201ac03518ad06fe09781370d4e3062062c02505ee0bf4a7e81bf018a031c073812f279906fe26f8d3a806b320c0df849d006a126c6b84035892e128401a849b19f906fe0df8f3918551d0e26493a8837f320c0df8727a9fa34ea0dfc0f305f20bf4a2986a7025a05bc600812f0aca01ac3f58827037e03bc5d046a985f60bf49ad4595806e3e3a2abc15d0d4d143e0608351018d0db613c8d60867f0a2c12785bd0faa0ef4105416d805a0db40b68497067e143c07994fd0326440a2a2d18b28d5143ea7e81752172529c7d8850b82624bda19fc49702da0db401680f329fa142c0c9833f221d142e0ba833f217513563f294fa897702341ba964089731324177436d805a125c0b68e431ea10cfebbb967a86731194b4740ed81da449a0ccc6f10d9105b6016974a823f44e42b0914081db1584892402d81e600d46ed8035005a03b408f816d2982544413c8fff298209c425392f7112604bc1d1416d806a10ec0798cd2823f03b401a802d023e5304158827d04e24dc419f411f806a4062076c03501da047ca889028823f03b401a802d023e06640b694c106721e6c80743398f3609c42f8802f087231b46349033049e12e4317865f2b9e21b42d087ff0a2e509a0ccc11f01da00d4016816d298209c40b292f9061e0d94807931f033105b608f80ed006a530497c833e823f09f4a6080ed806a00b421c844f0cb203cc80283012042008c14480ed203e11ec15085d10f9e2b8c43d827910de4fcc84c8c71103a056480d85031f1503b601a900506024be48104035806a03b4016844f01e6047c0b697b70a16129c44887e700d613ec469416d81e64bfc19c836d16b222443f3816d04e24dc21b6ce3524da22443f3816d0562330a19cc4a711221f9c13e816d80de0ac4393411f81da1d0a01ac16d01da00b40798035023e53f4703411fa9fa0c0471a84a725ee2244144812f09aa1c9a01ac44f01e60ce423d816d01da00b421c8659173a2e6470d8e031c3a051401183010ba2387c14482a10c5e2b8c5308279213205646e4850327e61ffc446887b10da2064993940b087a10fc00080350b46513c08f836d234d0ce60b680ed005a1d0c07983391c0e051493688910fce01bc13e8e0b0f3609e46f84339849e008c227865901e653f41808e3505121e6c2de8989041a495c0f681eb0a8a17bc19c416d805a008c22780f3097611ec0b680ed0cb2530413882a10a1e5a34704450f805a09c407680f30602143c2ca8ae90aad174e79b956e8aaf4bdc09781310aae37122cac14325ed143e25392f7112204bc4c084d590de31c225dc02d01da05b497c84bb01e6382ca6082791bfa547440e44bb889e03cc12784bb06fe0a1c18795cf08f209f42f88ae515a6182c4758ae6897703cc25d83011be112ee13d8143085f55c4037416d81da00b4227865901e6380c011816d08f6387418085d11c3e0a241508ae304f242640b2842f14c10a865ab95ff086a08320b6c02301e6093c0ba8e1f0d0e06cc14485bd213212ec10682790d523722076c02d054205b4a7e951101da13548a740ed805a05b4012844f01e60afc28785bb0d0e11240768595103d143e15094fd02da00b428782b122a2174c84d46a5a5f213ea287c16d25fe00b20b6c2a102da143ca8890d68a1f0a840b692f90a1d17560988fb68ba70a14a60459b850a4212287d7b721b1143677e887e8a17113ca4944d5889e03cca4942a182da00b407984d5054113fe2dd859a89ab113c15f828901da42643cd84d509f7172498b44d5a1961f3c43d88810fce1f8ca7d836502ca431a150c16d005a0a8407984d509f6433489a82b129f6450c3f288790f9d13ee317843927121f9443c87ff0f9e13ec158912889f7431c41a85032192) (ReplayFast.packedGroup 6 0x2a763018b56869f0bdc1a7833a95372a6c850873521352a6e39b92d095332a645758a9b0aa62bc254ccaed1532151c54e4aed8a92152c5764fb7807a119c010936b00c647848c183109f2b55c4036951b195a32a43f08f95258a55cc9844fad893242727cac7e1009655c46fa887d2ba621c403984a1089e40fc8d8806d04fa42847ca968321093e5621f85f500e93e4ea2094d32cf501960108467007a0192783c2791e0d2cce3c78b328b2b009c2ca4557804e155a7c7c1ad28a12ffe2b58bfe9a5b10e49f944c586b21312469c08d28f906fe09f81be8dbf009c46940a38dbe028a205c68b0815039601c80e48fab0a243ea4c51806a3142313c2ed1a5916ae2d58626910709dc9ab487f8c5e220c3e747c58f9e17443e2887e9f170234a3e84e49eeb2094035444b8042170c12a844b041659ac9464f398992337a0e6c02509be5b148f981cd26693cd68c987ff000a510278dc4392a953c2609d8171265213525e1cf9501e6399a5e0cbc31782172a783c27d04ea410277ed4ed1f453be601e91969de7129ca6694289c9705d40bb4e438c4a525ca354e1d8c4a551a70dc29b2789380e36186af09d137f68eb9693266d376626f80252b95373e23792749b9309f4be54db588ea1a3c9a84d7b89a2052caa193389ae703f40af81d89ae3583496a8d6b8ba25db26b0c8792a6d34c67cb904b02fa3a2a5b9c011002a018a5b7c9cd16de34c43c78b729a631e1c59d4b738f2a2dca599c7870f1a2cca697d04720d61344793440585a60d54baa43d587aa1012695c02b2b6533e6091942899eb51a43f94ce182b614e266fcb7b11661fbca7d4cdb811a50b20cdc19b2d75334e142814924d5330e1b18b4899670a0c149934a98d746341374c27886e140c6134c638d92136c2634c4f89be2032613c7ff0fca54922b9c7e523264d3c2b94c25831254e2426c6e50e35206e14196250fda1fac46a91c526b2121c966459d844e16742f5419b82ca02340cd94528197137c065460b803a4ccc07e96b3049a4d32182c0f300e90546182815110362132262c7bb0c161c5a22dc0d908b6043426285eb00aa016c113801a86831e54b7f4307860653fc11d40a38682028c18344e589ce0234af081c109ca007c9808c2501f24cfc19d4c2589ce02348f292eb2b51070635581c089cb1b1c35984e4984304ec6114c198b925b02608c1390292392a5fbca8f15161e3453a4bef80460c3c1084bbb977645542ae912e97db1e1c4e54be78e1627ca5ddc55f0ac644925dbd15d224e15a48a64b93866a35ea5c5c02f2976129a5c3c27d03692de65f68145027e3dd25acc01f288e019256bc5c9004e0832569c139037309fc03841af908a06bc0dc84a493171b9438c483d84ea589240cc819107a4b1a4a4d50d2ba50da62338368913f009c127889e928f129c44894ef05d923265908263261d165617b89110aad0bb62ca82ed19ad144e35986c705ee0bf427280c685db35344648cc9128e252495c8513131601b401a81ad05da0bec17b88c1051208440118b8716f256d45db498b85f60bdc1388211004609e45f745139a9a232466489492572251c17d82f70512084424e802317de304413c843700da556c92b87e50a264fd24a4cd4d119233244a3803505f60bdc1f68cb30f4a308414482110046129cad28bee928f00d4a6d891385f20bdc20e828b07812446144824f0b7a082a464d78d1905212ea699486909309d40da47d98056584a3d6c2fb05fa58523d2c1570d4d1dde07981768d5326d44d2838b13e116566a680270b2a1aa41958073065a4c343bb855786560c7c46985570512097a3bbc4652aa51aa601386a88ee326c44d1838113811c9e15e82e08b2b16545e746a9a61a155c02b8f8e8b2b009c17d82fd0b2a006c0148d4d17421aa490f82310aad1aa613888d28aaf0bec17b85c9041d069e2dd8465089105a6145953a80871574b5a4035894200d415f8169034e05dc2ab8cdf00860316013927e808705a42ab81a7006a0afc250817719be16545d78c6b0052010c68394cb018a302a2abd78b00690efe464884a834f2f3c01a8293006a09d40d394031081069e01a82bf06560ca4159816912e20a3c19682cb034e0efc35496e30ad61c9c6b5855703411aa60b48c6b26962eea1dfc169006a1aa42018c6b077e2eea354c169006a36345f283bfa96a12a20d3c4a1006a0afc0b4832b06520acc17b898b12e20a3c1bf89972c420b2c0d3865905f226341e782c90f0a19ec3d282370d520efc4ca87a90f721ecc4ce899913361c7c3b88cf91092244a354cbbb1716545400f86a918950efe3c28659006a0be44c682cb079e0dfc4b882f713160ca419681bb0ad61c9c49681a9077e1ddc4cd899d0db224423d2c1691af24d2c5eb41a78d361a742f88785034e26643d687a50f72266c4ce89950db21f641814935852a251a393c2cb036e25220b4c935006a0afc194831f08661c9c3f3889102d2315c17c82f715ae1d7c569493582d21d545ac82f905ee2e4c1e183f51aaa1c9c3f68843006a24d414a82ca97270a340b44b5982d22d6433a8935051a260a5accb5918ae24d401a82bf06520c7c21982f905ee05a43af83c5025e01bc3f388912cf62e4c24c8d72972724d403787e711225dcc62b4b5998ae1c9c3f3889115af12a4936856f1ad51c9e0b48935006a)))) (q (q (ReplayFast.packedGroup 6 0x2b042fb8a8915e60e345944a7d8ab20aa484e4a61a1422a6c7d3909b04fa04ec51e4a239ad259d416e80e7066e0cbc8fd8041260214e43b38a23153629848508df51b923a7a530ca61050a2afa530ca3d029e2b1a511c0e722ce3b7c6e48e2e87ef1bc41a883150be21c0c1fb841314430de42f243f78b32567419785e90bd619e41fb41a18e4a004c0fb86f116aa0d3c2f8835108521a2c0d0859918ba0fde1fb85cc8343004c37892610b3659ac5aa87b50a761eac21484150e4a0d4418a80af15660d3c1bb810d01e6015409591fb1f1206842f2897f8e0a5d941548d408e4b0ddc5598b5505ba11741a7897f0e49284e209959892ff17c4009859907ba22ee381822d0bca17ac209803d2b311c9645d872512fd27ee51085f714c125fe59085f7155d22ee55185f715c51c9613189908b37004c378926106a20c54057820706ee2d54b3582f707ba166c386c0551175166e3df81d72b3a17c4086803d0b3613dc35f86c3242e14fc2c8868d088e17322cdc3e7066617c4223870d0b9a19142cd470d8f7e1af42db8763096214fc2c8459b898e1cbc36443dd86a21bc418a80af1b05004e1bb8ab316aa0b7422e834f002617c4b3582f725862da405c80b5041a07ac63289fb07ba075c3df959d0e1a11342cd470da33a56621eec9e9136e1e342f8872512fe288c5228a67069617dc368870d14fa23c421a924b0cb20f724bfc2dd142642941c6897e942710a421287b50a76284a632c70107ce17925b6c351062a1aac17b8d69039610940f591f096d30d440858351062a1aac5aa82dd2cbe07ac2f2841302112d56559834f05ca004c10289f6956711741a782d7045625b451bc5f713f908ae1f187030456179222ec45d05ae280222ec3771376117451b8984954304ac0d04a9987ca104cb3a8f88946f098c4cc48bb83ae043222ec013040a0b745b4445b893a01221a7c1ff05be27dc009c5f106ee59ac1a882f70b42004c16f82d9049a08fc22d81d70826072c0e88429230a0d3c6d497650efe22ec38286ab0d4611742f98b5515422db42a58d408d47560423e445d8be2122c240925f27521d8a22dc013049a50aa009c5a12cd6560400943f788ce0432009d2590b4217c400981f505ba117c1fb91e506f2015422e8049092211ea1fbd2352961004e91a83f70026008c8f843f78b42496491a85f108b6166c10681eb08be1c0c1fb459b8f7e12cc2c7849308ed116e2d0820d03d6496491a8377146e35a4ace833307ce0f8c1fb845b016a2daa22dc5a12586020c964817b041a59ac1a881250d4617c421a845b0cf22acc2ac807f196231942cd8a9898cb42740a1900a95671564154909d00fe43b45598fb88d4714e47c486a295670d9c52b4a37a46a16841bb966b05ee109438186ab08be498434587b50a76284c51b8ab318ca3282932c1491abd48de1a882f7062a042c355919103d6597a91ac5a1246e48d292fca0724be26ec4f78a0907221e24852525f8ab20aa451d8a53071e427292cc9d90bf2259a920ca210bf2298a91bc2dd258659acac084130be248dc07e91e52bc607ac2f28703157148de16e841306a20c5435585e503d6597c085523583a2072c20985a106ee0d4422f87030bca08ac0f5822d05ca080c1bc801b02523ac618a86b1012d22ee45d89d4946f28ec2f98a36958f49e47ec4a57949e294c3c68a5695672acc1c7839d143e17e45294ab395660e3451385f915212ace59485f515652a0e5418a51071e28d21bcc22706f1117e22f8ac716d129be1a882f7008a47923b5d7cb00fe3ac21bcc22d23c90dde1f0835105ee29bc1bb83790d6a1dac98087d2a43f148c29089de91f3067c36688f88ed70d441f083790d5a0c543b591e498bb0b74348867f2bfe032247cc8f90e11311e11491e494e3358c6be8a1b197d29be90f926094370a1439e8a3c9427284c65a814318b9284e0a2814f188d0dde91a83e125260dda154c2a914232844537855314f528462a5854914e10aa65098a110a8e286a020c0410552020a7cace9f211e3e546fa523586a20f8418a921f8d5a0de2902d203126e147449952039282278c28f89f0a3f31cf40a684d114d947de5198a3d0a3a28c28f8c351062a0414378965e8ed707ac3b5424598ca4212110c35105ee0cec1228b93043b088410e91e581725a7a8f0c72524960a541ee4cf9ac9e4ae403587e90fc21f948c98cf8a39b052c97b51bb89da5a4ca4d51ab82764bda8d3c4fd0aba42b27dbc4931f6d466e39a929ea31f18bca54518d8ede42928c1c0332a1d45f68ca9440a2ef5014a2051498e2a475c370864ca287002ca47514182f25242891d08508e637d2866c86d10e2464c43c8893218f4704a9b8549094942fe8c987e10246013a859c47700cd038607080dd025942c63a994c90a7a132409796cca15f10dc41a50ad89a25512854c5cb2b0a1b243798210a12b118c7085041a506473281ec56b257649b22a2c54500dd2d9eb1a8f8d2ca239ba562c2a31ae12b0e1b38fba88bf117c56185f31589117e2fc85f716cd038e06e801b08be038c27c471d8d2a1a4c38e48b3903222ca81dc123009940e69bb953e834f00940d350218262243c3f2959ea03f0f942165013a802463cac64de19bc212a2801c087026e47e421e5001898604aa7ebd525027656fa576d55d24992bae10b82c10471) (q (ReplayFast.packedGroup 6 0x104c2f242cf815e02e402383790c361a8a117c097062602e40cf835105ee183437f96450c22185c38c86050852109408681eb048a0154167822e8c1b0684064893e882b538c6a4434f849e352449d422b848a179413c8cae812f0d4408580b506a20c5435880970de2067c02d80550212104c91b81f50035068605a816783a2059a05ac37706a208ac05780b52cea072c52581a084570d4408483770396074409440c980260ddc1a882f7025e1054064822b069e0c545b68a6d16f21aac3788413127629721a7c9610457032420a80131512075c209830b017202bc1158221197e04e461b422186a21794110979905c908ae00980c91512075c18580fd0396104c20a812f033e0ddcb358351069e07dc29c822b14de11fc346860c869f004c0648a8903ae0c2c0cf966b095e2a2499b834e8c1b32f45098a22861704bc1858a6481931054097819f06ee59ac1a8824f01921a1c30686930d2235a452e898d14da02e4057926f14e2075c20980fd0a7611e43768763008e36a2538c0c90d2204bc20a8377049e067c3068d6914ba1a4c34386212f6e32c2536c3510616075c0844a5da59204924c6c35106ee03243488d690456067c306824f082a3e24532841301721794122c1eb041908ae09786ab062a59d41158c21196908ae0a7813918610326127812f033e0ddc1a880c90de207dc30885bd062a170c11583330d6a1c04122898d0ed21f046b4959d2cea29740588cbc94bb32840a78cdc931b0d4412780c903ee1bc418a822b048a1ad405785bd025e067cb35853b0ec610a44c68d8284570d4412780c90de20c540fb841505ca0f8c62385e4819310541a882f729c608ac30d86e701924fa40f58424845708ac20ac12f2cd610540eb8539082a0ddc20981cb14ba299407e827101ce29b40a7813b184637142f280412f96399a536c41506ee104c0e58a5d14ca03f4138835101ce29b409c8c311b9a179402097cb1ce129b696f8df700825f2c7504a65a4ca357c0a58cc494bb04bc094498d80aa043220ac12f2cd610544c68a4d8a7e3e224c6c351021225860978377015e04aa20ac12f06ee4884057812b025e07d420a966b100714e47c44415a44209160cf83510e1a47920cfc013057e0ddcb35841505ba0b5c16f880324c209144b0942b08524fa40cf496185be0b5c16e82bf233a4b0c262819f925a25844c68a4d033e25ec1c689b2949b26141c689ba931b26341c6897092c325841c68964872b085c1ca492d925224cc496893f033f085c0cf834b0da256b2510c02d1bad284e09c814f1fcd091620a80131426427c34385c30489284e1a88803082a0b7416f8013019207ac8d28a2114261792517c995136a098c4be4a218dfe2882511d0a71f5609f409d892a94431c0c30f8cbe90071054378831305be0b741a892c3233a042a3b5ca5d14c61e4c5324725946229341c78a6c8c434bbc84c4415882a1b9c0098313144218845b5872503ae29c2392c4150d561b9c18982f706a2188451080131536104c49d872516e6042a392c2f72cd60ddc00984150d561bb437386f1062628843108a9b0396104c2f28041127610a45b592690d5a039c0928803233a1dac55082cf0c9e1c945fb8a2f14451c9603a8724954307ac17288bb8406006a3b5c77d05560b94144876a90070bdc20a86ab0de20c4c373966b002628843108a9b0396104c2f2893b085212d435780e7007608a445d92c305121dac4014a9b96d629c65bc8930945f3e0c852917b23f245c2510c01306ee0d443108b6b0616075c08280f3049a2dcc0d08127153510561a88415062a10a49f4926103ae072c20980af0172004c1bb966b14424aa41448621062a59d451781eb047e08346c1822905c928be63285e51b0e358c61b813b17ed28861a88415062a10a49f4862106ee49840e59675082602bc05c8013145e1d9c51082cf05a62a842f28d63186e04ec5384aa183d608a46c1820c944310542148351062a4fa431081cb03ae12d407e8413002659ac073876b10061c0c510476b85ee1c04632893b00820b94138876a9007188433882f72afa200c49d85e505ca01043b5c20524d21daa401cd871ac6360469488031af91dae03a876b1c1128be20a926103ae2796b358538882b0d4420a810c8c43093c3118621040a08aa2a9c9f313ca154c4aa441586a20c54517837728a64984009966b082a2a6e544893095330c4424a8434882b0d4454c824d082a1884115c22b05c92a6638c96630f7a14ea20ac24d17f20bdc10284ef0c46105438c4a8995123eac0a18f90951304e40988ffe94c33eec09c9088945f28bc5304a878b7a188a530c37724c256741a88315153224c247cca61071e294c52088f9143d298650e8a2b147623e610b88f894b7296c532851d14b9286e1b38a1a945f0d44517824d021928be0098a2f17f23522525c0f3021928be1a882f7082a0c54277942a944742245618a1b84f228b2392cfbb21c204f484440138be25914009459b94ca292c1c78a2e88bb2a2c5438a2483430f9455040138be259ac5aa80130e4a06849d4868d06a21bc418a80af090201546c143f7a2aa09e48fb434f81fa12020d0d66b16aa004c37892610b361c940d0853908ba0fdc6b48351062a0ddc55982dd069e0bdc5118c652cea1d9c53090a522ce45547f1813d14352986b3a8a611536) (ReplayFast.packedGroup 6 0x14c1bb8351065e10ac0e5842d03a2075cb3589410f4624dc1c786c2810f0d440098053065e10b421581d10f7624f202cc5f12c8a01641a8801300a60cbc21581d1125101662f883510026014c197842b03a21bc40fb8207062a02bc07e9645008e01648f2822d13ce12bc23f40598be259141bc845c80a7021c2f89645010e200c1108013016a17c4465805900a6503a05ac0871006059c2a389292cd6004c05a80870be203240cf83dd00aa1164257847b27521a6a0cfc803044212546c1805508b503261a886f1062a081c1028013016a263406480870be2200c0b385472cd6111c4f39211274255ac21880fd0ed60fda05ac0871006059c2a3819f0a8e200c0b38087168e11742f8966b06a2560405a83150d5e17a424a85ea816b032404385f118ca004c1a880b50e1a479422b859c816b1f0421880fd016903262a3880302ce032449e419f8be207fc22e91e70b3212542f440c98026067c91080871006059c2a3966b0f6a10c406486450a721d9a064d66b0be20d4407e825f12a612bc99b8480810f0d4404386ed05ae032440181670a8e59ac1c7c9330da224fa16bc7b10e310b3e01b80828193004c043819f0192200c0b3854705ae0f946328377126e0686493838f125d067e0eb87b7086103262a3880302ce24fa043d66b06ee319416b83e50a8e200c0b3819f040a0684167808714a228545428a67150229cc2a587090b35021e16781a11006059c2a382d707ca31941bb966b0e4a021c52b86111426032453b47258d9e1b6c53546c3925e249c49f838f8b36250a043c5471006067c0d083f7071e021a308c6111529021e40181672cd6068429d819f04e2151c16b835101ce0bfc0848417010d18464fd8a790b362a42043cfe31ee24554043941d26710fde40181672cd614ec2a382d706a2043420b920522a90e3e0fa816723ca015449842cf83420d440cf82051006059c2a382d707ca0ccc632966b05ee1b9c18a820303ea07e438c92810f76591408697b1071e39ec15482ce871f0f942ac91e52b36015436195bb0c390b3e29d914d23ca015452d41a19006059c2a38013131a24f20cfc80302ce151c1678c6500260ddc0cf85a1071e0fdc0d0898d0c9e3c1c51c41a1acd61c943b9853b0342184428e8a1b1f39184652a826314790fde1bb82cf0a8e200c0b3801318ca067c1c7827307ed166e3c6897e87ef151c401816712550e3eb35903f071e0f6451e8a31147e28b45158a3b0e461e1c85291e11206462450f43d984ea40fa1cac94112861e1c49f438fa07e16841a886e7125609dc850864f0f761c620cfc80302ce151c1678c6500260ddc0cf903f071e1b9c1ca84c504ea28e21caca51148a098c51a438fa07e59ac49c81ff04ea28f45188a3f145a28ac51d8a1d0dae1e1c8f088f12cd1067e40181670a8e0b5c63283772cd60d4454187250de20c541ca81d7082e5dfc0d093e9071e28640cf83f6872b0ddc0ff85471006059c1ca859b079b1844b224395802610c4b3583770a8e200c0b3872505ae0f941e682cf18ca1c241ca438f94a62a441c78a3a872b1e143b983d911f22a445138395147923e63c288f9121a283c51f854b143f4afc519490d871e0b0450f47739482291c1c78a2a87b31dcc1ec8a41071e291a384c6d10dae2a421ecc77307b2294c1c78a9087b31c241ca88f1143e28a492583d88ee728f451f8a3b0ee62434384423b8696085c11d439585820e52511c34b2b0d286628e915514271e4c3c48a9293f729e450c854b1529068652781a114f1279e4fd8a62925324e449f85f91251200e1a8880303a259824f2c5f10bd62ae24c6c1d72e75249e49b89270a96250a4bfc709121a0f624a9d24114bd200e1bb82d707ca04a22a3c2d707ca0ddc1a8812f0a8e075c40196750211200eb3580130a8e075c21887b7025e29322a3c12f05ae0f941bb966b0a8e254cb3a880292c33e3c812495f83da1b224a9d4b10a8f04bc16b83e506ee151c185c12906151f4e097921f24051c1e72d81491d4118366e681391bed154e0a7903e8a8f0ddc63282cf05ae0f9420b860d27d203f409796752cd6154c24d85590e0e151c3e9895124261afc24984f692a304bc4de920302263f623e9c5210fa60e444dd892d8f2645523e9c521214a3ea43c9811313751c1e05780b90926012400d81f5145d154e09796750d460c4c8c086b10d7e1d942a989b513be25544f881130a460e447d445538a8e152c4df8a0b02260e447d3454792a2256c4af851f0f1a4552189c5530626257c2a389528d473f9484e460d825e279220ad0a5213a158c84c434f82723f6a189c5490a96279a16bc351002610ac2f286ab062a0ddc0e581d12cea075c632897f195e04e461642cf80260f8c117c2b3093a0ad2115c279294508a61f182290bc908861a880af1d6107c65dd8bb683430e3c519419f8f1a2a52064c78714f502d64338480812f2a343c38a8e802708bc3838097015e02e40d080c9033e004c15f966b06a202d40fb820503fe006c3868055021a1f4c209892d015e02e416b8229044231944bf40b5845e1c1c04b80b9034202d4064819f00260afc1bb966b06a20bdc167831303e208ac1f1892c845709142f2822b185a5d6c65741f183e24792189c05525860434209834e859f1c1c05780b906a20b6416e81f5082a006c02a810d059e))) (q (ReplayFast.packedGroup 6 0xd0617c82f70f2a0d04852838515e914865528aa906822aaa28ec219060d11761ee8411003e2dfc32385a1079a11745f08bad17b911761e68391036a362222dcc990ba231e222cc93519320a8c5de43dd88560f3422c832b0a3a122c118832905761acc22d8689248e11741ee8521126a148e5868acd161e191c2f98b0a8a430cac19482bb19322ef4b528c7888bb0c7c28e832b04be007c02b927e88b710ac18f832b0a3a097c00f86c50d660bf422d847100ae17340fd8d3888b714741e6842b08b20cac245823106520aec1ee845b03fa117464c8bbd18f217441518ad088bb07f41e6893512e1116e1e6842b0462147418f832b04be122c1ee96c108b6326463a97bd1929116eb60852108ba5ef422d4521ad820cac194831f065a362c67285a913a50f766488d7f17ae0f74681451d879a08c428e8c9900da1fb4421893505911476215848b079a185412a832b06520aec19682fd0092147449a81fb12e11476195832d00920bf45de82a303f62b3222ecbc507ba333222dcbdd07ba341a22cc60323b510aea608d10883f1684208c01f2ddd0fde2c988c7116e16ba1eec033053620fa1e6c48f0773251c6884391a346235c3f791de871f16841958329063e0cb438785a9172a0de601396ee86ef0bb463e436f8fbe0d3e3f393f68697009c3d6431792de25ac2f98968861726ac1c089bc839700ac25395191de657ec44782170692464c5758077105204361ed80cd10a1014e4f789f10f0e27ca022c68d0ca5004e009804500a501666f6814b1b5d011602c801307720eec29e8045069603f410381ff0de2004c17b810d03960c2c10ec03b00c5043600983b90696103c07e804500b2107421083bb021a0d4410381ff0b42039c17f82f720d63c9c643814b260202b403190472752170c23886a104390436009810d00b20d2c21083b707720eec13a834e8617110c27342e7946e280216bc7d1088109165b3894e84430f9c3bf40ad90d21344056421d94d229d428e8a8c821b01141e6810c808b0114aee8013076e011405d86f3043a0d4417b80b90212072e2079191033f1ae427440b9803e088205ac0b51e8604fc80440b5828a052c789408785ce2292022c01307760ee41db80b9039602d40eb8045010e067c1858931028a052c78882831e39072e4c3892b0a4625ea0cfc1d7043a004c20f91b50b2104961f283e3059d02e605a81d7008a004c1db83b912f202e412289388173004c1db8045016a25e40eb801307720eec4ed89310c72067a05ac04500260edc4bc801307720eec05c8125008a0874043801307720eec4e8893113b602d40e5824584fa067e10e8087002640cc09f830f1eed02d61dc83a906fe02d431c8129061e091205ac9f9136e255c3c986cd0e46067caae80b4848b3ddc09b8fe8824b0114086c6e70dfe004c1a882f72c8a1c642108411021204342f2824909dd016e0bb904c80b3004c1a882d6808b004c1a8804500260d2c20781cb03ae0c5c1db83b907520eec02e805b259209140928c6500b217921a7c987130a02e4496897c8697004c1a89238862f004c1a8842124710c2e1878012843b0d44009821d05af075c91c421d80260ee41dd853b2bba004c1db801f043a08861208244843b004c1dc83bb07520bdc632821d0396103c8c884212f020166bb28058843b004c1dc83bb0a760d4405d81088343007c9618062810f004c1dd83b70ca9016637f8705062630d46ba808700b1059e2ea9008819336f478a40b98fa64812057c13b026e3dea043c087015e044c49b8793128102be4de87931369021e4aa879312b9016649f89bb0226256a029c351008b0c3c085401386a2014c009821d0482042a009c3510026014c1bb966b05ee016404386ed244202e4057832f085603f40e581d103d610b43da87a303ae0cdc00d80450192059c2ac84f7101a1afc3b493a9091a11e44eb4167acea0d3c84e40c98a8239ec189408780b20d440098053065e10ac0e881cb03ae10b41bb966b0a76021c37387bb062a59d406487d313720e447d4811312b1021e1bb808702ce26f41bb89bb00b20ddc4b283510026014c197842b03ae0ddc4da837700260d44029832f085a10ac0d681cb0a4625343c28a2311f622e42b8854b06a2004c029832f085a0ddc4df87ab1371059e04383510026014c197842b00b210b43c281cb0192148c36b83910e4602d4484890311ea21640cf816700260d44029832f0856072c4ad419f87ae0dba0b3ca232b0e0c5c9268113128903261a8801300a60cbc21581cb12ba01641bb801306a2014c197842b039607440eb966b0a760324b3a895081930ddc009835100a60cbc21581cb03a2075c1854087acd6278c1a8801300a60cbc21581d103ae59ac29d89df00b20d440098053065e10b43c2842b03a2072c1bb966b0a42021c54f8b2707ae044c1c88723249a3ea442e967512160c5436580b4810f016429083510026014c197842d0f0a10ac0e583772cd61b34043834b019217e42fb81672cce02d20b3d66b06a22c8c59286f106f20c52064c7850a421b34b3488f3117e26cc05ac3912cd9021e54b8ab107ae044c1c8872315da59b202cc3510026014c197842b03a259ac49983510026014c197842b03a2075c05a808700b210b40e5837701921eac49e40c9926e24fc3988709034102d604380590026) (q (ReplayFast.packedGroup 6 0x71e01a848d038e02c46414035806a072415d42f785da344215dcc831182189c4a380c5190602c466841c9891e355201ac03503920aec68f848b19f90aee0e48035057634d424a8cee85b7031464188c1049a007cb5842bb8576320c19680f3065206a417c82fd025a123c5f0902118710aee0e48c510916312a0e4cc571a7e320c0798bcf006623748bb40c59906031401082bb077211c42459275088e123426482d11a76072467e8cdf1895072607983b90576003c2389275091a008422384c905a234ec17e82f9065a0ca40d4812d096a156c62b81c91156464c66f8bd3238630ca168c0fd049a019a15dc3b90042123c238848b088e123415d86c106521e0c00784b50d660c7c363871b09d216042bf85310a5e30040df800f127e025c6ad42bb801e1acc195831f0d8e096c10f84e8818b320c062889f1a890ad669f969b179d07260a282f905fa2dec2938503025a30ca062c1c907720cac196848b009203120e4c497092217c40078104838f00d4688410588fe275a041c7e10b421324b9a400f820a0aec00782d11929003e082800f0576324431a868506ed003e0e38275038e09c416d81050dbe09e431a82ed0be20cac194831f05f60be417b8c7d207e31d433b8689056a3264183825f171e0824105800f0b42191421f83c30e7e21b421981c92326020c9cc8bbc860f0b6c31a82ed020a31f433b81c704e21b7c63a801f09162dfc69c845b046216842fd42db820a071c15d827d19290aee13a81c6820b0aec349831f0d661a5438b83290d821a043be868d038e09c4195832d05f20bdc1688d8d11360c1c5d782df04f2428416d83c3078231bc3b0853302ca041460580ef0e162492183c6c50d660bec17b82090416009c2e642db883a0b6a15dc1c705761a1c13e862685770c1c33c91db05750c1e31382d184fa071a15dc1c704e2226c17c86350cf2165417684591a6a349415d8cef09020b4216ed3990fe61fd443787e1072210fa168cd3506560ca424b8bc9057a0a8c4c842bb8c5e113c2e8847b1191071e15d82d105da071c0798459068a0c1c16e842b0d261a3434a8d791b1a1f1424d8d6e860f125c0e342dd85a20bb415d8cef0d1a341a16dc6c10d660be417b83c30782058c3b042d185760b44349889f068a071c16e80b129823342168c635079a0b4434b82db2982107c66842dd82da314216dd4c1038e0b4469282db069633ba16dc2bb038e03cc5cd83450c4a1f3c43d9251257a0de2168c491038d09ae21c887e838f0aec22e889b07720f3415d869323b6122c18f86b30d2a1c5c19486c10efa1a341a282d105ba071c5ee8d8d1af2341c2e882a3160a2c543c78b10838f071c1a282bb05b60ee422e86930d661a5434686c1003e0a1c208863f0ec611c4183826b0d821b1c1518bc0860f0a8c5f2426b8e6e276a0e3c3450c4a0aec16d82dd05a20ee422e83cd0d26476c24586c10d2a1a3402586b305ee007c14384110c7e1d8c2d08471088e18f446691cf11160c1c6b58d0b194a1cdc135851d038d0c1e35986c10ec60c7c38b8cbb060e071a28ec38115f5117615d8345128e11745e4851d079a0cac19482bd054625c228ec2892f72189a22ec2bb08ba0de42d08345175a0aec3468d4c88bb0aec346845d0a2b01fc86c445d85761a4c6a283450c4a117491f8cc71789117615d868d00fe2e5222ccb9b0d1a2eba20fc34505761a543458d252f7a189a1eec02b054654621bcc02706f20b6c69c438f8a2a3c6a15dc42b09220f341c78c99177a0aec6638b8e872317d4aac42bb879a11641e6838f19320aec5de83dd08560e44648868f20ea3254312845d119a107c31e445d8c4a222c989848d191d0e4664c8c95091635c463c42bb871e0f341958329057610ac36086b3063e1a1434491db19221df483a871708b214821c7c32b06520f3415d842b0d821acc18f832d0a3a11742f88935071e0e446c586890efa1c5c2908d8e872306d4291438f87ba0e3c20885a10721148e215851d071e122c22e83dd06560ca41e682bb178e24d41e68be10ba22b4420885a10c8e2f74259cd6b28f2236a1c7c51d08ba17c41ee832b06520f3415d842b0d821acc18f838f0a8e2f745c28689046e1df438b8be508b22ab42918aa909661e3455345478a3a11741ee832b06520f3415d8547046e11644b14547871e147422e85f106560ca41e682bb08561b04359831f17662ebc14d86890efa1c5c5da85218a4612cc4ca89990f1a26721c7c51d08ba17c41ee83cd0a422ecc1c78bac8a4324d48ea451d979e0f348ed85fd07ba104421583cd23b61a1428e854b176514761e6806d0fca464c22c918688bb10ac1e6832b06520c7c196845d0a421a3c6bf8bd70a3a1c3a290c45d079a10ac2a384b30a420cac19482bb0d660c7c19686851afe2f5c38787171b0a1164015862f132a26643c696048a4311741e68bcf0a422ebc28e8d888a4314845c38bb28a8f0f7421583cd0d660c7c2a38be117ae1a145ee862500da1fb446a863d0b421c6430f454788ba0f34215854717662eac342854b970e2eba2a3c3cd0a43355428ed405269d0d161e68d5486831acc18f8718838f1b0435982f905ee2bdc57e838b07122c240e38a42860f0be417b8521068a0c1c57d8b0116322c4c1c086d30a390c1e1a282f905ee0d045888aff15f208641c286d9060d) (ReplayFast.packedGroup 6 0x11cc9a484470b62135c3ae853c8bab04dc0a48fa7025e152c2e6827500da1f9c448875f295614f22e6c1371f350c1e26483068b372dd4254450d826e052c7ec81370a1a166c2458fc5092239bc24791df1c363f822cdc50d027e04dc7c68085029204bc0df8dcb1f3602c46168fa71f6a11c42cd45afa32618943ff8005236d143609f81371f1a05240978fdf2fbe1d7c7d3446588ea1a1425a4085826e021423284911cdd120e2e8850d0f9d11962328eee810b119409b8fcb026e05247d3812f029204dc09f8f8d0a9602140158fb52bae3f7c0588f9b23be1f948c991b7091e3f82042d691185a30ac7d38fdd0b36118c7e280852bae3e6cb458fde810b160420e80850905166e01392dd088e16e426b875d2fbd16663af87570d3115de8ef9195236d11962a58149035e04fc09b8f8d025e11942bb97b71fbd15dea6082710aee09d47cd4577ae163f6c3af841d29c2156462f8fe31fc254c4472971688cb04dc2bb968f08ca3f1401784392982129c94782711122224c11887e1009a026c01385c329b115de09f81371f1a04bc2bb8fb52e161d7c29e855b0b063f6c7f18d230b2b495c44882711e6d15de2bb81371fbe5e2c7cd4577826e15da2c8d60900ed15de2bb8fb502ea3f7a2bbc28b0ebe129c4488f371f6915c65b18b650f2a2cd22acc6790ca5152e09b814b1fb1066e01284df0335151e1a68355041d14c61468bee8a5b13f439a94208a471bb418a43d7865e0c8412f417f87ae49340bf882110b5148603b94d324d9107e2688527115e21c49c88868875f157427e8894844b089484c81af1bea03cc1d7909f083e4214891968e88bb19f412d930500c1107e1129099035e37d4079845c844b107c2488e9f036a2e1c1388225214114763e788810ff24e6227ac4c92d0d10461418bac86f3521c3fa887d2c19089632c8379044a37d21bcc37926f6427a1bcd3990fea21f43e7908f05ba0de484242dda7321fdc470862f05460b7433142258d1a01ccb819711003e093417582e5213e423c1f18411057a0c8c11293fe88bb0ebc03a445b91221f9c41e445981fa4db2219d767030110ae2ae95e88823116407e8ffb01f2104484c807308b64214219842b287a01fc3468fa708ba426c24684c182b65b1446981a888bb00cca7d81450fca509c43c93eb12d9116e22c80fd1ff6104484c801d08e249d4223909b016e051449844598822426420f8411213200cc039801d08b211c499388f7210a21ec81f843310de01fc02f843f002e0a242d0965e88b3104484c8067086710cc12a909e88670934215d03f11ee107e24790a2882301cc19583af9d3e0ebc84780332a1e428c2088ffb1f263eb2208c4112f6e4282208c0332a1e428c0d78df5195e32ac9d843af835e37d401e83af210a575485084111ff606bc6fa824d2d660a249518f33094e4e1c95c88910b42426c79b820b0eb2517a208d5d521420a2425388910fce3cdc939806b2b3e3ccc0978fa7079b0234a4543c1827e4c521d7c1af06d237d21a3c4c109862a6400d41af809606bc84f83af211e3e54a888346875f125424b84a721463a7c443888e835f06bc842804b09420cac15f96852d1d0d1e24e90a286575934a6041af835e3a7c19583c121350cae0d78e9f075e12841e6909d094e224444b888f11261f9c43788b510f21f84036843d087e09c436d8d910e621d4c85285632a161274851876f0f3a1e641a38497211e5af4a948b8d06550f360d7849b1d3d0ebe2508e4b214106be0d783af2a3a10f40508ef2878708c49649538875f0f0c84d802b035e51347fd83af1f4e055c03595a30fce156cb5143afaae25c720d7c1af1f4e0ebc0b8813110890ebe6568ca9032a3ccc1e1909b1ff605841d787f5112634ac25287df0ab6542a1d7c2710fc221c4a149559087a10fc0738231075d06be79983c32136012c0398f95195e32acb62816f035e06ac7fd43c3995a32a41e194fd25723e9c7fd8f3329da4274a89888f1126464c3f08d2a878732b465483c11d3e5354a9292b92b690f0624b804b1f2a0f0c1e08fa68787012c7ca92b929fa3ccc4358ffa878354943f388912a26126c84e43b5811e008c0b2830f09b2031a1c8c57721610de6231930c86ef174414a860086a71764ae9429985324fda1a5c02b2ab21fc48db434581ae04221a0c4732d1d02b62d0820901ce0bfc056432d88de1122048c09107690cae067858f0b0e06b4288880686530d6438b430387de57c217dc6d9072e0c0a17cc6e52d59028e051920f15750bde1de921285771b9c1a942b5898213d2124d2250ca50186030803b00725d82030c06100c609248c841bf837e031466b41bf85ee124417b848d057600d417d8c01037e0ad403542bb85ee00d40628c83001e0be403a82bb0be222a215dc2fb18360be464182bb05ee031401a800f00ea10f42f8887310ee219c8e287ef0ab60ca403882710ca61cc42968d3a8653320c09789130d4e299215dc2bb1a990c1e2d082d685f7008c17b803506560cb417c848b2aa50be624882f785760bda16dc62f11190ad63f2919317420ad462b42bb82ea320a0e4c6251119071e127820a806b251c0e38c831182189c01a80f3170e2f220e3cc83006a1964079800f06560ca435d9711049a0b6c23a92e9057a12d417487bd068100d60628cd7038e0bb4688848d0069)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5edc133495babee11dc8d242678f4e1284489826712d2403a133d00712b6099c4bfc75f12f5099e489895b0516099c4a1c679128523ee5ff903684cf244c4ad8267060a03cc47d8951849a3324ae748fba70e37e42d089510816460c7448e832bbe3932133c28b0f4e23ec33c8b7d1bba4ae46d6849d1b2e099c97b812f18e125ee74285d292e30a34ae6496f812657aa4b5c8711126348a4add0070f4e1284489895b12d3378c4b2c77700fd256e4ad89638cf20a244a1495f80524b0c99385a112bb526443d495b92b60934182801f0512257c2f882a109424e1c2d0820b057625724afc95b060a4bdc09785f10512007c150824d0be2007c25093871bf2569c2d084c92ba259144aec4771571256e3d38ced298123ee3d384a111f637946cb918300e9255e0a792f692a70a441154951a06a134478f494d851216f43ea92c9291509ce13982950c5e4f0a4a3c8f926a5251612680f305121a1c2de93cf05ca02e48cf4943a7224e1a49fd66526a50486149812084cf12648668dde82430d9c284817d28221fcc408883704ce048249cc3fd15b124d648a867092674e74a699512925f243c4474267800e099a294c4fd0aba14a2004c009294124a63d38dda903318bc281836710320b6a44fc7472916135c00c86c926321772381c7032fb91e9ebdb889f0f4e012c25094c72055240ea19902a913f1e9c48982bf202a17c44819433093a40ac13e802f0872227c03686fb0fca1f9c179930b1d01240e48987a70096128448186a52f6e17c415f8c6d18d23a1c48484a68d4b1a946bb49039226240c81647739292086c9478ef306921dca3d3c913202a00bc3d38929201a4bdca60812f04e2543c808827d04f2403c7fc867916fa02d4496c3650fc2546a494c913202a0afc0ba89248f4f401c49487a7122524a697c8912924b4e1c6fc84a71716252494785930db6224c10c87e1243a0d24b5e4913af1a3fca486c5072e45242e2e4864e91874e1c6fc86db0bb103d625389ad094e4a3c9c38df91292223c44986db09a2164c43c87e10b5a54a4b5e88c3019e0d2407a487f894e4e1c6fc8949111e224c36d859310f21f842d695292d7a22f4067887e921300ac447889323261f84b504903894200b480a48fb81e628846f248f981f2004a47ac20d041607b437986c88bff0234012801a85eb18bc14a975f26250bce17982f50f95088e11185ff23cd23ce70280f31d59065e3a9819711e309c4bca48ed82fa04eca1d48e78de6486246fc1af1be92376995888e91933f2c7ac8ec72802449a45fc78b0f1e281a45dc3a70ebe5caa1c4d2f52ee508b64dc893d071226a2113c227045a006a45ccabd23b22d1a45bc9f70bf22802457cb4723ce2af2454c08500e1229609893a72385228e1489514875b0eb4b3542fb872e0bea44fd5d31a4e01b23d5c1450f55226e25294c508a92256857888e8e8345b488985d122e51b66193833308591a9e2de86a685f71b6417d955f0e8122363178c26910f1ca4370939a90ff228c46f46d38da621fa441c29505463a3a12fc325066a097a43fc3432b26510a439c28528fd21a6139976e8b9b058c2e6485d851658e216dc43905b520fe23890948bbf128441f45b38b66177a42dc225207d1b9e37086e68d0311c434045ab8c4a16aa42ccbf925d120fe31a8e4a889711cc225416d835a05b20d5c7a5035520861428f18902b1bfc40a480d88725cf2403c2791851200e46093b08fa705f47c643a987c20d341d4842c8fa3021479781391dfd1f061dd91ca8f7b0f8c15940a3819a028a3ddc27d21151ed613e90d88dc71b8c15182951d151ec619191e885f70cf417d47ad80661eae0bc943a8efb09d43be4799ad261c5437085368efb4f240364773821a20a411c476bac9e40e42fa9426869708dc1a5476985061d9e14d94168ec709fc9b3806c8eb707d445d44f7807a00e427b40ed9f1e03b239fc4e7098d1c9617e943e817f030cbb880be8e4755cc8dc42fd85fa0254af5418383064d82386c02b27191c2600f85c90b7a191438688670e111c3e2a592331e851c3636b84ad0e131b5c00f85c90b7a1202382c7030dfe2af2378c5d120711b9e3d883288dcb5eb486246e3a09e0a4c75a46dfa14a09fc83a46d78c8a275a368c4352742083a366c4fd11051b2e141829b23a51b1e8be92728d8b09d4794431f86420c8c18f8327064a54d2361d2b7003257821a8c251003e019c8d2835104111b0676d80f31c5513161f0842c85b30d5416c842c876f0d7432742078dc613120fbc34d076e10b206bc0f70025015622188e703ee081c26180d71b060154aee46bf8b92194235dc6290fda1f9441d91430ffd1ace13f90a08d4f1a0c3a2864c8d030084223463facb2544a31ec755061e0a34af94627851a193a30fc1e525551856146971a8c070c3cae885308bab1d2c3ad93a90b92136c4af85308a1b2d6c5ae8795165d021604281370a1a372a2e6c5832cad14362868eef027e04dc7c685cd025e05242a585d50c061cc47ef861184fa5f12301c12f026e04fc7c6854b281a04bc0a48137027e3e342a585cd0baa3f7c9c487e724b6224430184a88bab3e9c3af970b181e1074476828b0ab20f2cabd868b274659147f18fdb2e2e3f822e6c5cd0baa04dcbc58fde8c073f8c2b18fda8c03475cb49844c8bf749548ef45f78042) (ReplayFast.packedGroup 6 0x4bc62a8a511dca053c7534a51a7520614167886b18b6043ca2d4a4f885e28de0a28143215528c62a194190b92128450cc28d136b28c432845438a8612744998ed5029e3a7a2eac65504e210ba2a1c5c9089e129c44887e70a8612742ea853182be14c418780fd2e7d175614684a7112222b43f385c90caa1cc49d484c909321754a958ed4926709d421745d59cb6149472e45438b920a3432a8731275213241338a5f24e6150c24e8e5a8a8734f42ea409f813e411c3be85428ee704e47df4543af1a2864827409f813e2a8c2508773013f027c2a185f112fe293c4bd875312fe5e3481f9075146a3a6413c92570ac628da22dc14f028a052c09d90a104ce3d2450f8fbc813f027c22d90f121c64134227849d1d6624cc87493af0d8b05140a5813b04ce3d24a768fbc88b7027c8238543013e116c2de8255089e2a2413386c521ca24cc9d788230296283c7a546c5889e150c04f8a8904ce116c86989330d8a4ebc411c14f029604ec84e8efd1e5d1b1633985bd04aa0a344118971141e0ef4432870f275d116e12a844f0d8a3ad4872845b04ce305c24d8a93085643aa362c5f1093a26d204fc44f013e1b1483c8a95118753f413346c58efa294204fc54304aa17c400f85bd14a25304138820d03ca1df404f919310f24664a9f821b1185027ea6092f7006610e4436888f087a129428f956f001a09e404f903f141e1b12528c54304aa113c5488a5120f63a6452b82672572305c7964a5184ea294492b45438a862a86bc6904695273d2c24e8e528a87150c5498aa115471df48384a4fa982293cb254aa192fe1df441e4a938a8612844d58a92953f09fca6049f9893203524d5c97f065520f61f6903e8a87150c227883d04ce26ac08c904f13f2412254bc279275927e64fc8f2100e6129c447919323822a5c4ab903e953709e42174a9781fa4bac24c8d3093f3052cad1855d13f1150e227883d04ce26ac2a1877d152b4bdc83c91ab2572053c7d08f2b151b40fc50fc0fd25d5150e3be854325ee04bc0198439094e5454a6093871bf2224413082790b421324006903f0c06027c7944543a5ee10e42539515298237e4447851b0a8520f64d5883d0efa295a41ec9ab143e20f408c9048907b00cc7c9926d11221f9c41e89f8943f53f45428a1e93570bb400f84a1089e2a341338a9113562a5475a8ce9209e00dc2538be90632225c118824124e2210c167829104ea0b2254aca951dca3a6495c84a72982398c97b889104e209fc097886f18e23a9a54ac01f0942113c01b8be9152a41eca60938704e209fc2d08651215628c65188654952b090401b831909364ae4bc68f2d193641fc938855d059e495c958940704f209c40928cf1207d2a4ebc6805a95231274b1b94c0951b128454694fd137d2a3654290471513434c22dc45b094d2a16a7e84a729824bdc9c38df9112204bc09f81430b4213243f386c50c064fdc81f46278ebe189a541c027050e05740ce8127025216e400c809506ea42a20cdc4df03360e9a540d5f702ca0c3cae840df8f0a163a06ac15b2d8a023424e88d30352037c06a80db25d61d6c6c1948b0ca929eeae782ef0976512a53cc603207d29761468a5c94ef055c92e4a73851219e4401824d0d561ad4a6b83a50eca194a538c6752775261e26e8027089a167ca6f45258aba1492034d6ab08e6005c4c3806894df05541ba812894db240ca6348a38942113c00f824d17d24a4445182e093ff4fec12688a31f0127d62e8831713ea17e44ff4a6b898e148c533c0112b1d18ce31793ec8a03140431949358b9e2ff449a812c94cb1fcc43d8891218d298e6ff80f31d4d297e0a2903c94bb19d4ae24a5b8aba495a52bd4fd20f529563a494de913f160c0ab94f50a7a173444f45178a2e1292529d369035119f68c9812288bb19f415f81bf04b600845fc845c94a33b7424d91530aba456a527c4a7111e464c43c91992a7e0a5c4614a4daa06129444887e729f641aa525ce3f207d291e3a287c2948b54143214a438de613a2520c8ad191928fe9299512947b09c4a7242c1a51e129ca60888f058255422acc75f0ab1177600c85dc937f26fc7714a3b8136003251cc49d1db528de24d907e946b1274748405b80b63a5a139c5d104e528c63aa869e945b278c748492f925e544a514cd2f1bf1289e77080f31c65288e9d98e58944350cc24c8fb8943f046483c4a1d81fa5d8cb544a1b9b3205dc6f34a19893a3a2a50ad5f911a12066b6f9512827b04f440c4a1385822c0a225d419051e112a507c28d2ca527ee6f894251e5d27e624c904a8453005c01c82290411278e24d906c937f05dc87149bd875e389a4ddd28f0432230a4dbc1e52c851dce0bb8eda8e471c8c31284a7112e238437c88990ee526364c6907507fe40fa4dacead28323b621fcc3f910b126ce159867093573bd43bb90f08dfb1cf494b44518df61bf4228499d852a523a319c63310ad1dce01984a7111e54648c987732381265600894ac93231264836498d87f64b6a060c12f0181099e13390149253580c16549038042093447a47a7850e2faa133d7b704ce244c3d3892901e6240c8148e81230640b247ac2892752172426b86550e9223d24c3c47304b600842e1820d2bca083c143966a930b0a342ea86548f4f1e9c13383411bb50e3e93e838f0fc925a609d8f8c84cf)) (q (ReplayFast.packedGroup 6 0x10e42538df9270e25245c5888f171a1b6c37d89bb0b2621e443f890d08a51d7600b978d00b11bcea7e80172572147c07a83c88cbf00bc252889b135a1bec32f451faab6147c92b43c984ea36ba1b9c75d0d920cec1b983c88d732e1c86d45ef849a3e020dec287037914862c489368a2b053c842445b861e057caab42a199663b5200bd7b7002d0a7e31a84a102ee5e2c7484087850610ba00bc2a106820a7c0798017010e457c8c18eda8543005c28a829f802e5e34838409f9cc2052c7714017802e027c14f82a1089e1284a42824d2862200c133828901e60afc04392f7025e050c098845b060a422222dd431094e460c4488e9b17860f3479b42a1a86212842278934853f027c0438659128a027c079824d002e021c227829f24460c3c9fd826725ee20240a181452306429a14fc09f051203cc00b8087053e0a8497b83152a1e460c01496b310110c56870814f21110a8612684a1089e256a14fc28901e60934182918325ee257cb5989511011027ebc6883d2f1a005c04f943112fe411a04fc0870942027cbc694c104e250642e4865904f226d481f409f802e027c2de8255141e0caa04fc017089e4bdc04f978d2092051409d814f04ce2a347cb409f802e113cbc6809f20ee051409d814f04ce2a347cf409f825e005c043844f2a1e4e1c6fc8a850006168426482670606180cb6e903f100e3e7200bc0870cb20bb4250844f002e0a8412680f30512027c14f845b2446172453684dd01720c9c19982bd062a4bdc09f8f8104cd116e2278659013e03cc126801f09424bdc09f808504ce2fa400a8c25093d0a7e22780870cb20a8404f80f3002e0bb4250829f08b629b45dc9183180d116e72991831e8d0a7e079897f060a460c14f94c085430a84a0c85c9002e021c32c84a11d0a4fba150c01713562a8200bc0870cb20bb400f844f25ee04bc22d824d0512027c1508017244617249d486f32c8a4b0c05c84e90d72148409f808504ce4004afc93fb063e5d22290c24d13ea3daa00bc44f010e196422d809f049a4bdc00f84a10a42052c5f480170052289ca8790e08a43113c043865908b6027c07992f70a420c147a34521a306394c1818e5a88b74bdc22d814b2f1a41aa22dd78d1e4d0c0e25388911bf2146c696409f851203cc126801f0b7a1a1c48887d5041a02e4bd2922103da0b8c2f782bd0c360c8415d840b0e31021e176844f013e03cc181807f0a42228c04390d9049a032c26f82670d82050c8504087825e03cc03f824d05da113c22d808704ce03f4b5480670886573c5184087835a051468e80871aca29ea451c09f05da0c0c8b2809f05da0c0c290824d089e228c13389ff029242844a683a493ff0bb404f83031ed925363368f8091470bb404f83030a4204fc7b6445b88b6438a290c09f05da0c0c29091648d830a1c540451581e61452290c09f05da0c0c02586c100d61f9c24c8a6522b10c0e07984a1089e1484a19941925ee0c0ca188a6d17c630544ff8a5e86074bdc12682890a42172496194332446113c181830f2d6628dc1334303a5ee04bc126852124464ea437982890b924b0c05c92c92866007c22789f909d2099c35c93fb063e017c7c0841d23220fa418196b9078e077c25380850e62156c4488f7914823c32290c24d0942113c97b812f0a422534a4288a31006099c0a1813114ae24d48464a5792fe25ec1e68fae91472534a4292f70a420a24079844f14ae3ad46748f4b1146297e09f826694af5214144824d003e1284227897f12f61d645f480172586082432292192bd929460a18a50929b4bdc290812f049a295c52f879b129a315252fd2f70a420a24079844f14be3ad48728ce9028a228c1334a5f94ae0934250844f12a228dc401826694af093400f84a1089e293c4a28be9002e289a527d0e502963d2a513c24d003e569a4fcc145027e3de2290c289049a128422786790a425214b1993d30b42289c401826713f2050c09893871f45289e9e985a1051219e4b1994850942113c2a58267028604fc9c38f2e8a4319e4097824d0942113c5398267028a050c09f8a27149e14843cd894d1f111486019844f14e6099c33c84a10a420c147c98fad14430a24361824d2b9e0c3c5104a4f889e128433c8a7304ce051409f8a2700663e4c24c8f72944f04bc14480f3049a012c4048e5b0f36573c18786c3144e28862e38c7708ee1c6c4574935a90a0a24126895a900703f4859454b8512093400f880317d20c9ca0945218066113c53982671f26152ca1e80330cf249b47c98521111e05bc8c9887914424664a9f808d052224d22a5c49921bd046624c8f44813f0bb404f81190a9641c2518d0a1029e45422a5c77d0a9526468ca93f68897170c12a92ad0895152e2a582ed013e04648b2454b85da027c08c8a388a8712ec99e82ee8233150c2a5811920e5152e2a589912862046481f92f702923c9a4c8c54b023240fc4c8814f20d5264608c906b275213241d789908a9700cc9d485c9003e0a3430a9379094e223c8c991c102de57bc2a58c871309152e27484c325ee04bc093854b1df604ec79445438b92150ca188a31149e295cbc6903f02923cb252bc54328621724518893320e5294609f8f3a949f172430a4a318c2a127497b8e9f029239622a1c543146a41ca4c2c5c91309150e2278543146209d45278267085e) (q (ReplayFast.packedGroup 6 0x6cc7c28e610c5e126c40c8f7c862b4bdc0a581b1089e010400b84a1298e0c0e02c8f852a223dfa08cd2f7029e04ec0a5812f089e0164a7e826700825e347958e4f1df640fc2e48185051a4a3c08c8126836310e40d881d9a5ee09f4314938924ae229c3f241b180b206c4027d571009d06c602081d9036250cc16041b183b206c402094c1147a0b020d8c1d9089e0164a7e82670082005c25084fb25ee04ec76d83030362457a181c4fb10d63e82160c05925ee129ca60812f029e224c13883a3214107660ec8511008250cc97b849d013d076697b94c1029609d424e8e4e80b3129cbbb844f0942005c02081d900b10a7e6d8814f1b710986146938e8437173434b41d99c56072ea6381b385124dc20d7c08d057e03140138287061e150c0bd85b916990166ab88058822b0a3435f40f58b92189a04dcdcb0276183202cd38900b259340364059802e01649fb8dee80b301ac1768041002e01b42e4809b013218549fb805881370f244c2978d17210106ab893892ae20102040ca3b009901060208081009f129c036806b005e10e4448888f1126464c43c82f30fc246648e084512a52013c0268217019a0f6c1a4826504c2215c3e584bd022a026c3e64041aae203d4035806d039606cc3dd84a704e203d4040844f11261f8402081af04ce076413c8e9a83b303d4040849d25f221ac53095110ee642320d7c143035d0106040802f009a039c0278231025e03d4020844f0fa2086c13381d91d36052472941d9aeb20614008801903b2108c9ff421b81ea02040178017028627ea0d9c1cb036603d486c41b380da09c402081b30ab2020407a90d72a22436a0e5c0f527ee411a07ac08101ea575410d87230395086e07a8175053d03d604080f50582249207ac081043603d4250956f0fce01b418180810082144418a4303a14209fc02d40f5810203d410dc2bf124903d6020897f01021444250817717b621fa040c5df010203d4253884b039753042538df9270e223c36d919310f24664a9f821b04fa176207ac08100e603d403f80172baa1df46f740f581024bdc09780730082005c4bf897b01ea01d48c189631bfe052409c8dc1079a372a07ac081002e1df46f54081802e03d40e580170101072e25086f30d8903d6020801712fe03d40e594c125f2269a0e5d4c112c625fc00b8c730ba2005c4bf896318e625ec3a984a7112e238413c8d9b214a126cade909c81eb01044bf8017089e5e346cc903f25ee05240a181391b5e099c4358dca8083010418180f521a60b04039836f00fe322c83c8c892baa072ca60436f8c6a0c561cf887e823308c496440f5862a0dbc143830325ee04bc49683150232010418192f7029603d41ecd7b71e910dbe020830301ea0b04823431580820c0c97b814b029e03d422794fd04ce00cc4118c9f193a1574a8995b1111e42fc4494119862a0afc020830325ee052c09780f5089e53f4133891117e62fc408c8a4f230655bc48485171a590466020830325ee03d438783150512052c097836f111e544c08c431580820c0c97b814f062a0b0481f431580820c0c97b812f01ea113ca7e82671222228a07ac03308724bdc28f96e710f20bcc22880f52baa072a181c041006601cc00b83031c0e0c5403f80750512543c4a18e36862b005c3be8dec8607010400b8e0500e6005c97b92b9235604bc0a7851f1b9609c4b73831500fe0c0c1b78dff0eba37021b7c8792a7e173c8c991c102de466414886790ce2194432987010e520bf40934315a5ee147c0a792b9002e0f243ae877d207d010602090d300823ab41b783d925ee04bc18a844f29fa099c01780410996224c3f094c1009e0134138823101ce1eec20e957908121c3a265c13b025e1294a89855b104610740c781df030a3ee218ac0411d5a113c1ec94fd04ce010424e92f7025e053c18a9511149e2444846431586de01041ec844f29fa099c97c92f7029604bc18a89111e8d0f6602088f306dd01061b782bf02ea24941ec836f02ea005c250844f1b4a38d425388910fce21bc035806d087a10fc0978279099216846fb86031b721ccc0428267030a4be424e804108f638ccb038e3687b30dbc0ba80f525720dbc0ba801725ee053c26583d91b7e1d7485044cb829e4ae400b8d930eba366a1ecc39f06de4bdc00b813b1b96113ca7e826709424be40c2849d093611ec02085ed13aa0f64a8986fb08722244447886f087a10fc36d851b09961ffc28a85d10c5514560a7801714c61d74bc443d9829e4ae400b909d0eba36ea1b7c3d921a60f641b7851525ed177e00b8e0487b30dbc97b83d92f16177c81f814f1d250f661ec92f706de113c07a978d207e3a4c0a4814302723ca4133886b1f3903d6a7e80f487b34bdc1b783d88de75e2c50d43d9802e38940a783d90a3d1b160bb8daa86df0dbc362978b208d1b161b78635094205dcbc58e9325724bdc3ae8e4e86df005c97b812f0de6228c36290e32092381c146836f06c91b160978017089e051409d8267121a244436290e90f6a296a488c28d0c7a0d943f0889324ee1292486cd9d10d6371a451c8a32f1a4122451c14b2f1a3c82379d2f7025e1284379875d137e226e146951d18e11d760978017089e53f409d851f04ce09c4638887710e21f8c44983652a26372ca768e268de74bdc25086f3137e0e7c3ae887f805e) (ReplayFast.packedGroup 6 0x16f432641219dbe3f8c090915c823f047c2b788b11ba640721b0c3611d5e402c0b88fb886c30c5473e81731cd10c2685690dc82070944184841b02060d82009c0fb002631dc8c848bf91ca13b410548b7938a5f4c4f443a1a40e21da08fc3a1023e408a3cbd2cf0e162f9c3cb8a089163159c2af901a8adf15bc5ff8563205d02be05780851e1d22b64f489a513de27ac2f988ea914f59143e148a3940228143c38a028ebb2d7c5ae878b165d1c8e391875c90ff00449574877938e28043c78a048753280c5008795138d0e0e09381290752299a1c0c3830701212e58f8b1b07162cea255c4ab2131208e4e688bf17da272240cc1db203e078a3eec08d12011f4e2a9906a8f9b27643c389dc8ae3237c84c4397803257621c9c57116662d843c58b30870f291c9de87c287070e4c1c383828727267c1c989ae870b10bc84c430b916e25b208dc11b06160e141cb899e8f6b2c7484c4773a14a1dae0a781391fd91d7689c8f652daa43423a0cb5f16b61e3c5974733944a29fc5454723a84e1c3e87690e708563d32379c07521dd1b16a45864e8d4b02340118f8b018d0e861d088fa8d2f3dcc077902e88131024a89467d88f21dc2318c5890c262742315d0750ad241aa309d27b0aba25822b5c56b2e4d18361f995168bdb1e142c3438192e625d41c089768bbf3b34487913a8bbb09c46c8436582f2050c1b245cf80561eac2ae92b9094a56c42d1c88f0cfa57ea2bac14d0fb915b63f291931301156601587aa8a8703cc82945298ad63b52292c01d24c5147e72386130f85145e2b785652239039600e953d01c91456754904321063ec409090ba89f754bc3f2883b232658c448744bd829612f2278cfc324763d3a272c8331f9248ec7ab44cb9066443225fd1e70ce1010e82b80431e4508a603687e71122544c882418b849a007c114818a81ef008c187815f01ee555225ec55f09fa30fa25cc16101fa007c04695f911a6578449f4409912222b429243db829e04ec73343cda4ba07821e4d3010126006a1d1c085182239421b7c15726c90c1e8e38528847b522c32641d98ce6055c06a85dd2915046630a80d4822f05843268cc127c503560ab83070c99020eb6e8153268e061c2724059823219e402c8b7d25f2020a02cc0590932003484c811928660dbc0ec92f9010603549e9823d0b42509c08b436f801a426408c943306de020c9e9957f0b421d241d181571a2a1c921d1c00d022e509c09c8fca86df4be408c41d9801a0764977943883b3470418a800d03b240721b2c5671fd50b0628482c0862b05e43e943078eb21d24278948a860b021409c8f0286071934183853685e30c84a8b42c186ce52220d9c28d08b600645f741b1899a134c46c4117801a4312068c4030ada070a041c083001a4492067c13f274e5102041c1b1089e033c04180c988f606ca041c0cf001a045c06480cf010629cc160800d200a50f47d9803305e2426418187e523265104068430384f25892178c679089e056451042c1801a0b0484c814f284e16849e942c18cf20a2c160919323821264328816f0b422ff4a1381d912d10b063f2886d29f6549421e84b91f190766019800d2882470c7e740c9889e032423d80cf036719e44eb4117860a432a064c0cf010629cc019800d022e19e414480c8822f3cfc80286c701a3126486440c9801a4ae40648574819f020c067800d20ca41140688de9022e1dac097814f21320a340d940d1801a033c822906518f631fc0418033022e076484c814f287601acb6694270fca13242d1919310f254dc06882c11fe25b747cc93cb1886309a160c00d02f2126483141d9801a0a340ec8ff102be03f463892eb10ee3e643f7952483b30034a1e81451f3212e4b664117819e045a041c083036350cc08c4083801a020c24e8ecc810700340419099029e046433c800d2132113c14481b108f609e457241b1851219e400680f30aea3aaa08cc00d019e417a041c119019e06c41458679001a0c3c160849d1d563684017808303b239fa160c00d089e03cc1268a2105e23aaa0ecc15f03670d943f1887718e1020e0a294fb2d9a509c04187e88363003482f4119801a3d6400692b9093a3aaa08bc00d1e4a4ae482240cf8efa0162044d2e100e102062c389d080b3003424e8ec6809f04549ba93a8809b11ec4b34041841e167422f401789a222c49d9400daf6e01640278041002e1284227800d0326022400681190082005c250844f286213ecbc6804c801b01040d885c301020032044c11922a1003602081b10b8617c4bc6800c809b113c352906a801b01640178041004e10e494792f7094e2524a6082311122223c449821904e2083443c87e103ca54a4026800d0692033c25f82391052231404481170ffe34b431841b1836606c4181844f00b2532c13381190082009c00b84a1251e4bdc4a482310292173c3a090a10b9a11fc34b8601157a457a0d8c041002e06c20d9d78d036628e2040c059005e01040138439251e4bdc25394c1046222444498271041a1f840f2808083670104a198a3483631284602411980b2013c21c81d90082005c250844f25ee053c08c81b12f1a06cc1589683214106cebc6804102324bdc0a7813b05da113ca7e8267207e41c44c28bbf10d630720d8c119089e010400b84a109f60b0208cd2f7029606c40208119062a)))) (q (q (ReplayFast.packedGroup 6 0x81c2d0838b2a2e1f04104859d0ce21aa40c542d384460b4c33840c9892a0322161c4990585183690686af0d7a1d922ebcae115ce17cc57143bda1f6448482c893f0b350b0e31a8059092a12fc10382c3240e1b5c1de93a90bae1d24297910d0f2e1c0433789868baf0ef431a8059092a12fc10393a909921cc41dfd10321ea102488243bd8dae0ef49e9863500b2125425f82070ebe0b0c1df82710c92250c606860d0ab6175a306c271128607e490387972412560a1dfc059092a1b5c1de93d30c6a12fc103875f0586481cb268943181a18342ad83be8c1b19449e9863500b2125425f82070ebe303430682e70cd22582306c93912b50ef631a8059092a12fc10382c7077a09c41468649128630343fe85d792b6164e1fe89c6877b12741638059092a0ef4b268943181a1ff41dfc95b07fa25da1dec66d00b2125431a84bf040e0b0c90383bf07620ef42c6811f126e1e5c3358a2e877b18d402c8495097e081c1df82c3077a0b1c37686d70b8e161c31a8059092a12fc10382c3240e1e5c30681de877f161c24a80590c6a12fc10382c3058e19b4376801f0dae08442ce92070cb2242408f893712fa270c45b89a513d627bc36e85930be60efc2eb49098c6a016424a84bf040e0b1c16192070dae171c33487968ddb481c118847b07ae545c4ec89c113ba1e3c8808e172bf63b12336c58703e227b2163c6d727a50b0e36b863500b2125425f82071212192410582c715ae167416183278e921d7c9378987064e148a161c63500b2125425f82071212192436b820b11ca2504161964d124a19a42c381f11a310b0e02c8495128218d425f82071212192416393a909921b5c10588e50dda283c1de83b10086161c0f884e9200219a433682c314662bbc8f780ae92c30ff456d878d15b90b0e1618a1315690b1e24a863500b212fc10389090c921b5c4a082c708ee007c10681ed0172082c47289e5220d0b1e23d8967058e27024a6c01f11ca48a4acb835f00bd08f65338041047a1e24849494b8616252688890fb08124462484c94912821b5c24a80590ca209c41468943181a20cc48483fd166e2ce42fc8ab6906743ec4199118929318d402c8495097e482c10349418cf253a21e4c3c92bd52426173895a9097163408f89ec8daf12542e484770dad1c7e8f389b28daf016424a8635097e1b5c10346a9999e33cc67f894b1899131623d86d6897f0bb467742078932081a1cdd59706310bee7d2813b212109461289301294902ce53380b314850b1e4e9820b12f2239416389d90bf24162103c2070cea0bec326417b82f651821c5c32f07ce0f8c25f42fb8b9212542628289051a0e6c10281fd04e2303417d86a908ee019c4ed89a325420e2c1f089b08d53081c262839b0b9207f417d849508ee19d424a80590d521c1468246a9884e105c00f849526022fa217dc495098a09c414685c9181a081431a811b122a11dc17d439b898a081c33a839b0c8f07f4326439b840e19d43268495098a0a34144827100b216842e48205181a11ec4b389db134624b41cd94268bab11dc25544c5aad6081a1e4c01f04a207cc1e496648957007c031835126010e5604793fe870711ec4eb42e7a0a2158c82b4207840e0a34173871f003e55fc24a8059221a191c21884c50b9249bc30083830ab61054b7c85d48707016424a828d0c9a10c413889612486073c25583830f1219a41ca438388620e0cbc083e105b11316103828d2afe016424a8271221a191c218871f181a1aa4262847723c6276c3c989d88d53075c23b91e300ce275c8d087cc898b27b44b088e506b21314354464780b21254abf82070c8e193438f801f109618044a0484b80b212541468271129230341fe8477138117563c485d521e91e2609c81491e01191e14682710b92081432389431292242420a83fd10962cec9048789167924264a191d716de482442584aa840f016424a86550b9225344b186550ca6081c2e4849508ee24224b1c059092a19542e4894d0ca6475c4a0c66910450b9e173828d04e255fc24a80591281258633480529283250c3fe8c0d12b60ff44af8739139627c421881d5029e25024afd4c121ed12aea5f84aa92b7495c8284951829e42e2458ca672aad0b9e17386548ffb530420a90f90ffa43da021d05100864152278d0f909e23ae22e3d101222e430c88e89250aba13f485685311ead0ca683a827512850b9eabf849500b217242e3895104e20a3432381fd128624d42d0894911620ff44e3896d06521ec48f382e692a32544334865292a3016424a85c923ae253423b87cc90970ff442547bd8f7a19c24a6d10112f6430a4a4d05112f6410a49bd101222e53f480b49258dbe249238fc9370c9a19a402c8495298e11ec49b865504e2250c3e688e523c61254a63847b0e3d250ea609100926f171c24a94c708f655fc02c8635093a24dc33489d6926f24dc472832905f524fe87d8569222124de3e691011c2e448483a961b1d8924d688891190ffa424a496ce01217a08dc8214925a202445c48690a49223424484e90830b9e37ca38fc63505f7276c4d189dd13821c7c3c582fa921b053c21748fb93ba23ec5998b2c921319a43e6c7cd13b523ee5a18b410f0e2cfa475cccf19e633ecb378cfe83170a24a1984950315231603a90bc91634264848909d2cde420a2b7c6730837) (q (ReplayFast.packedGroup 6 0x16f402682550ce602f430d85e3009e07bc52e94e3237e18d425f87c30f8e0e1c2ad8589044e038408d8095030e04b2070c63500b2125425f811b01c2060c46880950e7d046eb26806d24ae1f9487c8eb91f861ed448740bd808219cc2de804d03de013c05e860502361e84326411b80821c443898059092a16f452e964d0ce60954a7191bf0c6a12fc338864d0d4e1cc4364824302360cc427c82512d3a4f9a08dc01f05664c0419a882d09f2023c12840bd83de010438887130ce616f4026825514ba538c8df863500b2125425f823d066213e411087450d92046c04a8251098e522c05b80bd16b1046e02c8495008219cc0268255009e16f40f78a5d0c6a12fca718713047a1de419884f904421ebc08d964d0e62090c8df87110e8a1b240fa80fd04a1046e7c4811b02d6068c53e42518576139c53384c683eb125419884f9008209540fa4243a16a42e484190bb12a20c1c037423da602465a0fac9952d3a131a0e9c1d300cd07be0208673093219b2071d2572201034e370825527d21c64915832306422d6415986050ce1013e0268041051219ccaf6404d893201040268059092a16f433980e3009e29c49c78271019221dc02084950b7a19cc23c866f0c3103267628e1720ea15b4036404f8192016424a81ef009e07d424a80d303f219f2103c33305661c0a08dd2d302d624f2027c11b009e038c064804100b212548df85bd0ce618d425f81f50486218c48a91f506620ccc1c38651012a01240fd41f581c601042de8673092a1702027c11b00b2125402080c903de038c339804f10ee482439492132b05046e02c8495008203240f780e30b7a19ccae683a9009e1f0c48a811b03f21702071c0410b7a19cc07182530c9a506c0fa4203a1323a74272909c83eb01042de867300b2125406480d301c6181c32681f90c2e221c0f7867107661dc2071c059092a010402680c90dfe46fc2de86730c6a12fc11086e101c629c43a4941b27d21b24192832114ce13e443184c70a5e081c33e90a481c708843708059092a010406486ff237e19cc31a84bf110e07bc33687450f5e1b2407181f5040619f415d808f047a038409580bd27cd08f696981a302d6249a101c86306620fac27c831283eb11e431890f881c701048df863500b2125425f86ff04421b8433980c90cda1d1436487af03de16f423c861d0bc6034c113867d040607d415d808f01c61d6c9f38049017a133a113c86323ea0cc40c3809509f24d1c39f42218ade0102103c9ed082a164c17341ef994e328c84c89111d39034e02085bd271d032602080938b7a098202ed3e9235a094c105405782760214780404fa202343468491171d8a430c70b85cf22390136020867329d5010624e80c9008219d42e493a9099218d402c8495097e081c3a9804d0e62126402781ef1291013e026863500b2125425f820700821d4c06487a30cea12649d4805d09e60eac98684c90d7e1edc3a787550e6248b402b870301260f9420b831301a604a487c910f0d46013a0f7c6e70615013631a8059092a12fc10380410cea1d54026805d058e1d3c3a980c927524c3435f805703de07e4b2681fb098613a42ff91f52b060bec1c24093acca07ec128809309d1032624a80410cea062a026c0c9008219d436b863500b2125425f82070ea61cc424c804d275213244a5404d8c6a016424a84bf040e010433a86d70ca209c406487550ea61cc4606804d08ee2d1a064c49d0dae017400f863500b2125425f820700821e8433a82c70e9e591438d820f06460c842ce89b280bb125402086750209013e81e8266809b43ec88c911109fa15740a793828083127424c804d261a172401393a9286618d402c8495097e081c16186e7009e531c3af926f0a6a14bc910805d04161924020405d88620d5402e881880835934020823d085e43ea027c059092a0134a1982c30c6a12fc103804f0c92161c0f880c92c9a25f2064c6490b92009c373837f077608442ce88ac809f50cc02781150d7a1ca43d885eb0f79013624e84990c6a016424a84bf040e01343af82c301924f4c110964d128611dc24a863500b212fc103864927a61d7cb2686e70cce175c4194221892a062e23b89d6819318d402c8495097e081c0268749058608843af8645071603243d8871e819318d402c8495097e081c02687490586088432287090c961d7c37382d30192062c401854a819318d425f847b118a1c144578abd2bd60c8c0f58395044d013624e84990c6a016424a84bf040e0b0c064804d04be0ca41de8649079210c4b2685c7181a1ff44be924312be053c49543c98c6a016424a84bf040e0b0c064804d003e097c19483bd0c920eec10884770d6e0f242c6811f13a10f260eb81f113a10ef6328828d080a0b641f3860d0ce10ca612f8059092a18d425f820705860324026801f06520ef432492c30416488447c805e877b007c373865104e20a343d8893508be01042f586bd2425097e02c84950c6a12fc10382c3019201342d08645071623ac12f835507921d2c216425f8c6a016424a84bf040e1914161838b01921684475864b0baa01363738635097e11ec4ec84c513a619ac026835504be0f5c8c289d50be60ef2335c6f7125a17e487d8e131a02446476085cf2221032633c8289019229cc328818b849a007c1448679058618d402c8495097e) (ReplayFast.packedGroup 6 0x2cba047c1bf00250176aa4806c80a3010489640138026014405e866d0ebe1b7c02080d280a3017400f8013008202f4912808f00a203f406a87490ebe1d640b08cc1014a1b24af581ed0ca2287429791ff0a8e2062052c6d910ed014602880bd01aa01740478041244a032491083ab0a2206b4070852f0a66073c49e8a01135226e44fb89e1045a25643678343022602940a84051817a03540098041056e192c02880ae81ab02f402e808f0082045a051ca0d142e29a40518a488193010405e922500ba21dc047c08f019209548d693e907350326903894c811f007c2de864b06ba48a4472817a80bb004c05e80410cda1d7c02e86df01a5017633680c9004602f43ac875f0e92004c02082b7244a017406a80d7011e1b6436485b3093d035e0ff887681ab50c4bda405d8cda032401180bd0eb21d7c3a48013008203542de805d011e1b6436486510b6609c40ec405d817a004c33680c901aa16f4020922510ee4fa40fd805c81ab1d7c01187590e92010491280d50dce023c36c91eb2bd60c2c83740d58e2a21da064c1b30b7a02f4336875f0026010406b9075214a1b7c063800d0192035436c85b30232048206ac75f214a41d42de82b701c6094c29185b32b061d7c8fa88630666035206bc0bd0cda1d7c020922501ae48841d5966303ed035e06b81b3017a19b43af801300820adc9128877057607ec0ffc0e304a646b20fdc041017a489400988770dfe09c42de866d0ebe40fc0ec85b3023247d4ac140d7836616f405e866d0ebe010491280d724420eac02e81f781c214cc1168570836702f4336875f0e92004c02082b7244a5ed401385c92752015c29a852f01c241d40d992210f621b648f586d1130d06ce07181e31726232a06bc05d10ed031e8a588491da5023e0b08cc1011e136406b80c6809b05540944013802616f440240138512194405e870903aa0a240208013017a0134028875f03aa06cc8528289008207ec37981f703fe0e020fbc2892bda075402082e3090208f20eac2890d7d06ce1448651017a06cc14480410e12004ebda8413049a004c47782e4836702f41448041244a07ec43b40518ebe1d248fa886302ae0ccc392404f96562d3c3c78b52809b0a2435f805103ee0a2405e804f009a1942057c9971306098c4dc404d85120104384921b0d6a0134009c4130846004a027d0a505120104af681d5009e129c44887e7015e31043b5806a815f213c035404fa3ea218c1f59347109e4bda026c1d5214a168490d804f0e5631043b5804c80a307dc144841d2bda02f402081fb03aa1bcc10180af0462097c253888f11260acc3f0805101ce06ccaac8eed1cca10ac773425f9dee57ec72440af8e96283c10592c907620bdc09580af0e65080e3a58709040507568a591471da6075486842038b420a2420e95ed04be129c44788930fc20acc161815f061e33c4101885f053d0b0e9c3870e856738e470790af1c790a7e171820907d24df212fd17922ea59bc87941f7817a07dc020825e84c32a2c3c68a8e84bf1b9c08bd225022d07de05e8041244a0a240fd81f684070c3c6789557018609641be84c3066657aa0fdd2071a6e48a20fbc1f10b0e1d020ecc1f7001a07620fbce8d036a41720ecd069036a3a3a08dc11b21fd02f620d80bc81c725b44e382c5132d02f60718041093e02f402097370cda478c329827103ee076406941f7807a007c323805f03a2075c29e41d989021f320eac2dd1c4502f605e80410ca609c4069d4c101a502f605e83a8812f025c545417ba5820c6208dc77d1da1004e1268012822f161c07040e38b921932069d14b036a3b4a05ed1d70c9901663c0877b06421ab438b4057ad264ea2027c84f0e450136a138eb721da439c4978fc08027004c9a94041893a0102024c057010a3d4a020c4950c6a016425f8041237e19cc02493a92866262437580d314aa12640208673009e012624c84950c6a016425f80bd008219cc2de864d0eb21d248df92f90ca2034c3648627009a4eec21881d904e21ec412f80e304aa48b416c80c90ce20cc43038609009203840fd81d5011e24c43c4820281c7010433985bd017a194497c804d2776193424a863500b212fc3ac8749237e034c364862708620764138811b003e038c2648117085a07dc192959714ce13e40bd40e193da28043c68a04817b126405e80410b7a19ccb75849500b2038212fc3e72a2d046e24a80410ce6046c23c8a8684a359cc14f42439182240a11ec5f1117108a613b8376844f28dc6244221a3ae22fa076c54101d9081e450898483eb11cc22e41ef8b6e167a0c1c6fb0b5505ae02093ee82370134b31822081c7556c28a40bda5f20102026c041237e19cc31a8059092a12fc02694332752262437580bd09ae1d2436480d3866e081a05ec499008219cc026804f93121cc49d484c900b212541df404d8932016424a8041009a013ca4285bd0c2a5934538867304aa538c8df8635097e02f430d85e301a6046433780e281a718d425f864d0eb21d2436486152c9a007c28a955b0992045c3bf80d301c5045e198832109f24f9c53540e390ee440480b851701c5034e32687590c6a12fc8c8811709e2132c88240bd808216f4339864d14e2521406982f12835013e24c8041009a16f43398255017a186c337804e81c35934881822921e9013e02c84950082))) (q (ReplayFast.packedGroup 6 0x41601e8346819f033c89540ed829e052c09d90a11ec2287c7e940cf81da033c08281f9159642620fcc2772252386411b837f035a260c4b681f903fa26a44fb85a71592475419e83d1080d041604b80ed0209061e0a795c0820b041487a4133aeba4262082d129040208a4102404d830e0dc402640cf81da07dc0678105026607fc26f825282670a0c4c1813312da125c894823704310416067809788ce025c91740cf81da033c082413383fa5602067c0ed03ee0984099828309be0a7c76390f520323d6401980ce853f0a0c89490f500da1fb43f288e110f20a7c10286250ba23a9478d429fa816081624e912c82670984099855b0506008422685a100da1fb446a8a448267098407681f70506008422685a120320f047ac84dd02662dc44c18a01040a1b4c4d44133a03222748bf90990c423f2c099882500dd09860fb81ff8b1207fc4f6422389fa05142b095c0843b479c111821c81db03b424b849523be1f948c987ed11c2210c116421999663682076c1f701da098487a91df0fca203c3f688d5087244bc2c182190c4a3874a3287312df23f2a10ccd1109ba170c937912d093a0862130d1df0fca43d413081f684c71cc4b7c4261ae62449211eccb31d9103b611e81f7203209840c9858901da27b2130ce1907a643d212fd7451c31094e08389230f223862124ccb31cad08f62399791040108b66878d131d8e070c8964219a25e3454464889f225908066598ec683ff03b480c41f7a0da449c8ac800d220a125c1808ed683db32cc75f4097892a025a0ecc00d220907162c4861313d9070e14186250536104436591b704ae46e4a4896210cc608645d2803107be0c720a3c7f90391037e14197c481a30a2448540afad86025e7db967e811f023c06880af012d034604b898900821e1406f80d7114501663c28b5d00b203443c391e316b504062c7805881df17249d4943111ce082a057c0af0bd9037e3c2914880b31e145af9737244a016206bd737075103463c2875d00b3016428640af8a5e4ea2052c40301470a5413a80ae812f025c051804f0f0a0294218898d138d02964d080a4812f025c8938097009e409c068909d02860e22068cb7d014b013c3c2884a8147013c8138097814a028c04b81f70ace0764027878500a21dbc06b80ef213210c44c6810104e21e144c6843101be010406841018f0a0104124827915b903be06f8e3e81af076402781f7012e028c02880ef051a18843c2898d04e21dbc2b3804100e21f94444855501ae3e62077c0510ede1e1402082492c6610c44c68b3c81a32cd49128302814b028c0fb81d9009e01043c2858f0401028e0fb81d9009e025c1448b7d00824264051876f0ace1e1406f8041213209e40f640a387fe159c0a180a31da203cc710806b0fd6209c81881c502de05cc0778fd52d8a3d8a04bc0d103ee07640529099224a025c21b81470e72040204bc567008244dc27e8147012d03460fb81d9014a42641ff804f0f0a16342b3804103fe433a052c1d903ee013c3c2858d0386010410080d10ede159c052840303f64182101c071215e1f92068c567008244dc83484fd028a42b4a7d8f630fd6209c9c280d11faa05bc5fe42018ace1e1482290cf080607fe3b780a48387013c3c2858d03ee159c0ec8041051607fc3b79137219e13f43b78567028a29d4a7d90ad27061fac7b1878b104e05640e181731fa907fe3c280a516be0fd491283f10a1a0edc17141fba15e13520fbc04f03b240620f6c24915e1076602787850b1e023a0d9c49704cd05ee0b796c506c1038e2368ef881470d940a18f74812f1ce49c1408f8ac627b2027c785008206b404780e3009e05ec69081b320c607640ab818510d65df4afc8f5d0e5a268484e83fd029229643d883e1085a17941ac835704c2025c051852f14e907667e78041227e418c4d0909d04fe04e403887ed107621a20d9c0e3008205ec89f804f011e2df461e909d04f23f3c09c880700e2000c3f292f9092e21e489d932721f105ee04780e3001a125c882411d827209e41b3822b00e20a443f687e5059e20ec407816f0239013e0719127011e038c027909d02f600340d9417b8ad209e492b404f8082038c0bd863505da038c027906c8367125c887417b84ea4fdc3f687e710862384448915b0c5e0a5449484a8809f023c079804e82430c6409040d7857e0a5406b83f102f5063627e843705e905ee59e87b1057e0a548f68b1681c7023c3c2804101c65cdc9128151092e547c23c8b4f16a21e5459540e3adf6038a027c08f0f0a010420e8169007e4be41f886ff092e11ec02741518f020fc40c682ce824b0e741cc879c81c7038c0284121824a10b2071c0e30ac6166a08bc00d092e4302071c04101c644b201fc169055a0a2c20e82eb127600fc328865304021d2c4b740e3811e038c0208563001a495c24b8279212d038e02080e316fa41ca071c08f0082038c83985630f0a0104145841d02d20bac1f881170be2348c448886f0f0a10fc2d083a10c9d045e1cf80f30c6a4be424b8e4122de197c88f40e38082413c07992f9092e0e0a06bcb172e6e2c1a047c0d701c6045c047411984fe02ba08bc78510922f24009408f8f0a023a071c0d70f0a010469a801281af1e1406ac63505da004a069c2b7132d032644a9512817b010476e40afa5b201b2052cb5f2e6e) (q (ReplayFast.packedGroup 6 0x13a047c08f20a6003482f808f80b2037c069849b00a2023c24d81d881a7034c19e80de81a70164020807301be0034885829b01a5037e02c804100a21e1406f815103ae03d4a18909907fa44b410080370242271a100ce571106073a0ebc15100a21e14763849b0cd9073e13f81492c55034e02080d282a30d0c02c411387fa028a06fc0590082014402780df0936003415b899705260a5476140df80b20144027849b1d8e0164028804f093621241b2405980b241c402c80510226037c2cd85630539044e06f805904ed037e89580598576025c06f805905e1037e82f80598576025c06f873100a20aec01087850682180402c849b02a2228a02cc05101be1cdc39881d705760164010878506821804156816324b614f40b18785001a228c1d4893d2412073c4dc89592f02044c1be41d780a20aec02c80210f0a0d0430080df0e621cdc84c816324b614f4100803702a22dbc20781d7039e017c1678241045d0166028805905f201443c282bb14060a8401e8467253a0e82150c05905e20a8217cc73520d50a8682f8059857601441ce80df0e621cd402c849705410166028878505f20e6c1d8849b0b0e127402c43b1801a0e0a1d0d67f0dd6043c3b042f988e60be21cec0512fb6037a0a8c49d02a10be612a85c32da2188c9f482f916b10e6e2b481048717158c5164387873a4ce426487ed2bca23542d0935e85ef1b8c06942bb857641c415d904705761ddc1cd8e91001a414c5c382f685770e1c86c838707361ddc15d8eda870f0e6c006838700a232cc1d087851d52126c24e90bb02a25bec86043878eee0e6c1c580e3070d0e2eb4a877707150e8624b8eac873b052c39a93392b121fac243852a8737417c8958cb3218a1ddc7634399861e22c20fbcf5d03ee3cfa19ec00d1d750146028978d06790e56006849b1d750e2e6598ed8870f00346598eba80a3014419e838589260bc21c1ccb31d790e060a7808686fb39ac6598fc686ef4ebc87f43658082046a19ec33d20bd0d76210857d06c90cf6028849b1d8e0d7419e4365831205540ef43618b5251721aec49900a10bd607e82f4828f3c0c7b18f4f1cae3d842818439028d08f689a823d20c10d5e1b38f5a827b04f47cd42ad801a423a082c00d22050326006910a80a30b6402893b701925e34829800d0193032416c8051225e17249dd40c98192417a06ad0f500425064233967f2d86171408284e88193032416c805100425064020912d22522124763849721ea17444fe95ff0bce380c22640c981fa014416c9419008244b489488491d8e125c96b90f516ae5a9a028c2d900a2032406a82ad20ea411c1ab858329c2058cb258e3086af41b401b906b234e11647934303823a3e6a163c00d058d0ab6bc6805081ab0354064418ba0da34bc21e887111260ab206ac4970315032616c80c901aa41d4a70812f20da160c3a996f900d61f94748890f1f35035602882d9008203241ab82d90082035416c863505da010400985830ea65384b7c812f02c2058c03587e5101e0d744248e9f04fe0c0a1aecf6f1dba50047f043579d5a0d5642490da868f160c0cb40c9819241b4064907500a20b64823906b0aba4ae4ad18f270c7a1f4a064c2d90082032406aced71092456a064c05105b2032406a8f410856434a06ac0411d5a434c86d829b0c7e020c7da40c980a20b6402080d5068e0d5406488491da90d567b791a722a50d1e31e832a80a3417c1a3805105b244bc2c187532df23f2ca708163023a4262028c051068e0d54864913106ae4ae47ae4355a18a01441a382d906aa44ba1acc271083d0d5689283571eb20d5413f90990eaa25c21aac4fd06a90d5e01b845886ab13440a5807118761fac2d091c5272d014616c834700a2010401b9129003e125c5f4847721ea2d5caed434785b2417c763834380820cf6424912c866b177c7e84329a6fe583203ec7f900f90c96474806e8617419c2b2830b00b5022e0ad808a85b30b640679070863b125c1784313892a0bc2185c17929a10c1eaea906e85ef125483942f582be078a178c00d20a50b9e2c181cd02ae0614bac81db03be109c8fe42e3801a038c82942d9af6e033c82f42d784fa0b4e27e855d23910ab6a89906a843309f403894950fc9033e0678219055a43620e1c84311c2464c0e142c5892e333a140c15d05010ab6156800d0432033c16282c7892e42da162c219019e32cc75642c38aca401a156c0cf043243120d4c1a92d89086615681771db6086415682bb84ee1254424916484c3098413b41739b2e05cc6ca42b382ee368a156d78b04310a0614096c484330864895429f89f601b2140c8d32e024baa0d4c02302b6234c529408ba526234c04581a8843305dc1004147828e46e20fcc2190b5d04ce141806d0fda23542d482d70502132409941f789fa0a0c03687eb238a1f9421b87ff0492052cb6a84d10c6d061e23996d1099209542e1800d2226157427e95451eaa03f49468b5925860c3c13881872141033e0fb81f9019e09de006910883ef025c13b80cf03f207dc14f84970952223c8c9902b1c565a6c76d429f8aca40aa13bc0cf03f209dc8b394c10b9a1aca13bc0cf03f207dc5bb915084c312548b2425784fe01b2129c55d22a1067e355819e845300342ae91028433095c2a89490840b336cb6241ff91a628520fcd78b019d) (ReplayFast.packedGroup 6 0x3b49db82f08093013c08c808f0b9a013c043869b00b24edc09e80ed001a013c043869b02320164047800f01720124499413d809e021c34d81190c7a023a043c495009e023c08c85cd010e0bc40764087892a12740768041010e04ce13b8cb30729021e0768041010e0034099911322363d5412995e8826703b400681ed024308a42fd4087893a023c076800d01fa057c18780c30992287c020837d093200340439113223604ec1d74087876204ec043411d9d7232cc87e40eda0be03b4027869b011e01642e48a1882371f94b1640b9943e17340aa84210eaa4ea42e4828d033e02e41e5804d2bf218b2076c49d0459035665980ed275d023e02c8021009e023c01b813d01aa023c02781190b0604cc34d87532df2046c181903e823704740478497055a047406a804f0232160c02c81330d361d4cb7c808f092e046c0a8800d023b417c84c80d5009e04642c1805902661a6c3a996f9011e125c08d849b060a04747e190f91e9e053487f411d860a126c090811d227e09cc89d411d830209cc08e8fd4830345147e8814d90d214241ab41219ec609cc7af411b8b0603f40b0812102350356047803700b2008402780d5027b11cc031c0630c1e4d2206ac08f0936016402781330d36035482f813d20d640fc793906d029a1d0c1d7413da0d621ac81f849b092e154c9d484c9075e41fc82b827902790356047849701aa2a7c15640d580b204cc027869b2132060406a912904e644b20c0c13300b2023c24b804f182e2a7434d80fd023200dc00793a9063207bc12084db09c6345436481f724e21d143d482cf280e1cba099c49d011f023c09980fb80b2506424a80fa82670164047804f02664edc34d4133892a023e04782f1011e417a07dc059009e1a6c099806501f6025c2fe96c2812f119c18882b52cfd023e047809700b104ce30796c2818f08a476b408f811e0164a0c844a811f013c02c808f0d36031c09981190b061d4cb7c811b001a423c006815184fe1e242174133818e0034847827f001a243488140c780b2013c047869b0232426406387530b065be408d8f591d8e09fc0428fcb00e21fb441d813310d243fa099c085275d046e26f977e818f3b1c04791252132053c4248376811f013c020811900b209d4047800d0236031c13b908f001a10bc0a48cb31ca9046e006811b1d3a32cc850411b801a442400683810705023e027811900b2023c06380412256426413a811b0292092208dc58300de1fb446a811b1d7210e4b9687312df2126473697131d95046e03787e5101e464c2c18499119243d4893815729ea470433484f31421031e2c191f2811f010411e9099018e3b1c87a8499011e449a063c0412255016602c90470236125c11780c702a2046c0398059009e0604099868320ea0e2c25188910fce21bc793843d099234bcb6c875f0bba22a20c0c22f018e046c24d805908ee06040c5804f0b9a0462147c01f2cca017a117c11b092e031c1178059009e05443419075023604cc81f80730716128c44887e71e4e5934be4422f82a2031c08d849b00b211dc0c0804f023240fc0c587530b0609e4bca415182361ddc0a8411b818e046c02c82e28237046c0a8c059208d046e0a88059045e0a3c08d804f023218f42e680591451046e02c8151045e046c147c04f02320a3c2e6863d20c24ae4792428fa85e419a117c05920dd05460a880591079054602c90651d1e40fc13c81b500da41a43f6804111aa519c833411babaa41c2063d05f00b35e348628059018e05dc08d81510b7a5304138971b2c99054602c804f02321734195411b80b2031c0bb811b2de609542de8615213204747e581572efa0614bac82cf2592299c9ec83ad0a7d046e02c80c702ee013c08c85830ea6173484c827f2f29031ebc68059009e08b415b811b1da209d44418151045e1a0c2de80c70226185484c422f809e0adc13a8ed111061a742c1822f17062e5a117cbcb003e013c007828f213208ac73681572bf228ac0a48e5701fa5bb40ff8397011a00ec00d415182321a6c2c187532df239b4115909902c60a3431e97ab1455046e11680590236038c02781190d36054411785cd213108be027869b02321d4c2c196f9109208ac7ea411b845a212408d422d892a3b1c3be90f4840303f41cc41f7982e090401b83192e9d07660068f3d2c32430a0ebc28301a601b202cd78d00b1070e20783c507d635ca090c7b32c21016602780590f0a046409081330f0a126c2c381f109ce1b944ef4133806e007407e961c8243048402780590f0a04640a88041056e16f413a806d23a204ca0a8c04111060a4c768413385960ff484c828d0a62139c3728ace824308f4895805905061cd4be241198d42010434f405980b24312069c7ed03861f9202cc04f00b2034c090817681a709d4027805901a60464090c683225d046603680df8fca464c3f688e1108608b489540d38cf644ba02cc05904ea10cc372955a80b3016489688491d8d016602c86e51701016613a80fd2ab61324bae80412132126402c408f89fa0a0c0a791c900de0c943f285491ac1016613f806d0fd221c402c808f2269016613f806d0fca053c02c84c909a2034c767913d053e3d84b6e8fd281a707dc09996dd0669023eab6913280b3053c617404f809e023c02c8041015d01461fe8118809f023c02c80510926))))) (q (q (q (ReplayFast.packedGroup 6 0xa2c25084a71122223c3f3919300d604bc06885890c260714345811f2a6227cc0a68053020e248434b876f13f240d2029c9f3011a37f43858053075604aa0a6d16b206e5a6c77340d18516128420e80ef024207c406840efa74654c43aa83c681a31074090814c80af015c1f690a080af015c06880ef09420544ad180852862345c1d183dd1e3d034625081512b4612a409780d0824b137c45d40ef894204940778151919e0542077d5a3095204bc448888f11261f9c8c987e100da09c4a1893a90b920e8c01580772852556432a816f01ce08c429780ef03b90496250815729c204940a8c3ed082904960ab84a901a322443f3806d04e2009c98685c90caa522c00c821108ae0c9a02bc0570c26568c11383dd1011015e02b84a1094e530444888970fce22d40358c550d4603443b9876f03e203c6092822481a30a2434586be80af128407881f10d16129ca60889104e21f9c035812f00ae4ea42e480d10d8a0254ae3411f8942047cb1d95a2829b12842c38ed500561644ad8413589be3382078d5a30952495c097888f04e2464c02b87070b9200acafd8077046205bc07840578b92009404680471a661f7201fc03f1bd600fc02b82f0818f04d4281827b018d015e24b8056828f544c8364057807e125483983dd1d2100fe02b803f024d04f64669200812317240484127801a384204dc2a3262500fe01f8057092e026a04fc4a1008238aa04dc09b092a38b204dc493027a026c0d185110ad612842c489551c4e0c540b9409b827a15ac04d812702b2027c0a28dda827b053404d813d024f389c09395e91b2504f619c813d028e05362ae8e26828f12a444887e72a4a372a09ec15f083a196404684bb2d721e0c6d1813d170e2ec40d7413d8242307c7138127895203ec447412185161d5434588a707950476280817e81f7464c151962f1069027e28884a10ad6148204dc09b013e38ac249851104a203ea04dc09b11be124c2b5814f09522a5c448409faac237d204dc09b2ac22e1c6cd409b813e38ac2498511013603ee3a189bc813f38aca76809f099237d4713814f075d027e2e4933680af00fc07d811d092e015c4ab88de80af5edc3178121023a027c1ee8ed9094e22443f3952b0b92102c02b8127092639745ea8206824f144425085410aba55042c38005123624742fc9372813f14442538891111e1f9c8c9952500d64e6473b8bdf035e027a090c339023b049cbdb88c3001a144408e84a711221f9c035952b025e053c17d92b31e6104760a384a108fe0484986811c8243051c250847f027a4c340904147a5f209da09ec18517f9049e093800d02672e1c75d41278942049c23f930d04ed049e0068277024e5494035814f026654ac78080db1e6104ce2dd84a1004a1124158881e824f00343f2919327323aea090c00d239a3d5208ec00d23563f1a07dc0fb092e032424e80fa822f125c06440fb807e03ec076811d1aa65edc0d69165051217246ab811722d21a2c328411daf6e12840208499005645646a8855d11da10ac92b8fdf1eda09e40d790a0822f15a4a8495b12bd2168a07fca6f012a172c048c287009a0244b5b40fb81f653f481640fb81da003424a82670ab21bd2063c0c70df903b676e800d092a3aea06fc2a30c5e049c095816f06c631acb7840d589fa3cd2063c3671165023e0938129012a21fc96483750331002613d8008807f00fc70280c7011e42140a780d500d5031e0068511092e420c4a88a9a811f128404787bb21b6421486c849905a6435201fc03f037e53f407680c71baa39f406f83dd2021037e25080412f6e403a063c28709425eec20e873119e20d8c07d80c71b8e04ec3088e0b008218f47068e0f0c5e2374a8440c781be129c448888f0fce464ca9280c681f7003428894ed05de03ec85d84c90811037ebdd8287083a33c43958511108e037c127879b2f4a14643b040fb80460bbc04692eb06e2011c0e080fe81bf0a1c20e8cf106c6057c04c84a101f601040de82312bf6037a07dcce719c63ad47df813b2a4a1f948c9932b032a09948c340ed81da06cc18782870a225eec20e8cf10e56125c07d824f11fa071c37483a481f718bc00684a108f62464aa0849b2175036e19f80da81db127408b40dfaf6e3aca06ac7e50173464c9cc8eac807f06fc01f91cd07b100fe28880d5007e02d497b403f807e02e40a58e5307ba36ca06dc2870faa16f4127886481ab128402091cd1e9502e68e680b8818f371c9cc8e688173394cb1e8db2807f0034162803f0d16125c0ec408f8082436a043c159061e1a92031c30f0d862ff44698c7701b60cea027c7850cf60b62024c05906820122021c0ed0086012407d82f08087010c02480fb00b25064099804f009203ec87a404f8086126c02480fb00b25064047804f04aa170c05c823d04ea018c33d835d028e037c99c406380b2023c024941904aa170c13a8043093608f423980b901aa021a021c0ed011e012412a80590b8602e423996d1099203ec021804f00b2012403180fb01da023c12a85c30172003408e80c71d7a57a472a411d80b20124a0c811d1966456208ec0ed00b2012407d94190242061a076c05900925064027806301f608f482f811d01aa3b1a05cc15f0401018e2398021006e018a043ce571d9e3b241c38ed28087003402140498092016402780870d36) (q (ReplayFast.packedGroup 6 0x3b2069c4a7112221bc5118ed48103049c2508151057e05dc0c3808103560a0c31291df0bf61fb43f2884311c2464c37c8da30536034ca4882cb036e2e220d5c1270942054415f8177030e21246d54151801a061c04081270942016c0508e1504ce05b40a8415b82b6023401188d3008e143c8bf938b06750206bc6808083330afc15941278332061c0934199894201040c38e2d0142061c24b88491b4506463f88980831701048854187af1a013a0a3d15325723dba050c0a100b600fc0c8803f00b60204249849709421624309843b00ea27442f884808103013c040812682430a2c07787550d16147c20540818142016c027803f028e062c0c3828b15d2125c0aa81990516107407780750be210ec25084810242247c0404199a9da389495c8db6828f00fc02d80a1028e064624b807f0ebe0a2c2e9418b892e1284020807e828f016c01f81870142013c01f814702be226a0a3cdcb094e22443f395252e3a36e2050c00d00b6013c01f84a1014201040608495014300340278e11009e37d424b80a0821b17c403a40c182ea3852009c6870025028671689051b45016e6f5804f807e10ec06080a1021a128402797b70321013e01f80c1014204340a3804f2f6e41d483e856324ae10ec253888f232609c49c385a10942016c83e958d249e57ec7d0816f0785051e06084a1007e02840a38785009e10ec08682d91bf2129c9c394c1099222443f3806b025e062c1bf87570a761ee43d487bf032218e44e58a0b07aa281a0c8cff5061641f2086c4990219062e81f827d02863fd2086c03f01820284249810c828f00fc0278583031d04362508177001a416c746818b20b903c62c18536819b15cc03540a18182013c01f938729821684138971b2c95013e060804f20d653f47f9404f818241ac02780c1007e10ec078903f028e22443f3886f2a4a10f47cd84c905de34ba027c0c1009e18ac01f906b257212944488f270fce53b4a928f9a809f013c060803f0142033481f906b01e3053c0358a3f20d9028624d804f018200fc05080cda0d64ae431e8f268143128402090731d22241481f404f818200fc1c281ad087612840668421009e41e402d8c97192641f4a8994d30141013e25081771d22062caea804e819b12840bb843b207e033483c805b192e324c0a78cf8819b03c40158ef32a3257ec44c95d5094e085c1a48891111e08e44379193105220c492787d7021a0334b3e8c8a809f1284839804f20dd03c681f8e9305ae3a52060c0f1018200fc0c8849b0332003424b81ab0a2e129444887e710de10f421f84c90b4201acacf92730286319c79883a71f4906ae34581aa8333126c25080410876125c133800d25f211ec88584a10082066421d84a72982224413887e71e6e01ac3af8749244a30f41bd89dd13620e348c6909c83571d4c0cb855b0b2a12920c8c0f1007e125c0ba827681e3030401f819100fe03c4a6082712a3a10fc2d086570942129c44881958b1e542a078c07f001a0654a6084a704e2224444b87e71e6e22d4035875f035601fc25080411dba01fc0cc875f1dbe158c3b780f0835701ac75f8bd5213a562c09c8e5d035639ca0ccc68b068d065603a807f0be2128421d8481298209c42f89387094e168444895fb0cae3cdc2fc920b13b10646060803f00fe01d42f883910942010421d9387094e530444882711e6e482c24089d90bf217cc4b389d509262d5a0c7d50b2add062e31284a7112e238437c888f2326575401595fb1de62264a8c924f019a0d2415382a510a9031e31480c681831284060803f008200340ba9109094200fc0608041030f125c03f411789fa09aa060c0c1007e061c08b8437094e22443f3886f00d6062c21e4187892e0412091c12f1f1231c440540c1807e061c8a98edd2572354ca7e94c12ae609c425393871bf257ec77988910b42132411880e702461f9c9648c1300d6008c06040a1835a37e4afd8ef32c16048c2ad80a12b45061e01f8437094e22446fc87e700d6061c0c5c51b27e5061e1ee8ed4830304bc3018d5c807f00fc6f58181007e0c720c0c03f062600fc748803f07ba41ca029c1632dad00fe01f80531c0900fe029803f024d05ce348963e82a32e1c6cf403f892a014c01f8172820f0a14be4403f80a600fc71281510302061c71584a10316124c083418b919e376c1c48e2e820f04bc08385e0830f38b40a88187092638ac14485c927fa129c44888970fce2384035814903165c6c852809b8c5e026a0c5c6152139061e6df862f0546129c44b94bf11c209c413c866527fa36c46e1970b0ede36ea0c0c053170e38b20a8c15102e7125c6d14151af6e05cc0a894311bc6142c6e8417f82624bd20b9d7b7039a313ca188e451ba238ec0be82a31f0d05460ad820481a3021498a405380a6125400680b989420104068405380a60b1c05c412b82c610742bc818e8173014c86d8053094e02e444740138256004a0a6cb8721b104ae3a987d480a7014c25081cb001a034625388910fce4e248844053892e03442498052823f15e401382890b9223d40ea936f05be08fc12581df0322078a029c05301a3034419e800d170e442a068c4a1039609da029c03f037e5edc0294057970e454a029c05700a6129c447919322ca4e6476d405381a2014a083c75f10ba5c92068c75f0516172432a405389fe) (ReplayFast.packedGroup 6 0x3cc05a80811d0200fc0ae803101e60934144818703563b5472c95df1dbd020601f803101e63a0401f815d006203cc126828903563b7c040970b0ebe3b5c4b58d90810300fc079803102ba09340c38289003e010c2508e9f010211dc01e831f27fe00640f2836f100e39ba040c03f003e02040ae40b5807e03cc047c03102110206952941480635e3401884a102ba010405a94fd22a6023c05a8081094205740208031019241cc018815d0c6a0bb42508041094e22440bf87e710de01ac21e881d02861324665815b1f5d032625388910fce4f9401884a102ba01043f38f3700d61d7c52840b5811e12840ae8041006200fc04080b500923fda05ac03f007a00c4250815d008202d4064815d006212840208146816b00fc01e80310942057402080b501935acc81640b5806212840ae8041205a0574144803f049a00f418c84a7270e22442d08f3704161d7c291408f894205740208031019102060ae81030063212401f803101020b8a018c0810062023c25393871bf2530444885a104e21f9c035812f028602d442484c902ba010c53c8d2e816b0574250816a811f00c4047815d00e6020401881ad0942010402180b50dc60bdc2538119111e4bd43a99193025e01eca5c817a816b057403980810062128402080430dc60bdc08c8753094e223c97a9193025e04fc03d94b902f23d12040c0b501020574144803f049a00c40d684a7270e4bdc44885a1025e21bcb2f92c90246079406f40b58102057414482bf00624bdc2e981430ebe216a040c0310102023e05a92f5011d02d60d68043007e05140a18167016a021c843408f8062010c93690d281030204253815d051200c40218891111e20dc8c9817f0c5e0a8cb7894bf00f205bc13c80032d8a3e8c137875f02ca20aa040c031001a057407880ef0b6e023c25484930101023e0ae8289007e0934018863505da010c448888f0fce464c9398bf52de252fc0b7817104f23bfc0478f2e81df00c40ae8289007e0934021965f259207942538891111e1f9c41b919324e618bc15196f104de05bc0b88363025a3bfa018c0311226057414480ef0062129c97b8df91122132443780fb02463c2c094814f05de3fea094c031008600fc04389051ff903ee0ae828901de129c4488031094203ec2e98753032903ee018812881df010c803803181de4bdc253814f006103be077815d0086128401f8059051209340d58041128a007c039822100ea4e1c2d0820d086a565418b40ef808606ec0c790d3094e224444787e70266464c02184a1007e01640ae8041128a0a2412681ab044203ec01e8319038a17bc20e81630ebe03bc14888231f0e50449b18ceb02de3f040ce9538838b057402184a1007e0164144824d003e4ffc00c836f0fa201aa0ddc15d007e010c2508059008225141268186831f010c86985790926063a0d7c5a12f09067617e819c83571a2ca6b410389420104081418b801a12840c5815c831f010c006818f216d057601f84a1035606bc3bb8edb02ba21240d5826082bb06ac0dd9070811f057404741bb835e00fc2508964836f0c3c1da816506e506be0d5804321b106ae01f81b701c606bc250800d007e1ddc0d58eba836f06dc0d79695007e12843bb81ab1db106de0d7803f09421ddc0d581751d2106be07d81ab092e04220d5ccb3007e06ac0db80e3060e06ba0dbc175035f06ac02181ae810306b40218080835f125435c41ab85e205d407d415982f25bc2031c15900c5061e021803f09421f22099c04321a904a62498266824f01247f9410980863ab2081c04321b503ee00680f1808642da02fc24d003e017c0848287049a03cc191832108321c9a05cc3312ca9010e05c8495008503b60ae81288173003405c8042801342940048fee81b309341a080210bde173415782ab0c02040cbd140978b0604ca021c127008502463a980f080cb51ccb3f96c300ca16e404840438192003402180fb2862049c0c3803f01f6049c0218cf7048502462338021012203b4b3880d9064617a404b40ed862203b49d040fb824e442407d81270356414c250803f0092099c13e8de10a8a06ec05141ab81f6049c02185a124de061e25388910fce4fdc0c34199856e5c220c3c4a1007e012413392731e4504ce0ab96f929ea3bc4a45874709ae59ac2e58a66820b086c1d240fb824e4424093803f01e604ca048d4b31531010e00681272206049c021803f01e6128402488c28087049c0828187035600fc2508043033202449fd803e812306640d580fb094200fc0218091007e542476f828b083a1a2caf640919122223c44b88e1024e06640d580fb1d7610e4250803f008618d417694190c5e20d4a5e80910ba2198c08ec2910bdd02465ec8ee9012239d207dc1ab094e0dfc0d68031911e464c44888370fce18bc15180fb2de201e40018005006209bca92811c8357049c4614199824e03240938277001a049c0994187824e03220a8c8ff2c49049e057803e81db0c8c1a240b7804a02dc22340c19752369c5d381d68143464c0fc404fa3465cb436a899d2462079c1fb85da807f013cbc6803e813f0a4c14a8edc81030b0c86a405b8056264403c404f80b6013c18080a0809f0204027809e8103013c0408e2c8143049c02784a10332016e006804f00b6028409380c0809f013c3ec804f09420afc09381770102))) (q (ReplayFast.packedGroup 6 0x7a40f38525041e083409382ff051a04fc05580a702d606c4074413d808604a409e81228387125c077413d81be00fc21b827527ee4fe43f685091076059c5a491af06c6000ca29944d024d03de096812903f6016204bc1290086048c24d812d012e10dc13a93f727f21fb4284883b01b3059c7e68b48812f04a421b8123093604b4021805909fa4fe2047c02304c1022e1398ff28047008c24782528047123c0118059038609f403687e50c525a2411e40238046022c247827d0c5201b43f687e51076070c43c919301be00ac927958d02de059cbc0836304da125400580ef0ffe153c22940238116060c247836901de023c0e18183091e016421c862904fa18d427e9689027a1f9408493390046049a047c48f0c5203dc0ae824d057e031406c808f02d6049c4398109012e4cec4a9816684e741ac66f906c8117123c045803f01be00ac13e806d0fca464ca2081c2811709f4045803f0c52016413e96250fca03540e1408b807e12540778033114a059c24c803f030601cc09686c7024e137c045426788720862132ce271b963f5c7124261891e097e020813284a732cc0214183892a060a09ed4950e6a04f2128c1d5205507c63fc82488307123c0f880ef008204cc09486590162060c02141f1893200fc0778033008204cc0f88073025a50f48bb87ab02ce0a1402c828102d5060eb4a8033086e0a0c8ef955b2812505c3f286db0b4a0a5c43c82f308a254dca9f84b711c6060c463927d0ffe1c8446c424b8066508a124c437268107fe99681fe83e307540f84245a20a40847e24243846e1c34b2784c929ea0212120d50b261508f624a80ee83ff233411e41f99c4e1b1c6ed41f183e2123c09441f59eda02c478b41f1891e049c24a81f100861df407741f1892a04cc07780b1006600fc36381c3893204b208fc2890d1a082c60795ed049a07fc1724013804e17249d4811f0512004c30a81f10caa10d43a489868383593c81c87ed0bea5c320c4c1632fbe1d342388581096a003c34084d72d8246742e585ef00760ccc8de4105809209341a0810481ff03f40fc40f783ea0122061c6b1061902fe0c482bf037e03fa011c67f08520afc0df824d0f4e4c1440a860a802b03f4011815f01ee0c3c22d8513018602fc00a81c10dd6070c147423fa3be08dc9709558847b1cd431d4239a38244520dbc5f70b31059679c868081f30594360830f050e55e427086c318ee03e40db41bd849a06f20ccc48f033105fe32c82b702fe264a117c0252d0108b63478bfa84230a6c02d41a9835226dca29405f857e00d412682890d1a088417282eb03fe02e4206821100bd00e612d82bf006a00e4997818e845311c42f889672ace02f2110c023049a0882113c5cb25b9088617582e507c6314c15e8337128e31da0ffc3e318a607fa0c5d711049a007c0c5421f91a613ba01cc46f004a111c26d832d0b6216fc349825b2352122c25a848d00ce2dcc5fc803b007213dc631858b09de21643ba842510a61cbc1f482e8831711d4349818a843701cc10bc2890d1a093490a95ed05ca108c20981ff2d66084601d82bc84174be40ee4205a4ba2062100cdb508ea1a142de8255254a2a1c8d6864c83ff0934144801f26fa4ffa0fcc475290100160be8641280200149ae4087840e021a067c2bf019d045608a81f78cee01020e9c15303fd02ce26180b28013074c2588901157a2dbc004917a83e308349d5821083df0134afc893b150507b623882d082f721a40b540ff81fe5ada0adc68926a1034e349819d26e22624087828b26e9032e06980cb02f6075c0ad413b8872140c09d952520721f948c987ff0cb6461a060c16f2d8a0c52050d1df0fda1f9447080a1091a03020efc581096907762c0868d10cd0766245804883ab123c02041c785121d4cb6541c58afe37ea0ddc29b237251dc6b54199ae22093400f84750d2646a4a40803b033106ce342846f096a16ec0ce852f0c9906762378444833321641af821e832b11d4be7418b831646a20c7c46f04b61a4cb55818b80ce00ec01c83f8830f5be4a7a875909d6130c1b7400d801a1b920c0c00d04bd05fe006888282f700345cc416b801a42620b3c00d1f9505760068d1482b7003470f4133801a44aa096c00d224d04a600690c4824f00347ac4123801a44b208cc00d1c410426006912e8207003468740fb801a344a078c00d225103be00690f481bf003470c40d3801a37a2065c00d173903260068ec6817b5b0423895ff13a902d60d18244811f020412680cb1005020601e96b280b300348924043801a417a01fc00d203100c634681d4801b00c424b800d031500c625080bd001b00c424b804300b200345ba967a801b003401f854300610166bc6803f006203cc4f14043894200fc06480318086016401f808101c600340408031094205740208e8d0146066420186831d890166047810d0101010e04780b5010200fc23080810be2010c01f84a104ce01d402c40c981e601240d940818192125c040818a8193128404080bd806202f40ae40b5894200fc02480311d010206bc68081016a293406480b513560572064c043208e02d6040803102ba00fc07980c90a5202d4251889110de53f421f843d2982568c06985a109920602064c03f02ba03cc0408031016a0a242e992f70ebe050c74f4081894200fc0938031007e) (q (ReplayFast.packedGroup 6 0x434c245819900c342dc56290d6809b189415f81bf01325b0434080210b421bbc02684e9033e130c999806119a60892030d6b901a10136b6085a1057e334c0c4885a8013014c86c865909164424246915901320a8c0048085248a3f7a004cd51057e06fc0109333001216040ab96da80131a04bdf8d51057e06fc01093330642262c209832f091a4564b6086ef22ce13a4701810f22a25a4412684c3018617a43bd855f009a00241c9405380a20afc0df80231ab2436cb6080210b424ccc0298581262a04bcb6d808480a7008c245910b091a456c8a9814b09fa099a028c48f22c9003e0ec848d091e0144007906d220a1da48ac400f891a123c2c084b500a2076400791090c5e41c48dc87f711c20a6c989866322ce17446da8054801f0764312800f010a014c14d82830aee55a40198fc480a7414c7cd84390c81003e007858102ae5be4398928b190e411cb6085a10c76235c3f78107036e216a028c58120e645948ad90db23be0a0cb6087ed2476168446a8fe104c6190a024c0731c5602846f58e2b0c4a01cc05085812f7e59dc246848b1c5e38a47138e110ede20842e8885b0cc2058c46d97df24a24e7a022ce252f7e011471586251c5e09f4ac440459c56005e0118e2c800b001400b80b11c56001400b80df091a389c21d807300ea17c4be181dd1c5e12f47124017802e00146f5403d810a0524525401f80d61fa440084d12daa06bc05540179092005a002c017000a012402280531b6a11d4051829b014e35346a8916700a2428400f825501c601845b991092d72021401e40a78aee00a48cb40a38092014c23a8db5008a10dc0df8c8720e241d4312882110b6007c12a806116e65ae47cd8641012f12348364053808a01540299071012e07648294097865255b2029c04900a6122c47b910880ab457c8378d471a86075a029c5a9082101160248045109241ac029906f00aa056c2469075097a41b202ac46b27660ca4829405384020122022c049087602640ec858108ca575c2468187010a011482991052a9e3f12022c085006600f4837906d1f364c9c4099400807b50e48dc4005802e0934002401982960d646bd4005800a006401bc07300fd006621d8183043500160ae80b102660afc0df843b013235dc14481ab021200dc0228477007a4a8c07382a300aa00640f59191082618bc17083ef2a72059c801822b000a13240b580530259015601e83192546007c144965f04124ffc02a875f02c614fa022c01f05120afc0df8351233a12ac8d2929127fe0b843af8860806f007c1448059029600dc03381a1234a02b201bc059087602646bb8477097a124c09640178876060c01b9073002e10ec0c180b122ca0264039811f0245005e21d81830162459421d8183002e300c8a9401784e210ec0c1812322a61234022814b22b61cc427e8016806f10ec0c182bf009e00da032c1490551013e21d818309161df4885403780920462016c04901960462013c29511aa210c41d946b059246bc2d0861e80370324091801b004e00b4099803702da00fa01bc62501e60ee40ae803702d604ac0b1812d016204a413e849701de064c21c812728ae059c0c281ee806f03cc06f80b10252125c0778193024e041c41087e5021221e421482e70f9e059c078822b049e05ca016c01b024600b4013801b01e6037c09192f901e200dc0958163025a538408484970f8a03ba01bd2f9051203cc01b8497039500de0b5827901e604a461e848102ce0d9c09c8ad528ba47d4b7e40278036048c013802d805a070a013c01b00b203cc06f8123009e04cc0588129004e05ac01b849701de10e412e821901e2052c1588126804f18bc0a7962d0fca125c0779689004d013e02c801b01e6037c09192f901e200dc13581c2806f13f4013c49b0259006e0218123012e18d414181770252013c00d8027007e02a41a080f1052a0d3c42088db05925afc118806501dd009e02182830c4a15e48ef927d0fda1cc441d853d2df2058c0bd81668037025c31a81770252009c02182830246189402c80a3007e0514b1292870fda1fa40b588d51086238441d880128d616840538037052a267416481e50462006c05995e508e6119c07896bf01dd029e01f863502ee04a4013804301be0a544ce82c9000e0794118820f05fe0c3cb6381268147016431a817700860a0c31281ad0092037c8ef927d2ac21fb439d873511aa210c41d946b052a26740518b492c4247540f483cf2491013e04b863502ee04a40218123025a013c01f80a700b202a41a0869b019e1e143b78567020102a6013828301be477c3f687e911aa1f84400946b0b4249bc22681270302132409f80a8809f048c09680970c6a05dc02182830092037c8ef87ed0fca2354470883b10f20a544ce863323aa1aec001854d08a6013a053c0430246002c09640978936025c0998043024604b4053803f0b924ea4264829504ea088c02c94310c2a049c0b583fb039d029e09680970266010c09185c9052a09d4005805928621854093816b029201c43f687e510765e3c06c400b84ea13f49fc93f700164ed204bc49b0086025c01f81290266048c09680f7027a00dc05380f1069e0a5413a93f70532210416487e90bea21c421f40a7803e10dc08180fb0b7a0954317827527ee1fb43f287e91076141ca328801169246bc0b3800703ca) (ReplayFast.packedGroup 6 0x4405380950085029e4248054812b04a42f8807300e9019602c94dd2a5500f6008804102460a8c02a803d0022015e5c3813280ab0044024c1230083008c12f403d807a004400291870fe61f9ca958059000a01240df80110082012c04c80730252010c0ae8012807b0044020800501e20d2c0914011800a00ac0088055004600f402b91530aee41aa02bc055170e0154011803d000a41cc246802300561b348ad403d80aa008c008803d2f7e015c0a5952b0fd64714032916923360226246915a80cb2e1c02a40578046015a02ac011007a01548a8848f22a612348a680652f7e1a348aa80858ede5ce450283f5244a547c1d4406580220154032848b220501963be906a80ab1234002952b0fca464c02a848f18890156002952b0fca464c8c3829109fa1fac8e2803d010a0afcbdf848f00ca0154029868d10b612d42ba855b06110216042898120e102160ea939901110196002952b0fca464c8c382910fd6471443c8011007a026415f97bf091e0154029885b091615d4069916922c61f3c8864055a7324592008c0050b020154042848f002205bc92787f30fce019404a8fde80cb00f4032930d0b02019471f8099030d01962c094f509920014042848f002205bc92787f310de019421e90d880cb021401e848f22ca0044002816f249e1fd443e848b22121f3cb47915e8023021424680550b0200f4002802b00ca00447ef80950fca464c8db80a71f350256ac5923d1f4d00462c080990f4a5be40ab94f52f0254e437593a30e56004404a80dd09d611240548d410b6a4562054c72b055205240548e3f1aa2089a054d0a1195e16d2032cfe122ca456c71f81572f0254e485193a301ba0192042c581010a5be43988610810b008c2468055007a00140158085015a01ac2bb87e51f3621e40ef869309163f743e78fc480ab04dc03580550fc9029e34681de80ab00148c981112732123c002848d015900f6053805508de00f48af8023170e458202ac055007a060c35c90d8814f001425680a7069608fc01e8050814f015401e8005015202bc838802320d641cc0a580a6815f00f400280af091e02cc05f8463044a030c06586f12205032eab086f12211030e8a9916522161cf4a958285038102fe02a803d21b643648699561044902ce0578055000a02cc8698b452a5502ce231841d091e02bc002848d1812055405680b32026453409d910481671bc47e240ad815a456a057c005025e052405940a98be200f400280a9025e02140a480af0167089420e8c08815f53d4b7c9071207e008c48381c50b320ae483a969301c102a6054848f000a01ac3f3848d2d46456c0ab80ada0263f82054c03d0152118c37880ab970e4422054c055007a0532053c06b0fca21e43e790470147118c8294055807a0014039843b030601fc051858100aa029c16e942f2101029e121800480ab01cc03f843b030601548398cb322c90156051807300fe012414d805500e601fc23490531902321412040a380e601fc95c843b0306454c024829b20d501860a481b8807b18d4002804b013201cc01e80610306436c0a380a120e6575c85181492b16593cb6694270fca08dc11984d310f245842ec84692a7e442a050c10d03b9018601e846308de00c4030800481132604839406180c202848859053022a08dc847964d2ab2052404440a1891e41cc0c892c480c3123c8b0403d800a00f4231846f00620184883906f1a8e350c2b9952b275e453c04281490b0238fc84f406186960de48294049a30e55dc3f987e710de32e4035403d809211a497c80490d0a17c4002806125720e7c424906b190a160401e80cc80c317c466c8cd5208e42dc13a93af0ae64ce40a485bd21a6189c8424049800a012403090d700d30d2c823406185ba21248374049800a00ac0258073091a5f0c004802d85ba01d2004d0d521ba0a8c3178214800b01cc0028009005a0124247806100d211d42358471216e435cb0688810ff246e410b904680d301a44eb4097abfe2d5c5a34069805a0124004815b091a018424780050d1a1a14b138c19208e435486e829b0ede2774b9b83f1244a263c4cd87951331018601680490012123c0028c1921b501260308049005a00240188df51bd605249d7883f261901860028e04809300140248e0480a71a340b44049801200b4024828b0d1a1afa024c0091bd62124022c1d51c5900b606f80090082048c0048041000a04a40579419001f03bc1bc80f080130014004800f0cb200b4022812901be0124084805302d6041c3f288790c4a196466985a1015e4d24077960d01e1014e0ae86250cb2173402c8069015e014c07788db08722034a5e84fd02ce02fc09640538cb203c405780ef009b04746b540498c4a09f4ac48059104205ac32c8104808b0024099400f801204cc00480230245002602280230012001471690db08e21234340848b00a6456c26484f32216003c83991530506052c27e89cf2b821524192404580a2002600280451c564364238848b00124424838800f237212148a84045800a01345cf8ba31c0a075c6f5804508de20fc5628e28808b0124022404d8c4a0134030800f01425b0424585a10822025c83590532d12052c08d40a1a08e336466a81d680c311d4235847100aa42dc0dd9046809b013423a846b08e20182026c6252f7e013486e827d2b12)))) (q (q (ReplayFast.packedGroup 6 0x337c8a94009800243640b28008800f0014003827522821fcc3f380012c4a477c004cf6d21b24a6c8a84007a2821fcc41b88110fce0a6c0d680050a82000403982752c4a30647a090d30c5e09a40d48007289e3ed2002c12900aa0042001c0050012003400480df000638140028b87006238aa001c009000a000c006c8491bd5000e00480051c4e003471280031bb600046db8265011a13f40098e2b01be1964039801f002d004e21b8ba3173e075c0e48deb0fde02c4a7d8dda801b01e40068e0500261fcc3f3806d15be09c4b8d8017920a37d2009c0df000236dc009803309163842009c077279605bcb628dca801b00046db80df24ea373c41f8e29158a50c47154009801200140098005001a002402b801700560004014814d1b9e37645c38d4b1a9e457c88487cf102e174401e402980120014006814d000a002402b969109162e1c8a8915f022e4422004c005001a005c32c8073001200a411781a7093d00a600b90d500524be48234029a69e1fcc41b81290d0a16f431782750016245c86983630c4e514c84288691f690026002800d0052435c0348029001a001401580090052003486a81292f86071c803855921a500f6125888102f21f8c3fc903a805300140068017004a00aca188557261a00a4096815d00b200f423f87ab011a011c0e9803e80534c34002800d002e50c4018802920de453c005915680530de41a580a2802f00047a080011ed2049c00b8f6d0c4a5a442458f6b1ea209742e884830aa2092a00bc0011ed2005c7938031024d005e000812700564d3c2bb87f30fee3db43f388e100163d9c00b8f0515a63ccc0148f710d1203d2014c76f0c65005e9a787f711c2000409380171e66071404d8f70802f4d3c3f987e704ad00360028849000a005c020800d005241aa020c84920d9005e0068005006e005c02082dd120a455c06d909c808345344468fda802f003421b802b000a005c014918f1fb100f602c8fd702cd005e01b800d000a00a400b401fad72007a014c62f03e24e6200fc28b0d1a48549138052802f0b74482914f01b6426a009cb8722b100360028073001a2124836807f001a0014424906d025a00047b4843b00e60284346902716fa42740a1884502de5b145b3400d800a2124006816f02fa05e400b80c12d8a059c7cd80b10025005e21d800100e6049c7938f17014207d2006c005002e216c02e8271249e1fcc65b807300fe003200bc9050009004e21d80731fbe02847cd400580020014015808f0026048c7b7915b21b6007c00b90a3005201744228763050a41cc8b2820b028640b2014c16f02fa5b147f04017800a023c00990db003e10dc8ad802b00523f8481094a9205a048c00b862920e6082c8b24029800a023c00990db003e00047b7812300e65b140b7805d002e09f4839916504160a0200fd15b1aaa35640008f6f024600ac039915300823f5c8168fe1011a054c00f90a32d7212ec3c1801720e602c420e916502421a34145805322d2485405c8877048e13b200fcfd71fc240b40008f6f029e5b8442240178526016a009c005011e00ac00081231ede456c6ac848b221610e40098fe1002e454c02084fd205a4d1c0b7924f108a1fcc0a78857214618a41039164802f49d425681348027048c8ad80011ede01cc088817d1fae454c93a84df095e5f340d18958800b005c0228e2a800753ec01e87e48003000c24580008007000c002801300460942009c005000640b40028003005240a400f851d002500a600f8065042200a2032c5f100060004002969100e601d48034029800600147f9401f800a000c6ed802900025b040c18003000a026480a902d003e3fcc1bc818b205100a60018001000a02642d0801300661df47f9848f205a00a480396d5204a0664814895d264d00a6816818f2052174405e401f84ea1d9a009c003000a4052001c001000a0264001801300ca007c0148033107e4414708817900420d6c4a74079970e38aa032c02b003f007c67a8078803f0a8c00f403d9112464c01e40618c4a0a148d94041a2a61eac8ad401f827e0004246848f22b61eb488540038006007c00080330d8e123486a401f800642da006cb8720e1000e001800d20a6003400192730fca464c21d818300661b1c009948720fd004e2468000801b003493987e510f210ec0c18001003e00cca6586c700264c9c04440138066004a00fd2730fca464c21d81830002442c24681592209004e000848d000200140fc819922ad003600692730fca464ca4392b92205003693987eb238a1f948c9843b030600340bc81410471003621d818301120002001c29324e61f948c991990876060c424910a8003001401f8013025249cc3f291930082048c09f809900e6000c02c84e7001a05fc9cc82a3036a037c03c82710002093400f4003800a00fc93987e523261fb441d804102462414151862f02d601e403d800302de05c4137816706c603b2009c0110026037c02ad41901e2010409193b706f203ba01ec56109fa05e406a865d296d004e00280130fea1f8462c803e802701049cc8122802304cc0208b870245001602a8011000a01940088055000a00ac0098043236e15dc14d87f30fee04cc3f388e100c205ac0b1970b29c204b431793130211004e008815d077200f402a8041000a012c04c8073170e004c099403d807a) (q (ReplayFast.packedGroup 6 0x21e43e585970b5a22f422a86fb0bb221443ed836b1691011e0078051004609fcaeb8040807f01bc0114031801e008c018868508ea077c0284031806200de0078050806300d400880230b020754245804900f6575c0c38031006e5afc46d87e72c9a22a201bc04700b609d4160805c80630164b26803f058200da007c049001e00cc01194cb00dd003e007802d891e008a007c03b004602c40078045002202bc0528012801f02c403d803b016600442f8804b086e04fc03587ed0fca210c45a8031005a011400b801f0c4a141c141800f0ffe49ac36a85050b4a221441780b90026100cb7185670ede0b3411d879e8173008c23a857f0d1e12d2059c13f0022011400b803505064102058c023007606b402f807e815f15fc344819680871b8438d400d801a010a056c7530afe23c49fe4085810a004a055c53708861932054c7e710de10fc21e85a109921944a838538814f1004008408d8c4a023200dc0090017006c005848d003d028e00f857b0025002e022800b008a024401980a3003613f4b48848b006a097402940a38076189412487ef29f60044050c0b100a102460508035011613f4019804504d60242050c01b002e022c050822f033a132402480292d69028604580450be2002c008809f80ea00ea04dc4fd0c4a10dc124974d09121fbc43680710c72110204cc275040502562bf8196806700cc24880de812301bc00d408f89320112046c28310ea49f2043c4910025020641a88aa80cb1d4c344815b0c9a110c048400389fa3c6c0014029810200a4248848f09160234032808700262174044c2bf00a6011442d843906d9021e248848f008a002c00840778872004402285d1013e4cc2032c08100521244247848b01120234032801700ee00a424880110052122c248808700a501de03b802880cb011400984fd2f7e01fc032808f006a005c029825d0065023e237803a80cb012c2388064811b00a4248808b80fa007a043c2830c4a021a044c029092201f400f8029092215840284087871e477a040c07d0abe04b42af8491003d01f624d807b891a008a03cc5cd0d3101de2488073891e0112037c48b00a5000600083da80d300041d14065800223ca031c0011cdd01860008e9680bb0004753405b800239e202cc0011cd5015e0008e7480ab00045ec405380023aea028c0011d01013e0008e5e8093000472c404780023baa022c0011db9010e0008ee48083000474f403f80023a7201ec0011d4500ee0008eac806f000475f403580023b62019c0011b4500c60008bd0805b00045e6402b893a006e000801a8053000400d849d00470004064401f80023b5a007c283001d005e0008eda8027000476f401180023a42006c0090922000432c801a8013000476a400783c629dc0f04005840a076a001c8ab119a069427a852c8003002400080431092001a000c0050012037c0008127001a001c039800302ce4e643f987e72a4a0164a18802d0251000e00480050006000409394ed007e037c006800727321fcc3f3886f29f6016445d8125099210f4094400f80de462c70e400d800e015c004c005091a000a003c005000612340244005800e0014024848f00e6002402f8007000a01242478009205a01cc006807f002100360038049091e10ec0068088801300140038049091e00047b7807318c2442c21c800922ca01fc31490db2d8211c494d848d0b425efc8a9915b03fe45a2004c005000e012424780011ede0afc01a80730d1a0a241104007800e00240948b8700aa04ca004c659000a002400e82a30c5e003c00996c10d0211c494d85a1091600e4aff8c19049a019c8d280b72c5202ec1048271050e089400f89e7002e053c881401fa05205448a7401793ce12cc68e4013801e001c32c800500e62e1c02f90d8801f18bc1518009000a001c0ca8c61001e435c85b8033002d003e00481ed0009002600080071e82001432c848b08e21a04126969100ce3dacb148228800f01cc002810d000a001cb8880070c5e001415f80350002049c0ae824d010200fc5c38905026605ac50785b701f201640438f0902cd001e007843b0cb2001415f8035000201cc00480071ea233dc009805f0155004e25c8082800f004c1bc80072051005e2e89324802719640028073035a017c01b40098012004ca1e83791fb9004e00980071f19004e004848d00e6001c5b390270a12005a004c48d054610ec32c8005057e00047e28f51048a08ac80a885b02be086c0de40078cb20014039821b00fd0016002843b0306001c09188490085001e002843b0306001c004907300263e6c246906d204205f42848ff318c2414c00bc2a300fa0b6a009c0050876060c0049073190e00d40038905036a216c1388062801321240278004800f001421d818300023dbc4248f26800b001c0248005000e00240ea80888023060c86d400980a2008c0444007800a2124836848d008500160008541000a001c8238f2708e25b04340929b0b421324835808b09fa076494e905309e6039401d8009183241c2004c48f20e600047938c87006a3c6c46681a500c241d442d858525020bd2003c0050002001c00484712d8221240088c1904ea004c7b780231ed9004e07e806703fa25e2008d02d00463064815400983060d52003c005000e0034011818318320022006c00121b63dbc340929b0992) (ReplayFast.packedGroup 5 0x1c0128471091e122c2888039043a1a042718029057e0314126801900ce346c05b8b7113ce015401e821f018e015a000c00f00a2006c00b827d0a22001c011803b0062020c07f801500020d8401a4015802a001a00dc023001e001c0288017002201f4141801f09fa00c463096c100a6168421c8e4300e5003e011800f002e004401d82832c4a1fb446a802100465b0424785a100360112007c145001e01c401387ed11aa004400b949f0069009e00880230042009c0a280710fd647140118475002e010440d8213002608b400f402780460514038803108ea001c00e87e50fda005c40d862900261a3c1878027008a12540299689014612d2018c0230043123c005401983e64692003c07b000d003e13e827500c1001e01680070012007c0078021009200ec01184fd00621a340148018806300ec022801709a2052c04d4021803e003c024814b0076011404c8010801f003c00f401b850651aa007c03f005a003c2648439000e0024022804909fa052c04080290a4d003e01180070d0200b400d40078046123c018800700a2003c01980450042014ca3d8048801f001c0288049001e04fc01196c10b424c5460c8016800f001c01f40318916008a003c031008a0084003800f009217c400884010066008cb6085a103be306400b80790c4a334c020403180420114003800f004611c405380328043008c00796910069001e0228031002e00fc011800f000e5b042d081990c4a010c010804f19a600f2010c00f0062001c01f80430042008c23897bf033218040ef848b2d8257fc34085810ba2011c29a804b03a20b7c033404b8c4a1684025876d0cc2236c928827d28d5012e01197bf11f6021a023c00f0042008c23897bf0332180415f81bf0b02359c35a9333049a5b6c03489e68087189401196c10b4206640b197df0e6200d431d88cd11160132003c0230b0201ec00386930d2a010cb49871d23ba478ca7a83cc8087008c003807b0d2a004c2c0804313a227643c6879313ba48944ed4043804612bc003c00f0046160403d81df08de011c2148007274a1f1c198832107e6042c0f0400780461604025875100862dc4003404b80461604b7c85372c520f34426404780f6004c3cc803781c2489406b4031801e008c2c0807b0d1a06cc03281df0156452491280e10025003e007803100461a3401d80370b0202a446d802d0916014c056807500f601140098d6d003d003e01d8031001e028400b4031807600440078031002e00b40288045004616040464031802200c40198049073e18d421b803f005e011c03693d705aa20e4aad94090fda1f94119823501d6027426684d31076))) (q (ReplayFast.packedGroup 4 0x3f400a858500ee1fec0444015808a021400f4005800a003c0018001004618d40048051028a509c2d093d300be0242002c00f0006000400880050012007c02884fd028a1584ae494270e620c6a002c03f006a4fdc13a9459011d000e01a8003002a00040ea8005007e113c02285d1012e2d2a00ac023095a003c0018017000a008c246800103aa005200bc001012a008a002c003001e10ec01f844f0002008c002847d012a591400391dd237500160018023000212d42bf91488007008c2588023091a000c00b8023095e02d4003801d00465b1426084af2a79000e0038017003a008c00086890d1a01f40b080fd23fe000c3af800510320d3412c40178046000434681f7007e00cc02280a70069003e0008007001e50c401d4015806e004a007c02d0076000431a8023001230640484001801e0004004801700f600540288007004637640298439003e066c03181310a12086200ac0070046373c01a929b00663764029802f00fa0734247801f00c65d4c022400f8076003c03f8010801f000400b803b086e0024003828323be1fb43f2883b005a011403d8625003e51940318cc328a5000e01197eb000d00060118001002e00c40168045002a014c0ba803b08e2003c03e97bf003e000c009400f80a205140074015ae22008a007c0232d82) (q (ReplayFast.packedGroup 3 0x24006800b25ce065412d858b1c8e0db4020400b800a0024006808b001e008c001800b1b6a07ec028400b80220024006808b001e06340094009811615040018023000a000434280b90109001601180010006001c11785f1013e00cc00080030be200fc31a80050cb2003c008800901261f7c43d964d2362556ca0482330db60d4a004c00300021f9c437806d087e09c42d0938e800b008c0008003000e08bc00580450076008c00080030d0a002404a8011002616f431381130081000e000800303ee008c3468035007e011400885d10531000e01a8003000200fc2278635000e008c002807d0012007c27e802d0122) (ReplayFast.packedGroup 1 0x200ac24880018046123c022808b0a8200040018023000a001c342803f0872)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39145 : (runProg 6 (evenMask 217) (s39145,get4 s39145 0) p39145).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 53] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6483 := (m.poolC false [23, 53] [58] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [58] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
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
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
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
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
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
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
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
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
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
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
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
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h21 h36 h38 h44 h56 h72 h82 h85 h103 h108
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s39145 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3415,Z7441,(R u1 Z9 1)⟩,⟨(R u82 Z925 82),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1623,(R (R Z6206 u44 44) u108 108),Z1623,Z1623⟩,⟨Z2679,Z6839,Z2679,Z2679⟩⟩,⟨⟨(R u103 Z346 103),Z3651,Z7685,(R u103 Z346 103)⟩,⟨Z1110,Z5180,Z1110,Z1110⟩,⟨(R Z1870 u108 108),(R (R Z6465 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2895,(R (R Z7075 u44 44) u108 108),Z2895,Z2895⟩⟩,⟨⟨Z605,Z3868,Z7775,Z605⟩,⟨Z1319,Z5530,Z1319,Z1319⟩,⟨(R u37 Z2284 37),Z6585,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7179,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z749,(R (R Z4808 u8 8) u72 72),Z749,Z749⟩,⟨Z1501,Z5938,Z1501,Z1501⟩,⟨Z2476,Z6696,Z2476,Z2476⟩,⟨Z3262,Z7288,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3465,Z7465,(R u65 Z65 65)⟩,⟨(R u91 Z970 91),(R Z5078 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1648,Z6250,Z1648,Z1648⟩,⟨Z2698,Z6861,Z2698,Z2698⟩⟩,⟨⟨Z472,Z3713,(R (R Z7715 u44 44) u108 108),Z472⟩,⟨(R u21 Z1163 21),(R Z5303 u56 56),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2011,Z6496,Z2011,Z2011⟩,⟨Z2911,Z7122,Z2911,Z2911⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4744 u8 8) u72 72),Z7793,(R Z644 u5 5)⟩,⟨(R u91 Z1379 91),(R Z5667 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2345,Z6612,Z2345,Z2345⟩,⟨(R u57 Z3111 57),Z7228,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z771,(R (R Z4827 u8 8) u72 72),Z771,Z771⟩,⟨Z1522,(R (R Z6002 u44 44) u108 108),Z1522,Z1522⟩,⟨Z2541,Z6740,Z2541,Z2541⟩,⟨Z3291,Z7340,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3546,Z7640,(R u65 Z126 65)⟩,⟨(R u82 Z1018 82),Z5103,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R Z1737 u2 2) u38 38),Z6305,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R Z2778 u38 38),Z6879,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z507,Z3780,Z7739,Z507⟩,⟨Z1202,Z5401,Z1202,Z1202⟩,⟨(R u121 Z2093 121),Z6521,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2941 121),Z7141,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z684,(R (R Z4766 u8 8) u72 72),Z7811,Z684⟩,⟨(R u27 Z1397 27),(R Z5772 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2382,(R (R Z6636 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3180,(R (R Z7250 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨Z800,(R (R (R Z4849 u8 8) u36 36) u72 72),Z800,Z800⟩,⟨Z1547,Z6126,Z1547,Z1547⟩,⟨(R u82 Z2582 82),Z6762,(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3311,Z7361,Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3603,Z7661,(R Z189 u72 72)⟩,⟨(R u21 Z1043 21),(R Z5152 u36 36),(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R Z1815 u97 97),Z6333,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R (R Z2827 u39 39) u56 56),Z7050,(R (R Z2827 u39 39) u56 56),(R (R Z2827 u39 39) u56 56)⟩⟩,⟨⟨(R u91 Z557 91),Z3824,Z7755,(R u91 Z557 91)⟩,⟨(R Z1248 u72 72),(R Z5467 u36 36),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2162,Z6560,Z2162,Z2162⟩,⟨(R u121 Z2973 121),Z7159,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z710,(R (R Z4784 u8 8) u72 72),(R (R Z7828 u44 44) u108 108),Z710⟩,⟨Z1446,Z5850,Z1446,Z1446⟩,⟨Z2439,Z6656,Z2439,Z2439⟩,⟨Z3205,Z7269,Z3205,Z3205⟩⟩,⟨⟨(R Z828 u72 72),(R (R (R Z4872 u8 8) u56 56) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1580 91),Z6162,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z6789,Z2626,Z2626⟩,⟨Z3353,(R (R Z7381 u44 44) u108 108),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3436,Z7447,(R u1 Z16 1)⟩,⟨(R u82 Z930 82),(R (R Z4902 u8 8) u72 72),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨Z1630,Z6221,Z1630,Z1630⟩,⟨Z2683,Z6844,Z2683,Z2683⟩⟩,⟨⟨Z429,Z3666,Z7693,Z429⟩,⟨(R u82 Z1134 82),Z5185,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),Z6469,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u39 39)⟩,⟨Z2899,Z7081,Z2899,Z2899⟩⟩,⟨⟨(R Z614 u108 108),Z3876,(R (R Z7779 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u82 Z1344 82),Z5540,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2291 37),Z6597,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3073 u44 44),Z7184,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z754,(R (R Z4812 u8 8) u72 72),Z754,Z754⟩,⟨Z1506,Z5969,Z1506,Z1506⟩,⟨(R Z2483 u108 108),Z6702,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3267,Z7296,Z3267,Z3267⟩⟩⟩,⟨⟨⟨Z88,Z3508,(R (R Z7470 u44 44) u108 108),Z88⟩,⟨(R u91 Z979 91),Z5087,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,(R (R Z6265 u44 44) u108 108),Z1652,Z1652⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z6865 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R Z481 u2 2),Z3733,Z7720,(R Z481 u2 2)⟩,⟨Z1180,Z5337,Z1180,Z1180⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R Z6505 u44 44) u108 108),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2929 57),Z7128,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4752 u8 8) u72 72),(R (R Z7799 u44 44) u108 108),(R (R Z668 u69 69) u109 109)⟩,⟨(R u91 Z1383 91),Z5700,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2353 u38 38),Z6616,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),Z7232,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z775,(R (R (R Z4834 u8 8) u56 56) u72 72),Z775,Z775⟩,⟨Z1527,Z6011,Z1527,Z1527⟩,⟨Z2553,Z6744,Z2553,Z2553⟩,⟨Z3298,Z7347,Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z139,Z3566,Z7646,Z139⟩,⟨Z1025,(R Z5123 u56 56),Z1025,Z1025⟩,⟨(R (R Z1761 u97 97) u102 102),Z6313,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2794,Z6883,Z2794,Z2794⟩⟩,⟨⟨Z511,Z3789,Z7743,Z511⟩,⟨(R (R Z1224 u8 8) u56 56),Z5415,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨Z2117,Z6526,Z2117,Z2117⟩,⟨(R u121 Z2945 121),Z7146,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u6 Z688 6),(R (R Z4770 u8 8) u72 72),Z7815,(R u6 Z688 6)⟩,⟨(R u27 Z1402 27),(R Z5776 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2389,(R (R Z6640 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3192,Z7254,Z3192,Z3192⟩⟩,⟨⟨Z806,(R (R Z4856 u8 8) u72 72),Z806,Z806⟩,⟨Z1551,Z6138,Z1551,Z1551⟩,⟨(R u82 Z2586 82),Z6771,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨Z3316,Z7369,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3619,Z7665,(R Z193 u72 72)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z5161 u56 56),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z1850,Z6337,Z1850,Z1850⟩,⟨(R u103 Z2840 103),Z7058,(R u103 Z2840 103),(R u103 Z2840 103)⟩⟩,⟨⟨Z566,Z3839,Z7760,Z566⟩,⟨(R Z1252 u72 72),(R Z5472 u36 36),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2166 u108 108),Z6564,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2977 121),Z7163,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4793 u8 8) u72 72),(R (R Z7832 u44 44) u108 108),(R Z719 u70 70)⟩,⟨Z1457,(R Z5857 u56 56),Z1457,Z1457⟩,⟨Z2449,Z6669,Z2449,Z2449⟩,⟨Z3209,(R (R Z7273 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z4883 u8 8) u72 72),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1590 91),Z6173,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2642,Z6821,Z2642,Z2642⟩,⟨Z3375,Z7385,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3443,Z7451,(R u65 Z21 65)⟩,⟨(R u82 Z934 82),Z5065,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1636,Z6226,Z1636,Z1636⟩,⟨Z2687,(R (R Z6849 u44 44) u108 108),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z443 65),Z3690,Z7699,(R u65 Z443 65)⟩,⟨Z1148,Z5190,Z1148,Z1148⟩,⟨(R u103 (R u101 Z1988 101) 103),Z6478,(R u103 (R u101 Z1988 101) 103),(R u103 (R u101 Z1988 101) 103)⟩,⟨Z2903,(R (R Z7111 u44 44) u108 108),Z2903,Z2903⟩⟩,⟨⟨Z618,Z3882,Z7783,Z618⟩,⟨(R u82 Z1351 82),Z5578,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2329,(R (R Z6602 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3089,Z7190,Z3089,Z3089⟩⟩,⟨⟨Z760,(R (R (R Z4816 u8 8) u36 36) u72 72),Z760,Z760⟩,⟨Z1510,Z5984,Z1510,Z1510⟩,⟨(R Z2487 u108 108),Z6712,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3274,Z7303,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3514,Z7475,(R u1 Z99 1)⟩,⟨Z989,Z5093,Z989,Z989⟩,⟨Z1656,Z6272,Z1656,Z1656⟩,⟨(R u37 (R u21 Z2719 21) 37),Z6869,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z489,Z3746,Z7728,Z489⟩,⟨Z1184,Z5354,Z1184,Z1184⟩,⟨(R u103 Z2045 103),Z6509,(R u103 Z2045 103),(R u103 Z2045 103)⟩,⟨(R u121 Z2933 121),Z7133,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u6 Z673 6),(R (R (R Z4758 u8 8) u36 36) u72 72),Z7803,(R u6 Z673 6)⟩,⟨(R u91 Z1388 91),Z5735,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2368,Z6620,Z2368,Z2368⟩,⟨Z3158,Z7239,Z3158,Z3158⟩⟩,⟨⟨Z781,(R (R (R Z4839 u8 8) u36 36) u72 72),Z781,Z781⟩,⟨Z1533,Z6020,Z1533,Z1533⟩,⟨Z2570,Z6753,Z2570,Z2570⟩,⟨Z3303,Z7353,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3572,Z7652,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨(R u82 Z1029 82),Z5132,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R Z1786 u36 36) u39 39),Z6318,(R (R Z1786 u36 36) u39 39),(R (R Z1786 u36 36) u39 39)⟩,⟨(R (R Z2802 u102 102) u117 117),Z7042,(R (R Z2802 u102 102) u117 117),(R (R Z2802 u102 102) u117 117)⟩⟩,⟨⟨(R u27 Z531 27),Z3813,Z7747,(R u27 Z531 27)⟩,⟨Z1231,Z5426,Z1231,Z1231⟩,⟨Z2135,Z6538,Z2135,Z2135⟩,⟨(R u57 Z2949 57),Z7150,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z694,(R (R Z4775 u8 8) u72 72),(R (R Z7820 u44 44) u108 108),Z694⟩,⟨(R u91 Z1423 91),(R (R Z5784 u36 36) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2398,(R (R Z6644 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3196,(R (R Z7258 u44 44) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z815,(R (R (R Z4861 u8 8) u36 36) u72 72),Z815,Z815⟩,⟨(R u27 Z1558 27),(R (R Z6143 u44 44) u108 108),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2600,Z6776,Z2600,Z2600⟩,⟨Z3322,Z7373,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),Z3635,(R (R Z7670 u44 44) u108 108),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨Z1095,Z5171,Z1095,Z1095⟩,⟨Z1857,Z6341,Z1857,Z1857⟩,⟨(R Z2854 u117 117),Z7062,(R Z2854 u117 117),(R Z2854 u117 117)⟩⟩,⟨⟨Z577,Z3858,Z7766,Z577⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5493,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6571,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z7168,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z726,(R (R Z4799 u8 8) u72 72),Z7839,Z726⟩,⟨Z1476,(R Z5870 u56 56),Z1476,Z1476⟩,⟨(R Z2458 u44 44),Z6682,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3233,(R (R Z7277 u44 44) u108 108),Z3233,Z3233⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z4887 u8 8) u72 72),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u91 Z1597 91),Z6193,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z6829,Z2647,Z2647⟩,⟨Z3382,Z7426,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3449,(R (R Z7461 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u27 Z945 27),Z5071,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z6234,Z1643,Z1643⟩,⟨Z2694,(R (R Z6856 u44 44) u108 108),Z2694,Z2694⟩⟩,⟨⟨Z459,Z3696,(R (R Z7705 u44 44) u108 108),Z459⟩,⟨Z1155,Z5214,Z1155,Z1155⟩,⟨(R u103 (R u101 Z1998 101) 103),Z6486,(R u103 (R u101 Z1998 101) 103),(R u103 (R u101 Z1998 101) 103)⟩,⟨Z2907,Z7116,Z2907,Z2907⟩⟩,⟨⟨(R Z639 u5 5),(R (R (R Z4011 u8 8) u36 36) u72 72),Z7787,(R Z639 u5 5)⟩,⟨(R u27 Z1367 27),Z5584,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨Z2335,Z6607,Z2335,Z2335⟩,⟨(R Z3101 u108 108),Z7196,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z765,(R (R Z4823 u8 8) u72 72),Z765,Z765⟩,⟨Z1514,Z5997,Z1514,Z1514⟩,⟨(R u121 Z2516 121),Z6736,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3285 u56 56),Z7335,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3521,Z7482,(R u65 Z116 65)⟩,⟨(R Z1011 u18 18),(R Z5098 u56 56),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6286,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2771,Z6873,Z2771,Z2771⟩⟩,⟨⟨Z499,Z3762,Z7735,Z499⟩,⟨(R Z1198 u85 85),(R Z5376 u36 36),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u57 Z2070 57),Z6517,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2937 121),Z7137,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u6 Z679 6),(R (R Z4762 u8 8) u72 72),Z7807,(R u6 Z679 6)⟩,⟨(R u91 Z1392 91),(R Z5747 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2377 u102 102) u109 109),(R (R Z6629 u44 44) u108 108),(R (R Z2377 u102 102) u109 109),(R (R Z2377 u102 102) u109 109)⟩,⟨Z3174,Z7245,Z3174,Z3174⟩⟩,⟨⟨Z790,(R (R (R Z4845 u8 8) u56 56) u72 72),Z790,Z790⟩,⟨Z1538,Z6104,Z1538,Z1538⟩,⟨(R u82 Z2577 82),Z6758,(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3307,Z7357,Z3307,Z3307⟩⟩⟩,⟨⟨⟨Z181,Z3589,Z7656,Z181⟩,⟨Z1033,(R Z5144 u56 56),Z1033,Z1033⟩,⟨(R u103 Z1798 103),(R (R Z6324 u44 44) u108 108),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2806,(R (R Z7046 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z548 91),Z3818,(R (R Z7751 u44 44) u108 108),(R u91 Z548 91)⟩,⟨Z1238,Z5457,Z1238,Z1238⟩,⟨Z2150,(R (R Z6543 u44 44) u108 108),Z2150,Z2150⟩,⟨(R u57 Z2953 57),(R (R Z7154 u44 44) u108 108),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z703,(R (R (R Z4780 u8 8) u56 56) u72 72),(R (R Z7824 u44 44) u108 108),Z703⟩,⟨(R u91 Z1427 91),Z5846,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2431 u109 109),(R (R Z6648 u44 44) u108 108),(R Z2431 u109 109),(R Z2431 u109 109)⟩,⟨Z3201,(R (R Z7265 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R Z824 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u27 Z1566 27),Z6156,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2616,Z6785,Z2616,Z2616⟩,⟨Z3339,(R (R Z7377 u44 44) u108 108),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R (R Z323 u5 5) u8 8) u39 39),Z3642,Z7675,(R (R (R Z323 u5 5) u8 8) u39 39)⟩,⟨(R u21 (R u6 Z1103 6) 21),Z5176,(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R Z1866 u108 108),Z6458,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2889,Z7066,Z2889,Z2889⟩⟩,⟨⟨Z593,Z3862,Z7771,Z593⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5518,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2221 u108 108),Z6577,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7173,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z733,(R (R (R Z4803 u8 8) u36 36) u72 72),Z7848,Z733⟩,⟨(R Z1495 u85 85),Z5887,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2465,Z6690,Z2465,Z2465⟩,⟨Z3246,Z7281,Z3246,Z3246⟩⟩,⟨⟨(R u82 Z920 82),(R (R Z4891 u8 8) u72 72),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1618,Z6201,Z1618,Z1618⟩,⟨Z2662,Z6834,Z2662,Z2662⟩,⟨Z3390,Z7434,Z3390,Z3390⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,Z7442,(R u1 Z10 1)⟩,⟨(R u82 Z926 82),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1626,Z6209,Z1626,Z1626⟩,⟨Z2680,Z6840,Z2680,Z2680⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3661,Z7688,(R (R Z347 u69 69) u72 72)⟩,⟨(R u6 Z1111 6),Z5181,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨(R u37 Z1882 37),(R (R Z6466 u44 44) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2896,Z7076,Z2896,Z2896⟩⟩,⟨⟨Z608,Z3873,(R (R Z7776 u44 44) u108 108),Z608⟩,⟨(R Z1329 u18 18),Z5535,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u37 Z2285 37),Z6586,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7180,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z751,(R (R (R Z4809 u8 8) u56 56) u72 72),Z751,Z751⟩,⟨Z1502,Z5946,Z1502,Z1502⟩,⟨Z2477,Z6697,Z2477,Z2477⟩,⟨Z3263,Z7289,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3469,Z7467,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u91 Z971 91),Z5082,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,Z6252,Z1649,Z1649⟩,⟨Z2699,Z6862,Z2699,Z2699⟩⟩,⟨⟨Z475,Z3716,(R (R Z7716 u44 44) u108 108),Z475⟩,⟨(R u21 Z1164 21),(R Z5317 u36 36),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),Z6497,(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2918 57),Z7124,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z647,(R (R (R Z4747 u8 8) u56 56) u72 72),Z7796,Z647⟩,⟨(R u91 Z1380 91),Z5674,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2348,Z6613,Z2348,Z2348⟩,⟨(R u57 Z3112 57),Z7229,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z772,(R (R (R Z4828 u8 8) u36 36) u72 72),Z772,Z772⟩,⟨Z1524,(R (R Z6003 u44 44) u108 108),Z1524,Z1524⟩,⟨Z2544,(R (R Z6741 u44 44) u108 108),Z2544,Z2544⟩,⟨Z3294,Z7343,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3550,Z7643,(R u65 Z127 65)⟩,⟨(R u82 Z1019 82),Z5104,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨Z1752,Z6306,Z1752,Z1752⟩,⟨(R (R Z2779 u38 38) u56 56),Z6880,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z508,Z3783,Z7740,Z508⟩,⟨Z1203,(R Z5404 u56 56),Z1203,Z1203⟩,⟨(R u121 Z2100 121),Z6523,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2942 121),Z7143,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u6 Z685 6),(R (R Z4767 u8 8) u72 72),Z7812,(R u6 Z685 6)⟩,⟨(R u27 Z1398 27),(R Z5773 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2383,(R (R Z6637 u44 44) u108 108),Z2383,Z2383⟩,⟨Z3181,Z7251,Z3181,Z3181⟩⟩,⟨⟨(R Z801 u8 8),(R (R Z4852 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1548,Z6128,Z1548,Z1548⟩,⟨(R u82 Z2583 82),Z6763,(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3312,Z7362,Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3613,Z7662,(R Z190 u72 72)⟩,⟨(R u21 Z1044 21),(R Z5154 u36 36),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1845,Z6334,Z1845,Z1845⟩,⟨(R (R Z2829 u39 39) u56 56),Z7051,(R (R Z2829 u39 39) u56 56),(R (R Z2829 u39 39) u56 56)⟩⟩,⟨⟨(R u91 Z558 91),Z3830,Z7756,(R u91 Z558 91)⟩,⟨Z1249,(R Z5468 u36 36),Z1249,Z1249⟩,⟨Z2163,Z6561,Z2163,Z2163⟩,⟨(R u121 Z2974 121),Z7160,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z713,(R (R Z4785 u8 8) u72 72),(R (R Z7829 u44 44) u108 108),Z713⟩,⟨Z1447,Z5851,Z1447,Z1447⟩,⟨Z2443,Z6660,Z2443,Z2443⟩,⟨Z3206,Z7270,Z3206,Z3206⟩⟩,⟨⟨(R Z829 u72 72),(R (R Z4874 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1584 91),Z6164,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,Z6790,Z2627,Z2627⟩,⟨Z3359,(R (R Z7382 u44 44) u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3437,Z7448,(R u1 Z17 1)⟩,⟨(R u82 Z931 82),(R (R Z4903 u8 8) u72 72),(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1631,Z6222,Z1631,Z1631⟩,⟨Z2684,Z6845,Z2684,Z2684⟩⟩,⟨⟨(R u65 Z434 65),Z3668,Z7694,(R u65 Z434 65)⟩,⟨Z1136,(R Z5187 u56 56),Z1136,Z1136⟩,⟨(R u103 (R u101 Z1985 101) 103),Z6471,(R u103 (R u101 Z1985 101) 103),(R u103 (R u101 Z1985 101) 103)⟩,⟨Z2900,Z7108,Z2900,Z2900⟩⟩,⟨⟨(R Z615 u108 108),Z3879,(R (R Z7780 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1345,(R Z5545 u36 36),Z1345,Z1345⟩,⟨(R u37 Z2294 37),Z6598,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3074,Z7185,Z3074,Z3074⟩⟩,⟨⟨Z755,(R (R Z4813 u8 8) u72 72),Z755,Z755⟩,⟨Z1507,Z5970,Z1507,Z1507⟩,⟨(R Z2484 u108 108),Z6704,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3268,Z7299,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3509,(R (R Z7471 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u91 Z980 91),Z5088,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,(R (R Z6266 u44 44) u108 108),Z1653,Z1653⟩,⟨(R u37 Z2712 37),(R (R Z6866 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z484 u2 2),Z3742,Z7721,(R Z484 u2 2)⟩,⟨Z1181,Z5338,Z1181,Z1181⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R Z6506 u44 44) u108 108),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2930 121),Z7129,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4753 u8 8) u72 72),(R (R Z7800 u44 44) u108 108),(R (R Z669 u69 69) u109 109)⟩,⟨(R u91 Z1384 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2354 u38 38),Z6617,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3138 121),Z7235,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z776,(R (R Z4836 u8 8) u72 72),Z776,Z776⟩,⟨Z1530,Z6014,Z1530,Z1530⟩,⟨Z2558,Z6745,Z2558,Z2558⟩,⟨Z3299,Z7349,Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z141,Z3568,Z7647,Z141⟩,⟨(R u82 Z1026 82),(R Z5128 u36 36),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1762 u97 97),Z6314,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2797,Z7037,Z2797,Z2797⟩⟩,⟨⟨(R u27 Z515 27),Z3799,Z7744,(R u27 Z515 27)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5417,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2122,Z6528,Z2122,Z2122⟩,⟨Z2946,Z7147,Z2946,Z2946⟩⟩,⟨⟨(R u6 Z689 6),(R (R Z4771 u8 8) u72 72),Z7817,(R u6 Z689 6)⟩,⟨(R u27 Z1403 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2392,(R (R Z6641 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3193,Z7255,Z3193,Z3193⟩⟩,⟨⟨Z809,(R (R Z4857 u8 8) u72 72),Z809,Z809⟩,⟨Z1552,Z6140,Z1552,Z1552⟩,⟨(R u82 Z2587 82),(R (R Z6772 u44 44) u108 108),(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨Z3317,(R (R Z7370 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),Z3620,(R (R Z7667 u44 44) u108 108),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z5162,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z1851,Z6338,Z1851,Z1851⟩,⟨Z2841,Z7059,Z2841,Z2841⟩⟩,⟨⟨Z567,Z3840,Z7761,Z567⟩,⟨(R Z1253 u72 72),Z5481,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2167 u108 108),Z6568,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2978 121),Z7165,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4794 u8 8) u72 72),Z7836,(R Z721 u70 70)⟩,⟨(R u21 Z1462 21),(R Z5863 u56 56),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2450,Z6670,Z2450,Z2450⟩,⟨Z3210,(R (R Z7274 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),(R (R Z4884 u8 8) u72 72),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u91 Z1591 91),Z6185,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2644,(R (R Z6822 u44 44) u108 108),Z2644,Z2644⟩,⟨Z3376,Z7386,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3445,Z7453,(R u65 Z22 65)⟩,⟨(R u82 Z935 82),Z5066,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨Z1640,Z6227,Z1640,Z1640⟩,⟨Z2688,Z6852,Z2688,Z2688⟩⟩,⟨⟨(R u65 Z447 65),Z3691,Z7701,(R u65 Z447 65)⟩,⟨(R u21 Z1151 21),Z5191,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u103 (R u101 Z1995 101) 103),Z6481,(R u103 (R u101 Z1995 101) 103),(R u103 (R u101 Z1995 101) 103)⟩,⟨Z2904,Z7112,Z2904,Z2904⟩⟩,⟨⟨Z621,Z3883,Z7784,Z621⟩,⟨(R u82 Z1353 82),Z5579,(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2330,(R (R Z6603 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3096,Z7192,Z3096,Z3096⟩⟩,⟨⟨Z761,(R (R Z4817 u8 8) u72 72),Z761,Z761⟩,⟨Z1511,Z5986,Z1511,Z1511⟩,⟨(R u57 Z2490 57),Z6731,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3276,Z7304,Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3515,Z7476,(R u1 Z101 1)⟩,⟨Z995,Z5095,Z995,Z995⟩,⟨Z1657,Z6274,Z1657,Z1657⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6870,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z495,Z3749,Z7730,Z495⟩,⟨(R Z1195 u85 85),Z5361,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2054,Z6510,Z2054,Z2054⟩,⟨(R u121 Z2934 121),Z7134,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z674,(R (R Z4759 u8 8) u72 72),Z7804,Z674⟩,⟨(R u91 Z1389 91),Z5736,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2371,Z6621,Z2371,Z2371⟩,⟨Z3167,(R (R Z7241 u44 44) u108 108),Z3167,Z3167⟩⟩,⟨⟨Z783,(R (R Z4840 u8 8) u72 72),Z783,Z783⟩,⟨Z1535,Z6022,Z1535,Z1535⟩,⟨(R u82 Z2571 82),Z6754,(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3304,Z7354,Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z175,Z3574,(R (R Z7653 u44 44) u108 108),Z175⟩,⟨(R u82 Z1030 82),Z5135,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R (R Z1787 u36 36) u39 39),Z6319,(R (R Z1787 u36 36) u39 39),(R (R Z1787 u36 36) u39 39)⟩,⟨(R (R Z2803 u102 102) u117 117),Z7043,(R (R Z2803 u102 102) u117 117),(R (R Z2803 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z541 91),Z3814,(R (R Z7748 u44 44) u108 108),(R u91 Z541 91)⟩,⟨Z1232,(R Z5433 u36 36),Z1232,Z1232⟩,⟨Z2137,Z6540,Z2137,Z2137⟩,⟨(R u57 Z2950 57),Z7151,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z698,(R (R Z4776 u8 8) u72 72),(R (R Z7821 u44 44) u108 108),Z698⟩,⟨(R u91 Z1424 91),(R (R Z5785 u36 36) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2401,(R (R Z6645 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3198,Z7259,Z3198,Z3198⟩⟩,⟨⟨Z816,(R (R (R Z4862 u8 8) u36 36) u72 72),Z816,Z816⟩,⟨(R u27 Z1559 27),Z6150,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,Z6782,Z2606,Z2606⟩,⟨Z3326,Z7374,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z300,Z3637,(R (R Z7671 u44 44) u108 108),Z300⟩,⟨(R u21 Z1097 21),Z5172,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1860,Z6449,Z1860,Z1860⟩,⟨Z2886,Z7063,Z2886,Z2886⟩⟩,⟨⟨Z579,Z3859,Z7768,Z579⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5501,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2217 u108 108),Z6572,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u121 Z2982 121),Z7169,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z728,(R (R Z4800 u8 8) u72 72),Z7840,Z728⟩,⟨Z1477,(R Z5871 u56 56),Z1477,Z1477⟩,⟨(R Z2460 u44 44),Z6686,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3234,Z7278,Z3234,Z3234⟩⟩,⟨⟨(R u82 Z913 82),(R (R Z4888 u8 8) u72 72),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u91 Z1598 91),Z6195,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,Z6830,Z2649,Z2649⟩,⟨Z3384,(R (R Z7427 u44 44) u108 108),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3456,Z7462,(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u27 Z954 27),Z5072,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1644,Z6245,Z1644,Z1644⟩,⟨Z2695,Z6857,Z2695,Z2695⟩⟩,⟨⟨Z460,Z3707,(R (R Z7712 u44 44) u108 108),Z460⟩,⟨Z1158,Z5215,Z1158,Z1158⟩,⟨(R u103 (R u101 Z1999 101) 103),Z6488,(R u103 (R u101 Z1999 101) 103),(R u103 (R u101 Z1999 101) 103)⟩,⟨Z2908,Z7118,Z2908,Z2908⟩⟩,⟨⟨(R Z640 u5 5),Z4651,Z7788,(R Z640 u5 5)⟩,⟨(R u27 Z1369 27),(R Z5604 u56 56),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨Z2336,Z6608,Z2336,Z2336⟩,⟨(R Z3102 u108 108),Z7198,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z766,(R (R Z4824 u8 8) u72 72),Z766,Z766⟩,⟨Z1519,Z5998,Z1519,Z1519⟩,⟨(R u121 Z2523 121),Z6737,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3286 u56 56),(R (R Z7336 u44 44) u108 108),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3524,Z7483,(R u65 Z117 65)⟩,⟨(R Z1013 u18 18),Z5099,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1712,Z6288,Z1712,Z1712⟩,⟨(R (R Z2774 u38 38) u56 56),Z6875,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z501,Z3763,Z7736,Z501⟩,⟨Z1199,(R Z5377 u36 36),Z1199,Z1199⟩,⟨(R u57 Z2074 57),Z6518,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2938 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u6 Z680 6),(R (R Z4763 u8 8) u72 72),Z7808,(R u6 Z680 6)⟩,⟨(R u91 Z1393 91),(R Z5748 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2378 u109 109),(R (R Z6630 u44 44) u108 108),(R Z2378 u109 109),(R Z2378 u109 109)⟩,⟨Z3175,Z7246,Z3175,Z3175⟩⟩,⟨⟨Z793,(R (R Z4846 u8 8) u72 72),Z793,Z793⟩,⟨Z1539,Z6110,Z1539,Z1539⟩,⟨Z2579,Z6759,Z2579,Z2579⟩,⟨Z3308,Z7358,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z182,Z3595,Z7657,Z182⟩,⟨Z1034,(R Z5148 u36 36),Z1034,Z1034⟩,⟨Z1799,Z6325,Z1799,Z1799⟩,⟨Z2819,Z7047,Z2819,Z2819⟩⟩,⟨⟨(R u91 Z550 91),Z3820,(R (R Z7752 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1240,Z5461,Z1240,Z1240⟩,⟨Z2152,(R (R Z6544 u44 44) u108 108),Z2152,Z2152⟩,⟨(R u57 Z2954 57),(R (R Z7155 u44 44) u108 108),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z704,(R (R Z4781 u8 8) u72 72),(R (R Z7825 u44 44) u108 108),Z704⟩,⟨(R u91 Z1428 91),(R Z5847 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2435,(R (R Z6650 u44 44) u108 108),Z2435,Z2435⟩,⟨Z3202,Z7266,Z3202,Z3202⟩⟩,⟨⟨(R Z825 u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u27 Z1570 27),Z6157,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2618,(R (R Z6786 u44 44) u108 108),Z2618,Z2618⟩,⟨Z3341,(R (R Z7378 u44 44) u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z324 u5 5) u8 8) u39 39),Z3644,Z7676,(R (R (R Z324 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1104 21),Z5177,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1867,Z6461,Z1867,Z1867⟩,⟨Z2890,Z7071,Z2890,Z2890⟩⟩,⟨⟨Z596,Z3863,Z7772,Z596⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5519,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2222,Z6580,Z2222,Z2222⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7176,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z734,(R (R Z4804 u8 8) u72 72),Z7850,Z734⟩,⟨(R Z1498 u85 85),Z5918,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2469,Z6691,Z2469,Z2469⟩,⟨Z3258,Z7282,Z3258,Z3258⟩⟩,⟨⟨(R u82 Z921 82),(R (R Z4893 u8 8) u72 72),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1620,Z6203,Z1620,Z1620⟩,⟨(R (R Z2670 u36 36) u56 56),Z6835,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3401,(R (R Z7437 u44 44) u108 108),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3432,Z7445,(R u1 Z11 1)⟩,⟨(R u82 Z927 82),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1628,Z6216,Z1628,Z1628⟩,⟨Z2681,(R (R Z6841 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z406,Z3663,(R (R Z7690 u44 44) u108 108),Z406⟩,⟨(R u6 Z1115 6),Z5182,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u37 Z1883 37),(R (R Z6467 u44 44) u108 108),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2897,Z7078,Z2897,Z2897⟩⟩,⟨⟨Z612,Z3874,(R (R Z7777 u44 44) u108 108),Z612⟩,⟨Z1330,Z5537,Z1330,Z1330⟩,⟨(R u37 Z2287 37),Z6588,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7181 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z752,(R (R Z4810 u8 8) u72 72),Z752,Z752⟩,⟨Z1504,Z5958,Z1504,Z1504⟩,⟨Z2481,Z6698,Z2481,Z2481⟩,⟨Z3264,Z7290,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3470,(R (R Z7468 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u91 Z973 91),(R Z5084 u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,Z6261,Z1650,Z1650⟩,⟨(R u37 Z2703 37),(R (R Z6863 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z478,Z3718,(R (R Z7717 u44 44) u108 108),Z478⟩,⟨Z1167,Z5327,Z1167,Z1167⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),Z6498,(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u39 39)⟩,⟨(R u57 Z2923 57),Z7125,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4750 u8 8) u72 72),(R (R Z7797 u44 44) u108 108),(R Z665 u69 69)⟩,⟨(R u91 Z1381 91),Z5675,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2350 u38 38),Z6614,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z3118 57),Z7230,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z773,(R (R Z4831 u8 8) u72 72),Z773,Z773⟩,⟨Z1525,Z6005,Z1525,Z1525⟩,⟨Z2547,Z6742,Z2547,Z2547⟩,⟨Z3295,Z7344,Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,Z7644,(R u65 Z129 65)⟩,⟨Z1021,Z5109,Z1021,Z1021⟩,⟨(R (R Z1759 u97 97) u102 102),Z6307,(R (R Z1759 u97 97) u102 102),(R (R Z1759 u97 97) u102 102)⟩,⟨Z2790,Z6881,Z2790,Z2790⟩⟩,⟨⟨Z509,Z3784,(R (R Z7741 u44 44) u108 108),Z509⟩,⟨Z1206,(R Z5408 u56 56),Z1206,Z1206⟩,⟨(R u121 Z2106 121),Z6524,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2943 121),Z7144,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u6 Z686 6),(R (R Z4768 u8 8) u72 72),Z7813,(R u6 Z686 6)⟩,⟨(R u27 Z1399 27),(R Z5774 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2386,(R (R Z6638 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3186,Z7252,Z3186,Z3186⟩⟩,⟨⟨(R Z803 u8 8),(R (R Z4853 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1549,Z6130,Z1549,Z1549⟩,⟨Z2584,Z6768,Z2584,Z2584⟩,⟨Z3313,(R (R Z7363 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z191,Z3615,Z7663,Z191⟩,⟨(R u21 Z1046 21),(R Z5155 u36 36),(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨Z1847,Z6335,Z1847,Z1847⟩,⟨(R (R Z2830 u39 39) u56 56),Z7052,(R (R Z2830 u39 39) u56 56),(R (R Z2830 u39 39) u56 56)⟩⟩,⟨⟨Z560,Z3833,Z7757,Z560⟩,⟨(R Z1250 u72 72),(R (R Z5469 u36 36) u56 56),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R Z2164 u108 108),Z6562,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2975 121),Z7161,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z716,(R (R Z4787 u8 8) u72 72),(R (R Z7830 u44 44) u108 108),Z716⟩,⟨(R u21 Z1449 21),Z5852,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2444,Z6664,Z2444,Z2444⟩,⟨Z3207,Z7271,Z3207,Z3207⟩⟩,⟨⟨Z830,(R (R Z4876 u8 8) u72 72),Z830,Z830⟩,⟨(R u91 Z1585 91),Z6166,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z6791,Z2630,Z2630⟩,⟨Z3372,Z7383,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3439,Z7449,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u82 Z932 82),(R Z4917 u56 56),(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1634,Z6223,Z1634,Z1634⟩,⟨Z2685,Z6846,Z2685,Z2685⟩⟩,⟨⟨(R u65 Z437 65),Z3670,Z7695,(R u65 Z437 65)⟩,⟨(R u82 Z1139 82),(R Z5188 u56 56),(R u82 Z1139 82),(R u82 Z1139 82)⟩,⟨(R u103 (R u101 Z1986 101) 103),Z6473,(R u103 (R u101 Z1986 101) 103),(R u103 (R u101 Z1986 101) 103)⟩,⟨Z2901,Z7109,Z2901,Z2901⟩⟩,⟨⟨(R Z616 u108 108),Z3880,(R (R Z7781 u44 44) u108 108),(R Z616 u108 108)⟩,⟨(R u82 Z1347 82),(R Z5546 u36 36),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2296 37),Z6599,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3075 u44 44),Z7186,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z758,(R (R Z4814 u8 8) u72 72),Z758,Z758⟩,⟨Z1508,Z5981,Z1508,Z1508⟩,⟨Z2485,Z6706,Z2485,Z2485⟩,⟨Z3270,(R (R Z7300 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3510,(R (R Z7472 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R u91 Z982 91),Z5090,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1654,(R (R Z6268 u44 44) u108 108),Z1654,Z1654⟩,⟨(R u37 Z2714 37),(R (R Z6867 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z485 u2 2),Z3743,Z7723,(R Z485 u2 2)⟩,⟨Z1182,Z5339,Z1182,Z1182⟩,⟨(R u103 Z2042 103),(R (R Z6507 u44 44) u108 108),(R u103 Z2042 103),(R u103 Z2042 103)⟩,⟨(R u121 Z2931 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4754 u8 8) u72 72),(R (R Z7801 u44 44) u108 108),(R (R Z670 u69 69) u109 109)⟩,⟨(R u91 Z1385 91),(R Z5714 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2355 u38 38),Z6618,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3144 121),Z7236,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z777,(R (R Z4837 u8 8) u72 72),Z777,Z777⟩,⟨Z1531,Z6016,Z1531,Z1531⟩,⟨(R Z2563 u18 18),Z6749,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3301,Z7350,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3569,Z7649,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨(R u82 Z1027 82),Z5129,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R Z1763 u97 97) u102 102),Z6316,(R (R Z1763 u97 97) u102 102),(R (R Z1763 u97 97) u102 102)⟩,⟨(R (R Z2800 u102 102) u117 117),Z7038,(R (R Z2800 u102 102) u117 117),(R (R Z2800 u102 102) u117 117)⟩⟩,⟨⟨(R u27 Z518 27),Z3810,Z7745,(R u27 Z518 27)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5421 u36 36),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2126,Z6534,Z2126,Z2126⟩,⟨(R u57 Z2947 57),Z7148,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z690,(R (R Z4772 u8 8) u72 72),(R (R Z7818 u44 44) u108 108),Z690⟩,⟨(R u91 Z1421 91),(R Z5780 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2394,(R (R Z6642 u44 44) u108 108),Z2394,Z2394⟩,⟨Z3194,Z7256,Z3194,Z3194⟩⟩,⟨⟨Z810,(R (R Z4858 u8 8) u72 72),Z810,Z810⟩,⟨Z1553,(R (R Z6141 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2588,Z6773,Z2588,Z2588⟩,⟨Z3319,Z7371,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),Z3632,(R (R Z7668 u44 44) u108 108),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z5163,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1854,Z6339,Z1854,Z1854⟩,⟨(R u103 Z2842 103),Z7060,(R u103 Z2842 103),(R u103 Z2842 103)⟩⟩,⟨⟨Z570,Z3841,Z7762,Z570⟩,⟨Z1254,Z5487,Z1254,Z1254⟩,⟨(R Z2169 u108 108),Z6569,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 Z2979 121),Z7166,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z723 u70 70),(R (R (R Z4795 u8 8) u56 56) u72 72),Z7837,(R Z723 u70 70)⟩,⟨(R u21 Z1467 21),(R Z5865 u56 56),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2451,Z6673,Z2451,Z2451⟩,⟨Z3211,(R (R Z7275 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u91 Z1592 91),Z6189,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2645,Z6823,Z2645,Z2645⟩,⟨Z3378,Z7387,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3446,(R (R Z7454 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u27 Z938 27),Z5067,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1641,Z6228,Z1641,Z1641⟩,⟨Z2692,Z6853,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z450 65),Z3692,Z7702,(R u65 Z450 65)⟩,⟨(R u21 Z1152 21),Z5192,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u103 (R u101 Z1996 101) 103),Z6482,(R u103 (R u101 Z1996 101) 103),(R u103 (R u101 Z1996 101) 103)⟩,⟨Z2905,Z7113,Z2905,Z2905⟩⟩,⟨⟨Z622,Z3890,Z7785,Z622⟩,⟨Z1356,Z5580,Z1356,Z1356⟩,⟨Z2332,(R (R Z6604 u44 44) u108 108),Z2332,Z2332⟩,⟨(R Z3099 u108 108),Z7194,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z763,(R (R Z4819 u8 8) u72 72),Z763,Z763⟩,⟨Z1512,Z5990,Z1512,Z1512⟩,⟨(R u57 Z2493 57),Z6732,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3277,Z7332,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,Z7477,(R u1 Z103 1)⟩,⟨Z1006,Z5096,Z1006,Z1006⟩,⟨Z1658,Z6276,Z1658,Z1658⟩,⟨Z2753,Z6871,Z2753,Z2753⟩⟩,⟨⟨Z497,Z3750,Z7733,Z497⟩,⟨(R Z1196 u85 85),Z5366,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R Z2063 u72 72) u102 102),Z6512,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2935 121),Z7135,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,(R (R Z4760 u8 8) u72 72),Z7805,Z675⟩,⟨(R u91 Z1390 91),Z5737,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2374,Z6622,Z2374,Z2374⟩,⟨Z3172,Z7242,Z3172,Z3172⟩⟩,⟨⟨Z784,(R (R Z4842 u8 8) u72 72),Z784,Z784⟩,⟨Z1536,Z6026,Z1536,Z1536⟩,⟨Z2573,Z6756,Z2573,Z2573⟩,⟨Z3305,(R (R Z7355 u44 44) u108 108),Z3305,Z3305⟩⟩⟩,⟨⟨⟨Z176,Z3575,Z7654,Z176⟩,⟨(R u82 Z1031 82),Z5136,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R (R Z1788 u36 36) u39 39),(R (R Z6321 u44 44) u108 108),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨(R (R Z2804 u102 102) u117 117),Z7044,(R (R Z2804 u102 102) u117 117),(R (R Z2804 u102 102) u117 117)⟩⟩,⟨⟨(R u91 Z544 91),Z3816,(R (R Z7749 u44 44) u108 108),(R u91 Z544 91)⟩,⟨Z1234,(R Z5444 u36 36),Z1234,Z1234⟩,⟨(R Z2140 u44 44),(R (R Z6541 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2951 57),(R (R Z7152 u44 44) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z700,(R (R Z4777 u8 8) u72 72),(R (R Z7822 u44 44) u108 108),Z700⟩,⟨(R u91 Z1425 91),(R Z5839 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R Z2406 u39 39),(R (R Z6646 u44 44) u108 108),(R Z2406 u39 39),(R Z2406 u39 39)⟩,⟨Z3199,Z7262,Z3199,Z3199⟩⟩,⟨⟨Z819,(R (R (R Z4863 u8 8) u36 36) u72 72),Z819,Z819⟩,⟨(R u27 Z1560 27),Z6152,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2613,Z6783,Z2613,Z2613⟩,⟨Z3327,Z7375,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3639,(R (R Z7672 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z5174 u56 56),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨Z1863,Z6454,Z1863,Z1863⟩,⟨Z2887,Z7064,Z2887,Z2887⟩⟩,⟨⟨(R Z588 u44 44),Z3860,(R (R Z7769 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5509,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2219 u108 108),(R (R Z6573 u44 44) u108 108),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2999,Z7170,Z2999,Z2999⟩⟩,⟨⟨Z729,(R (R Z4801 u8 8) u72 72),Z7842,Z729⟩,⟨Z1483,Z5874,Z1483,Z1483⟩,⟨Z2463,Z6688,Z2463,Z2463⟩,⟨Z3241,Z7279,Z3241,Z3241⟩⟩,⟨⟨(R u82 Z914 82),(R (R Z4889 u8 8) u72 72),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1606,Z6196,Z1606,Z1606⟩,⟨Z2651,(R (R Z6832 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3385,Z7431,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3462,Z7463,(R u65 Z63 65)⟩,⟨(R u91 Z964 91),Z5073,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1646,Z6248,Z1646,Z1646⟩,⟨Z2696,Z6859,Z2696,Z2696⟩⟩,⟨⟨Z463,Z3708,(R (R Z7713 u44 44) u108 108),Z463⟩,⟨(R u21 Z1160 21),Z5221,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u103 (R u101 Z2000 101) 103),Z6493,(R u103 (R u101 Z2000 101) 103),(R u103 (R u101 Z2000 101) 103)⟩,⟨Z2909,Z7119,Z2909,Z2909⟩⟩,⟨⟨(R Z642 u5 5),Z4663,Z7790,(R Z642 u5 5)⟩,⟨(R u27 Z1377 27),(R Z5616 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z6609,Z2341,Z2341⟩,⟨(R Z3103 u108 108),Z7199,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z768,(R (R Z4825 u8 8) u72 72),Z768,Z768⟩,⟨Z1520,Z5999,Z1520,Z1520⟩,⟨(R u121 Z2529 121),Z6738,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3288 u56 56),Z7337,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3525,Z7484,(R u65 Z118 65)⟩,⟨Z1014,Z5100,Z1014,Z1014⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),Z6289,(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6877,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z504,Z3775,Z7737,Z504⟩,⟨(R Z1200 u85 85),(R (R Z5378 u36 36) u56 56),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u57 Z2076 57),Z6519,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2939 121),Z7139,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z681,(R (R (R Z4764 u8 8) u56 56) u72 72),Z7809,Z681⟩,⟨(R u27 Z1395 27),(R Z5749 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R (R Z2379 u102 102) u109 109),(R (R Z6632 u44 44) u108 108),(R (R Z2379 u102 102) u109 109),(R (R Z2379 u102 102) u109 109)⟩,⟨Z3178,Z7248,Z3178,Z3178⟩⟩,⟨⟨(R Z798 u8 8),(R (R Z4847 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1545,Z6122,Z1545,Z1545⟩,⟨(R u82 Z2580 82),Z6760,(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3309,Z7359,Z3309,Z3309⟩⟩⟩,⟨⟨⟨Z187,Z3596,Z7658,Z187⟩,⟨Z1035,(R Z5150 u36 36),Z1035,Z1035⟩,⟨Z1801,Z6328,Z1801,Z1801⟩,⟨Z2821,Z7048,Z2821,Z2821⟩⟩,⟨⟨(R u91 Z554 91),Z3821,(R (R Z7753 u44 44) u108 108),(R u91 Z554 91)⟩,⟨Z1242,Z5463,Z1242,Z1242⟩,⟨Z2160,Z6548,Z2160,Z2160⟩,⟨(R u57 Z2955 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z707,(R (R Z4782 u8 8) u72 72),(R (R Z7826 u44 44) u108 108),Z707⟩,⟨(R u91 Z1429 91),(R Z5848 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2437,(R (R Z6652 u44 44) u108 108),Z2437,Z2437⟩,⟨Z3203,Z7267,Z3203,Z3203⟩⟩,⟨⟨Z826,(R (R (R Z4867 u8 8) u36 36) u72 72),Z826,Z826⟩,⟨(R u27 Z1571 27),Z6158,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2621,Z6787,Z2621,Z2621⟩,⟨Z3351,(R (R Z7379 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z326 u5 5) u39 39),Z3645,Z7679,(R (R Z326 u5 5) u39 39)⟩,⟨(R u21 (R u6 Z1105 6) 21),Z5178,(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R Z1868 u108 108),Z6462,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2892,Z7072,Z2892,Z2892⟩⟩,⟨⟨Z602,Z3864,Z7773,Z602⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5521,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2278 37),Z6582,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7177,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z739,(R (R Z4806 u8 8) u72 72),Z7851,Z739⟩,⟨(R Z1499 u85 85),Z5922,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2471,Z6692,Z2471,Z2471⟩,⟨Z3259,Z7284,Z3259,Z3259⟩⟩,⟨⟨(R u82 Z922 82),(R (R (R Z4894 u8 8) u56 56) u72 72),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1621,Z6204,Z1621,Z1621⟩,⟨Z2674,Z6836,Z2674,Z2674⟩,⟨Z3403,Z7438,Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3433,(R (R Z7446 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u82 Z929 82),(R (R Z4901 u8 8) u72 72),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨Z1629,Z6220,Z1629,Z1629⟩,⟨Z2682,Z6842,Z2682,Z2682⟩⟩,⟨⟨(R u1 Z411 1),Z3665,Z7691,(R u1 Z411 1)⟩,⟨(R u82 Z1132 82),(R Z5183 u56 56),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨(R u37 Z1885 37),(R (R Z6468 u44 44) u108 108),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2898,Z7079,Z2898,Z2898⟩⟩,⟨⟨(R Z613 u108 108),Z3875,(R (R Z7778 u44 44) u108 108),(R Z613 u108 108)⟩,⟨(R Z1331 u18 18),(R Z5538 u56 56),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u37 Z2290 37),Z6590,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3052,Z7182,Z3052,Z3052⟩⟩,⟨⟨Z753,(R (R Z4811 u8 8) u72 72),Z753,Z753⟩,⟨Z1505,Z5962,Z1505,Z1505⟩,⟨(R Z2482 u108 108),Z6700,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3265,Z7292,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3472,(R (R Z7469 u44 44) u108 108),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u91 Z977 91),Z5086,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,Z6263,Z1651,Z1651⟩,⟨(R u37 Z2708 37),(R (R Z6864 u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R Z480 u2 2),Z3721,Z7719,(R Z480 u2 2)⟩,⟨Z1168,Z5333,Z1168,Z1168⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),Z6499,(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u39 39) u56 56)⟩,⟨(R u57 Z2925 57),Z7126,(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R Z4751 u8 8) u72 72),(R (R Z7798 u44 44) u108 108),(R (R Z666 u69 69) u109 109)⟩,⟨(R u91 Z1382 91),Z5677,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2351 u38 38),Z6615,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3124 57),(R (R Z7231 u44 44) u108 108),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z774,(R (R Z4833 u8 8) u72 72),Z774,Z774⟩,⟨Z1526,Z6009,Z1526,Z1526⟩,⟨Z2552,Z6743,Z2552,Z2552⟩,⟨Z3297,(R (R Z7346 u44 44) u108 108),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R (R Z7645 u44 44) u108 108),(R u65 Z130 65)⟩,⟨Z1022,Z5113,Z1022,Z1022⟩,⟨(R (R Z1760 u97 97) u102 102),Z6308,(R (R Z1760 u97 97) u102 102),(R (R Z1760 u97 97) u102 102)⟩,⟨Z2792,Z6882,Z2792,Z2792⟩⟩,⟨⟨Z510,Z3786,Z7742,Z510⟩,⟨Z1212,(R Z5412 u56 56),Z1212,Z1212⟩,⟨(R (R Z2112 u97 97) u109 109),Z6525,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R u121 Z2944 121),(R (R Z7145 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z687,(R (R Z4769 u8 8) u72 72),Z7814,Z687⟩,⟨(R u27 Z1401 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2388,(R (R Z6639 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3187,Z7253,Z3187,Z3187⟩⟩,⟨⟨Z804,(R (R (R Z4855 u8 8) u56 56) u72 72),Z804,Z804⟩,⟨Z1550,Z6134,Z1550,Z1550⟩,⟨(R u82 Z2585 82),Z6769,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3315,Z7367,Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3616,Z7664,(R Z192 u72 72)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z5159,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1848,Z6336,Z1848,Z1848⟩,⟨(R u103 Z2838 103),Z7057,(R u103 Z2838 103),(R u103 Z2838 103)⟩⟩,⟨⟨Z565,Z3835,Z7758,Z565⟩,⟨(R Z1251 u72 72),(R Z5470 u36 36),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2165 u108 108),Z6563,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2976 121),Z7162,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z718 u70 70),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z7831 u44 44) u108 108),(R Z718 u70 70)⟩,⟨(R u21 Z1455 21),(R Z5853 u56 56),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2445,Z6665,Z2445,Z2445⟩,⟨Z3208,(R (R Z7272 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z4882 u8 8) u72 72),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1586 91),Z6170,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2641,Z6819,Z2641,Z2641⟩,⟨Z3373,Z7384,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3441,Z7450,(R u65 Z19 65)⟩,⟨(R u82 Z933 82),Z5058,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨Z1635,Z6225,Z1635,Z1635⟩,⟨Z2686,Z6847,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z441 65),Z3689,(R (R Z7698 u44 44) u108 108),(R u65 Z441 65)⟩,⟨(R (R Z1145 u70 70) u85 85),(R Z5189 u56 56),(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R u103 (R u101 Z1987 101) 103),Z6474,(R u103 (R u101 Z1987 101) 103),(R u103 (R u101 Z1987 101) 103)⟩,⟨Z2902,Z7110,Z2902,Z2902⟩⟩,⟨⟨(R Z617 u108 108),Z3881,Z7782,(R Z617 u108 108)⟩,⟨(R u82 Z1350 82),(R Z5548 u36 36),(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨Z2299,(R (R Z6601 u44 44) u108 108),Z2299,Z2299⟩,⟨(R Z3076 u44 44),Z7187,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z759,(R (R Z4815 u8 8) u72 72),Z759,Z759⟩,⟨Z1509,Z5982,Z1509,Z1509⟩,⟨(R Z2486 u108 108),Z6710,(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3271,Z7301,Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3512,Z7474,(R u1 Z92 1)⟩,⟨Z985,(R Z5092 u36 36),Z985,Z985⟩,⟨Z1655,Z6269,Z1655,Z1655⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6868 u44 44) u108 108),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨Z488,Z3745,Z7727,Z488⟩,⟨Z1183,(R Z5353 u36 36),Z1183,Z1183⟩,⟨(R u103 Z2043 103),(R (R Z6508 u44 44) u108 108),(R u103 Z2043 103),(R u103 Z2043 103)⟩,⟨(R u121 Z2932 121),Z7132,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,(R (R Z4756 u8 8) u72 72),(R (R Z7802 u44 44) u108 108),Z671⟩,⟨(R u91 Z1387 91),(R Z5734 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2367,Z6619,Z2367,Z2367⟩,⟨(R (R Z3155 u109 109) u117 117),Z7238,(R (R Z3155 u109 109) u117 117),(R (R Z3155 u109 109) u117 117)⟩⟩,⟨⟨Z778,(R (R Z4838 u8 8) u72 72),Z778,Z778⟩,⟨Z1532,Z6018,Z1532,Z1532⟩,⟨(R Z2565 u18 18),Z6752,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3302,Z7351,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3570,Z7650,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨(R u82 Z1028 82),Z5131,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z1765,Z6317,Z1765,Z1765⟩,⟨(R Z2801 u117 117),Z7041,(R Z2801 u117 117),(R Z2801 u117 117)⟩⟩,⟨⟨(R u27 Z522 27),Z3811,Z7746,(R u27 Z522 27)⟩,⟨Z1229,Z5422,Z1229,Z1229⟩,⟨Z2134,Z6536,Z2134,Z2134⟩,⟨(R u57 Z2948 57),Z7149,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u6 Z691 6),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z7819 u44 44) u108 108),(R u6 Z691 6)⟩,⟨(R u91 Z1422 91),(R (R Z5783 u36 36) u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2395,(R (R Z6643 u44 44) u108 108),Z2395,Z2395⟩,⟨Z3195,Z7257,Z3195,Z3195⟩⟩,⟨⟨Z813,(R (R (R Z4860 u8 8) u36 36) u72 72),Z813,Z813⟩,⟨(R u27 Z1554 27),(R (R Z6142 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,Z6775,Z2594,Z2594⟩,⟨Z3321,Z7372,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),Z3633,(R (R Z7669 u44 44) u108 108),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z5165,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨Z1856,Z6340,Z1856,Z1856⟩,⟨(R u103 Z2849 103),(R (R Z7061 u44 44) u108 108),(R u103 Z2849 103),(R u103 Z2849 103)⟩⟩,⟨⟨Z576,Z3854,Z7765,Z576⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5491,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2188,Z6570,Z2188,Z2188⟩,⟨(R u121 Z2980 121),Z7167,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z724,(R (R Z4796 u8 8) u72 72),Z7838,Z724⟩,⟨Z1470,(R Z5869 u56 56),Z1470,Z1470⟩,⟨Z2455,Z6678,Z2455,Z2455⟩,⟨Z3219,(R (R Z7276 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4886 u8 8) u72 72),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u91 Z1596 91),Z6190,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z6826,Z2646,Z2646⟩,⟨Z3380,Z7394,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3447,Z7460,(R u65 Z26 65)⟩,⟨(R u27 Z941 27),(R Z5069 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1642,Z6233,Z1642,Z1642⟩,⟨Z2693,Z6855,Z2693,Z2693⟩⟩,⟨⟨Z455,Z3694,Z7703,Z455⟩,⟨Z1154,Z5199,Z1154,Z1154⟩,⟨(R u103 (R u101 Z1997 101) 103),Z6483,(R u103 (R u101 Z1997 101) 103),(R u103 (R u101 Z1997 101) 103)⟩,⟨Z2906,Z7115,Z2906,Z2906⟩⟩,⟨⟨Z625,Z3891,Z7786,Z625⟩,⟨(R u27 Z1363 27),(R Z5583 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2333,Z6605,Z2333,Z2333⟩,⟨Z3100,(R (R Z7195 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z764,(R (R (R Z4822 u8 8) u56 56) u72 72),Z764,Z764⟩,⟨Z1513,Z5993,Z1513,Z1513⟩,⟨(R u57 Z2497 57),Z6733,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3283,Z7333,Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3519,Z7478,(R u65 Z115 65)⟩,⟨Z1008,Z5097,Z1008,Z1008⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6280,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2758,Z6872,Z2758,Z2758⟩⟩,⟨⟨Z498,Z3756,(R (R Z7734 u44 44) u108 108),Z498⟩,⟨(R Z1197 u85 85),(R Z5369 u56 56),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u57 Z2067 57),Z6513,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2936 121),Z7136,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u6 Z676 6),(R (R Z4761 u8 8) u72 72),Z7806,(R u6 Z676 6)⟩,⟨(R u91 Z1391 91),(R Z5739 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2376 u102 102) u109 109),Z6624,(R (R Z2376 u102 102) u109 109),(R (R Z2376 u102 102) u109 109)⟩,⟨Z3173,Z7244,Z3173,Z3173⟩⟩,⟨⟨Z787,(R (R Z4843 u8 8) u72 72),Z787,Z787⟩,⟨Z1537,Z6102,Z1537,Z1537⟩,⟨(R u82 Z2574 82),(R (R Z6757 u44 44) u108 108),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3306,Z7356,Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z177,Z3577,Z7655,Z177⟩,⟨Z1032,Z5137,Z1032,Z1032⟩,⟨(R u103 Z1797 103),(R (R Z6322 u44 44) u108 108),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R Z2805 u102 102),Z7045,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u91 Z546 91),Z3817,(R (R Z7750 u44 44) u108 108),(R u91 Z546 91)⟩,⟨Z1236,(R Z5454 u36 36),Z1236,Z1236⟩,⟨Z2148,(R (R Z6542 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u57 Z2952 57),(R (R Z7153 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z701,(R (R Z4778 u8 8) u72 72),(R (R Z7823 u44 44) u108 108),Z701⟩,⟨(R u91 Z1426 91),(R Z5843 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u103 Z2417 103),(R (R Z6647 u44 44) u108 108),(R u103 Z2417 103),(R u103 Z2417 103)⟩,⟨Z3200,Z7264,Z3200,Z3200⟩⟩,⟨⟨Z822,(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),Z822,Z822⟩,⟨(R u27 Z1565 27),Z6154,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2615,Z6784,Z2615,Z2615⟩,⟨Z3337,Z7376,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R (R Z322 u5 5) u8 8) u39 39),Z3641,Z7674,(R (R (R Z322 u5 5) u8 8) u39 39)⟩,⟨(R u21 Z1099 21),Z5175,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R Z1865 u108 108),Z6457,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2888,Z7065,Z2888,Z2888⟩⟩,⟨⟨Z592,Z3861,Z7770,Z592⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5510,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2220 u108 108),(R (R Z6576 u44 44) u108 108),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7172,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z731,(R (R Z4802 u8 8) u72 72),Z7843,Z731⟩,⟨(R Z1494 u85 85),Z5886,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2464,Z6689,Z2464,Z2464⟩,⟨Z3245,Z7280,Z3245,Z3245⟩⟩,⟨⟨(R u82 Z918 82),(R (R (R Z4890 u8 8) u56 56) u72 72),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨Z1609,Z6198,Z1609,Z1609⟩,⟨Z2656,Z6833,Z2656,Z2656⟩,⟨Z3388,Z7432,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3463,Z7464,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u91 Z967 91),Z5076,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,Z6249,Z1647,Z1647⟩,⟨Z2697,Z6860,Z2697,Z2697⟩⟩,⟨⟨Z466,Z3712,(R (R Z7714 u44 44) u108 108),Z466⟩,⟨(R u21 Z1162 21),Z5282,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u103 Z2009 103),Z6495,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2910,(R (R Z7121 u44 44) u108 108),Z2910,Z2910⟩⟩,⟨⟨(R Z643 u5 5),(R (R Z4738 u8 8) u72 72),Z7792,(R Z643 u5 5)⟩,⟨(R u91 Z1378 91),(R Z5659 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2342,Z6610,Z2342,Z2342⟩,⟨(R u57 Z3106 57),Z7200,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z770,(R (R Z4826 u8 8) u72 72),Z770,Z770⟩,⟨Z1521,(R (R Z6001 u44 44) u108 108),Z1521,Z1521⟩,⟨(R (R Z2537 u97 97) u117 117),Z6739,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨(R Z3289 u56 56),Z7339,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3545,(R (R Z7636 u44 44) u108 108),(R u65 Z125 65)⟩,⟨(R u82 Z1016 82),Z5101,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R (R Z1735 u2 2) u36 36) u38 38),Z6301,(R (R (R Z1735 u2 2) u36 36) u38 38),(R (R (R Z1735 u2 2) u36 36) u38 38)⟩,⟨(R (R Z2777 u38 38) u56 56),Z6878,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨Z506,Z3776,Z7738,Z506⟩,⟨Z1201,(R Z5379 u36 36),Z1201,Z1201⟩,⟨(R u57 Z2080 57),Z6520,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2940 121),Z7140,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u6 Z682 6),(R (R Z4765 u8 8) u72 72),Z7810,(R u6 Z682 6)⟩,⟨(R u27 Z1396 27),(R Z5771 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R (R Z2380 u102 102) u109 109),(R (R Z6634 u44 44) u108 108),(R (R Z2380 u102 102) u109 109),(R (R Z2380 u102 102) u109 109)⟩,⟨Z3179,Z7249,Z3179,Z3179⟩⟩,⟨⟨(R Z799 u8 8),(R (R Z4848 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1546,Z6124,Z1546,Z1546⟩,⟨Z2581,Z6761,Z2581,Z2581⟩,⟨Z3310,Z7360,Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3602,(R (R Z7660 u44 44) u108 108),(R Z188 u72 72)⟩,⟨Z1040,(R Z5151 u36 36),Z1040,Z1040⟩,⟨Z1811,Z6329,Z1811,Z1811⟩,⟨Z2824,Z7049,Z2824,Z2824⟩⟩,⟨⟨(R u91 Z555 91),Z3823,Z7754,(R u91 Z555 91)⟩,⟨Z1245,(R Z5466 u36 36),Z1245,Z1245⟩,⟨Z2161,Z6558,Z2161,Z2161⟩,⟨(R u57 Z2956 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z709,(R (R Z4783 u8 8) u72 72),(R (R Z7827 u44 44) u108 108),Z709⟩,⟨(R u91 Z1430 91),(R Z5849 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2438,Z6654,Z2438,Z2438⟩,⟨Z3204,Z7268,Z3204,Z3204⟩⟩,⟨⟨(R Z827 u72 72),(R (R Z4869 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u27 Z1572 27),Z6160,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩,⟨Z3352,(R (R Z7380 u44 44) u108 108),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u103 Z345 103),Z3649,Z7680,(R u103 Z345 103)⟩,⟨(R u6 Z1109 6),(R Z5179 u56 56),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R Z1869 u108 108),Z6463,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2894,Z7074,Z2894,Z2894⟩⟩,⟨⟨Z603,Z3866,Z7774,Z603⟩,⟨Z1307,Z5529,Z1307,Z1307⟩,⟨(R u37 Z2281 37),Z6584,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7178,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z747,(R (R Z4807 u8 8) u72 72),Z747,Z747⟩,⟨Z1500,Z5923,Z1500,Z1500⟩,⟨Z2475,Z6694,Z2475,Z2475⟩,⟨Z3260,Z7287,Z3260,Z3260⟩⟩,⟨⟨(R u82 Z924 82),(R (R Z4895 u8 8) u72 72),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1622,(R (R Z6205 u44 44) u108 108),Z1622,Z1622⟩,⟨Z2677,Z6837,Z2677,Z2677⟩,⟨Z3407,Z7440,Z3407,Z3407⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39145 ok39145)
