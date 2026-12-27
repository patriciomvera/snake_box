import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s36717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 8560081961807954444302) (lf 57349)) (node (lf 1581215) (lf 783720902490964012) (lf 8191246178216592326704) (lf 1581215)) (node (lf 106115557187765) (lf 9371783744745506291740) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202699612375) (lf 1135043453861691492) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 22541666164743) (lf 3309881) (lf 129752305074196) (lf 22541666164743)) (node (lf 1384489) (lf 131954483134528) (lf 8191345269503022563398) (lf 1384489)) (node (lf 1459212463387459588) (lf 1008916278297755678) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 66527500754985) (lf 1114120) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 46731190509587) (lf 3195245) (lf 107762474844186) (lf 46731190509587)) (node (lf 61026049777679) (lf 139654084452478) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040730831) (lf 1080990365681238056) (lf 16040730831) (lf 16040730831)) (node (lf 132507192107241) (lf 7305577262904345001996) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 120409073868947) (lf 878297595318222876) (lf 8781650068370359042084) (lf 120409073868947)) (node (lf 1515671) (lf 9150620972045170425880) (lf 1515671) (lf 1515671)) (node (lf 122060220711062) (lf 1135039059573309492) (lf 122060220711062) (lf 122060220711062)) (node (lf 16846250171) (lf 8560226075896518934540) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1335431) (lf 3227925) (lf 108861181181966) (lf 1335431)) (node (lf 11208532131) (lf 1116987274916986924) (lf 8781650074967428808752) (lf 11208532131)) (node (lf 139100905971869) (lf 954848889621086236) (lf 139100905971869) (lf 139100905971869)) (node (lf 123710025212113) (lf 6051171642093026263048) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 122891) (lf 3227973) (lf 8707745989688981749780) (lf 122891)) (node (lf 89464347826477860678582280) (lf 136352865214584) (lf 129757136912476) (lf 89464347826477860678582280)) (node (lf 127007083520135) (lf 6862963506918730334248) (lf 127007083520135) (lf 127007083520135)) (node (lf 1117020816129196200) (lf 8707709954294892953608) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 117110136348821) (lf 3539315) (lf 8191345245313766752282) (lf 117110136348821)) (node (lf 35737416622125) (lf 8264843990133075312664) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101206729) (lf 9298023798844391161900) (lf 15101206729) (lf 15101206729)) (node (lf 1007699) (lf 6936714439023520940044) (lf 1007699) (lf 1007699))) (node (node (lf 51131384569869) (lf 1035913685531148316) (lf 127555966140476) (lf 51131384569869)) (node (lf 94300641436780481642561560) (lf 6641584557038233780252) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 16846151899) (lf 9150620990736868098106) (lf 16846151899) (lf 16846151899)) (node (lf 139104127525053) (lf 81373390077966) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 8560289127390813863950) (lf 4630618117)) (node (lf 88255274414894044227608580) (lf 1135002772938129454) (lf 8707863105269526151228) (lf 88255274414894044227608580)) (node (lf 12953575611) (lf 1134992876326649884) (lf 12953575611) (lf 12953575611)) (node (lf 59930430971973) (lf 7305577260705321746440) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9961593097067773902854) (lf 3342673) (lf 8707854076080038838292) (lf 9961593097067773902854)) (node (lf 8560118009301034123400) (lf 123158389358688) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560226109437932765320) (lf 9150395800859894513704) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639378441399517284) (lf 8781587002582412951560) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 14429659287) (lf 3309953) (lf 7674638258362913259556) (lf 14429659287)) (node (lf 12953460909) (lf 8264898033328603856920) (lf 12953460909) (lf 12953460909)) (node (lf 51132995625029) (lf 7822257252446690033710) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566517) (lf 122055186694156) (lf 8389566517) (lf 8389566517))) (node (node (lf 12684861581) (lf 954870333990141982) (lf 130855172161606) (lf 12684861581)) (node (lf 105016045559963) (lf 9150359765465805717532) (lf 105016045559963) (lf 105016045559963)) (node (lf 123709890978005) (lf 1135039060378615872) (lf 123709890978005) (lf 123709890978005)) (node (lf 140203773386943) (lf 7305604285601620901902) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 2617319431) (lf 3211569) (lf 7231862348601457147924) (lf 2617319431)) (node (lf 2751782919) (lf 109964250529850) (lf 8707854102468317904964) (lf 2751782919)) (node (lf 11806208975238779568176) (lf 1080958479172468766) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13208364209916567142438) (lf 8191047997842755108872) (lf 13208364209916567142438) (lf 13208364209916567142438))) (node (node (lf 1712305) (lf 3514795) (lf 120956614574106) (lf 1712305)) (node (lf 130304007577741) (lf 136348770959460) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794187) (lf 1008916278968844328) (lf 1794187) (lf 1794187)) (node (lf 13503516619794991923246) (lf 78074720927756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10268893321) (lf 1035935126880305176) (lf 8707745998485074772004) (lf 10268893321)) (node (lf 103916265447573) (lf 8264979098121896673304) (lf 103916265447573) (lf 103916265447573)) (node (lf 990909030104334484) (lf 8486340042399976734772) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16712106168) (lf 8707709956493916209164) (lf 16712106168) (lf 16712106168))) (node (node (lf 10551960982613777367054) (lf 837761898996252712) (lf 127558247841886) (lf 10551960982613777367054)) (node (lf 68723570860085) (lf 7896017197248293535772) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 1080987070233313366) (lf 69825498701911) (lf 69825498701911)) (node (lf 1729451534465302624) (lf 96766553096206) (lf 1729451534465302624) (lf 1729451534465302624))))) (node (node (node (node (lf 155655) (lf 3244301) (lf 7305757407988951777294) (lf 155655)) (node (lf 1581213) (lf 837764098019508268) (lf 8117504237917893689392) (lf 1581213)) (node (lf 103916399665309) (lf 864776897073512476) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202699579551) (lf 1144050660901109880) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1188972292462395396) (lf 3506491) (lf 8117360107336654782484) (lf 1188972292462395396)) (node (lf 57727112241161) (lf 1135014321366990912) (lf 8781650087062056714310) (lf 57727112241161)) (node (lf 116561655931074) (lf 9298122870339612098590) (lf 116561655931074) (lf 116561655931074)) (node (lf 136905372803303) (lf 129751499767816) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 29138736029701) (lf 3342701) (lf 8781541976481743814682) (lf 29138736029701)) (node (lf 131404458762415) (lf 1144050657881211000) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040845519) (lf 9372080988917983051816) (lf 16040845519) (lf 16040845519)) (node (lf 132507192074417) (lf 8559955859918876213260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 108863462883376) (lf 8043618171440365453450)) (node (lf 104465954029718) (lf 6420178592157042720796) (lf 104465954029718) (lf 104465954029718)) (node (lf 6241869907) (lf 1080969476167958586) (lf 6241869907) (lf 6241869907)) (node (lf 8389615725) (lf 122055186694156) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 1597579) (lf 3424537) (lf 8781541969884674048014) (lf 1597579)) (node (lf 1351717) (lf 837765197531136046) (lf 8117450201319434911804) (lf 1351717)) (node (lf 9298023808194401632412) (lf 963856088875843612) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 123709958095056) (lf 7231763262812585050120) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1269899) (lf 3162439) (lf 114359142055956) (lf 1269899)) (node (lf 128104447402121) (lf 116557561495636) (lf 130856782774366) (lf 128104447402121)) (node (lf 8486430125394151096454) (lf 1080958479843557416) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742819) (lf 107761266884616) (lf 7315742819) (lf 7315742819))) (node (node (lf 7822230218758660702340) (lf 3449251) (lf 103365099356196) (lf 7822230218758660702340)) (node (lf 1369129474381430828) (lf 9297861658262689251352) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167571) (lf 9150593961442522431532) (lf 5839167571) (lf 5839167571)) (node (lf 2007267) (lf 90169349013516) (lf 2007267) (lf 2007267))) (node (node (lf 10537361557) (lf 1116999920441557020) (lf 114362363281476) (lf 10537361557)) (node (lf 16711622837) (lf 8264898035527627112476) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1008916280579457088) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1139548160517701820) (lf 7305577264003856629774) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 10000343173) (lf 3195173) (lf 84672327663636) (lf 10000343173)) (node (lf 99517413531813) (lf 109964250480692) (lf 8560181070686570725444) (lf 99517413531813)) (node (lf 12819325103) (lf 1135039057962696732) (lf 12819325103) (lf 12819325103)) (node (lf 64328745918533) (lf 8191020976244990836744) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 7600842271574514024582) (lf 3408215) (lf 90170288537626) (lf 7600842271574514024582)) (node (lf 26941055082509) (lf 131956428505155) (lf 26941055082509) (lf 26941055082509)) (node (lf 745551) (lf 8264979106917989695528) (lf 745551) (lf 745551)) (node (lf 139104396091627) (lf 129751499767816) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 8707655926492527198244) (lf 14429708439)) (node (lf 132504104607913) (lf 1080959578281459736) (lf 132504104607913) (lf 132504104607913)) (node (lf 64327135043605) (lf 1080969475362652206) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980582645) (lf 7231916387398939181068) (lf 16980582645) (lf 16980582645))) (node (node (lf 121506572181645) (lf 131951999672350) (lf 127557308317776) (lf 121506572181645)) (node (lf 104466222637210) (lf 900815593455075356) (lf 104466222637210) (lf 104466222637210)) (node (lf 121510733455517) (lf 1144037464077221984) (lf 121510733455517) (lf 121510733455517)) (node (lf 140203706269886) (lf 8781343811501069385742) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 4764852231) (lf 3375413) (lf 8117306064141126238228) (lf 4764852231)) (node (lf 3154436103) (lf 1116994971498381370) (lf 8781650085962545086532) (lf 3154436103)) (node (lf 12953559225) (lf 6862999530218191224862) (lf 12953559225) (lf 12953559225)) (node (lf 131407277777063) (lf 6936714436824497684488) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1812127763) (lf 3539301) (lf 7305703371390492999706) (lf 1812127763)) (node (lf 130304812884109) (lf 139647305891940) (lf 130304812884109) (lf 130304812884109)) (node (lf 5436465223) (lf 1117002670025932840) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 78074720927756) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12416393353) (lf 1116999920173121560) (lf 8781541981979301953572) (lf 12416393353)) (node (lf 134702859460773) (lf 9297996766251510611992) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653250196) (lf 7822284277342989189172) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8523849851) (lf 8117450174931155845132) (lf 8523849851) (lf 8523849851))) (node (node (lf 14966579355) (lf 109962438205480) (lf 7231970450385677025328) (lf 14966579355)) (node (lf 35738221977645) (lf 1080962877084827676) (lf 35738221977645) (lf 35738221977645)) (node (lf 69825364451359) (lf 1117015860944076896) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162371) (lf 114358739402766) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162383) (lf 8781496933888400261134) (lf 77978150488493595035746308)) (node (lf 1843353) (lf 109962706640940) (lf 122057602613296) (lf 1843353)) (node (lf 106115557138605) (lf 9371810766343270563868) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918371161129118) (lf 76974940848136) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 13490004103) (lf 3326269) (lf 7231970434992514236436) (lf 13490004103)) (node (lf 31338833158153) (lf 117661167542358) (lf 8191345275000580702288) (lf 31338833158153)) (node (lf 116561454579844) (lf 9298167906335885885470) (lf 116561454579844) (lf 116561454579844)) (node (lf 136904835915945) (lf 8117360100739585015816) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 8560226083593100328986) (lf 83418980840614172431630340)) (node (lf 855780697969049742) (lf 6198808653873847435288) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1712209) (lf 8264952087519248678956) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 7305604284502109274124) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 33537051025429) (lf 109964250284060) (lf 122057602613296) (lf 33537051025429)) (node (lf 3825639449) (lf 8264852999531353325596) (lf 3825639449) (lf 3825639449)) (node (lf 6376087579) (lf 8486457139288823463994) (lf 6376087579) (lf 6376087579)) (node (lf 68726792364093) (lf 8191345237617185357836) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 7158066364012550996100) (lf 3162395) (lf 122055320911886) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 109962840858670) (lf 8781541995173441486908) (lf 29140078370853)) (node (lf 4362592315) (lf 8486511165991677591580) (lf 4362592315) (lf 4362592315)) (node (lf 6913024035) (lf 8559928836122088685576) (lf 6913024035) (lf 6913024035))) (node (node (lf 1206988891270258698) (lf 3195211) (lf 8707800032884510294036) (lf 1206988891270258698)) (node (lf 101716168319113) (lf 1135023667417153620) (lf 8560289170271767347292) (lf 101716168319113)) (node (lf 128106595147973) (lf 8264925063722461151272) (lf 128106595147973) (lf 128106595147973)) (node (lf 13355992209000642732130) (lf 8707745983091911983112) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 2080579607) (lf 3187075) (lf 1343524) (lf 2080579607)) (node (lf 132503030849709) (lf 6862900447727854010392) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 1144046258291195948) (lf 14430150867) (lf 14430150867)) (node (lf 1859795) (lf 8781388846397831544844) (lf 1859795) (lf 1859795))) (node (node (lf 86322065875085) (lf 1144021518205829148) (lf 127556503011396) (lf 86322065875085)) (node (lf 16711622825) (lf 9150341751067296202780) (lf 16711622825) (lf 16711622825)) (node (lf 53332555767837) (lf 1144024269400817728) (lf 53332555767837) (lf 53332555767837)) (node (lf 8523833439) (lf 8559955861018387841038) (lf 8523833439) (lf 8523833439)))) (node (node (node (lf 11074117765) (lf 3457321) (lf 7674539170375017906196) (lf 11074117765)) (node (lf 810742502202319010) (lf 98965375451188) (lf 8560226106682844512324) (lf 810742502202319010)) (node (lf 17114325167) (lf 9372080982320913285148) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280612) (lf 6051225685288554807304) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1450127) (lf 3539287) (lf 90170288537626) (lf 1450127)) (node (lf 59926672416781) (lf 1135030259721961483) (lf 59926672416781) (lf 59926672416781)) (node (lf 12175328519692063621130) (lf 9150422822457658785832) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 131957302050988) (lf 8707854069482969071624) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 13745439023113) (lf 878300893584719896) (lf 103365099356196) (lf 13745439023113)) (node (lf 1482805) (lf 7896017195049270280216) (lf 1482805) (lf 1482805)) (node (lf 121510330785989) (lf 1035923578652753966) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980549813) (lf 8117360102938608271372) (lf 16980549813) (lf 16980549813))) (node (node (lf 1302559) (lf 1134993976845107230) (lf 1818718) (lf 1302559)) (node (lf 137451705688218) (lf 8486285986010308657180) (lf 137451705688218) (lf 137451705688218)) (node (lf 139103322218653) (lf 131956832010342) (lf 139103322218653) (lf 139103322218653)) (node (lf 8523849793) (lf 7231862345302922264590) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11208302727) (lf 3506485) (lf 103364025614356) (lf 11208302727)) (node (lf 11745435815) (lf 109964250579008) (lf 8117504250012521594950) (lf 11745435815)) (node (lf 565315) (lf 9150395795362336374814) (lf 565315) (lf 565315)) (node (lf 1071984270166999238) (lf 8117306057544056471560) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 10403094675) (lf 3457383) (lf 8560081968405024210970) (lf 10403094675)) (node (lf 1062952877965025420) (lf 1117019164512288870) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 6375989319) (lf 8486511172588747358248) (lf 6375989319) (lf 6375989319)) (node (lf 131407411994799) (lf 8707502790911056789516) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 32437673631771) (lf 711654512359882780) (lf 8781587017975575740452) (lf 32437673631771)) (node (lf 1098981675520925860) (lf 1008889886126374936) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1540282755446259734) (lf 1008916279774150708) (lf 1540282755446259734) (lf 1540282755446259734)) (node (lf 8255266875) (lf 7674737324360576057356) (lf 8255266875) (lf 8255266875))) (node (node (lf 14966579343) (lf 92368305684520) (lf 7674728336952530599984) (lf 14966579343)) (node (lf 68723839311917) (lf 7084387479601361141788) (lf 68723839311917) (lf 68723839311917)) (node (lf 105785658228184424395685918) (lf 1135039062526099552) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3318163) (lf 127552879132686) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 8191237152325639897102) (lf 1335429)) (node (lf 1335331) (lf 94567328940076) (lf 8191345257408394657840) (lf 1335331)) (node (lf 139101174472877) (lf 131954818383900) (lf 139101174472877) (lf 139101174472877)) (node (lf 53332690051153) (lf 7674476113383164837896) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 13490266249) (lf 3506497) (lf 7305793440084505690132) (lf 13490266249)) (node (lf 57727649128457) (lf 126457260564582) (lf 8781650092559614853200) (lf 57727649128457)) (node (lf 12027736546106338197510) (lf 9150620975343705309214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789159081) (lf 7231970428395444469768) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 117108525670547) (lf 3391859) (lf 122056126218266) (lf 117108525670547)) (node (lf 8781505959783715618958) (lf 7084252369413516525592) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 184724396580942) (lf 1080966176693501996) (lf 184724396580942) (lf 184724396580942)) (node (lf 1085498367650955440) (lf 8191048000041778364428) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 51131384569883) (lf 1008892087766876188) (lf 107764756545596) (lf 51131384569883)) (node (lf 8120705081) (lf 9297870667660967264284) (lf 8120705081) (lf 8120705081)) (node (lf 14832853203) (lf 9298167921729048674362) (lf 14832853203) (lf 14832853203)) (node (lf 139105067049149) (lf 8781650055176219508748) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 2483101701) (lf 3440925) (lf 8191345238716696985614) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 1035935128356700206) (lf 127555966140476) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 9371954881531346681884) (lf 4228341807) (lf 4228341807)) (node (lf 1053968771877191842) (lf 81372987424776) (lf 1053968771877191842) (lf 1053968771877191842))) (node (node (lf 95118293049477) (lf 3211601) (lf 127553281785876) (lf 95118293049477)) (node (lf 128105521160329) (lf 1117010368419266646) (lf 8781695136252470034526) (lf 128105521160329)) (node (lf 128107132035269) (lf 900818892795314216) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040943843) (lf 8781541966586139164680) (lf 16040943843) (lf 16040943843))) (node (node (lf 5838659603) (lf 3539325) (lf 129753378816036) (lf 5838659603)) (node (lf 16174686383) (lf 9150296712871999160344) (lf 16174686383) (lf 16174686383)) (node (lf 14430134419) (lf 6862999539014284247086) (lf 14430134419) (lf 14430134419)) (node (lf 8121131093) (lf 108861046964236) (lf 8121131093) (lf 8121131093))) (node (node (lf 121508719730843) (lf 837756401438113822) (lf 1622086) (lf 121508719730843)) (node (lf 34638710399003) (lf 7084324429206577840156) (lf 34638710399003) (lf 34638710399003)) (node (lf 12839366271999406669852) (lf 9298167925027583557696) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 69826438225983) (lf 84671925010446) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 8781343814799604269076) (lf 13221798021)) (node (lf 810742502202318980) (lf 1116999922052169780) (lf 129755526299716) (lf 810742502202318980)) (node (lf 35738356260913) (lf 8486258965512056012830) (lf 35738356260913) (lf 35738356260913)) (node (lf 57731273252903) (lf 7305604282303086018568) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1450125) (lf 3342685) (lf 107762474844186) (lf 1450125)) (node (lf 11068532865974057410596) (lf 1144037463741677664) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1695883) (lf 1080969474959999016) (lf 1695883) (lf 1695883)) (node (lf 1957999) (lf 8781650052977196253192) (lf 1957999) (lf 1957999))) (node (node (lf 10330428896601853558792) (lf 954870333587488792) (lf 7674728330355460833316) (lf 10330428896601853558792)) (node (lf 11363716799950966136852) (lf 9150395792063801491480) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510330671253) (lf 7084387492795500675124) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988130267192) (lf 7305757406889440149516) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 52228882882575) (lf 774711504212951080) (lf 122060555403356) (lf 52228882882575)) (node (lf 35738222026781) (lf 6862999529118679597084) (lf 35738222026781) (lf 35738222026781)) (node (lf 1135030266232520860) (lf 139654084493438) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8389599329) (lf 8117306060842591354894) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 13355835527) (lf 3424567) (lf 1212436) (lf 13355835527)) (node (lf 11745419399) (lf 1008913531800387648) (lf 122059079008326) (lf 11745419399)) (node (lf 1728707) (lf 8486340030305348829214) (lf 1728707) (lf 1728707)) (node (lf 1071983720075411622) (lf 103363220307976) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 945840594210685075) (lf 3309929) (lf 8117414153830718210074) (lf 945840594210685075)) (node (lf 26941189316623) (lf 136355549569144) (lf 26941189316623) (lf 26941189316623)) (node (lf 6375989263) (lf 9371954888128416448552) (lf 6375989263) (lf 6375989263)) (node (lf 8855513644349823500462) (lf 81373255860236) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 85232590957988797898440714) (lf 878296495806578716) (lf 129753378816036) (lf 85232590957988797898440714)) (node (lf 319511) (lf 9298167903037351002136) (lf 319511) (lf 319511)) (node (lf 122609976533143) (lf 1080987067951611956) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980598971) (lf 8781541968785162420236) (lf 16980598971) (lf 16980598971))) (node (node (lf 12953313437) (lf 1116999921246863400) (lf 8560172052492199690288) (lf 12953313437)) (node (lf 68723570810909) (lf 8486340029205837201436) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202833862871) (lf 9372081019704308629600) (lf 140202833862871) (lf 140202833862871)) (node (lf 3383707) (lf 7305703364793423233038) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 8707655914397899292686) (lf 155653)) (node (lf 1843359) (lf 878297596391964716) (lf 8560181059691454447664) (lf 1843359)) (node (lf 106115557187757) (lf 900825489059872796) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 1144050653250650212) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 22541666164741) (lf 3359035) (lf 130851816718356) (lf 22541666164741)) (node (lf 26940786663461) (lf 1116998270033264704) (lf 8560280150977884684358) (lf 26940786663461)) (node (lf 1459221259480481796) (lf 8265096195010743402526) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738601) (lf 120955406614536) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 15944596496389) (lf 3244397) (lf 8707745992987516633114) (lf 15944596496389)) (node (lf 61027123585039) (lf 1135043454868357240) (lf 61027123585039) (lf 61027123585039)) (node (lf 14966972615) (lf 1117024660258488360) (lf 14966972615) (lf 14966972615)) (node (lf 132507192107217) (lf 7674512144379207122956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6862900449933387776138) (lf 810733704162213916) (lf 8781713118765142343716) (lf 6862900449933387776138)) (node (lf 1564839) (lf 9298194924635115274264) (lf 1564839) (lf 1564839)) (node (lf 999917328870719638) (lf 1144046258828066868) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 8707800028486463782924) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1597575) (lf 3277077) (lf 8117459183229922230286) (lf 1597575)) (node (lf 15235063971) (lf 1116999921515298860) (lf 8781695110963702595632) (lf 15235063971)) (node (lf 139100905906333) (lf 9150539909450900865052) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101321437) (lf 78074452492296) (lf 15101321437) (lf 15101321437))) (node (node (lf 221195) (lf 3260741) (lf 108861583835156) (lf 221195)) (node (lf 92919941079177) (lf 138551888470140) (lf 130856648556636) (lf 92919941079177)) (node (lf 127008023044231) (lf 7084324435803647606824) (lf 127008023044231) (lf 127008023044231)) (node (lf 1117024664621220008) (lf 8781496930589865377800) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 6641530511650192507012) (lf 3252619) (lf 8560280126788628873242) (lf 6641530511650192507012)) (node (lf 35737416622121) (lf 702645111464624152) (lf 35737416622121) (lf 35737416622121)) (node (lf 16174948553) (lf 9371810775139363586092) (lf 16174948553) (lf 16174948553)) (node (lf 811091) (lf 7231862344203410636812) (lf 811091) (lf 811091))) (node (node (lf 10478164998020038606868) (lf 1035935127148740636) (lf 129754989428796) (lf 10478164998020038606868)) (node (lf 12953526453) (lf 7084306414808068325404) (lf 12953526453) (lf 12953526453)) (node (lf 14967070875) (lf 1135039059975962682) (lf 14967070875) (lf 14967070875)) (node (lf 1139548161054703836) (lf 6493920524759159963662) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 2483200005) (lf 3490079) (lf 8781650056275731136526) (lf 2483200005)) (node (lf 95119098552483) (lf 1135014320159031342) (lf 8781695117560772362300) (lf 95119098552483)) (node (lf 12953575599) (lf 9150620974244193681436) (lf 12953575599) (lf 12953575599)) (node (lf 59930430971941) (lf 7674512142180183867400) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 9961593105863866925062) (lf 3391829) (lf 8781641052375011262484) (lf 9961593105863866925062)) (node (lf 8560118009301034107016) (lf 1035951072684589152) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1044949476249747592) (lf 9297969753449839362088) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1639370194860933164) (lf 120955406614536) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10671546515) (lf 3342721) (lf 96768029491236) (lf 10671546515)) (node (lf 132504104607917) (lf 8486258962213521129496) (lf 132504104607917) (lf 132504104607917)) (node (lf 46734814781461) (lf 837765194913890350) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852564565) (lf 127552744914956) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345229) (lf 1008893187278503966) (lf 1704016) (lf 14832345229)) (node (lf 138001528627387) (lf 9297933718055750565916) (lf 138001528627387) (lf 138001528627387)) (node (lf 139103322218715) (lf 1144046259633373248) (lf 139103322218715) (lf 139103322218715)) (node (lf 140204511707358) (lf 8117261024846317568014) (lf 140204511707358) (lf 140204511707358)))) (node (node (node (lf 4764803079) (lf 3260721) (lf 7305649324896429572116) (lf 4764803079)) (node (lf 6912548903) (lf 1008913531397734458) (lf 8781641078763290329156) (lf 6912548903)) (node (lf 12953575613) (lf 7895990176750040891422) (lf 12953575613) (lf 12953575613)) (node (lf 131407277777123) (lf 8559982879317617229832) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 936845489046913160) (lf 3375461) (lf 127553684439066) (lf 936845489046913160)) (node (lf 103915460010125) (lf 136352529055844) (lf 103915460010125) (lf 103915460010125)) (node (lf 1925259) (lf 109962437885992) (lf 1925259) (lf 1925259)) (node (lf 13503584176538449985582) (lf 7231763265011608305676) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10268876937) (lf 131951597019160) (lf 8781532974780047196196) (lf 10268876937)) (node (lf 101716973625493) (lf 837753100285984792) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269653364884) (lf 1080966177230372916) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905574121656) (lf 7305793435686459179020) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10671579287) (lf 878304193193394216) (lf 129757271130206) (lf 10671579287)) (node (lf 33539064438813) (lf 8264952078723155656732) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690001951) (lf 9298167937122211463254) (lf 53332690001951) (lf 53332690001951)) (node (lf 1729451534465302592) (lf 103363622961166) (lf 1729451534465302592) (lf 1729451534465302592))))) (node (node (node (node (lf 286727) (lf 3260685) (lf 103363622961166) (lf 286727)) (node (lf 1843357) (lf 878304193461829676) (lf 8191291214212866113584) (lf 1843357)) (node (lf 139100906021045) (lf 1080969474154692636) (lf 139100906021045) (lf 139100906021045)) (node (lf 9371954918371161194702) (lf 1144052859924365436) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1188972293469052934) (lf 3522875) (lf 8560081965106489327636) (lf 1188972293469052934)) (node (lf 31339370061861) (lf 1144019867797536832) (lf 120960238452816) (lf 31339370061861)) (node (lf 954873085387358340) (lf 8486511167091189219358) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789404873) (lf 130851011411976) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 46732801155093) (lf 3162479) (lf 114359544709146) (lf 46732801155093)) (node (lf 131403519221903) (lf 1144052853146370172) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966972559) (lf 8264925065921484406828) (lf 14966972559) (lf 14966972559)) (node (lf 132507057856721) (lf 84671790792716) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 8043618172539877081226) (lf 864776899690758172) (lf 114361021104176) (lf 8043618172539877081226)) (node (lf 1515577) (lf 6641539521041959993372) (lf 1515577) (lf 1515577)) (node (lf 8255152219) (lf 131954818629690) (lf 8255152219) (lf 8255152219)) (node (lf 8389501021) (lf 127552744914956) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1335443) (lf 3473689) (lf 114358739402766) (lf 1335443)) (node (lf 24741763391523) (lf 878304193596047406) (lf 8560172059089269456956) (lf 24741763391523)) (node (lf 9298010295745849426076) (lf 9298122869240100470812) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040483) (lf 78074452492296) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3211591) (lf 8117504222524730900500) (lf 1155085)) (node (lf 101716705222821) (lf 131955624009812) (lf 129757942218856) (lf 101716705222821)) (node (lf 8486466154191170060422) (lf 9297933724652820332584) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8255283307) (lf 8117450172732132589576) (lf 8255283307) (lf 8255283307))) (node (node (lf 7822230220957683957892) (lf 3473785) (lf 107763145932836) (lf 7822230220957683957892)) (node (lf 1369129474381430824) (lf 6198817661073102192664) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 5704933395) (lf 9298167914032467279916) (lf 5704933395) (lf 5704933395)) (node (lf 2007251) (lf 8117306059743079727116) (lf 2007251) (lf 2007251))) (node (node (lf 10537361549) (lf 1134992877333479452) (lf 1605700) (lf 10537361549)) (node (lf 12953526441) (lf 756690506016423964) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 131954818678848) (lf 1810525) (lf 1810525)) (node (lf 9335178535360133824700) (lf 81373390077966) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 11074084997) (lf 3309861) (lf 6493947549655459119124) (lf 11074084997)) (node (lf 95119098552453) (lf 954870335466537012) (lf 114362363281476) (lf 95119098552453)) (node (lf 12819325087) (lf 1144046257217454108) (lf 12819325087) (lf 12819325087)) (node (lf 59930162274341) (lf 8559955857719852957704) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1171597) (lf 3424599) (lf 6493992588950267789338) (lf 1171597)) (node (lf 59926672416805) (lf 131956429316192) (lf 59926672416805) (lf 59926672416805)) (node (lf 876623) (lf 837761896379007016) (lf 876623) (lf 876623)) (node (lf 139104127639725) (lf 130851011411976) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14429642887) (lf 711652313336627224) (lf 8781442902787499622436) (lf 14429642887)) (node (lf 16174686377) (lf 9297942723055982067736) (lf 16174686377) (lf 16174686377)) (node (lf 12544200348022960848916) (lf 1144024268192858158) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712114389) (lf 7305703363693911605260) (lf 16712114389) (lf 16712114389))) (node (node (lf 121508719730837) (lf 131954482855966) (lf 129756331606096) (lf 121508719730837)) (node (lf 137451705696443) (lf 7822203199355556839452) (lf 137451705696443) (lf 137451705696443)) (node (lf 139103053766813) (lf 126457259802724) (lf 139103053766813) (lf 139103053766813)) (node (lf 1148555359906676926) (lf 90169483231246) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 4764917767) (lf 3391797) (lf 8707601874500905631764) (lf 4764917767)) (node (lf 6912598055) (lf 1116999922454822970) (lf 8781695121958818873412) (lf 6912598055)) (node (lf 12953559217) (lf 8264952079822667284510) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526599) (lf 7231862342004387381256) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5570256915) (lf 3359079) (lf 7674638252865355120666) (lf 5570256915)) (node (lf 846773498580074636) (lf 139651063988324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6376005711) (lf 1135017068535447592) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058031) (lf 8117206980551277395980) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 828746454143238280) (lf 1134990678310223896) (lf 114360215797796) (lf 828746454143238280)) (node (lf 134702859460757) (lf 7822284261949826400280) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 8265006135112823734324) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8191237151226128269324) (lf 8389615707) (lf 8389615707))) (node (node (lf 10671546511) (lf 109964250382376) (lf 103365904662576) (lf 10671546511)) (node (lf 35738221977629) (lf 9150395794262824747036) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825364418591) (lf 1135030259721994336) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195139) (lf 1163278) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3211535) (lf 7305793436785970806798) (lf 1106053)) (node (lf 15101075609) (lf 109964250415148) (lf 127555160834096) (lf 15101075609)) (node (lf 106115557138589) (lf 954873082634993692) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371954918370892693662) (lf 6493884492663606050824) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 13490004101) (lf 3350935) (lf 7305757411287486660628) (lf 13490004101)) (node (lf 57727112224777) (lf 123158725681248) (lf 8560280156475442823248) (lf 57727112224777)) (node (lf 1630279) (lf 9371954882630858309662) (lf 1630279) (lf 1630279)) (node (lf 128108608430249) (lf 8191147077034557440008) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 83418980840616371454885892) (lf 3342703) (lf 8707800036183045177370) (lf 83418980840616371454885892)) (node (lf 1071961176731410598) (lf 6420169582758764707864) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 184724396580942) (lf 1080962878158569516) (lf 184724396580942) (lf 184724396580942)) (node (lf 1085498367919587504) (lf 7674539165976971395084) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 51129237069845) (lf 954848892238331932) (lf 127555160834096) (lf 51129237069845)) (node (lf 8120639541) (lf 711654509742637084) (lf 8120639541) (lf 8120639541)) (node (lf 6107586587) (lf 8265105217603160948794) (lf 6107586587) (lf 6107586587)) (node (lf 114852565098911132447113276) (lf 8560280119092047478796) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1089541) (lf 3195163) (lf 127552879132686) (lf 1089541)) (node (lf 55528357437477) (lf 109964250431534) (lf 114361826410556) (lf 55528357437477)) (node (lf 4362592303) (lf 1080987066340999196) (lf 4362592303) (lf 4362592303)) (node (lf 15772475619) (lf 8707502788712033533960) (lf 15772475619) (lf 15772475619))) (node (node (lf 9887652997285959254020) (lf 3260747) (lf 8781587009179482718228) (lf 9887652997285959254020)) (node (lf 128105521160357) (lf 1144030866671910996) (lf 8781650099156684619868) (lf 128105521160357)) (node (lf 110514274869385) (lf 9150368779262130241576) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 8781532959386884407304) (lf 16040960235) (lf 16040960235))) (node (node (lf 1677910023) (lf 3219847) (lf 120957285662756) (lf 1677910023)) (node (lf 132503030849705) (lf 8264852997332330070040) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698586323) (lf 9298276000423524368428) (lf 14698586323) (lf 14698586323)) (node (lf 137455329886418) (lf 96766418878476) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 103914386186389) (lf 756691608145297438) (lf 129755526299716) (lf 103914386186389)) (node (lf 16711622809) (lf 9297915703657241051164) (lf 16711622809) (lf 16711622809)) (node (lf 68725987057693) (lf 1080980471687053376) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523735135) (lf 8707529813608332689422) (lf 8523735135) (lf 8523735135)))) (node (node (node (lf 13221601413) (lf 3375405) (lf 84672327663636) (lf 13221601413)) (node (lf 774711505958748292) (lf 107214464122932) (lf 120959433146436) (lf 774711505958748292)) (node (lf 17114325151) (lf 6641584558137745408030) (lf 17114325151) (lf 17114325151)) (node (lf 1892455) (lf 84671522357256) (lf 1892455) (lf 1892455))) (node (node (lf 1712271) (lf 3391835) (lf 8117306067439661121562) (lf 1712271)) (node (lf 33538124849165) (lf 1135030259721961539) (lf 33538124849165) (lf 33538124849165)) (node (lf 1695939) (lf 9297996775047603634216) (lf 1695939) (lf 1695939)) (node (lf 1135039063399415980) (lf 8781641045777941495816) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 31337759285257) (lf 878304192119652376) (lf 8117414159328276348964) (lf 31337759285257)) (node (lf 31339638464533) (lf 8264952076524132401176) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330785941) (lf 9150620984139798331438) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443416757) (lf 8560081960708442816524) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044242358287) (lf 1135014319085289502) (lf 1900648) (lf 17044242358287)) (node (lf 1548349) (lf 1080959578549895196) (lf 1548349) (lf 1548349)) (node (lf 139103053717661) (lf 1117019164847833190) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523817057) (lf 7305649321597894688782) (lf 8523817057) (lf 8523817057)))) (node (node (node (lf 13355786375) (lf 3522869) (lf 107762072190996) (lf 13355786375)) (node (lf 15503532199) (lf 954870336271843392) (lf 8191291226307494019142) (lf 15503532199)) (node (lf 581699) (lf 9297969747952281223198) (lf 581699) (lf 581699)) (node (lf 1071984270166999206) (lf 8707601867903835865096) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 14161191059) (lf 3506535) (lf 8707655920994969059354) (lf 14161191059)) (node (lf 1062952877763625100) (lf 1135033559263707238) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449731143) (lf 1080987067146305576) (lf 7449731143) (lf 7449731143)) (node (lf 140203773452463) (lf 8781289767206029213708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 32437673615379) (lf 878288799225069596) (lf 120957285662756) (lf 32437673615379)) (node (lf 1098981675520925844) (lf 8486511163792654336024) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 122609976631495) (lf 131954818580532) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114833147) (lf 108861046964236) (lf 17114833147) (lf 17114833147))) (node (node (lf 14966841503) (lf 107213658816552) (lf 107763951239216) (lf 14966841503)) (node (lf 68723839311901) (lf 7822257242551085383708) (lf 68723839311901) (lf 68723839311901)) (node (lf 123710025195735) (lf 1144046261780856928) (lf 123710025195735) (lf 123710025195735)) (node (lf 3326211) (lf 129751902421006) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1597573) (lf 3358995) (lf 8560172033800502018062) (lf 1597573)) (node (lf 2617548835) (lf 107213927252012) (lf 8560280138883256778800) (lf 2617548835)) (node (lf 139101174472861) (lf 1117002669220626460) (lf 139101174472861) (lf 139101174472861)) (node (lf 6510338141) (lf 76974940848136) (lf 6510338141) (lf 6510338141))) (node (node (lf 7379454317793297612932) (lf 3547567) (lf 107762072190996) (lf 7379454317793297612932)) (node (lf 57728185999369) (lf 16107765899) (lf 8781713142954398154832) (lf 57728185999369)) (node (lf 127007486189767) (lf 1144046257351671838) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835670185) (lf 103363220307976) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 117110136283283) (lf 3424627) (lf 127553684439066) (lf 117110136283283)) (node (lf 1071961176664227982) (lf 900805697581842456) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 22549364817) (lf 8265006130714777223212) (lf 22549364817) (lf 22549364817)) (node (lf 1085497268139327664) (lf 8559982881516640485388) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 33537050976269) (lf 1008913529384468508) (lf 108864268189756) (lf 33537050976269)) (node (lf 3825541145) (lf 9371657643955939688476) (lf 3825541145) (lf 3825541145)) (node (lf 16846135515) (lf 9371954898024021098554) (lf 16846135515) (lf 16846135515)) (node (lf 139104664527069) (lf 8781695091172493295628) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 8560280120191559106574) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 131953073414190) (lf 129754989428796) (lf 88255274414894044227608610)) (node (lf 4228341791) (lf 1035913683048103964) (lf 4228341791) (lf 4228341791)) (node (lf 57731139264581) (lf 6493920521460625080328) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 774704907278172292) (lf 3244369) (lf 129752305074196) (lf 774704907278172292)) (node (lf 6789194545579406164104) (lf 1135024766928781398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 128106595131529) (lf 8264952085320225423400) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846282987) (lf 114358336749576) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080563207) (lf 3383707) (lf 130852890460196) (lf 2080563207)) (node (lf 106114751766697) (lf 9297870665461944008728) (lf 106114751766697) (lf 106114751766697)) (node (lf 14698569875) (lf 8264952088618760306734) (lf 14698569875) (lf 14698569875)) (node (lf 8121131061) (lf 114358605185036) (lf 8121131061) (lf 8121131061))) (node (node (lf 10537312397) (lf 864777999202385950) (lf 120959567364166) (lf 10537312397)) (node (lf 67624059232283) (lf 900814493943431196) (lf 67624059232283) (lf 67624059232283)) (node (lf 12839492374438441861148) (lf 9371954901322555981888) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14093884496544365527102) (lf 6493947546356924235790) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1105927) (lf 3506479) (lf 90169885884436) (lf 1105927)) (node (lf 1368103) (lf 1135014320561684532) (lf 130855037943876) (lf 1368103)) (node (lf 4362592305) (lf 1080956280149180446) (lf 4362592305) (lf 4362592305)) (node (lf 61029808365639) (lf 7674539163777948139528) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1712269) (lf 3162463) (lf 108861986488346) (lf 1712269)) (node (lf 103915728511141) (lf 126456924258404) (lf 103915728511141) (lf 103915728511141)) (node (lf 1794243) (lf 9150449844055423057960) (lf 1794243) (lf 1794243)) (node (lf 61030076833839) (lf 8781695088973470040072) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1261038683667218440) (lf 1008889888743620632) (lf 107763145932836) (lf 1261038683667218440)) (node (lf 11363716797751741415444) (lf 9297969744653746339864) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 134705007206549) (lf 7822257255745224917044) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905641238713) (lf 103363488743436) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 52231030431759) (lf 878296496611885096) (lf 127558113624156) (lf 52231030431759)) (node (lf 68723839311931) (lf 7084360458003596869660) (lf 68723839311931) (lf 68723839311931)) (node (lf 1135028616763703452) (lf 1144050658216755320) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8389599297) (lf 8191093037137563779086) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 13355901063) (lf 3473719) (lf 120956211920916) (lf 13355901063)) (node (lf 15503581351) (lf 105562445217856) (lf 127556637229126) (lf 15503581351)) (node (lf 1859779) (lf 9150422816960100646942) (lf 1859779) (lf 1859779)) (node (lf 1908841) (lf 107761266884616) (lf 1908841) (lf 1908841))) (node (node (lf 1220629) (lf 3441003) (lf 8560136011600552755226) (lf 1220629)) (node (lf 34637904994319) (lf 138554572365948) (lf 34637904994319) (lf 34637904994319)) (node (lf 7449731087) (lf 1035920280117870632) (lf 7449731087) (lf 7449731087)) (node (lf 9372026984762365821102) (lf 6493920523659648335884) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 120407060603027) (lf 783712100156669963) (lf 130852890460196) (lf 120407060603027)) (node (lf 1396149973103722518) (lf 1035911484024848408) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 122060220809414) (lf 9150593965840568942644) (lf 122060220809414) (lf 122060220809414)) (node (lf 17114816747) (lf 114358605185036) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302681) (lf 1134999474403246120) (lf 8707746005082144538672) (lf 1302681)) (node (lf 68723570745373) (lf 1080966175619760156) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025162911) (lf 131956831207524) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178761) (lf 96766553096206) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 8781442890692871716878) (lf 286725)) (node (lf 1286297) (lf 810742500255236140) (lf 8781541988576371720240) (lf 1286297)) (node (lf 139101174472891) (lf 7822284264148849655836) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699612319) (lf 1117024664419237990) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9740061028098481635332) (lf 3391803) (lf 7231916391796985692180) (lf 9740061028098481635332)) (node (lf 22542605918217) (lf 1116999922857476160) (lf 8781641079862801956934) (lf 22542605918217)) (node (lf 11953940565910645915652) (lf 8265105202209998159902) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843598311464) (lf 122054918258696) (lf 1621361843598311464) (lf 1621361843598311464))) (node (node (lf 29139004497941) (lf 3260781) (lf 108861986488346) (lf 29139004497941)) (node (lf 11142328850567662002214) (lf 1135043458626453624) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 1144046258022760488) (lf 16040714439) (lf 16040714439)) (node (lf 132507192107185) (lf 81373255860236) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8043492070650799079562) (lf 878300893853155356) (lf 103365904662576) (lf 8043492070650799079562)) (node (lf 1564823) (lf 1144046256949018648) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 9298276004821570879540) (lf 1794139) (lf 1794139)) (node (lf 9372081034554964132026) (lf 8781587004781436207116) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 1204363) (lf 3375385) (lf 8191246159524894654478) (lf 1204363)) (node (lf 15235080355) (lf 1135001673426501676) (lf 7305793462074738245692) (lf 15235080355)) (node (lf 7084401006900703232156) (lf 9298113862040845713436) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321425) (lf 6493893499862860808200) (lf 15101321425) (lf 15101321425))) (node (node (lf 1155211) (lf 3293509) (lf 8191246162823429537812) (lf 1155211)) (node (lf 128104447402149) (lf 139651400097918) (lf 127558247841886) (lf 128104447402149)) (node (lf 8486466157489772093634) (lf 900814494748737576) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 8781641055673546145818) (lf 7822122132367603810436)) (node (lf 35737416605737) (lf 8486204919017992585240) (lf 35737416605737) (lf 35737416605737)) (node (lf 16175079633) (lf 1008916279237279788) (lf 16175079633) (lf 16175079633)) (node (lf 1666398940121808978) (lf 7305649320498383061004) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10478164998020038606860) (lf 131951865454620) (lf 130854501072956) (lf 10478164998020038606860)) (node (lf 12416622761) (lf 900812294920142876) (lf 12416622761) (lf 12416622761)) (node (lf 14698569883) (lf 1144046259230720058) (lf 14698569883) (lf 14698569883)) (node (lf 1139548161054703804) (lf 6936642382528994508814) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630683653) (lf 3457315) (lf 8707908115977032499214) (lf 4630683653)) (node (lf 99517145063587) (lf 878304193998700596) (lf 8117459212916736180292) (lf 99517145063587)) (node (lf 12953575583) (lf 9298194926834138529820) (lf 12953575583) (lf 12953575583)) (node (lf 64328477483077) (lf 81372987424776) (lf 64328477483077) (lf 64328477483077))) (node (node (lf 9961593105864873598986) (lf 3490133) (lf 8560289130689348747284) (lf 9961593105864873598986)) (node (lf 1417261) (lf 131956428505099) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 7084387486198430908456) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1639378441399517228) (lf 122054918258696) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 14429642899) (lf 94567328669740) (lf 8117360116132747804708) (lf 14429642899)) (node (lf 16174686381) (lf 9150341748868272947224) (lf 16174686381) (lf 16174686381)) (node (lf 64327672045637) (lf 9150422825756193669166) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564533) (lf 129751768203276) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832607389) (lf 1008913529518686238) (lf 120960238452816) (lf 14832607389)) (node (lf 138001394393243) (lf 6641611578635998052380) (lf 138001394393243) (lf 138001394393243)) (node (lf 123709890977949) (lf 131956429357152) (lf 123709890977949) (lf 123709890977949)) (node (lf 140204511707326) (lf 8191048001141289992206) (lf 140204511707326) (lf 140204511707326)))) (node (node (node (lf 1543626759) (lf 3309873) (lf 7674584206371291693076) (lf 1543626759)) (node (lf 3154436131) (lf 102263910334522) (lf 8560289157077627813956) (lf 3154436131)) (node (lf 12953575601) (lf 8264925058224903012382) (lf 12953575601) (lf 12953575601)) (node (lf 128108608643271) (lf 90169080578056) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1204243) (lf 3391845) (lf 129752707727386) (lf 1204243)) (node (lf 130304812884133) (lf 138547794247780) (lf 130304812884133) (lf 130304812884133)) (node (lf 1053962173398139018) (lf 1035937876733116456) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 13503584176538181550126) (lf 7305550241306580729868) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 12416393365) (lf 131954482806808) (lf 108862657576996) (lf 12416393365)) (node (lf 134702591025317) (lf 8486340027006813945880) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098995421161226388) (lf 9150422829054728552500) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712007864) (lf 7674728317161321299980) (lf 16712007864) (lf 16712007864))) (node (node (lf 10671579279) (lf 864783496760524840) (lf 130857453863016) (lf 10671579279)) (node (lf 68723570860077) (lf 810733701544968220) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825498701855) (lf 9150621006130030886998) (lf 69825498701855) (lf 69825498701855)) (node (lf 1729451534465105984) (lf 107761669537806) (lf 1729451534465105984) (lf 1729451534465105984))))) (node (node (node (node (lf 548871) (lf 3293453) (lf 8117414147233648443406) (lf 548871)) (node (lf 15101075613) (lf 864785695783780396) (lf 8560226095687728234544) (lf 15101075613)) (node (lf 139100906021037) (lf 9150449837458353291292) (lf 139100906021037) (lf 139100906021037)) (node (lf 8265145767599913156766) (lf 5239505895649074839560) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 1188972293469052932) (lf 3277117) (lf 8707655917696434176020) (lf 1188972293469052932)) (node (lf 26940786647049) (lf 1144021520621748288) (lf 122059750096976) (lf 26940786647049)) (node (lf 109964384813188) (lf 1080987066475216926) (lf 109964384813188) (lf 109964384813188)) (node (lf 132506789404841) (lf 7231916385199915925512) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 46732801187861) (lf 3211631) (lf 8117504225823265783834) (lf 46732801187861)) (node (lf 131403384938639) (lf 1144052856904466556) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714383) (lf 6862999537914772619308) (lf 16040714383) (lf 16040714383)) (node (lf 132507057856689) (lf 6936669403027247153164) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1286173) (lf 878307490923020316) (lf 1441840) (lf 1286173)) (node (lf 4362543157) (lf 6862900449926877265948) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 1135017069743407162) (lf 6241869851) (lf 6241869851)) (node (lf 8389500989) (lf 129751768203276) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1597587) (lf 3490073) (lf 8560226076996030562318) (lf 1597587)) (node (lf 55528088969251) (lf 864786795295408174) (lf 8781532987974186729532) (lf 55528088969251)) (node (lf 9298023808193998979228) (lf 9371909845535072895004) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6778806307) (lf 8117206978352254140424) (lf 6778806307) (lf 6778806307))) (node (node (lf 1206980094170578948) (lf 3227975) (lf 8191291198819703324692) (lf 1206980094170578948)) (node (lf 97318121808009) (lf 1117009268907638868) (lf 130857453863016) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 6641611585233067819048) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449960547) (lf 8191237149027105013768) (lf 7449960547) (lf 7449960547))) (node (node (lf 7822230220957885309060) (lf 3506553) (lf 108862657576996) (lf 7822230220957885309060)) (node (lf 1369129474381414440) (lf 6420178589958019465240) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 6107619411) (lf 1117024660526923820) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 8191093036038052151308) (lf 2056419) (lf 2056419))) (node (node (lf 12684861595) (lf 1135014318951071772) (lf 120959433146436) (lf 12684861595)) (node (lf 16711688377) (lf 8486258964412544385052) (lf 16711688377) (lf 16711688377)) (node (lf 51133398294557) (lf 1117002671636545600) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139544861982818492) (lf 8117234003248553295886) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 13221568645) (lf 3375401) (lf 6936669407425293664276) (lf 13221568645)) (node (lf 99517413499013) (lf 1008905281906409524) (lf 8117504248913009967172) (lf 99517413499013)) (node (lf 17114325179) (lf 9298275991627431346204) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 8707529810309797806088) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 1171593) (lf 3473751) (lf 6936714446720102334490) (lf 1171593)) (node (lf 33538393350157) (lf 1117015862219309152) (lf 33538393350157) (lf 33538393350157)) (node (lf 647179) (lf 8486340035802906968104) (lf 647179) (lf 647179)) (node (lf 139104396091565) (lf 8191345235418162102280) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7895918115861830975622) (lf 756688309610414104) (lf 7231970443788607258660) (lf 7895918115861830975622)) (node (lf 16174817457) (lf 6862999526919656341528) (lf 16174817457) (lf 16174817457)) (node (lf 12544308438262509879316) (lf 8486511175887282241582) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114357) (lf 7674638245168773726220) (lf 16712114357) (lf 16712114357))) (node (node (lf 121508719730829) (lf 1116979578335592478) (lf 130855843250256) (lf 121508719730829)) (node (lf 1126004373065261210) (lf 7895990175650529263644) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139103322218709) (lf 16107765860) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849849) (lf 6493992582353198022670) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 8781388850795878055956) (lf 4765048839)) (node (lf 6912532487) (lf 1144021520219095098) (lf 8781713136357328388164) (lf 6912532487)) (node (lf 12953526449) (lf 810734801056595998) (lf 12953526449) (lf 12953526449)) (node (lf 127008828350631) (lf 7674584199774221926408) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10109185061857406386195) (lf 3408231) (lf 96767358402586) (lf 10109185061857406386195)) (node (lf 1062952877965025444) (lf 131956831510630) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 7449747535) (lf 1144024267790204968) (lf 7449747535) (lf 7449747535)) (node (lf 140203907735759) (lf 8190993956846249820172) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1269787) (lf 1135014318682636312) (lf 8117504231320823922724) (lf 1269787)) (node (lf 134702322458773) (lf 1080969473886257176) (lf 134702322458773) (lf 134702322458773)) (node (lf 1540282755446358038) (lf 1080969475765305396) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 8389615675) (lf 8560172032700990390284) (lf 8389615675) (lf 8389615675))) (node (node (lf 14966579351) (lf 1008898684836642856) (lf 8707709976285125509168) (lf 14966579351)) (node (lf 68723839311925) (lf 9297969746852769595420) (lf 68723839311925) (lf 68723839311925)) (node (lf 105785658228184424664186958) (lf 1080990369439334496) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3227907) (lf 120955809267726) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3244303) (lf 107761669537806) (lf 1138821)) (node (lf 1843393) (lf 1008900883859898412) (lf 129754184122416) (lf 1843393)) (node (lf 139101174472885) (lf 963880281889751068) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371950412022486253726) (lf 7231754255613330292744) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 11342651529) (lf 3408193) (lf 8117414150532183326740) (lf 11342651529)) (node (lf 31339370061833) (lf 13422911588) (lf 8781641085360360095824) (lf 31339370061833)) (node (lf 12027736550504854511682) (lf 1035914782559731742) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136905372803273) (lf 8560081958509419560968) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 99516071190675) (lf 3482023) (lf 8781587012478017601562) (lf 99516071190675)) (node (lf 1071953480082833550) (lf 6641530511643681980440) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 184724396580942) (lf 7084387488397454164012) (lf 184724396580942) (lf 184724396580942)) (node (lf 8892402629997261095088) (lf 84671790792716) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 129754184122416) (lf 33537051025421)) (node (lf 4362543145) (lf 8486213928416270598172) (lf 4362543145) (lf 4362543145)) (node (lf 104576584825608357357961242) (lf 1080987068354265146) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 8781641047976964751372) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 872488965) (lf 3375389) (lf 129751902421006) (lf 872488965)) (node (lf 55528894308389) (lf 1008913530592428078) (lf 120958896275516) (lf 55528894308389)) (node (lf 4362592287) (lf 9150593952646429409308) (lf 4362592287) (lf 4362592287)) (node (lf 15504007331) (lf 5682263782215928414216) (lf 15504007331) (lf 15504007331))) (node (node (lf 11610988677) (lf 3342667) (lf 120956211920916) (lf 11610988677)) (node (lf 128104447385737) (lf 1008923977362178134) (lf 8707908158857985982556) (lf 128104447385737)) (node (lf 128107132035271) (lf 6862999535715749363752) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906726115) (lf 108860778528776) (lf 15906726115) (lf 15906726115))) (node (node (lf 5838675991) (lf 3375485) (lf 122056797306916) (lf 5838675991)) (node (lf 12953460911) (lf 711652310719381528) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 9372062976718496792620) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 103363488743436) (lf 2007157) (lf 2007157))) (node (node (lf 121506572230805) (lf 774706006654812190) (lf 130855037943876) (lf 121506572230805)) (node (lf 9150449853405299277976) (lf 6641602571436743295004) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 68725718556701) (lf 1080987068756918336) (lf 68725718556701) (lf 68725718556701)) (node (lf 8523735103) (lf 8781316789903305113614) (lf 8523735103) (lf 8523735103)))) (node (node (node (lf 11074183301) (lf 3440941) (lf 8117261028144852451348) (lf 11074183301)) (node (lf 810740302977712260) (lf 1035935128759353396) (lf 122058944790596) (lf 810740302977712260)) (node (lf 9371810785588751483038) (lf 6862945487022662680606) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 57731273482311) (lf 6493947543058389352456) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1155209) (lf 3195229) (lf 96767358402586) (lf 1155209)) (node (lf 59926403915789) (lf 1135030264486920288) (lf 59926403915789) (lf 59926403915789)) (node (lf 1794255) (lf 900825489865179176) (lf 1794255) (lf 1794255)) (node (lf 138554371817644) (lf 8560289124092278980616) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 10330428896601853558792) (lf 878307490654584856) (lf 8707709969688055742500) (lf 10330428896601853558792)) (node (lf 33538661720085) (lf 810731502521712664) (lf 33538661720085) (lf 33538661720085)) (node (lf 117112149942421) (lf 1135039059170656302) (lf 117112149942421) (lf 117112149942421)) (node (lf 1135043461982617780) (lf 8707655913298387664908) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 34636696870927) (lf 1144001176099864606) (lf 1933420) (lf 34636696870927)) (node (lf 35738222026805) (lf 9150368772665060474908) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232520916) (lf 136355549610104) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 8523817025) (lf 7674584203072756809742) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 10134610055) (lf 3359031) (lf 108861583835156) (lf 10134610055)) (node (lf 11745419427) (lf 963877535526600768) (lf 8781587036667273412678) (lf 11745419427)) (node (lf 1614019) (lf 8264979101420431556638) (lf 1614019) (lf 1614019)) (node (lf 1044962122311188646) (lf 8781388844198808289288) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 10403111059) (lf 3539303) (lf 7231970438291049119770) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 1135033563021803622) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5302181903) (lf 9150593959243499175976) (lf 5302181903) (lf 5302181903)) (node (lf 9372026984762366017742) (lf 5682263784414951669772) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 85232590831888008332066826) (lf 756690508633669660) (lf 122056797306916) (lf 85232590831888008332066826)) (node (lf 1098979476296204436) (lf 1080987066072563736) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122609976631447) (lf 9298122882434240004148) (lf 122609976631447) (lf 122609976631447)) (node (lf 16980599019) (lf 8117459182130410602508) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014032031887) (lf 1035935127954047016) (lf 8117450194722365145136) (lf 105014032031887)) (node (lf 33538661785629) (lf 8264979100320919928860) (lf 33538661785629) (lf 33538661785629)) (node (lf 140202833862875) (lf 9298276029010826690656) (lf 140202833862875) (lf 140202833862875)) (node (lf 3514795) (lf 130851414065166) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1138823) (lf 3391763) (lf 8707745986390446866446) (lf 1138823)) (node (lf 6644080675) (lf 131952939196460) (lf 8707854091473201627184) (lf 6644080675)) (node (lf 103915996946589) (lf 1135017067730141212) (lf 103915996946589) (lf 103915996946589)) (node (lf 6510338129) (lf 8559919828922833928200) (lf 6510338129) (lf 6510338129))) (node (node (lf 1138699) (lf 3178821) (lf 8117450179329202356244) (lf 1138699)) (node (lf 89464347826477860678582308) (lf 16107765955) (lf 122060555403356) (lf 89464347826477860678582308)) (node (lf 127008023060679) (lf 9298275992726942973982) (lf 127008023060679) (lf 127008023060679)) (node (lf 1117024664621465768) (lf 8117414143935113560072) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 99516339658901) (lf 3473779) (lf 129752707727386) (lf 99516339658901)) (node (lf 1450033) (lf 7822122132363240767512) (lf 1450033) (lf 1450033)) (node (lf 16174948559) (lf 1080969475228434476) (lf 16174948559) (lf 16174948559)) (node (lf 958547) (lf 90169349013516) (lf 958547) (lf 958547))) (node (node (lf 51129237020685) (lf 85771235917852) (lf 1540156) (lf 51129237020685)) (node (lf 8120639529) (lf 6346436651858344083484) (lf 8120639529) (lf 8120639529)) (node (lf 14832853147) (lf 1035930175722520634) (lf 14832853147) (lf 14832853147)) (node (lf 139104664527037) (lf 5682263785514463297550) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 8707854072781503954958) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 131954482987054) (lf 130854501072956) (lf 88255274378863047984037892)) (node (lf 4228243487) (lf 131951865135132) (lf 4228243487) (lf 4228243487)) (node (lf 59930162520133) (lf 6936642379230459625480) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1171471) (lf 3260753) (lf 130851816718356) (lf 1171471)) (node (lf 8560081976655523119240) (lf 1144031966183538774) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1044949476249747652) (lf 8486313014205142695976) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 8117504215927661133832) (lf 1941613) (lf 1941613))) (node (node (lf 5838725143) (lf 3408255) (lf 7231916400593078714404) (lf 5838725143)) (node (lf 11879686313) (lf 6641584554839210524696) (lf 11879686313) (lf 11879686313)) (node (lf 8043744303020015894674) (lf 8486313017503677579310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566565) (lf 1146892) (lf 8389566565) (lf 8389566565))) (node (node (lf 12684861589) (lf 878307491057238046) (lf 122059079008326) (lf 12684861589)) (node (lf 1414197357364871227) (lf 8264916049926136627228) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 12839492372788973043740) (lf 131954281054272) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 140204578824415) (lf 6936669404126758780942) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1006706695) (lf 3522863) (lf 6493992585651732906004) (lf 1006706695)) (node (lf 2751782947) (lf 1144021519816441908) (lf 8191345268403510935620) (lf 2751782947)) (node (lf 35738222010417) (lf 9150341752166807830558) (lf 35738222010417) (lf 35738222010417)) (node (lf 13208364209916567371814) (lf 84671522357256) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 1450121) (lf 3277151) (lf 114359544709146) (lf 1450121)) (node (lf 130304007577765) (lf 16107266148) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 9371810772940340330536) (lf 1925315) (lf 1925315)) (node (lf 69826438324271) (lf 8781713103371979554824) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10268893333) (lf 1008913529116033048) (lf 8117450188125295378468) (lf 10268893333)) (node (lf 11363716799950764670996) (lf 7822257240352062128152) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 134704470204565) (lf 8264979113515059462196) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712106216) (lf 8117414146134136815628) (lf 16712106216) (lf 16712106216))) (node (node (lf 10551816850382935736334) (lf 783718703467708456) (lf 129757136912476) (lf 10551816850382935736334)) (node (lf 33539064504365) (lf 900818891990007836) (lf 33539064504365) (lf 33539064504365)) (node (lf 1135030266232471708) (lf 1080987070099095636) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8389402689) (lf 8707601871202370748430) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 13356032135) (lf 3506487) (lf 122055723565076) (lf 13356032135)) (node (lf 15503515783) (lf 1035935129564659776) (lf 129755660517446) (lf 15503515783)) (node (lf 1613893) (lf 9297996769550045495326) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 108860778528776) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 15944596496403) (lf 3539307) (lf 8707709964190497603610) (lf 15944596496403)) (node (lf 61027123601455) (lf 138554572824700) (lf 61027123601455) (lf 61027123601455)) (node (lf 14027448519) (lf 131952670441512) (lf 14027448519) (lf 14027448519)) (node (lf 9372026984762097385646) (lf 6936642381429482881036) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 120409073885339) (lf 783712106397941788) (lf 8191345250811324891172) (lf 120409073885339)) (node (lf 1564857) (lf 1116976278525476888) (lf 1564857) (lf 1564857)) (node (lf 122060220809366) (lf 9298167918430513791028) (lf 122060220809366) (lf 122060220809366)) (node (lf 17114816731) (lf 8117504218126684389388) (lf 17114816731) (lf 17114816731))) (node (node (lf 12953313433) (lf 1135014319756378152) (lf 108863462883376) (lf 12953313433)) (node (lf 95509714816837451367415836) (lf 9150422815860589019164) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 140202833862863) (lf 1117019159478976612) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 8117360104038119899150) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90119) (lf 3195149) (lf 7231970431693979353102) (lf 90119)) (node (lf 12953297049) (lf 878300894926897196) (lf 114361021104176) (lf 12953297049)) (node (lf 103916399665325) (lf 8265006121918684200988) (lf 103916399665325) (lf 103916399665325)) (node (lf 140202699579599) (lf 1135043461646352504) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 1188963496369373188) (lf 3440955) (lf 96766955749396) (lf 1188963496369373188)) (node (lf 26940786663433) (lf 1135012668542779456) (lf 8560289158177139441734) (lf 26940786663433)) (node (lf 117111478853765) (lf 9150548917749667250206) (lf 117111478853765) (lf 117111478853765)) (node (lf 1621361843598295080) (lf 127552476479496) (lf 1621361843598295080) (lf 1621361843598295080))) (node (node (lf 46731190542357) (lf 3309933) (lf 8191246166121964421146) (lf 46731190542357)) (node (lf 131403519221927) (lf 1144050654123114616) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 9298275998224501112872) (lf 13893165199) (lf 13893165199)) (node (lf 132507192074449) (lf 8117234002149041668108) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 8043618172539944263818) (lf 837755301926486044) (lf 107763951239216) (lf 8043618172539944263818)) (node (lf 1368215) (lf 6198817663272125448220) (lf 1368215) (lf 1368215)) (node (lf 6376104027) (lf 8265006138411358617658) (lf 6376104027) (lf 6376104027)) (node (lf 2072701) (lf 120955675049996) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1335435) (lf 3408153) (lf 8560181040999756775438) (lf 1335435)) (node (lf 124255955353763) (lf 1144021519279570988) (lf 107764756545596) (lf 124255955353763)) (node (lf 9298023808194401697948) (lf 8265105201110486532124) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15101305041) (lf 6936615357632695353352) (lf 15101305041) (lf 15101305041))) (node (node (lf 1171595) (lf 3342661) (lf 8781541973183208931348) (lf 1171595)) (node (lf 128104984289447) (lf 1008922877850550356) (lf 129757271130206) (lf 128104984289447)) (node (lf 7896134315035445444742) (lf 8264916056523206393896) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7449976939) (lf 7674728314962298044424) (lf 7449976939) (lf 7449976939))) (node (node (lf 7822230220957885309074) (lf 3408249) (lf 96768029491236) (lf 7822230220957885309074)) (node (lf 1369121227842879528) (lf 9150287705672744402968) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1080987069898670280) (lf 1080987067414741036) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2056437) (lf 7674584201973245181964) (lf 2056437) (lf 2056437))) (node (node (lf 10478164998020038557708) (lf 1116978478823964700) (lf 108864805060676) (lf 10478164998020038557708)) (node (lf 12416622745) (lf 7822176177757792567324) (lf 12416622745) (lf 12416622745)) (node (lf 16846119067) (lf 9298276008120105762874) (lf 16846119067) (lf 16846119067)) (node (lf 1139548161054572732) (lf 7231790287708884205582) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630814725) (lf 3522851) (lf 6051225691885624573972) (lf 4630814725)) (node (lf 99517413499043) (lf 878307492533633076) (lf 8191246189211708604484) (lf 99517413499043)) (node (lf 17114341567) (lf 1117024659453181980) (lf 17114341567) (lf 17114341567)) (node (lf 57731139018789) (lf 8117233999950018412552) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 11745353871) (lf 3359063) (lf 8781713109969049321492) (lf 11745353871)) (node (lf 33538393350181) (lf 131956428857440) (lf 33538393350181) (lf 33538393350181)) (node (lf 647235) (lf 900822191330246696) (lf 647235) (lf 647235)) (node (lf 1639378441399468076) (lf 127552476479496) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 10671546503) (lf 702645114081869848) (lf 8191147092427720228900) (lf 10671546503)) (node (lf 12953460905) (lf 6862972505321892069400) (lf 12953460905) (lf 12953460905)) (node (lf 51132995510293) (lf 8265006131814288850990) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852433461) (lf 130851279847436) (lf 7852433461) (lf 7852433461))) (node (node (lf 103914386137229) (lf 86870747545630) (lf 122059750096976) (lf 103914386137229)) (node (lf 138001528610971) (lf 7084333436405832597532) (lf 138001528610971) (lf 138001528610971)) (node (lf 139103053766869) (lf 1135030264822464608) (lf 139103053766869) (lf 139103053766869)) (node (lf 140204511576254) (lf 8559982882616152113166) (lf 140204511576254) (lf 140204511576254)))) (node (node (node (lf 2617368583) (lf 3326257) (lf 90169885884436) (lf 2617368583)) (node (lf 6912532515) (lf 131954483085370) (lf 8707863109667572662340) (lf 6912532515)) (node (lf 106115557171377) (lf 1080959578684112926) (lf 106115557171377) (lf 106115557171377)) (node (lf 131407277777095) (lf 6493992579054663139336) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1812111379) (lf 3457381) (lf 7231916395095520575514) (lf 1812111379)) (node (lf 130303739076749) (lf 138551552344164) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 131954818482216) (lf 1695823) (lf 1695823)) (node (lf 140203907735787) (lf 7674485122781442850828) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 101715094446217) (lf 1116976279800709144) (lf 8117459195324550135844) (lf 101715094446217)) (node (lf 103915996881045) (lf 9150422813661565763608) (lf 103915996881045) (lf 103915996881045)) (node (lf 9003002017000365523092) (lf 9297996781644673400884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 107761535320076) (lf 2056315) (lf 2056315))) (node (node (lf 12819095707) (lf 878307491728326696) (lf 130857722298476) (lf 12819095707)) (node (lf 68723570860061) (lf 8486313007608072929308) (lf 68723570860061) (lf 68723570860061)) (node (lf 52232909938719) (lf 131956428537952) (lf 52232909938719) (lf 52232909938719)) (node (lf 1729450434685042752) (lf 108861181181966) (lf 1729450434685042752) (lf 1729450434685042752))))) (node (node (node (node (lf 286739) (lf 3326221) (lf 8560136005003482988558) (lf 286739)) (node (lf 1581209) (lf 878307491996762156) (lf 120958090969136) (lf 1581209)) (node (lf 139100906021021) (lf 9298023790048298139676) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194654) (lf 6051162634893771505672) (lf 9371954918371161194654) (lf 9371954918371161194654))) (node (node (lf 11342520455) (lf 3309885) (lf 8781442893991406600212) (lf 11342520455)) (node (lf 57727649128485) (lf 116561655914580) (lf 130855843250256) (lf 57727649128485)) (node (lf 954873085387358340) (lf 9150593953745941037086) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 136904835915977) (lf 96766150443016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83417800140907063963435012) (lf 3285391) (lf 8191291202118238208026) (lf 83417800140907063963435012)) (node (lf 131404458745999) (lf 5829873772398985314328) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 7084360466799689891884) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057660081) (lf 7231817308207136849932) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15944730714125) (lf 109961632899100) (lf 120958090969136) (lf 15944730714125)) (node (lf 3825639465) (lf 7895918118056491204636) (lf 3825639465) (lf 3825639465)) (node (lf 8255168603) (lf 954865382295502906) (lf 8255168603) (lf 8255168603)) (node (lf 8389369917) (lf 130851279847436) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1597603) (lf 3522841) (lf 120955809267726) (lf 1597603)) (node (lf 55528357404707) (lf 878307492130979886) (lf 108864268189756) (lf 55528357404707)) (node (lf 1564735) (lf 1008892085149630492) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 8190993954647226564616) (lf 7181492323) (lf 7181492323))) (node (node (lf 1206988890263601156) (lf 3162443) (lf 8560226080294565445652) (lf 1206988890263601156)) (node (lf 128104984289445) (lf 1135023663659057236) (lf 130857722298476) (lf 128104984289445)) (node (lf 114912455614661) (lf 6862972514117985091624) (lf 114912455614661) (lf 114912455614661)) (node (lf 8255299691) (lf 8560172030501967134728) (lf 8255299691) (lf 8255299691))) (node (node (lf 1237015) (lf 3539321) (lf 114360215797796) (lf 1237015)) (node (lf 11879702701) (lf 6641539518842936737816) (lf 11879702701) (lf 11879702701)) (node (lf 5839151123) (lf 1135039059036438572) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 8707601870102859120652) (lf 2056403) (lf 2056403))) (node (node (lf 14832345243) (lf 1144000076588236828) (lf 122058944790596) (lf 14832345243)) (node (lf 12416524441) (lf 1080956280014962716) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057749) (lf 1135017070146060352) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 8191020979543525720078) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3408169) (lf 7231817312605183361044) (lf 10000375941)) (node (lf 6641602578041397330052) (lf 1008913530995081268) (lf 8191291225207982391364) (lf 6641602578041397330052)) (node (lf 12819226783) (lf 9372062967922403770396) (lf 12819226783) (lf 12819226783)) (node (lf 107598678076773038304280644) (lf 8781316786604770230280) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11879440521) (lf 3490135) (lf 7231862351899992031258) (lf 11879440521)) (node (lf 59927477755949) (lf 1117015865977405536) (lf 59927477755949) (lf 59927477755949)) (node (lf 876635) (lf 1080966176425066536) (lf 876635) (lf 876635)) (node (lf 138554573168874) (lf 8560280116893024223240) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 1253401) (lf 774702708119928856) (lf 7305757420083579682852) (lf 1253401)) (node (lf 8855301943827497320616) (lf 7084360455804573614104) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12544308438262509764628) (lf 1080987067548958766) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16980549845) (lf 96766418878476) (lf 16980549845) (lf 16980549845))) (node (node (lf 8117414155484147122316) (lf 1116999920575774750) (lf 1802332) (lf 8117414155484147122316)) (node (lf 137451571470490) (lf 8264925057125391384604) (lf 137451571470490) (lf 137451571470490)) (node (lf 123709890928797) (lf 136352864600164) (lf 123709890928797) (lf 123709890928797)) (node (lf 8523849825) (lf 6936714440123032567822) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 10134560903) (lf 3473717) (lf 96766955749396) (lf 10134560903)) (node (lf 11342766243) (lf 109964048818240) (lf 114362497499206) (lf 11342766243)) (node (lf 869299194305118384) (lf 8486313008707584557086) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 131407143297191) (lf 90169080578056) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10134659219) (lf 3424615) (lf 8117360110635189665818) (lf 10134659219)) (node (lf 1062946280693858444) (lf 131956831969382) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465167) (lf 1080980470076440616) (lf 5436465167) (lf 5436465167)) (node (lf 140203907735727) (lf 8559928838321111941132) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 17044376608787) (lf 1144021517937393688) (lf 8707800041680603316260) (lf 17044376608787)) (node (lf 846777897163456660) (lf 8265105198911463276568) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1540278906820018198) (lf 9298023803242437673012) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 8523833403) (lf 8781532961585907662860) (lf 8523833403) (lf 8523833403))) (node (node (lf 12819095695) (lf 1008913530189774888) (lf 7305793455477668479024) (lf 12819095695)) (node (lf 35738221912093) (lf 9371756723147742019612) (lf 35738221912093) (lf 35738221912093)) (node (lf 105785658228184424664121374) (lf 1117024664016584800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3252619) (lf 122055320911886) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 3260687) (lf 8117450176030667472910) (lf 1204357)) (node (lf 1008911880251736216) (lf 1008913530458210348) (lf 130853695766576) (lf 1008911880251736216)) (node (lf 106115557073053) (lf 1008916278163537948) (lf 106115557073053) (lf 106115557073053)) (node (lf 1843297) (lf 7305541231908302716936) (lf 1843297) (lf 1843297))) (node (node (lf 13490135177) (lf 3440961) (lf 8560136008302017871892) (lf 13490135177)) (node (lf 57728186064937) (lf 13423370340) (lf 8560289163674697580624) (lf 57728186064937)) (node (lf 12027664488512300269574) (lf 1116979577060360222) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905372803241) (lf 8707655911099364409352) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 99516339626131) (lf 3359091) (lf 120956614574106) (lf 99516339626131)) (node (lf 1071961176731410574) (lf 6862891440528599253016) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 22549241934) (lf 8264979109117012951084) (lf 22549241934) (lf 22549241934)) (node (lf 1085498367919390896) (lf 8117261023746805940236) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 130853695766576) (lf 51129237069837)) (node (lf 4362543129) (lf 9150296715071022415900) (lf 4362543129) (lf 4362543129)) (node (lf 14967087323) (lf 9150593969139103825978) (lf 14967087323) (lf 14967087323)) (node (lf 139105067180221) (lf 8560289126291302236172) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 130851414065166) (lf 1409359877)) (node (lf 55528894341157) (lf 95666840567854) (lf 122058407919676) (lf 55528894341157)) (node (lf 8523358271) (lf 9298167905236374257692) (lf 8523358271) (lf 8523358271)) (node (lf 15772442787) (lf 6051198663690790535176) (lf 15772442787) (lf 15772442787))) (node (node (lf 11611119757) (lf 3178833) (lf 122055723565076) (lf 11611119757)) (node (lf 128105521225897) (lf 131955758227542) (lf 8781695135152958406748) (lf 128105521225897)) (node (lf 128106595147913) (lf 7084360464600666636328) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846266603) (lf 8117459179931387346952) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080563219) (lf 3416479) (lf 127554355527716) (lf 2080563219)) (node (lf 132504104607919) (lf 8486213926217247342616) (lf 132504104607919) (lf 132504104607919)) (node (lf 14698602707) (lf 9372080991117006307372) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 107761535320076) (lf 8121131109) (lf 8121131109))) (node (node (lf 121506572230797) (lf 810734803673841694) (lf 114362497499206) (lf 121506572230797)) (node (lf 1531963) (lf 6862963500321660567580) (lf 1531963) (lf 1531963)) (node (lf 12839492374438441861204) (lf 9150593972437638709312) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8523604031) (lf 6051225688587089690638) (lf 8523604031) (lf 8523604031)))) (node (node (node (lf 13221666949) (lf 3440943) (lf 8707556838504631844884) (lf 13221666949)) (node (lf 810742502000967812) (lf 131954483036212) (lf 127556503011396) (lf 810742502000967812)) (node (lf 1581121) (lf 756691605528051742) (lf 1581121) (lf 1581121)) (node (lf 61029942616135) (lf 7231817306008113594376) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 11879424137) (lf 3277149) (lf 103364428267546) (lf 11879424137)) (node (lf 59927477723149) (lf 1144037459983581280) (lf 59927477723149) (lf 59927477723149)) (node (lf 1925327) (lf 8265006128515753967656) (lf 1925327) (lf 1925327)) (node (lf 138554573168812) (lf 8707863076682223829000) (lf 138554573168812) (lf 138554573168812))) (node (node (lf 1261038683667218452) (lf 109964250251288) (lf 8781496945983028166692) (lf 1261038683667218452)) (node (lf 11363716799950966136868) (lf 8486313005409049673752) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134705007206597) (lf 1144046258425413678) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 7231970430594467725324) (lf 2039929) (lf 2039929))) (node (node (lf 52228882915343) (lf 1144021518340046878) (lf 1949806) (lf 52228882915343)) (node (lf 35738222026797) (lf 9297942725255005323292) (lf 35738222026797) (lf 35738222026797)) (node (lf 1008927827197329564) (lf 138554572865660) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8523620417) (lf 90169483231246) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11208351879) (lf 3408183) (lf 114359142055956) (lf 11208351879)) (node (lf 15503515811) (lf 1008911878976176192) (lf 120959567364166) (lf 15503515811)) (node (lf 1630403) (lf 837756398820868126) (lf 1630403) (lf 1630403)) (node (lf 1071984270166769830) (lf 96766150443016) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 14161240211) (lf 3228009) (lf 103364428267546) (lf 14161240211)) (node (lf 1433647) (lf 136355549110392) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9298167911833444024360) (lf 7449862223) (lf 7449862223)) (node (lf 9372026984762366017710) (lf 6051198665889813790732) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 85232590957989897477251082) (lf 774704907143184412) (lf 127554355527716) (lf 85232590957989897477251082)) (node (lf 1098981675319459988) (lf 9150593950447406153752) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 118211661586583) (lf 8486511179185817124916) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 8560181039900245147660) (lf 16980599003) (lf 16980599003))) (node (node (lf 1302685) (lf 131954482937896) (lf 8191237171017337569328) (lf 1302685)) (node (lf 68723570810925) (lf 837755299309240348) (lf 68723570810925) (lf 68723570810925)) (node (lf 123710025195679) (lf 9372063005305799114848) (lf 123710025195679) (lf 123710025195679)) (node (lf 3547567) (lf 7231916388498450808846) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3195157) (lf 8781532962685419290638) (lf 1204359)) (node (lf 1306097770557636643) (lf 131954482970668) (lf 8560289146082511536176) (lf 1306097770557636643)) (node (lf 139100905971885) (lf 8265096193911231774748) (lf 139100905971885) (lf 139100905971885)) (node (lf 6510321745) (lf 5460875831733246869512) (lf 6510321745) (lf 6510321745))) (node (node (lf 106507) (lf 3195205) (lf 8560172037099036901396) (lf 106507)) (node (lf 89464347826474012186542088) (lf 136352864755832) (lf 127558113624156) (lf 89464347826474012186542088)) (node (lf 118210990497927) (lf 6641602578033813061672) (lf 118210990497927) (lf 118210990497927)) (node (lf 1080992019110232232) (lf 8560136001704948105224) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 117110136316053) (lf 3506547) (lf 130852219371546) (lf 117110136316053)) (node (lf 26941189365801) (lf 7895909108658213191704) (lf 26941189365801) (lf 26941189365801)) (node (lf 132506252353737) (lf 9150449846254446313516) (lf 132506252353737) (lf 132506252353737)) (node (lf 1007715) (lf 6493992581253686394892) (lf 1007715) (lf 1007715))) (node (node (lf 51131384569877) (lf 107212853510172) (lf 120958896275516) (lf 51131384569877)) (node (lf 8120639513) (lf 6420223628153316507676) (lf 8120639513) (lf 8120639513)) (node (lf 14967070931) (lf 1116994970223149114) (lf 14967070931) (lf 14967070931)) (node (lf 139104664395965) (lf 6051198666989325418510) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 8781641049076476379150) (lf 2483134469)) (node (lf 88255274414894044026257412) (lf 1116999921649516590) (lf 8560280145480326545468) (lf 88255274414894044026257412)) (node (lf 8523341855) (lf 1116978477548732444) (lf 8523341855) (lf 8523341855)) (node (lf 55531981545509) (lf 7231790284410349322248) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 9961448981879698046982) (lf 3293521) (lf 8560280123490093989908) (lf 9961448981879698046982)) (node (lf 8560118005452542083208) (lf 123154631262304) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 936859236700815496) (lf 1080962877890134056) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 68726792478821) (lf 8707800026287440527368) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10671562903) (lf 3277185) (lf 7305703376888051138596) (lf 10671562903)) (node (lf 132503030833321) (lf 6862945483724127797272) (lf 132503030833321) (lf 132503030833321)) (node (lf 1744981) (lf 9297969756748374245422) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 120955675049996) (lf 8389566549) (lf 8389566549))) (node (node (lf 14832345237) (lf 109964250300446) (lf 127556637229126) (lf 14832345237)) (node (lf 11585104751533025091610) (lf 1080958479038251036) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 12839492374438441811996) (lf 1117024661869101120) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140204578824383) (lf 7231817309306648477710) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 6936714443421567451156) (lf 1543577607)) (node (lf 3154452519) (lf 878307492936286266) (lf 8560280149878373056580) (lf 3154452519)) (node (lf 4362575921) (lf 9297915704756752678942) (lf 4362575921) (lf 4362575921)) (node (lf 13208337187768711561254) (lf 8117261021547782684680) (lf 13208337187768711561254) (lf 13208337187768711561254))) (node (node (lf 1712265) (lf 3318163) (lf 1261594) (lf 1712265)) (node (lf 130304812916909) (lf 16107724900) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925339) (lf 954873083440300072) (lf 1925339) (lf 1925339)) (node (lf 13503584176538450182222) (lf 6051171644292049518604) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 84122774184073) (lf 83572212662296) (lf 8191237164420267802660) (lf 84122774184073)) (node (lf 103916265447589) (lf 7896044216647034552344) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364932) (lf 837768493448773684) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905574121656) (lf 8560136003903971360780) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 10551960982613777399830) (lf 878300894658461736) (lf 130856648556636) (lf 10551960982613777399830)) (node (lf 33539064504349) (lf 7822230220953321111580) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 1144046260975550548) (lf 1826911) (lf 1826911)) (node (lf 8120967233) (lf 8781388847497343172622) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1122313) (lf 3522871) (lf 127553281785876) (lf 1122313)) (node (lf 8486285992611741450374) (lf 131954281373760) (lf 130855172161606) (lf 8486285992611741450374)) (node (lf 1459221260487139394) (lf 1080969474288910366) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 57731273498665) (lf 114358336749576) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 46730922074131) (lf 3178861) (lf 8781496940485470027802) (lf 46730922074131)) (node (lf 61026184060943) (lf 139654083993726) (lf 61026184060943) (lf 61026184060943)) (node (lf 14966989007) (lf 1134999473396416552) (lf 14966989007) (lf 14966989007)) (node (lf 9372022478413690945710) (lf 7231790286609372577804) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 120409073901723) (lf 783712101566103580) (lf 8781641061171104284708) (lf 120409073901723)) (node (lf 1515687) (lf 1134990677303394328) (lf 1515687) (lf 1515687)) (node (lf 118211594469526) (lf 9150620987438333214772) (lf 118211594469526) (lf 118211594469526)) (node (lf 17114816699) (lf 8191291194421656813580) (lf 17114816699) (lf 17114816699))) (node (node (lf 15100797081) (lf 1144021519011135528) (lf 8117459201921619902512) (lf 15100797081)) (node (lf 95509714830349899516968988) (lf 9297996768450533867548) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 140202833862815) (lf 136355548954724) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 8191147080333092323342) (lf 3227913) (lf 3227913)))))))
set_option maxRecDepth 524288 in
private def p36717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d3c3d2532588ea4c92a16c0a9285703c46625429806a506aa13c3ff06a20bc4127542581e2168c0c25423806a02baa10c51b283f0cb4a0ed3ff117d506e265940c8eb71d6c39954198fba0ca256bc035011105de0bb8179026e2b5c0f0541786221bfaa0ac28f2625504e11482eea823199c37a540f84f60c4aa06d407015d502e3c882d70342502636292cf0161501e96786c4a80b4fec9615311806a0a6498854038cce12c425454018f0e1b129ffc8df10c94efe02093bea7fb009400b80ba84df11dc9648389095212ac13784d90a0600c429c857c85730ae40b3809a8917015c2ac848aa7f707ac0f78388920f098c95d461391be241a307c61309aa183a9fcc4d709be18329fbc6ed0dce13929fac1450af94d66226935896170ec41604b07874e0dca545c0a927c92a1e5838b0b150e1f345454b0b8faa1f6c585538fa71e2bda9f9c0871023204449887fa937726ec4e887db13994fc631185d8916b22d426853ef913e22e29f6c04127d702bc9f4c51527cf203c44988c0a7cb112c1e453e387521d829f0c44708dd4f7e0b890eca71b02bc40480890fff248c3ff49a7a71a269a9eec3ad27b71a543b253d9862209ec37a53d7926624029eac3b325d14f4e4cc87cf135d4f463a589d58d2e4c724dcc171077d10de2188437137221cc4ea53cf8b22075c0ba53cda77a02ba9e5c203041625c244fc933113d4f2604d80e2a78f05d49e2d2d310094efe9df80aca7871a6c99053c18a6215fa9dfc481277b203c44988a6a77722b44918814a773236c49888b6a6ff029c9bf53b7814a029c291809901c521b6494886ca76b042c1ac48839276220a514c431086628a29d9c44f062109ce3468272a763102c999427384e619d29d7d35b06b14eb644a84608adf04f4294856ea6db4db41ac53ab87624d3a9d4c105274f4d841ac53a5887605c41cf932382624c8a9b7c39326dd4e8e1d887490d2e1d7a9d0c72f0f4d4e4622886f8a6eb2b1c57b87df14fd2b36052937486930eac223834908dd29de53b8acc95ff2b1c3e98afea6774cec57f48c78e724b343ac9391118d4b7614e837b25ba21329cfc75106e94c8e0ef8ad786f64c8c4204a7794ee2b5a9cec19f1e2d4e364cc87d9135521ce226938c8fef1fdc439539b8ee61f0a9ccc93711854e5e4968158a72b10541d193938ea20dca43ac37b0eb221d49c8c93b12494e3e57d87db14fd0a861ce82a090a324544284331814e0cc49bf538d81524e2e3bf83d086870294013801506864e2612a82eaa70f04342d8817120a92b5e54587df15ad4e16053833726fd4e0e0ad892d8fea24b253bc7d30faa29da9c0c5230e354dfe3778314a6fb02a49b3537b8ee61e92150c2a126f31d64428891512554dde1d18372a6eb1b341785373882a107c50687df14294dc61ce873b04624dbe3ac835726db21ac493536b868a1c6a826d04d032e42529b4c7510f4d20a64948828a6cf11041e45365919a23c648a88f0a6c71d341d4875ea6c34d6c0ab535f926e209a48bc82502ad1fe63fc89170e494d7627081c50bad4d6e413886b926e21aa9acc77f0f8d4d5e3fc887506f523ae49d88eaa6ab41a430f9064a6a7055c9a8c37b25ba20929a7c7490ebd4d363b98732905b05341c447f58fea20b29a5c77f0e652816502823304622942502ca19046a28124fdc0a5004e005412a8253083e0bc24f6c9fb13ca1f744f65349814a4d1e893919505aa3cca583cb03160e1f44541534585ae46129a1c43926831db41de533f91d624ec412533d84660a7299dc7d714fd4ce649d88c6862f1dcc3e24315862a0e0c18b416b828205aa99bc22104fd208e4878822a66b14c42b24cc58b3a06123d6c1e703c60e223d4c7ad0e4e1ea265bcba3196e0f7c66253338ef20f3a998c141265f14c42be46358e9e1eaa13bc2770c6a19ca66ec7270e5e158a66dccdd19ae1f4c66d42bf86fa0e0c15f4e079b7e381c3e88e08a65b06fc2ac85d691f3111c3e343af875e0b023f8c7f111f1240e48188a192462282995c3ab05824ca61c1846ea64f0eb43b2532580a61232991c92910f112a623b84a8a6430ec43b24acd960e2b343eb8a82a63f1b9c27285370c021df42b4c57d070a1f1a2b0c5610e5615a242cc7270e5e157a161c91510b10af615e837f05854c761d88762a637047c2b2531987661d9298bc1490c12114c98ac57d0e5e1f1a989c03f05924c46057930f864e4c36403893310c14c2e23886410076120a3f7c0af10121fbc4508482a613202c983c90f11ad4c16238864b008e120a981c5330e654c0601c829301114bfe01780270a024bf635984e49097237c42552fb8b3e1cca97cc79b0e654bde38186b30da14bd603492f385fe4b9a978c5a309c902be04f80aea5df011c976c28d25d7018c04452e98e921d82973c0a101854b9631a8277044d4b8e2b6872511924b8649b8918915324c445452df86f621a496ec93b10e94b6e03480c2a5b3114c3b992caa5af201496ac931102105860b08388a5a724c441852d1906624cc40952cf920e237c40652cd8a5215b2965c5ff0f8d4b261398388a58f11341e852c5889a1dfc1e652c38a1a0322960c6f3257f09ec33c4e059c0a19fc68152bd84e619ca349c2730d26127433a42b7828215f2153c2b7054e0e2295dc62b0cb9092e121824b00612d661c6839716b1) (ReplayFast.packedGroup 6 0x23de46f8940911f237c44748db921e24fa3f6c9230fd9234e49188f6915b248c45648479262211a3f4c9310fd122ce498890a916324c446d472592421c92457c91f0e49220648d872490fb247439246b191fa1ac243dc8fb0d611656469859489a322cc268487791621342423c8af09a10e8644083a086f721f41bd484590f60dea40ec87706f5087e422821e9037211c10f40ed903603b23f5c81d01d900463f580108fe71fcc00847ed8fda00423f4c7e900214b6e27a80a125b54fd6026848ca76f0d2c9db53c78a724fd2662c0a91989061e0548186830702a40c14189815206220c5c0a9031512b623b84ac894b11dc25252c3814e4b0a064c0a701912d661cc8b58830b02a40c2453d88f214f205dc0a5017512ae23b84aa894f11dc253463988f618e2244c4750911124623a8490891f11d4247448d88ea123294ac4752529122e23a848a886f10d421b537b8a7e175a46ec90f11b94b8604f818f01ce4f1c05952dd871205941b18122a537227c3fe52998cca1cca94ac0590aae1242948c50509c93e162cd8f849cb7029c72d527589aa175a488c8df122149ce23a84c3091945c63d986e2a243015412940c380d2028423987fd102622ac04380890182030c24b8135087a097c88947ef80820b5432587ee80e301bc03851158ca61a7a858c09f216101c60388388a2272b5c043839b25b9443e28485970c461832859c9030d8542b602090aca16300d485648039126200a856c5171172201c056503f80c62b5a7e4c37b0e4a4b8443b425985660e22128c259003209427dac5330b513e162cc87329e3349cc27884f3253121fe1bd889b10fd20ce49988329a0f012c15a825882ef05dc8dc84f51a0e402a778c2d11e693b0614c808a9c1b1ff4403c933100d240623c84e4911b0b448d1445d88ea01642464177a372341c0bb84f109ea40c20bbc17701b61172266c4cd0332067c7ce44cd9f5a06447e1445da37213d42798d07099a3c640bb84e70996037c22e87a91d820b3c3c686c5120224cc430888d0e0e117c1968ef10342383414c8eee9de33baca148e2c911b0c744464ec19de2068481e445d831a18942cb8ec127e2175c0f6845c9f0729e454687d315093c660c68ef3032a066c0d08fc91f6a40fc05481e92855131e02284c9098e151c2de848111af235c48788a2899b05dc06d84cc90cb165c2eb44cda37213d427981771a0e40dc18e84e701be13347788e33059a117c68490450e0e219410081f7181521964328ec10f5240f43c78c48899b46e468384cc88bb1d3c3d2872f08b9133627a84cc9d8318942cb937b27e1133616784cd1dc13afe75f8f9103323c6275fc1950342448272dc1e52855390e3be87c69c331e443624d09806a0a64057930d0659341e0698176920b341c67b87d31a1123be9868328911b0bc4697486788960f32432c20928a120862ad873326be11ec2724763875a1d8a0bbd1b909d205dc919445d8afe1ef43054177a37213d4274902b019605da22cc92911dd05de8dc84f109d205dc0f891c682ef46e40bb80a709e213a4066845d031a208422c8e19032a066c72d942b1c852086410929103423dfa410c18d10423df40cc819f1e2650947814821831a06540cd81a128d5116622f818d014e11647bf81950336443ca1590ac88b3029c41084e70c46165ca258458904306347c181950336444ca1590b088b3116427384cb0f1a1b14a148909104220c644988669043063422c80a7063a0ca419682f705020a340648f27003e004c010807700ea06141c48f1305e2064412783631e05117606691b909d2116422e8e191d7e133626684cb0f1a502222ed1b908be13a422c80a7063a139c266845d1f0602c440688df10ca0ca419682f705020a34064927522dd11762748459014e0c7427384cb0f1a50a43628901120a24cc4878861111a0ca419682f705020a3406494271e4d116616791ca82ef029c27984f109d21334265929b1f0a4a640f8940b252a05dc0c681950336519a0bbc4cb09d213cc94d82cf1f0a139c278929903e203347608035015e203446f88091246208440389330ffa2014498883110ca50a4266940b252a029c18e817706520cb417b8281051a032493a917082ef13c427984e92532188c03184f5099a132422b845d07b611641f6911502ee05e414380e7010a42cc0a781bf042d445688a81af198a085ca3380e5029e043aa37c29925d5246648c8724a8db013c0d880f1025551ae8869425215551a60108252908723844215467a22a50ac859537b8bae1d3c9bd5465808219043f754638f7a1ccaa30c5b928bf235445c481f920224cc45c408d9266207a045c08d0002022aa2ec05d289d516e23a85d50aae1544a2954598e0e149a70bc03d006e385aa2bc9231041232e49488caa8ab09c418953f18b2e4fc2a29c4e526bf1aec35c8732a4eb004c01082f104a549ce944927509ee49ca944c4ed09d64a22461d35f118551461788d1ca6f7165c9bd8610a89f0a64044544d829e0492a25c7c10c2151264b982011319511e22594458ef20f2aa21c47b0e65510630d85baa87f0eac237543d82ce0e22a1dc53f0b79203e449880ea873058c09254379052215a46ac93311a921e643c837aa84f004c0109426a86b165c30854318c4650c2a19c4ef204150c60e185970c22175c2ec87bd285f)) (q (ReplayFast.packedGroup 6 0x568e382850d0df156862768516ab3f55bc96d559d80c6566e4629599915a246aacbc61f0a25565629e94f4ab2722a43ff858aab231164465865d0e4615b2ac7c4d727f2182c22987c4aaf355e4129458b80c6161c2c5558d90a221baa9ed53d2851213e14e884f0ca1562e26f86d0ab1306bc2ce85d6ab0f0bdc96d484f91be213aac2c4df0bad560e02781c9017556062ae9470aaff06c4a14557daad61452a45d48b0ff5134626893070b6d55ee0d481e9285155e610c8010a9eb1b5c368877529e955de16a91a2aaeb1adc35a85572ae715443995571a91622daab7c819118155b642388b6aad7200c46055698022559e3f5881caab3556424c5565a88a062a456c8ad1175558e9f380acaac31b0c967d2cf015d557e9f380aeaabb163443b555b807a02baaacc67f25d5217e96a885eaaaf140c2545555803e026aaa9c6b30df508f624188a5114e212c401823d00160222992c4b1264955462619324aa9f1e1c36a554d8ef20f32aa5c8030111552643f892eaa8f09d4113544d80d213d406053f580761204a2680868b17162c2c4803b092e021c09a93f4a89b14fca2653f58902120c24b84990a8a18ac97144bb89764fd2aa2c2ff0189550e0c4944703094bce27d92f2aa830e1c189553f8efe113622687c4aa7b112c0c454b3808a52caa9dc64b2a6d54e60a48580aa6f1a9c361553589ee211aa99d4fb016554c6186830f071154be2a994f6aa5b14e42bf4ca78646329aa95c1b501e20622a94c50b09c9549e27281890f020f2aa92c7fd100e509aa15c0f3273315cc29e407790d20d5a03ac07500ee0e22462c4f3285522be46288ae919314a42b6854d27322322a91c02104a9548643f88d0aa1311dca84551f82be0e22a8ec07d0711546e06092d70159546635992f181524bc2a8bc5db288e0622a8ac29325d5544e02e8086aa230104320950fa9f602b249fc505127d543630d85b6aa170b9c02880baaa131acc9485507815a208c4055505859202baa81c74d27c5247e0eb891ea9f353e496d550189f2075c06254ff82461d4c092449589e6195c24a54fd80820b2432380af29f74ef424154f99026201c05754f78d6e53d635a8732a9e7048c092875306e153c6073818f11f953be24c82f70ca61be2a76c7870b6d53ae2d39428a5f313942ec86b725f153a67c287330d6e1392a6ec7010d665372a73c47509c9539638c86d0a9c713e498f54e185020222a05c6b30a0a1c04a0554b989f252e2a6fc02b04a552fe164828d224352fc81f412da2420dca093c12d002e049aa6ed36f2995536e164828d29b3508c7068ad6a9af0b1405754d5806a0a4ca4c929b15ad534e0f280c8a9a3169439954cf8c56098c32e8743299b23b446f8650a9971b3c480c79b0f2a3e144808732a9930794a3a54c780aa094c0158124a98b1124a2254c383a252260c79488a9471acc16e94a2a9830b2497794bf9c1a508aa5ec19d0a8e2482a5dc89f0ffe525ea4b9422a973075c06054b78b421ccaa5ac807016512ce25993f4a967151c24054b18a6e18042be54af874a0dcaa56c059092152ae0fb80c88f9711343bf87ca90fb1944473887ca953135c36848f191e22112a53c7870b79529635994a38e0a1b42a3cc4fb28f1528635987010da1527e14c8089253612020b0c16902c152762bc814ca937203c05654998c8e120aa4bc041207e08cc24154958daa1d3c24848ab9156201c05654938e9e1e9aa48c8a90ff5523e38686d0a91b039c0c9817490cf1e0c43341478286051c018548ba5aa0302a44c0e702e9521e0f381890796511439787270aca176aa42c63d22251afe35f85bca907199c25252f18a124bc2a40c043022651fe29f8490a8fb1e2c362547ba536120aa18c509286151e602e92f2a6df088c9b7547791ca23b2a3ac1a9285151ce1108030a8e31554399546b833a00f4059546780ae1242970c1a925c151960ec887ea5bb015496e544b8b1a039c0bc542b8cae1262445c88b077950a60788184a84f00d4056542580ae1564248540b8cce1be2a04c591123d501602e80c0a8070b44a1153cf82ba05941c453bf8a0a129a9b7c6630c714c7e02e92e6a637141c03c80c8a5c303c40925289815e00049735113843e2112858c77f089a0f2a78cc2ff25b53bc60eb88fd0012030272dc02b0245250635382ff0dc524fe33384a8927701e4449493780ba201496a92e69267087c43e4931806a444a494c0a72809248e376931e9243027c9df491f807a4b8248ec4e92161246e274851692330b3c778491588e25192487c73b26dd1fbe23887ee8573012415c490b8a12512a47ec0a3279d23ee3a9931a890311c4240448588e2121223fc47108fd120e238848282f3028c0bc449588e6125224cc473093105d60518174818b028406240bf814202fa060c0a10181125e2398496815b027c05640b1813e02c2059c09f016523860d48e5a91373c64274928891271414a01481b9136206a445c89b1115217644d885c905f226c41748819252220243cc92910f11fce44987f29123224c44848199126206243bc93310ed00464998010909324cc42448cf91c2233a462c8e1118920ee470883a843f245410f48e7922a239a472c9371231165649b85948fd724dc3f548df926e2392442c937110920de49b883681db24ec076483d927620f21d0c8df0741) (q (ReplayFast.packedGroup 6 0xd440a7950720f15be61028976aa0f00f4073818f2a0e043ab7bc1931e292abeb7b85b10b662abab7bc9930b5e26aab35c47708f259aa9f0c3ad27c14eee9dd88c4adeb57cc45b56f388be1e3c3f2559fab3e246ab78c327072a0ca2b77c2cd034202c2a82c03f2a091e7e3cf8732addb0a34164832cadd7187cb5f40e981d204c40ba56e9a8f20bfc42f56e7a5aa58f2b2dc4f92cb5217e42f8326adc70144b7156e589ba1bfab71c2e301755b86ab5851aad97018cb65891aad7b0a0498946df80f222fcb5e8911099e1b7ab6fc0691189517ea2f85baaadb55b4289548ba916021ab6ec05d006a145c45c88b71176201c96a87ff284e0304043818d2db707440a78216adb3111c28587c8adaf03c4a3a85a5198a5b56a7f855f02495b4e3eb8daca8d3004ca34551580725452b68c4f32d255b3e03984a8ad9b13bc02e85172d9755ac04456c98a2e55ac56b5491923655ac81f52eb80c64baca4888c4ad8f03d40f1818486df0e941b756c586ce093ab61c2a30442093ab60c0ef02be04a2b5fd3e92bc95af628388bf116e244445885ef0bda07442b580c9095a0bdc32986e4ad77080c06456b98c3213ac28c56b788d61c62b5ac4ed09d649a2b59c39306b55ac627696afa9664fbcacb56ad887621fab55c2632d4d5aa6015822125b95a9e315865ead4b10643d456a38a1a01e433584a8aab300ec45c88b71176227c45487ff2ab2120ab50c4ed0a315a7e105950aabe713d4af9569d896a149c2fc948290fb1a9c357887cac6f1accad48e4309c958aeb159636ad370b9ca5054ef80d24b5445494ef25cd0ede1a883b70f0e10aab4cc03b0901580e0208480a8ef18ac32086ab28ee4aeaaf9c8a925aa01a4af980c10ad6580ab4bc05d2bce08cc56b54d580ba5352b4ac4df0d92176ab49c06309315a4616880aea6f706349bd568f85a2506aa4dc1490af92366257848e8e3b16eca4d88d88a9f1d3c2b1446788ce0d3a2a5c54f0e3a152a674c39119d15a3609e92ccad1700d4b3d551d80f65472b44c03d015a5a1e9f3891aad0b3bc4402543f868e50fab41c05d09de201440492d50ffe4b9c06080892c8e5a06098843d04be0e6c9a9567f97ea301c1ea8be2acfb014c248567b80ba13bcb3cd57d010d59deab78518aceb13cc24b5673805600640945671a6f20a72464c5eb11911536294854cacbf0f2c0c454d7917a14525a7c80729ad2c66b2f8b19020e2d3a6b4d3e901592d3e0828d6896332d3c58c529188ee4a425b5c683050e21d25a7cb4f021a2daab37c62b1f9159b603c8507094d520e2829482acd705042bf56698026548ab33c055025259960158254acc71a6415e404d809a1242b30c4f52be5597e58c8bdb02163012b2ec4ef0a29596e0eb9404acb3066c056565785a602cab2ac1cb024d594e2e6874f0f4559462ff84530f9107360e680baaaaf15fcaab857cac9f0e7c0988878ac7f0fbc1fa83e31ab134366868d0f176a0f545dc4d0f9a1a0f641ef8d0e9a2b0174a4580889a1b2edc68683eb1a294526166934523293d567aa8f61ac7e3d827aacf55268a3cca7aad1491ea959361ef890eac9700eca3d9646ac9306fc2ac80570255591e01d8086ac8b0104057564389de4b9ab20c4ef27e701749f992e6ac7f0b448a4563d916e145a778d2d325aa13e4778563b900e58e645c8516ac6f19042415635851e0a34725550f8082543ab11c145006147b633584aca293588c8f682d32291588e16682c922a93d86b118f61058e3cbab19c05d017d58c605a82f50096038a062c4ef018958be024804f01c536361fc83df1b192fde6208be507c22fdab16c4ef0a2d58ae9f78516ac53145c02295e0ac4f0f8461b562585320a3c739562385a20b2c1678f20ac431fdc49c561f80824f34240561d8072586e02e8088ac3301ec254561780ba56c2b0ac0550245527e01d949eac274b5496d5611a5a223f2b07c0710135583615a80e2ac17339c6e686831ba9582640280aeac0f1a9c2768846ac0b07442b585f0ac0707443065601832e16340ba55ff8b0e13ac43b55fd9012201c45088b90902145429f86170bb957ee2779404abf301a424c55f78f6617baa03d407016557d60d78cc4abe701a424b55f18b4607a430655efa896044c1f085bcabdb1e442de548d8b1a5232448c89111b157ae24095e991ae16e2a43d4870309579e01a805d263e030456b8087087a04c418f825f1261579601e819d0159578e0318496abc34fbc24055df832e577602080ac8d7f11c40208547033a02b440288091016211c45093070d7e1212aedc2630cfe0a7aaecc7c90f860df43938760abaf09ec33955d5826a0e440ab8825104e4ce4435856d0e3a0d62ae9c223088e11bc1a38252aba3168c0c355cf806209d41c455cd8262056aae5c7750eee1392ae4c67d2575571e009802104ad571625b8073127d570e0e185d6aac300fc3219560ab831cec3ac55bf88820f32adec73f072e0fb49da55bb88a21bbc18b45698e4e1cac2fc85689ba71ba43e44dcfa7ee1f126e5c13119d3042c0ab4ce59b9633a4672867d19c5372e6e786830d02372a6e7cdd30cfe373aadcc4eb2b6f144c9dc85ecab6b132cad9c8bb0a2d56c627785172ade4b9aad7c6b30da556b63b987c6ab571c2c29354418b0e5102ad4c5970a121392ad3c05924e5569601f82d5015d) (ReplayFast.packedGroup 6 0x53ccae987328777188c10b433f91064d02075caff15ed027604e80eb067e25d41058209083a19344f6834515990cfe27180a504920cf419f82ef083e10744c793b70d9d03ae075809d2e062abc4ec8975129a27a4105820903ee27944d98437072e04c41dd8407112e20a4415815a880f11843268523080d0eee1e983ba81d724f40fb80eb013a2264b81493d813a5c0c4c7809911333a04415c03500ba549404447ab8ea64cd21ddc9b309c202a426c90df233a5c041eb861110e62782075c0df01ba01fcb818aaf015203ac30b821504164f2c3d5898b128e25dc09883970f76056c1e987f51132118416490df238608fcb8084ef2d7e188c8e740eb81ba0eec10480eb09c61eec21086d52dfd1eee8c68409859a46721ddcaaf09c6085c4bb918d059a0b448ce91d5082a1b5204ec3bb013a1024b8147ab8406082c21b898a8c9b540c9ba40eb942a03ac5064409a386463406e8e81284e201c45c962c87770274197c0e1231902761408407013a0c7405280a7131e2a6c1048a6f06460c945188a11062a107438182f0813b0a0420380df063a5c0c55780a9014e148c4d28963041229fc1918325065e28ec18a83bb006a0a6404e9105096a446a203c015004e101c16282c904a644c2203d7030162201c45c83fdac5a470a1ddc31d014a28744d28963083a082c10481f707360bac5638a7f139208a4ae6832315ba20ac51d88512bb62bb4379933a865f4b6c7408813006a52d2099c44308dd03a6516820912f902fe25a893e813b5c0c059880525aa4b4c04e800b001e02fc0e88ef109c2029c09980e904b6086c12e826522624b9c8e8824909f625d44ee91d704160cbc485831081d30274b8180b3100a4b54969800b001e02fc07481d506a204cc1dd839710f2221c059880711725c0c203845f231a03848e184ef07f9101e8ce83bd2e2210743b689aa87fb117c8c680e10a2e470a1ddc3970166201407492d525a6002c00780bf03aa3bc44049457101a223c270817909921634973826526ae20940ab81130a7e47448e786230baa4d743c383fd233904ce4bb820b142a03ae3ee87df144a28843a893e2817f5c2c0ba409d816620244029703155e02fc075894f12ee04cc2098409141a10c4b7d809d00ba019c07483970c7d0ee6412815a813b251404e87ed01ce08fe898836720f103a696992d501d104ce0758977128a2abc4a780b310122014b8180a9013a437c8ce8ef123a208245068397026628241dc81f7136a04c40b987ed00ba101a099c4e109b221cc545813281d702cc406888f2e060d4427180eb047e115c1a08411233a46341ff83bb0f0e0bfc36791d70e0208249b18215134d08fe07580bf047e0b94898463fa6a2056a11fc23f131603ac05f919d22620b7422f918c847f03ac05f80b32262107419f880d05ba46748c6823f08be0eea203c15b00ce4d421ddd3ff065108feb8182ff23ae117c4f28a7b14fe1c049b191d30d062a0a075c0b3014a03ac1788341068a269440297030152437c8ce91d51de2474411f83bb239e1e4457d43bb89c20eec3a986230ba90eee9f1938e86630ea41b9423f900a5c0c05490df1de247443a8823f0f4a174427084d90ee607dc308423f89c213643d5877303ee04ce105861081d304cc07440eb817e02ccb8180a5014e0f4cb888411083a101c4c580eb05de09244ba863f131626ac4d2898708621db436c823f0646463211fc805015225f486f83bd06623bc444289af127a1eea075c2db226102fe059880d10960d440528229047202fcb8880eb082210744c583bb0c9a08fc27182df0d9e475c8c68701051e474a326c0a70db2475416f863fa31a0c54191897c8777029435e823f85de0d144d240eb817e25dcb888a2501d6104c50687db27c62882075c413141a1d343ed8a20817f02cc406884b06a208fc11c8229017e25dc1508a210d0603ac114801523a619348eb94a106ee4754090864b092246aa075d70301660d44406884b047208fc05f8aaf129e0e6c11482a12df62884341873712ee251440292d325aa20240548015014e1b648ce864d06e20ddc1bf837d074603ec09083c9063628342488a09140228a48d583bb04be0c8c31f80ea8c9b138c00a87530ea2124436a91ab0c964752150c3a90e9a0dc205fc0a9017e437a130c4f529dd02fe11484e3014a0bcc059880d10960d4411f82eb068a1b3c3a8837701f60dc41d4838b0f0e0c7411c880525a64b5444788092e062abc04e8015233a0ff41dd83b9134a048424891ab08e21934323863f01d6097c13080bf02e61fb2075c7ff013a03ac4b39513054103ae075805d00ca4d440ac40eb8fda03a40758fc8ae23108420f8976ae1f107c2ed4409883a1024504570d90f2215c18240e9826203a4b85c4c901810cfe27180a5074a092417582f306e20cfc3a886ceae131d4c0909376ae0f10049be5507831e437a557d507023e047455780a51e7a470c05490df09c208442eb91cf032e187c4cc57058422175ab81c0a71fd55c060538feb03ae4742b7cc4e10c4e175a557c0a71fd603848c6814f2a0e058c07084e1023a047c10885d72df6083c0528f3d1d02473c01a805d032e2abc056898b10120c943ff8084955f065c4cc96f9155e107c56689a4adff463416891d4aa0f029479e80a92a0e437ab7ec7a10da55bee05490deaa0f)))) (q (q (ReplayFast.packedGroup 6 0x15daad1c1a92dad55fe27e969c935f4e6c4d7528989de4a22687d63f1a1d247e2c8891e9b970e446e5556185aa5582abdc4ed2b2d55de0229658a2930f4c8a4534585a24d12aa5c30b2b4554ee0239498aa6b00e4a4c549d80f65272a5ec4712979549602496c0aa2f012cb6154ef89ea57e2a6bc67f2d55531639d96b2a3db14148f654b587265702a25c1932895241e33f8906a16742cc241547388265c224bbc41512ed5166029848ea8a705049e0536f8d724dbaa21d3d90a2d50b63f487fb011104b60968250a7bf167494853d9a7de120a9ddd3bb01354f2e16286d4a79316740d785d8a7774f5435153b788860c629d7c72b0ec12ba63d08ae8a75b120c9c8d3ef2b414dfe2c386190dba5ae49dc85eea6fb1fb440a4577828215dcb6a537ba9fe157a9b9d3cf02454d76024816325c14d269c886f4a677165c97ac6230bad49ce02a96c49f93580c9bd95dc9eab11c44904efb80a602ea583c1b528592bfe031964695f713a4b494aed859654ea574c59d0372176a572c1ad0782079c0c14ae183d2168c0d6818495bb01a427a93bb25e92b3617f9312957f4ef4a354aaf87661d82554c2eb29412a5628184e495170bdc98f4a83913a229c96a88032bcd29ee706808a926310f412f8131126129be2e184e494cb51141e586b70da52456168891494a3139451bc479288528c62809458945b0a644e3930a94530724078859d2a2e55fa512c1b101e24fd2510c2e70da928762648514943300e450ac28d2d9528463a5875c941b09843fd4a0988ea15442e09452940b12e422e44f188e6161c278884694031be437b84530d764b2a4fdc05724e527c62d1957a93db12e4ad549e9897212324f2c5b909d64c1ca6b4867852600e4b66417f82fe219a4f0c28d2d992776a59815693b313e406049c9809e02ea4e3d54b114d26ee2c395348dfb1034a6246f78dfa135c37b49b581e2060a4d9c47700fa51ca4d7c7c926b2111c214499d8e8a0d624b1c5e32d19257e3a9811f160d225e202933290e74ce449a44d989c6136405393d90629108e09a8156880f220c434433988460ce44f8834b15b90ce64b18ae1073a108c2038a1915ba0d3419c8a7b146e1f6c3ef87d50866097c5728abf15d24b6443989c714ca0f5c4b18ae108460c74108846112be593c44b496395ba540c5288423063a101c50c834b069a0ce44f88a7b146e0e5450283e90866258c572898b8e820d5c43593ac92c71d243ae86951529108e20384e3014a005400e80a708461b4436a896315c2261c3a493d50eba1a5438593c892c7027452884e3080e108c3688a1912c62afc105898b07ea26724b1c09d0fbe1f4c53d8ae910e62994104896293170e4c39d80a5014e149410182110416038c4e3895f133a01fc098864d820a4ebc0aa4423880e009c00a8423013a095a211c09d014a101c50c8f55084629ec3268405083629944b1c99d14a202a400a8025041e08044af8123138e04140b890488c9b108c53d864d136a2b82326c42314f6101c50c80a5004e00544b383ad2a0646343b082570e4e3d543268a37063e258a326c0a9088608241e8842a8847101c50c8027002a108c570950304ae1934192896393e2261c56e4423880e286405487df0faa2b7455f8ae9040621cc9bf820b138e299451b899d06424f7a203c96314f6101c57089b3135e0294211898b05dd108e211898b8d9a2b72211cadd135e258c53d840715c2108c05280a70fbe2afc292960d0e35108e0528add0d9a27ec177440792c629ec4d780a9014a009c00a8025014e540c528898b080e4ba49ea842306fe0df41d8895f133a048c18889f104aa041451b82ef06461e84844904b032e3bea203c96314f6540c528838d080e26bc05480a5004e00540538ae515ba261c4f8825505de26ec3ae93190eca1c9c3a5895f06fe0df455483d1062256f45148a3710d60c8c9d649bb814a005400e80a70d2a1c2c071809b04221f7455f498baa06138c0528027002a0bc41758255083a0ec434b92e90d9d258e4d784e3014a009c00a896313162b844b383ad264e1d843a589bb05e20bac367869704a926ee5548ae514a213840548015004a100c20b8a65133a04ac2ed85b5021a41541008171138d262e4c58419136b085457287d9157d262e4b189af014a009c00a82eb26fa095410a8a65287e111c4c54963935e5c1c1d1841114ca11bc22382151315101e1e9840714f608249be899d14ca0f7c4b14407935e101c5289503136a2b82203c3d5080d26d605283d305e22b7436689b38fb62b924d7c34515b9263e3a0835893172ba455f84e1015213641048201133a271c30881710bca44624c3c697264125de1d189758ea20dc24b3c3ad25d1258e04e8a50880f0fb4532840715c9253e89495771e6925363a4875c928b1db41df493f88a21f2249ec44907a11936052934905de286221bc4490df5107601380152a064c8412a440781521034999409d814a027479e423f832a066c829409d883a101c04e818d2a065bec0c781950c9a10dc8ce87a1047e226616a91d48c9b13842ec8203042a26ea21bc09d2df60654a818407233a107c4da8a2104064dca20ec0a921be02740cb91ce880f0274b7d8197032a07440c68aaf233a5c048e793f1083e13642708015004a188c9f882170c2218342eb8751074610549ca87730a62) (ReplayFast.packedGroup 6 0x5fd627d81bd00825fcc0789429031207440fd840b024e14fc240889d25aa030402e8e64afe744ccbf8c19721915fbe16283fd008211c404f971f1fe613ec89c822f04663a24bbfc16f1a2a5dfc87257ed80565fb2afccfb7032e3f62afbc4fb0b22075cafb416f80ba3454044816f2bf15fb600c8124afd7102c65d571f8e1a5c7abb7c7a12d294d96329976e92c753bcb30944d25b609ac95d936512c55fa6a818254afcf120429f94c6860f0c1c1848388afcb45b4a5e9064afc71d8435157e181ee1ccabefca1107695f7697487610e96176aa23cb072a56511c99b43fd81a20ff2886c1a1032a4432bedc5a909c95f2e0d497caace30e74b3854838c3a144a967d2cf0d8d4c5633394832c321bd49a49314a73f10a49cf8424afb313e442357d7a60e16f2255c07309551c2616a913087fb3fac38480e10082190424188a111760ff2384c70923a55f56a8e857909595f4e3c397d18c4e1762360c6a70d81522e02e948aaf93161c2db57438c9619048bb4931ae865682384cfeb12621c22bd7c3672f915eae015801902555a5e3fe88132bcd24c606e867b008224c42778e812c5a22e445b88bb113e4b543ff9697090524c607091c28e1324c4bd78931008202bc40388b92f565e8c81b97bf0e1211ac16d971b0a363474a0dc7dd283524c6be88041126202babe8c0dd01c20104bde8ebaaf9f0b5c8ce57cd899e16dabe5c0f125b95f26bbc9272af8f165caf957c59f562afc81757c3a8463834a8956c38b3a5b1cb6157c185b656f2b61c1bf00aa02a42ce947501e25b0abdfc04120165c743c6941a8997132c36257bd89de5c6a967c041259d5eee02e808905020d3c17b92e709f2471abdcd2d50ffe579abdbc2f7069d5ed6a68818aaf6714fcaf0d5e10a2d5ec606e8e80af5f1fbc7eb57ad8ea20942bd5c0e1205524c6070867b12615ea60e882169263010440487ff00ba022404387ef100a4b5418e91c309de0304498931eaf4f201c44f8fc8a77b01042ea85d90a7e06349de41b98b3a06e42ec573b86ce5cea99bc1b5266d5e960c780ac82ef05dc8c6578baf1615f2bd1c4ed2e3529ee1468a7b2a0905de0bb91c2a8330b24168917882ef5e3c02091d505a25a44b8d961f2abe203440384eb2d1e14fc9ff88b90a3616bc30b878702ee47440f8931b05ee50620bbd2772f2e05dabd0c1af2e715e7e22084052889087e133821ea80f06743c59406aebb5d740435409a15e4a5ca049110af3b0a64975579b88f6088c018458f8d5e163c42357998d0630f2987d30f2d215e36276978caabf557c48d54cf808258aaa5dc8b9117652eca675797838a177243ec6ad10f95e563468714969f010448d88b9169e094ab85c4f72e155e4e311859712155e4628581f10191240e35394b312063862bc7c0cb1e795e3635386e0af1714c409248d7a966235c2dcc58d0a8e064c2dc57898c3e146abc3c8d1105e2772494c30f12514cfe483933f13b95db6031803b0112578c24c8aff026a5db2bc2c1e52be95e0e4af83730ea2177240fc81f0d8d5e063c385dcaeff0744583577d8a620adc091577b88e222a42c58846aef300acb0a57778d4e13cc42357758d4e13cc43b52e38a8a1504971574186ce071c02881270256053c015808b05025d02bb9c4470f9150060db859d017650042ed5771807658aabb7c2f70ded1e063c083ceae2b13a4a678514ad2719bc25654cf80c613a401d88b9116e22ecb8a889f11521ffcb4c84832d26533c044576da59a4d944835401858a5002bb5c2230c715d5e0519756aed3199c25648af8a5222bc2a65767859e1e44bb2c6a70d895d8e3de8784aec304acbafc02b04ad5d7607f87e8a99b18aca66865cae23028cb88575b91ca23b4483575991d65d16492875882cf059cba257578b1a581aaa0c3852a815d569829142aea703d401857518d4e465aba7c0452c555d363418deeae97246c9f7d3ef2a755d2615882a3071106ce0d98188ae8f0c941908cb0ae8b0d8cb0a55b582be03bc0a650b3a60a011c32582cb114256d4859570f88920c4aac1c30f263538661678e18945351b40d8859d2b065c3c5145743ac0e22daba0c2e324e509661528258a66f16742ed46698cd24cdab9fc88510395cf607881b102495cee07881b32c295ce62ce8186ae17028cb855737836226d2b9ac04b05dd552e359954aaa571674a9554df802e537a155c2ab06c60942b99c2d3225d4c2698480b2ae6311ac216572f89be1b4ab96c1e5030d5a5636b96950da957a62a395e929655cae298855ea77b02cc9de8480ae4b5c9489d57298b1a161c730572789da13ac959572585a64692b91c19b233d5c8616f971f8f421b5a55fcabf29655c76020971baabe145ab8cc2df2df95c5e27995e2ae2b13a4b89c0632ab15c46275970b8b22211ab84c70d0dad5c1e50e85ba827f050c09f9614a53701541288257050200acb0a812b029e14fc045929b2d315c0e07881b300aa0d9c09554d18b4e5342b80c8072d895bfe24096fba7de146ab6bc4df0da95b1645c96b8ad87079c4d992dcad831314254424f803600bc12756b386be0942b55d4f70da95a7626b86d4acb322ecb5c563f82920e22aa5c6672a95583632393acabf31fa43fd55d38f4207149f8517189ee45c29ecc04127b2246aae0d3ef2d7156f61b38250a6ff132c9bf4577828a)) (q (ReplayFast.packedGroup 6 0x5bebbd8ea12fba08bc0b750e59cf20b4c732416fa97a05bc74194bd07fa0c74b918921808211c44904a8b805606120b7c2c51d4201040b78a8b015a201c45c94a52b423a2a545c19b1cf105be75082c50e1a03b436b94a50f3605bc1578251272a5eec1b9416f858a5294020816f275a5c92117d77b1d425f743869721297a11ac76194bd058a1c340208471013e0174545818d21ca120c24081070202544cb2087fd05ee00441a7822f055e44cabeecfe92fba388c16297e3284e5fae40388b9294a58cabf3d5a120215f8e0cd8fe2afbb52f481797c78e1a5c82bddc34f2e670dfcb99577b81da41e2545c4ef1056509c1408805069e4b54545571585ee0a04b8a54bb81da3eaaa4bc4e90a2a13a4020809f117222dc45d8807113e1ffca4b94bb09061204bbd97b98e86150443e425daf860174b0d839b2eba08b412e4921aa1e248405688090ffe20143a1809f00ba20aca89975d0466054c12e50e580ba227445388a125aa200c45d90e4af6f041c24040ed81ba03b242ec8f510ba0c12bd4c4ff0c425f1abbfc1a11d3503b607080ecae670df418d40ed81da470a532c39b00ba4c7c060825f14c95c5610a834e81db3fac07680fb25fe3a02b83c61f0c3a3b323d6c7ad03095bee01580192ce608140955697a9ea03cc87e568185be1b5c3ce94f4a5eb165c0df92f4a61301040d093092a5559662a681350555592e4178156aa571e3ca2054dd89be176aa08c4ed208518b602097bc84bb0974316884ea5ff508c020968294cb04c421e935291870ff476442ab9186055a076d1d301ba3a8438682c514ca015415797092b16094c15597ad0442088c07692ff282103b616280ed1d422994a6e8feb1d02010405680fb2d06470aa6ec2af2e125eb4155916f0e1a06340ca81a100aa094c110958b29ba43843d69428a9bb01541298223044200bc01394df2b165374a7497dd0aa61a7435190fd093a19e2532c0e101da0b4c7508feb0082299405688072e663994277969694cb1c3416983d3058a06540d090c9226654ac583844b14c958cead08ff4ab2b1e3c2df5411afc64ba425a929b8cf21a72432c62110c9490607881a9024503b607080eca2ab167c30a50fdab165652750c3fd23a92a0e25b84a681db03740764137adf6120a076c137234204dc076900b1d360abc16292331d421c34277804121fa2a0c0c680ad100a4b5498f82f704120d3a541c2c5045248cc02097e709de2a0a87ec14f041e5edcb204ea187fa468a076c13724663f8c0768e7909de03ec020805d02de120cb25889d114e4b54401931f01825a04b0d416f858a13bc02094a52e4a5684b6688b7117608ccbdc40ed89de0ff4020831d22aa3a8402e80ed0906592c44e88a711424b5440188bb263e0304b0d825f087a04c4148887910ae568418240ed89de03ec0208471013e08bc119882b2c3605bc07687ff21fa22ec4f896b9248104de09b9411058a06f41b3929b1d8d504616283671fa70abc1284137826e01047f88fd3090639b48e450e5aa2613bcb2e80c1029e185cbd44fd3a3923a1c020917704665b3241ac7a10da904de09b80410906229c401889d25aa0b14a87846b106a3f4c386971f21ca47140cb90dd1cfe27c4bdd50e5914222ec4538803058a0104b2e90e505ee0d3c140961b2397187c74150e589de227496a931f1d013f4e1fe91cb1cdb228445d962c906b543c0208483114222ec1628e6d1fd25c7c7f681972d723ee44f88fee8aeb15d43064137858a03ec1fe883522de50447e982c522de139c07d83fd0082027c09b822f0466439474485ab01db11c402e80ed01121ff444f80110a561202a08c2c51cda45be38694a89cdb0ff47f9483588d606f416280fb07fa010441a80ad100e22e4b1996591fa61c3436b87871cda08cc41597149cdb01040568807117239b402080ad100e22e4405930710121ffc40292d51056544ca088281029e07441a7821705ee185c98f965d099216ec8b64fd3808202b47e98e732d0645bab2cc041015a201c45c880b260e0b147f9870d0dae1e1c7f68fe90c3e5c1ab19c2c507fa5c7c7f981371fa708cc4158e88906b11ac0de82c501f60ff402097ef106a3f4c872870d0dae562cb19822f046659640789429031207440fd840b024e14fc240889d114e228496a880311765044b8ace7f2bf23a0ab2cd7f9008211c404f805d01121ff43ff889f002222ec240852b2cb2065c2d8965d21b959668e284ef01d958ce02083fd21ca1c3416286d72b1611ac0de97f301e250a40c481d103f6102c093853f0902227445388a125aa200c45d94111cdb39b473895f98c3e5972a08c05d2c66022417b8281069d439689c823323ba472c744819700ba439404489f10ffe59648f14fdfa5aa4c7a7e9c2c5037a0ff47f9870d0dae562c7e9823704663fa47f6861f032e3ee407894292d8e2b940c48203054e5faa7e9cfdf1c423f547ec95f90d66187c4f880f12e2a2b947e995ad282120d616283fd008211c404f971f1fe604dc117823323963a24277977e826f0ff48bc40ed80ba02243fe80111a2a05bc09b81a301da20d2bf7c2c5037a0ff402086d92fde3fac27d91d50e1a1b5cac597f5045e08ccbfb89f101e250a4b63939b15ca074468a8e85054e1ecc68257f7808211c404f97f72ff3394c0cb8e82afef13ec0b796cd21b9) (q (ReplayFast.packedGroup 6 0x627ec4f8bd907f6359ac4fc3e507c62fb2c34c6270a4d61262198431195d340e3ea8d029c0f612470398691b8550b62398063285962760e1950ab0f301e4bc852ed80724bb28d1d1a330d70a34c33c29922ed468e74f828f1cd145268a491a2b0931ebcc3551858faa619a334c2c923090a961528668a7bf02a49ef494189f62502ae1c6232b8554f6078953caf271d1cc24542b8b3e50aaadac1f32f25087e318821e80df01bcada57098e965caaa96c2dd2e1151de0a49878828b0514a9640c389ea030a324c64928ed549e054952684df547413746df89ee1b7ac4dc77b09c9613ec278812a65b42c430745598b3a015c2ac8b07265a07fc97055c38b2e570a4b1d2d51152258ac4cc4ef00ba55c428a58978bc648dabbbc4732eed468e9a291a2a1eb27c487a5895819a402aaafc0412abd4fbe9f78516b127191c09b589180720a34044588f844662363359842b11721040ef561d851a5872c44c5172ad6544ac43c3fd02ed224e4498013303159e62749678b10b4d2418858838cce5424c40c6f52692390a26bc4d70d9d61fe39887290ac5610616a86a7308161f65089466946312e451848d980ae2362c3dc4b51461551627d9544b0f317ec9975877aa06048ac3ac8072d2161ce87391f703ae3fdac38c6ef08a21f12c37c2c9226161b61999454b0d7381cc3598698faa61a2c35c7cd1b8161a63ed8e0ab0cf1f343e98db8b0cb47cc9078547210d4e7e1be846308924e7a42fc85f25cd618e02495a294531564514586183ae5234968944caf4b2994a8954898b3a06d42eb46f18de209ec31941b38b4e06ca9e2c03d29124f14bd2575d806e5d72a76d67d0d9e14fca76585f8a121c6c37c585d82ee038ac2dc531094d61662d180a9152b11dc54a41cd85d20732c2bd57529cd61562ac92f4b0a72014c1d585183d257d2c27c8073075072e31085970f42072c2ec584d832e509ac25c0b7176502ce01a80b2ab1b0d640d1883b10e1531608294c4853f0d5cac6829eb0930e44085835aaeb718acbad51e9a3d20b34164914ca3d347a4169913cacbf158407881670096597c08f815f07125d241108254acbf1584078885929fe5cec2af85332cbd343e0ca819b1f3934365908b6107be2d4a5f8cd0d1a1e2fc45ec83d717b52fc61f483dd17e16116c228be2a30b0b4c8c24f0d80aa0d9c12b4efd9eba3bf40c98f0cb08f186c30e928aa51b4a3430f929cb08b0f741fa8bf4b0871ad431c555980c613a4aac8516b0831e2ca06583fa5e655bc28d55238096548c04d583d8bfa17d427257538096094c1d2974900e25d4ac1dc197015960e60ca82cd016560de29c814501f1276602e89d8b06b1d2c3b058338d6646d2accd59915f560c603c8507095105d64198174b05f0704a85582d89de4c7ac15c0d100113f4e16e8fd2b0531e84bcb5827ab4255bca3c5825851a4c4ac11c6b32b5160861478ce2b03f0e4431f581d819e05dac0dc5632cf96066258848cb02f144407145bf8c3e16fa683c2e51a0d605601b981385325b2ac08c3ed07b6358ac07c0431429603601a971ab01712c424458098616143435987050df1601e01e8d68b00b303c1f08bf0b0070ba405d5801824a0e9c09557ffa9ea1e6c36b56078526022a1e2c2b709590036003800d2c0d06ce07883c503655ff6258845c8c6718cc33957fbaa7e1842bfcd3ed2c3e16c4a8757f78ffe40fabfac5550aba53d2bf9d7650c2622fc48d57ef806a13ccb8d5757aeae22dabf5d4f7291d5f9e16a97a2a07f00d41b3805500c640fc0438281029e49ce72d9272af830abcbe048bd91b622f2982d3051cdd5e0e1d39782afc700d40438e0d2ab5564e45c88b71176211c44f9592afbb22e445d8807113e1ffca139699020e2bfabe2c06311895dee0678e80aec300e414992eaae3f0e7414e56c3a9ee20d2b2bc03f2cad30f661e8baf046a2fa29dcca07046a286a2f8d3b90be15a568cc82d32255234e46988baac1b011cb065391a7224c12ae7c4ed09d63e6289bc18f21f1097612e9136a7431cac9d045cb8b961b52826d04d032a068482a54bb8a6e15f2117c041100e227c0568481031a08ba463c135118d515e0c58185035a0f2a3cfc5b12169112e11a917687a3112c1e841b98f4206e23ccc7990f3d50be6038c370fa230e293ac4d524ea50bc2ec538d8aa603cc092492186ce24826e8cdd51ba21a04673492180aa248297fc1bf2d853f26bd48621100a22747e451cb83ce0f04bd04921890214fcbb0425d85a64682004c00923a508be29f969482df13a428a400981ba0022087d5cf04f20e22004c0e1001103b683882d320b502067f182d31f9500260048ebb01020024020816f015e202445084832c3e03b41fe8471063a09748544081a05600260b7862d02de03b4be28e2b02de3a844908ea12c3e010405788090ffe201c45c88a1090608bca5d91cb28ae2034425880508e2027c805808106aa0024005822d2719020675082dd1fad0026bae82390012020408751cb831e066c0838fbd2fce2bfc054859d2a124022490c0412fd602ba117c041015e20244508483100e22e4b0f8ea101da0ff4238831d05be5c7cbe2965d045e472c12ec743015e20243ff8805013e0972117d2ff0c3e391a0b7cea12ef65f741fe831d02de08bc919819b124239fa117c16f1d425decbe394bd2389) (ReplayFast.packedGroup 6 0x36ea69ac7052b5d34ce7c2855126be539a690d0b5032e414a68fcd331a421f3468f4d338faa1f446994d239a6e348c3ed8d34838f071cb71596587460eac12a5963858a5c6acb0c03b2885657ecad82e531d965761728f0cb2b71e5c3ce8a36aa1b161c3c5950c847b00ec11e5959851a00e4c9855ef81ce16342a394b3113a228c9698823260e57bacabc38306fa0b02caac7a10d9d526e301949a925f042c09a839f04be0dec43f93570fea24bc4348159296a0a4cbc943bf88760efc0ef88431111654e12f8323053936a66b883e91b51654622f82c70651653e3d991710dca133c32985ed0ad612aaca6c6b30e06634250ec8a311424c1c45d8a1d0b6d64de17080baaae30004ab858b18c32161cab655378b4606124f2c6190b0e2792484c509113a62c4c9b48ff85a254dc47f890925aa203c97980012d21652e2f782f70f5e1beaca4c073096e026aca3c59d01e2550aca2c4c52d45650e29b86010b5165067ad950522a155bea26956f123564fe3b689b8b27b13fc272593b99ba59f2c9cc2992d9905d6b2d81d70b22039c0ba8812b26f227445095f31176185c0b74c4f8ae612b261ccc39189e1f5c61a4c398faa1f7c61c560980825822b74c2992dd164d627c82ff0f661b92a3dc03b28f528b602e8a2ca8f751ecb0d546180fa19bc2544513a8c2144ab04c2612c1164ce3a785330ac564c602e961b10224bca459c2ff11fe242430988b3106222fc4a083290fae5a82a2dc5cf0b92174ca2d592f8d661c14b8c4a098aae2822506c063141a0222c96c55502495f6605097d8b25710d496f9920b2530e6439c99279b964d6c9da5925875a60d2c91c4471c8564863a083ed06ad647e3a58aaeb23b5e4c9ad8ce8b23710849b45623882a11ba198c74d0661555e39b87588297052cb114159826a0562aa6c5312aad103e207954cb233631c9cd86d2b22f17342af48b58d4e13ec45a591584c22012c89c5870c321c72c88d2d713b1643e96a965aa65f17cc99756c180f2141cb60444b8cfe112a49bc9372845336e66d89050fa21f6c3ee8df6af3b00d4bce590d85fe13ec42f590b8c2654dabc0c80d090a184c29f97810d8d4cf601d805d09de145cad898892d9a22dc12f839b25aa4cf4060884d909a642621e813126ad5e9602e84ef015e5e94a6c59078c02390ac82cdf132071f346f959019b2e05c464753cda30e0b4479b448580824f3424258ff88f211d42ec8566989330cc6248c46b1fb2f3c5eb87d917a963ee3c28a36a68f4d1c79e58f99e7e463c1649132b1ef0b448c758f58efa4beac78c04b31e1522e277948ab11313bcc4458f389c2136c01854198b3a166407c5347a8324d1ac78c2a320993c7e27593ee9c27384c7a982931e3d63be88b9053033a5bda271c4e30da95bde78296f71f0d63b626e86d4ad3b5a74b6b8610937310ec4dc4dffb1da37fc61f58edb1da2eac33e8bacb1db1a043418c3aadcb134cb7258eb89425e6abe1cc1f0e7230d2628cc5131ce5f0c61a4c5198a230dc3e98c4cb1d32ff462683e5178159c618f9670b1cf1f643e78c4eb1cb30d461786831751638e1118732b1c33afc91b5847a46e1874919528db08e4a32c6fc7d318a1634e61a8c372f871f3461c569380fa1414b494c498fb2312289bc4590cb921ce2d788730f253c6e78d8f5f03323e4a826c22104a53bf626d85d69deb3bd477e904d033a44da77ecef51df959c612f9670a6f3097cb8f839d0e724de29cec1950342448a60ed8d32455306e60b8c1b0fb2307291ac9b30ce53c1e0b184c4985b30b457c4ef5a46a4e7477a81991e0d4e760c8939ca46b066c8264e058c3e48d26ffcc430cfe2ec2600cbf517fa1f4c6004c2d8d0627da2c0c5811c0a37fa613c5b50b662a9a5cdc0352f85179622083ca8bc317842f28c270bd630e22f2c5e50bc630b22f0cb91171e17845cd58dd893a15fabd2c8090ffe201496a80352f49636e48d88ad2cc163660cb98c0b0c7058cc3158d78d961ea2bc3c6bb09c953c6375931a918b01a4a7888c49f93165c7e4567989d200ec031816f2cf222e445b88bb113e22a43ff84812bc602242a0813507365e1c2b658d5a69256b2c69c0091ebd53ee01d94fb284563463ae87490d9d633e277889d11424b5445488bb289a6336b3085e30a29632e96a87ff14ca2b5ac52c249314963262e68560933b0f7c082899cb18f1dec3e158678e06149a97ec271063109060cb8fba8477029c28692fc810b00e404240058482001411d57dbaa724514c338e70aa7354e490d828d1d9d54e614782931d2137ee2ae967c9a0335f41ea8db88bf717eca9c47318e621cb42d44cfd805e089c398872d0c6e5f6a2c0c58119fa19f468045818d061a046fd44a3a78e00c4251814b0b0127260e389c8b18b0e0c1be82bab187075c68a4a2d807628b2c60c4e9215b027c85658bfa89a55bc0b74a518f2a1b243cd8a50b17b07b40f99748915700d445594ee8ceb1bec37a827b0ce962ee02b848cb173015cc0c58b781aa12faa78c8ad2c594b46a7892d12cb562d6aba967cb167018cb3c58b189be0982c57c621315b13fc29353358e9e4cd235fc09f0b0e13e435f58ab861e4b0a4e4c2e9139162a6c1d81972d09629eb0d87fd113e54d299ec25f063e4cf2c52c3a512e9628e1d28388b14310ec9a0589fb13e0f741fb83f517fd))))) (q (q (q (ReplayFast.packedGroup 6 0x48c77a4319830e1c5c38c86bd0cf6176418c8bb1172e30fc5f58b2704c608d4315874514aa23a4328431986f20c64647990116ee236e09883be86f30f9c1ef8d84863348cc56d861f02e2325c6388b39193a1d144ce96210f2504ee265834d088e0d24208834308de0dfc049877d0ef61dcc3b3872f0412083c100838b0702085449797730bbe42c40c385d912c21474303850b0e320c6433d837911b62cc48f5813b16661f6459d413ba46605c41df90ff1f7a2b6c09d983e96630f9c1ef8b5a95b748cc30f90f891b72c445918b29162a08d41f0890e86f30de446d8c95087604c455a9357124a1d64a5a873717c92ad6131826b173d295609896ac91b72f3c5c88be304d6642449294b486f30de49d288db18d632141ef8b3c91b730ec1ef8c5886f30de4131826b11b632b24b0c60d09ca11dc2bf492f8ee61dec3be87270e5e1bbc37687bd09ca4a442ec802d0036160c09198ff12c227d49468a4f138a257451a8ab5154e10ec49749f58e06036c178496193fa1f644f744cb869a111c1a48411068611bc1bf80930e5a1df43bd8a950ee60824107820121620e2c9f08b6509961bb42728af113ea2b6c341896089970d34223841127c20d241048215041e0804237838b068642c41bf80930e5a1df43bd8a9516ca1dccbb985df14aa1c6433d896109ca181c2858319166a132c5988c431702379459ec1052ba92cd66378b5719792cc65988b730fb22e0a598c4cb16621f6462c8c449663322c6788d4d17f230c252ac523327a33944b0c9a315e22bd44b08a5507ce3162350c7170e26148c3504a958dd2374c54a867881270d342238411069208241078201216211bc1c593e101262d0a265c3df07c23112049c34d088e10441a482090686083c10090b130e21f143e3846f07164f8404984ca92a74e0c3ac492d8fb22da246dc10510c752d449681568e4731a463d8b8d166231f434083f918b1132e36c8723099631a463d8c77171a2cc4483823511da21aca6244cb8996098c36c88631b3e2d9c6a289070262254a431c6d910c6357c48387372eb1218e36c886311b5254e21e88f091b7098c36c8b63168e254c483843d27ee23d4300887f027a2d7a431c263296a24944759909120e350a391cc55167e33446658cb5195e1cec33e826b32125d12265c6810cfe367a05ac0472bc1024e1a6844708220d241048343041e080485898710f8a1b9c37486d90f8e57442ef846f07160dfc1c0821527c21ebc22b8b35099602d438086cd27e2024c51b93f70c0263d4391976b11b65f6a049c7c7216261c43e286cd27e21c0438186d9166a1ba42ef87550126218c46dc0d505d5218e38086e90db25f6c391990711b51c8e13188630e4637fc3408e010b6637a2391c43b167a04c443f837b11ea2344421865d03be1c8c0b8856d1851024e3aa873527e2098c36c95d10452542c5a2860110c62d54b3492c301c601fc049825500564b7477a8be51bfe2fdc14f4b5599ca446c0b88c1a968b142430688dbaa124f0205ac457069a1ebc223841127c20d241048215041e11bc1c598710f8a1f1c2ef8343040242c4ae886d9166a132c17882ed01b602d4a18871b2d4a4dbc46d93f7005e659246dc67b0452098c21d85df0c0263d4431873511b62cf4098935710d20d6c1ab810517ed2cf65bf8b710fb22df246dcb55087604c443f837b11ea2344421865d03be1c8c0b8856d17c1218e131890711ea5ab4098813d16a2241c475892511da21ac33f82350e8a0d5c1ef94b5164d132e21d82c511b6218c2658bb119662d141358d7e899710ec33e84cb16222e7c098826b1999132e1ef817123d643ec19687010e0e21849ff923b24664f5c45f851b0a2e1f6426548db97422cf46608b931959218e1628b8723d60cb44318b7b11b62ec467a8b450fc605c42d9958c96f72dec5d48b4119622e4e13593a4970f0f7c5d54b7b858a47ac3ec832d10c24f5c363923b0d9a33fa59acb35170e31746298b2b07be316433e8c56966b2dec6368c970d022cd45c94c958fb22e6259ac3df166a316639d810526da52d261dc7d918e52dee33f890711da23ac435892516f6555c6384b7b8e8a08d41ab83df296a2e5a5a1c7c50dd21f1c2ef987116ca2d0c64c8c5918de2e5464a8683046a59325a1cb7b175a32f45a18cfb020a2674098936096f72d5c69e8dfd16f635445fc8c3a9a7b10ec69e8d5318862e0412f8d7f933a04c496f4d3d846a1a0c69e964d164934f621d81312c9a2f4412f8ccdaa9252d25abcd3d1afe2f9c5ab8bf984be4e925b2d98b1ac22d946d08bf9199a04c439d810502ae209c435835b046a3672cc5d0b118f110461d1841108dd5636082874107f25632cc4c6f504f61beacc3c03f05a602bacbac78b0c3e65d2cc2c6b30e021bd2410c5531041660e1648f369a470bfc8da4bb587c22ed268fcd1f1a45660651b8f85047565fe17286d6b2fb0104b48597b85ca5b0acbcc3672f566572c71c7970f3a52b42aa98e332b965de27793eab2eb5a3ccb559739bde37c43ed8db4b2e34fa4a82596f89d61874cb5596d94221242cb5d3e92d2165a60e898beb2cf5b5c2ec470b81c24352293c7a10e2513f638584fd096a149ab6dd69125ae4bca9afc2c92e3537deaba86ce8ccb12242ab84d509be3e143328639004212a26ddd6db018134de6fb8df90fb6) (ReplayFast.packedGroup 6 0x1dec0ad894716522c54587993d0e821c5c38c86bd05d2574c27286070a162c7c07184bb0abe218458e415b888e1f143bd87670e4e1cbcbb985df02760d34208808307a6100c20b841901260804265815b17162fb44c1993d0e2e1c6435e82e92ba62f94272873d0c0e142c5f080e3097621842af8bde90c321ccb46415b869a111c2088083082e0f4c20184190126080426597730f8a1cbc393877b10c2056c2ef83d3178a25f4c9e87170e320ba4ae984e50c0e142c5e680e32baa12ec07d810b0ace2f2a430c34d088e104404183d30806105c20c80930402132c9c288608e8b1d143a08c4082b7111c3e2877b0ece5dcc1a6841101060f4c20184170832024c10084cb042a083c0ad8025002a25c40918379104a372c1ae899282b70e441e9993d0e2e0ba427286070a16038c03f894302b6573409a8b8e928720941bcc43904ff220c1de413b869a111c208808307a6100c20b8419012608042658215041e04ec5908b91186e2f8c13f80fb02160de460f483987161346434941306ad0de64cc8dcf06bb176466e427f906221a444198a08277020c234821504020d34223820f0832105c1e98411027603ec093835d13862ccc6358c910e460e4441888710fea108c642853102ae04bc1c4857f2636320409385310afe01f4291837931ba58bc72d827e86bb0d34223820f0822020c20b813b024e14fc07d8215012610641e9843b02e20d745bc8d7d15a62b4409889431072210444381a303ba077c4dc84f90b0e1dc42684943872221b44ce8dea86bb024c0b8834d088e083c2088083082e04ec09380fb042a0f4cc9f888710da256c5a98741131e0d741c9894316ed256e43680930eda10ec1a684470822020c07d83d308d2085409883bf0bbe23e46e997730e4e1bbc4188d771a7609acb2787611af520c61c8898e827720c4049813b02e20d34223841101060f4c2018417083208042658215041e2de43b6895b088e4fdc6e797730ef6177c27283bf0c0e04f45b749438e9627545b88235168120c6049813b02e2020c20184170402061c824834d088e104404183d3082e106404982150402100c09d813102e2132c0828d7d149a1db41df85df27ee5dca09dc13b069a111c208808307a6100c20b8419012608042658215190617644e18cdd1b9d1c8e1a684470822020c1e98403082e1064049820109961c8a09dc2c5069a111c208808307a6100c20b8419012608042658187042a083c3d784570a7e177409d89c3166631ac64881070722263c434888326863194391d8710ef6218209dc17102762d4c5bc810d0b6a415209dc10720aa412c2da8d7d0fca0e443a3894306b220c4434832d02760ca2265c187042a111c1078457005a006c09185d909961f1439398ff0e4625744e2899b15aa2a9c0838171184e4152391c723125d236e0b888da8e47176400d802d0246061c4cf8723138124be4a49449130a26b44ca83911b96042c9ad898e8997176400d802d0246061c36c86e90dde132c497899f13462524a248985130209ac21d813107224d446e5499f8b6241ec4a8c10d020e2542497c4cb003600b4091892f13a62704c7f87d90e96273a497c01b005a048c39189a3129226144c0899504d60e44c7f8a550e9623d44d495c9133d1c8e2ec801b005a048c0b890490e4625b42d990e08e47041452d8a4b31fe1f643a58a588997257456189c5149e266c56a8a35026209ac21d8391020a0c6696f898e853f097c5d6427d8e8a08d414f40938402020c20c841708060f4c1a684470822024c26583191aca29ac63d8bfd1b4e29a41c88131020a263c43488710fea055403f87230e5a1df43bd88611a8a0e2c6d086e91ba62a54c9e827d0e2e5e4417480e290c30d3437797732a520c52391d8710f8a3514374838b1b410c66265834d088e083c0418419082e100c1e98411042a1c8c43087350e4e1d2cc3887c50bba049c36c892f06322f646b38d5d1ab616cc4b0c10721690c66041841708060f4c18c896113ea21a443888eb0fea4aec1358dcb1a8127d61c88359276a04145f949618cf64c9a18cc3911b1e350c9da826b063124be3a585dd18d231d45c68c7d125b16cc08290b490c30eb43b04723875a111c3b087350e4e1d2c3e286e91ac231e46c88391324d132e0418403069a111c107841101262d9c20b8419042a64945b48b1716c216cc5a685dd024e2d7408690b48127083c049438b84d6642209dc25f3211024e0418403069a111c208809307260e7c5a64093842a020c1e98403082e10641a68447082204ec6ae8bf518ea024c5b0437981321a64b3182e527010c66c84886882770f4c391892d0fb231f46b3809382621cec9d44083869a111c20882c508ae11bc9f08349041208541078201071642c404987670ee6132c09d808306f20c646ae8bf519922d8408286810262218a18cc3190e471f645ff4319863224b21bcc72318a90c6609883190fb2359a18cc10510c61f643408cd2810735945b38cd11b2e31ec5fe8da7020a098c09887410b660fe44c791eb10d221c43fb99090fea20ec49c832902aa069c3c98861010661d209dc4cb01261dcc3bd877d069a111c208834904120d0c1078201216211bc1c5821527c204ec18c97730dda13942ec8acf13ea4a3218cc77d030e1dcc3bd87670bbe1ef418c97d101b664f4016801b1352)) (q (ReplayFast.packedGroup 6 0xe6c39b86830eb10efe3bc93b1160e4da21dcc391020a1d041fc93a6853b213414e4379826a33a21b7c0c706210cfe6ed8dc90fbe36c218cc5d30c690a7e29a85332a8509b609a991c834f107cc52417384920dba09dc3ab067611ba084c5970bb1024eb1d80b080e30d34223841101060f4c20b820f040201c4c9186010bbe042407d817301262e3c58795d51715024e041841700e2648c30084470efa1f143748173069a083c2088109024e03ecc3885df08d2024c20c83d30876069c5948b1516262c9458f813b04d604f418c41a7834e1db41368bc5053e0e7cc1a8bea853f04c41bc891684db1db4418886906f257545e641a797da57546154173869a111c10784110106105c084812701f601c4c9185df0832180423482150402024c1e9829f02e610ec0b8813102b6077c390876d108220a4465856d02ae0e446ba4173b246177c3008447082205cc63995d5191105ce22399230efa1f1437498710bbe10440b9826d187660d463841738eda648c2ef8601072205cc418843910d2069c6458c8504d604d49ab41a790621fdc49c887110761d04223877d0f8a648c2ef86012baa16cc3ec81a70f26321c05586bd0e960bbcc7a936f0ec50a7e1a68447041e104404184170212049c07d80710efa61c4c9185df0c020804049841907a60a7c1dc8b2d167610e41df898f067e21a21dfc393071e2ce49e88b2a834725140d1883b11110ee6049817100e2648c2d190de85770354729427f81aa3a0a084c08300e2648c20b841927e2168c13f807f01aa0d74084429f96a22cbc09e84d084db31ac6be817102621d120b9d5d518c5042622380710efa1f1437498713246177c300820101260d3410780830832105c1e98411053e2f145898b8917ae25fc4bd8bd1179a0e44098843b0eda0efcaea95cd02e60424412883d26724d5c0f0857104ce09b49be92da853f111c038877d0f8a1ba41008093069a083c0418419082e0f4c208829f172a2f9c6228b2507221db41bc84ca853f024c21c8083082e01c4c918601088e08041a6820f08320f4c208826b05760ee45948b1f027a04ec28e881c82770d34223820f0106105c2088b1507260a7c09d43b98772181c43944cb904a57321dcc13107220ee215dcb8f161e2e2c09a981e84ff132c223808308d201c426a99230c021df43e286e90dce1b6410098710dda105c20c93f10b46137c049834d041e0f4c20880e305d20b8cc2f864d0e4609fa14fc393071e2c9c34b8b1084ff218421d827f178a2c4c5eb8bd1072204c4c50888710f2096c15d8ab484ff218433d827f16522c94c50826b110e116495d8b2284ff19ec13f8be70c0e1c7a13fc391026210ec33d871f188a1db43a0827f3142310c4438697053e21e238fc131087609ac52a881d11ea221432e871f077921865c78b0f172a2e2c5c48b99026a0e4413584392e7e4d02391c72320ee064c8e2472382e21c8c48d88b725aa51347d081931fd91c8e83a819323751b9ea8e84ac8c9b437486d8e5320924354c0790c88997111c038877d0f8a020cc9185df082e10649f885a30c0208541a6820f07a6104429180db0e0e0d74265451d910a6282265cc1517ba2c6caea810b1826306c3a5876282774c9c593407785323452038c071270a1c8a038c34d0106111c20883d30806105c20c80930402132c3738077027611a410780710dda038c28e88392fa21dec32689b713a224b44a54839b136373a3bdc025002a048a376c44700ea1bb4b6c46e785d2036c43087168c9b01dc1008083082e100c0c3809302e263ba038c07702760d34223841101060f4c20184170832024c10084cb030e085410780df01aa01c4b5b86e90bb24fdc012801502464c9c373817101d216cc30d8af3148209ac32646e7939a1f644e8464d82e203a42d98b03274a25aa074d0552a0e3c5a038c0d50106037c03b813b069a024c1008215041e111c20883d3083211a407480708aeb068ca8381a480e3105c201818708d21064223841100e21c0425d85d90f8a2164093835dadee0a96a838d2080e301c438b86ed2b8a1dec1ae8389054a0bba1aec5750e5e1ef4946857b2f2e01bc1ae45758f8e15d439940e98cf601fc39587350e4e1f1c3e285df0db21ba437687012b8a1834b9a857f025e03a432686e709a20e7c4a944d1965e13445ad46e79b0a1344638464d930e1a54b0740e981d20e4432640e98dce20e421c80e904d60e4c1c7894302e2056c0ef871f226e21024a1cb39130e2caa41ccb2d09a22d2a3a2c76d077d1b9e5c18b3709a31db40adc171077d03a621c826b26ae134203bc34d088e104404183d30806105c20c80930402132c234820f08ae056c03b87270f8e1d14074894727ed03a637786ed00ea1cd443086e70dd20e444a180e30e0664f40748971107226824a1c6ef0dd201fc9fb80e912e22684439c13107730e2c1dc407580ea03223a2c98327ed181e1cf839b17d6261c5d04077869a111c208808307a6100c20b841901260804265815b10c21bbc37482150c0e01dc9fb427f88761d6413f892480ef08041a68447041e020c20c841707a6104422b8947130603a44b889a105de0e443a28229071601da430c0a527ed1dee9b782ee8c0f1c049fb8763134d056e09d834d088e104404183d30806105c20c80930402132c10797730f8a177c39787270ece) (q (ReplayFast.packedGroup 6 0x290423d84770cf229a4135826309a229f4228986c823f1f6c22b801b005a06341f983b901f61d045208b0f162a2d4c08f812329fe04941b58a6b0862068c4e784530bfe374c21941a388ea11e40b881a30b56157a08fc18d0e822c3c58a8b5308ae290407d83f30fb611dc0ff89cf126a10d408f945314b2159c55c838d131e29ac09e886910d61dfc9ac9357107a2254c3885df03c2118417c84d0926b03ec1f9818d003600b40958aad06d616d4535843102e2068a3a0c18d003600b43a0991f2a0604aa3a0c18d003600b4c3b443394d210cc5878b1508ae290407d83f30fb611ec23c85ab0ab64d2c53584310ace047c4b48397034605c44e78b1328ee1bbc55c84d1026a09ac9a9456781f60fcc0c6801b005a2964091838d131e21a4441993f16c910ce58a8b0f08ae29043ed847508f2157c42c87530ad261c452c8ab909a20e344c7843304d621a49ab813d139e113622992ca877311342b389350fb62d8c1dc874114b10ee65878b1508ae29041f987db08f611d423c8477071a263c43483b91606514c55c85650e4e61c457184d10866262c53e827314d22d9c135935687731f6c5878b1508ea11e42b28569157204d41dc4935831a1f6c26d85db155a16d483d479388ea11dc5254567889a540c0c68b5b16c60fcc3ee847508ee159c3c99095217e24d44cf8a4b8a4212f24cfcb2f1582190432390c132be41a249ac3f30fba2a4c5248a8f154a4c641c6898f15e2255c4388a910fea0de23c9cc270b6a2aac5a08a8e8acf11340c68b5b16c6159c2da8aab0d2a2a3a2b3c18d16b642d2226c44d2a061f6c22b87410ace2ab40838b0304222c3a2b3c47508f21d4c2b34741831a136c23a8479133d11361f9818d0fb6115c59784db08f611d423c8477149616ac2ec85db16b6290458a8a59071a1d040828b0328a62ae42b2872730e22b8c2688433131629f41398a6904d62d9c9ab887f10d224d447a8ab50c96191c3c992bb0eda1b642268a6a96cf04f45b2c1ff139d262e219838d046a0c8c4c54a4b8fba292c5b18b6516ce293c0868aa696cf2d04547810d1491292e3ed847514b204344acc561155925464a88a4b020a25625b2caab021a295a5b1c4750ac12d8658e8a8d15121f3c53c4b4396862a025afcb5f2a0e3d5c0c88f0e96bf424482781951dfd2d763a48ad096b7136c23a84790bb61d2c2b24b5795fa1f745654b558e9e2b425a3cb471f050dae23d8479258a0dac9a54b5389b600b40c48b2d03092c5658a87db0faa2c324cfc99f0bb52d463a7847508f2157a570cae126b12d36017801b04ad2d2e56587df15f12d1e5a38ad90faa2b3a5a3c7df0fae2c225a2c9ef0fbe27e25a1cb010fae2b2a5a0c47508ee1a5428f84bc95e311e423b8af09407288c50389db14360e643ea873b04621a0c5138a1f06ae56ec4378a0310a2654a59fc74b0abd2cf626d8475003611e401689ad0bb61f6c4d4991f2a061d2c59348639396259457c8aab14ae04c41c9810b10c52cee3e98af89673136c3a598fe966f08542ec4b35803600b4091812b0426647c51f4b33805e006cbf449c3805e006c4e14335866a1bea598c74f02552c8e00d8b22965f11d48d54b2d8bfe4d62338c47b08ee19c2595cc2d15bd2ca69e69258964f048c2b24b25964a2c9c56c87cd15a92c9e3e987d916192c965828b090f9e2b3a46dc9c51336298c46d895c9647082405d4b1f8e9e159a529c47b08ee1bac95f4231a77208c41198a52963b2c7458687d715a92c763ee87d115b12c3e5878b050fbe2b5258dc02f0036095258bc74f322d2c5658487d116092c4e58787db0fa259445844b119fca348c8c34b0f8fb61f745674b0392d21f6c4aa46718dd219c2579c37f26512bc62fc857a95b7085451f4ad38cfe27da568c773146d2ad61c6992095072a0c54b4a9588ea11dc04c84c0945f47a47ab8f49058e3c8a268c4d1145d29f653e89fc950719f45504a6994d22bd253ec9e70fb627e2534caf10fb629f252aca7115421f6c5514a4d96022be43ea8a80948727dc11a8a5694832bf457c87db150128fe5658afd0fb22be24facb010fa22bf24e8c8f10cb9273601a93f293871d4412a49c19382283c1ee8a4693830f5c1ea8a06936f0a1c14a803b1cda1204241806909de246cacc95b1116e22ec48382fb25aa22a43ff976d11ea5194a0249a7801e08e24d1c4f5008257824d0c4f52159267e3a98564933b0a34a16499988ee11d425e4993853264c24c1d47905a24b5ca11497f832225fa4c0c47b08f21e624bfc0452bdd25f623a801b08f200b40b196d492f7263452f83e7151125c628580a70b425e1a4b5c293314d256e0af949c849b091c126803092a704c40aa494b80e62a0a4a3cf131e06064c7be4945b00a250e1ea83ed17fd24e60cd9656925b02a42ce95089157187caca48738baa04842ec486180aa0d9c17281bd24e521361bf83732a2d1fde2be98590afd1f1602e949e8eb313aca41474584060612391c4eb0906228445d94828e43195c455471f9a5a34c43e98d268ddb09dc12a46e785a2643417f8001261d193601b85472bd509a69eb88d50c3e1e2cbe6947c84cb09a413287ec8c6b1dcc3a487a48c0f174ca494337882a0e8c19b81328ae30b8c77d451d87b20fac6b144d194861f6c51f44cb873e4e5c39c8758887304c421a93568833) (ReplayFast.packedGroup 6 0x10ae2829460882f111c18b40e98f0e03a2201c4c90b15030e01a80c287ef00ecb4143f3852a2daa1dcc50526290e4e353864886f300f4a03435787025f5219dc6bd310d0bce01f97e684b713dc2c7423188e65dd2109c7072afd081e04b84be83f308c44f989df046e276a0d1c25f04c628e2074c11f034603a454081f926c61a5453841f9823e03a40d181f914f22a0412d8213040d096e1d993db14e1081e5238a81003600b44aa820714e604a42d7810b2169084e08f81a301d207e454084db0baa081e0ff8a7083f3082c0d1811f01d20ea453984db131a176c2da8211131a29cc00d802d12aa04944b041a3842a03a410984db08f2134c23b81a3070a111c222844106ae118c56c8a6d13ae18443a6858314ba2af41f098968347068c07483ad08de07e410380e904264f740388aa4840f082410980e9034663b410395030855081e591802d03fa2d349a38a2715c20de20fcc1a301d2081c5918a1f09ba1b4c0fc9346840f068c07483ad08de105c2088b351672136c2ec840304262c041e9811f0402083c3b0872711f2177c1038a630eda236a103c02d09b606244978a5714ce2aac9c389ca834703641a684dd0d9e03a40d1833b08d62ccc17941a3834603a40fcd5031699068e26e834d0da611ac07483ad0426136c01682a104b642c40d1820703f2062cc1a84db003600b41c941a388d6084c26e834d0da603a4150825b2162136c2ec8b3503450e4e09485d5039d096e5138a5d07ee253a0d1c4db005a06240d1894f1dea25e20d1c1a312f20f9c50541a387f60f944c440e981d21f64109811f077229045468a7903461dfc9ac953f165a61c42fc86250dd226f42688a7514d210f409e826b04b60e4c108895487270e7c31f425b88ea11dc03f84bf14a9068e07487d9023e0ee453c8203023e0ee407487d914f2082c01684db0316047c4de8a5f0eda11d44c6897b137205c4443888910da20ec2ba85ab0b6a29cc0d1895504b6291c2b0839301f6263a0d1c43b0426047c5468a410346593a1dcc0e90fb2136c01683b9031a08545928a3f088e01c4100820f142e27140c2895d07f60de4531876d087664fc46d88870bbe593cbb98dd30dde2b0c1358a3487730854104899a83fb11041d1840108dd03a6109811f150a2c2422381fd07460ee4208846f14462c8c20989a9005a136c200818914d608541008acf0bb2273c2d998f902e20d9c07443b9823e2a141a68ada83fb296408f8a8503fa0fe41f941fd823e2a1452c81fd077225a4418810507e708244d443b9823e083c5424379888e4e2a0fec11f150a084c584844709b600b4434888306f225a40fe8207139e06144d4993f271629aa1bcc14f10e21fd408f8a8514b2085426d8475003600b41008209139e17640918dcb12b1084e08f87af04262c941bc87cd042a2a121bcc2130f5e2c9408f821515110d5e26e84db088263ea12dc47508f223ea109c02f0036096c109837907522aaca8183b914b61d1c993867b06ae2a8a1dcc21306f20ea4555873f04b600bc00d93270cf62a741abd3c30d1e095457e876914ae2b7c4fb8aef071e08d431583b92cd62adc29487f910d2238c1ab878d0ca10ee652b853f003600b40948965072b042c833437995fa1f3c565421384b64f7455187cf04262b045a08a968427096c9ee87cf04260cce54983a9151d084e3e7825b08f211dc54993270d121a5c54c89eb04c6540c524838f046a084c548857f2cd617ec0978957137e5e4c21f92de84271f3c549873d0ed214a41bc83330426255a1bcc62b0e490cce417837884b71ebc08f8b6115022d04538411f88ae047c3d787d116c22c544fa8b411545047e22b811f161a0e545208b0515ce096c33d867d0ce229a212dc11f161a0e5422b8b0507322b9c39b825b2eb20fca12dc11f161a0e545878457160a0e645738a5515e22aec520851f0e6e59444e98435027a21d4520847b08ee096c1dc867914fa29a434c826b0e320ccc26843f394821b6437786e909a229a413592ba87732904131825f14d2294c2684395823e0e5457e43a988ea006c23c802d323e1d2cc1a83b907522c9a1cac11f072a1a545514395823e2c341ca8af526c62a8c9e18a5b15ce00bc00d89fd04aa112a1cac6890ce107fe34a8a10823f1f7408f81ff07e60e5458e8b5730e21c9c4ea8450872b0fcc08f81ff086611345a08a53154a2bc4c3887270ece1dfc55789d513d62a3c54b89571522298454c839504c61cfc09a8529086259ba226c47b08ee27d45558adf15e24b0439f8a9d156e2bbc9e1852915a618ac4fb950314ae08d455a886910de1fe447387890ca10fce08f81ff07e611842198567089a27d45a08aa4889b2bc4b28844d0ece173c269879316821a3c50045cf8db22a744f58a8f152e2a44374873f0a525d6c54c4567a7862a94226872713aa2a72230c7dd0acd1146230845087e7047c0ff87dd07e6159e58e8b57130e159c228c4511581159e5ab84618d2a2a4a228c9ef005e006c9b1867104aa293c2258ac2886711d423c874b07722cf42af43f3823e0fcc0ff89f5147a272c5788ab7027a2b7c54e93c313ee540c1ca825f14ae08d4c9543f3823e07fc5a0820b13210ee623a84790b9e2cfa139c47b08ee2a6413989ea86d7210c42d41ff8fb626a41058b0e8347068c37486ef14d209ac26841a384b6)))) (q (q (ReplayFast.packedGroup 6 0x26344aa8a0f14e6041c9f1815886b31a6454a4159949a11d4017801b08ee12f485490a31e0a1a645a793d9019208cc83340c993fe27e43ea89e68047082c139869708ea006c0168477042a008c09180c90ef263244ca8985131a25243a3873f071a114408588710fea1c9403f895302b225cc2fd8996819311d4016801b0246632401187790ece0854064847504e600b400d81233192254401187790ece08540d18b41049e0d6410182ec86b30d645428a4714be255439c83df1372101c22843598e822d641ac87d514ba64a44b7435994b229ac3a3831986b2101c4dc42ed939e26f43ea89d6819325445338a57150214745558747071a0d6443488831372080c4e5402384e611d423b84bf042a068c13e8a4d086a008c176827309b6006c01484d3005a025c09180c90d9a02ec2128a511de90326016801b04e6025c0918215034609f421a96530191093e5598aad0faa29ca011c27d05da08540d1878708f6006c23c802d086a29340118345069602ec12783cf146e656c3cc874f1d4204ac0fc89471e5618fc77b4023834609f410a8a4d086a0bb4139801b07a20c6405d802308920f34cad801b005a594c108812b0193254483c402384fa008c26980c9079e038c1e9809932b6093c9a38a03141d0c6637e86cd0afe1c5c34596e485db136c016874484fb1d2451b41a38632085418c92d905da19243b98395005a068c1e983e90f524b142e88cc483470c643b982ed072a068c2078b5304f9103e1058318834719243b981a30b1e19ec1ca923b0c6a2b7c57c8a570c96243a18cc1a305da19242c7867b0ee60e54139801b0bfe026434d8689081e0c74c2e80bb040a07dc18c8862881f1a2400d82ed0ee60e5401782730bfe095c04c86490e6a47acc2e98c5017606ac591840f07d11cd61a390b1233a0fa64e08a5f07d22912344c2730b1e17fc34d809903460bb43248689068e16ca344c01b30ba070405d45ff96ba17fc1768773072a192412781a3003616cc50f841b017611ac9a345ff95a21cd4176847708f6068c32486350b1e1dcc1ca869d258242c40fc867b143e17fc57c8a5707ba28acb3889e28bff1dcc1ca867b0d11068e17686490b1e19ec3b9839504e6136c34c86952b7628dc5aa824f03f21cd40d185ff0f5242c42eb82090ec61d344e08a2b14d659c45054763831a11dc8a792333182070c79045ff83460bb4add8773072a09cc2c7869903f2093c34a867b08f611e41e987990bfe45ac26d802309a611dc30f861d22fa459cbc8891b2dea3f622ffca17149e27bc9b88ace83470bb43b9839504e6163c34c81f9049e2d543c3847b08f2068c3cc820b0c2e1ebc00d802d017604ac5a985ff0a3622fc47b87e508ae09f696384248347134cadd802325b203241768773072a09cc2c7869903f2093c34586490cf6006c3d490b10ba202ec0d1834d00122fc479041a3849e4d1cc2e89db140e286c505807f042a068c4e0827c8e9b2d144f347418e7e26141ec8a448e7f0fac1ea898885db19243b982730e7e1cf404c82ed13021e8c4e180d505dd0bb63b987a513860bb2344caf914ae1a24487473f8e7e09ca28ec51d15011cfe23a84770e7d1926139847508ee192439fc0dd097d1926139847508ee192404c84be8c932d54324473d84e61c9623b8475097d1a5e23a8477040d1926139847508ee081c3248773072a07e4366868994862b7a324c02d0ee60e5400d81290b1e2c6c33d87af0f0e137423d802909a6656c48086490d1245b48a0923320ca151c0cf845f132a0824539468988ee1a2482f906326aa417422f84e90a2a22fc347c8f70fc91a2623b80450c7e454c8b38e71228a117c27480630a2e5784b6588bf116e22ec14a88f711521ffc3f187e52bc6021c30e88c68c931dcc1ca8b1b005211ec26e84d3120200b400d81290f0e03542ff906722e618fe2a394b30c3e28722ffd7e51e4d163e4cc827281af45dc23b871b01ae3a847978f251dee3c9c274974e8aff1b349b54569859a3dca21ac9b113521f544c643a9808253e21c7c58f160109f61c7827c872b11ec23c85f886670fb48ce4273866609cc1ca83a916ba047a1d4c273066629c454987df15410e565388a930fae2a92199c3a90666083c54e8957005e006c016807115a2284c3a78751151e04a454b82571492042c11b906686670ea41398a93154a1f4c4b38aa084e72a7419989eb130e2a8413980e91546085454b8a8314e21cdc1cc87d5154a4b64add8ad1137e28cc2b4843504d62a4409e887486670ccc550839501d22a8c2bf87d506462a94add8a328aff08545384395872a03a42c58aa2872b0e541d4c0e915450e561998aa1151e2a5c341821514e21f5455295bb15a228cc3a8857f26f10cce1408617005e006c01683a92a060ccc0748a9714920954551823527aa04a41ca89568bf31d4439943e987d2282a2e7c7730e921e9a2d9cb4b1501163e59d8aca8b1711d423c8b168b074ce4966457f846a29222bdd7251e8d15d623a84790ea6157a2b3c0412a6514a68c582ff1fd10e1e1c083870581052626d847909a611dc2bd857f0292184208fc11f01d22a2228fc4df2b1d1346077895a89930fac4a14461888e588a228c3912769108e1cf84228677144419d444d8082120a1d9c3b302d5112e2809866888b013cb9e44338e921d8a218c5372935) (ReplayFast.packedGroup 6 0x6ca8c47e3803660f23d2c01b2ea51e8e00d98228f3f006ca744799803658da3c9c01b2b951e2600d95a88f07006ca93477f80364be23b6c01b25e11da600d892289cb006c272424b8036092a018c01b0061181630283448ec71e843a6c74d0eaf0b14aaf474d845e1d1e45c891a8e8b227c226453980361c0429c823a8e830b4c2b3473f8d66246c45b94a904c11cf6b0894b88e735d5cad0468989de1a2239ac2ff2b611c9630e9951283a146237ec39328011b0e274864b0d63011ca2146a188e6163405188b9116e20cc43b88a928965234a77843b0ee218bc34dc88b0d611a6617b865330bd1a5e3c7861f28be5972345c4e90d16145a348c641103e145a345c8b9116e23549eb85bd0b76258c36340e983ae03a2344d6e71e311a1e23a95508ce31e0c1e74651811a520223ac01b0d661c0428680a5304611d433186cf0c936354cc2463f8e1a602433184748c6b00e445c88b71176227c3ff848309020224116975c8bff06440ba45bf814200e42748473117222dc96a88a925b6513457d95e32d960c0436d8303027a0a4443b89bb0b7d100e05084e908e622e445b88bb113e4b5445487ff25b62bec20186db108d17ee050803900c613a423988b9116e22ec96a88a90ffe4b6ca268afb2bc60224135843d027a0a4443c887f108223d432e862f10ee57fc2c681de8b7f21e42c6988a8b676424412424fac2e55bc21e95990cb2018cacd891b11761ffc45f87f1049e0c1414d88570116593c343458f888e56b22c5c6192d7d160e03192d51152590c9b28afa853b566413596cb31120e6c14e457f9082232c2b6457589d2510caf0891b2ab25664b65862b0e8622ec13187ff109e0e6c57f44d38076134a29cc2eb2b15096e12d88ae8a47117c196451d80c611cc48d96cb11720a04abc44f3a88657843a194cc89bb13a423995a10d4e564a26dd33f2885134e274891b2e2613a448d96cb28865784acc88b711761d0c2a3862b11521ffc32895e315fe23a409a839b2c9511ee274891b28865784acc88b711761d0c315826311521ffc32894cd2e2e2bfc47181350b0511e627598c288ef55acb5c44758d66143405394ca83f304c40fc44518e5616a2224d78908be507a21cc8d50b7d10d60d785da883f094c12882230ea61cca20cc01b01e2015c018440f835226d2203c1d709f2065ca8d43e98ea64dda1e8cc7f18b60c8c63343cd8a6e14e4a849234873b06d41cac59d01e2550c58382030bb10e3ea2387a1266d0e364da94750b4e17921adcaf3276d0d66348931c868b006c721989b0f8d0cde1cb8439122d0bb638d8ce681af13a406b891a84fb16f429f848884e73b6c1478e74849f55bcc6d959f027a07e621e970c834761ac90f82990526451a08fc0351419008e35388b30d85006e59780230036047a074c619317d035e4568498819300ecc44402f916e246a014c5172ae2578200dc0e90052008c00d99251609006e01180290a7e09cc064852306b21a5c4fe896d01ae2b9c20c8683124a24ac49388eb11ce214443589990d162bd4131862b2d4e241c2798575004627f457386830e6e0e74017801b14b6095411a835b121e5c7c3288045120657848b640d780460854014875704e60324291835913fa136c2ec947314b6035ca5a8b250cf61a043388af481af008c01484db042a1764a398a5b04e60324291835913fa0e7423a84771256214425e84bf0d1601fc57a8ae7046a576a064c0230eae2b6a016c2710df100a601184db003600b410a820f0412175409280e9156225b44d68ad5020e1e7a011c023019209cc2908523071e2b440148023019209cc29185210b661d3c1048efc8053008c06482730a42148c1c78773072a16cc014802f003600b43d496a516a2106c50f80bb0256095c9a3834705da069a064c9670e922b4401180c90a4609ca064c02301922d0a014c023005203262908272805300a43b9827d00521dcc1ca802304e6148c2d9844716aa656ca1f820f04022cac4314029804600a41398523071d00a601182730a46093a011c78709b611d4017801b0052134c016847704e6068c01180c9168e2d0c9d1869503fe0cdc26093630afe095404b81f907d204a406b8a5132b6454c919863f20bd0cde3bc827c8193082406442ed845225dc0fc424f92ce2d0a064c27308ea11dcc5b80c8840f26dcb654149829e2bfa064c02304e611d400d8479005a032477e874f0d2e0524c3b856482930324011873d01ba09cc0d18b471dfa1a5c3a784dd08ea006c23c84d3005a0e3c0a493810e2e1a2c37f8565066e048a0a4c4dd08f600a42698900819309cc23a8477040e008c0d1827309b611d4269802d08ee12fc4be8b5102920334305928d154e266c4ae80c9020e061485490a332d23eaa0d3d06722e652f479440c992fa0d72011c02304e6540c064841f0b161a5c00d802d034e4e4c1058124834f008c13995030192069c0d184dd09a60dfc1be83a3149a15fc1a286cd0d1605dca0b86a082b348cc9f68f5a819309cc0d1802304160564064802d0d2e006c2c58125272a2932064c02d0d2e006c2c58125272a1d4426d802f168210d412783590192094c1bb840b0312080c17683cd0faa25a45358a23071a2b8a1e6ca6d12de289c575838d82e2041c119904682b3008c016820b04e61a5c00d858b024a4e5405d87510346)) (q (ReplayFast.packedGroup 6 0x19642a395e08cb341bc82d86890bf60a7624c816e840f081c14e865911ce249a4a8c51113f5249e0658fe491cf0354288849313f5196606a80d911ce0a741038511092627ec8c3891b11761ffc45f93ff00d2035c32c98db2ade04f473d8299011606ec02780fb01760b1449349498116249e19b832c921322ec3ff95151ced239e10391d28a9b06eca85439380d2187c4418e86853b035414e83930a9a0364aac851102ee11f47488e2d0d12239c769454d81b2081c1c9829d256a3b3c23e80fb0a2205dc2a6903b11ce4ada435c1771c450e4e1c995591d01100e27493ef0a2211f424984c11ce6190438d8dcc8727036414e847d040e14440bb8393208a38c4800892709b50e4e0dd829d0a22081c23e8493098213a423980a11d0e00ec43587151832246cb669599288657842d682630a8216c4ab683930806236a435c20724261b6426d4499807639b4435429d853a081c06584990b0755647114499819640ca14ec20701b2126414e91db2ab23a0a24cc0690932566caac8eca893347943449192853b06eca8586bd0db2246c45c889f053a54ecaac8e64853b236c743420781aa036449582070376160c4a486b30e02126414e8909116e253e30f816e92134b54130944d09aa14240e894291d0a03a4729429d8cf6081cb4d829d0db2236c484816f2d72484401d8e6d2d32120c4b187fb25de44d224cce831292081c380969b0b0624ac36c849902de483c01d867b1cda5a6424189630ff64bbc8b9449988fa13a42888493093124264e482070e021acc03481bb014a142435d890904c25a643fd853f2c8e1b3c0a79369024d25262c1892b053a081c4a48ec90db219ec46d96b9129e4a9a46dc5fb09a5160e49582070cf6254c4aa969b0b0639ec36c85e3abf217ec895458392aa272410387010d66254c49581bb014a1b3c6fd88db0b06178cb5c8ec48bc71acc45c88b711aa4b544548261289a598426a81d128525ca4a7685e31d89160e052820713921acc38086cf1bf6236c2c188b72d7247422c1c2070d661c04367804f092227244a8858292ab0a748ea495392562524761820712a61fec103969b241e4bb48b94953809e272438086b325aa22a496d94ef05ee46b432984910d9e1bdc4a8c7732925252614e92a0925f400c71992ed1fb9236e35d87a6853b035406c892b11b624bc10389491d1e47cc10386d90cf6253c8c896b90bf60a724a7c5df0c3e59e24a4ce810db2136c8d549479c4a05dc7464943ad8e5f2a49ace2302ee39ea26dc4e90a2e22dc45495e32b3222ec3ff88b9113e00ec57f96cb026a0a5426d48db925e081c46d88e78db2239a497c207239e46342748517117224bc50c8e80925f24bc8984269a8fe09a2497d3d711aa06eca5685710a7e467449789350c32474249ac7912f9a3862497c0a50d764dbc43746bb8a121aea495c0cb1fd5241e2d084e4840f081c48380d51d95248e06a8e7a920f081c4834917ab4222dc96a8f19231d241e06a80cb01b2568445b92d51c563c6473b420781b2241c49189170cf61444493820702ee46d2103c67b1246241c4938207232d0a7601d806309d2145cad894432bc20a7445b8963317d081e7fa82072369249e065847301f6153439c95a1116e4b5445c89271ff60284a26886d04620744873858528e9249ead088b725aa22e49eb86a71c323c6480595a1116e4b5478c8a1911761ffc45c889f1fae5d0429f96991fc9153627495a1116e22a4af188bb0ffe22e444f89271ffa405c01d848109062bfcb6587430a9a04d414a82aa924f568445b92d528f221b48fa4907819603648eb8907231e568445b92d51e323fb2483c92323ae06ec77d82c52fe603640658791120e5b8c8ce49259432485a491c917019603649579215304e40d248bc04f037664dca8580cb120f475c8c68a19304e3f5a0a4c03b12365b2c45d89070ffe0522487c03b0d125b2c1468fd6920f00ec03184e908e6246ca2195e1117608b429f92e1024a03943f680a301423eea481d9591fc923ee01d95992d960a3431f48eb863e351a474c2e52b79239e8d6918f040e3a0a471c03b2d99236e8d686bd0a2205dc7f648cba1621bfa35dc5a10d761392463c17724c122ce84486891f5918fe01d84e92d96098c27945398d661c0431f8538915f029c3d14539b2aa14e2456cef9071e3c2a44ac511111705dc81a4889a2721e8c89a447b807611ecb65486d8d124e4401d886c910f028c7dc46b189d202d448d86b112c622da358c4e90d61220eb70989090f31a943b648759fba60748b048718a1e13923c1c0f12a7a1e0a437d67d1bf651c224cc4bf093121b603495a1116e56c496a829d289921aeb4c848325da258c3fd42078076081a434c51102ee40f48598ffc90c7005caaa449991761ffc031803b29c222dc45491150931198e331984290b745fc8a286891fb1215e28492fb09c9214616383550f1e0ffa427c44528da0e9c4ba483d8e321b5a41dc0a32ab920e643e88768aff1c142bf458985ba52b42a895750daa1e5420f457f85be1e5cad744978d4e01a405084e908e6568439c95b1316222e445b830304624b544548589289a125c09e857f03bd093617298e30da9006e00d824c9063006c4b8482f803620e240fc01b14dd051e00d8146821f006c087414b8036052a11dc01b0475128e00d84a28feb) (q (ReplayFast.packedGroup 6 0x1b6422c8e2311f63f9222cc7a308b2399489589271111116602184e90ca246bc22c8e7a8ca301a4051831d08e624d435843bd84ce070c0a483bd2a1642021dec0cb01aa052427483bd10b6164e3ff95b28adb65648634459851a630a1dec14921020ef43449082877b099c06a8149014a1e8c03490731c72416c2de881125dd054601b806301ce028c274847302a1099e07491ce843f194497641519236604c45c88b71176566400888a90ffe578c04381510c62099c0518473043e206c46688f50cba1a9c118970b0b2615b215dce6b0c863ac2074c0d9231a14741de80e9302a0aea074c0e9077a147422c86990d4303347f5469988e613a448d88b910761a9445b88a925aa19ec2888add30c24b6ca7782f70ca64744c2f91d688b3605474040e9877a1474c0a82bb08b20ef448d88b90a3a605407484e908e61a8449143bd88b214748c690df0d320ef22b8c1c10ae10ef61de892a8d33014445980cb0326163434c46a18b1a235441d86a510d11a667f580690e6a1aacb4d91d688b31a6422c80d5224e13a448485168d33116428e86a101aa21ecc0a8e65110a11cc274891b117220ec3529815116e22a433d851115ba6184acf94ef1d161a6474246a188b2147407480d5302a23443508e52922f010c0cf82c706aa269c48b46a1b02a399448d88b90326039c0299815011a1a8448b88b30196389a48bc35529011a860c9858d0d7a246c2748add0d2e1a82468d8151cd6246c45d87ff25da39ea22cc459231922ce0e09802910b032c50c8e2288b31164495465186aa19443fe468b833e1e4470c84cf0d151aa635489d090f7394c50c90c888b3437c28e80d508b11aae34b91a088b311641ded1d5032661842c680690e6a13a423983bc88b311643fe91312c3a3a0222cc6bd00d21cd42748473106620eca2587712c7a4b5445492db29de0be4317865d08b221ea1dec5172b6222e445b82f905f62354419883b11525234a2586ab0d5253bcb30865d11da23cc44288cf077a5a34af64869aa1652b40c6853f294e288242dcf9f25da387a420d06125da38fa411c4bb20fd1cf645d87ff1c724bb4833463d9c72219c82d45bda09252e483e40e981b21cf42de80e921c21af42888177205e245c274848b008a08a423e81490c7a6194af0463d89d20114b1580e700d2028c239863c8e7b16f4074873d0d86434a39ec5bd01d2052406c86bd0a2205dc39e8841104621a47ec48418d7a14440bb86d92722216a411c06909d20114b1580e7014611cc41190b30c7b246cad894432bc222e445b82f90c7a258c00892d5115262fc40d94b92cc22344b4648238d86451239ed069216642222dec4e92d5e14760a4907885c7513496d94ef2cc210f4135813d03be5644420427f8d864172089ce3b216638da074c0d902264774074811304fe0b8c065851d21de3f0caac868922465a6c892451d85ce0144051803b01ce1472171c1492182556406590bf11665a6c861427f84fe044e07482e302250ede84094b3114222ec4a742e38452134a089c0e9029213a439e81132d5e415a089c58d12a60114a59854701ce064c4bf889d114648ec9698823260e0704171944b02260edc2de495382920354726473d829213a4a85818d0382032c06a873d2d5e38d239ec4e92d5e163470f86971c7903a639e911701d21cf44aa848b12a6255e0658fd892ab5564245892708f6254e051806308e624d631a891a8e8f00ec031847309061d1c008822d231e64c424c492781ce00ec1ca98cf03ae5a64083948a8e7b036439e80e8921f61ac878473d80fe11f4aac865881d30364074439580d21cf2074c0e901aa0e52074c0d501d1122e0a490b481d324d40748927091503a649a8149019638ac48780e91d850e560a48e551d220e5471d493588fa13a47288e5f27de1962493c68909d2249c7388ed31da24fbc35985091d9e1c04130802e924f1a24274892712fe1a8428b4927829238e2487cecd1c920e5630f88d682930524103c0d92319052610384e902920e5458381d10a2e22dc96a944d1452249a1cac3950292081c06594251fc90e561ca806302920c7410384e9123656c445b92d511525134af181d10ad6509405e90d91622596c88791ae91cf18744414395872a0354245c0cb1c450e562748517116e22a4b30856b25aa51340e880692b620bfc0a4820701aa0e5472994b91d090e56c2a910f1d65052607d82070b5605240e3c03b00c613a448d96cb2bc2510c45b88bb052a1d0c45487ff2bc65964b23414981aa122c10381c91cca071c1ca82070292160e23e831d0a2224d4729857580d21a24745891b116e4b54454944d297259840e88e850ad6443a245c047142a03548598e89029315d40a482070a22124c06a84c3091646aa2bac149040e0724027950b326e0354065839d0aea0e7401d92130b0625ac8a14575807661acb65439d9d0e5d2c7324149840e50948d5804f040e072406586bd326e0e74473803b029215d2473c39d040e0724a8580cb121e0e7433d86bd11f50e7602782070392542c06580d5039a0e74c9b80a50cf61ac67118e651cee394c3448e8b0f463a1435881d7317d196610380cb016b02d480a8e2b1ff619643fe889f29663eaa32cd2ef1fad178e44e94b2816b02d48958e7b230e65642f140b589d2196471c8e650a8e02d232cc4e90076) (ReplayFast.packedGroup 6 0x4440214153b0a2188c0f495d1028a4cb2088c229029241e48c68069016a00140db859d09d211ccad8851705f60be445c88b711764b5445487ff018253bcb3081d1027a06140728e8101ff028401b95130022054c3189112808702d400281b71df60524021829f08b2465403480ff016a00140db8493006e099cc28862327e2570c0f495d101ca0514307853f081a105c91d83bb029e544cb2087fd05fe02348c18355022111668358e4d0ada423214fc043029242ec90a8493014a02d4002821f04cf478c0eac4e91d9245e49768037051a1fec3ff8d15115222ecc664043816a00140db8efb058a01a4050816d0b5613a4239826703aa010cba895b10a2e22e445b93d710ee4b5445486c5018259843b5843d0bce04f42968595107e077a021c0b5000a06dc77d82c500a601a4050859d09d211cc39a95b10a2e0bec17c88b9117e22dc04693ff25aa22a406094ef2cc2074409e818501ca010c8bd41d582920752133c0b5000a06dc2ce8efb058a014c0a486d903aa463403480a109d211ccad8851705f60be445c88bf116e02349ff92d511520304a77966103a204f40c280e5008644c210fd8510f12188c0f4814527f1075684384e90e7a145a074c8c7207902d68e780d501b2087c0ea8267016a08a407480cb0356542c80e84d31c65087e0ea8267016a052427480e90356542c10f91b32d5e5564726421f816a03a40d5950b03aa099c0a4821f232a05b40348735053e496210fd0a11c9a4234344821e83ab099c0ea814909d20b8cba78459230d03f607e801088b3605473d42e389d241ccbb88e3883ab099c07480cb05c6075427485171172227ca598fe485c7032c274806908b256c417196af16210b8e03495b102da1b6417197891172227ca59918685c701a405084e908e60bec17c8517117222dc45d889f25aa22a43ff94b3018253bcb308e7b027a00dc14e961b05c662c222cc069029241bc39a814920e6136c71c426781aa036422c80b504ce03a40a481ab2a16122e8409195302a3a2222cc0d501b202d42b8814904ce03a406581ab1df60b1422c824f1c46246c45b88a911724f5cb6f8e79033e1e441ce86c51d1621e4742424fb02a566401b96cb0cfe093c7f04459923622ec3ff88b711524b5445f93ff11724f5c2748fa100d2030497398db29de09ac09e90711c721e44363906f0cfe25221dec0cd20290e762c3861928be5ae2133c0cb1fd6099c05a800503561162133c00503563bec16280b50ae214748c6826723390e4e7e894b31f3d02d605a80d50196388c06580d91f9628647f042c385860c1205ac0d90169087e274821e853f52cc44e98cf053902d605a81d3053e081a05ac29f0ca202d41c9920f073a24942df95a0873b125c8a54393853e194490786d9228617ecbc4429f853e1942171c2950d510a7e50c913084ff09fc842426789d2145c45c93d700d21cd434540b5816a099c8c6429da5aa22a4171426780d21cd48eb40ff8e6a3b7205ac0b501fe074e0e98867224d074e0a4807f302a18f207fc0b501fe035474480d500a605244598e77123622e404688491cca3a0c71c8e79051e245a07fc1d3016b03fc05a829d242a014c36c8005035605243fa88b304ce476c8bb8393243d0a7607f829d23a903fe05a86d9053e03fa1c9c5fb2d7103fe05a86d909d203fc8fd921d043f236cacb40ff816a1b6403480a1000a052427484730fea087c90c91f5228a422401d8635319e1454b4c848301fe1d1a14fc21f053d0d4e8d980a322710a7e8d6848b2266028e03480a108e6028a10fc07f0cb102d600281ab029202d402980d5053e3a5c74a86b31166087a14fc0b501aa3a2414ec0050356035402981491166099c8ed839322ed099e359821f8e02014c36784910e9e0a7c2b140b5817a035405a84e9043e0114af085471d05087e32c8eaa816b052405a8e4681ff258c07f821d8ff62bfa103c0d51ced00160028206843700ec4b541d582923e820a8c6b30b9608ea002d0df03aa032c002814902a23e8400281d502a213a428b88b71152578c2b5806325aa099c0a48735289a07442de910f2105075613380d51ca6032c06a81d48087010c3f4821d0cba23d443f835305160cb41cb84910a7e04420eac5751c45054650c8150838f13a428b88bb0ffe071c4204113822638fa002c00521bd028e31a829c800b0014051867b01aa144424995508147001413380d501460754aac91b283ab160c75840a384ce001405280a303aa556401b829928de4bac3fd80cb25aa46d43d18fe52cb646ba0eac00504ce070ca8581d381aa19ec1ce8e7a8147099c06a81c32a16052427480a32ab241ca051ce3f27de38da002c267077a00140e18458800b070c77d82c5019611f406a80a3029242047448ff3000a45e2051c1c31df60b14065851d0ca2039c02981cd01463f2c7f18191043d028e23e9131000b00dc07380a309d24bb4146899d32b21ff43fd8d15043a086c0468849115207540e994ef0cba23b447a88df10fe0d4c0a9800502221d0c327465181aa3a021dec26703860ef422cd50b23a90ef60658459077a028c13380d5236601142c19139051a1944c988ff28ca3018c2398635053a3fca22cc0cb077a035422c8fcb301e388a22cc459077a099c06a80a50ca21a2489d46518ca246d44818e7a88b30ef413380d5014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x43648399475081e058c26a973b119504062ca8101076e054c4d08011243a6364a5e81a121e616f484643b782a626840c68041002213a448d971d059a22e4162923b113e24841db91dc820304040a989a1002209fc90d98d9297a0684878908b0b7b47ac1d0c1632e7509fe0a98041002208a413f410182020e848c745b5b19e11321d0c153134206848f594bd031a010400884e92bc214fccbc906e8203054c4d0818d008201a404f8011045213a423989a312365c74c6d959f27b2035c45c88bf116e0b14166831f06420bec135863b0cfa227c47b92d5289a04f42da919f124241ec0838101021a1fa41d091128b6b16c42da87e68b2b0ef40668153008213a448d95e1117214fc4038fed2bbe52f47d0935d1f71160e0c695dc8aeb156ca97456d85ca20d223fc6450a8a11fa2a1c20b1b2914be2a981bf287114b6af987fb28dd147694a805909225dacab941398272384226dc6192f91134e2d394c889331544a564497802e5992245c6b7120d10ee35a976a85fb0bf43dc86e4802300440a9400389d2065c001842f859a024a008d131002210bcbd8843a86d748dc7d289f11f79077e182836b03bd11660688e2a887713a420b918c82f3418486789f122bd000e48d88b91066201c2748473032e163441d983b0002000c06b960102f219543b8843b0d3510be1499490884718649f54417807e4d7a206d505230d100e2a08838872b1674aa185cd002e1242008c01102a50bce0b0882c84cf0684899401184ce60ac0084267a262474c1ca82f32356004427482672f62100cacb4267807e004413382c505a612ec74184170e1a467c235840c882f0b548ee440d89d2145cb6588b705024b54ac3834e880716fc2fd4395a3a600441ca97c704ce0b4c8ce43959132099a1a9c61d25510ce61698fe285e70044176c0d11fd50046008918c846703347fd40e781ce0e52115c7af2aa504e60668ee88023054c119822b027213a4008804101fe23ec732422b8272004411582ed09d2010407f827e85db004411580cd1fad08ae274822a85c7033481b42bba5461864954427f89d2246c45b92d511524b6ca7782f909e508ce2748011045701049af413989d2004402080ff013e1a2428b971b31824f64af088bb058a0b2416687ff027208ac15d827f0e8613a4239823284ff22dc45484e9008257849ec8743013e11cc13f8e70857722dc45484e90082578429f93d90e8663040c6809f08e616acbb78e6904ff5f74acc971708f6196c12d422b8a2205dc497413989d20044020971b05924f64c60809f0272004427495e10e8611cc11582338a8216c42d6887d2ad908ae00298f88273144434484e9008203fc23e971b059221d4af0853f3182063416682c52ede44a2008c00504fe00447a74111abfe5b12008c27f0222485c13f914305c60bb415d827f24260bcc01f809f09d214442399215241e0d4c07d805728ce12342aa855d1d1e018cbf782c50c3e55ecb6598b3117222dc6b48291050a08ac11988a9032e004419c971729ea04e429786952ace1fac21787b5104e108c6f48e030c5217d42fe882e86a7568445c88072bca41ba176c27f228609fc17982bb09d2485401f971b058a0b4c8f581c5106a55d4bb742e3857609fc25d9212857709fc8f9429f96224b9a13fc15322620b24133c4e9007e5c6a089c7530ac504468c681110226099ca5f80cd1d01099e8bb80cd09d239bc01a824f22f2658ca50411382263faa088c113000a3d3c13380cd0222001450c8e1a84cf0014774424f89d200d407f41138226474a10fc2c52941075630e997683a7201c45c9596839b0684a954113822612ec8d541c7859200fc0dbc61f32ed054e0028f3c829300d4274949112365c6c45b831f2c25044e2888005017a038a088c0051e5103fe168971a800b036400240b58b3a521a002c92b000a4632051c5cd0d9d010e0158662800b035407f80a3016a00140db80432a16144424981110cf62b7415e84c102261c6467341138cf60a641394111816a00140db950b0d7a044434488fb1d1504468da912b32b239ea07fc0a3016a001402180bd0a22124c2ce81b700a6073405298b509ca054c28740a3808600143fa91d1016a00140db950b01aa01a489888e71d01010e06a8042808b1a94a0040438292010c24580a300a202f42888043029213a424980ff05c65d3c022824f1d1903fe33d95508147028c02192150cf6144424984c3057a589417640a3808619ec15e80690a22124c06b865303a6100c05184c10576071cc108e6a814719ec261945914221c6c6e84043a3aa028c02880430a3a4634022c069016a00140db859d09d256c428b82f9117222dc9eb889f25aa22a406094ef03a2061407280ff1cf6011424084830a7e150c37e40a3808605240888113242a124c00280b5014a028c3448edd043e075476b40a384ce09fc34480a3230509fe936995922c1099e36c8352822713a483590a11c9a42349769959093255f2088c0430222071c089921710da47ca0e3ce670d863a32089c493000a02d4052821f2422633cbaa91f28223010c08880b5000a06dc2ce84e900d2145c45b92d5018207440c280e501fe22e444f93051d5103fe27480690a2e22dc96a80c11152598409e94ef11761ffc45c95b105f20bec2398a1901fd044605a85ab0292044c0e3827e8087) (ReplayFast.packedGroup 6 0x228440188bb207e5ae472e89f11d890c6e18d83a104b7018c0a98041013e004411484e908e6145caf093d92b32556445b97dd0e8618fc31588a908f6096cb3a43a180063a0a18dc153000652f471c82fd8c3e054c274816f2e26525a156d61f0b624fb2152c003005e3aa4126c91d02a5000e06e8003231908ce0d0922683bb0d9c0de9614800708cc001942503b9000e0a9800305a2557c8d541dda39e054c119816303ba065c0d0919d00225cec86f4233a31a054c00184e920f200f407f41dd82a6000c27480cf85a2024a001c00323a901b67d9819d2079000e06e800280d7497c0d0922a8007000c06791eb00da01aca12918702a613a4020802f032a5ecc2df4003802201b4035800303ba0ad447494252b4222dc96a8f19077a0edc0a941dd89d2054c001806d00d6509406781dd23624664acd82cd00025c6a0eec1532b4222dc45484e90db21444020874d2abe57843cd82c5059a14fc38c91a12d2e15ac24a40cf80da01aca1281530ec646aa035c06b019e054c008806d049a46740d091ce819f01b403580110976000c0a984e90466484c25d8093059a09348d0406b80da000c035801102a6033c0ee8011056a23a433d8153054a10bc8f542a582a6010404f8011045213a423985172e3657849ec88b90b2a151414bc5ad0805033e00882b511d2054c274802f230e17d4049406b819e01ac036801102a607768d68197034243641d0919880d701b4008815303ba01ac90d8197034216f4878406b800601ac8c741dd82a601040c6806d0006004427495e10a7e65e40a984e900825c6c16691a102a613a4020971b00d61652067c003046600bc8d8406d81ba01b4067829702a600f400884bb295a000c36c84e90a22077214bc011019e12eca56806d00061b640a984e90a22208cacd800103bb5c6c162957529c9033e03680cf2356054c01e84e90ec61eecb8d40cf80da426c83781530ec60104274971b059a41c2036c0dd019e054c83c819d0006483c34480cd1fd901ae0a981a1032e13a4ad088b71152125445f87f112224ffc45c889f2b360004b8d806b00da231432b809f002208a423995e1089a11fc2d685410c7621dc35792e311ca1fe441f885305b20bf40ee881d26fe0a5c19583990d09033e00186d902a600442498233054a033cb4490b8819f0b7406782ad00961c347e9952d04a663c4bd6939504460d3c33c831b0d3a0df43b042a5854a000c11981532d12208a152c153005e0a9401e80ad100a4b548c380031e320ef2152c02f20e508ce0a9959b2b420004ab1402fb182054a001c0dd000600bc8ea410183665604b81402f820200bc8eb40d7a34a06848ef402f846600bca1286b302a6035c8ce819b20f1035e034815309d2193c3ca80110a3a194c06b402f8466054c01791eb054a10be0d0920e854b08cc01791eb241e0044a56853f123622e446a88aa805f08cc00894ad054a15542ae842f005e054c00892d511525134a7781d10ca610ec8e7818d0342065c86b94eb0e6510be00882330d6652b429f815309d2193c3c38438854b0044a568cdd054a054c83c819d2e450a963598011295a054c27494930c9d08ce359801100960b942b69495123622dc96a944d03a20044a56804b0caa054c2b185330a6a08cc0c68185054908ce0a9968920f1040600881530466509408082e3085e13cc8f5819b211d13ce274801102a608cca12810105c6172c85e803d2e3510be274801102a608cca12810105c6485c2e5809285c7126494a997a82030044359856d019a3fec0a981012016066c7d5410182a613a421781532d120402119c2e304650936a56855d0aaa53dc12642e389e60b8a32ac1bd32ba0d9c0b18e5a89e713cc06686590caa054a1b5c1a106d5196600884f3019a19643c394ad0a7e10e60a984e91236024c45c84390b291966359815309d21954327436ba01a065c1b54655a05e068480546518f261e9a327c6d5058a024a279c011019a13cc31ec1bd32ba0d9c0b1977889e7054c00886b305ca246c45c88d5100e1b543c394ad0a7e18f432784f32bca40ba327c7f5054918f60a996891f4118c6a83980689e73eb426d8fae84ff30e46034003a356475427980030cf6054c318862d058a528413f91968c63054c3a6879b0f2a0044318919726de66047fd463182a61d8c31885cb2abd18c60a98757294117f60ce8197214227c488144f389e646aa2fdc1a1033a065c91b90f5212117d6166919889e7054c0208011000619ec11484e90d4217d42fd92d511524b6ca77826b09e517ee0a989a1113a22dcb01816f0b62463a2fac67b04fd172e16691a48b2b0b348cf4003a356000c2ca85cb242a179e0a989a1031a01a4020801109d2144448d971d059a636cacf80d7117222dc162923b0ad60bdc329889f25aa2484a2681d10e36479c88786f726b25e84a8390808b97172c13f91928b97054c3b189a1008213a42f385cb23d5179e0a9874d0f361e1c034801109d2246cb8e959f27b2035c45c88bf0642194c33e88f708761f9c7c286172f4d1656001889502a61d8c02084e90b2a47acc6085cbabc2066c0ca853f20de16fe9ae90d48b2b054c3b183b789d25c741669894820303347d24003820246cc08085952362461c03481530022246cc19959f01ae22e445b82f70ca6201c96a944d236a46b40e880032bca)) (q (ReplayFast.packedGroup 6 0x10e60d7859d08721b3a24ac04b02c64d740d495a303ce597a249c19f08be1e3ca20889110a111ee2ce848d0912005c2e9954288b3066478944519022596a226c2e92df910e63cd842f8f2a5f84aa14423aa0e06548284403a38e442c48f90a886370c6ca3343bd85ca07740158f0c876f079420743a181e206a4a79433b83e6242a115c8b104550c6e3c9958085fb1aec42b422b8a1a0744063822b0bdd0bb6083960285c73c4c0eb8f7e85b7002492842c3a162554a156c6b3292a194436a42a59c1a02ca14ec0032385096eaa398f2849f16a467e853b0061093606b9493295908ce07980f10b5107d6a9d8f2883a702a40788030811b0234424891682df621437c41658f2611443d3415da34647aa0a9d9330d9d0526b3e86cf0e9e1942087c53b01f101a60348e7e82031fd43e381f53156007c0c1402f8c8e00ba036d18b058e44ba034d86b241a0a4c8a04063b0d6384a008c0111e9100be01d89c709050046cc18f22800b151ca4f4003802200140a9810f000600bcb439425284601b416198f72f820b5c8cf402f821e13a4017806304b6054c0878003049e41ba001c4e9021e00bc0028003284a0524001806d000a50940808011000a50940368153021e00d427494912e360a044748594800701a4001816480d3000c0349214829301b4950400380c6000a080c233241d000e008800500d201b40018511092605240809086829342240688fac80d301a4031908080d3018c0368153021e00d4002801109d25c6c166907b05c641c2031c153021e00d40318011000a016404f84e908e6524448e85172e360a0445c88bb058a094c3ff821900d1035e35982e50da101b608784e902de01b408781530b56027c0088473029209340c6819703420ab40ae82a52f82035c7f190d712621614a644149855a0524156815303a606840cb818d000a0044a56855d0aaa043cacc829d0ca63f8c86b843b09a61cca0aec15d05590b0e24980050006004428895a6855b00440a981d30342065c0ce818d021e13a42d5803500c61444a4885172e360a0445d82c50ffe0944a6f8087029e3e84824907103ca060ca9b840104d718a410b41d3821e074c0a9406d821e13a4036802fad0e00bc28b406d80da043c0a9824f049a06340d0819d04d60bb4152c153021e093c8f5829d82a6043c01a801109d2145cb8d88bb058a5fda135d06f04b703447d0406d821e13a4036816fad0e00bcacb416581a240d2036c06d02ca054c087803509d25c6c10f814882cb01b40aec493000a000c4a8414982a6043c01a801109d2247428b971b031a068445d82c52fee48ea036c4e902a65bac036814902a6043c01a84e92e360b14a50908080db043c0a985ab0022528c12680d100d905260a9810f006a24740ce906f302641fa07ec0a901f9040694a95a709320b74bf540fd81e2016416d83670202571cbcd40e9832e3972034c0fd010d00be0a99423006a018c008822909d222dc45d92d50ffe4b6ca268ad7010e0c7c12f8131087a579c1cd88452b3a0b0a002d1ab02a600bc008822909d20014a67824f053a054c00283fd005e0cec1278ffa800b001401785ab04b500be0b280e9005e05740a98ea100d2000c0a4816e82bb03a4462815c82df054c0208011045213a448d95e127b222dc3a192d511524b6ca2694ef087a09aca6692bb01fe21720aec15301d200bc7508005000613a433d94cf0bce3a5a017c15301d226840c680bd000a000c3b1874d005e0024462815d1d46066c0ca8e4f328e39720aec01105ba1c1439f41498e6a39da074c153000613a407481490006230c0a9414980821444152815c81d30014017815300061d8cc6080e90336065472e8e2311c238e2074c0d11c4d00be00280031cee054c3b180032abe0b3473c4005805e05bc00292530292054c0748ea1002208a4274921d299e0a7631680c3267a1d120a4c14902a503a635e825a800b004414e800505b6054c0b7824d031a13a40748593207d03a60a9802f02de09340ce80e920e50a760a9802f02de09340ce80e909d201a42fd86192d725a2c45b98cb1175001601780bd00060014c0b40e989d2054c04f89a131b20ab407482fd299e137499e85b5053905be1d0802f00063aa40a989a1034252f40018e39076e39e2074c153113a22dcb0185b102dd00be074901501a200ba074c02f01d208ce0688fec81d300bc0a983fd05fa00bc0018458805f00bc929802f02a603a4119802f24a6054c18d81d389d2074ca13431b805e05960018ea8805f03a40a984e9008200bc0b280ff067647ac0d08ffc82cb059417e825a82cb00bc0748164854b03fc4a3416582a6000cbbf8ec282bb05dc719410f80063a02074c00302a60044074815d054a0c6c0ce8197077a059408743bd9c7e093c842431b82a603a40ae81650006054c27480cf1d190a968fa824f1d55059612791f282bb03a435e815309d21444020817701fe3ff4a5e802f076e3e8a074c2a501d20c6c8d6818d0006054c008800509d2065c087803502ba17f49338b29084505760a9801109d20b9481f87ff1176565a087c0551c52395c05381e5299203c4b9d84d515ca05740b2810f00e90c6e8d68153033a41ca074c2a5031a054c008851100820c6c1db80e905ca248445088bb12350ede0a98041031a000c00884e9032e0ab41628921114e) (q (ReplayFast.packedGroup 6 0x2c9ff884b117208e428d861702a246bca129211223242dcc1481c5065a063c50887df1761054606280290a720af405387a3125a48dc11d859b05d60f3c650815107be2e7239ac0a70f461cd4a7e91908e6b00e490f9505059229eca6d880d2c3e053c00593ff109614fc11c835102164314b2a85ef865a117c91b4309b25e03442f783090e6a502c44982f72d2a508c40292d5305a3f9239ad92f0e6a219c275833980720ce4b8d473589d600e412e86b18c3a4faa184c02901a21c1435887a3003a009c15383078f46009c00e80250d661b3c3cd8795311a165c3998573277e14f42a884c4854f1414382940b0cce0c24cc28357095a1ef415383070ae61a74331875a8d6317bcc979237330e20243ff80390d620a4cb0d8fee8d63661c40292d50d6260b417b940b23c11ac680c8893208117bec9780090d620a4c32383390479162ebf88d68818b03148984467806a5ef2182d54b0011031606291ce84570ec423340c5818a00a474040c5818a219c1158fea818b3cf4115867d0e6a13ac30c80c528160bdc182858b2cee4c7a2c5c03f0e824faa182c6190b0e502c17b85050cce66143d7803f0e021acc9a4889309d6177c0048fe500ba4c7c2038813102e436440388dd2bca02bc2f79073058a0744a3a95ad2e5d031639a8f3d045619f401480e30a0a1acc382831d2066161c30c84eb007e1b642c596b92d1622dc45d92d5018a1ffcc1681d903b6586c148828502ae50dc1824735845600a439a80e28e830b247f047358c3e19f41158f3d0db2474c449831d00123f9401f84ef00ba59ecb2e88b9116e22ec40392d50ffe60ec06092e72c3604c421e828503bd08ae79e80290e8208acbbd87351d1d08ae3a085870c3213ac33e8f3d007e1f9c8e986a9082e08ac2c593eb0a2a0b1433488b91176201c3ff983b015a581c0c6814f20de461c86a805729920edc078812308165b5a3f3c4eb00f214143339985095a1ebc2b595b68e833cf401487e701a2187c3a08e8e8fcf19f479e80d123a261e417b982523191ee630484ac8f6b15ac2f647718c3e220a3b5cee90e8b1d142414763ac363b82062c4ef25aa22c4ca580c48ec31e3c1ce47578052386a3a6c29d24f11d06a82850da7ce146a233c2df08cd0c2e2ef850d014e4b0cb5d81d103de08042f7834519ae1bfc3ea868a8457161c30c84eb06161c143a0805b2d724b0c11588b688ef11dcb0e474780ba1d023a2c1d70c326262241c4710072017405086192d72626445c88bb0c6a07640ed889f0ffe5a64241961b0a820a44142822d2ad11d0623b93008e7f13acb8e473d853a49ea014c0cd00511cd6b8095048def1ebc37b47238daa1e4c12746fd808e1aa20e9c04903a51bde17b95528d870e04a7946a9ab825262350c29d23f91a6e896919b058e462234cd4bd20e9195689686551e7100a606a80288c7f3e9c80c8493200d093e12785a90a6e5a4a1b5d2092612482a120d29326124a5a0fad02d252e44440eb94088053470c33e95c50c7e00a40fa82412ba664bc2f39033202a0dac7fd45e79dde3b7c7718f1f1dd916f63238722848307d433e8029125a571431f869901ba40cc80a824106d753f47eb424186d647ac7e685e71f7507d633e80292b8a18fc2de992f03ea090435987a10acf4f2c3164241aba6456c92a8567048107d60fa8f668b7b19f406e95c50c7e46ac0fa87bb0c590d8682e82cd20bd07d67c584ef0a2e22e444f81f4848300fc0ea41a783da5272014c67d0c7e1a6401481a701ba40bcae29033202a52f42de83611fae191ca7e82412a1d16f67d194fd1f3d069e01486990cfa18fc2de80dd034d16fe0cb96852bbd069eae281a70b7e13bcc7c971c8b7f1b0c277865d21a258ecaef41a7ab8a0d840d3929f0cba45ca0d3c1a70d850d860d6804902c6568c920935d01e253fc0f381e306c25cacb4983888b7b18fc8d545678592461a014c6990cfa18fc01485bf0d36571481985671fb23f0c8068647032a1d022b3c5bd2b8a40cc7eb83390acd1a6e31f867d0d3240542dfd5c50b7e0374277869b0d525c7234dc4ef23a61a6c8a19151059a5c7234dc6690c8e5fe22dfc0dd0d350dae3348fcf059a3f32014c63f0cfa1a6435080292b8a037481790330b7e03ec9ae853f2c06228445d8f552d720daa2dfc5bf297a19a47cf45bf957e3e7c2df8fa48053571406e80290d5218b2014c0290d8745dc0e392128d6313bc02086ab8c8e510a354c669228a0b348a9402989de069c02481632b464d740e8853f0051069e27793ef034d1a8634c863f01ba405434dd25323e6071c8ad46998cfa571431f8f671e523b8427793ef1f151a561638f328d17194c34246898cd244fc166914e8cff0bac36b467d853a46e232ec4ef27dd196e0cb90da8cb30b24cbb46578c3a49e232ac2d3233510be7c281af085e10d231fc4b30c7d19461c0857c8c7f18fc327c29d24dd18fe14e80dd225a3dcc8fe9433082d18ae14e8f388b6b1acc2da94e68bfb13ac27790248bf7186c2c395e88beb22e446a84da8a27161c0cf85128bcf06542b345bf8342159a2dec1a1032e3ef22dac59f092216c62a786ce8b27541c6878fa4816b06bc05a45678c8e159a2a2c19911f913ce17296b288731e4c9b440438e021acc0d7859d0872010caa144e98dae562cab244dd8faa312a269c59d0475) (ReplayFast.packedGroup 6 0x21ba0d1c50502ca093c3be851b116e4b540d182930ead068e3ab986b0fd6068a3abccf919ee1f3467a4355a3d60d547d1474197662e8c3ed8bb08d570d84086831b00220294a84850500521aac38081652dae1b0cbed82930e6b243c0ae81990c551b0e162803909a608f4b6686471fe11ac626293be8d57043400880a52a12141435981650d9d18fea0582798cce17bc13c816e849f141412746398dd65b02315d7db03461d840ae45ef8a0a199ccc284ad0efa650a0b6d86b0526464a086c0290636043438082bd00220294a8485a50b4600e40b68361092614e436682352cfa131c94686290ac6146c67b8753117632ec3ff83f90116586c0828fa48a7306ac77d4235acfa4a3431485630ea602dc5d48c2f046a2f8a249c0a52a121acc0d8967d0aba5344249866b0042610a263d86b052618e2249c0530b4a169c2d1886f046647b415b86c30fed05b6086870100220294a8485a3063600a41b084c702da17bc3a084930907405c8fa925d00ba239a0b6c16d0072120c16287350a7254e4b66862a8a7300e439e86470d5618e2241c0390a72191c358803909060a34b668449201d131e15e85a3098e17bc0d5874109a62e7424991f5058e48a2249c49310ce18fc7fb4493a45647e484f849324c91d0639a84d3858a46c48d688671fee112480344c78b4605b401c84d30e6a131ca9c8689ad9a40ec78f9038898f00e439e86472dae120c3c386890a8e131cb14473d8c3e04da39ac04f036202ea269c2bd00720b1436685390c8e134c358d5390d61134e01c8483051a612cb66878f201d0f1603c850509a616942d385a30466013ca7f98f325ca0f12269d94529a10436008831b0c62134c28286b3014a54242d1816d00521b3cac582c506c21144a68874f0ea2213cc4182bd0e6a17bc6778cbf021a424484e844921091cd601c85390c8e18e414686ab0d635b3481d46ab8d12067ca598e6d201d1a267d88477218918e690d91eb033e422a318c5050d6602940a444d38d66134c368462ba01a0b1c7fe45efb0d60a4c8fc4539847a0a4c11e986b09065f6a269c3610022141435980a52a12168c18d80290d9e1144a68875131060af405b8c3c89074004241921e88a314143358639044a05ba1b0c0cb00210c6e008830b8d661c1417086d086135344a844307925a442a182c31b0d9d0a9e03c94d2843f017420340118022470a062c4512c35004614e801122ca004479480c5043e14e4008802901c6224c33d83052255087e00880291cde00440628029043e0a9c0718035125a029c11d87a306120b143ad8a2f060e187427594251ad2541c1b042a780520314008821f01c61acc053807904761e8c2cc82a706120b1441a4309806a5c6c2759134854f1e8c01a892d0a0a1acc15382c5060e13ac3ac861d2bc222e46b4853f045e0634a83890106c219ac31c91ed056e5fb2183d147059a48da153c03528465c6c40684eb27fe451c0d185ee843f087c16294a4843f00a406887052846119c40388b9060e1d647ed4063853a00a475a401180520a7400880631d69054622f861d2841018e03180110ead018e00880c50052018c29c80e3112619ec1828e7a80c700a403180e300c600fc062801100521c14c97830721ca0544c97892d015e201472e8e2b1de206548ce4151b25e38bc87297bc80c7031449680110052029c11d80d10f461614031815109d6105c74694251c7618743184151818a00a40688011125a029c3d1823b0b0a018c275803f082e1aac74a40639d26398476a941529fa0bdc756931b03a250949e28e48802305443158151018a00a4008853901c6199c28299850e021acc9a48799003a009ca0582f7054e3d042758ee900ba590c96a88b729050046008821f02a200e47a182930eb222ec3ff876280230c240a88063018a08ec06880a70a0a1acc16280112dae24042e3866b0922006431c40638052054410f80d10476018c7c582bd0b0a01e427586b31e9e1d6430e88bf116e4ffc3f888b1064e0bdc185430982a2134c1848f8a89a7087c0a880c50052034403184d32a6a2284331c8bb0eb1134e3598f5309a60b1416388351ebd134e27580390c3a1d64af08883117222fc45d853f001621249ff87ff04720cb404583510216117c0a78f092caa3d7a10fc21f02a2031401480e30e0a0c1c7a043098526191ca3d8ee0843f054406280a70f463e220a8c30902a213ac01c861d043e4faa0a8c29d018a054418484d30e021acc93c87a3002a009c8d386cf0f361e5424886632ae5134e29c87010cf61acc00487e686130544062829d061213ac269868904761cf420b88671ff11a263a082c50eb61a22269c4eb007264bc32a86b086130544062802906121cd426980e28e7b480c3f4902689a70a74053823b09a61e8c2c2910724024a1c9239505282a536c4fd880505ee016c85292d329864b0a39ac1510072031414e992f0caa508c40487ff01a21cf4149961b1fcd0c260a880c500520a7418480e3014e1cd43d181a2861364bc32a942310122284a9a9287115e00220a8c0c500520c240a880e28fd743c4b2d90008fd30174a6d47e7b2aa2aa20a8c0c506120544275823b0e820b14334875b8f425b5a3a0c0392e35054606283090d66054416288350cd1054606283090a72029c3d181a30e6a00a415e892d0072508ca6c880d100e)))) (q (q (ReplayFast.packedGroup 6 0x294a848079016e17ba030c0610022018c02980a50a0a0ab2031c01105c200a415e80610016450cc3582c50c621b34b3e8a11251a18a4a108cf70fb633d2030c00b2266018c008800b061645dc05295090b0a018439a80e480c3018c0058061225600ec0c9861922e9064eb7f854720b5018603c8011014a542428280290d66013c030872280c70044005830b22ee018c8ae9145007664e44ab406386c20044005830b22ee0294a84858500c6039609b803b03261864b5c80e5117264e444f83928327451cc9c8fda826f418489e8fd1020300dcc9c40e5a3d6040482e406386c20044162800b06160294a84804f0376187c8bb851b117e064c9ff80e50466018c3b3912b0a3622dc96a805d2c86028445c889f118222ec238803b026e5bfc23f87f304ca18ec2a08932832722e445f88bb113e4ffc3ff806300ba4fd489540639f9a018c7e7410d81e216942d381bb009e14140a3973703f64dec2224101833e1932031d86b0a45002e0088029053a002c4e482e900c61fd4a508101021a3adc7208e590c3e554446b8ea4821b0404008800b05d2018ca5087f500520a7418d82bd04b6130401c8193250649144b5810c8327272406581c103c20a4c4338ba51f52064c7e04101820200a476180290022002c174806329420d5408089c9116600cc1bd830f1d510dee7258eaf0a8e187cb7f41018016018c1aa801105d25284080435580221acc052850909ca167c17489c900a65254c0d410182024a7c1b091ad007225ac81741018072004435980a500c6142427285850fea002c17489c90052036408081e105265b341aa8fa71f7e187cbc48193117223542dd87872dad0d5601c830f8c8e1cf20f0c1e123f2406c02e877083c30784a598279914222ecbc441e180723ec484596352d99040601480110016018c35980a50a1213942cf86bb05d201e4b60866b0e661e7436986eb2636180c358406380523a04008800b05d20a74031810125020784a50928283c300e4149875911761ffcb0d810d8196408a080c01100160ba4a5080110016096c03180390022002c17489c9053a1acc06c81010196078408684772025018e008800b00c6096e02988b280c7004400580a52a120574031802904b654e4065848300721a2212dc01100160294a84815d00c600e417489c90d66032c086825b1fca64e48d8425ba3ee3fdc3a391f8821b00e4086828d2d9a1b543c3873d0c8e41047d88547049d043601c861f026e5bfc32385472115018e17494a48017002c0868062846f14fc127410d80160a748dd8011021a0c2c35980a50a1213942c287f500720d84005829d0d36466c11b89e1036243a211bcff9051a1122086c36100160a7418d810d23761c04008829d0d6608dc367967d0f0e14fc8de824f8bea5ae211bc29d1fce46f423b874523dd043608691ba83c340949009939250d04367f391bf0e8e46f2080d1ff240647bc354920080170d84008810d00160c6c01481010fea068c2828e83014a014c15682c51d363a3c11b8ec6820300a418d8011021a1fd41b081a3001604043fa80a52a1216147418e8f058e078411bc28f089107867188e630363066434b41a3814a542428286b328161c0413c410d8016004405295090b0a00a40b6810d2cfa14fcb83851b1172235473c8e830f1e16da0b6c0a52a12057628286b30e02199cc40410d86c2002c18d8029020200a408682c7098a3a0cb8386291a4a1e3c6e386cd1b8904360868e90828f42c421b83ca8203389c74c865d1d3d02de05295090b4e1414a0587010cce0c3cac59985079602dc080410d9d1a3a5437e8e9280c306c41e2400b82da00440529509063604341b081a30b3e161428280290d6608dc0299325091a0af4b3e82ad0b6a158cc3f874b00c25a4c113800b30d65f6c149815d098e18aa005d6930d9a0b1405295090ce2167c01c85050d66002c228831103c2183c37f8147094203e4c7941e1858a141437484ad00b6022440087ff27fe22ec28d81e1065a117c8ce41e18c3e483a030c505093e1274300983704b61bfa005c5df00720294a8485050c2e17dc2f9851b117222ec42487ff0112022cb0d800b00b6017c0308239095a0d541c886eb284261241bd884303c2317c3ed8c5c846f05b400880a5063604341b081a30d7654242c280290c7e1c0415e86ab0ac2131466f824f19d61b343d3875119c6329411b8cb8849f0294a848671198e1acc2668ce10b5e093c65283e5233d13363f1821519da1f4466a424f8072134c12786472d9a403c7d88fc720761334af7445183e61f04307416d80220294a84831b06c2068c35d850500521acc39a86c3264a21bc15e866b08a2610c3668021044a61f48f686010be61bfc188844302da336a361c02900220294a848585063604341b0863f0e021aac3618735809e06ec05d463f863604341b08011014a54242c2850500521acc31f873480fb01f40b74735857a131467386abb0d65f6c149890f02ba0664315c6972001093e162823d09a5068e014831b00221aac99281a30c56043405285052a12059415e86710c524a34127462b898e18aa127ccf71992093cc9d85a8849f1cac1bb8cbb07c246720d1c0110d564c94c3e928d0c5202942829509021a0594014831b057a014c1b081a300b6093c39a96e126011cd615e87570e6a5f6a127c7310efa) (ReplayFast.packedGroup 6 0x954cc483ae836300142828055017203949209615024e007c01580ef01e60954ba48137027606c4071931b098a12a49df86f300de381a0d8c505026e06c2016d2c9005906c628280b9000a623c07182010406031c0f8955303463124c70861d32e5068e3a7934c82bf25145f58bdb0fb62fb20a6c0ef0aee057c09f814c833306647be819f1e0506660d0819b215505d688684591ef905c616d8f8082db493430d924e81cb3c1c072415da9a206120a4d72b029904deb848028821b627c5e18bb5176d039621593ce8173528c00240b79e123e5c7c985fb1ed902361058dc480df1d3cb95406d9be637bc3ea8db480d32ebcbcc8c4680c32fd45de83d7180d010e91b861d04fd00ce28286f5093a1852017c05513660e24a8e8577094e01bc2624029898a129a010c3f11849004600b975e801f59cca92943c801758fca8e93be800b002c3278011014a1acc2828005001e1c04333998526921e62007c011000a1acc072800b005239fc00286b3001e4f7ca12800b246601840078361001600440029425014a1e8c0178306801f002c0148011000a00cc35993df014a1e8ca8480210ce244bc021800e80c343740c89076808701a415e84c50072437466381711fd2471c27c8d14801f01a415e800f21ba00be7f4907702ea471a007c1c9001d008600880a52a121acc00293df0ce2002c9198029006601a415e802100da328401783d907be0f9c6518c9f12ee32aa017c1c3173900860178011014a5424359800527be19c40059233005200cc03482bd0042004400286b327be002c014803300d20af42628079014a10acb51966d174a089cc1b80b9006100be002801103920294a8486b327be19c40059233005200cc03482bd001e00862628505014a1accb518cc712020f9c675400f898a2e92002c011000a0c6c0529509001e17bc03c81a2801f0294a8485a302d90016014800b1d76002c008831b001e2724010916d22ee450483283611faa22cc02e805300090086008800f00160d84459805300723fa48d4896b239100160029158801f002c897800f005e0d840058029063601a400880530072002c9198fe92c361ff48e2918b011a41da007c02f06c2010c0058029063601a415e800f0022029435d95090e6a19c43598505058a00e40059233029221bc0dd86cd0cd63fa4c21961b0432008411287fd23da212430082390dfe0d442648311088632da007c04300520d8418d800b00d20af400880a52a121cd43388505058a00e40059233037605947f4961b0ffa2004419884927fe003c11c84c90c524a341968ba924120664875400f801e471486e8545238d00be01483610636002c03491a91fd2017401791c88087002c014831b00d20af402180110a720294a8485a50b46002c9198631092659f43668235251a18a42b18cf70ea60fe465d404380160d8418d802900d2010c8d480391fd2586c3fe889f238a00e4a59896b215d010e00881ab014a54242d385a3001600a403482bd0d66013c39a8233021a1b34021840f071a42c41e5837d0742084498c8cda808714142d181fb03ce53fc1d08e4329a20dfc335941680170a7405b912d005202dc14e8eb50016004409b80b7053a010c23a80d9014a1e8c2fe86b30e0211348fe828d237a018414680391a2a075c86d40438d66002c00881370e02113402186ce82a34ff4afa406180c2402209bc29d016e44b4008800b0d66039405b8029053a39f414e80b70022029400587a3026e17f401c802901b246fc149815127de46f4aa8829d00c248920a8d2011ff2586c3ff8662826f00a414e8011001602dc09b84eb02a24fbc34391a682a30a7405b91be826f004400580b7014a1e8c3a640b78022029400587a32a120574008800b0d66039401480b71cca004405286b300164f7c0198361016e1e8c893986b047a04dc2758151219e3f440c9d6e72cb50546c3581b0826f457c4718fda816f004400586b301ca064c00880a5001600a405b87a31cf23a1c11e828f058e04dc0a88eac832700440058029016e00cc7474137a7de13ac74240b78022002c35980b701cb0ba441a40b786c204dc1498011014a1acc00593df006600e43d1823d032602dc072919903c2586c3fd90d9321e46ba0f0c1512031064e14980390326078211ec011014a5424359800b006614142cc87a300a612442ab945b1412171c7c286cf0cd6610c01091ed056e10c42be8769042e0e0409986fe83c33fdcc3984ef1a29064e01c896b1fc104de00880a50d66002c9ef836100721e8c09b828d1fe2438c23c91e0826f00cc90940e5858e466205bc2930072191c11e944309d648dc163919080c30b1c0a84033814a542428287a30d661c141708d35120219acc40400b8022018417494a1002201844e4800b00520d840198e711c4238dc27788b300a65abc735403386c2002c8bb801100c2272401480d9116600cc02980b72fb65b347ec40b784f204dc1c994b332724172031c79d0da9018614e800b225a004403087f5061602dc03181a2816f002c0148e65001644cc005917706c20044052950900c20c2c2c281930e6a0394c35830b0a0a02dc09b81b180765b347e540e58fea03920c9c0a52a121fd42c282c501ca61ac224912881cb47ac7e681b1219502de052805305590186030800b00523992030c011014a54240ae806080c7)) (q (ReplayFast.packedGroup 6 0x13ac2f8412380f2029c00283630a0a006c07780f32a6200a4c3c857c81cb01e428286392d75010e94681148067010c0918033070a001402a80e502c64904039802d0a0a026410481f704165b3c9df86eb0dd2115433883cf0c221cbc2be41c98c3a187c7c885952431010e002805501ca058c92086b30ef600b4b0a802b04ae4a4433886cd058a049c0918281006602e406680730966141404c96cf277e1bac37497090086115c10a8c51044a072430f8f8724a618b481741c9839236346b841c9a84247aa0a6d8e731be31320a4d62717c5010e22a81f328ee010a091c033000a0154072816324821acc259802d04a20954b338a1110b20b14366802b004e14fc1e7812325220634104820b0a6616a43e0806f022a05248d4961f1e75052630f8f871eaa494a037d2331c0a024a019c00501ca02e4259802d029a00cc158974908de54940398505013207dc10596cf277e1344374970900de0462019c14d031a058c02a82552cce284410481f7041608841da803309a20e2208ec5a12ec50396072800500aa00b405c850501c6029c03c94ab0dd6047428280b901c601e4a5586eb000a623c3668149295a5b020ddc5050dd2641c25641b1a93a18a20a4c50501c6082410594ab0dd61bbcc1896c103fe56044188118827f141437487b8823b0ab4b6040e581720474072811d0172001402a802d027e09541c3932b01c6141403c823b26361bac18684ad279e049c9978216827f01540e4411d817204740f780e2823b001409f80b900aa00b408e83c92d52095c12a86cd2656261c002813f023a14140718203014e07c41a280438126010c11281298c3a638208ec055015203c44d997ca82334a34049cd37230a37d43e88db68087057c0219232806714fc259825110b24a3416286cd07960454049402d800a00b428286b3023201cc0f098ab269200cc02a81630352082c08e823d01364d8c24e8451251a04a4679974d1bcd04a688d9033254a075c646411d805a01cc35984b3023a02649df812900de1b3a094c02d00e6047404c93bf006602e4282811904160df41198163000a015409493c70f821d9419f8dc50fa6375208ec033017200b403986b30a0a0464105837d0466058c00293490966063402a809b04a2599c24e82c50a7e2164228814701264a343038114823300b4039800500661acc02a80b902320d8c08b811d047a026c06681f7029201cc282816f093a0bca0a4c09d136504660d88005005a058c019820902321344ba4805504aa599c11097df0711046600280550a0a00b4066816300e612cc05c81190546026418893bf2aa64f1c09488590f8d046601982090362001402a85050d6600b406681a90792058c03984b3031a02e404d825104aa599c162802b044214fc049831102de554c24e82f3076a173c0a48119037602c47aa880523ee439c7788ff683773e244f28f508293481c08cc1191b4605241ea8dc0829335bc66183231a7d046608c83e107b635b208cc11907da362208ccd59196a0c8c69c4115822a34046cc4115822a0fb41f08d86822b35741ed8d6a812748cc91b84eb13ca024c7ae402d8a0a1acc05c802d03c20396ac180e2811b0f1c0a3402d800a02e401981bb005a0d8ca8e850501c652ac01495310af21314946808c805b001405c81bb0a0a1acc02a80e5005a046458581152ccd046600280b900aa00cc0dd80e5036208e408c8148805b0dfc110802d04a9052600285050d6602e40718209014e01e4a5580310292090c3684149ad821bcc03c83b52a6205243a78e068473001402a8033035202e40dd80e50252599c00f86b30a0a02e401683ab07920014c4780e3295600a411c86f50d2646746b98d8b07aa36aa11cc6f32d8106c60fb803282773e041209250826f60446c083d51b4504565859669026d00ce28286b3000a623c09d836d0362078401980f3022a1ccc3df86fb0886085c01282fd0c5100ce002813b0a0a1acc11c8073096606c41b1836d00aa02e411e8163013604942af8533006608cc0f0826a847b0924368423983621acc28281e12b0608d605c80e28363001409d836306da1414359988f036203bc07983890e665a4ccc487bd278d06c609d800500aa14141b180b9037606c40b1951d019a0db409288592e565a4c17992dd062207b43e39552844f3c6c9ce9238844b05d491941bb8a0a1accc4794ad060a1b3c2aa81a309b21bea0d8c0b9027600141b180e30a0a1acc002816701de0e24a98866f0df1059e053805513664fec017402d870e00b4160413b800a015405c81b1027606ec11380550a0a655c112413b817200140dd80b9000a14140a68167036248cc02a988f01ca49043bd9615024e05d400f802b01e604dc1e482570276057c3a787930e65059e002805504aa06ec0729778829b12cc0b3974900e601540a6416780aa095401582210246059ca8f422584a259a412a82c52f56131429f81372c163e04b0f925083631414359800500aa02e40dd81b103c20894113c1632c2a00ac12a8099044d08ce09984472aa5089e0b181270ef601cc28286b326924efcb84806f09461f0437d84431c0d08961be8383058259a4c5580e2806714140f087c100650786229844f0df506c600280b9037601540d88257039300ac1109372837714143598055311e52b425983050d9e1554013877b0346) (q (ReplayFast.packedGroup 6 0x1a488d90b9253e48e44bf9256821b141405484390152141435984972a8626cc3c9814703060784302836f0df503d628d923280c302e4071801b014e14143c986b3005a0014c4780c7288a0084021824d0989010e77a8c1880430794b9681830b4a1ddc2fc8496803700b4282800500c2048c01081cf041207dc105801b05620264b6786eb0dd203d4b4e87650231006e01681cf031a01cc00284b300360cc43b2875d04a20df439382c5079606043fa8042803700b42b081cf000a01c400d96d729be062c858969d0231006e05486b3003603960bd929080e302a4c4786b30eaa53449484021824601840398005009600b405c85050d6601c419880e51dea043404d8021042a08041d1846f0266111c37f816731a50436039804b02e6091404c84e3277e60dc0184021805a3bd425980b90ac205fc086814d004261940d8c2cd1e7900860108c04829b2ee422f814c821b3bd491991eb0302381428d88b911aa04343758dff21f648ac91f85b9212d04360868bc7063e2e8a0bfc02d1dea02e41628181029a117c6048c0f181a2e8c3c78683253d05362b09865242630846118683174d039601680710662018400284b30172039422b821504020e8c9bb81fd08de1cac0c395d1070a111cb6b857d058a092494698d30eae05240cc851b117e4ffc0a6832904be05fc6fc8df51b322de46488de30bd64e920bfc3e70f1e096c94e414da422483cc32908709d6144a0a4d233246e3d6c39f92268253304460787cd181904361908bd50fb62f5a072c02d00e20cc40918061021a085c072809303d24a32086c6b30eda18a2038c12300c201cc002802d02fe3bd40948215040201c404c834926ce4efcc1b814904965a740869847182d05269e989aa80e304a410a802d02fe3bd400281230d6609441a1807125224c9c3388c01029a0524c72923882cf4a3424e860e825300b40bf8ef500c20014091850500e602e40ff82810562026415196cf277e194c37586e9306e08e410b861703625d2422a83cf0e4e0d64543824b0252059c8c6423984064f94005803303e6611ca1741ff9dea0014025825104aa0b1401395090ce200cc0c0d2331c0a146c45c880701623d6a0bfc061000a048c282807302fe0ac404c82a32d9e4efc37586e903a60604a1f8441030657449e341d383ce002a0c0c04b01ea5b5c545825681eb02a4039824b2a12060407a84552e9105fe0548005096600b4c478251058a54243fa8561251a53443148755264e085c0bf8115246648dc27581592331072628289b3031642c40a386fb078e0c42079d28d32e50236282804b0d665b1c07984972e920784046818681e714140c2818913664ecc16140c78a0a0784ac14061805a02e4002850501c601e4091817500c252b450880c7039e0824a5587f50dde0462063c00500c252b409180b901c6141435980a729ce14ccc47802d19ba1ccc3a98a1100b20ab40ba81d304024cac03885e5092e060c77a8c5080c302e4071812300f214140ff80c701e60182063c3a3040204cc98d4061805a0cc405c80e3024605d40028079042e07440f881ef018e07940f58ef527ca090411c98fd03921f1c0308727295d07260a6942e80c301e428287af0dd212b46ff856b0e82018418f81c924190906053801b021f043c11d423997862f043ed8bb883ff02e4071812300f2141407980b901c6048c0ba802d0a0a074c10086392635074e053821703e207bc0f28ef527ca00ccc238345285d05d603c80a70a0a1accb5d86eb306212b426286290be6539a091c6b30d9d04861b591f0822f611c6f84033928a2f645f683db17b500b605c8005006600b44af8163295a131421593cf02c6020e07181fb2b0500b60198505005a4da404e8792805b00b40199363000a0db405c988f0106045c09081a9041207dc10594ad024601cc0ba81d32856518cb4e41d3a51a024c28287af0dd242c4256856b03a607fc11c8db907ae366211cc3e507e2361a0ffcd2b1a521f6c68d41d3a46648dcadc85870b2243e20bac09d0035048e28280e300f203ce31c94aa8107020c35986d481cb01cc0ba40838246001401680e50a0a01cc019836306da623c359824703a607fc04182390c2203cca5b4239a7ca07cc0f6811d07121ccc2b996928107020c09f821683ff0394039800500aa00cc124809b048e074c01681230a0a0334259936301721acc94681ff042e1044223844326ce1bfc24e823931a66384113824104b60f9c6fa86831bd5096e6cd8c750bd6364a120ccc907ce241211cd23320163d6c2b3922683ff4a34100809302eb141437493170959048e01680e50066080c0914129a46647ac68f851b11a604a20b3c45f180504a609482270d0a059c3ea87cd1b5d059e6a583211b6104a65e483211805048e039800509660db402a988f0c5203cc2af8733024a009435d40f38a0a15cc2cf84ad0dd21852072c033000a015405c850501c6029c03c80e5295a0ab408d801a81cb02e40718079014e00140198363005a015428280e501e6046c4d9892902cd03ce05c803302465b5ca6486b3000a01e49b1836306da0154c478505024a00a4a6380ef01e615accab932b2a621ccc1e4821730f21e140e887af00c2611c094817531d21f7c3ec8c0e825304a4c7481c90fb22f0a030c23900c208940ff98e0847348cc91b81ff8a36) (ReplayFast.packedGroup 6 0x4400294a3070a025c173806f0e5602e2005c005012e0b9c00894a3311e002c1c380630b323e1405cc57d252a1314b3680e280c7001417380628017001404b80110d660b9ca51850500de1e6c94a86cf098a02e4a8e800b01c653c425440b98e560e041b2857d2cd2129a037c00505ce0044c47806e812f001400886b32946623c28286d51202029c04b406f9f0a018e11d80e280230014031801105ca12ccc47863d00de158403d80f3022e02e428287c103e60434399857322a9043635987970786047205cc2e531e214140398161071207b42bc949d094e0264a6f406f800a0044031804b05ca1414c47806f021a118cba480b904ae046401581ad03c65b1c0ae879d2dad02e6039804b048a02740a580b882330434037800500c6004417284b30c7a63c4231928d0c525d2409780d5045215840b0820906ba2c8460f991d17c50436314810c822f0da43ce8754821b0014c47801100c601bc08b863d251a043208bc2e5015206b408b8369048a53443d283c103ce061a08bc1ad00960b9412b842d084a00ac3ce83c102ba078cba4410d821a01bc0028063022e026412280730096141435996cf277e60dc018823d0dd229da08bc063000a0044172804b0a0a01cc037810d04ae009cc4780992d9e4efc08b879d0f2e0f3439941178dae1ba4049410da64201be0028063009601cc06680dd00220b9406a98f1096608a4279825111d2537c9b18629251a15840378463272a1004209810d06225b5c0c4820105e612741ae8ba92f862ef461a8dff2ce22f3a037c00500c60044474804b251a18a41728253004e09449b1836901aa623c35986d10daa01bc030842106ba09fa087cc9319221f34647410d80e610ac0b0809a81e70ac41af846902d20ed2063d9051bdd02e604c84a680c7004403180b90d66001417286d50f2e1e74c4787330b3e031a072c1e10f821852046c5050ae6167c30692910c16007409f407ba6c64c84128406380f6018c002801105ca141435986d50f2e105447c82510756023203dc0630022141435987050afe23e419a40638c52018c03d40c78d664a4411d8097814a038a031c00500220b94c4786b30152542403194d080f702e4002801105ca1acc36a879d0f2e025c06395090b5214dc29994ad098a4efc00995c700f651a41af995704dd031e00a802714ee094ccab95ac816f37846ee8d7904da2dd204bd363263a0942046d957070e0b0496482710dfd020e31480f2805337cc6f887d11b69004600880d5005100b62758192805300440529509000a0144173950b0a0a1acc51094a30da20ab43c9802d04124da4cab93212b8e51140dd969f098a0cfc8ce80290fa65b4a014cda9005101c6c238117320637ba037c0a90611018603985050dd21da42564043833248ca016c6cd08720942010c185030e07f424b401ba78e4efa005c42b0015004601680050022006c010809500861b3412883a72725010e008802d003600840398097277e4c6410885052d9e1ba4375842b000a12cc102820f03f605a40b0856108aa010c77a867131a6242c946404382821acc03883730e561fda010c2050172141400286b301c6020c107821103f601e498d86eb0dde60c425684c5076605aca5683a7266233743b6949307963bd4019806e803700b4008820501720014091801b0096025404b810d0085006e0918505005a004410280b9000a623c071808303f6029ca22931b061a0ebc0108ef5183213143c9824c802300b405c85050d66006c3c38061031a073c104820b0152004436687f525221e4c0be991b02324a3401481b1231900a668b8d1107aa346a008c02d00c2073c054820b03ee082400d80b9000a1acc008804b00e60334014808d0562562c9c9825700560722014c005009612cc01681cf0152141421c802d000a073c05480b90d66094424b82c503921fd40be928d0292150c6da83d51af1004628286b3005a01840fb81cf031a006c05c800501c60a9c03c80c7061a511401483873146023400884e8811b02a435980e5049500a628280a90872001401685050d6602a4c478251092e0b14bda818b0fea1e4c3a49881049a00a424e960b251a02dc91c4061803600b4282800500c2023436693a3021e012c158809927265b3c12b86e9005604ccbcf82150402060c77a8bbb1802051c1ee984517d61f4c5f74147a466381460b41338d66006c04686cd000a0184087804b005a0ac49c98257004e4a440398099277e141409981650c0617cc10b4133811a006c0028061021e0ac404c82a30fea074c1354119a46648dc1ce919e821f02e428280e32656029c0ba823b042e07c40f28164811b018400d80b90a0a001408782b101320334046823308dd023603993bf0ad6001401682b127260a8c2828281017204cc77a80a9011a074c2c2958b0b46085c1628617023248cc8f5923709d6146445f88b727fe22c419386f70bd904ce002804b0a0a5b3c03986b30da200149df802d026660dc4d2824a8267001412193bf01521fd4251410f8036018401680b9000a1acc071838700f204cc08786d0826702e4cab944526565cb40f285a304d504860908f4c816f04ec05b850d016104666b983eb1b55043e053810f0495018600d8505000a0184366825126d21e4c00a802704a5018600d894d005a001405c801b00c2012c0868ef50966))))) (q (q (q (ReplayFast.packedGroup 6 0x6616e87a1055e5eb4ac58fd3069e5ccc0969393003206fc9c685532e0903d600582af00420b74bd6800501ea0164a5697fd209a53d42aa813330fe4a6a07ac02100160b747e980f5055e5eb423593952742083c104855f298d04de01a80411d4d03d600582dd000a00849cd81330135002e00580f502430b74a5685512ffd03d601080f5086600149cd80dd098a044e6ea8dd9042a1f4c6e240f58042001416e80dd01ca4e6c262802f9b5637543ea8dd880170b7400280212736002ca56817f0da21dd4a49846b0135002e0028021273603d431482dd295210cc232846d08d6001407583470402082412894df0ea24e54096802f04ee002a07ac021000a4e6c16e809b01cb4eacbdd934e81374a34314806c8127187c30e925c8087311c26e8c0a8043008436b952d05ce05f4002802101261b3cc6384df0dae54b417384d732fe038c15a804302321a84031845f1c0e1b3c6e08dc30f9e36d410582112a0601840468497016a1e02049c0210dae54b4173817d00421b5c002952d05ce0b14cbf80e50136046444d9773062a08541048093239a14a46aa8d4f0f9e355a049c003022614646198df11172048404940e580421b5c17382c532fe54b400280e50232226c18a80f508be04dc8e685291a9104de22f83150006044c28c8d491b8222e458881218f1e201cb228f74823348cc001919a81eb47ac090800323fe47bc7a5930924010396010809b8dae54b417384d701c6010e25b80731296012c15a809b0d4605a49d782b680430084c4e8021008652b42a8929529ee1b3a021c0210086018c26f86ce8107175410685da8087010c038c0051c0e01bec6386ce80c304dc07240438086018403780e280c30014021818301c5010e16e80053232062a010c18900420824a8540218312020ccbf8191000a5dcc10a80e304020824993804308ba1b3c04c84df004203d2021c0052ee601c462880f502ea010c0018119003601820c8c2dd0dad002e1a380dd0982374400541898312020c00281910f92631c3e1837d0e4e1df43af80050a1e4e3c27241919c0e1b5c16e80e3010605fc037418b80f6381a005c00b000605c2041c08303130b9c36b4083810600140c2d3272ee64a3410a80c681eb314411298e10c3a031a041c00501ea020c0c1c4d726424d8c025807304aa09dc3ae8765095a1cac32840f581ea1b5a0c0c7c90f860df4393875e82ff2844a5640ef81de07720bec4bb01c505ee169826682eb06a41c64173b0d609ca0b5c2d30d29059e2ce843482cb102c1df4161b29a00120afc0a9083105761d1846082b313dcca7414d806a5e920a5c73707e5051e00294e4828312c4332413f814222d2099d50325d20acc128412f83421c72094c72d26d10476394872d0f4d046608991b6822f1e5428e4115ae8e23ac66b41138c3e1874940410f84460952086c4970236044a081cf710c3e3dd207ac2dd01c501be9b184bd26424c64a91400f811a125c007406198a2043c0308093071a01bc75f8ee503ae3c42072cdc118160f9c6c4406f834201bc93840939ec60684922408d892e5852030c08d00c2010c2fe971d1eea067c780408da44a48cc7ac806f8bfa5c72030d2452132067c9124005800a19f200dd19b0ad24622008c53b0e65003e0c18ef480173ddc0049248800b0014005800f0a0a199ccc287730e021acc9a4988f00220d5c12c869d2a061d24b348c4f0e65004638085050d66199c324400f80161c04091400b8d661414007800b0022006c3ca879b000a623c39985730b2e1e8c01293990b9a0234072860d2d2610740b081ed317a0e24100809d0769006e0088005001e1e8c0138025001612cc2cb862327e256d4025820503ee069c887974900c20952007c50500160014008988f0d66003c00d879b0f2a24047c28733004e01cc0258209041e08542eb938d0a624e54253809904a9006e008800f0036018e1048b3680371acc00880050b36002c36a82c5001e24b42b695bf3246623c7c280cd01aa12cc104820f042a08042ee853f0ea628442ad80b918a2045c087801b0067108c1718ee6803703ccc698d0d16be587cb7f81031df1003e005801100361e6c002988f0f2a1ccc0078027004a01bc02580330d9a095c12983a50a5e4e4a019c00b0022006c3cd8005311e1e54399806f001e13840138025014e018c02586b3083a4dd42e885cd0422049429e803301322a6a019c0730096141412a809b272612741bf816e8037003c35986cf0066001420e800b0a0a006a030c5d510e61eaa019c00f000a002c013804b013a095200dc0992d9e1ba4543400f800a002c2828073019a0044359988f12024a4436780610daa3e140378063125a003c12580990035003e36a8671058a2884259800f006604541b6809301e603d2049c0930b8a025c22f812916be043428d88b9100e591478a81911e0904563aa85c90b82156c0af8115022f03cc086c4231ef500cec23809301721704108836d2ccd003e36a8671058a288402584b326c61d94508825506fe0df4007931914224d8c04b80b908be03d407981150b8a00cc58c823f1e0903d67bd8403205503ce30e8f89206218b492a40b9a46648dcc2380f509d622e40ac88071eae2d7c05840979e9e3fec903862d23e501be00280110d6615b2031c0dd0017004400587a3014e029411a400b8016) (ReplayFast.packedGroup 6 0x39676c904310ce4ae205cc4eb000a02e43d984c51bb102e6b92971c80d70374035409bb18e4e6c367406b80d63ab480c926510ce457a04bc7a12e32071416f846b2e62631ca818e0680d713ac30e972100d61ecc04b803f013602de16993ea81373a6480388672455025e275861d012b45347e88e6b006a145c6b49977117e0fec1f7868e80d73acc80f916310ce49aa01cd39b1be500ce06e91c3006619ec0058005007201ac0048e1b1e821dac79f406b88e201ac27680091dbe383c7968f2b014200ec08895e12f72510a038c67b001101ae0048f308073000c005800501265ad403580390a3222e445f88b711aa23dc96a88b1013601c47ab8f691c2a3b8c7b5878f0b0e01743d989d909b61f843f296430bda076c0ec856f07320c04a9040718a3222e4403803f2d2a02ba01cd269245a498c7598f6f22c61e3c0d08039322501ae79b80050016024cb5a912b05be00fc6b4818d135e024c8da91af0f6601863148df28067002c038803308ae0184002809500d602dc8bb851b117222fc45d880711ee1ffc04b85e71e42383c7988f2d1e5600ecb0d93ad0f661e3c34187e0812f5914aee82c50dae1e1c3f28097034245f43d9917e812f48dc3d9915680d70254b5a806b0a3222e446a809b017200fc6b4403380e2002c0198061a466018407280971cfd03969268f6502da493c3c78587026e04ba030c13b22ee0b4c7c040338066002c04a800500e203943e487cb0f864e6c1c1837d057e1c9c39699730ce60dc4105858100c23072072c0330016025400280710252082c021806b01ca02de02380eb2b9e146445c889f293202dc70e40eb808e624c00440e58a3622e44038f1d2c8a05ec894406b812a5ad428c88b91176201c46a87ff013602e401f998700d63a64b0d90068173179c7b688671c2901ae035998705263a6204dd14d22be45740e68f22806700140c0800b012a25340194097a25e086c7f4407180e2025c23580052736026a05bd1770012179c7cb87451f25026666c8d031a09025e23582df00e200140724095ae0e024c30e861f207245f410d92b081230ba436b4071800a0614038800503024a34019c629005100be16f86d6804352b436887752925002e005982f0042542c00281c327420824173969f273604a43a494f4804f37cc64685eb1bc10066aba85c70a1e539a007c00f177e344c1ef8d18801f003c1fa83e31ac5003e5fd83dd17d1002e00c800500424e6c0078033004e002c04c81130042003c00c8033001602640028027273600ba005c00f0066009c0df80190096058c9c6942501f600843cd87a10f2a16ac00580052736025410a820115e603aca7b873329ea0234bb58223058a02dc351994909460244bcd811b012e193c0018656816f088c075816301f6012c33b807309465e6c08d809701e6470a04bcddd1bce32346f98b751bc21d0c09888c8812b003c0198027037e00640258163271a5094010879b0f2a00149cd81290b9a170c092802510c60254ca494f710e1025625e94c70d96139424d843b0e65023e69687d51a39009e0df80190096058c9c680210f361e54a7b87332ed60d64a81802680670084007879b0f4200640058005273602dc0198099012a023c017979f042a0824100943f2e7203ac1c280970496506407c85350bad025e368871f29ea561429880968067003c05b80210f361e8400c804b001600149cd80330d461a7425b850f01721b2c08c86a108be03d45799395021e19e207ac12914fe207a05cc84d0da21ad433c4033801e02dc010879b0f421e5400c804b001600149cd80332f3e08541048201041e4e54b9c86ed08763e1439985d7093214c404b8581017203d407981f51f0103d66198d9507be35e204bc097308e06c43dd8f4e812f37846468df316ea30cc6ca85eb026a1dbc1f1815a8067003c05b800500424e6c0948211000a00849cd800f016e04a42e8800b0b9a52b402182030f420c5400c807f00660b140a4809707a2117c6df8cd916da36f46d986830262041c26540978016003c01085cd295a025a019c005273604a42e885cd295a010c30b879b0f420c5442686d129be1a9431980b50b024ccc5af80f508e20f44019851b116e04b422f8d4919b20c7c68e412da46e5c4487d412980da04a43ef87d71c1104a60368dc30fa636fa019c033246503d68f5809701df0fbc1f18d88816f00843d080190662009c15a93aa804f00640258021000a02dc09982550d96009c11180f5299502de3cd875c801f00640058021000a04b4bcf821504120804107800f136a02dc077812901324e6c089412995e6001405b804b02d2652434e808d025219e20b4d28d15e6001404693690e5a19cc2c08227186503be107886101de118cba440b7877a05a2007c12d041e0804104821500425e7c00c8229272a05d49d0800f287e02641c2845d163e4a342be80b6801f4e54946800f186505d60968021272a001400c939b08d2341c9a781750132044a0bac021025a0b949ca8250825b00640028021273604b40b183bd013605a63a487a725d21d74a8182b309762164b33412d800a00849cd809b0032012c01080050e9204b415a813305ca635c19887a704aa1ddc01384e501eb03d4287412d929a008207ad3d532910066071800b85ba0084002800b1fa603d4bff8019272a06fc02a820f2719)) (q (ReplayFast.packedGroup 6 0x55d410585da812f1e544b392e906fa0f2c7c794250976000c04b8ea31d72393cc05819b0ba659fa05bc78701b218747c784bb016e3a8c7698e750b0e068408940b789d6025e01a93ea812b000c01980d9005e13ac30e8005012a18a404b84bb284a1b5c2e694ad301619548538f791c2e4faa04bc005255902560198005323200bc275861d012a025ca4786d70f361ad4a12800301b255d4217980b221203448538f790b224f140eb9028812f00cc002991901b2490c7cd80dd1db600d404b871f01a20b4c0059176812f05fc05b9176812b000c06c8095291e1adc36b94930f4e0084c0587490caa1c7a04ac0d90c3a490c7cd92b70f1e03742c381a10e3a00d476d408f811e0252017c005012e0b7cc8c861d005e18a4235810f00d9044e01f871c821f03449749733045503d6c8c8df281d7141c03c87b309d6187445b80f50dbe22c417b8653263658142564033a3a2470c019800501d61f24bb9939b127e03340f7931b2bb212fc6ea8dd70fb636aa075c06b0c3a1ecc0198df3021e0334075410f8c3a01e428396bb05ee5a8407ac50700f2187427b87b3117e22dc36f89111162194c8b884ad099e1ed2079c7a1233903ae25f8dd8812b6464698409187f60fbc3f2406180d618743d980050c52043c6f9845727365764cb9404783420e72019c047238e011c0198005012a01843d980f301d60244919845f062a14a407a40eb8f6614a400280eb2466117c07a893f06b6370a07acd572ee63522075c005305e0ba44e481c101ea03544d7861b1aae3af48b6939f051a4bf46824095808e02547f440e5b30e4c34ca84095808e0184079809501ca03ac79d4093859a024a075c2ff09ee1ecca0a82c92a0a2b341d4880d100a0a2c14193ff12224b5419499350dc6551422d862f0cbe076447840e5801644ba04ac047235101860728047808e3fbc04a800500c2011c95480d52b4222dc96a94791d0902560199211008f0184005861d09d601ac04a80d50122011c0758fe308be146445f93ff1f960b1c196828d1c4503ae04880d5038613ac30e82ff01d6146445f88b727fe4b54aa2950103a2044c22f87250652394416281508227035473c40ebacee51e2023c0331fc200cc005806100d603ac06a84eb0c3a146445b88b12bee449c0238e7681d700cc8c340918f42024204ac06b0f661874030800b0066001404a80eb01ea1ecc275861d0a3222fc47b8fe32de63fb207ac2e901ea64646f98d31042a0c846e140eb8f6613ac30e82ff000603d40898519117222fc45b88d527fe244447b92d5116264d4371954528f24bcc31784cf03b6076403385ed02324fbc392865f11e623d446780eb01aa3a7208cc1192de60354738411981aa39a2089c2ff0f6613ac089872524525ae445b80d525aa51e474c41138c3a45748a696b9117a5bca07ac2e913920704c8c8df31a62355c10a939f1b864bf41928d04812b00cc7f0803300160184035912709d6187400280950a3222dc45895f7040e011e27585191172227c45d804708e2028402e98992d32510cb66863503b607641488285045a1fb42959566812b13ac8fa96b9116e4b5406a8e8d00ba0a7a035c00523ad01860358f890066002c030806b000a4aa48c88fef09da001417f913505925414cb8880d27fe654419498470fba1e8418a8d54812723bcb22406b80c2002c01980050c3a13ac049809501e603d4035410f9be65dcc6da40f58c3a13accb885ab05fe000c07a865d0e4a146445f88b712224b54458993522e251e497995010c5e3844033865f11da20dc0d2810f1ebe3d6425b8158821f071418a8bd281eb187427599711e6d03ce019918c812b0014019800b0126450c7948fcb09d6187428c88b725aa22fc48888b9100e0bfc9449171058a1a94368409389d6187489d80930c3a485c7c78071807e1962030c00b00660014030807109da44d404a8fff1dda40e430f9970812b46447a081c723b101c691091811f324acc0e3904280c318742758033012a01847f0806bb2e23b82030c09500d6011c2de8033001601c43d984eb0c3a018417f86590006146445c88bf116e23549ff891125aa22c4c9a91712a8a4bcc31784cf03b6076403385ed0cbe23cc47a88cf1e7e03ae001856f09b61e1c43f86d7058a5bc2030c09500d6011c019800b00e21ecc30e80051e6613ac6b49977031a0b1433489af00c102560058fcb0066002c035807109d6187400280e322860bfc28c88b725aa551497995010002019c78e81d903a218748a187b309d635a4cbb818d058a0b34c7c96bf012a058c07587cb135e103c86640eb9be62e1410a83371b850256275861d2d7e419a038c4eb0c3a00148bd807101274014cb88ef280e300147c780470c3a196490b406b8126001400596b50a3222e4403912b0066103479b403381b201ac7bd806b006601c47b38f89000a3e3c06e8ee10c3a011c04a80fb0eb222e445b889f11621204afb853f115902563ac8ef9014211c470d805d0c6901c6035800b1e5101ae04a807100d502e6c88942280d703740358fe900d6025405c817129aa39fa072c005251d02e6005806b22d50256925806b80d601c48d780050066025c00580dd0c3a5ad492d87b3012a02e480393e9330d02e601f861d2d2a65da035c0dd000a002c019806b0136025c05c9237226a0b4c07284ed2e39) (q (ReplayFast.packedGroup 6 0x13bcaf0971b2c5a14fc45c88072bba06342e59979210606748ef4103a06e3e3c8bd81c7254500a601484b30cf900a606a918d00524752077d6cf27fe244432983290fae1b92063d1790cba4aaa031c4eb0c3a65c2014d1ab00523cf2011cf2b00463e52014d81d018e470c020815932de050404a8073096e571403185030052012c15a80b7040a08440fd820f026a50d4a9f93bb0d46540c213402985a25914406861301de010416899770052052430b917b038a043a063d1ab2386031c48c981d02ca3d6c001981d02ca117c3c6810302a2012c04180b7041e51420a8c78d08be0bd40ad8d2f1a3a05444b3858f042a1c7a081c7a91b8234bc107821505ea58c46f880b70205059631697be818f60748e180c7059e4d147ad40c782ca3ba479a84ef0f1a031a0b4c4ef018d059648a80412f7a40ca0adc2f51a5e34744bb88970412003a0acc04132e905560ce878b28d60de440584cf2fad0546311859d035e07a4b9c81512b8a140cbfd4151835e07a4b9c98510b3a188c9e481450ef249d4306410f8c96043a0a5c003204104d609f8135096e5714817814980524a8a0a0c91523a504fe48a929e82773e343169034826f11c4aef858d101e04fa09ac00324ed04ce2779410825b058c024812c825f000c93c9031255202dcca482ff2d7a45d2096d8632482079c0f198a2825713ac30c96bf32e2419a08ec4eb0c3265c42c5411ba06e4ab432e917a8233109c21482e506e9044e44f81bd1241043ebc09644804f4ffc48892d5004d0416168955a81eb05dc7f540ef9fae2bb481b40c78d223e2a05bc2b5329102be00092f281371414bb44061894a58640304099a0e6125486c4097800649f204ac0032371023e08090788107000c7b94075aa7a250a037d3c72efa04aa032c50d2805018e9548029206101869e3978a809b14c4021c57d07020e140f58039aa8201d2014c6e705020bfc168869f0ca65e344868913100e206494440238596192c011402785a21a9c17f84fb11fe1b9c97989411e325514b7886e104c6535c032843f11e100862d78484803300cc0148019004e00149cd800300421ecc10582150422312c6e18b850c521e84a12879b0b9a52b4c058ddf06ee041c6c183eb212500860018033005200640268027004213ac30e800500c21734a56980b0085006630e800500524e6c6f987b3158e00cc01380210072018c992967d01960062031c00309760014071927f008f0504c05850730ad00e6001861d1be61ecc3c3800500724c94b3e8237250900e6002861d1be61ecc90b80030f621e1c01c93a100c63de491880472509018ec5c854f301500e601c896725d236d41bf837d076233cc19183131a9d010e8b48f7932e24812013c0290066009c021804d80a612442e686288087009c0028029273600cc23e80430f66025a021c027005200cc02180630b9a0132031c629004d010e0138203042a000c002802927360084275803301c6029c314879b0b9a1d74a5682bd0106026498d850702e6207c91186f10b01009e002861d00861ecc3db87b100524e6c010803300c601bc3cd808f019a002c3ae8129206e0824100820f12ee30cc0138c8d16ea35e49e381d7020a57d4b249058811f25346f781290402083c9958de7191a2dd467986830262488c0a58eda80df001430e802100524e6c00180430f621ecc03187b7023a01bc03f80cd001625346f78129041208041078af3276e25dc6198c8d16ea19cc6a78d79020a04c41cf8ded071620940aa406f929a37bc0948201041e2bcc9958c8d16ea19cc6798131073e37b4340826311e21982031c79d0eba00e61e98def0252106c20a84050402083c6198d791b2a32345ba810507221cec18c4029806600e436780050136008401486292aea52b4b3e94dd038a19fa014c0030d9e1a9430e8005158a2b2401480c71be604443d983ad0d9e137c0319285306a602a01cc61d000a00e404a806e810748147bc841722d100e66f88043011e1f349938dee805f52b4a1283e904a10086017861d0066001401087b30072026c6f980830c5250943cd85d10b9a312c1ca94ad26660ddc8ce8da507be360a041c0050066026ca9686cf09be18a408986cf09be382c15095751b06020c1998dc2807300843d9861d007102560198005142263443b2875d32da013426b848907020dfc3958013098615f431984ac808737ccbb9939b008500e6019847d000a00e404a939b012f082c1088203042a312c5c28c9b1b860e5c09886290b5617346ef81070556152a04ac0050072025404b806f80de01b204bca1131a2082ca6e4095800a18a401c406d842a381a01cc0f5007203ba010c03301b200bc275861d000a000c010867b0136025416282dd021e01b431480af0b9a602c7bc406d85ba0b1406c84eb0c3a0d0403682a1012e02da087c0210cf6025400280330136187408c810f0c5104661a080288043008416e82c501b213ac30e80051f1e02be28c88b9100e02bca11803f01ba39d2077c341011f00a4021c18132e5008601980d9005e187400280950dae00843cd8121023217443ae8f8f0406646406880dd042a023c021811b05a6066c07783ef07ea41b40b28d6c82373a8c8ab88672021046606c811880430014019861d005e036436b80210c5204662bd8d26821f043c36741139c0e55d4041410f89be) (ReplayFast.packedGroup 6 0x8fca13402b806a35a428c818d117222dc45d880725aa1ffca1182c50056509424c9295295a164c02e80c12a26586cb5581d1029e0a042e6802f042d00aea83942501d9002e0d7859d005616742ac80a9006a02342888d690a3222e44039423058a01cc22e800b021a1b24a73849b022d04360b385570aa25aaa039c0ed021a15ec0cd8072812302448ce41119bee602a015c6172b124f243ca9543005611ec2a885570b3a02a4aba873329ce126cc21410f811a1444314902f00ba36ecb45410d806a13bccbb8d6901da09740cd8867225103be2838079263652ac0f581fb01dd040e086979a81fb655ca2a40ef80ae4f1cc96857c81cb141c03c80a72a820394a7387312bae52ec25640e580ae1adc35a86f12b0212b4a5693c72a8e00c206ac6f129c901be1db815f04ea5c3a019d18d1d0246ac03780d10065033ea138f3c8067036401940c7a3a6219c89840678aaa50aa019cf3d0066019a039c4ed06723f3a033d19d0342509c025c80711725682019c03300ce3cf435383d309da01cc7f895610a2e22e4403984d2bca3ee40258fca80e700d4276805d00e6474cb1696172d92622445c88b706020c0c14d880725aa613499180c080e7027c35386bd0db2177c2d585110e2218a403940678066025479e97fd1fd644c401a82d5036d00ce0638f3d07a613b40678ff31fe2145c45c88bb100e1ffcc2694272bca06340338fa105be015c7e58fb900664c0407889f10366053c02d81251fde057c29f95810c6e553c12740cf806a0f4c276805d23a6145cc0688672d9a622445c88b705b20a6c40392d510aa579406088290262055a066d05b10ce41fa063c09523aa1c34258980b30320b7c009916f30b65a02037c0d123563fac03791d6812f144400c923680df01bc0018097237202de44991d2812f00d402e84ef012d02be00291d4812f58b4b0b8097116e5b3496a8289053603040ed81d92e19025e01a805d09de58b4b0b88b9116e6224b66880725aa0a24c2680c1087a04c40ef40738c322b24088406f81b23cf2033c04b1f71018e14097ae80973f8c07e8fa080935fd4a564033ab4255acb0340238d8a133ca1d848e8003000425d80968043009c0824001a31a46ac02480cd0046012c0108001238600cc0338097029602dc108820500e60ad402580b70422081403780d52f06094417886cd27e2177403185d8813313ac954408d89d604ca033c0332386008c025802101aa000404b82b5012a02dc0378211040a019c039c0730e2d019e020978304a20b1417899770d9a4fc41a9984705fe019a041c2cd111901ce17280718f42659a011c0cd0046012606a8f3c804744c47f591c32a0a20349ff8097009200cc33e802123ae0bfc01195d332a24672011c0710592475ca82880d27fe0bfc1948457100a4b54aa281d10c2e008c0e287a13052176410b806389aa4cc44a5404980661c5c00040338cfa0004ae280328047541440388b90092008cb50861d20610126038984706a60bfc072402380c6410a010c0d5019a46ac8e78f3d004252f483c4021a39e008c0de81630092470c0008021010601cc04b806f096e1a34046409780660002046d6cf0956140c2bb93c72a9a0492010d1c30006008c0b180010082008400283bd011a026404b90208133058c024806f096e0aa434680ae812f071c8b2408d82c60ef4002986f0131008601181bd02c6470c00080210e2a025c1b382b50119025e00087150082058c024809700de12dcbca82a9015f5b3c281812f025a047204bc003012e1fbc8b24021a386008c0de8163015e008481989152069008602084ef00420d9cbd98126815f57140ac8096804313bc02080c705a20082011cf3d2386008c00287bb2c8a201c45c862d2c65026602097a30235008e0b180492386000400180af013249dcae284b7016e01bc7b0868d25425b3c273850300460104b22996b101a0aec067990a8047008c77540cf8c960aec0138fd8813302bc0b180492386000406780732b8a12dc05b806f05721a341d096cf0956140c9e394f3031a03bc7ad80991f1903be020811d025d02663c88099073a3e22067d1c3000648bc04b8083013306843c88098815f02bc950813f1e7d02be07791c300fe02bc067923a815f04ec3c880af02d204e2057c1a1015d03be48c91491e89033e91c89151eb502be3c8809902d23ba204cc0412d1e033a010c02132d5024eb4993c7136501be0248163329100ce38d80050e31009e4068027100900a6105806e80435d0c01092ce8003463433e84b30cfa00a40028033019a000418a8feb0a06165c31191d705fe28ec6a7848b09ca1ad428f85730efe53dc104879b1a921f746aa406788be024a000c0d5238600a4066800502060c540008f371dd23e1c17f861f2af6353c45b82150406084496a8d4918ce2d24979813100ce5ac419b40018052001401980cd0cfa470c057810301de3f948d684ed0c3e5afcabd88b9116e201c96a92f3000260ec04c40efa38600a4002867d006602bc08184ed239e010430f96bf1ad2065c83c849521bd02be0818f3d09da0334057902f0c3e65c47eb40af8bbe03bc92984ed0c3e071cabd96bf117222dc0bc880725aa02bcc1d40ef8a06043c02082ff09da45cc32e82c90cb2541494f880d096e03ba087c1c72261040e0669037019a040c7c7925b0082)))) (q (q (ReplayFast.packedGroup 6 0x475c8ea913100a201148e8965b21bd011602293de803f007c9e3806a80b70024006805b1e7901ae9df809b0989016e277803b018e5c6a016c009001a39b4b4c853f0006144418e802d009f0034004805d2b62238c14a82f91cda03242778517116e4b54a028131239e16cc4ee402dab866172006c0090006144418e80f4800f3a040168003001200ec27695e10a7e568445c93d70a220c740bb982700d642cc003804f0b0a1674006404f8386176c3c39765058a02ec0288fd6801b11c44438930800f027cc13902f007613b4af0853f2b4222ec3ff88b9113e22dcc1385471f5606ac052804f018203c44f8805b001a00c4c0080070b0a08843d6409f807613b4af09827013e40bc23887390a8e3e7204fd0b3007613b4af0853f2b4222ec3ff88b927ae609c2388fed0e725d9c7db97411f7901ae18e888a805b000c016806b1c3613b4020809f016e0b44353969132d6503440689110f9e250205bc0031d11027e0018511063a21aa035d8270a220c740bb8ee9304e00ec288831d02ee13b407f8ff280073a040358009304e3fac001978e80bf3c142a38f86800700240018511000a017c05b80cd013e49fa066c0030a22001406680c71fcd0336001803b2f46508c8149285297a0fda05bc05f0012000c2888005016e03348e082c50156000c18e95a1117208bc3d0801a819b02dc02f80030076144400297a32846033491887a12ba6071444d95fc819b017c2888005019a226cb8e40cd8012587c29f80b7014e142c2cb933b0c464ef4272820908be29443658d1c816f002402f80b700061444002927e816f000c18e803b09da5684bd195e111720b2429f8807284e063405b912d237665e434c40b78156006a04fc03b2b42609cbd188b9058a0b3411787a11fc5017e035805f001200ecad097a311720b1416680f3045d017e004805f013e02da063c4ef2c5a238c45b831f1fbd02de28886bd018e144400280b705920b14066803b0c3e146c45c808d022645ea066c409016f4a8ca5e814d206d027e01d84ed2b42609cbd195e111720b341648807284e06348ce853f1fda52f47eb99791f55017e03580cd00be5684075929c80bf0024ad088b9100e509c45d87ff117e1fc42769961007657843a197a30592027c23e84710a2252f42a085ad10ee1ab435780b70ff219ec14c944f1d822094262805f02ae60c41cf868a819b0334035c51100d50336288800930f20bdc01d847d09da5684bd199612bc222e445f82c9100e4ffc48887f1284e033433d82992d820cac32986e50faa1a12066c09f239e02de3a18471052d024698892ac811b4a8ca5e90bc80f716740da8782805b3a04004d18d01a2036405b800b019a3cf42888ea1000a02340048003005a5c7428b9961058a22e445f8647100e08bc47b95dd0f4201ec7508511000a40dc75087a10c3a1ecc048407babba40947ed92372aee06547d792ff1f8900b600480ed005a14447508005011a5b9ca0281d1305a119c162821b0cf600ec23e84c501f245ec03d962d11c60324cb095e111720a04341880719ca537ca348a9f2bba09dcafa8031020e015482c40f988ce0b1433d8511000a00ec23893ad2b4222e445b88e3045e1a0c9cd894d1bb617a436e97d881db0024750867b0a22001423e84c52552119c162867b00764eb4ad088b911c6201c11782810d0657743d0894d246e582c1f7834d1b59033605b800b1e7a3a840668511000a165c31197a7117258ca066c4ef0b2e188cbd39638818f477400291de800f11c439c93910d4e3f6c7db89bb000e030205bc0d9016d03060278a24816f144400580b71e7a001475040b781a2475c27680b7001600ec2388f3d013e0024ad0960d275a18ec32288b92e3a578440395dd018206842a085ad10ee1abc16c888110a9030600495a11172201caee84ed00765784b06902f031a14fc276971d058a238c0648281029e041c89994c720f502de00583fd1e79020614991428073141c03c929500b2029ca1294ad093255d43cf94e72f3650641c08385028600e2039c0790a0e61e4053859729ce1bc4256857329ee1e6cae987190cfd00ce28382a7263607ac10181f70056175a005d18d1d020364068800a805f019c824400ba356002c79e8095016e3fac01a86d909de585cb1698892d9a22dc1cd828925aa07e4a02400ba3560344005402b80f2029c2a880f90afa00c4243966c803352b401a93eb0a2a0b1445c8807284e0634a83976f01d9002e04a800b00663cf400c802f205e40dc01a84ed206a5c6c01595d3010100be019800b0032473c2cb8503005e031c01591d4805f00bc8ea40199fd63cf48e7862309de006423596dc805f6064c05801530ad00ae02c858906960482005c0950066002c7f58f3d23a2023401a802f00565ff438481d4805711ac35e85110e2200d4b8d82c5005500be01a919d05ae0752015c05d006a5b34ad897152db9006601a97cf2e35003e28880191f2d002e00591d5001e5f1c3d082df011a071479e803532ce185c6b4802b09324a54b55402b8056541ca1280cd1f4100ae57485570aa25b0a007cf3f011a145c45c88b7100e4b54a13818d0a224a34235810e8017475479e91cf001612c438698b930165ff408880970aae15443ca85d308f60ddc1e7800f067a4a6434f400b811a1444005802b284a611c28b88b9100e) (q (ReplayFast.packedGroup 6 0x34606c800c8067541c073911c80033a0406f97b1000200ca067c625315903363d082e5038a5b5cbe840bf800a189c280808f0d66539c05f8489091a015c0a940bf8a420012052c0db0009006600285010c4a023cc5686b309c2006400e80e10aa602943bd815d03460eec30491ec814b0014312808f041e4dd2008c0050d661404272808f00aa623c008824726065bea049c08f024500c6070800480231394049816f09420044018409b8c4a142405481e90b4657c435d833b28ae005c04d8144811713d423980a1108e1a9413040898a02189c041c0a92b1202ec35c808a80c361ec009c0bf0026199c25a85010422082c030406380c6229c01d805d011220ac3fe818d100e020ca114063901e160c0314083858a248404140638076203c40194232c36544c1628063010501e601d805d101e200ca1180792bba544c04482c5031a018c837407b8c4e01ec0d980a48197560446c40c9806a500c14c8e0d2c35031e38385010cce12d425286f52c3252c203ec5010cce01f405f40c1858a025205dc0a90b3a139200cc0190de9028e0028501011e1acc02d80a313d902de25a83b8816b015c04d40a78b3a02a42728575071d01ee280807a80b3219499a8058814b167405488212911027e02b89e8813712bc246404985ba0122031c14f00c502660988336812f023c06b406780ce661204ad2f7000902462258004811f1c0c002408b8aae34ca03ac1a900e900be017919480f34d14a11403f807e6102039c28d00ba13ec17f82c910bd01be2ae946680d7508ca358e3680cf14040024065895e117202dc4b909110166310810880a73cf4028c0db0059013e9e495890f36159429a80b48007000c854404d80064372025c003238d011e00191c8808b000c8e64043800649ba01cc0db1e7900de0708f4e805f19040174033800639fa017c4710d4e4c2c452889d0c26211c36085852fa500b600191c28057000c945400d8006481a005c0031ef5002608a802a8007002428880010005002606e80039d020024001800b001a00b416880351a126034a0d8064805b3cf400191ab0006002c01694251256023c004402d805a0024001800b053224ac27796173272145c17c8037117e22dc45d93ff25aa1ffcafd808b0262000c005800d233a0cdc167832c805b002402980cb001a15c40e08efb058a3fac27788670a2e00b489940098012474a016c269117100ae0158d0a801300240168f3c801302549928008805b02ac04a800300160c7428880e3001224ec00680030016475c0259402801b02540068e808057329c68d40078532001a006c00d23a9006624e860a801b1444002800d0012000c0058019264a00b42a6802b1fd6585c17f8101210500ae0159617206500b62888005001a000c00591d71fd66564898402b9fe20bfc8f240198a22000c005831d001a038a007c31d268e0bbcc3582bd195100368ea80cb001a0024288800500f2141c053800300160c740078039295a5ff400c85550aba010ca7b82770446139425694d1005d0066288800300160c7400280592ffa52b401c80790a0e61fc00c804d0959006613b92bd0ce60954129837f0ea60b941b9400f801a002401680470a22001403c8507014e000c005831d003200ac04c800e80570c74b9398f9301a3e5200cc511000a01e428380a70006002c18e84ed008a003e00795750aa2539c2e085c70b92659c36782eb2d6e006425682b70862085a00cc0a70a0e55d4a73859d0aae3e14a1292e5009e19b4015931b07024fea007c00300160c7415e986b00f2141c0538033095a4f1cbc2800f263652acb5d84310bad003ea128511000a55042be872b0e5e166449e94e700a2185c00c87190eba160400740518baa60a452886cb06ee025c6678ca907ba32fa019c507284a144400280790006002c18e92e50922005c027931b29565aec01985dd305210c438c879b05d643f2027c0050de2575c13d8729028e0c4cb8782eb06fa110c3d081c50231011618e98f90089010e2ae855500f2057c0214047805a003400480030016011c8e8812b1e79011e2d58511000a000c00580790a0e0c74a3385550aba010c03782a68087029c28394f709ca00143988719060900be07280ee805b0034004980b096259b429885110006002c18e80050a0e010a006c0cb0a0e029c004848b0a22001403c800300160c74c3c82f7001a016401c94ad2ffa03f4017987f2bae12b42b9841f058a00b4951804589da603479f402d805a02447c7402f80b201e4053806702065602016cf3d2b4222e44038059006a5e8ca13984d2bca0b140c6841f29be07c4a9b802e801b002400685110006002cc3c82f7000a3e3cc12917a801b0114001800b30f20bdc006802c808b144400280a70006002c18e804700e500b679f982522650036abd88bf27fe22e440385110006002c18e987905ee141c053848b000a01e40069941005a0114162805101aa013c256893d0ae66164a7b879d1079014625898b930624e7ca07404f85ee001403c8507063a61ac06a832b095a115c2b984290f3a1c64a7a4045917e4ffc45c880728460c9c1468f1c805b0634067400d917e4ffc45c8807063a5bbc78e828d02d60c9a004c0032355001e01b993080073a04004800d0006001c016804f00b602542778517116e4b5447188b927ae0a3473696990a7e) (ReplayFast.packedGroup 6 0x3a8405084b5242a47f43f780c304621614bd340239d4252f423e8003254613ec01c82ff241d006e35e800100ba03ec011801b000a496c04680e1242e536c8bd80cd247a066cabb882b1eaa543c4028299050e152445492ad299a12d4a77927e8037008c25784b901c2000402e8037003600ec02091d7008f023c28086b3023d010614c808080774594a6d91fc803700dc01e80ab007649fc8fe8097053248bc00d961b03360a9201dd1d7011e14043598097012a098416288050166066c8ce4037a4f6484c956808f0a021acc130811f100a61ac04b809524720b140cd80b28047000401b84b9004500e601e931f139a204c403889f2f6e577201bc0e1000246aca5e918d09f60bfccac91cf126e44c406687ba804703848e980072319008601091f280334aac01092128027066c2f0401185a644c2006c00d00ae008a007d175080e4342004c6bd000a014c055801100f60bbc9a3802d22624634a82880d1012184c9ff87ff01be3a0402e828d010a4c4cb7682f705f2115c00982bd23a6003c32185250d8e1f740044013805a28c438386270406082c5df91cf18c2067404c401180a6001403d8087005a3a048c68a050192474a006c00d10164c1c13e400dab4a01aa002d1ab0007001403c80af0022031c0338019008200348e9805f001a00640018005002227c4063808f00f202bc07080670d66058400991d329aa010490790ed228660ec0cb88091eaa20aca8787ff0a7e0a04341951300d22bdc367814f0d76646cb33400d80f20034057401980f200e40574013837e4bd49f880190f4500460028079015e000c06f80470022004c01d803700aa0104030806300fa4b5402f8093a422596c87640639d8a39742df8ec280c33b1c952911b043e4a7a02ac07901c202ba01bc003000a01e405780470352038401d804100aa0184a6a803700bf0a64b0d87fd100e017a01bc0372285018602a8003000a01e405780470352038401d80df1d1e00dca7e8e6e80ab000c0028079015e011c00991d28077000c0028079015e011c00980df01b6386c7c48f8b00aa3c540eb84f90076086c68a8f290532528c7a74055800601e405780db000a011c0098f8b01be386c0d480c1006f02a4a8480f1011e1acc02a988f29a21b3c3a88b308027004c27e4011800a1414023808f0d6601e4057800301be036c05e81bf01c2018c05b9869006e655404987950f360254162961f0a7e5be400882ea806f00dc70d8f891e2a3e2c14c803b0189011e0028079015e000c06f80db1f1a3b2403092ab29aa3a848bc80472429019e3338066818f01e48ea40678426019a03cc003000a00b4068807901be031a03cc005005a000c06f80d507fa03ec74780d124264c2ca6a88a700f2450a06ac0050006035401680db01be386c5168f8b01a303b403040c79d0228b48e940c184363ca2052c50104c100168d591b9014a001402940a5a372021c029800301f613d405282d132fa201474092d5224229945cd40a580a60ff48c6408781be00b2002d1d5011e001203dc0e10059018e280807a800b001428086b301a1017e0609644808f0a640314015b22a508a001d1ab00060014280808f0d66011c02e805f0fea005404380ab01c21894843807d04c2428c27e90b90532527c415853f031a21941ae4087802a000c00280db1e0901f640280c128450056001805f0fea011c02e8471000a140404786b3014201f405595072bba201440482610ffe038431294bd10563d54140975d043200549079277053213f494f4015812a001407086b30f12574c00a809d271101f600180390009017e83c80470006017c043807d297a4a7203ed2d1297a00c402e86b3011e0014280920f222e02a4272807d24ee031cac5929f058a0a64a4f97e3020e20aa043c04700be00ec02e8003000a140404786b30176541caee880d100a202444792d504c21ffc070862732aa20ac7aa80870216025436782c50f0e029490880dd05324a92052d50725a2538c87690f706460ffa03ec0050a02023c359826101ae201444e82ed2bb9017e0238003000a140404786b301ca02940028501011e1acc05e8f891f0e017c2c380d91ee600c47a787c500fa3e2a072c0bb32aa036c7ad8f890bfe3c5206bc0050a02023c35980e681a30304b04404780060014006c0df1d01000e00191aa80170a643e2882b0a7e5624a834003a3aa41e4000800300160ff48e98a2d2319002e00180010016003451680d6801b036c7c5400b800600040058047145a0342001c053297a00340298003000203ac07240ed8c4a61ea075c707096a62bc8e740e5a37202e47e494bd1d42483a006c00100a602ac03f83fd30b9000e83c8003297a0394006929c8007039400180db1f11039e130821c81cb039435f800d239d039601c800281b3022c2f1401f8a8e0b440aa40038006012c006802b0a8e52cc45193072a19003683c800d0002014c06c801e81bb61ec93c40d98c4e02e451691d330f646e200fc32f001b000c0008053001a007c02540b980765a4440487ff100a22a496a82d100ba02841d4944d2cc20bec17c813d01b1007e01d969110121ffc40292d505a2017403f80a125a202e4a7181d103b6076417c80d90086007cafa804c81b311c416894c1224253ecb0f975d052a5212006c3fd0019035606a80d781c2036c7a740d58016))) (q (ReplayFast.packedGroup 6 0x1c001800b001a39147648e8f001227c416880e9016100360058087000a001c0018035001a42ec90a89f128f2613c88e400d806a01740068004801700140438ec32542260c9074009800a021c0138e8e800b004407080871d0200540088087000e18948eb80050026002404884af00164a7c90792770532011a005c0350022021c003862523ae001400984ff0006165cc2a9087217214b48514009a3ae00140048087000e000c9509855001500568eb800923aa00d48eb8011010e001c002809b0c4a004c04786b3012212bc00b801524f6446c0529852802b475c359808f010e001c00884ff053202548fe82c50029005e8eb80111056011c32d40138c4a28c2005d0bd001242ea003ce810016001c8ea805d006a5b6c00b400b800e006c00780ab017a002c8d5806f013e62e4a12804b28ce010c015855529ee004c162948f01c5004e27d80a1284624dc40288a909e21b6cb68400b8016006c8d5400b800e003c005802d016a44c48e997612371002e007806f00ae509422e800b0096004c26180a901e226cc03a94d131d610ea005c45d000e003c00e91d3006a007c4c9800a803f5e748c6401d8e1e012200dc00320f201ec01a800709f6005ca3c82ff102624dc403889f058a0b24aee818d0f762484898401780f64632009c035005662a4026400f800641e2003ce8123ae00d400180050026023c00b800f216e4464a12929d032e60ec2c68805000e00bc0484007800e140400284af011649e2007c0170026001c0028035000613e4007905303ae62a485a80e10146421c03b90b8801f005c00986b3000e14040028035013e003ca738025003a0274b248061003e437cb2d98a9102a49dc3ff801a803f015c28084af012200a4253400f80260014003809f002e1acc0478501006a017401085ab080e0184398801f0cea44143be811f1f6a0a4ca56800e803f138404f8501011e007a010c4e100260014003809f002e14040478035284a018439891172cb620543ff801b24ee007e25780cb01221e4c3be816100d9006ea379515241e528c8b94017800a001c009808f0d66140405d80a909ca169400b8035003662ec04a84af058a508c00a80e11012002c93d87ff28b9006e00986b3000e001428080a909ca02ec047805d0006054c01894ad210e536c8334017813e16c402d401380124752008c045000f00240574003805a0384001800100ba00f4003800dadb64632003c023000700448e780012bca201496a800d000603848ea8013002e001c90b40178002579440292d5002d004e0548005017e0242003c05d000d0036070801b00260044050800d242a43b490780090b1a579490b88052eee47f4032803f2285003600991d50036004ca8380110006000402e807f007a0024b6d810505a200dc951911f101a202c067858d0c264c1c3c58713140a003200dc0132a0e0044000800500360c7401095dd100a4b54a3c92af003e4a8a010c00524b2008492d401b802600440708005242a43b48f9920f026e485a009c01b0026201496a80010066038404940338006006c009880525aa541c0009479006e0244047802f8416306200dc013100a4b5400180010c4a0384048918d002f51e48eb4013aa0e004400180012bca02ccaee925308ba45cc16480e1241d004600180010c4e006c0178033002e004c0e880411026201c008803922390046000802f0006006c0198017002607440208813100e189c01d81b9009e11748ce819b002202ca027c627007606e407d804e8077189cac4853f000200bc001801b0066005c00981d10082204c44f803d0076120492c403b8066000c00d8017255e0004070845d242a01cc8bc40178c4e1404002809101064472009c033005e006c3138003000201740098017223a00e440292d525e61c2a01cd50701660b1401c90f7038a01c201cd5771272440422e90d0802f189c07d93c92b1257d43a7801701ee12342b24013a23e4abc95481b9035e5e84afa923d0f964f1c0094033805e189c001800101f6002401c93c92b121d3c070803b100a4b5402081d12bea03dc2b280332be90106a0289d909f64aa201dd403231900e6004802f0036000402e803d006e5b6c385402f8036000c000805d007a03ec070803921da00bc88e80092db6447a017c0e121da13fc31380912b5600bc88f96e9223500e627f8627035e57c4c2880590067005c246401b807a063c00d80ac805f574c3dd401b8002201496a80190036008e00491d680370004001880525aa006431391d50122475a00cc05d25e60cba003d2f32319000e00180230972474a001c0030036000429080190192001c017800524d900be0008521003200f414c961b0ffa201caf287fb000e032400d84af254249f495797a9011200cc95340198006006c000802f01c24854004803d241e485c0ce8018806f00dc954402f8cf6006c017818d2a0e066c07095892792167490a91eb0012472c2938317142204a41008405030d00be00d802f01c248540049216806f4b4488f402f8002008c25787212371008e00191aa803302b440288a92f8a47cc005c4af23f9000e00d8001014211f40018ea10046189c00c800b232e13ec0179511242900be0c6802e8017002c00040199d4211f40018019006e12d490b92af017249fa01bc47d00064ab200cc0231d4213ec01c82ff0032) (q (ReplayFast.packedGroup 2 0x51e44098807307627c486f4009810e3a04043800709fe002400180350016204c40380e120f246340e580a7233a60e486f400b80320012004c00f00165094004918d1d4246aa004c00509f6021c00182ff23aa0b4449b8e4523aa002ca12800509f60bfc1688937063a021c754800932f9002e01680e1010e) (ReplayFast.packedGroup 1 0x80d3005900067f580511e7a00b40708001006a00240028087000e000c8e79079231a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36717 : (runProg 6 (evenMask 217) (s36717,get4 s36717 0) p36717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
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
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 49] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h56 h72 h80 h85 h102 h108 h114 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u64 := (R (R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108) u128 128)
  have good : Claims4 f s36717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z7114,(R u1 Z3 1)⟩,⟨(R u80 (R u72 Z811 72) 80),Z4314,Z7655,(R u80 (R u72 Z811 72) 80)⟩,⟨Z1527,Z5137,Z1527,Z1527⟩,⟨Z2420,(R Z5860 u114 114),Z2420,Z2420⟩⟩,⟨⟨Z149,Z3586,(R (R Z7224 u21 21) u85 85),Z149⟩,⟨Z989,(R Z4540 u56 56),Z7782,Z989⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5270 u36 36),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2656,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z2656,Z2656⟩⟩,⟨⟨Z466,Z3811,(R (R Z7355 u44 44) u108 108),Z466⟩,⟨Z1167,(R Z4720 u56 56),Z1167,Z1167⟩,⟨(R u101 Z1987 101),(R Z5408 u56 56),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨Z2886,Z6908,Z2886,Z2886⟩⟩,⟨⟨Z663,Z4136,Z7559,Z663⟩,⟨(R u91 Z1381 91),Z5048,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R Z2221 u108 108) u123 123),(R Z5648 u56 56),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z3149 121),Z7012,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3415,(R (R Z7138 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z859 65),Z4358,Z7680,(R u65 Z859 65)⟩,⟨Z1545,(R Z5159 u114 114),Z1545,Z1545⟩,⟨Z2463,Z6734,Z2463,Z2463⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3635,Z7254,(R u37 (R u1 Z207 1) 37)⟩,⟨Z1014,(R Z4580 u36 36),(R (R Z7820 u44 44) u108 108),Z1014⟩,⟨Z1801,Z5315,Z1801,Z1801⟩,⟨(R Z2697 u114 114),Z6836,(R Z2697 u114 114),(R Z2697 u114 114)⟩⟩,⟨⟨Z504,Z3841,Z7383,Z504⟩,⟨Z1203,Z4914,Z1203,Z1203⟩,⟨(R u72 Z2055 72),Z5462,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u57 Z2924 57),Z6948,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z691,Z4170,(R (R Z7584 u21 21) u85 85),Z691⟩,⟨Z1420,Z5075,Z1420,Z1420⟩,⟨(R u101 Z2316 101),Z5699,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3204,(R (R Z7040 u21 21) u85 85),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z7163,(R u1 Z42 1)⟩,⟨Z909,Z4414,Z7724,Z909⟩,⟨(R u91 Z1580 91),(R Z5181 u114 114),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2553,Z6755,Z2553,Z2553⟩⟩,⟨⟨(R Z322 u8 8),Z3696,Z7280,(R Z322 u8 8)⟩,⟨Z1040,(R Z4652 u114 114),Z1040,Z1040⟩,⟨Z1867,Z5349,Z1867,Z1867⟩,⟨(R (R Z2774 u38 38) u56 56),Z6861,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z548 91),Z3891,Z7504,(R u91 Z548 91)⟩,⟨(R u72 Z1241 72),Z4945,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2122,Z5523,Z2122,Z2122⟩,⟨(R u57 Z2953 57),(R (R Z6966 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u80 Z711 80),Z4220,(R (R Z7603 u21 21) u85 85),(R u80 Z711 80)⟩,⟨Z1476,Z5099,Z1476,Z1476⟩,⟨Z2356,(R Z5748 u56 56),Z2356,Z2356⟩,⟨Z3257,Z7059,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3546,Z7205,(R u1 Z91 1)⟩,⟨(R u27 Z944 27),(R Z4476 u36 36),Z7756,(R u27 Z944 27)⟩,⟨(R Z1627 u16 16),(R Z5218 u56 56),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R Z2619 u59 59),Z6774,(R Z2619 u59 59),(R Z2619 u59 59)⟩⟩,⟨⟨(R u80 (R u72 Z399 72) 80),Z3763,(R (R Z7326 u21 21) u85 85),(R u80 (R u72 Z399 72) 80)⟩,⟨Z1137,(R Z4682 u114 114),Z1137,Z1137⟩,⟨(R u101 Z1902 101),(R Z5375 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R Z2829 u56 56),(R (R Z6888 u21 21) u85 85),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u80 Z596 80),Z4104,Z7528,(R u80 Z596 80)⟩,⟨Z1345,Z4995,Z1345,Z1345⟩,⟨(R Z2165 u108 108),Z5593,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R (R (R Z3101 u108 108) u123 123) u128 128),Z6989,(R (R (R Z3101 u108 108) u123 123) u128 128),(R (R (R Z3101 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R Z749 u16 16),Z4266,(R (R Z7623 u21 21) u85 85),(R Z749 u16 16)⟩,⟨Z1507,Z5119,Z1507,Z1507⟩,⟨Z2388,(R Z5819 u56 56),Z2388,Z2388⟩,⟨(R u64 (R Z3285 u56 56) 64),(R (R Z7095 u21 21) u85 85),(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3375,Z7119,(R u1 Z9 1)⟩,⟨(R u80 (R u72 Z817 72) 80),Z4322,Z7661,(R u80 (R u72 Z817 72) 80)⟩,⟨Z1532,(R Z5142 u114 114),Z1532,Z1532⟩,⟨Z2427,(R Z5870 u56 56),Z2427,Z2427⟩⟩,⟨⟨(R (R Z164 u8 8) u36 36),Z3595,Z7232,(R (R Z164 u8 8) u36 36)⟩,⟨Z999,Z4548,Z7789,Z999⟩,⟨(R (R Z1759 u102 102) u114 114),Z5290,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2678,(R (R Z6815 u21 21) u85 85),Z2678,Z2678⟩⟩,⟨⟨Z473,Z3817,Z7368,Z473⟩,⟨Z1183,Z4728,Z1183,Z1183⟩,⟨(R u101 Z1998 101),Z5417,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2892,Z6913,Z2892,Z2892⟩⟩,⟨⟨Z669,Z4144,(R (R Z7569 u21 21) u85 85),Z669⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5059,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨(R u37 Z2281 37),(R Z5659 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u64 Z3160 64),(R (R Z7017 u44 44) u108 108),(R u64 Z3160 64),(R u64 Z3160 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3434,Z7143,(R u65 Z30 65)⟩,⟨Z883,Z4374,Z7691,Z883⟩,⟨Z1550,(R Z5166 u114 114),Z1550,Z1550⟩,⟨(R (R Z2482 u108 108) u128 128),Z6738,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3642,(R (R Z7265 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1025,(R Z4598 u114 114),(R (R Z7825 u44 44) u108 108),Z1025⟩,⟨Z1814,(R Z5323 u56 56),Z1814,Z1814⟩,⟨(R u37 Z2706 37),(R (R Z6841 u44 44) u108 108),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z509,Z3861,(R (R Z7490 u21 21) u85 85),Z509⟩,⟨(R (R Z1225 u8 8) u56 56),Z4919,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),Z5491,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2932 121),(R (R Z6952 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u80 Z698 80),Z4180,(R (R Z7589 u21 21) u85 85),(R u80 Z698 80)⟩,⟨(R u91 Z1424 91),Z5081,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2325,(R Z5710 u36 36),Z2325,Z2325⟩,⟨(R Z3208 u128 128),Z7044,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3489,(R (R Z7175 u21 21) u85 85),(R u65 Z63 65)⟩,⟨Z920,(R Z4432 u36 36),Z7737,Z920⟩,⟨(R u91 Z1590 91),(R Z5188 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2558,Z6759,Z2558,Z2558⟩⟩,⟨⟨Z352,Z3718,(R (R Z7307 u21 21) u85 85),Z352⟩,⟨Z1107,(R Z4659 u56 56),Z1107,Z1107⟩,⟨(R u37 Z1879 37),Z5356,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2781,(R (R Z6866 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u91 Z557 91),Z4052,Z7509,(R u91 Z557 91)⟩,⟨Z1245,(R Z4975 u56 56),Z1245,Z1245⟩,⟨Z2137,(R Z5538 u56 56),Z2137,Z2137⟩,⟨(R u121 Z2973 121),Z6972,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z715,(R Z4238 u56 56),(R (R Z7608 u21 21) u85 85),Z715⟩,⟨(R (R Z1494 u85 85) u89 89),(R Z5105 u36 36),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨Z2362,(R Z5773 u36 36),Z2362,Z2362⟩,⟨(R (R Z3262 u123 123) u128 128),Z7066,(R (R Z3262 u123 123) u128 128),(R (R Z3262 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3563,Z7209,(R u1 Z101 1)⟩,⟨(R u27 Z953 27),Z4502,Z7761,(R u27 Z953 27)⟩,⟨(R u80 Z1644 80),Z5235,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2627,Z6795,Z2627,Z2627⟩⟩,⟨⟨(R u1 Z417 1),Z3783,Z7334,(R u1 Z417 1)⟩,⟨Z1141,(R Z4690 u114 114),Z1141,Z1141⟩,⟨(R u37 Z1959 37),(R Z5379 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2837,(R (R Z6894 u44 44) u108 108),Z2837,Z2837⟩⟩,⟨⟨(R u80 Z608 80),Z4112,Z7537,(R u80 Z608 80)⟩,⟨Z1351,Z5000,Z1351,Z1351⟩,⟨(R Z2169 u108 108),Z5599,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u57 Z3106 57),Z6995,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z754 80),(R Z4274 u36 36),Z7633,(R u80 Z754 80)⟩,⟨Z1511,(R Z5123 u56 56),Z1511,Z1511⟩,⟨Z2398,(R Z5840 u114 114),Z2398,Z2398⟩,⟨Z3317,(R (R Z7099 u21 21) u85 85),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3382,Z7126,(R u1 Z18 1)⟩,⟨(R u80 (R u72 Z821 72) 80),(R Z4330 u36 36),(R (R Z7668 u44 44) u108 108),(R u80 (R u72 Z821 72) 80)⟩,⟨Z1537,Z5147,Z1537,Z1537⟩,⟨Z2432,(R (R Z6718 u21 21) u85 85),Z2432,Z2432⟩⟩,⟨⟨(R u72 Z174 72),Z3604,Z7238,(R u72 Z174 72)⟩,⟨Z1003,(R Z4560 u36 36),Z7803,Z1003⟩,⟨(R (R Z1763 u102 102) u114 114),Z5296,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2682,Z6823,Z2682,Z2682⟩⟩,⟨⟨Z483,Z3824,Z7373,Z483⟩,⟨(R Z1195 u85 85),Z4905,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2011,Z5436,Z2011,Z2011⟩,⟨(R Z2906 u128 128),Z6923,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨Z677,(R Z4152 u36 36),(R (R Z7573 u21 21) u85 85),Z677⟩,⟨(R u27 Z1397 27),Z5066,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2291 37),Z5675,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3178,Z7022,Z3178,Z3178⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3441,(R (R Z7153 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z894,(R Z4382 u36 36),Z7703,Z894⟩,⟨(R u27 Z1554 27),Z5173,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2503 57),Z6744,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3663,Z7269,(R (R Z271 u8 8) u38 38)⟩,⟨Z1029,Z4616,Z7833,Z1029⟩,⟨Z1847,Z5333,Z1847,Z1847⟩,⟨(R Z2722 u21 21),Z6845,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨(R u27 Z518 27),Z3866,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),(R u27 Z518 27)⟩,⟨Z1231,Z4925,Z1231,Z1231⟩,⟨(R u121 Z2093 121),(R Z5505 u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2942 121),Z6957,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z702,Z4188,(R (R Z7593 u21 21) u85 85),Z702⟩,⟨(R u91 Z1429 91),Z5085,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2342,(R Z5716 u36 36),Z2342,Z2342⟩,⟨(R u64 Z3214 64),Z7049,(R u64 Z3214 64),(R u64 Z3214 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3512,Z7180,(R u65 Z67 65)⟩,⟨(R Z931 u114 114),(R Z4446 u114 114),Z7744,(R Z931 u114 114)⟩,⟨(R u91 Z1597 91),Z5192,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2563,Z6765,Z2563,Z2563⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3724,(R (R Z7313 u44 44) u108 108),(R u80 (R u72 Z387 72) 80)⟩,⟨Z1111,Z4665,Z1111,Z1111⟩,⟨(R (R u37 Z1888 37) u38 38),Z5360,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R (R Z2802 u102 102) u114 114),Z6871,(R (R Z2802 u102 102) u114 114),(R (R Z2802 u102 102) u114 114)⟩⟩,⟨⟨Z567,Z4072,(R (R Z7515 u44 44) u108 108),Z567⟩,⟨Z1307,Z4983,Z1307,Z1307⟩,⟨Z2148,(R Z5572 u114 114),Z2148,Z2148⟩,⟨(R u121 Z2979 121),Z6976,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z724,Z4246,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z724⟩,⟨(R (R Z1499 u85 85) u89 89),Z5110,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨Z2371,(R (R Z5779 u36 36) u56 56),Z2371,Z2371⟩,⟨(R u64 Z3268 64),Z7085,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3569,(R (R Z7216 u21 21) u85 85),(R u65 Z117 65)⟩,⟨(R u91 Z967 91),(R Z4516 u36 36),Z7770,(R u91 Z967 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5244,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R Z2641 u123 123),Z6800,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u65 Z437 65),Z3789,Z7339,(R u65 Z437 65)⟩,⟨(R Z1145 u85 85),Z4700,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u37 Z1969 37),Z5398,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2845,Z6898,Z2845,Z2845⟩⟩,⟨⟨Z621,Z4122,Z7544,Z621⟩,⟨(R Z1355 u89 89),(R Z5036 u114 114),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2195 u44 44) u59 59),(R Z5610 u36 36),(R (R Z2195 u44 44) u59 59),(R (R Z2195 u44 44) u59 59)⟩,⟨(R u57 Z3123 57),Z7001,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4290 u114 114),Z7644,(R u80 Z759 80)⟩,⟨Z1515,Z5127,Z1515,Z1515⟩,⟨Z2407,(R Z5848 u56 56),Z2407,Z2407⟩,⟨Z3326,(R (R Z7103 u21 21) u85 85),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,Z7132,(R u65 Z22 65)⟩,⟨Z830,(R Z4346 u114 114),Z7673,Z830⟩,⟨Z1541,(R (R Z5153 u36 36) u56 56),Z1541,Z1541⟩,⟨Z2437,Z6723,Z2437,Z2437⟩⟩,⟨⟨(R u72 Z186 72),Z3618,Z7248,(R u72 Z186 72)⟩,⟨Z1008,(R Z4572 u36 36),Z7810,Z1008⟩,⟨(R Z1788 u36 36),Z5304,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2692,Z6829,Z2692,Z2692⟩⟩,⟨⟨Z492,Z3835,(R (R Z7378 u44 44) u108 108),Z492⟩,⟨Z1199,Z4910,Z1199,Z1199⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5450 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R Z2910 u128 128),Z6927,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z681,Z4162,(R (R Z7578 u21 21) u85 85),Z681⟩,⟨(R u27 Z1401 27),Z5071,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2307 101),Z5691,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3194,Z7029,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3454,Z7158,(R u1 Z38 1)⟩,⟨Z904,Z4404,(R (R Z7714 u44 44) u108 108),Z904⟩,⟨(R u27 Z1564 27),Z5177,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2537 u114 114),(R (R Z6751 u21 21) u85 85),(R Z2537 u114 114),(R Z2537 u114 114)⟩⟩,⟨⟨Z290,Z3690,(R (R Z7274 u44 44) u108 108),Z290⟩,⟨Z1035,Z4640,Z7844,Z1035⟩,⟨Z1856,(R Z5342 u36 36),Z1856,Z1856⟩,⟨(R u101 Z2738 101),Z6854,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u27 Z528 27),Z3879,(R (R Z7498 u21 21) u85 85),(R u27 Z528 27)⟩,⟨(R u72 Z1237 72),Z4934,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u121 Z2106 121),Z5509,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2949 57),(R (R Z6962 u21 21) u85 85),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z707,Z4206,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z707⟩,⟨Z1450,Z5091,Z1450,Z1450⟩,⟨(R Z2351 u38 38),Z5736,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3231,(R (R Z7055 u21 21) u85 85),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z7186,(R u65 Z71 65)⟩,⟨(R Z935 u114 114),Z4460,(R (R Z7751 u44 44) u108 108),(R Z935 u114 114)⟩,⟨Z1608,Z5203,Z1608,Z1608⟩,⟨Z2604,Z6770,Z2604,Z2604⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3749,(R (R Z7322 u21 21) u85 85),(R u80 (R u72 Z393 72) 80)⟩,⟨(R Z1117 u21 21),Z4672,(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨(R u101 Z1897 101),(R Z5369 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2806,Z6876,Z2806,Z2806⟩⟩,⟨⟨(R Z589 u44 44),Z4088,Z7523,(R Z589 u44 44)⟩,⟨(R Z1330 u25 25),Z4988,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2161,Z5587,Z2161,Z2161⟩,⟨(R (R Z3076 u44 44) u59 59),Z6983,(R (R Z3076 u44 44) u59 59),(R (R Z3076 u44 44) u59 59)⟩⟩,⟨⟨Z742,Z4254,(R (R Z7618 u21 21) u85 85),Z742⟩,⟨Z1503,Z5115,Z1503,Z1503⟩,⟨(R Z2379 u102 102),(R (R Z5785 u36 36) u56 56),(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨(R u64 Z3276 64),Z7089,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3575,(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u65 Z127 65)⟩,⟨(R u91 Z979 91),Z4528,(R (R Z7777 u44 44) u108 108),(R u91 Z979 91)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5253,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R Z2646 u123 123),(R (R Z6807 u21 21) u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R Z455 u89 89),Z3799,Z7347,(R Z455 u89 89)⟩,⟨Z1154,(R Z4712 u56 56),Z1154,Z1154⟩,⟨(R u37 Z1973 37),Z5402,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2855,(R (R Z6904 u21 21) u85 85),Z2855,Z2855⟩⟩,⟨⟨Z643,Z4132,(R (R Z7549 u44 44) u108 108),Z643⟩,⟨(R u27 Z1374 27),Z5040,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2214,(R Z5634 u56 56),Z2214,Z2214⟩,⟨(R u121 Z3138 121),Z7007,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u80 Z806 80),Z4304,Z7648,(R u80 Z806 80)⟩,⟨Z1519,Z5133,Z1519,Z1519⟩,⟨Z2414,Z5852,Z2414,Z2414⟩,⟨Z3341,Z7109,Z3341,Z3341⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,Z7115,(R u1 Z5 1)⟩,⟨(R u80 (R u72 Z812 72) 80),Z4316,Z7656,(R u80 (R u72 Z812 72) 80)⟩,⟨Z1528,(R Z5138 u36 36),Z1528,Z1528⟩,⟨Z2421,(R Z5861 u114 114),Z2421,Z2421⟩⟩,⟨⟨Z155,Z3589,(R (R Z7225 u21 21) u85 85),Z155⟩,⟨Z990,Z4542,Z7783,Z990⟩,⟨(R (R Z1735 u36 36) u38 38),Z5278,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2662,(R (R Z6812 u21 21) u85 85),Z2662,Z2662⟩⟩,⟨⟨Z470,Z3813,Z7359,Z470⟩,⟨Z1168,Z4722,Z1168,Z1168⟩,⟨(R u101 Z1995 101),(R Z5412 u56 56),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨Z2888,Z6909,Z2888,Z2888⟩⟩,⟨⟨Z665,Z4138,Z7564,Z665⟩,⟨(R u91 Z1387 91),Z5049,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2222 u123 123),(R Z5649 u56 56),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3150 121),Z7013,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3417,Z7139,(R u65 Z27 65)⟩,⟨(R u65 Z866 65),Z4360,Z7683,(R u65 Z866 65)⟩,⟨Z1546,Z5162,Z1546,Z1546⟩,⟨(R u80 Z2465 80),(R (R Z6735 u21 21) u85 85),(R u80 Z2465 80),(R u80 Z2465 80)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3637,(R (R Z7258 u44 44) u108 108),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1018,(R Z4584 u36 36),(R (R Z7821 u44 44) u108 108),Z1018⟩,⟨Z1811,Z5316,Z1811,Z1811⟩,⟨(R Z2699 u114 114),Z6837,(R Z2699 u114 114),(R Z2699 u114 114)⟩⟩,⟨⟨Z506,Z3854,Z7384,Z506⟩,⟨Z1206,(R Z4915 u114 114),Z1206,Z1206⟩,⟨(R u72 Z2056 72),Z5463,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u57 Z2926 57),Z6949,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z694 u16 16),Z4172,(R (R Z7585 u21 21) u85 85),(R Z694 u16 16)⟩,⟨(R u91 Z1421 91),Z5077,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2317 101),(R Z5703 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3205 u128 128),Z7041,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3465,Z7165,(R u1 Z43 1)⟩,⟨Z910,Z4416,Z7728,Z910⟩,⟨(R u91 Z1584 91),Z5184,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2554,Z6756,Z2554,Z2554⟩⟩,⟨⟨(R Z323 u8 8),Z3708,Z7281,(R Z323 u8 8)⟩,⟨Z1041,Z4656,Z1041,Z1041⟩,⟨(R Z1869 u108 108),Z5350,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z6863 u44 44) u108 108),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z550 91),Z3892,(R (R Z7505 u44 44) u108 108),(R u91 Z550 91)⟩,⟨Z1242,Z4947,Z1242,Z1242⟩,⟨Z2126,(R Z5526 u114 114),Z2126,Z2126⟩,⟨(R u57 Z2954 57),(R (R Z6967 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u80 Z712 80),Z4226,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),(R u80 Z712 80)⟩,⟨Z1477,Z5100,Z1477,Z1477⟩,⟨Z2358,(R Z5749 u56 56),Z2358,Z2358⟩,⟨(R (R Z3258 u123 123) u128 128),Z7062,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3548,Z7206,(R u1 Z92 1)⟩,⟨(R u27 Z945 27),Z4488,Z7757,(R u27 Z945 27)⟩,⟨(R u80 Z1635 80),Z5227,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2621,Z6775,Z2621,Z2621⟩⟩,⟨⟨(R u72 Z402 72),Z3775,(R (R Z7328 u21 21) u85 85),(R u72 Z402 72)⟩,⟨Z1138,(R Z4684 u114 114),Z1138,Z1138⟩,⟨(R u101 Z1903 101),(R (R Z5376 u36 36) u114 114),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2830 u56 56),Z6891,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u80 Z602 80),(R Z4106 u56 56),Z7529,(R u80 Z602 80)⟩,⟨Z1347,(R Z4996 u114 114),Z1347,Z1347⟩,⟨(R Z2166 u108 108),(R Z5594 u56 56),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R (R Z3102 u108 108) u123 123),Z6992,(R (R Z3102 u108 108) u123 123),(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨(R u80 Z751 80),Z4268,(R (R Z7624 u21 21) u85 85),(R u80 Z751 80)⟩,⟨Z1508,Z5120,Z1508,Z1508⟩,⟨Z2389,Z5821,Z2389,Z2389⟩,⟨(R u64 (R Z3286 u56 56) 64),(R (R Z7096 u21 21) u85 85),(R u64 (R Z3286 u56 56) 64),(R u64 (R Z3286 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3376,(R (R Z7121 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u80 (R u72 Z818 72) 80),Z4324,Z7662,(R u80 (R u72 Z818 72) 80)⟩,⟨Z1533,(R Z5144 u56 56),Z1533,Z1533⟩,⟨Z2429,(R Z5871 u56 56),Z2429,Z2429⟩⟩,⟨⟨(R (R Z166 u8 8) u36 36),Z3596,Z7234,(R (R Z166 u8 8) u36 36)⟩,⟨Z1000,Z4550,(R (R Z7797 u44 44) u108 108),Z1000⟩,⟨(R Z1760 u102 102),Z5293,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2679,(R (R Z6816 u21 21) u85 85),Z2679,Z2679⟩⟩,⟨⟨Z475,Z3818,(R (R Z7370 u44 44) u108 108),Z475⟩,⟨Z1184,Z4730,Z1184,Z1184⟩,⟨(R u101 Z1999 101),Z5424,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2897,(R (R Z6919 u21 21) u85 85),Z2897,Z2897⟩⟩,⟨⟨Z670,Z4146,(R (R Z7570 u21 21) u85 85),Z670⟩,⟨Z1394,Z5060,Z1394,Z1394⟩,⟨(R u37 Z2284 37),(R (R Z5668 u36 36) u56 56),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u64 Z3172 64),(R (R Z7018 u44 44) u108 108),(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3436,(R (R Z7145 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z884,Z4376,Z7693,Z884⟩,⟨Z1551,Z5170,Z1551,Z1551⟩,⟨(R u57 Z2490 57),(R (R Z6741 u44 44) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z247,Z3644,Z7266,Z247⟩,⟨Z1026,(R Z4608 u56 56),(R (R Z7827 u44 44) u108 108),Z1026⟩,⟨Z1815,Z5325,Z1815,Z1815⟩,⟨(R u37 Z2708 37),Z6842,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z510,Z3862,(R (R Z7491 u21 21) u85 85),Z510⟩,⟨(R (R Z1226 u8 8) u56 56),Z4921,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u57 Z2074 57),Z5492,(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2933 121),Z6953,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u80 Z699 80),Z4182,(R (R (R (R Z7590 u21 21) u44 44) u85 85) u108 108),(R u80 Z699 80)⟩,⟨(R u91 Z1425 91),(R Z5082 u114 114),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2329,(R (R Z5713 u36 36) u56 56),Z2329,Z2329⟩,⟨Z3209,(R (R Z7046 u44 44) u108 108),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3495,Z7176,(R u65 Z64 65)⟩,⟨Z921,Z4436,(R (R Z7741 u44 44) u108 108),Z921⟩,⟨(R u91 Z1591 91),(R Z5189 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2560,Z6760,Z2560,Z2560⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3719,Z7308,(R u80 (R u72 Z381 72) 80)⟩,⟨Z1108,(R Z4660 u56 56),Z1108,Z1108⟩,⟨(R u37 Z1880 37),(R Z5357 u114 114),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2788,(R (R Z6867 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z558 91),Z4054,Z7510,(R u91 Z558 91)⟩,⟨(R u72 Z1246 72),Z4977,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R Z2139 u44 44),(R Z5550 u36 36),(R Z2139 u44 44),(R Z2139 u44 44)⟩,⟨(R u121 Z2975 121),Z6973,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z716,(R Z4240 u56 56),(R (R Z7609 u21 21) u85 85),Z716⟩,⟨(R (R Z1495 u85 85) u89 89),Z5106,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨Z2365,(R (R Z5774 u36 36) u114 114),Z2365,Z2365⟩,⟨(R Z3263 u123 123),(R (R Z7082 u21 21) u85 85),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3564,Z7212,(R u1 Z103 1)⟩,⟨(R u27 Z954 27),Z4504,Z7764,(R u27 Z954 27)⟩,⟨(R u80 Z1646 80),Z5240,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2632,Z6796,Z2632,Z2632⟩⟩,⟨⟨(R u1 Z424 1),Z3784,Z7335,(R u1 Z424 1)⟩,⟨(R Z1142 u85 85),(R Z4692 u114 114),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u37 Z1960 37),(R Z5380 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2839,Z6895,Z2839,Z2839⟩⟩,⟨⟨(R Z615 u108 108),Z4114,(R (R Z7539 u44 44) u108 108),(R Z615 u108 108)⟩,⟨Z1352,Z5003,Z1352,Z1352⟩,⟨Z2170,Z5601,Z2170,Z2170⟩,⟨(R u57 Z3111 57),Z6996,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4276 u36 36),(R (R Z7636 u44 44) u108 108),(R u80 Z755 80)⟩,⟨Z1512,Z5124,Z1512,Z1512⟩,⟨Z2401,(R Z5841 u114 114),Z2401,Z2401⟩,⟨Z3319,(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3384,Z7128,(R u65 Z19 65)⟩,⟨(R u80 Z822 80),(R Z4332 u36 36),(R (R Z7669 u44 44) u108 108),(R u80 Z822 80)⟩,⟨Z1538,(R Z5148 u36 36),Z1538,Z1538⟩,⟨Z2433,Z6719,Z2433,Z2433⟩⟩,⟨⟨(R u72 Z180 72),Z3613,Z7239,(R u72 Z180 72)⟩,⟨Z1005,(R Z4564 u36 36),Z7804,Z1005⟩,⟨Z1765,Z5297,Z1765,Z1765⟩,⟨Z2683,Z6824,Z2683,Z2683⟩⟩,⟨⟨Z484,Z3825,Z7374,Z484⟩,⟨(R Z1196 u85 85),Z4907,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5439 u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2907 u128 128),Z6924,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨Z678,Z4154,(R (R Z7574 u21 21) u85 85),Z678⟩,⟨(R u27 Z1398 27),(R Z5067 u114 114),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u37 Z2294 37),Z5680,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3183,Z7023,Z3183,Z3183⟩⟩⟩,⟨⟨⟨Z35,Z3443,(R (R Z7154 u44 44) u108 108),Z35⟩,⟨Z896,(R Z4384 u36 36),(R (R Z7705 u44 44) u108 108),Z896⟩,⟨(R u27 Z1558 27),(R Z5174 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2525 121),Z6745,(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R Z272 u38 38),Z3666,Z7270,(R Z272 u38 38)⟩,⟨Z1030,Z4620,Z7835,Z1030⟩,⟨Z1848,Z5337,Z1848,Z1848⟩,⟨(R u101 Z2729 101),Z6846,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u27 Z520 27),Z3868,(R (R Z7495 u21 21) u85 85),(R u27 Z520 27)⟩,⟨Z1234,Z4930,Z1234,Z1234⟩,⟨(R u121 Z2096 121),Z5506,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z6959 u21 21) u85 85),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨Z703,Z4190,(R (R Z7594 u21 21) u85 85),Z703⟩,⟨(R u91 Z1430 91),Z5086,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2345,(R Z5721 u56 56),Z2345,Z2345⟩,⟨(R u64 Z3219 64),Z7050,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3527,(R (R Z7181 u44 44) u108 108),(R u65 Z68 65)⟩,⟨(R Z932 u114 114),(R Z4448 u114 114),(R (R Z7748 u44 44) u108 108),(R Z932 u114 114)⟩,⟨(R u91 Z1598 91),Z5195,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2594,(R (R Z6766 u21 21) u85 85),Z2594,Z2594⟩⟩,⟨⟨(R u80 (R u72 Z388 72) 80),Z3735,Z7314,(R u80 (R u72 Z388 72) 80)⟩,⟨Z1112,Z4667,Z1112,Z1112⟩,⟨(R u101 Z1894 101),Z5361,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2803 u102 102),Z6872,(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨Z579,Z4076,Z7516,Z579⟩,⟨Z1321,Z4984,Z1321,Z1321⟩,⟨Z2150,Z5578,Z2150,Z2150⟩,⟨(R u121 Z2982 121),Z6978,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z735,Z4248,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z735⟩,⟨Z1500,(R Z5111 u56 56),Z1500,Z1500⟩,⟨Z2374,(R Z5780 u36 36),Z2374,Z2374⟩,⟨(R u64 Z3270 64),Z7086,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3570,(R (R Z7217 u21 21) u85 85),(R u65 Z118 65)⟩,⟨(R u91 Z971 91),Z4520,Z7771,(R u91 Z971 91)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5245,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2642 u123 123),Z6803,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u65 Z441 65),Z3791,Z7340,(R u65 Z441 65)⟩,⟨(R Z1146 u85 85),Z4702,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u37 Z1970 37),(R Z5399 u56 56),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2850,Z6899,Z2850,Z2850⟩⟩,⟨⟨Z630,Z4124,(R (R Z7546 u44 44) u108 108),Z630⟩,⟨(R Z1356 u89 89),Z5037,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2207,(R (R Z5613 u36 36) u56 56),Z2207,Z2207⟩,⟨(R u121 Z3132 121),(R (R Z7002 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u80 Z760 80),(R Z4292 u114 114),(R (R Z7645 u44 44) u108 108),(R u80 Z760 80)⟩,⟨Z1516,Z5129,Z1516,Z1516⟩,⟨Z2409,(R Z5849 u56 56),Z2409,Z2409⟩,⟨Z3327,(R (R Z7104 u21 21) u85 85),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3401,Z7133,(R u65 Z23 65)⟩,⟨(R u1 Z833 1),(R Z4348 u114 114),Z7674,(R u1 Z833 1)⟩,⟨Z1542,(R Z5154 u36 36),Z1542,Z1542⟩,⟨(R u64 Z2438 64),(R (R Z6724 u44 44) u108 108),(R u64 Z2438 64),(R u64 Z2438 64)⟩⟩,⟨⟨Z191,Z3620,(R (R Z7250 u44 44) u108 108),Z191⟩,⟨Z1009,(R (R Z4574 u36 36) u56 56),Z7815,Z1009⟩,⟨Z1797,(R Z5309 u56 56),Z1797,Z1797⟩,⟨Z2693,(R (R Z6832 u44 44) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z495,Z3837,(R (R Z7379 u44 44) u108 108),Z495⟩,⟨(R Z1200 u85 85),(R Z4911 u36 36),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5457,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2911 u128 128),Z6928,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z688,Z4164,(R (R Z7579 u21 21) u85 85),Z688⟩,⟨(R u27 Z1402 27),Z5072,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2310 101),Z5692,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3201,Z7032,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,Z7159,(R u1 Z39 1)⟩,⟨Z905,(R Z4406 u56 56),(R (R Z7715 u44 44) u108 108),Z905⟩,⟨(R u27 Z1565 27),(R Z5178 u114 114),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2544,Z6752,Z2544,Z2544⟩⟩,⟨⟨(R Z298 u102 102),Z3691,(R (R Z7275 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1036,Z4644,Z1036,Z1036⟩,⟨Z1860,Z5345,Z1860,Z1860⟩,⟨(R u101 Z2740 101),(R (R Z6856 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u27 Z529 27),Z3881,(R (R Z7499 u21 21) u85 85),(R u27 Z529 27)⟩,⟨Z1238,Z4935,Z1238,Z1238⟩,⟨(R u121 Z2109 121),Z5514,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2950 57),(R (R Z6963 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u80 Z708 80),Z4210,(R (R Z7599 u21 21) u85 85),(R u80 Z708 80)⟩,⟨Z1457,(R Z5092 u36 36),Z1457,Z1457⟩,⟨(R Z2353 u38 38),Z5737,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3237 u59 59),Z7056,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨Z88,Z3542,(R (R Z7202 u21 21) u85 85),Z88⟩,⟨Z936,Z4464,(R (R Z7752 u44 44) u108 108),Z936⟩,⟨(R u64 Z1615 64),(R Z5204 u56 56),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2606,Z6771,Z2606,Z2606⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3750,(R (R Z7323 u21 21) u85 85),(R u80 (R u72 Z394 72) 80)⟩,⟨Z1132,(R Z4676 u114 114),Z1132,Z1132⟩,⟨(R u101 Z1898 101),Z5370,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2819,Z6879,Z2819,Z2819⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4094,(R (R Z7524 u44 44) u108 108),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1331 u25 25),Z4989,(R Z1331 u25 25),(R Z1331 u25 25)⟩,⟨Z2162,Z5589,Z2162,Z2162⟩,⟨Z3093,(R (R Z6985 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z744,Z4256,(R (R Z7619 u21 21) u85 85),Z744⟩,⟨Z1504,Z5116,Z1504,Z1504⟩,⟨(R Z2380 u102 102),(R Z5787 u36 36),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨(R u64 Z3277 64),Z7090,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3577,(R (R Z7221 u21 21) u85 85),(R u65 Z129 65)⟩,⟨(R u91 Z980 91),(R Z4530 u114 114),(R (R Z7778 u44 44) u108 108),(R u91 Z980 91)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5255,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2647,(R (R Z6808 u21 21) u85 85),Z2647,Z2647⟩⟩,⟨⟨Z459,Z3805,Z7349,Z459⟩,⟨Z1156,(R Z4714 u56 56),Z1156,Z1156⟩,⟨(R u37 Z1974 37),(R Z5403 u114 114),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2856,Z6905,Z2856,Z2856⟩⟩,⟨⟨Z651,Z4133,(R (R Z7550 u44 44) u108 108),Z651⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R Z5042 u114 114),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R (R Z2217 u108 108) u123 123),Z5635,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z3142 121),(R (R Z7009 u44 44) u108 108),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4306,Z7649,(R u80 (R u72 Z808 72) 80)⟩,⟨Z1520,(R Z5134 u56 56),Z1520,Z1520⟩,⟨Z2415,(R (R Z5853 u56 56) u114 114),Z2415,Z2415⟩,⟨Z3351,(R (R Z7111 u44 44) u108 108),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,Z7116,(R u1 Z6 1)⟩,⟨(R u80 (R u72 Z814 72) 80),Z4318,Z7658,(R u80 (R u72 Z814 72) 80)⟩,⟨Z1530,Z5139,Z1530,Z1530⟩,⟨Z2424,(R Z5863 u56 56),Z2424,Z2424⟩⟩,⟨⟨(R Z162 u8 8),Z3591,Z7228,(R Z162 u8 8)⟩,⟨Z992,Z4544,Z7785,Z992⟩,⟨(R Z1737 u38 38),Z5285,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R Z2672 u36 36) u56 56),(R (R Z6813 u21 21) u85 85),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩⟩,⟨⟨Z471,Z3814,(R (R Z7363 u44 44) u108 108),Z471⟩,⟨(R Z1170 u21 21),Z4724,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),(R Z5414 u56 56),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2889,(R (R Z6910 u44 44) u108 108),Z2889,Z2889⟩⟩,⟨⟨Z666,Z4140,(R (R Z7567 u21 21) u85 85),Z666⟩,⟨(R u91 Z1388 91),(R Z5053 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,Z5650,Z2276,Z2276⟩,⟨Z3155,Z7014,Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3432,Z7140,(R u65 Z28 65)⟩,⟨(R u65 Z872 65),Z4362,Z7688,(R u65 Z872 65)⟩,⟨Z1547,Z5163,Z1547,Z1547⟩,⟨(R u80 Z2470 80),Z6736,(R u80 Z2470 80),(R u80 Z2470 80)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3639,Z7260,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1019,(R Z4588 u36 36),(R (R Z7823 u44 44) u108 108),Z1019⟩,⟨Z1812,(R Z5317 u36 36),Z1812,Z1812⟩,⟨Z2700,Z6839,Z2700,Z2700⟩⟩,⟨⟨Z507,Z3858,Z7386,Z507⟩,⟨Z1212,Z4916,Z1212,Z1212⟩,⟨(R u72 Z2057 72),(R Z5466 u36 36),(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z6950,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4174 u56 56),(R (R Z7586 u21 21) u85 85),(R Z695 u16 16)⟩,⟨(R u91 Z1422 91),(R Z5078 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2320 101),(R Z5704 u56 56),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3206 u128 128),Z7042,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3483,Z7167,(R u1 Z44 1)⟩,⟨Z911,Z4424,Z7735,Z911⟩,⟨(R u91 Z1585 91),Z5185,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2555,(R (R Z6757 u44 44) u108 108),Z2555,Z2555⟩⟩,⟨⟨(R Z324 u8 8),Z3713,Z7283,(R Z324 u8 8)⟩,⟨Z1095,(R Z4657 u56 56),Z1095,Z1095⟩,⟨(R Z1870 u108 108),Z5352,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6864 u44 44) u108 108),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z554 91),Z3915,Z7506,(R u91 Z554 91)⟩,⟨(R u72 Z1243 72),Z4949,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨Z2134,Z5529,Z2134,Z2134⟩,⟨(R u57 Z2955 57),(R (R Z6968 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u80 Z713 80),Z4228,(R (R Z7606 u21 21) u85 85),(R u80 Z713 80)⟩,⟨Z1483,Z5102,Z1483,Z1483⟩,⟨Z2359,(R (R Z5770 u36 36) u56 56),Z2359,Z2359⟩,⟨(R (R Z3259 u123 123) u128 128),Z7063,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3550,Z7207,(R u1 Z99 1)⟩,⟨(R u27 Z947 27),(R Z4490 u114 114),Z7759,(R u27 Z947 27)⟩,⟨(R u80 Z1640 80),Z5228,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2623,(R (R Z6793 u21 21) u85 85),Z2623,Z2623⟩⟩,⟨⟨Z406,Z3776,(R (R Z7329 u21 21) u85 85),Z406⟩,⟨Z1139,(R Z4686 u114 114),Z1139,Z1139⟩,⟨(R (R u101 Z1904 101) u102 102),(R Z5377 u36 36),(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨(R Z2831 u56 56),Z6892,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u80 Z603 80),(R Z4108 u56 56),(R (R Z7532 u44 44) u108 108),(R u80 Z603 80)⟩,⟨Z1348,Z4997,Z1348,Z1348⟩,⟨(R Z2167 u108 108),Z5595,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R (R (R Z3103 u108 108) u123 123) u128 128),Z6993,(R (R (R Z3103 u108 108) u123 123) u128 128),(R (R (R Z3103 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R u80 Z752 80),Z4270,(R (R Z7628 u21 21) u85 85),(R u80 Z752 80)⟩,⟨Z1509,(R Z5121 u114 114),Z1509,Z1509⟩,⟨Z2392,Z5829,Z2392,Z2392⟩,⟨(R u64 (R Z3288 u56 56) 64),(R (R Z7097 u21 21) u85 85),(R u64 (R Z3288 u56 56) 64),(R u64 (R Z3288 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3378,Z7122,(R u1 Z11 1)⟩,⟨(R u80 Z819 80),Z4326,Z7663,(R u80 Z819 80)⟩,⟨Z1535,Z5145,Z1535,Z1535⟩,⟨Z2430,Z6713,Z2430,Z2430⟩⟩,⟨⟨(R (R Z167 u8 8) u36 36),Z3602,Z7235,(R (R Z167 u8 8) u36 36)⟩,⟨Z1001,Z4552,(R (R Z7798 u44 44) u108 108),Z1001⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z5294 u56 56),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2680,Z6819,Z2680,Z2680⟩⟩,⟨⟨Z478,Z3820,Z7371,Z478⟩,⟨Z1193,Z4732,Z1193,Z1193⟩,⟨(R u101 Z2000 101),Z5431,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2898,Z6921,Z2898,Z2898⟩⟩,⟨⟨Z671,Z4148,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z671⟩,⟨(R u27 Z1395 27),Z5061,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),(R Z5670 u36 36),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u64 Z3173 64),(R (R Z7019 u44 44) u108 108),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,Z7148,(R u65 Z32 65)⟩,⟨Z887,Z4378,Z7695,Z887⟩,⟨Z1552,Z5171,Z1552,Z1552⟩,⟨(R u57 Z2497 57),Z6742,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3645,Z7267,(R (R Z269 u8 8) u38 38)⟩,⟨Z1027,Z4612,(R (R Z7828 u44 44) u108 108),Z1027⟩,⟨Z1817,Z5327,Z1817,Z1817⟩,⟨(R u37 Z2712 37),Z6843,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z511,Z3863,(R (R Z7492 u21 21) u85 85),Z511⟩,⟨(R (R Z1227 u8 8) u56 56),Z4923,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u57 Z2076 57),(R Z5503 u56 56),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2939 121),Z6954,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u80 Z700 80),Z4184,(R (R Z7591 u21 21) u85 85),(R u80 Z700 80)⟩,⟨(R u91 Z1427 91),Z5083,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2336,(R Z5714 u36 36),Z2336,Z2336⟩,⟨(R Z3210 u128 128),Z7047,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3508,Z7177,(R u65 Z65 65)⟩,⟨Z926,Z4442,Z7742,Z926⟩,⟨(R u91 Z1592 91),Z5190,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2561,Z6761,Z2561,Z2561⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3721,Z7309,(R u80 (R u72 Z384 72) 80)⟩,⟨Z1109,Z4662,Z1109,Z1109⟩,⟨(R u37 Z1881 37),Z5358,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2794,Z6869,Z2794,Z2794⟩⟩,⟨⟨Z560,Z4058,Z7512,Z560⟩,⟨(R u72 Z1247 72),Z4979,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R Z2140 u44 44),Z5567,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2976 121),Z6974,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z717,Z4242,(R (R Z7610 u21 21) u85 85),Z717⟩,⟨(R Z1496 u89 89),Z5107,(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2367,(R (R (R Z5775 u36 36) u56 56) u114 114),Z2367,Z2367⟩,⟨(R u64 Z3265 64),Z7083,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,Z7213,(R u1 Z104 1)⟩,⟨(R u27 Z956 27),Z4512,Z7766,(R u27 Z956 27)⟩,⟨(R u80 Z1649 80),(R Z5241 u114 114),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2636,Z6798,Z2636,Z2636⟩⟩,⟨⟨(R Z429 u25 25),Z3786,(R (R Z7336 u44 44) u108 108),(R Z429 u25 25)⟩,⟨(R Z1143 u85 85),(R Z4694 u56 56),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u37 Z1961 37),(R Z5381 u36 36),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2840,Z6896,Z2840,Z2840⟩⟩,⟨⟨Z618,Z4116,Z7540,Z618⟩,⟨Z1353,(R Z5008 u56 56),Z1353,Z1353⟩,⟨(R (R Z2193 u44 44) u59 59),(R Z5604 u56 56),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,⟨(R u57 Z3112 57),Z6997,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u80 Z757 80),Z4286,Z7640,(R u80 Z757 80)⟩,⟨Z1513,Z5125,Z1513,Z1513⟩,⟨Z2403,(R Z5843 u56 56),Z2403,Z2403⟩,⟨Z3321,(R (R Z7101 u21 21) u85 85),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3385,(R (R Z7130 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u80 (R u72 Z823 72) 80),Z4342,(R (R Z7670 u44 44) u108 108),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1539,(R Z5149 u36 36),Z1539,Z1539⟩,⟨Z2434,Z6721,Z2434,Z2434⟩⟩,⟨⟨(R u72 Z184 72),Z3615,Z7242,(R u72 Z184 72)⟩,⟨Z1006,(R (R Z4566 u36 36) u114 114),Z7806,Z1006⟩,⟨(R Z1786 u36 36),(R Z5298 u114 114),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2690,Z6825,Z2690,Z2690⟩⟩,⟨⟨Z488,Z3830,Z7375,Z488⟩,⟨(R Z1197 u85 85),Z4908,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z5443,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2908,(R (R Z6925 u44 44) u108 108),Z2908,Z2908⟩⟩,⟨⟨Z679,Z4156,(R (R Z7575 u21 21) u85 85),Z679⟩,⟨(R u27 Z1399 27),Z5068,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2299,(R Z5689 u56 56),Z2299,Z2299⟩,⟨Z3192,Z7025,Z3192,Z3192⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R (R Z7155 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z898,Z4396,(R (R Z7712 u44 44) u108 108),Z898⟩,⟨(R u27 Z1559 27),Z5175,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2529 121),Z6748,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R u72 Z285 72),Z3670,(R (R Z7272 u44 44) u108 108),(R u72 Z285 72)⟩,⟨Z1031,Z4624,Z7837,Z1031⟩,⟨Z1850,Z5340,Z1850,Z1850⟩,⟨(R u101 Z2732 101),(R (R Z6849 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u27 Z522 27),Z3873,(R (R Z7496 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R u72 Z1235 72),(R Z4931 u114 114),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u121 Z2100 121),Z5507,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2946,(R (R Z6960 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨Z704,Z4194,(R (R Z7595 u21 21) u85 85),Z704⟩,⟨Z1446,Z5089,Z1446,Z1446⟩,⟨Z2348,(R Z5734 u56 56),Z2348,Z2348⟩,⟨(R u64 Z3220 64),Z7051,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3530,Z7182,(R u65 Z69 65)⟩,⟨(R Z933 u114 114),Z4452,(R (R Z7749 u44 44) u108 108),(R Z933 u114 114)⟩,⟨Z1603,Z5196,Z1603,Z1603⟩,⟨Z2597,Z6767,Z2597,Z2597⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3743,(R (R Z7320 u21 21) u85 85),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1114,Z4668,Z1114,Z1114⟩,⟨(R u101 Z1895 101),(R Z5363 u36 36),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2804 u102 102) u114 114),Z6874,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨(R Z586 u16 16),Z4080,Z7519,(R Z586 u16 16)⟩,⟨Z1324,(R Z4985 u114 114),Z1324,Z1324⟩,⟨Z2152,(R Z5582 u56 56),Z2152,Z2152⟩,⟨(R Z2998 u114 114),Z6979,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z738,Z4250,(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),Z738⟩,⟨Z1501,Z5112,Z1501,Z1501⟩,⟨(R Z2376 u102 102),(R (R Z5783 u36 36) u56 56),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨(R u64 Z3271 64),Z7087,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3572,(R (R Z7218 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u91 Z973 91),Z4524,Z7774,(R u91 Z973 91)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5251,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2644 u123 123),Z6804,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u65 Z443 65),Z3792,Z7343,(R u65 Z443 65)⟩,⟨Z1147,Z4704,Z1147,Z1147⟩,⟨(R u37 Z1971 37),Z5400,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2853,Z6901,Z2853,Z2853⟩⟩,⟨⟨Z640,Z4126,(R (R Z7547 u44 44) u108 108),Z640⟩,⟨(R Z1357 u89 89),(R Z5038 u56 56),(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2209,Z5630,Z2209,Z2209⟩,⟨(R u121 Z3136 121),Z7003,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z764,Z4296,Z7646,Z764⟩,⟨Z1517,Z5131,Z1517,Z1517⟩,⟨Z2411,Z5850,Z2411,Z2411⟩,⟨Z3337,(R (R Z7105 u21 21) u85 85),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3403,Z7134,(R u65 Z24 65)⟩,⟨(R u1 Z840 1),(R Z4354 u56 56),Z7675,(R u1 Z840 1)⟩,⟨Z1543,(R Z5155 u36 36),Z1543,Z1543⟩,⟨(R u64 Z2443 64),Z6727,(R u64 Z2443 64),(R u64 Z2443 64)⟩⟩,⟨⟨Z194,Z3632,Z7251,Z194⟩,⟨Z1011,(R (R Z4576 u36 36) u56 56),(R (R Z7818 u44 44) u108 108),Z1011⟩,⟨Z1799,Z5310,Z1799,Z1799⟩,⟨(R Z2695 u114 114),Z6833,(R Z2695 u114 114),(R Z2695 u114 114)⟩⟩,⟨⟨Z497,Z3839,(R (R Z7380 u44 44) u108 108),Z497⟩,⟨Z1201,Z4912,Z1201,Z1201⟩,⟨(R u72 Z2047 72),(R Z5460 u56 56),(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u57 Z2917 57),(R (R Z6946 u21 21) u85 85),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z689,(R Z4166 u114 114),(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z689⟩,⟨(R u27 Z1403 27),Z5073,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2311 101),(R Z5693 u114 114),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3202,Z7037,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z7160,(R u1 Z40 1)⟩,⟨Z906,(R Z4408 u56 56),(R (R Z7716 u44 44) u108 108),Z906⟩,⟨(R u27 Z1570 27),(R (R Z5179 u56 56) u114 114),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2547,Z6753,Z2547,Z2547⟩⟩,⟨⟨Z300,Z3692,(R (R Z7276 u44 44) u108 108),Z300⟩,⟨Z1038,Z4648,Z1038,Z1038⟩,⟨(R Z1865 u108 108),Z5347,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2753,Z6857,Z2753,Z2753⟩⟩,⟨⟨(R u27 Z531 27),Z3882,Z7502,(R u27 Z531 27)⟩,⟨(R u72 Z1239 72),Z4939,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z2112,Z5516,Z2112,Z2112⟩,⟨(R u57 Z2951 57),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u80 Z709 80),Z4212,(R (R Z7600 u21 21) u85 85),(R u80 Z709 80)⟩,⟨(R (R Z1469 u21 21) u25 25),Z5095,(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R Z2354 u38 38),(R (R Z5739 u56 56) u114 114),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3251,Z7057,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3543,Z7203,(R u1 Z89 1)⟩,⟨(R u27 Z938 27),Z4468,Z7754,(R u27 Z938 27)⟩,⟨Z1617,Z5205,Z1617,Z1617⟩,⟨(R Z2616 u59 59),(R (R Z6772 u44 44) u108 108),(R Z2616 u59 59),(R Z2616 u59 59)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3754,(R (R Z7324 u21 21) u85 85),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1134,(R (R Z4678 u56 56) u114 114),Z1134,Z1134⟩,⟨(R u101 Z1899 101),Z5372,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2821,Z6881,Z2821,Z2821⟩⟩,⟨⟨(R u80 Z592 80),Z4096,Z7525,(R u80 Z592 80)⟩,⟨(R Z1332 u25 25),Z4993,(R Z1332 u25 25),(R Z1332 u25 25)⟩,⟨Z2163,Z5591,Z2163,Z2163⟩,⟨(R (R (R Z3099 u108 108) u123 123) u128 128),Z6986,(R (R (R Z3099 u108 108) u123 123) u128 128),(R (R (R Z3099 u108 108) u123 123) u128 128)⟩⟩,⟨⟨(R Z745 u16 16),Z4258,(R (R Z7620 u21 21) u85 85),(R Z745 u16 16)⟩,⟨Z1505,(R Z5117 u36 36),Z1505,Z1505⟩,⟨(R Z2381 u102 102),(R Z5798 u56 56),(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨(R u64 Z3280 64),Z7092,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3578,(R (R Z7222 u21 21) u85 85),(R u65 Z130 65)⟩,⟨(R u91 Z982 91),Z4536,(R (R Z7779 u44 44) u108 108),(R u91 Z982 91)⟩,⟨Z1712,Z5256,Z1712,Z1712⟩,⟨Z2649,(R (R Z6809 u21 21) u85 85),Z2649,Z2649⟩⟩,⟨⟨Z460,Z3809,Z7350,Z460⟩,⟨Z1157,(R Z4716 u56 56),Z1157,Z1157⟩,⟨(R u101 Z1985 101),(R (R Z5404 u56 56) u114 114),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2857,Z6906,Z2857,Z2857⟩⟩,⟨⟨Z654,Z4134,Z7552,Z654⟩,⟨(R u91 Z1379 91),(R Z5044 u114 114),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5636,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z3143 121),Z7010,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u80 Z809 80),Z4308,(R (R Z7653 u44 44) u108 108),(R u80 Z809 80)⟩,⟨Z1525,Z5135,Z1525,Z1525⟩,⟨Z2416,(R Z5854 u114 114),Z2416,Z2416⟩,⟨Z3352,Z7112,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3373,Z7118,(R u1 Z8 1)⟩,⟨(R u80 Z815 80),Z4320,(R (R Z7660 u44 44) u108 108),(R u80 Z815 80)⟩,⟨Z1531,Z5141,Z1531,Z1531⟩,⟨Z2425,(R Z5869 u56 56),Z2425,Z2425⟩⟩,⟨⟨(R (R Z163 u8 8) u36 36),Z3593,(R (R Z7231 u44 44) u108 108),(R (R Z163 u8 8) u36 36)⟩,⟨Z995,Z4546,Z7787,Z995⟩,⟨Z1753,Z5289,Z1753,Z1753⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6814 u21 21) u85 85),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩⟩,⟨⟨Z472,Z3816,Z7365,Z472⟩,⟨Z1181,Z4726,Z1181,Z1181⟩,⟨(R u101 Z1997 101),Z5415,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2891,Z6911,Z2891,Z2891⟩⟩,⟨⟨Z668,Z4142,(R (R Z7568 u21 21) u85 85),Z668⟩,⟨(R u91 Z1390 91),Z5057,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u37 Z2278 37),Z5656,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3158,(R (R Z7016 u44 44) u108 108),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3433,Z7141,(R u65 Z29 65)⟩,⟨(R (R Z878 u85 85) u89 89),Z4368,(R (R Z7690 u44 44) u108 108),(R (R Z878 u85 85) u89 89)⟩,⟨Z1549,Z5165,Z1549,Z1549⟩,⟨(R u80 Z2476 80),Z6737,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3641,Z7263,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1022,Z4596,(R (R Z7824 u44 44) u108 108),Z1022⟩,⟨Z1813,Z5320,Z1813,Z1813⟩,⟨(R u37 Z2703 37),Z6840,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z508,Z3859,(R (R Z7489 u21 21) u85 85),Z508⟩,⟨(R (R Z1224 u8 8) u56 56),Z4918,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R Z2058 u102 102),(R Z5490 u56 56),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2931 121),Z6951,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z697 u16 16),Z4178,(R (R Z7588 u21 21) u85 85),(R Z697 u16 16)⟩,⟨(R u91 Z1423 91),Z5079,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u101 Z2322 101),Z5705,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3207 u128 128),Z7043,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3486,Z7174,(R u1 Z45 1)⟩,⟨Z914,Z4428,Z7736,Z914⟩,⟨(R u91 Z1586 91),(R Z5187 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2557,Z6758,Z2557,Z2557⟩⟩,⟨⟨(R u72 Z334 72),Z3716,Z7290,(R u72 Z334 72)⟩,⟨Z1106,(R Z4658 u56 56),Z1106,Z1106⟩,⟨(R u37 Z1878 37),(R Z5353 u36 36),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z6865 u44 44) u108 108),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u91 Z555 91),Z4050,Z7507,(R u91 Z555 91)⟩,⟨(R u72 Z1244 72),Z4967,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2135,Z5535,Z2135,Z2135⟩,⟨(R u57 Z2956 57),(R (R Z6969 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z714,(R Z4230 u114 114),(R (R Z7607 u21 21) u85 85),Z714⟩,⟨Z1489,Z5104,Z1489,Z1489⟩,⟨Z2361,(R Z5772 u36 36),Z2361,Z2361⟩,⟨(R (R Z3260 u123 123) u128 128),Z7064,(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3551,(R (R Z7208 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R u27 Z951 27),(R Z4500 u56 56),Z7760,(R u27 Z951 27)⟩,⟨Z1643,(R Z5231 u56 56),Z1643,Z1643⟩,⟨Z2626,Z6794,Z2626,Z2626⟩⟩,⟨⟨(R u1 Z411 1),Z3780,Z7333,(R u1 Z411 1)⟩,⟨Z1140,(R Z4688 u114 114),Z1140,Z1140⟩,⟨Z1958,(R (R Z5378 u36 36) u56 56),Z1958,Z1958⟩,⟨Z2834,Z6893,Z2834,Z2834⟩⟩,⟨⟨Z605,Z4110,Z7533,Z605⟩,⟨Z1350,Z4999,Z1350,Z1350⟩,⟨Z2168,Z5596,Z2168,Z2168⟩,⟨Z3105,(R (R Z6994 u44 44) u108 108),Z3105,Z3105⟩⟩,⟨⟨(R u80 Z753 80),Z4272,(R (R Z7630 u21 21) u85 85),(R u80 Z753 80)⟩,⟨Z1510,Z5122,Z1510,Z1510⟩,⟨Z2395,(R (R Z5839 u56 56) u114 114),Z2395,Z2395⟩,⟨(R u64 (R Z3290 u56 56) 64),(R (R Z7098 u21 21) u85 85),(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,Z7124,(R u1 Z15 1)⟩,⟨(R u80 (R u72 Z820 72) 80),Z4328,(R (R Z7667 u44 44) u108 108),(R u80 (R u72 Z820 72) 80)⟩,⟨Z1536,Z5146,Z1536,Z1536⟩,⟨Z2431,Z6717,Z2431,Z2431⟩⟩,⟨⟨(R u72 Z173 72),Z3603,Z7236,(R u72 Z173 72)⟩,⟨Z1002,(R Z4556 u36 36),(R (R Z7801 u44 44) u108 108),Z1002⟩,⟨(R Z1762 u114 114),Z5295,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2681,(R (R Z6822 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨Z480,Z3823,Z7372,Z480⟩,⟨Z1194,Z4904,Z1194,Z1194⟩,⟨Z2009,Z5432,Z2009,Z2009⟩,⟨Z2901,Z6922,Z2901,Z2901⟩⟩,⟨⟨Z676,(R Z4150 u36 36),(R (R Z7572 u21 21) u85 85),Z676⟩,⟨(R u27 Z1396 27),Z5065,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2290 37),(R Z5674 u114 114),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u64 Z3174 64),(R (R Z7020 u44 44) u108 108),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3439,(R (R Z7152 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z890,Z4380,(R (R Z7698 u44 44) u108 108),Z890⟩,⟨Z1553,(R Z5172 u114 114),Z1553,Z1553⟩,⟨(R u57 Z2499 57),Z6743,(R u57 Z2499 57),(R u57 Z2499 57)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3661,Z7268,(R (R Z270 u8 8) u38 38)⟩,⟨Z1028,Z4614,(R (R Z7830 u44 44) u108 108),Z1028⟩,⟨Z1845,Z5328,Z1845,Z1845⟩,⟨(R u37 Z2714 37),Z6844,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z512,Z3864,(R (R Z7493 u21 21) u85 85),Z512⟩,⟨(R u72 Z1230 72),Z4924,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u57 Z2080 57),(R Z5504 u56 56),(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2940 121),Z6956,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u80 Z701 80),Z4186,(R (R Z7592 u21 21) u85 85),(R u80 Z701 80)⟩,⟨(R u91 Z1428 91),(R Z5084 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2341,(R Z5715 u36 36),Z2341,Z2341⟩,⟨Z3211,Z7048,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3509,Z7178,(R u65 Z66 65)⟩,⟨Z930,Z4444,Z7743,Z930⟩,⟨(R u91 Z1596 91),Z5191,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2562,Z6762,Z2562,Z2562⟩⟩,⟨⟨(R u72 Z385 72),Z3722,Z7310,(R u72 Z385 72)⟩,⟨Z1110,Z4664,Z1110,Z1110⟩,⟨(R u37 Z1885 37),(R Z5359 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6870,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩⟩,⟨⟨Z565,Z4062,Z7513,Z565⟩,⟨Z1249,Z4980,Z1249,Z1249⟩,⟨(R Z2143 u44 44),(R Z5568 u56 56),(R Z2143 u44 44),(R Z2143 u44 44)⟩,⟨(R u121 Z2978 121),(R (R Z6975 u44 44) u108 108),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z722,Z4244,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z722⟩,⟨(R (R Z1498 u85 85) u89 89),Z5108,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨Z2368,(R (R Z5776 u36 36) u114 114),Z2368,Z2368⟩,⟨(R u64 Z3267 64),Z7084,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3568,(R (R Z7215 u21 21) u85 85),(R u65 Z116 65)⟩,⟨(R u91 Z964 91),(R Z4514 u36 36),(R (R Z7769 u44 44) u108 108),(R u91 Z964 91)⟩,⟨(R Z1654 u128 128),Z5242,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2639,(R (R Z6799 u44 44) u108 108),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z434 65),Z3787,Z7337,(R u65 Z434 65)⟩,⟨(R Z1144 u85 85),(R Z4696 u56 56),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u37 Z1962 37),(R Z5386 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2841,Z6897,Z2841,Z2841⟩⟩,⟨⟨Z619,Z4120,Z7543,Z619⟩,⟨(R Z1354 u89 89),Z5029,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R (R Z2194 u44 44) u59 59),Z5606,(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,⟨(R u57 Z3118 57),Z6999,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u80 Z758 80),Z4288,Z7643,(R u80 Z758 80)⟩,⟨Z1514,Z5126,Z1514,Z1514⟩,⟨Z2406,(R Z5847 u56 56),Z2406,Z2406⟩,⟨Z3322,(R (R Z7102 u21 21) u85 85),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3386,Z7131,(R u65 Z21 65)⟩,⟨(R u80 Z826 80),Z4344,(R (R Z7671 u44 44) u108 108),(R u80 Z826 80)⟩,⟨Z1540,(R Z5150 u36 36),Z1540,Z1540⟩,⟨Z2435,Z6722,Z2435,Z2435⟩⟩,⟨⟨(R u72 Z185 72),Z3616,Z7244,(R u72 Z185 72)⟩,⟨Z1007,(R (R Z4568 u36 36) u114 114),Z7808,Z1007⟩,⟨(R Z1787 u36 36),(R Z5300 u114 114),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2691,Z6826,Z2691,Z2691⟩⟩,⟨⟨Z491,Z3833,(R (R Z7377 u44 44) u108 108),Z491⟩,⟨(R Z1198 u85 85),Z4909,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z5447,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2909 u128 128),Z6926,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z680,Z4160,(R (R Z7576 u21 21) u85 85),Z680⟩,⟨(R u27 Z1400 27),Z5070,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2304 101),Z5690,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3193,Z7027,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R (R Z7156 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z901,(R Z4398 u114 114),(R (R Z7713 u44 44) u108 108),Z901⟩,⟨(R u27 Z1560 27),Z5176,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 Z2532 121),Z6750,(R u121 Z2532 121),(R u121 Z2532 121)⟩⟩,⟨⟨(R u72 Z287 72),Z3689,(R (R Z7273 u44 44) u108 108),(R u72 Z287 72)⟩,⟨Z1033,(R Z4636 u56 56),Z7838,Z1033⟩,⟨Z1854,Z5341,Z1854,Z1854⟩,⟨(R u101 Z2734 101),Z6850,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u27 Z524 27),Z3875,(R (R Z7497 u21 21) u85 85),(R u27 Z524 27)⟩,⟨Z1236,Z4932,Z1236,Z1236⟩,⟨(R u121 Z2102 121),Z5508,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),(R (R Z6961 u21 21) u85 85),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z706,Z4202,(R (R Z7597 u21 21) u85 85),Z706⟩,⟨Z1447,Z5090,Z1447,Z1447⟩,⟨(R Z2350 u38 38),Z5735,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u64 Z3221 64),Z7054,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3539,Z7185,(R u65 Z70 65)⟩,⟨(R Z934 u114 114),(R Z4456 u56 56),(R (R Z7750 u44 44) u108 108),(R Z934 u114 114)⟩,⟨Z1606,(R Z5202 u114 114),Z1606,Z1606⟩,⟨Z2600,Z6769,Z2600,Z2600⟩⟩,⟨⟨(R u72 Z391 72),Z3746,(R (R Z7321 u21 21) u85 85),(R u72 Z391 72)⟩,⟨Z1115,Z4670,Z1115,Z1115⟩,⟨(R u101 Z1896 101),Z5366,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2805 u102 102) u114 114),Z6875,(R (R Z2805 u102 102) u114 114),(R (R Z2805 u102 102) u114 114)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R Z4084 u36 36),Z7520,(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1329 u25 25),Z4986,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2160,(R Z5583 u56 56),Z2160,Z2160⟩,⟨Z3052,Z6982,Z3052,Z3052⟩⟩,⟨⟨Z739,Z4252,(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),Z739⟩,⟨Z1502,Z5113,Z1502,Z1502⟩,⟨(R Z2377 u102 102),(R (R Z5784 u36 36) u56 56),(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨(R u64 Z3274 64),(R (R Z7088 u44 44) u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3574,(R (R Z7219 u21 21) u85 85),(R u65 Z126 65)⟩,⟨(R u91 Z977 91),Z4526,(R (R Z7776 u44 44) u108 108),(R u91 Z977 91)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5252 u114 114),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2645 u123 123),(R (R Z6806 u21 21) u85 85),(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u65 Z450 65),Z3795,(R (R Z7346 u44 44) u108 108),(R u65 Z450 65)⟩,⟨Z1148,(R Z4710 u56 56),Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z5401,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2854,Z6903,Z2854,Z2854⟩⟩,⟨⟨Z642,Z4130,(R (R Z7548 u44 44) u108 108),Z642⟩,⟨(R Z1358 u89 89),Z5039,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2211,Z5633,Z2211,Z2211⟩,⟨(R u121 Z3137 121),Z7005,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4300 u56 56),Z7647,(R u80 (R u72 Z805 72) 80)⟩,⟨Z1518,(R Z5132 u114 114),Z1518,Z1518⟩,⟨Z2412,Z5851,Z2412,Z2412⟩,⟨Z3339,Z7108,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3413,Z7135,(R u65 Z25 65)⟩,⟨(R (R Z852 u21 21) u25 25),(R Z4356 u56 56),Z7678,(R (R Z852 u21 21) u25 25)⟩,⟨Z1544,Z5158,Z1544,Z1544⟩,⟨(R u64 Z2449 64),Z6731,(R u64 Z2449 64),(R u64 Z2449 64)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3633,Z7253,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1013,(R Z4578 u36 36),(R (R Z7819 u44 44) u108 108),Z1013⟩,⟨Z1800,Z5314,Z1800,Z1800⟩,⟨(R Z2696 u114 114),Z6835,(R Z2696 u114 114),(R Z2696 u114 114)⟩⟩,⟨⟨Z501,Z3840,(R (R Z7381 u44 44) u108 108),Z501⟩,⟨Z1202,Z4913,Z1202,Z1202⟩,⟨Z2054,Z5461,Z2054,Z2054⟩,⟨(R u57 Z2923 57),Z6947,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨Z690,(R Z4168 u114 114),(R (R Z7582 u21 21) u85 85),Z690⟩,⟨(R u27 Z1404 27),Z5074,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2313 101),(R Z5695 u114 114),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3203,Z7039,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z7161,(R u1 Z41 1)⟩,⟨Z908,Z4412,Z7719,Z908⟩,⟨(R u27 Z1572 27),(R Z5180 u114 114),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2551,Z6754,Z2551,Z2551⟩⟩,⟨⟨(R Z321 u8 8),Z3694,Z7279,(R Z321 u8 8)⟩,⟨Z1039,(R Z4650 u114 114),Z1039,Z1039⟩,⟨(R Z1866 u108 108),(R Z5348 u56 56),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2758,Z6860,Z2758,Z2758⟩⟩,⟨⟨(R u91 Z544 91),Z3890,Z7503,(R u91 Z544 91)⟩,⟨Z1240,Z4940,Z1240,Z1240⟩,⟨Z2117,Z5519,Z2117,Z2117⟩,⟨(R u57 Z2952 57),(R (R Z6965 u21 21) u85 85),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u80 Z710 80),(R Z4216 u36 36),(R (R Z7601 u21 21) u85 85),(R u80 Z710 80)⟩,⟨(R Z1470 u25 25),(R Z5098 u56 56),(R Z1470 u25 25),(R Z1470 u25 25)⟩,⟨(R Z2355 u38 38),(R Z5747 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3252,Z7058,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,Z7204,(R u1 Z90 1)⟩,⟨(R u27 Z941 27),Z4472,Z7755,(R u27 Z941 27)⟩,⟨(R u64 Z1621 64),Z5206,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R Z2618 u59 59),Z6773,(R Z2618 u59 59),(R Z2618 u59 59)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3756,(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u80 (R u72 Z397 72) 80)⟩,⟨Z1136,(R (R Z4680 u56 56) u114 114),Z1136,Z1136⟩,⟨(R u101 Z1901 101),(R Z5373 u36 36),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2827 u56 56),Z6887,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z593,(R Z4098 u114 114),Z7526,Z593⟩,⟨Z1344,Z4994,Z1344,Z1344⟩,⟨(R Z2164 u108 108),(R Z5592 u114 114),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R (R Z3100 u123 123) u128 128),Z6988,(R (R Z3100 u123 123) u128 128),(R (R Z3100 u123 123) u128 128)⟩⟩,⟨⟨(R Z747 u16 16),Z4264,(R (R Z7621 u21 21) u85 85),(R Z747 u16 16)⟩,⟨Z1506,Z5118,Z1506,Z1506⟩,⟨Z2382,(R Z5813 u56 56),Z2382,Z2382⟩,⟨(R u64 Z3283 64),Z7093,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z141,Z3579,(R (R Z7223 u21 21) u85 85),Z141⟩,⟨Z985,(R Z4538 u56 56),(R (R Z7780 u44 44) u108 108),Z985⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5264 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2651,(R (R Z6810 u21 21) u85 85),Z2651,Z2651⟩⟩,⟨⟨Z463,Z3810,Z7351,Z463⟩,⟨Z1158,(R Z4718 u56 56),Z1158,Z1158⟩,⟨(R u101 Z1986 101),(R Z5406 u114 114),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2858,Z6907,Z2858,Z2858⟩⟩,⟨⟨Z660,Z4135,Z7555,Z660⟩,⟨(R u91 Z1380 91),(R Z5045 u114 114),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R Z2220 u108 108) u123 123),Z5644,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z3144 121),Z7011,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u80 Z810 80),Z4312,Z7654,(R u80 Z810 80)⟩,⟨Z1526,Z5136,Z1526,Z1526⟩,⟨Z2418,(R (R Z5857 u56 56) u114 114),Z2418,Z2418⟩,⟨Z3353,Z7113,Z3353,Z3353⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36717 ok36717)
