import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s40506 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326223) (lf 1062971565098647632) (lf 57349)) (node (lf 1026913085091496068) (lf 12886040640) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7896134315035445444742) (lf 8265096203806836424750) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 134705543946405) (lf 140753058660456) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 112159649513604) (lf 3162439) (lf 112159649513604) (lf 112159649513604)) (node (lf 61026049810447) (lf 900806791724777500) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 138553901154406) (lf 1728595) (lf 1728595)) (node (lf 16846282987) (lf 8781442889593360089100) (lf 16846282987) (lf 16846282987))) (node (node (lf 10671546503) (lf 3408249) (lf 10671546503) (lf 10671546503)) (node (lf 1564839) (lf 14227767324) (lf 1564839) (lf 1564839)) (node (lf 15101239449) (lf 90169349013516) (lf 15101239449) (lf 15101239449)) (node (lf 16980549813) (lf 7231862348601457147924) (lf 16980549813) (lf 16980549813))) (node (node (lf 122606218076311) (lf 10604339230) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819226783) (lf 9298113868637915480104) (lf 12819226783) (lf 12819226783)) (node (lf 123710025195735) (lf 130852622024736) (lf 123710025195735) (lf 123710025195735)) (node (lf 115457138711704186634747966) (lf 1153011673150603300) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 1335429) (lf 3326235) (lf 1335429) (lf 1335429)) (node (lf 15503515783) (lf 963886877818667092) (lf 15503515783) (lf 15503515783)) (node (lf 745551) (lf 126456320278586) (lf 745551) (lf 745551)) (node (lf 128108608413863) (lf 666609716033650700) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 5435940877) (lf 3342673) (lf 5435940877) (lf 5435940877)) (node (lf 26941189365801) (lf 1035920280117379100) (lf 26941189365801) (lf 26941189365801)) (node (lf 64327135043605) (lf 11006828580) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135037413930598604) (lf 1071933684510752780) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10805780629) (lf 3441023) (lf 10805780629) (lf 10805780629)) (node (lf 12416622761) (lf 1135033558256893980) (lf 12416622761) (lf 12416622761)) (node (lf 6241869851) (lf 9529802766) (lf 6241869851) (lf 6241869851)) (node (lf 16712114409) (lf 1062930883168305172) (lf 16712114409) (lf 16712114409))) (node (node (lf 2214846489) (lf 1144021519011135528) (lf 2214846489) (lf 2214846489)) (node (lf 17248559295) (lf 1008908577555300396) (lf 17248559295) (lf 17248559295)) (node (lf 70925010329633) (lf 655402) (lf 70925010329633) (lf 70925010329633)) (node (lf 70927023841377) (lf 882802288551657514) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 4630618117) (lf 3440941) (lf 4630618117) (lf 4630618117)) (node (lf 828759099802173604) (lf 15033524320) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1925315) (lf 9298122893429356281928) (lf 1925315) (lf 1925315)) (node (lf 66527500738601) (lf 6051252709085342334988) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 14161240211) (lf 3162463) (lf 14161240211) (lf 14161240211)) (node (lf 12886352040) (lf 138546786959388) (lf 12886352040) (lf 12886352040)) (node (lf 121510330671253) (lf 15570722920) (lf 121510330671253) (lf 121510330671253)) (node (lf 1144045712428351662) (lf 720654011073822734) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 981886983952621706) (lf 1008889888743620632) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 12819325083) (lf 1116979577059901470) (lf 12819325083) (lf 12819325083)) (node (lf 53332555816989) (lf 107762072190996) (lf 53332555816989) (lf 53332555816989)) (node (lf 17114816731) (lf 882790194729222170) (lf 17114816731) (lf 17114816731))) (node (node (lf 123156108132504) (lf 136347495456812) (lf 123156108132504) (lf 123156108132504)) (node (lf 581699) (lf 1117002666804314156) (lf 581699) (lf 581699)) (node (lf 1153045214564941984) (lf 108864805060676) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358772929) (lf 1062970465587003434) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416811) (lf 16912572540) (lf 59926672416811) (lf 59926672416811)) (node (lf 6375989319) (lf 123159664394326) (lf 6375989319) (lf 6375989319)) (node (lf 1049465172316979368) (lf 8707601870102859120652) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 810731505810817156) (lf 3309933) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12148056213) (lf 1144016568389681180) (lf 12148056213) (lf 12148056213)) (node (lf 14430036119) (lf 1071955128611618852) (lf 14430036119) (lf 14430036119)) (node (lf 8389599349) (lf 1062927584633421838) (lf 8389599349) (lf 8389599349))) (node (node (lf 52229017165847) (lf 109960491499548) (lf 52229017165847) (lf 52229017165847)) (node (lf 4362592303) (lf 837761893560320040) (lf 4362592303) (lf 4362592303)) (node (lf 1008927827197329612) (lf 120956614574106) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 16980599021) (lf 792721500716531744) (lf 16980599021) (lf 16980599021))) (node (node (lf 55528894308389) (lf 12080734260) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 15033172012) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 59930162274341) (lf 14898937936) (lf 59930162274341) (lf 59930162274341)) (node (lf 3326211) (lf 1044942872669454404) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 548869) (lf 3277077) (lf 9445732885811436437596) (lf 548869)) (node (lf 1368103) (lf 1135014321366990912) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 123156980039726) (lf 1646665) (lf 1646665)) (node (lf 9003056068993060733092) (lf 5682236762817187397644) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 2080497671) (lf 3457353) (lf 2080497671) (lf 2080497671)) (node (lf 131403519221927) (lf 1116979577059786780) (lf 131403519221927) (lf 131403519221927)) (node (lf 14430150867) (lf 139654889193596) (lf 14430150867) (lf 14430150867)) (node (lf 68726792429613) (lf 8191237151226128269324) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1253401) (lf 3506553) (lf 1253401) (lf 1253401)) (node (lf 1515577) (lf 14362001436) (lf 1515577) (lf 1515577)) (node (lf 16711950537) (lf 108861046964236) (lf 16711950537) (lf 16711950537)) (node (lf 991351) (lf 882786895388819476) (lf 991351) (lf 991351))) (node (node (lf 122606218043535) (lf 92368305225768) (lf 122606218043535) (lf 122606218043535)) (node (lf 1581121) (lf 9298122875837170237480) (lf 1581121) (lf 1581121)) (node (lf 9371954918371161194702) (lf 107763145932836) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358887647) (lf 8707655926492527198244) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1335431) (lf 3178789) (lf 1335431) (lf 1335431)) (node (lf 57728185999397) (lf 14228217940) (lf 57728185999397) (lf 57728185999397)) (node (lf 876635) (lf 139650460008506) (lf 876635) (lf 876635)) (node (lf 1071984270166999206) (lf 8707529812508821061644) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288604685) (lf 3359063) (lf 3288604685) (lf 3288604685)) (node (lf 4362477615) (lf 1144006672784883740) (lf 4362477615) (lf 4362477615)) (node (lf 14295916741) (lf 11811577904) (lf 14295916741) (lf 14295916741)) (node (lf 13503584176538450182222) (lf 8707854071681992327180) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1269787) (lf 3309953) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 1135043453861691420) (lf 12953526425) (lf 12953526425)) (node (lf 14967087323) (lf 9530114062) (lf 14967087323) (lf 14967087323)) (node (lf 16712016057) (lf 8707854076080038838292) (lf 16712016057) (lf 16712016057))) (node (node (lf 2214830105) (lf 107215269134380) (lf 2214830105) (lf 2214830105)) (node (lf 12953526449) (lf 1135009369000722476) (lf 12953526449) (lf 12953526449)) (node (lf 70925010214945) (lf 15838576682) (lf 70925010214945) (lf 70925010214945)) (node (lf 70927023611969) (lf 1044931877552914474) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 10000375941) (lf 3375413) (lf 10000375941) (lf 10000375941)) (node (lf 1044936280432255142) (lf 1135030260728823904) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 8634058124478226382986) (lf 125357748158536) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 13282128667113555558440) (lf 720652911562194956) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 29139004497941) (lf 3318163) (lf 29139004497941) (lf 29139004497941)) (node (lf 1532083) (lf 954858784151683100) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 806234502648332300) (lf 1761367) (lf 1761367)) (node (lf 111830139851395718072385586) (lf 78070694625294) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236557) (lf 13087473688) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953542837) (lf 9297996769550045495326) (lf 12953542837) (lf 12953542837)) (node (lf 68725987057749) (lf 122055723565076) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889607277) (lf 999883785980477466) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123158188531864) (lf 954858787842981934) (lf 123158188531864) (lf 123158188531864)) (node (lf 1630403) (lf 1008922871206674476) (lf 1630403) (lf 1630403)) (node (lf 15772459235) (lf 127556503011396) (lf 15772459235) (lf 15772459235)) (node (lf 1157564759124410592) (lf 8781532981377116962864) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 106507) (lf 3350935) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 17046683715) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989263) (lf 9298276023513268551766) (lf 6375989263) (lf 6375989263)) (node (lf 1925227) (lf 990868890009813004) (lf 1925227) (lf 1925227))) (node (node (lf 954862087049461892) (lf 3244399) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 516153) (lf 954873077803057180) (lf 516153) (lf 516153)) (node (lf 15101255893) (lf 107764152664132) (lf 15101255893) (lf 15101255893)) (node (lf 8389566565) (lf 693635711844433940) (lf 8389566565) (lf 8389566565))) (node (node (lf 86440483642843358226989070) (lf 125353654517788) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4228341791) (lf 1008898681950535720) (lf 4228341791) (lf 4228341791)) (node (lf 1135030266232471756) (lf 130852219371546) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 17249050869) (lf 999887084515360800) (lf 17249050869) (lf 17249050869))) (node (node (lf 88255274414891845003001860) (lf 1144021519816441908) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 15301640236) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497681093) (lf 17180917840) (lf 130307497681093) (lf 130307497681093)) (node (lf 3547567) (lf 8191345268403510935620) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 548871) (lf 3424537) (lf 548871) (lf 548871)) (node (lf 11342766243) (lf 1008916277022687304) (lf 11342766243) (lf 11342766243)) (node (lf 57729796874309) (lf 123157382692916) (lf 57729796874309) (lf 57729796874309)) (node (lf 61029942616135) (lf 639588118269378572) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 96217938911367) (lf 3260747) (lf 96217938911367) (lf 96217938911367)) (node (lf 131403384938639) (lf 783718697226534940) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 9529876494) (lf 14430134419) (lf 14430134419)) (node (lf 13429788191944845590572) (lf 8117459182130410602508) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10330428900450345598996) (lf 3375485) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8120639541) (lf 1035951066443415580) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867253227720) (lf 127552744914956) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 2039929) (lf 882786896194338836) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 900812293779554344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 11806208975238511067168) (lf 126455112319016) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 9371954918370892693662) (lf 122056797306916) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 140203773386943) (lf 990882084149657636) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1597579) (lf 3326245) (lf 1597579) (lf 1597579)) (node (lf 10920940896786848227364) (lf 1144030866671910996) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 1794253) (lf 123158187999296) (lf 1794253) (lf 1794253)) (node (lf 1908841) (lf 6493947545257412608012) (lf 1908841) (lf 1908841))) (node (node (lf 1204243) (lf 3539287) (lf 1204243) (lf 1204243)) (node (lf 4362477609) (lf 109955994976284) (lf 4362477609) (lf 4362477609)) (node (lf 117112149942421) (lf 13288128563) (lf 117112149942421) (lf 117112149942421)) (node (lf 131407411994799) (lf 9445732841830971326476) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 85231410240267290920763402) (lf 878294296514854936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 16711622809) (lf 8264898036627138740254) (lf 16711622809) (lf 16711622809)) (node (lf 14967070931) (lf 129751902421006) (lf 14967070931) (lf 14967070931)) (node (lf 8389615675) (lf 720660608143589402) (lf 8389615675) (lf 8389615675))) (node (node (lf 4362346521) (lf 117657073008684) (lf 4362346521) (lf 4362346521)) (node (lf 17248559281) (lf 1135012667535654956) (lf 17248559281) (lf 17248559281)) (node (lf 123710025212065) (lf 108863462883376) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926620958785) (lf 999906875724562474) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 13221666949) (lf 3522869) (lf 13221666949) (lf 13221666949)) (node (lf 32438613270563) (lf 15302418532) (lf 32438613270563) (lf 32438613270563)) (node (lf 15906611405) (lf 139651399532616) (lf 15906611405) (lf 15906611405)) (node (lf 128108608659625) (lf 8707583855704349605900) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 83417800140907063963435012) (lf 3514795) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64324987297813) (lf 1135002771930857500) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248672278) (lf 806234503185203220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056419) (lf 8707655914397899292686) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 86865915133980) (lf 51129237069837) (lf 51129237069837)) (node (lf 12886425780) (lf 9298122870339612098590) (lf 12886425780) (lf 12886425780)) (node (lf 12839492374438441861204) (lf 140747421515796) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 70926889492573) (lf 8191345245313766752282) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 11208532131) (lf 1144009971319988270) (lf 11208532131) (lf 11208532131)) (node (lf 55531042054213) (lf 1135023662652096556) (lf 55531042054213) (lf 55531042054213)) (node (lf 8634112179769926238370) (lf 13288210502) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 1157564758855778496) (lf 1062946276331094064) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 1155211) (lf 3522881) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292772) (lf 1144052856904466556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893165199) (lf 136354475212896) (lf 13893165199) (lf 13893165199)) (node (lf 7315742763) (lf 1152998479011069964) (lf 7315742763) (lf 7315742763))) (node (node (lf 5838675991) (lf 3342703) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123072213014) (lf 1035937872303685660) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255881) (lf 122057803939920) (lf 15101255881) (lf 15101255881)) (node (lf 7852564533) (lf 720657307058569236) (lf 7852564533) (lf 7852564533))) (node (node (lf 105014166282395) (lf 138547794247708) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341855) (lf 102265856147496) (lf 8523341855) (lf 8523341855)) (node (lf 53332690001951) (lf 96767761055776) (lf 53332690001951) (lf 53332690001951)) (node (lf 139104664527069) (lf 8560280130087163756576) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 125905424130211) (lf 12483387450) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217821735768226848834) (lf 16643981356) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 130307766132933) (lf 130856648556636) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244301) (lf 1044943972181082182) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195163) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745419427) (lf 13423370312) (lf 11745419427) (lf 11745419427)) (node (lf 15638012103) (lf 116560715481146) (lf 15638012103) (lf 15638012103)) (node (lf 128108608643271) (lf 6051198665889813790732) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 927837191354310794) (lf 3211601) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1071953480082833550) (lf 954855485616750620) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 51132995624981) (lf 12013748250) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135037413930598604) (lf 990868890010124300) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 88520954929301) (lf 3506557) (lf 88520954929301) (lf 88520954929301)) (node (lf 3825541145) (lf 1144037459110920220) (lf 3825541145) (lf 3825541145)) (node (lf 1117015867253129368) (lf 81373390077966) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 13872528070710259515448) (lf 8781532965983954173972) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1318945) (lf 11275427880) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268019740704) (lf 1008901980485435436) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329693) (lf 140748495257636) (lf 70925010329693) (lf 70925010329693)) (node (lf 1153061708313116862) (lf 1153011673150914596) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 101716705222821) (lf 1144031962425442390) (lf 101716705222821) (lf 101716705222821)) (node (lf 1794255) (lf 139650862661696) (lf 1794255) (lf 1794255)) (node (lf 66527500755017) (lf 8117261023746805940236) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3244381) (lf 10403094675) (lf 10403094675)) (node (lf 105564995961000) (lf 125351036813340) (lf 105564995961000) (lf 105564995961000)) (node (lf 16443416773) (lf 1466448) (lf 16443416773) (lf 16443416773)) (node (lf 1144045712696983758) (lf 5682263785514463297550) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 85232590957989897410068490) (lf 864774700667502616) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 67623924883483) (lf 900806791724892190) (lf 67623924883483) (lf 67623924883483)) (node (lf 16846119067) (lf 87970862596116) (lf 16846119067) (lf 16846119067)) (node (lf 16980599019) (lf 792718200034115610) (lf 16980599019) (lf 16980599019))) (node (node (lf 106113677910169) (lf 125357412614188) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695649) (lf 1008916274136809516) (lf 141300197695649) (lf 141300197695649)) (node (lf 17248821469) (lf 127555160834096) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002361) (lf 122052099571754) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4764852231) (lf 3506487) (lf 4764852231) (lf 4764852231)) (node (lf 90068884532266470469812234) (lf 15436636262) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 5436465223) (lf 126458065109076) (lf 5436465223) (lf 5436465223)) (node (lf 136904835899561) (lf 6493992581253686394892) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83418980840616371656237060) (lf 3178861) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12416622757) (lf 1008908577555300380) (lf 12416622757) (lf 12416622757)) (node (lf 14430134471) (lf 882803943590625306) (lf 14430134471) (lf 14430134471)) (node (lf 1859763) (lf 8781532962685419290638) (lf 1859763) (lf 1859763))) (node (node (lf 51129237020685) (lf 13086588956) (lf 51129237020685) (lf 51129237020685)) (node (lf 16912957620) (lf 136350046027806) (lf 16912957620) (lf 16912957620)) (node (lf 12839492374438441811996) (lf 96767358402586) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 14020088513050675347548) (lf 738678305187987488) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 55528894275619) (lf 954870335466537012) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940565910645915652) (lf 1117010363385823276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 59930430971973) (lf 129755660517446) (lf 59930430971973) (lf 59930430971973)) (node (lf 3227907) (lf 891820483728162884) (lf 3227907) (lf 3227907)))) (node (node (node (lf 3020136461) (lf 3227973) (lf 3020136461) (lf 3020136461)) (node (lf 61026184060967) (lf 10200907800) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978770998018190) (lf 126459138850916) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040960235) (lf 8117360102938608271372) (lf 16040960235) (lf 16040960235))) (node (node (lf 10268893319) (lf 3424627) (lf 10268893319) (lf 10268893319)) (node (lf 1515671) (lf 1144024264971190300) (lf 1515671) (lf 1515671)) (node (lf 14430052505) (lf 78074720927756) (lf 14430052505) (lf 14430052505)) (node (lf 16712114389) (lf 8191075026037589147668) (lf 16712114389) (lf 16712114389))) (node (node (lf 105014166282383) (lf 900806796221415454) (lf 105014166282383) (lf 105014166282383)) (node (lf 17114341567) (lf 8412616109902717845544) (lf 17114341567) (lf 17114341567)) (node (lf 105785658228184424664186958) (lf 120957017227296) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131228) (lf 882795691481841700) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 125905424130181) (lf 963875882702389312) (lf 125905424130181) (lf 125905424130181)) (node (lf 127008023060679) (lf 1144050653250650156) (lf 127008023060679) (lf 127008023060679)) (node (lf 128108474179749) (lf 130856782774366) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162383) (lf 999920069864292432) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 90117) (lf 3178773) (lf 1071978764487606352) (lf 90117)) (node (lf 8412526037914533249156) (lf 12885450816) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486430125394151096454) (lf 116559910174766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9003074085041039229124) (lf 130857722298476) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 13691363466) (lf 3211591) (lf 13691363466) (lf 13691363466)) (node (lf 91276186993368266130636814) (lf 963857187447488540) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 5839167571) (lf 139653412798566) (lf 5839167571) (lf 5839167571)) (node (lf 1126030764565946594) (lf 9445525676248111906828) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 14429708439) (lf 3424633) (lf 14429708439) (lf 14429708439)) (node (lf 1564823) (lf 1117009263874179100) (lf 1564823) (lf 1564823)) (node (lf 16711852233) (lf 9395585036) (lf 16711852233) (lf 16711852233)) (node (lf 16443547861) (lf 738671708118220820) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014032031887) (lf 13087522846) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325167) (lf 8265105207707556298792) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 140748226822176) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634616894) (lf 792723699739787300) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 1597573) (lf 3408159) (lf 1597573) (lf 1597573)) (node (lf 8486285992611741450374) (lf 1008922874092453972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876623) (lf 9298194943326812946490) (lf 876623) (lf 876623)) (node (lf 131407143526599) (lf 8117234002149041668108) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 3288604687) (lf 3375445) (lf 3288604687) (lf 3288604687)) (node (lf 3288719405) (lf 11274616860) (lf 3288719405) (lf 3288719405)) (node (lf 12544308438262509879316) (lf 417834) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 138554371768524) (lf 1152998479011381260) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 12416393365) (lf 3539327) (lf 12416393365) (lf 12416393365)) (node (lf 12416622745) (lf 16643981340) (lf 12416622745) (lf 12416622745)) (node (lf 6376087579) (lf 96766553096206) (lf 6376087579) (lf 6376087579)) (node (lf 17249018089) (lf 1071938082557263892) (lf 17249018089) (lf 17249018089))) (node (node (lf 35736342749209) (lf 98965375057964) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691323553) (lf 1026922976333217836) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010313297) (lf 14764703786) (lf 70925010313297) (lf 70925010313297)) (node (lf 70927023841345) (lf 96762392346666) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 2483200005) (lf 3440943) (lf 2483200005) (lf 2483200005)) (node (lf 8560118009301034123428) (lf 15033172035) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1925339) (lf 8412724213885960978504) (lf 1925339) (lf 1925339)) (node (lf 57731139051561) (lf 720652909012058124) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 7748434236364146507923) (lf 3211615) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 434227) (lf 139646432804892) (lf 434227) (lf 434227)) (node (lf 134705007206549) (lf 15839158380) (lf 134705007206549) (lf 134705007206549)) (node (lf 9372022478413690945710) (lf 738668407033200654) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 981886983751221386) (lf 1008913529116033048) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 16845889723) (lf 1134993975837818910) (lf 16845889723) (lf 16845889723)) (node (lf 68725718605909) (lf 108861583835156) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114816699) (lf 891797393983979546) (lf 17114816699) (lf 17114816699))) (node (node (lf 1008911880453079192) (lf 139646432993324) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 680003) (lf 1135017065582231596) (lf 680003) (lf 680003)) (node (lf 1859683) (lf 13153992772) (lf 1859683) (lf 1859683)) (node (lf 141304224751841) (lf 1062977062656868394) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 13355835527) (lf 3473723) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 16913031292) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 9298185951520720978006) (lf 7449731143) (lf 7449731143)) (node (lf 9150634525732254580904) (lf 792710503452721164) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 954846693886673028) (lf 3342701) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16443154597) (lf 1008911876090232860) (lf 16443154597) (lf 16443154597)) (node (lf 122609976631495) (lf 12013142058) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121131109) (lf 5903651739295679725588) (lf 8121131109) (lf 8121131109))) (node (node (lf 52229017165839) (lf 116557561364508) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592287) (lf 900812289283031080) (lf 4362592287) (lf 4362592287)) (node (lf 1135030266232520916) (lf 122056126218266) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16980599005) (lf 882793493264105504) (lf 16980599005) (lf 16980599005))) (node (node (lf 55528894341157) (lf 13087703092) (lf 55528894341157) (lf 55528894341157)) (node (lf 7822338331541218279556) (lf 1117015860944044076) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307766132963) (lf 15570108496) (lf 130307766132963) (lf 130307766132963)) (node (lf 3416479) (lf 1062957271447371844) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 90119) (lf 3326229) (lf 8781713150650979549278) (lf 90119)) (node (lf 3154452519) (lf 1144021520621748288) (lf 3154452519) (lf 3154452519)) (node (lf 44535120453701) (lf 9298167915131978907694) (lf 44535120453701) (lf 44535120453701)) (node (lf 9003074083391570215076) (lf 5903597691702104670220) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3154239495) (lf 3162443) (lf 3154239495) (lf 3154239495)) (node (lf 105015240155279) (lf 1134993975837704220) (lf 105015240155279) (lf 105015240155279)) (node (lf 14698586323) (lf 9395658764) (lf 14698586323) (lf 14698586323)) (node (lf 1639378441399517284) (lf 8560172032700990390284) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 18143619768341) (lf 3539321) (lf 18143619768341) (lf 18143619768341)) (node (lf 4362543157) (lf 1135024762163740700) (lf 4362543157) (lf 4362543157)) (node (lf 15101141145) (lf 9395896332) (lf 15101141145) (lf 15101141145)) (node (lf 1040503) (lf 81369229508628) (lf 1040503) (lf 1040503))) (node (node (lf 122608365592719) (lf 810740301231980584) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862534705) (lf 123156577386536) (lf 70922862534705) (lf 70922862534705)) (node (lf 8265145767599913156766) (lf 108862657576996) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887615) (lf 882795692287361060) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1597575) (lf 3195173) (lf 1597575) (lf 1597575)) (node (lf 89464347826477860678582308) (lf 14228676692) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 12175328519692063621130) (lf 9298276008120105762874) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 1044962122311188646) (lf 9445399575458545303564) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 5436088333) (lf 3408215) (lf 5436088333) (lf 5436088333)) (node (lf 35737416605737) (lf 95660598984732) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916693) (lf 12013928496) (lf 14295916693) (lf 14295916693)) (node (lf 13503516619794991923246) (lf 9445723834631716569100) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 32437673631771) (lf 9328681004) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711688377) (lf 1144050653250650140) (lf 16711688377) (lf 16711688377)) (node (lf 14832853203) (lf 120955809267726) (lf 14832853203) (lf 14832853203)) (node (lf 1153058410180968632) (lf 9445723839029763080212) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 53328528777241) (lf 109960491499564) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526433) (lf 1144016568389681196) (lf 12953526433) (lf 12953526433)) (node (lf 12987084341976450596896) (lf 15972810794) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 70926889590881) (lf 1062946276330831914) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 11074117765) (lf 3391797) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432255140) (lf 1144037459983581280) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 14832738501) (lf 126457259802696) (lf 14832738501) (lf 14832738501)) (node (lf 13282196222757367775272) (lf 8117288045344570212364) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 46731190542357) (lf 3342687) (lf 46731190542357) (lf 46731190542357)) (node (lf 1466531) (lf 1008901980485435420) (lf 1466531) (lf 1466531)) (node (lf 52232641470535) (lf 98415686270988) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056437) (lf 7231916388498450808846) (lf 2056437) (lf 2056437))) (node (node (lf 51129505521691) (lf 1134990678310223896) (lf 51129505521691) (lf 51129505521691)) (node (lf 16980123835) (lf 9298059819944828796958) (lf 16980123835) (lf 16980123835)) (node (lf 53332555767837) (lf 127553281785876) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889607261) (lf 1062934181703188506) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 1026937269984591916) (lf 1728707) (lf 1728707)) (node (lf 15369789603) (lf 129755526299716) (lf 15369789603) (lf 15369789603)) (node (lf 1157564759124410560) (lf 891809488611885104) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 122891) (lf 3375425) (lf 122891) (lf 122891)) (node (lf 59926672416805) (lf 17047249022) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449731087) (lf 9372081014206750490710) (lf 7449731087) (lf 7449731087)) (node (lf 7449976939) (lf 999876089398771724) (lf 7449976939) (lf 7449976939))) (node (node (lf 954862087250813060) (lf 3260783) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 466983) (lf 963880277192015900) (lf 466983) (lf 466983)) (node (lf 14430150857) (lf 1062957276212330564) (lf 14430150857) (lf 14430150857)) (node (lf 8389566549) (lf 8117261028144852451348) (lf 8389566549) (lf 8389566549))) (node (node (lf 86441664369572614550798358) (lf 1138716) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523341883) (lf 11274649640) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 140747824168986) (lf 1826911) (lf 1826911)) (node (lf 141304224653533) (lf 1062937480238071840) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 88255274414894044026257412) (lf 900822189384204346) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 1117018059967332396) (lf 1630279) (lf 1630279)) (node (lf 130307497681061) (lf 122060555403356) (lf 130307497681061) (lf 130307497681061)) (node (lf 3383707) (lf 8560280149878373056580) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286739) (lf 3473689) (lf 286739) (lf 286739)) (node (lf 11745435815) (lf 1026930675532202056) (lf 11745435815) (lf 11745435815)) (node (lf 1477224663142154308) (lf 139650057355316) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 108203214782563847118798886) (lf 8707502790911056789516) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 783713206178758790) (lf 3293515) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 131404458745999) (lf 837761893560287260) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 12013649934) (lf 14698569875) (lf 14698569875)) (node (lf 1639378441399468076) (lf 8191246158425383026700) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1261038683667218452) (lf 3391869) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362543145) (lf 15033171996) (lf 4362543145) (lf 4362543145)) (node (lf 1008923978503880856) (lf 129751768203276) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 70926621024313) (lf 8117450179329202356244) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 8191210140627843104910) (lf 954855489308098600) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 11806492703664705568816) (lf 136350717116456) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 9371950412022486253726) (lf 127554355527716) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 1153061709118554334) (lf 999889283538616356) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 97318121824421) (lf 1008923973604081750) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925325) (lf 126456722931776) (lf 1925325) (lf 1925325)) (node (lf 66527500755045) (lf 7231817308207136849932) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812111379) (lf 3539291) (lf 1812111379) (lf 1812111379)) (node (lf 11215908654132681343016) (lf 116553870049308) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832804037) (lf 13289021510) (lf 14832804037) (lf 14832804037)) (node (lf 140203773485231) (lf 8707908114877520871436) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 85232590831888008332066826) (lf 83572212203544) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9150449853405299277976) (lf 92369580261406) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 16846151899) (lf 130851414065166) (lf 16846151899) (lf 16846151899)) (node (lf 8523833435) (lf 8117288053041151606810) (lf 8523833435) (lf 8523833435))) (node (node (lf 6509830169) (lf 123154631229484) (lf 6509830169) (lf 6509830169)) (node (lf 17248559265) (lf 1144019866924613676) (lf 17248559265) (lf 17248559265)) (node (lf 17248821471) (lf 11811815472) (lf 17248821471) (lf 17248821471)) (node (lf 14167680482238421467232) (lf 1071964470836232234) (lf 14167680482238421467232) (lf 14167680482238421467232)))) (node (node (node (lf 13221798021) (lf 3359031) (lf 13221798021) (lf 13221798021)) (node (lf 58827831877675) (lf 1135032459752079460) (lf 58827831877675) (lf 58827831877675)) (node (lf 14832738445) (lf 8412724220483030745172) (lf 14832738445) (lf 14832738445)) (node (lf 136904835915977) (lf 8781370831999322030092) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 83418980732527781374738436) (lf 3359079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363716797751741530148) (lf 1144009971319816220) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12618104419007622332438) (lf 882803943187972116) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056403) (lf 882783597659455502) (lf 2056403) (lf 2056403))) (node (node (lf 18143888187405) (lf 92368305192988) (lf 18143888187405) (lf 18143888187405)) (node (lf 138551351525556) (lf 123155906297886) (lf 138551351525556) (lf 138551351525556)) (node (lf 12839366271999406669852) (lf 87971265249306) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 68727329366109) (lf 8560280126788628873242) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15235063971) (lf 864790093830291508) (lf 15235063971) (lf 15235063971)) (node (lf 11953940565910847266882) (lf 1144030862041055276) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 1876069) (lf 120959567364166) (lf 1876069) (lf 1876069)) (node (lf 1157563659344150720) (lf 1071953475720052784) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 1171595) (lf 3547567) (lf 1171595) (lf 1171595)) (node (lf 1433647) (lf 1035911484024258584) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 138553498501216) (lf 16040845519) (lf 16040845519)) (node (lf 7449960547) (lf 7231916387398939181068) (lf 7449960547) (lf 7449960547))) (node (node (lf 5838725143) (lf 3482023) (lf 5838725143) (lf 5838725143)) (node (lf 1515699) (lf 13422362652) (lf 1515699) (lf 1515699)) (node (lf 16711950551) (lf 127555362160720) (lf 16711950551) (lf 16711950551)) (node (lf 7852433461) (lf 7231844334202947633172) (lf 7852433461) (lf 7852433461))) (node (node (lf 122606352326811) (lf 756691608145297438) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575611) (lf 9150422822457658785832) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701855) (lf 107762877497376) (lf 69825498701855) (lf 69825498701855)) (node (lf 16980549869) (lf 9445723845626832846880) (lf 16980549869) (lf 16980549869))) (node (node (lf 125906229436579) (lf 13087752250) (lf 125906229436579) (lf 125906229436579)) (node (lf 98530627489893313900199942) (lf 16912449580) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130307766132901) (lf 140752253354076) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260685) (lf 1071965570347958342) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3244315) (lf 1106053) (lf 1106053)) (node (lf 15503515811) (lf 1135017066589290568) (lf 15503515811) (lf 15503515811)) (node (lf 15638012101) (lf 9298122885732774887482) (lf 15638012101) (lf 15638012101)) (node (lf 128108608643239) (lf 666609713483513868) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7600842271574514024582) (lf 3244369) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1071961176731410574) (lf 963862685005709340) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 46734814781461) (lf 12013797408) (lf 46734814781461) (lf 46734814781461)) (node (lf 138554371817700) (lf 999876089399083020) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10268893333) (lf 3539325) (lf 10268893333) (lf 10268893333)) (node (lf 8120639529) (lf 1135032458745249820) (lf 8120639529) (lf 8120639529)) (node (lf 1117015867118911640) (lf 84671925010446) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 13872496543863466164280) (lf 990873288056635412) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18144022470681) (lf 13087604776) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664302850080) (lf 1026919677798285356) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 53332690051105) (lf 11811553322) (lf 53332690051105) (lf 53332690051105)) (node (lf 1148555359906676926) (lf 8560280132286187012132) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1089541) (lf 3260715) (lf 1089541) (lf 1089541)) (node (lf 128104984289445) (lf 1144031966183538774) (lf 128104984289445) (lf 128104984289445)) (node (lf 1925327) (lf 8265096218100487585864) (lf 1925327) (lf 1925327)) (node (lf 66527500754985) (lf 8191048000041778364428) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161191059) (lf 3277149) (lf 14161191059) (lf 14161191059)) (node (lf 11879694504) (lf 126450682658844) (lf 11879694504) (lf 11879694504)) (node (lf 14295802005) (lf 974928) (lf 14295802005) (lf 14295802005)) (node (lf 1144045712696983726) (lf 5903624714399380570126) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 102815008776339) (lf 900803497686532120) (lf 102815008776339) (lf 102815008776339)) (node (lf 11584834533905444192282) (lf 954849988058644510) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9224371956933029675162) (lf 90169885884436) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599003) (lf 7231916395095520575514) (lf 16980599003) (lf 16980599003))) (node (node (lf 123708011454623) (lf 1138732) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 1026930672914726956) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101304993) (lf 129754184122416) (lf 15101304993) (lf 15101304993)) (node (lf 141304359002337) (lf 127550328799274) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 4764917767) (lf 3522871) (lf 4764917767) (lf 4764917767)) (node (lf 90068884532267569981440010) (lf 1144040762276560998) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6376005711) (lf 136353669906516) (lf 6376005711) (lf 6376005711)) (node (lf 136904835670185) (lf 7231862344203410636812) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 99516071190675) (lf 3195245) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416622741) (lf 12482723868) (lf 12416622741) (lf 12416622741)) (node (lf 14430134423) (lf 98416626106394) (lf 14430134423) (lf 14430134423)) (node (lf 1728691) (lf 891790796914212878) (lf 1728691) (lf 1728691))) (node (node (lf 1302559) (lf 98965375057948) (lf 1302559) (lf 1302559)) (node (lf 16913006772) (lf 138549069316126) (lf 16913006772) (lf 16913006772)) (node (lf 139103053766869) (lf 107762474844186) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304224768221) (lf 8707601881097975398432) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 29140078370853) (lf 963869285632622644) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 1135024762163740716) (lf 112713432342661) (lf 112713432342661)) (node (lf 59930430971941) (lf 130855172161606) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260675) (lf 8560181070686570725444) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9887652997285959254020) (lf 3260741) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 61026184060943) (lf 139648178307096) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465225) (lf 136354743648356) (lf 5436465225) (lf 5436465225)) (node (lf 15906726115) (lf 8191147079233580695564) (lf 15906726115) (lf 15906726115))) (node (node (lf 14429659287) (lf 3539315) (lf 14429659287) (lf 14429659287)) (node (lf 1564851) (lf 1008922871206674460) (lf 1564851) (lf 1564851)) (node (lf 16711868569) (lf 81373255860236) (lf 16711868569) (lf 16711868569)) (node (lf 16712114357) (lf 8707583860102396117012) (lf 16712114357) (lf 16712114357))) (node (node (lf 122606352326799) (lf 954849991749959710) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 109962437656616) (lf 12819325103) (lf 12819325103)) (node (lf 105784551419033653416149022) (lf 122056528871456) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2089087) (lf 90165322530852) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436549) (lf 1008911878976176192) (lf 125906229436549) (lf 125906229436549)) (node (lf 127007083520135) (lf 1144052852273938476) (lf 127007083520135) (lf 127007083520135)) (node (lf 134706081079493) (lf 140752387571806) (lf 134706081079493) (lf 134706081079493)) (node (lf 3211535) (lf 1044956066809086032) (lf 3211535) (lf 3211535)))))) (node (node (node (node (node (lf 155653) (lf 3195157) (lf 1153043558988234832) (lf 155653)) (node (lf 1026919682161262724) (lf 13087801408) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 9298113871936450363438) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041039229092) (lf 140753327095916) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 112159649513604) (lf 3227975) (lf 112159649513604) (lf 112159649513604)) (node (lf 91277957943850287122137102) (lf 1008893184392282140) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6107603027) (lf 138555109113976) (lf 6107603027) (lf 6107603027)) (node (lf 1941613) (lf 882782498147827724) (lf 1941613) (lf 1941613))) (node (node (lf 14429642887) (lf 3449251) (lf 14429642887) (lf 14429642887)) (node (lf 1368215) (lf 1135023662652096540) (lf 1368215) (lf 1368215)) (node (lf 14295834777) (lf 96766418878476) (lf 14295834777) (lf 14295834777)) (node (lf 16443547829) (lf 8117306064141126238228) (lf 16443547829) (lf 16443547829))) (node (node (lf 122606218076303) (lf 1134993976845107230) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325151) (lf 117659019165736) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612319) (lf 11006197796) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304358985967) (lf 8117360116132747804708) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 1138823) (lf 3440927) (lf 1138823) (lf 1138823)) (node (lf 1384489) (lf 1008922877850550356) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 136351925076026) (lf 745539) (lf 745539)) (node (lf 131407143297191) (lf 8191020978444014092300) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088335) (lf 3391829) (lf 5436088335) (lf 5436088335)) (node (lf 35737416622121) (lf 1116985074618007580) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308434414017740820) (lf 1466410) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1957999) (lf 8191345237617185357836) (lf 1957999) (lf 1957999))) (node (node (lf 12416458905) (lf 3178881) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 16912449564) (lf 16711622837) (lf 16711622837)) (node (lf 8255135771) (lf 107761669537806) (lf 8255135771) (lf 8255135771)) (node (lf 141303956185273) (lf 1153002877057892372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 53328528793625) (lf 105562444922924) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197744817) (lf 12482723884) (lf 141300197744817) (lf 141300197744817)) (node (lf 53332555735073) (lf 14898937898) (lf 53332555735073) (lf 53332555735073)) (node (lf 70927023808609) (lf 990888681219162154) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 1044931881915957412) (lf 15033983072) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1794187) (lf 123158724870216) (lf 1794187) (lf 1794187)) (node (lf 66527500509225) (lf 7231844329804901122060) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1220629) (lf 3277151) (lf 1220629) (lf 1220629)) (node (lf 483379) (lf 837765192095219740) (lf 483379) (lf 483379)) (node (lf 134704470204565) (lf 15973376110) (lf 134704470204565) (lf 134704470204565)) (node (lf 958547) (lf 738668409583337486) (lf 958547) (lf 958547))) (node (node (lf 8043618172539877081226) (lf 1026904287253135384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16845856923) (lf 1144001175226777630) (lf 16845856923) (lf 16845856923)) (node (lf 51133398294557) (lf 9932767252) (lf 51133398294557) (lf 51133398294557)) (node (lf 9372081034554964132026) (lf 8191246166121964421146) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123158188531870) (lf 139651063988268) (lf 123158188531870) (lf 123158188531870)) (node (lf 811075) (lf 1144024264971190316) (lf 811075) (lf 811075)) (node (lf 6913040483) (lf 120959433146436) (lf 6913040483) (lf 6913040483)) (node (lf 141304224751809) (lf 1153049056546455594) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 13355901063) (lf 3506491) (lf 13355901063) (lf 13355901063)) (node (lf 59926403964965) (lf 17046683659) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302181903) (lf 136353804124246) (lf 5302181903) (lf 5302181903)) (node (lf 1117020816129196200) (lf 882782497342308364) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 954862087250813074) (lf 3162479) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 16443154581) (lf 12885426204) (lf 16443154581) (lf 16443154581)) (node (lf 118211661586583) (lf 120958292295722) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131093) (lf 6051225691885624573972) (lf 8121131093) (lf 8121131093))) (node (node (lf 52228882915351) (lf 116561319460892) (lf 52228882915351) (lf 52228882915351)) (node (lf 8523358271) (lf 954855485616783400) (lf 8523358271) (lf 8523358271)) (node (lf 1135030266232520908) (lf 127553684439066) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 141304224719085) (lf 8117450185926272122912) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88253503491431971867082756) (lf 1135006071473012788) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 1135030259721961516) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474425541) (lf 15838576720) (lf 128108474425541) (lf 128108474425541)) (node (lf 3482023) (lf 1071964470836330564) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 155655) (lf 3375385) (lf 155655) (lf 155655)) (node (lf 6912548903) (lf 954873081494143048) (lf 6912548903) (lf 6912548903)) (node (lf 57729259987013) (lf 138550143057966) (lf 57729259987013) (lf 57729259987013)) (node (lf 9003074085041038983332) (lf 7231763265011608305676) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3154370575) (lf 3195211) (lf 3154370575) (lf 3154370575)) (node (lf 131404458762415) (lf 1144001175226662940) (lf 131404458762415) (lf 131404458762415)) (node (lf 14295916691) (lf 12013633548) (lf 14295916691) (lf 14295916691)) (node (lf 1639370194860933164) (lf 8707745985290935238668) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 31338296188949) (lf 3187075) (lf 31338296188949) (lf 31338296188949)) (node (lf 3825639465) (lf 1144031961552699420) (lf 3825639465) (lf 3825639465)) (node (lf 16711950489) (lf 120955675049996) (lf 16711950489) (lf 16711950489)) (node (lf 974951) (lf 7231916391796985692180) (lf 974951) (lf 974951))) (node (node (lf 7010483411371519295630) (lf 864783496760524840) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 70922862534689) (lf 9298167911833444024360) (lf 70922862534689) (lf 70922862534689)) (node (lf 9371954918371161194654) (lf 11006509092) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358756543) (lf 8117450188125295378468) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1204363) (lf 3227941) (lf 1204363) (lf 1204363)) (node (lf 10920940892388331929636) (lf 1135023663659057236) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1695949) (lf 9372080998813587701818) (lf 1695949) (lf 1695949)) (node (lf 1071984270166769830) (lf 5903651734897633214476) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 5436219405) (lf 3424599) (lf 5436219405) (lf 5436219405)) (node (lf 3288703017) (lf 98959536521244) (lf 3288703017) (lf 3288703017)) (node (lf 121510330785989) (lf 11812134960) (lf 121510330785989) (lf 121510330785989)) (node (lf 13503584176538449985582) (lf 8560289126291302236172) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 50031738724379) (lf 107212584484888) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416524441) (lf 1144052852273938460) (lf 12416524441) (lf 12416524441)) (node (lf 16846135515) (lf 122055320911886) (lf 16846135515) (lf 16846135515)) (node (lf 2056315) (lf 7231844337501482516506) (lf 2056315) (lf 2056315))) (node (node (lf 4362346525) (lf 116557561364524) (lf 4362346525) (lf 4362346525)) (node (lf 17248559289) (lf 12885426220) (lf 17248559289) (lf 17248559289)) (node (lf 12987084341976316379168) (lf 17180917802) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 70926889590849) (lf 1071953475719790634) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 13221601413) (lf 3473717) (lf 13221601413) (lf 13221601413)) (node (lf 25841543503907) (lf 1144037463741677664) (lf 25841543503907) (lf 25841543503907)) (node (lf 15906480325) (lf 136352864600136) (lf 15906480325) (lf 15906480325)) (node (lf 136904835916005) (lf 8191075021639542636556) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3440993) (lf 46732801155093) (lf 46732801155093)) (node (lf 1466515) (lf 11677319196) (lf 1466515) (lf 1466515)) (node (lf 52232641372183) (lf 882803942651101196) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007267) (lf 7305703364793423233038) (lf 2007267) (lf 2007267))) (node (node (lf 15944730714125) (lf 1144021517937393688) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980074677) (lf 8265096195010743402526) (lf 16980074677) (lf 16980074677)) (node (lf 68725987057693) (lf 129752305074196) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727732019293) (lf 1071941381092147226) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 2885984291) (lf 11678081070) (lf 2885984291) (lf 2885984291)) (node (lf 1859779) (lf 14227767340) (lf 1859779) (lf 1859779)) (node (lf 15772475619) (lf 130855037943876) (lf 15772475619) (lf 15772475619)) (node (lf 9482770506747171569856) (lf 990888681219424304) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 221195) (lf 3408193) (lf 221195) (lf 221195)) (node (lf 59926672416781) (lf 1144050657881211000) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972615) (lf 9298185957018279116896) (lf 14966972615) (lf 14966972615)) (node (lf 7315742819) (lf 1044912086343565324) (lf 7315742819) (lf 7315742819))) (node (node (lf 1237015) (lf 3285391) (lf 1237015) (lf 1237015)) (node (lf 466967) (lf 1008916274136809500) (lf 466967) (lf 466967)) (node (lf 16711868629) (lf 108863664291910) (lf 16711868629) (lf 16711868629)) (node (lf 8389566517) (lf 9445426601454356086804) (lf 8389566517) (lf 8389566517))) (node (node (lf 88521357615255) (lf 548892) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228243487) (lf 95668786282536) (lf 4228243487) (lf 4228243487)) (node (lf 69825498701915) (lf 90170691190816) (lf 69825498701915) (lf 69825498701915)) (node (lf 17249050861) (lf 1153009474127659040) (lf 17249050861) (lf 17249050861))) (node (node (lf 88255274414894044227608580) (lf 954865384912748602) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 43435608825863) (lf 1135032458745249836) (lf 43435608825863) (lf 43435608825863)) (node (lf 125909316706469) (lf 127558113624156) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178765) (lf 990900775847329862) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548883) (lf 3490073) (lf 548883) (lf 548883)) (node (lf 11342766215) (lf 1035937878545055816) (lf 11342766215) (lf 11342766215)) (node (lf 13490512069) (lf 9298059835337991585850) (lf 13490512069) (lf 13490512069)) (node (lf 108203214755541699262988326) (lf 5682263784414951669772) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 927828394254614662) (lf 3342667) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 855780697969049742) (lf 864783491727163420) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 8043744303020015894674) (lf 9530433550) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104127639781) (lf 8560181039900245147660) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 1261038684137005078) (lf 3416479) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543129) (lf 1117015860944044060) (lf 4362543129) (lf 4362543129)) (node (lf 1117015867253227672) (lf 130851279847436) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 13872528070710259515496) (lf 8191237155624174780436) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8191210140627843072142) (lf 963877533915988008) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11806492703664705568800) (lf 138549740404776) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1843297) (lf 129753378816036) (lf 1843297) (lf 1843297)) (node (lf 1153061709118554302) (lf 1044925280483409956) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597587) (lf 3457321) (lf 1597587) (lf 1597587)) (node (lf 128104447402149) (lf 14362435670) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679499) (lf 136352327729216) (lf 1679499) (lf 1679499)) (node (lf 57731273498697) (lf 7305604284502109274124) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5570207763) (lf 3178845) (lf 5570207763) (lf 5570207763)) (node (lf 106114751783081) (lf 117653515894812) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 13288529990) (lf 16443482325) (lf 16443482325)) (node (lf 140203773452463) (lf 8781695091172493295628) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 85232590957989897477251082) (lf 810731505138958360) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1531963) (lf 9150341752166807830558) (lf 1531963) (lf 1531963)) (node (lf 14967070875) (lf 140747018862606) (lf 14967070875) (lf 14967070875)) (node (lf 8523833403) (lf 8560009910810986151962) (lf 8523833403) (lf 8523833403))) (node (node (lf 53330676293657) (lf 123151745310764) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 954873077803057196) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321377) (lf 120958090969136) (lf 15101321377) (lf 15101321377)) (node (lf 14167680482238421270592) (lf 108857020432426) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 882795696851353733) (lf 3408183) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 90068884478223274941366282) (lf 1144039662764933220) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480269) (lf 9298167936022699835476) (lf 15906480269) (lf 15906480269)) (node (lf 136904835915945) (lf 9445453618654073847820) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 83418980840614172431630340) (lf 3228009) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11363716797751741530132) (lf 900822184887795740) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 12618104422856248573974) (lf 98416223453204) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2056371) (lf 8560172033800502018062) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521685) (lf 9328492572) (lf 51129505521685) (lf 51129505521685)) (node (lf 138551351525556) (lf 9298185920734395400222) (lf 138551351525556) (lf 138551351525556)) (node (lf 12839492374438441861148) (lf 90170288537626) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 14020102025499227619436) (lf 8707854079378573721626) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1017911383462019235) (lf 900818890849321012) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 11953868501719538221060) (lf 1008923970718318636) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 57731139264581) (lf 122059079008326) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162371) (lf 8191345257408394657840) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1269899) (lf 3178821) (lf 1269899) (lf 1269899)) (node (lf 26941189349391) (lf 1143997876691763224) (lf 26941189349391) (lf 26941189349391)) (node (lf 14966972559) (lf 139653010145376) (lf 14966972559) (lf 14966972559)) (node (lf 8255299691) (lf 7305703363693911605260) (lf 8255299691) (lf 8255299691))) (node (node (lf 10268893331) (lf 3359091) (lf 10268893331) (lf 10268893331)) (node (lf 1564857) (lf 1117002666804314140) (lf 1564857) (lf 1564857)) (node (lf 15101255833) (lf 129754385449040) (lf 15101255833) (lf 15101255833)) (node (lf 16980582645) (lf 720657309608706068) (lf 16980582645) (lf 16980582645))) (node (node (lf 88521357582479) (lf 810734803673841694) (lf 88521357582479) (lf 88521357582479)) (node (lf 12953575599) (lf 9297996775047603634216) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 108862389141536) (lf 69825364451415) (lf 69825364451415)) (node (lf 16980549853) (lf 9445732852826087604256) (lf 16980549853) (lf 16980549853))) (node (node (lf 99517145063557) (lf 900825487919087680) (lf 99517145063557) (lf 99517145063557)) (node (lf 98531217785703672605851654) (lf 17046683692) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 134705812644037) (lf 127558247841886) (lf 134705812644037) (lf 134705812644037)) (node (lf 3293453) (lf 1153030364848586822) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3277083) (lf 1138821) (lf 1138821)) (node (lf 11745419399) (lf 1144024265844047944) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325892) (lf 123157785346106) (lf 127556839325892) (lf 127556839325892)) (node (lf 131407277777095) (lf 6493920523659648335884) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 2214715405) (lf 3260753) (lf 2214715405) (lf 2214715405)) (node (lf 1071961176664227982) (lf 1008898681950502940) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995510293) (lf 11006271524) (lf 51132995510293) (lf 51132995510293)) (node (lf 130307833233612) (lf 1044912086343876620) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 10805780631) (lf 3359103) (lf 10805780631) (lf 10805780631)) (node (lf 8120639513) (lf 15435874332) (lf 8120639513) (lf 8120639513)) (node (lf 1794139) (lf 87970459942926) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259417144) (lf 999880487445594132) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 2214846493) (lf 1116999921246863400) (lf 2214846493) (lf 2214846493)) (node (lf 12953575601) (lf 900822184887795756) (lf 12953575601) (lf 12953575601)) (node (lf 70925010329681) (lf 13153894442) (lf 70925010329681) (lf 70925010329681)) (node (lf 2105473) (lf 8707854084876131860516) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160357) (lf 1026943869671735392) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695883) (lf 116561655005256) (lf 1695883) (lf 1695883)) (node (lf 57731273269289) (lf 8559982881516640485388) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 10403111059) (lf 3293533) (lf 10403111059) (lf 10403111059)) (node (lf 12886352046) (lf 360476) (lf 12886352046) (lf 12886352046)) (node (lf 16443416725) (lf 14765416540) (lf 16443416725) (lf 16443416725)) (node (lf 1076488969238724782) (lf 8117234003248553295886) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 837756402512576650) (lf 954870333587488792) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11585104751532957909034) (lf 963857187447603230) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1810525) (lf 9932455956) (lf 1810525) (lf 1810525)) (node (lf 16980598971) (lf 792718202181648410) (lf 16980598971) (lf 16980598971))) (node (node (lf 123708011454617) (lf 548908) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 1035937872303685676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345474209) (lf 130853695766576) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002305) (lf 129749620490282) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 4765048839) (lf 3359035) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131685) (lf 16644137080) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 138552693194836) (lf 7449747535) (lf 7449747535)) (node (lf 1117020816129425608) (lf 738667310071709708) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 99516071190661) (lf 3244397) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973625493) (lf 1116994970222805020) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038151) (lf 98417296883748) (lf 14967038151) (lf 14967038151)) (node (lf 1126034062429536434) (lf 9445624756539425865742) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 18144022454287) (lf 107214463729692) (lf 18144022454287) (lf 18144022454287)) (node (lf 1564735) (lf 9298275992726942973982) (lf 1564735) (lf 1564735)) (node (lf 139103322218709) (lf 108861986488346) (lf 139103322218709) (lf 139103322218709)) (node (lf 17249050875) (lf 87966299275296) (lf 17249050875) (lf 17249050875))) (node (node (lf 55528357437477) (lf 1008905281906409524) (lf 55528357437477) (lf 55528357437477)) (node (lf 125908377215173) (lf 1144031961552699436) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731139018789) (lf 140750776959046) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293443) (lf 990899676335702084) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9463480452) (lf 3293509) (lf 9463480452) (lf 9463480452)) (node (lf 61026049810471) (lf 756691601501437980) (lf 61026049810471) (lf 61026049810471)) (node (lf 6510223433) (lf 139653278580836) (lf 6510223433) (lf 6510223433)) (node (lf 16846266603) (lf 8560081960708442816524) (lf 16846266603) (lf 16846266603))) (node (node (lf 10671546515) (lf 3252619) (lf 10671546515) (lf 10671546515)) (node (lf 1466535) (lf 1026937269984591900) (lf 1466535) (lf 1466535)) (node (lf 15101239497) (lf 84671790792716) (lf 15101239497) (lf 15101239497)) (node (lf 16980549861) (lf 9445453623052120358932) (lf 16980549861) (lf 16980549861))) (node (node (lf 122608365609119) (lf 963857191004717086) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 8265096200508301541416) (lf 12819325087) (lf 12819325087)) (node (lf 105785658228184424664121374) (lf 127554087092256) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023726687) (lf 990882084149346340) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 810740302977712260) (lf 1008913531800387648) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 127008023044231) (lf 9297996778346138517550) (lf 127008023044231) (lf 127008023044231)) (node (lf 134706081079461) (lf 129757942218856) (lf 134706081079461) (lf 134706081079461)) (node (lf 3244303) (lf 1071977664975962192) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 286725) (lf 3227925) (lf 8781650099156684619868) (lf 286725)) (node (lf 1026919682362613892) (lf 1135012668542779456) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 8486466157489704943750) (lf 9298122879135705120814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8707908163813707907236) (lf 140753461313646) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1171471) (lf 3293511) (lf 1171471) (lf 1171471)) (node (lf 97318524477583) (lf 10603446300) (lf 97318524477583) (lf 97318524477583)) (node (lf 6107619411) (lf 139654620758136) (lf 6107619411) (lf 6107619411)) (node (lf 68726792478821) (lf 8117450174931155845132) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 855785096216887446) (lf 1008923970718318620) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16711852185) (lf 107761535320076) (lf 16711852185) (lf 16711852185)) (node (lf 16443416757) (lf 8560027921910960783380) (lf 16443416757) (lf 16443416757))) (node (node (lf 122608365592731) (lf 1144001176099864606) (lf 122608365592731) (lf 122608365592731)) (node (lf 9371810785588751483038) (lf 9150548923247225389096) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 140202699579551) (lf 96768029491236) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304358985919) (lf 8191147092427720228900) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 1204359) (lf 3490079) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 1026937272601968724) (lf 57727649128485) (lf 57727649128485)) (node (lf 876611) (lf 138550948364346) (lf 876611) (lf 876611)) (node (lf 1071984270166999238) (lf 8559955859918876213260) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 5436219407) (lf 3490133) (lf 5436219407) (lf 5436219407)) (node (lf 3288719401) (lf 1134999473395925020) (lf 3288719401) (lf 3288719401)) (node (lf 14832804051) (lf 974890) (lf 14832804051) (lf 14832804051)) (node (lf 69826438291503) (lf 8560280119092047478796) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 828750302635278484) (lf 3277185) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 12953526441) (lf 17046683676) (lf 12953526441) (lf 12953526441)) (node (lf 104576584825608357357961242) (lf 108861181181966) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 17249018041) (lf 8191345242015231868948) (lf 17249018041) (lf 17249018041))) (node (node (lf 4362346527) (lf 105557613084716) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 1116994970222805036) (lf 141300197744801) (lf 141300197744801)) (node (lf 70925010313249) (lf 15570108458) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023808577) (lf 999895880608120874) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 4630814725) (lf 3309873) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962468516) (lf 1117015865977405536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1925259) (lf 9298167929425630068808) (lf 1925259) (lf 1925259)) (node (lf 13282196222757368004680) (lf 7305631306099873546252) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 29139004465171) (lf 3293535) (lf 29139004465171) (lf 29139004465171)) (node (lf 1482931) (lf 900815587817930780) (lf 1482931) (lf 1482931)) (node (lf 9003002017000365523092) (lf 806225706555179020) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007699) (lf 882783596853936142) (lf 1007699) (lf 1007699))) (node (node (lf 18143888236565) (lf 10201686040) (lf 18143888236565) (lf 18143888236565)) (node (lf 1126004372998078618) (lf 9297942726354516951070) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 68725718605853) (lf 120956211920916) (lf 68725718605853) (lf 68725718605853)) (node (lf 2072701) (lf 990876586591518746) (lf 2072701) (lf 2072701))) (node (node (lf 1008911880453079192) (lf 900815592314437678) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1614019) (lf 963886874261880876) (lf 1614019) (lf 1614019)) (node (lf 15504023779) (lf 122058944790596) (lf 15504023779) (lf 15504023779)) (node (lf 141304224555201) (lf 882802289357127728) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 13356032135) (lf 13356032135)) (node (lf 59926403964941) (lf 17046790270) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 139652339056726) (lf 7449862223) (lf 7449862223)) (node (lf 1117020815994978472) (lf 76971182997516) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 7822230218758660702340) (lf 3211631) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002839869819446395028) (lf 1144019866924613660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 999917328870719638) (lf 130853897093162) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121131061) (lf 7231817312605183361044) (lf 8121131061) (lf 8121131061))) (node (node (lf 52228882915343) (lf 123158389325852) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 963862685005742120) (lf 4228341807) (lf 4228341807)) (node (lf 1135028616763703500) (lf 129752707727386) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 141304224719069) (lf 990879885126402080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 88255274378863047984037892) (lf 1144013270727770164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1144037459110920236) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474425509) (lf 15972810832) (lf 128108474425509) (lf 128108474425509)) (node (lf 3514795) (lf 1153029265336959044) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 286727) (lf 3408153) (lf 286727) (lf 286727)) (node (lf 6912598055) (lf 963880280748900424) (lf 6912598055) (lf 6912598055)) (node (lf 57729796874311) (lf 109963242962996) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892455) (lf 7305550241306580729868) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723245044522893318) (lf 3244363) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 131403519221903) (lf 92361929850908) (lf 131403519221903) (lf 131403519221903)) (node (lf 14698602707) (lf 9396215820) (lf 14698602707) (lf 14698602707)) (node (lf 1639378441399517228) (lf 891789697402585100) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1261025489527685140) (lf 3219847) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3825639449) (lf 1026943867054456860) (lf 3825639449) (lf 3825639449)) (node (lf 16711753881) (lf 122055186694156) (lf 16711753881) (lf 16711753881)) (node (lf 974935) (lf 8117360107336654782484) (lf 974935) (lf 974935))) (node (node (lf 8191075032088930599054) (lf 878307491728326696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 70922862469153) (lf 125355600674856) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371954918371161129118) (lf 120957285662756) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204578824415) (lf 8560172045895129923620) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 1335435) (lf 3309861) (lf 1335435) (lf 1335435)) (node (lf 10920940896786848227366) (lf 1144030862913814612) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1679555) (lf 109964048269376) (lf 1679555) (lf 1679555)) (node (lf 1071983720075411622) (lf 693631311247785996) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 5436219425) (lf 3490135) (lf 5436219425) (lf 5436219425)) (node (lf 4362477613) (lf 102258474057756) (lf 4362477613) (lf 4362477613)) (node (lf 121510330785941) (lf 13154803780) (lf 121510330785941) (lf 121510330785941)) (node (lf 13503584176538181550126) (lf 8781650055176219508748) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 50031738707987) (lf 756688309610414104) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622825) (lf 756691601769955358) (lf 16711622825) (lf 16711622825)) (node (lf 14832853147) (lf 127552879132686) (lf 14832853147) (lf 14832853147)) (node (lf 8523849851) (lf 7305631313796454940698) (lf 8523849851) (lf 8523849851))) (node (node (lf 6509830173) (lf 116561319460908) (lf 6509830173) (lf 6509830173)) (node (lf 12953460897) (lf 1116998268757737516) (lf 12953460897) (lf 12953460897)) (node (lf 15101321437) (lf 107763951239216) (lf 15101321437) (lf 15101321437)) (node (lf 70926889394241) (lf 107757508788266) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 11074183301) (lf 3506485) (lf 11074183301) (lf 11074183301)) (node (lf 32438747504683) (lf 15301959780) (lf 32438747504683) (lf 32438747504683)) (node (lf 13758931085) (lf 138551887888456) (lf 13758931085) (lf 13758931085)) (node (lf 128108608659657) (lf 8560009903114404757516) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 46732801187861) (lf 3490145) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1116988373152940060) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672326) (lf 98415686582284) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2007219) (lf 8560081961807954444302) (lf 2007219) (lf 2007219))) (node (node (lf 51129237069845) (lf 86870746972188) (lf 51129237069845) (lf 51129237069845)) (node (lf 16980123829) (lf 116558836432926) (lf 16980123829) (lf 16980123829)) (node (lf 68725718556701) (lf 130851816718356) (lf 68725718556701) (lf 68725718556701)) (node (lf 70926889558125) (lf 1153006175592775706) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 2886000675) (lf 13087653934) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 1117009263874179116) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 140750642741316) (lf 15504007331) (lf 15504007331)) (node (lf 1157564759124213952) (lf 999895880608383024) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 352267) (lf 3440961) (lf 352267) (lf 352267)) (node (lf 59926403915789) (lf 1144052853146370172) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 126458870415456) (lf 16040714439) (lf 16040714439)) (node (lf 8255283307) (lf 1062926485121482764) (lf 8255283307) (lf 8255283307))) (node (node (lf 2080579607) (lf 3309935) (lf 2080579607) (lf 2080579607)) (node (lf 516135) (lf 1026930672914726940) (lf 516135) (lf 516135)) (node (lf 14430150809) (lf 1071965574978715718) (lf 14430150809) (lf 14430150809)) (node (lf 7852564565) (lf 6051252713483388846100) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615247) (lf 1597468) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341871) (lf 8264979106917989695528) (lf 8523341871) (lf 8523341871)) (node (lf 69825498701911) (lf 10737762336) (lf 69825498701911) (lf 69825498701911)) (node (lf 17249050845) (lf 8191345248612301635616) (lf 17249050845) (lf 17249050845))) (node (node (lf 99517145063587) (lf 1008913531397734458) (lf 99517145063587) (lf 99517145063587)) (node (lf 56630687899719) (lf 15435874348) (lf 56630687899719) (lf 56630687899719)) (node (lf 134706081112293) (lf 129757136912476) (lf 134706081112293) (lf 134706081112293)) (node (lf 3195149) (lf 999907975236288582) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 548899) (lf 3162395) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 13422911560) (lf 15503532199) (lf 15503532199)) (node (lf 128106595147973) (lf 8265096210403906191418) (lf 128106595147973) (lf 128106595147973)) (node (lf 131407277777123) (lf 5903624713299868942348) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 927837190347636870) (lf 3178833) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 1071961176731410598) (lf 900812289282998300) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1744981) (lf 12013699092) (lf 1744981) (lf 1744981)) (node (lf 139104127590605) (lf 9445624755439914237964) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1261038684137005076) (lf 3441021) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 8120705081) (lf 1135030259721961500) (lf 8120705081) (lf 8120705081)) (node (lf 1117010369560772760) (lf 140746884644876) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 113643749955258445950943288) (lf 8707745989688981749780) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 8191210140077751713934) (lf 1008898684836642856) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705503264) (lf 139649252048936) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 53332690051153) (lf 130852890460196) (lf 53332690051153) (lf 53332690051153)) (node (lf 1153061709118423230) (lf 1062939679261327396) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1597603) (lf 3162411) (lf 1597603) (lf 1597603)) (node (lf 128104984289447) (lf 14362894422) (lf 128104984289447) (lf 128104984289447)) (node (lf 1695939) (lf 138551351017536) (lf 1695939) (lf 1695939)) (node (lf 57731273498665) (lf 693631313797922828) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10134659219) (lf 3195229) (lf 10134659219) (lf 10134659219)) (node (lf 105564995961000) (lf 123151745122332) (lf 105564995961000) (lf 105564995961000)) (node (lf 14832803989) (lf 655411) (lf 14832803989) (lf 14832803989)) (node (lf 140203773255855) (lf 9445795892225754628108) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 85232590957988797898440714) (lf 878300893584719896) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 34638576050203) (lf 9297915704756752678942) (lf 34638576050203) (lf 34638576050203)) (node (lf 14698569883) (lf 84672327663636) (lf 14698569883) (lf 14698569883)) (node (lf 17114833147) (lf 738675006653104154) (lf 17114833147) (lf 17114833147))) (node (node (lf 6510092321) (lf 123158389325868) (lf 6510092321) (lf 6510092321)) (node (lf 141300197695665) (lf 963880277192015916) (lf 141300197695665) (lf 141300197695665)) (node (lf 141302345490593) (lf 122057602613296) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680481138641207360) (lf 120952453726250) (lf 14167680481138641207360) (lf 14167680481138641207360)))) (node (node (node (lf 1105927) (lf 3424567) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 15436177510) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1062970472097415308) (lf 9298185950421209350228) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 136904835899593) (lf 738667307521572876) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 83418980840616371454885892) (lf 3309929) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 93091568007182266614972436) (lf 954865381221548060) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14967038163) (lf 990890334245060628) (lf 14967038163) (lf 14967038163)) (node (lf 1859795) (lf 8707745986390446866446) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 4496654364) (lf 51129505521677) (lf 51129505521677)) (node (lf 16913006778) (lf 9298194927933650157598) (lf 16913006778) (lf 16913006778)) (node (lf 12839492372788973043740) (lf 10335109146) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 14020102025499227619420) (lf 738678302637850656) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1351717) (lf 954862086377865268) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 14362001452) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 59930162520133) (lf 127556637229126) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195139) (lf 8707854091473201627184) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1155085) (lf 3195205) (lf 1155085) (lf 1155085)) (node (lf 61026184060971) (lf 1026904284635430936) (lf 61026184060971) (lf 61026184060971)) (node (lf 16040714383) (lf 9298276029010826690656) (lf 16040714383) (lf 16040714383)) (node (lf 7449960491) (lf 792710505600253964) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671562903) (lf 3391859) (lf 10671562903) (lf 10671562903)) (node (lf 1515687) (lf 1135017065582231580) (lf 1515687) (lf 1515687)) (node (lf 16711868617) (lf 130853897093200) (lf 16711868617) (lf 16711868617)) (node (lf 16712114405) (lf 8117288049742616723476) (lf 16712114405) (lf 16712114405))) (node (node (lf 122606352326807) (lf 864777999202385950) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575583) (lf 105564391079976) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418591) (lf 10738073632) (lf 69825364418591) (lf 69825364418591)) (node (lf 16980484317) (lf 792723697592254500) (lf 16980484317) (lf 16980484317))) (node (node (lf 125906229469349) (lf 954868683447631936) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 1135043453861691436) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 134705812644005) (lf 129757271130206) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326221) (lf 8781650087062056714310) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3293467) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 1144024269602144328) (lf 15503581351) (lf 15503581351)) (node (lf 647235) (lf 9298185936127558189114) (lf 647235) (lf 647235)) (node (lf 131407277777063) (lf 7231790286609372577804) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288457229) (lf 3293521) (lf 3288457229) (lf 3288457229)) (node (lf 1450033) (lf 1026913080728420380) (lf 1450033) (lf 1450033)) (node (lf 64327672045589) (lf 12013830180) (lf 64327672045589) (lf 64327672045589)) (node (lf 138554371817676) (lf 1062926485121794060) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 101715631349909) (lf 3383707) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953526453) (lf 1117019159478976540) (lf 12953526453) (lf 12953526453)) (node (lf 6376104027) (lf 90169483231246) (lf 6376104027) (lf 6376104027)) (node (lf 17249018101) (lf 1044916484390387732) (lf 17249018101) (lf 17249018101))) (node (node (lf 35736342749213) (lf 1144006673658003496) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575585) (lf 954865381221548076) (lf 12953575585) (lf 12953575585)) (node (lf 53332689952801) (lf 13288128554) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023841401) (lf 8781695104366632828964) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 2483134469) (lf 2483134469)) (node (lf 128105521225897) (lf 15033171979) (lf 128105521225897) (lf 128105521225897)) (node (lf 1794243) (lf 9298113886230101524552) (lf 1794243) (lf 1794243)) (node (lf 66527500738633) (lf 9445426597056309575692) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14161207443) (lf 3342685) (lf 14161207443) (lf 14161207443)) (node (lf 105564995961000) (lf 136347495268380) (lf 105564995961000) (lf 105564995961000)) (node (lf 134705007206597) (lf 14899634270) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712696787118) (lf 7231844330904412749838) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 981871590588432522) (lf 963853892469833752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11585104751532957909018) (lf 1008893184392396830) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 68725987057755) (lf 96766955749396) (lf 68725987057755) (lf 68725987057755)) (node (lf 17114816747) (lf 8191147086930162090010) (lf 17114816747) (lf 17114816747))) (node (node (lf 105563922088088) (lf 1597484) (lf 105563922088088) (lf 105563922088088)) (node (lf 565315) (lf 13422362668) (lf 565315) (lf 565315)) (node (lf 17248821409) (lf 140749300564016) (lf 17248821409) (lf 17248821409)) (node (lf 141304358969537) (lf 130849266335786) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 10134610055) (lf 10134610055)) (node (lf 26941055131661) (lf 16644595832) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465167) (lf 139652204838996) (lf 5436465167) (lf 5436465167)) (node (lf 1117020816129425576) (lf 8117306059743079727116) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 117110136316053) (lf 3260781) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 1135009369000722460) (lf 134702591025317) (lf 134702591025317)) (node (lf 14967038103) (lf 98417297195044) (lf 14967038103) (lf 14967038103)) (node (lf 2007157) (lf 1044913185855504398) (lf 2007157) (lf 2007157))) (node (node (lf 52229017165851) (lf 107214866432028) (lf 52229017165851) (lf 52229017165851)) (node (lf 4362592315) (lf 9372080983420424912926) (lf 4362592315) (lf 4362592315)) (node (lf 9298167940976811344076) (lf 10335420442) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 139105067180253) (lf 1062937480237760544) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 29139809902597) (lf 1026919680415924276) (lf 29139809902597) (lf 29139809902597)) (node (lf 125908377247941) (lf 1026943867054456876) (lf 125908377247941) (lf 125908377247941)) (node (lf 64328745918533) (lf 14764703824) (lf 64328745918533) (lf 64328745918533)) (node (lf 3318163) (lf 999906875724660804) (lf 3318163) (lf 3318163)))) (node (node (node (lf 112159649513604) (lf 3342661) (lf 112159649513604) (lf 112159649513604)) (node (lf 61027123585067) (lf 86864371630108) (lf 61027123585067) (lf 61027123585067)) (node (lf 1513262256791076936) (lf 136354877866086) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16040943843) (lf 8707655913298387664908) (lf 16040943843) (lf 16040943843))) (node (node (lf 14429642899) (lf 3375481) (lf 14429642899) (lf 14429642899)) (node (lf 1466519) (lf 1035944469373550620) (lf 1466519) (lf 1466519)) (node (lf 16711950549) (lf 87970325725196) (lf 16711950549) (lf 16711950549)) (node (lf 16980549845) (lf 738671705568083988) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421577519247) (lf 1008893187278503966) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325179) (lf 116559507521576) (lf 17114325179) (lf 17114325179)) (node (lf 105785658228184424395685918) (lf 129753110380576) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023726655) (lf 1062939679261016100) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 1026919682362613922) (lf 1026926277485690944) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489772093634) (lf 109962840309806) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 130307497435301) (lf 130857453863016) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260687) (lf 1153042459476590672) (lf 3260687) (lf 3260687)))))))
set_option maxRecDepth 524288 in
private def p40506 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d40398031005a0074073851307c624d44ee8a231282284406680ef1a963504513897e926b1cac1988513064a0cac17c82f500ea01cc4ea893913a624d43d480ef13ce42744ba4939803a10d401883e3005a1cac192833101ce0cac17c82f500ea01cc4f289f7127227d406680ef1f3625da513ca27032d279600e843500620f8c016872b064a0cc407382f905ea01d403987a921aa03bc4f2897b213a28ba469c91f11a5279603a807301de03344f28a1d130e3e6e0cb8d4b1a82289e26e90d093cb1cdc3cb858713012756016801d01ce111421a807500e642642af80ef13aa277c0668f9b140e26143d481970b0e29ba4efca2d0f5e27da4eac9e50f5e274a4a5c9990c26111421a86f70dea1be437d894b13ae276c4ef89e509ee13cc4ea89dd0abe190c2a48dec929700bc37d801d0dee080c37c86f51332184c2228435005a28d427b84f309f6157c07390ad129628365138a0d21bf07843218d929297252c0f0894514a603347cdc5491a8d252e86e8945129624ec2a486431f3543760668d3aa1b3436486dc4ed1469436686d90d91451436e19289e0a1b328d41958a0109e6435406686f30612290416181b50222435e40a82d50fce213a86ac331128d434e6a58d4121a310346a148ab9156408a867c391219b2044482886ea1971bd439550c99b86431e6e8840d1bc543161bc8737218741743cb50c182ae3b8a85fcd810156345285ec6d5060d0c6618c822f022a20d44798812a1771cdc36e505d888a10f403a8073006200bc012801d0b1641740dc818ca1731c1417350b7a156068467f90b581423472859c1671aa542c61d78832a15f0e0c3cb87990daa0a2418350ad886a007401883e5144628f44ee8a1107a207846c450ab80e601c46bb8d29013a342a854cdb31b62102c6d750a79dc6055c70a50a5a146385c0a58e22a14705440a48ef68fcb01d40388d371a72052467d46138c261f9415d50a18fce205284fcd8d0816362284ec587032d426e16487430db93eae17d86dc85371c342e2829a85cf0b1c17346138fca266430989cd0d4a0a9c7d550999282252c3d789389f5701cc6918d9b050236f2731d0971f5609bc731509784c6099473f509586ce093c7c4c731067b0b1419e4e599f1239641338f76906701cc0388833212e02b484a509780e601c46919083814234123f2d0830d4a1f943095095814e33e276bc3ef1b81184e4cc8a5d0c26285c21e843500e601c40188025003a20cc23e8a4109fe13cc1f18401210e02840568d22906701cc0388d290ca7342c04f8db28c2718c428486530cae143c27b8a4114ae293c4a38a350e1a083418c80f10366184c08a88d3123e20323f2d08314ba266414f86a50c621f9450b86530cae143c52b8a4f128e1c3410683190c2608bc469891f10651f9614f8631087a00942048ed70c9a295c20187e49daf1024330861d1dad424e3d48a009daf10d4204801d00620f9422389bb0d3a3b5a847c2670ce21a3a841c445087a10d40398031003a420c2049093043e0a741ba8383070229745008a671302193484783e5149e290427f84f3145228d42c983d10aee371a841c447086a00bc00e899914ba285c32b8a4f1376080434e81dd2105424e0398299053e18c421e80250812100c52e87e514ad424648f88a8a11f1ebc3d48a6114ce0e0c845c7370f291f964cc820d081210d403980710062007484783e31452421c84583ef146a13cc27d8a41128e0c640d9822f106a1f944098117019625aa847c4ed09fe28d452083ef08fa3742846c2651a053b5e0398071210e422c76b8da104ce379276bc07300e202842058ed6a1173744844c0a11a4d42160389087210a420a843cd0b1a0e102c684508584de098c6d4508380e234046c282671b290a6e1f7861485330a64180829aa10316ec83fc121039141ee83d80d2a0fb0744111507b90f620264768808a0f314bc09f460d8436173c31446078c0e1b34306502f885601ec817888aa0ef0bd41808246a0eb30d464287a3190d41ce26085609daf3b5c70682671d8d41c63e0906f86f21e5a836c32d0491418e0389062a0d70edc1d28306a0d3137420048d790fa19243efc7df11ad0206038845500960202833c8dd10f323f443c44d58e1e1352832c45320c7012403f4285850a210e1788843120a215a201c3c908054186038804d089e020282fc327065a071a422c8f31089092e10b862c848b091417b824aa0bb03dc07a858b088a00e282dc073012d416610f90578b8e18a212ac06f04a941564868836a0a7176434650518aaa413e3f9904d91da22ea825c3bf0bc20f5a824c3bf0bc2011c1eb483d8fbe20f2823c67908914116464887ca087011c1df83d703d6410643e882f919220ba81fc5310db940f633c869c9073243c41c502ba05620e281dc67704ee095281cc047044e17740f350378a861a42455c6c9115640d648a88f69103243444050338ce21a32818c837205f24343f65021870a1cdc81047f9921a1fe2816c90d102d40ae48787faa053238446487f4a04f079c3f8882d91fa20b2812c5db0d19233e46888cea047120c26850218b061eec3cb501f88e61b0280ec217060d406e23b809aa03307c40fc8038a02f1ad480ac21f0c5d404e31a8c4ca023085c314500f89ce03ec28d500d847e08dc18346138b8a184a38ac7090e29) (ReplayFast.packedGroup 6 0x10d4018850b07c613d421e8025080201c43f38e2d1c76382471a8e371c66058c407c40b12f11f9e3f2807502a6354a3f2c5bb00ea01c43628d0d029e33f2362c159029a3582152c0c500ea01c4425807500e2203a142c07500e21f9469b8cfb0b7605446a340ed850a03b453341ab9256044a076c11101da06863cf8a6081db03b44a34193833a3862076c953005a0074076834f01c103b60d5895302220c7415286c500ea01cc1a781a1022603b407787e50326253a0d0c1ab12a6044418e82a50d8a01d403980710342063c1bb85af031a03b449781150fce203e0a9814702aa38e23f3c95b12aa03344b08a1083430c743f3894f01de068408a47e7819225d4077819b02291b160cc81bb022e0454077834f129e03244ba42a582220c744a981ab0e12203c40a87e30fce229448486c50dca1c6c8588497005a0074071834f0dca266415289e1131614f406684f10946120c51a42a5892e0a94509896a8d8b254c4c286c5005a00740718963069e275c06487e48d8b26144cc8111050a06ac53384e909fa1b1251ec6450e351b1640a87e7121220343f588a9063a1c2403a8073131628d438d80f10d8a13442b5857713bb063c4c04985933206ac4a981bb050a044451488150fce242440687eb11520c7438484fd09d227744c5871b0d8a299c51a89851301262e3228a16930b15dc268495394020a1408887a714cd24be497802d003a0d3c4a9898b01c2284a142c1110356261414285b50b0638ba152c9d7147a256a142c73720e21e5c3c9835d06fe0e141c186a5130226644a380ef063a1c2403a82b9140227c44e689bb058a082c152824f050a3ce40b38fa69c3301d40398ebb1df2059c7714a27923e23fa4c2c1ab1c3226142dd8a271c5f38bc4c04ee58fc6217c19e4e2f928e01cc03890b69c33044452bca610f5a28020f0c31b0e120782529c1df045d20d64798834930b26ec1bc8a21128e06ac22384350d3e27c44c281bb12d601d40388981025601e467e4985944e26144c081a11af21d446bf498580e226140d08d6f19fe099c6bf4a3d819624d2513c07500e6160c0c74a2180ea0b243a183469437093c03c8e431cd2052c71749618c8a258c27e89609427032449a49dd81e203bc4be49a5863e080a0d5c9bb0356269452049b390de240e4828902934b25a408849a3870a135c2c541ab822227fc0d5802f003a0d3c0fe8999003a00b407089e112d6076c4d180c9128d268e03a80711e0a3b940a88e188357111421a81ab0ac1265e3d28a66928b0234142492ba14224220d5c111096e12cc0d589ff0eee0724017801d069e07f44dd8111133224ac499ca1113c124ae31886410c0e293a0f0c22f0e36077e41a88f3120d06ae24b8071005e00744ff877703be24bc4cb89530f6206ac4c6834f131626240fe80c91dde385c1318ef083bf25144d289b30e8e00bc00e8955126624ac4d181fd035603247778ef11de63bec0ef81e10ce21a3c83383d8934b0d3c4d287b1136525164a2834f148225a63d88a00928b00bc00e81fd128a277450886310c82181c51e494593c2076c50886310c82181c4b48945035603247774a1186361c2416186e703b6283638d82d3140f252c48049ff94c21eac52049e7815642d24f2c4b701d1064e1bb818c831f063c181819293bf3cd4796840d1e5d212e42581591273053c716493580ea01c449c893493b735f4697809d1a2125063f48870926b01d40388934927702846a24939a14a429a49ad0a51dd5212e03a80711c963bdc0a68f3290233d4c75381491ee11b7e86681148c272414408411194ba184c08881b513c10cc637b89d505ee1caa0dac6fb064a1caa088c93509922664309843d086a00c4017802d004a007416783310e561bdc37c83e904060444286850901ce100450681b5128a24e450941b583c206d486e893a8223184c198872b0df228a43098999126a0cc439586df0dee1bd437c802f059e0074101884b022210d401883e90d96293c21a84450abe13240f081b51282143c50d87a1143a0de4861494183c20c34167802d003a039c4a382c30e1e03c406682d71e0a21242cc87eb13c9212e21a84450abe00c400e83e9061a0b3c161870f005a288c51e8a49090607840da8a110a1e039c4a080cd05ae3c147838f0110921d2c2ea88f4822300c421a801d07d20c341618111144628f40f082d310961f8c40781b51422143c84c80f1019a044a088c9e7006210d400e83e9061a1ebc4ef8a5303c2044484c850f143606d632183d11f1d044616180f1019a06d416b89db022127ee48a880e93cf10d4222855f006200741f482cf005a27dc4fd89ff140e07842a48f8d07a227d428780e72132033478248f58fd623d436449e59152408a4bbd09110190cc649a89770a060cc44cc8947061a28a407882c30de6033486b811293b7252c40749d385ee0bd43ca86d10c5125de49a84c91332184c21e8031004a100450b8977087a0094018840105ee274a4eac5c70c55274e167802f003a295c31585c70406437c52749778c7a0fbc6eb486d90da252e48a884a927f1d0c3cb48538fd6214c17849358c2610f421a8031005a009400e894b0e560cc4192893509fe13cc28480e707c628844ed893f0802283c49cc0cd21a524d649a84f7146924d6309894b0e56436486d872b064a0cc417c82f5086a)) (q (ReplayFast.packedGroup 6 0x211e4648846932305ec2c54085805a007c22a8084931b014422584c107c5262e0ba8179060d262601e807b20521a324c2c8c911c1164602983e68b1b164421c858c930310ec221858a927f0dfc49f497b8b7615924bcc2f905ea065a4bac5b10ac9225644a842a92e721c444c496b8fee21a44504969921e236a4aac445087a41741bc8588867f0b14095833e923f0b1419f491d923e2472436c86d0725251e2918167026521de18183bc90e3243c43b485d826640b43f6480f8fee21a443f47eb9182243444b47e790e221cc48d47e5819a0682152c91f10b90a161c08294833f07dc1a841939a0e0284692411182a23b9a076c2170c5500be01780ed12aa28040c984ff14ba1e9c5338501128e255450090211302068c3f389f10dfe157439b877909fa285c223843512d604ac08882a50b6a1e5c3f282f5019227844b4885082231bfc2ae87370ef213a421e8025006213f42008501088e10d403a802d003a12ac25d80e1058e1b7434e85e30b8e277c2da8110832703b40178955140210d403a8073006200b400e8a29050a14f42dd85af031e25ac4c0819f03260314071850d0a1613d452e83e3142e1fac51a419380ea01cc0c78981145210f421a80710062009400e81930196033c4a389e1065a142c27a885107c6100450b81f7101e293c0a683d11e5925a60fb869c850b00bc4aa8a01088e111421e843500ea00c40168025003a25ac14282a501c603a4286850b09ea0b1c3808a5d07c6100450b84950f4e299c39b87e720421de436e89f113021a742f1812b033e277a142c96b12c20a1401747e580ea01cc0388ee91d72028470a42858fca0a124b0c02d003a256e09080e292ab2554514896b00ea01cc016801d06960d3c4f889bb01d22784067895b054a16bc0c781931301256e03a80710376260403c812b1c2925564b5802d003a14042ae89548de30dd43784955869e42c407082a4928b164c2e049339de6387c0a48ee69257178c36e48158d3a1de20f1c32f2195044639b8447087a24ca017c1e30222009421e80ed03c624ac19786f50e56196c32a84030062111c01782430ba201cc4a286bd0706084c14a823b086a111c34e801d00620f944dd9085142d078e076832703c61bf41218a5d12d6205437e834f064e111c21e8073006200b4012801d0e6e0de43cb908b0de21af410b86510b8e275483484dd082a4314301824901c21ddc1d782a48de3084c15a82948487196439541e3869e03b4038802f003a081412186311482278452789bb12d60b0c37881e3129e297432d8a1700f211f472e47e98fd20ef2121c01d069e00bc102834b064e255412183af056a00740178205148227844f88a4f137625ac4e681e3049e06bc7ab4955888e10f41808213042e1af48458815219629724a9c4a70db9253e38483111419251639b87951f561cdc222843d0fc6268c3ca493584260a72499c7970fc624be1c186bc925729044b48a5c8fd30c0412041119482424c53340ed822203b44b4892a81db03b408887e913320d3c49989ba91531c2437290230e36067651388a881db044449587b10f4a1fa40ce80ed14022664533898b09f24312495c19d1481214638082e6909733041834815932e29023f4c19d13fe0442152c2a512691f9e1bf8a2085ab1fa442841a185860b520cec96b0fce03b40ce8121050906763f380ed09ea142c2808111005a00740d0892b125e03a44a7895303391f8e39b8792833b007421a803107c610f4012840100e601c42e0853d033a1f8c50790ab216a203a3f1c01d086a00c41f1870901e61f8c39b87970f260d741bf83830d4a212c3f5899113d627d440a89c690971c244c989f713da272440ac31b05620b1410589448fd703cc384807500e61b9424184a311461fac45484d3102a212c796840b1e611f8e079870912c21b9424184a3114622943f587e3115224048118577133e287418d8a3c92a7007421a803107c610f4012840100e215ac1a6895b033a254c4c889551311254e00e843500620f8c03a807112a627ac4d5812b00f238b24a9c07112a6203c03c89ac92b710f40128031080201c44fc8a0f1362067c4aac079101d253e07681110a02142c27a801d086a00c41f1894f12b626042c1896112aa27e43d38a3892c328bc3d389f692b725cc4c685830f4e267a4aac56b087a009401884011302160c4a98a1d0f4e27d24a9c31b09061b94384807500e2191438d88ff12021fac3f188a9114a133c252840b210e357c0a48d76929f01d403989dc925f1c2403a8073125d24ae3f380ed09ea142c28081110e1201d4039892b125f24d429e85af031e24bc18d819312f625e437286450e36240448a897d09062294251492f80ea01cc49a85af031e064c4b9492b81da0684280801d005a0d3c07441a18fce03b42808445086a00b400e8567126a03a4514811114ae04440768935133213d4285892b03421b9418d870914de287451c854f0c8a120c38d84a312022454452492b822203b408d8123058e26642858379060e0ef4372829f0412262c0f047e781da1f9c4b5484b81e6059c81148159d82102c75f480f9c8e39142058e488fcf140400e84350062142c1f184f5087a0094200807500e601c43f282a50b5e063c3f38147029a382c7238e451c9a39240b3880e8fcf01d43f28073054a16bc0c78501003a) (q (ReplayFast.packedGroup 6 0x248e4338922a1c3056401e807aa1bf01441f450db8bda180436e490d8a6a243286cc49d07b1435e37b864d8c9a171c30250d592821b22869c7890f9d43464b4888b0a8e1a3a832c04f20c9433647786aaa18740b429090c30265248642a8920a18b125c2a950c3802a215a85bc521216302cc09b50ad8c220fd2855c3f50d56429e4778886a14b183c3bd86a8a14702e409f509d8896014426083e8a1330a3c82d5097a01a0afa834c177060d273623789cca077148c42e50238232047c183501388de1002760c5e70c2e1742717c28f148311dc04c41d983b21f52517c47100c6026a514c0b901c527ee295852d0bda1b724e9c67104ea095a4e4c5b10a5211cc2c749938c3a100a4c4c06310e5253e23880630129251e11d82c091af0efc46b492980d2262242ec03d10b9249e373894e922b11dc76049138e52274a487c4731451243623989c8920b11cc51748fd80da251a47dc25d212d23e60a690a291ef11b4834425980de096230ac70d0c290f561df83d484b701bc12d425780de095a479c06f20750f661df83d887a70efc1e943d7877e0f5a19dc2c50675133e38784ce89a31c3c26847838e1e408a38cc7090e311c76384871c8e2f1c2438b471b8e121c6a269c70f09a51c2e38587828f031c2c3c043f787820fda09cc06d027104c60368130826f01b409b413580da04d21f8c3c107e10fd61e083f491db18cc809413380da04ca169c2c305a50b5e16182d6811f01ac04743f387820fca03dc06900f5223e4478a4091a311d4717488f88b227ea439c46f1325219e439886690d324144474855920a21523f0c8690fc120fe434883e906321a4418482190d22082405c8691015200643488009117243c44547d7921e1f5a415c90f105522be46888ae914f2344453488991e62222472c91511ed235648a891290bf245442f48c9919224a2460c8ed124d1f6647e87d8916723f446a488591fa221242bc90d10ad1f5648687d4912724344724891921a2302364c8fb0d91223e47c86c88a4f22cc293442b912210aa446c88f0855222e446842a90b3224c2154857911610aa178c85905e1215642b82f08fb7215417840198fb600623ebc7d700311f863f080188fbb1f7400c47d98fb200623eac7d50031424e03f8431027d090e19782428b230f1c2c843318c9a0cc283cc07520f1050603a8140827b01d409e414380ea050a0a2c0750289101e1e4840687ff0f241ff409380e6024a80dc0732035026e039809a868f0b241a3413f80ea04fa24ac3cb0929020e038808280fb01c403e43e3878e0f8a061c2cd018510161e4840488030f2420045d1879a17421f0c3c707c10fa61e383e887cf0f1c1f343e5878e0f920eac2cb03a90256039809480ff01c403f505d878e417277cc4771df126361e3898c805f1e7401750858d5a15f4839c8eb118b23b4462485d80d20534059885d00f5088e3128222a0cb0c1c08f82dd01c14176029844b097e18041f450458b7627e281ac46f08913ba62968ee89fef0f2420a898c93f3112c4fc49eb80e627aa04bc0730b76420409084b7076a07044c58061050e025c7f9c42d087215827f7c28720f93eae039816f20f2071401380bd07460ed40498fa7850e0c1a477c8c911dd3e6e2f285f50db93e3e22583c709660fa27c6c0690ce2099c4c44f718efa1ab24c8c4750a5216c44c84f5388ee0a3c35e4f3984e61aaa798c3a3051a0afa797c07108a601fa796c66b0d593c1e1eb8f05a0ce1a32780c3c7089612cc02983e29df70bc4364903510a9081e11e830683ff081c01081fe9df301cc0308291012d3bc618f832901c13bbe0bf83069dd314ac36e4a4194821184231900290b70bc4439885a9dcf1c8c28d4819921e2062717c0730a6a061471747ef921e1fba771c3cb089127861e3805307c9108603a89e0883f0114210841f093a155c1ea88bb917623b443d4e2f9c5e04fa4f5c16f13d5299e3a08796906f299c41b4edb8ba6080a760c78b05261afa75fc6d10d0218ac3614ebb8b4e1552470c423083e238240bc81701a624344014eb982420702750c4890db927de2d789f69c9316cc53048f791ee1b22723c049017203a271dc0f70702063271ac029040138be0138094904f23444134e2d80e2419270cc0a91d41382e2a98e09916e226246dc8db121e226252ec44b14b92016487880494bb0f1c2af84bf095a2972403c8fd100d233648188cc94df205c533c90d10e9238682985d911c241141e948ad920a22b2530c7230f9125d6294897494bb112452bc6810cfe1b7204cc0730131293e16e8306948327ec7f984671fdd27ee22e845b1fed22964fd88a4947b3a3c04f8eda946b00d422449c98b6e2722517c7910b1d28a63c486be944f112c8394a21889228761e686dc942716642aa41ed859e07b2507c4c101c528361c182969403267c0e349ffa0aa23623fbc8690fed27e6259856093ef12dc2b048b7921e22da4fac07313be006c04a49f18a52163a4f6c07513d702e483c49e1817214d409f49df88a601cc03f49dd85fa1b6431449d38e4e274a4ebc433085a273630e86bc91af235c1eb481d91da207216fc2df040527263c4858e938f1d743b486dc93771c9c28c49b1824226b625d80e293571c8c3e949a3930a22f24cfc3a707720c1a4ccc2cd059600e24cbd0290d1d264e30e84170805) (ReplayFast.packedGroup 6 0x11fc3f58578a54f0d8c3d683170e3226cc1ca52a58cf21a7a951c7370f2d284e28f8a12a54314a494fc4730891495e0299256a4270f04909529d8b2e11fa80fc789203d4a6e3be8c74a5330e143cd52978b4611fa92cc5b924b14a563a3855ea52719a43a3869ea52312548c5528f8ac215a428e8747251b215c46c868ea51720d4426437d86fa428a944c17b038d4a1e221869ca50b14bc2b0528388861582940c05f20d549fe25384b52315439626290e4a4fb049408e8306a23711cc88d527b885641342a8527982e6428a93bc16f03814626351869d0e7246228c2c535230949d60348263039a01ec3ec87f0a4e717c481e527188ea05ec04a526f82f60712936c4430d3149ae1398098a4d305cc0e2526787760722932c67d0cf612fc25686dca4c70eec16048a190022282930c857112d497e059852121f9497613286710bb61a3492a88319062238a909d0ad0cd6484a92dc7890b1949663b5855ea4af17fc7c752518bfe494292ac1cd03cd494e23f8885113545c633c828f08ee3be48b8869ca4a30fa4927d12d0d3949367048558a493492484c524b88ea162a924c0612481491e290888aa48b16d42c5524382f638ba897c17b225d4906717828f13160ed411c82b68a7f14fc23f523f808e20dc8254f07877e3c1a91ec535032948ee3fd887107a948e633c86bea46f1ce43414421830a108291ac1cd07ae20dc12a5233a19a2162918c27304ad48be8bb857aa43b09ac90e522d8976106c1f1521d8cd648748f5520980da19c444a8821107e4822820d04103cd48ae13091e2a453089415d517b88c645ea913cfa7244b062404a5223903220e4904d20902654886299853123ed487e33882610d1a48764c28858a43711d404a52198a66112290bc0470bc20f6290ac67110ad484e442888ca423138420049f78a5227da907c671111547c625d91f0a3eb01bc8fa520d8ce2098412a520b8ce20952904c01304a9481e24e914911764492902c7512407169c2ac520186221c5a783c5d91e0d47fe20c8992a3fb0f2420c88f6a3f702cc8e3437f8e860dfc3ca437d86fa050a8a4c045229147e629c853723ef17a42fd86dca3eb413421551579032455a8f9c4b323e310541f151ef8bf2080a8f6c4670d5547ae2f091e4a3d316bc2af51e78fee01ea8f2c66b0d1928863af918b1441478e3389052a3c3119c42b4fa7812a3e9c82d518da31a01ea8efc3850d8547760d280d2a3b70a441498306a3b31fb444087f5107a42b400788f2a3af06240c583069f4f0e047d351d582b60252892c59b2249474e139905aa3a302e40a151cf87c60f942f29128a39b02c400980e9059e07aa8e5c7290ccd47260f98038a38f057c8e2c5230265470e2708306a38319dc12a51bf88ee02528dec05f00c20c1a8d5c44d235546ee02984310a7214dc86d83e8a15b118c8564eef83063bba8dcd18b089146de02891b5889a12ec1f151b38246046c183519b8792466a8d8c067060d46be05980d2a35b135c24a51ab8bfe40f28d4c213052d264e2378992a34f16642a851a58c420a5a8d1c83d0fb9468619b83391df5467e30e8660a33b012c03f519b8cf240d28ccc4550105465e310840483b3076406b519582ce21728c9c4b701c946462de856497df18445f7509988ee42628c7c4630c220fc28c6c80f07ad462e33e91898cf61b728c3c69f08921d1c28e8556a30b05cc09f48fd8166053447e51838e8e15428c0c26321d719dc0e690ea83db125c1e881ed01c945fe77486dd0cfa11228bec67710ad45ee33b888aa2f3174c1eb51779116230a8bac3c7089a11228b9c5bb22c9192e231864aa2e3275435e516f89b212524d6c0511359459e2269166a2db19e44e6516b83a618642e85169806608028b3c5ff13c103ae26483f281cb03ac00f80e4a2cb018c238894f20b60a1c4c583b522c704940e4515988a217f42f5915887bb11342f485fb07ba3ba42b386950891458629b86dca2bf38bc1478ef902f205d44c5900d076a0afa771c7710ebe3ba477186dca2bb05bc851515b88a217bc2f191599dd215942b0875f12a544460a69110936301444d85157918615ea8aac47120b5454e206914aa2a3003c1fa47658eca1b728a7c451229b1dac34c514b8bba0f5a8a4c49d07a9451e39185bf0fa5451602985ff07d1450e2df91418fa61f4489fc7370f3544f61bf87430f3524ae2f7892aa27710b421d869ca273262c04a809900be0a2c1835137812a017c183513589760fa2899c81d085544c62e9869ca25f11d42c7512d8cfa44ae33d9129895212e436e51278a4204da892c51f0aa5192e2ee840d07ae184443a888107e9077632581dd0c8d448e24b80d2a24311342f8869ca213442488b511f809601f288ec5e1039a1a444ff8254a1ef011487b4a618f12298288dc7890b1144664c287dc9dcf16fc77351178166053c0995115860e444e07e8101007144460598132a057023c8158254a21f114c041510d8b7e0702885c7510d25442653790d8a20f073412a51058c3a0ffa881c8750a42215a880c7510d1d43fe26e83fea1fb19c40e690fb8fc22252879d0f304a943e645a8552a1ef1a3483390d8a1eb27fc34650f3907e2252878c419080543be22186b89d83074c76050ed8b7e1462875c28104a943a628f8894a1cf074401c50e589621b72871c3bb057d)))) (q (q (ReplayFast.packedGroup 6 0x44129f5c06323fd293e8738a4ea7d3147c2aa53e780c647f250ec3cb1439475602b91d4a3f7051c8fd51af828e46ba9f2c063269948a61399228a7c70f0428f846110ad4f8635e86bb070a1a042c18796a26b014489a52798a6a49e29efc5f126c94f762979044a7b717c41f253d98a3e155a8a2c44d228947ce22591f2a7af114c9425041a0820f5a9eac4dd0a254f4e28f91e0a777103c856492388da11cc31346c186d61cd419e89230f011aee360843b0d75281e9dd8a0724014f4605c813ca1cf0f2403390e6a79f182422686048fcf137c2c543df87be180c22884c68d6f1e6449f837906ad1ace35986b708910e5639787e707294f363988756a79705340a78ea8a78f1ba49e341178ae2045a9e4c31b0e2d4f1e34487310ea94f163528780a557240c38c46df8206065a077c0ef062a1b7c95549b38a0e0382373c6e713654f0e1a3837b05714f0641787dca77f082c11553bd8dda06823f3c7e70ea94eee37382d29ebf098c7af4e5184ca394271dc07500e638ea761c2671d853d5e1338f56a23319c40e691190d194ee67a3814d1e354d1e3739346a76f02846d053b58e62247a9d9c3830f314ec61bd8346936726cc9a3525f8086497a9d7c8d512014eb63b78564941f00740168a0ea19f1cd43854a4986421c140fb82e6944709cc15f410fa19e043a4b1c9631492153c51150fb8eda1a7a129c25104a643ea9d5c7770d3d28b6133807a92e326cc1c8496392c6152c2a68a2c92c7258c2a48970911b21e4446497d8ade15cc4be509382de424c03f8027085a0252839c6af20e615e29d4c2e125f94e9e0e688f2a74b13742c453a38eea1b729d0c06300714e7e16c823d03f94e762708625060d4bbe1e492eea57319dc95c539b82b602629ccc47100c6253c200815b099215ea4fac47502f627d29bbc063113e4ddc47784290d5143fe23690fea72f137499f539580b242b29c9c44100714e461479154a71f098c03d5261a4c211fa9c6c01b00f938d600d8e34a71700a43068402a7131aac478c83f11e14e1e2e38626a70b04242ca81c6a7070ebc0e45381817a05b409f537f85c207f29bec06313254dee1d9835aa68319dc9a053798bfa17ac36e5085812a416c0ad827321094dde238889f112e23bc448857d0af2056c264809b080e09cc30786aea50f10c4943537588ba4dce8a4937192e64a5a9b7c0a51a611856162836910b5171610685c50c294db623b80630c46100a51ac0750a720d1451a536b8cf211449508a6708914da62f984552079412e17186dca087011c825887d107a26142f081cd04ca19c482192cb0d220b3c19a874706b104ce290814b0265236e46d868ca6cf01041ea5365883612cc998536385160a1c93e898b038d4d863a3868aa6bf0f549aec8bb0aa14d6e04a81c700be01844cf5359a4fa071a9abc5f30d354d560b7894ea6a7030424a535184c64bae975807aa69f05ec4a7534d8792105447b534b8eda1a6a9a4c3a904720b0292cc45124b1278620b89e0822f03cc3c1410f822e0bb4087534786221c628cbc067232d43b639190eca36301948d85345889e0f8a9a1c38502894d063be86a8a67f14a42368588a67b01341f4500fa01e14420efc22b03be1c6a99dc63f0e354ce624184a2a06b0f2481a533780c611c4200510588de441251aca3502854cd650382d6a667112c1f452dd88ca4b72998c44b07c14cbe3728718a65b157437f8778a657160c1c28798a653436c993c05307d1279616382cd13c94c5e16482c7262d4c965f0847d177d487e037921ea64703cc454532181ee065a383c0df0e0d03e66a2885d1abd03d607c80f500714c7e260805101d14c766608411195d4c6e9848dc2a6331dbc2b1531787661dbc1aa5315844e2e3a989c81d11394c462ec841107ad383674280a71c194afe41787f500f53b862f18ee89da303fc01c4e9fa57e194e84186528e0f1c1c1734e139da239fc70980a71d3d3b467708fd101423b42770c0ad013e3b823b3cee90ece12d42b1530f9a4a029c6d7530d896a3ba216ac2d50d914c2e02c8465011d4c26208840f1b81420e0539082a60f027c76953059fbe059c76952f9808a0f52321c64325f148063739200a60718ec58e4c218c763082980c2a512214bfe0328402a5fb013c07052fb816e0382321d2fb1726190c63d52fb8c8a18fc5c752f996f631243208c4ca5ef007c00d810687f3139c1fc851aa5eb19ac22e8856a5e7056c264857ea5e309b434752ef80c623da976c1510a4204ca975d04f0aa54ba628f845b1115483e037920e8ad301641fa45638ac610c42b452e7a09a1562972c77d0af94b8e00f807ea5c30cb41234997932e01ea96fc3af05794b7602c83f2a5b714d40b9858aa5b3099c81d51178a42445a96bc8bb0aad4b562df83b3039122fe41088bea5a71fb403d52d187aa22ec2a952cf88aa418a966c2db01c14b2e3388258a593115403f46a38dc61c5234dc69b08661a8a963c21f0c514b1632281e0933314d40a042198072266410c8306a58703bc0d28114a5831ce439d8448a36b014420a91b4a57f33e469180ad1a514af600d802904094aee149817901314ae613b8256a56f147c42c52b5878e112c22452b38dce1c6a958c735123d4abe375854f0ead45560319154a55b03cc2b884d4872b1e8c1b28394a5570d8c1ca52a988b6) (q (ReplayFast.packedGroup 6 0x45a2723cdb3079e0efca608e471ba2427c6f08d5f0bc211846d094ff8a46487a723cdb3079e0efc6e8909f1bc2011c90b85e104d6118424b94ff1a8a391c1678e2d1bbe147c6d0806f0ce2073442b882903d553fe24b826b0bc2011c24e8ddf08a614bc2b387470d26236446e9055105a368413581cd241a0a9c92a54fd85c20d4aa60cdb3077e53f46e88d771bc236846af846100de0984338852328e6216444a88b5107a20849a294c11bbe0f442cd814b0aa553f60258db3077e53f46e88d771bc23684230806f04c219c47978ddf0a3e4f8ca798859112a22d46a2883d10420b84a6085d3257953f66e88da100de19c4a8094ff1a8a048ca7e919caa03012ca808d4501724bf416e94fd00fd54066d0867100de53fe6f08d77009653cc7978ddea9fb02e40258073085e10c401c90a303a23bbaa7dc06d0a4644caa7cc06d0a464872a7bc7890b66163aa71c26b0ce2538a90ec3bf243953d62dc9318a9e74f8c87cc51f0b36055424e90f8a9e3533420594e6a9df4bd444b54ed8b5e53ae22985290ac153a616c81fc9c931e247244207846a081aa71d4e32995539ea4380af1b61539630f907ca99f09dc13094cea9c727fc883457b82be148c2bd54e180da148c89991faa9bf217c3ed54d782aa535aa6ec7230f99536e05c92fca9b3147c0aa842b209a535e24e9124a9ab14bc0a0522f8a3e166c91754d38b724c32a39c06d28e553462388063080618849ff54cfa38227fc8f554cda99240e2a65c5e104d61a32a64c4710812018c201862126fa4ffe4a793ff22a9531e13b86aaa98b431c208840b1bad40e6a6294bb1bc64304a5c8db304ca07343389053106240e2a62d4bb1a16530e88f8d8ca983012c9a28ddf0a3e166c8678d4505c2530424b947101d2057c0588132a9830f642a880070e8e4b2c19a8358a9771044a5d94bf815e36e2a5ed30d0ac21dd4774530d8aca4c342b154bb9aee10446be54b99b4210446d350c19bca10446fe4f338a5e4742775c28b01320ddc15e48f991f23bac0a981591e653bae47c90c11dd547260fd91c8a2d3007c8b454b7858e0b2c10254b584720b740ff54b3a8ca050c060918aa09f01040a894b1209e01ea912c05f244952c629081510aa952bea368ddea95b009c0a254ab85c252a61d7835aa94f10c4221869ea27344e418294a580c23e9aa51c063129e05d47d354a182de0502a4fc5f3047607fc1639494a93b0a2c0bc8092a937148428f8d6294df45245379116a00f117422d9006a933117422c8dda9bf7165c2d18dfaa92b44eca4a8287051644dca4bc3b5047e0b02a4ad05b01320aec02f949382f24032a48c45908b63752080c28f28aa4aec33c84770d7e040415e86d507761e5aa47c7770d35523669c8d792917452440790e0a913360c2d18d78a90f102c6ba45878b06161c28a411b80be062426f80b70236041a7bac5970b463dd2a42c7770ac5520e2ee9481839a41028e0c1cd238145fe228917ea8ff37ac9778dd2a8fb055c892547b88a21a64221855ea85b10b4a16547988ba11faa3bcd451abe47ec6f0547588b651ce2918856a8e33514a2c8d5ea8df10246f1840d25de3742a36cda11bc2379c8f0c51f0cee4782a35c239289d51a6290851f1e91519e16382c906b1519616682c90285518e07e80f725f940262cf85a92011518623a81850129517e0b7907928bb009c04a545b8eee1144297897aa57f010413492bf2071516605c804f05c203a2a2bc53922c149b6218926ca8ab11d40bd8098a8a7008c01b81fca8a349f40df544f85b207faa26c42d08761a82a25c6cb0da21822a24c34706a144de4c59136a3a7015c8e94101851e11dc33c8f5321320aec15e809902020c9c1ce901ca88f040c1835445a04606faa21c5f3128e08ec34d834f03fd51063be8be6a87f227c23f543d88a21ddc4ba4f7188ce3dc2a1dc411280950e63be8bf4a86f18443be8c82a86b0ea41605433a7c6225a93ac2e103fd41060239040872b1e8c1ca51cf807e49d288ec41b239d44260229108a187099488e46b780da430a0d1c7e30d6d03be0d180eea683119c9a051958a464652953c6e1254d4ade22d92b6a2f701bc8bd533b88ba4a5a325c0470c95281e1888a06a2a71b8c99d50d9808e454a4e9c26113a5433e02290d8924f0b0c493456988ca15a231bc36b219d171631b85c4a86316f498c522d80a248b2959c31125654ac61b592b0a57711dc95d51ad8a6246b24fbc45313ed47c602891f0921b05cc48650b7829e42da782cf0507ad50be23a818b0706026a9a2c453233901360269344a67b113c99e470786461c1a760c67f1d81090e37b8242a85b10ec34f542b91ce1ab2a14c67704b14eae22893aaa84f0ebc1605425881a42b2a11c97307ad50862978564a83f1ddca03541d82da06faa0dc51f0af550663f5857ca82f098c87952cd82464b32a0ac7050c0523de1e488f6925f24bc35c541382e20e8c0e250118b8e19448085411a0464b32a07c5290b6215829bfc04f26fd50362fc8590a81714b48fb51eb84d647aaa04c4510eee501c0c891e98a5247a2a03c52f0acd501622e9153280725cc23f520782aa481aa00c34102e204f29ffc381052d4ff643888e6a7f7184446b53f9920621829fbc40b20914fd609f843901294fce2339232a7e3036c01c53efa01a0b029f6c4dd0832) (ReplayFast.packedGroup 6 0x1bc556849707aa21f443a887911de4bd444d86ad0adb15b423f4aad955a3fcc04a4aad82de33f4681806d0a4609845568a60899b116c1df905b012605bc67e947310ea4be40e7c4971fe504e6022922b1a22116c6468c8b191e0efc23b92bb1df24fac82d945f012a44dc6818d0904e633f40ad830900de19c41308523016651cc215952921e6483c43a881d0bbe175c00781cf11064be409c83f3093613348d0522ba62221f44c2922b1a0552be2dd8c8d08ea05ec4c885290fce163c26484dd1a1211649389455003600a402b806107060fcc183927d1106417c0e38871063e54ea95cd403229147ae3b787d2a3bb0eac16d81cb839213f40724133839654f4099956ea19b0f5c8338690955b1d1c2b149f785c24dfc01992fc91c319ac23188568f6f19ac231888a883f09747de41338266011ca614133aae221f44c288751b6637943db81331bce119c2318de11ba24f9ca5f4133884626146f281331bc223842308d8d1ba209ac9f5841e826726146bb8de50266540220fcf071bc504ce6f281d7026636846a2922b1bc62ab46af9345028e377c8ee841e8f6f55c443e88ef130a21d46f28db3077e1edc4fb8da11bce19ac6f0806f04ee556c42b94af1ee21d1c28e84531bd216e42b249f7930a47ac6f383bf13ee378c9f392b91b4127de23a9531219a55446e847b7aae221d443e89851bca36cc3db950111c336849158de327d653223dbd57110fa261443a8de51b6635dca8083bf1b4201bc338922b10ae378c55694c0826736346d08de513ee10846ef8d5f029604cc6f182e10f6d04ce130804b2a0e238409982e104e6125c0ad901b004e03a2ab8cde52092530aa7dcde11abe53eca3b556faa7a342aab5c3790f31558e2559562aa8312dc9464183809e060aa9ec1cb2a8254f2aabd11f1b0d5506ab595572a82447c6c3904910fa20f48aa82732a16366aaa0d5571ae255ac6d884592a82361c8248879113655bca738db6aadf412443c889b2ade16bc2948d9b08a6412443e89850bc219c413286910e8e1592aa0cd711b62550422c93452adf36d42d2847ea5cf4b9c43d55419b3619c4037804b1b6211641df8899241e55b4aa08db6aadb22649748f2f1b69550628e8871268a36d48a485211a7e55046ac556baaae36eaab4c625080d559e307954caacb02e40c85563817646b2ab0c7230cbd557e0ad857caabb074c2e8555b8ce2098434751e180de4782aacc4d72235555e0578d7f223e35b482485e110fa53c46b75549aa92163aa97c06d2a5d55562cb8d7aaaa725a4037867104c24ba4880868f1b2236643a38e48aaa3183caa7c0632a9b1374203554b8cd61a3aaa4c77b04e61ab2343c42910e222dc1e986870aa1551e2e983d2aa8b03a4aa1c033040955060c290a2aa7b54f4682553f80da51d2a9ec0af19fd54ee8bc8202aa73165423f5537a9e221f291fd23f2a1554d60c2894eaa6701b429191770af554c630890cd8bb219ac1eb8f0511ae21f415090cc826719c4130922b1e0e2364002902d026554be29092f4a9df53bc23f552d8cd6548aa95c87d130a1a4aa94c67120663c1446c800720aa4832a93c5e1208154962f09508aa47011c2f0826b1e09548630894c6aa371e24a8d551f808e452aa8ec8190265546e2d987d09157016c455551988ea416aa8bc3f507e21aa4005805b25ea1ccc2ba88aaaa2b19aca39551381ee0c1aa88c6111895543e62486112a1b4e1c625550b8ce2099488355078bb219c41309507000e3c124f6ceef13d954263358f04aa0f48ac4ff920caa0b125c1e954e788b6167c23f54cd86f60a5aa63c677298d52ee01981fca51b0b840724a4f852628ba0c1c07313da02e4074817f0306293a3e6c38306ea1f320e5d4bb251a072c43d904d10ea21f4a668db31bca539ca805503830a0262a80cd8d0bc23684a78c9852065539e6f2898529ce53c46d083bf25730984338806f107a37446f384632572215c19a851d28ba53066af85212981517623a818528ba0512a78cda100de0efc9a294aea9cf539c6d090c71bca09843388d77155a357ca60852123ba052c34894ed87a2155a556c2610ce211dc0c28535155a4d148518ddf1a8a47740aa9500a9cf3794a64cdd11bc23684037867127c653069a28ddea3d736348f58de6a97f378c9158da0a067098481954bb9a164a3620594e7299252ea84fd4bf1af9072e0e58cb9195640e60578c9a839740e4a6694f10396342a723c67124aa20c434843ed84ee1ab20e5cde51c8e36cc1e78dd11aee072c84f9217092e53b46ef849d1a8a01245568d5f0a4201b424b83cf213e368413585e1008e0efc33894cf039a379c8ee869111b223744c28857105a0fb48e687dca3bb1d1c3a88e491bd12ab624b81850a6a428c6a2849d1bbe16bc9eb41cb9ba237949a281cb1bbd2986335928c839753046af814b03ae072c6a282e11b421ede31882610ce22ab44938abf0e4637a41c791010ea2169c46f88c10f6d072e02583bf008a127486785d31b4202cc0a5852100da098433881cb0aae154c3a387510b2a37a45308de708c609dc42b9209100647720e5c8b51172413442b880707da035c00c82cf03960812a60c1850a6a428c6a293451bbe433c2e994c0aa0354042ac88bd130a4404a7b8de8aa0316542d3858f0f1237a2a60c535133204fc1a080bd040e))) (q (ReplayFast.packedGroup 6 0x27d401d804b1b0e178478282651b3527d61df909313be35646da952f10ea225c8a4847f253634fc2ca8db70242541a343c47725763be46dd8cab24fa44dcab78db50d0e006c02480951a7e056c0b78a6f1ab11a1e95d8ef91b36424c6ac806d195649f41df8671298236dc22d85972ada11fa0e5c687039627dc4fa4b7988ba116ca4c934f1bf127de5bc801b0076012ca96867104c2548c7838d8b1b2645544fb93fe96f30efc84989df134a2de4a4d8bff08b653fa5ffd10b08ba37e25bccdeb1ba6401c031915527fe417c4fbc21f21e127d61df8dd91c064d3c6fb910f1bde4a6c44b91e11b51072e34381cb08ee0efc03e801f003600ec025927120b609ccab9845b16f2116c77c92bb08ee554cabd41cb9df24aec23b8cc31bb254c489b927d27d6253c6fb956f1bfa056c0b7845b1bde359c2cb851f253629bc44c88971a9a21c4448951f273236544fb82dd03951a1e4fa868708b22ffc00f801b0076012c93895292a5a01bc33895232aa6363ca19929aaaa7098422985bb2456554aa96cdab2a5a3612aa9c3bf00de19c49479523092e35541ea947310e954a6ab98df904ee36925ffc459077e424c4ef89a522162ffc28f94ffa536226444b920f1b5654bc6ab4bff88b237c46d18d610cd609dc03782610a4651cc42c90f30f6e225c477800f110611fc5ff8f2ca2170efc6fc8d631b4a37ac335827700da1484a97826121e621d444b8a61000e11fc2a483d4934b05ec2da927128aa018414b837503891a1eabc847713ea11641df89a50d0e006c025927120b609ccab98b79aa52147c94d889910e2483c8248d848d0f3be495d8477077e424c5bc910b0b2e147c94d8899112e21c49079149194a355c69e913724fa51cca7f8686a2173be495d8477197a368c6b0913700de19c417c947511b2225caad847f0e8e16542ce8df3133e26aa5bcd093077e2de48858da51bd6526c6c885e1243d442e77c92bb08ee05ec2da922528aa09cca949553194a361493e90490bc209ac0e3887d133e26148858dacaaa70efca719553193e226493e847f038e168c4cf8d98aa53368ca718d8e96f33be495d847716f254a46d28ca524fa5302a94d0931df24aec23b83bf2a5232fca4d9137243e08f42e9944eaa530984a2a82732a52174c77c92bb298252dc93e550782f6070276dcef9257611dc163831f226d2de665e8deb1b4644dc93e817b0b6a49c4a2a8261047a071c0148273063e3b6ca9449a588ee27d41f589a50036012c5bc905a934b55e477c92bb08ee27d422c83eb077e424c4d2905f0a3e4a6c44c8871241e45246528da71a7a44dc93e85d907a653fe24b904901ca0b746c2505f877e37b46d18d610bb253fa4d2c3cf083a55f482f9455134a2de61398b78a0bf0efc6fa8da52936176490f49a59df24aec23b817b0b6a48944d28ca524fa071c4cf8dad0b4631124d2d45504e649c401485b502f63be495d847704c2541ca948cc10ba644dc93e905f134955f66f58ded1b4651541399506aaf33be495d847713ea277c00d905b04e655e4a71957b994a55daabcc9df00963be495d8477193e55de89b927d2add55ce6c894e31b492de61e7841d0c0e0914ab985e129c62de41138da6aae7364ca838d8497ff15bc1f949f588b20efc4fa8bff2ae6380c8878def0a3e4a6c44c917b1b5155d613b8677039a43caab9ccc308ee4aec77c927d226e1ca4ab78def0b2e55cc44c847eaae74aec23b8cc31df244dc43891491a9a55cc11e83211b2a0394023849707a955ce1d582db06652ffe4fa83eb079e37f420e95731c061844625862d0496087c5bd82a717fd55ce661847725763be493e91372ade37bc94d889910e24364ab8d11f1b2955be2dd9551875607220e5c327039527d622c83bf1bee05ec4fa85b524e237bc00d95311c06424c6b3806d0a4207040908d4d229236a48bed17d10e954c62da817b198611dc95d8ef9226e49f4a68c3ab038d532613b8677246552062ee825d290104e609c841129921024a9894d11a2154f6291953b9116239aa98c3cf210d532620483cf210e4df468854afa41e230a90ac06f242926964d281c6827304e468253598c22192294ec121251943c623890f08273344c09c8d01155a548a09ccd1302660efc09c8d0d253a33eca5780631a121164a6493591a1d53260998121298305ec2da81c0a95f49c4687845b26b3147c94d91a111314a76646914910ea21e4440889b2536343c23a817b0b6a49c4912934f28aa015c0308d0908b211fc1f985a30992345c2c6899f07064d6294dc45b253904e60998139024255028d0d20f1a0513363de908a8273344c6468133077e33ec02294af1a1e116c09c802700c248ac67e806d0a46133493e92bb1a2a4bd443a889725f211fc24b859d2862345a266c13900c2017c0998cfb008a52bc68785bb191a13344c58307038e4aec1d383791a2a345c2ce929a899b04cc6898cfb008a52bc6878139004e48ac67e852300da018c684806100be116c2dd83bf099a3454a9892f51a2221d48d0522b82de41e28d0c729047a011497c83d7092e174c28a84e70dae18bc32f44cd9a1e116c68983bf08ee517c67e84cd10ea51cc556c6711a051336014801b008a344c98883d71a22174c11e82d9040504e60998d1319f60114a578d0f08b616ec1df81391a2a19ac26682731a06) (q (ReplayFast.packedGroup 6 0x4cc0208069077e554413680912aa637446f3866b2ada23643f692f100f61d1c8498d45024255bc6ef81512202357c6f4816f221955be2dd84b70ac5424e870814d1bbe357c2dd945f0a5e424aab6c4630cd6224c470851d2a0237849e994331bbe357c2dd816f28be050421685652a930d2c0e2550188ea05ec2da954928a9024609995510a8601a423b956d01224aec77c8cb924fa44dc6c68dd1077e54046d0887d0ce2412490b8409218e125c394851b0b7616d46ef8de10a3e118442c54a1824216ec2b181c3069e0392904c52f29410246ab684772aa2150c09983bf01224aec77c8da1197244dc16e82f91ba209b4904802720c948260909271012a416c6f0815b02de09cc2308d5f0a4648240a880e5096e377a16fc121096e038a048d56d08ee04ccaa8826d0a864aec77c8cb91a8a44dc93e82f92af255bc04886871bd20b7ca96c6711b410b7e17c8dd1197209b4020952d0812431c39482df1bbe530e0ac8751132d0b7e00d85bb05be530aab7d4552ae60262a96c02704da01041df948b1e0e377c6f1922b2ade54b46af5579a4e20254ab9cde102b605bc07c85231abd55be65c801b004e48ac16f8d5f2ac23782ab6c1330a86554aab0c46128e5554e0548d76aaa3150c6f2552d829a4b4aa61c51b2a5a146297bc3cd03a600e27cac5e10bb23e5292dc5b324b5430e26f92f68a8704cc1df85430812104420590c31b6236ec6dc806308e2100c47b93eb0c1e36dc6de866b29864ffaa98c8ef29e154b624484e6aa531d1c84754f985b20ccaa78c45d295d5306391951aa1a3167462245438266430ca608dbb0a86533c8688dbd0cd6018c02083bf1e0e36e49f390f11b6e183ca61c94f22aa05bc139865f1ab143469f58db9299e0104988887911363c1c21194c308fd150e8618133298236ec6d894f11b7253e46de94cf0cd611640208069077e3c142f08d870a864d9c43e887510fe21e44c288e10fee226c347851d00f611fc3a3854d0b2a36d42b18565096e10b469f945f029a35622a1c66b08b201a424b90d100f6265c3f687ef0e8e238444c854308fe36d42ca8562a1a3125c03490d1113211fc2ca854b1b6a3fcca2f8d59029a4a7469f50d192d243443478db50e8e543e2dd8562a9f3533c95d8cab08ee3be489b927d08b20104a87936720920f5c24b8d870ba653e2a87c879113611fcab78595038207246da817b077237eaa7cd2bb195611dc77c913705f2081c394927d08b20104a7c807b0fda1fbc440889908fe165428a84c907e60fc402b860f24e255846db859d1b7d53e6ab78db52916054469f94591ab153c68618db108b204cca608dbb00820f3c31885d92622107443c889b08fe530ca878dbca98732ac23b92bb1df249f4a619136a99f099c6cd54c38b2a5542a60d0c302664ffe0558d70a7e70c7c1835109898e145a805c45b2015430e0568132a18313242884f7f8e52146209cc26904be3dfa099c139026636ca5bcc5212211197e036852327e504ce5bc81330cbe04e48604a0180c62802860cde71b42533ca614a0188e2100c4efd155043e4ffa099c1330cbe2ffc09c8d5f1b6604e40998de51df24aec23b94c113be006c938809502b653e423b813313be006c82d8273298204e46f285bb218228042f08671218653c43a3887d0ac6541e24b921693bf04cc32f89df298204e46f28ef9257611dca8380950132017c1398d8d1b4232e46ef8671218649f434387511bd1541e099865f13be530409c8de51df24aec23b815b02f653e66c68de1197254046ef80470bc2148c89b927d10fa0f6488484971a8a537616d80e4a983447c32f5093885a15925ffcbff212550ce2339472a7eb1dec2df83b329b928066718a00a183337c5004b79827237924c8c47502f6026a32fc1391a15156e394866485bf018402f80290b6a05ec7608477132214a426b858f120a1e3c18382070dba17dc16f41cb8d6a197a09cc133077e04e40e584090822102c2ad8b7900362ffc9388db91b6236ec6ac8db721e24fac8aa806d08b6148c3078dbd04e626925bcd09313be35646dc8db11b7636d4036806308e24fac9a791550806526c6de8b7904e6183c4d2c66b2465156e9fa840b0812269400d8023009601245ff927116f2156ca608dd51bb63574a7c8d8a8ab74fd45bc9271081610241df80731c06359c8608dd9198635346fb806d0a4643c4310861908e2253c8aa84010c1e262c0ad817504e613640928729246619a42ad8def0b2e46964fa88bf222d156e22985bb261a11242ad83f8934b4fd420584092126277c5bc91a5134a50cc03194c188e2253c8aa840302f2087c14b54af8cd61aaaa19cdd31bb63574a4d806d243a541a8d2d3f5081643046ec8063129e4554878817923494fd6208840b27ea11dc20494330036012c82d8273295e538c6c593eb1b2552bea5c93eb1b3d50ce84989df28665304a4d94ff08b6277ca608597077e52bca948d9e9347268c3495529877e487c2f09507a23e362aa57d3eb273252bc6d354ff9baa4fac6fa54c19bda4fac6e954339df24aec0bd934f0b6a32cc93e81c0a7eb43049f58dd8a217452445d89f4a0bf056c4a750078a0a07225ffc01b003e05bc9fa4a019df24aec23b957693ef3e7412e8fc093eb148424e814f0aa51a1e2df8a00839704cc09c81cb0d0e36ec5bc8dbd0cd6) (ReplayFast.packedGroup 6 0x20a602095bb0d1e3b0c09685432baa10248668685079e0efc30e93ed23fe11bc97f802700ce275c112823f1a5232e46d08de1060e19c492a8469051a24bc41494730d76110c6af893f0285275e8ff806708de187497f919f1e62199439487212b260c1a347cd8d0a87150c05095911d85150e0508ec3081604b4add804100d20efc68f8d270bc24fb46908d2d0ce2116c34688d911ba261482a8879256e542c1ec8d2b04e6125c2dd89d7251d04b63478de70d1e43346f48ec30d1e04b433595bb0812378c86385d90a860ebc5f488d9284e0af4449901104e63dc487f8de0825b56bc096468fab9e3b0c205812d2b761024866804100d20efca2091e511b2237447192f510f21fdc1ec807b0142125c2a28d2719265644695868f0b76179cadc8562a8833b0c205812d2b76433402085d32882570e0509590a8830284347c23b1a4e34d4a20866b075e49d415b91691a3209cc34754419a6a324c3a88d2b0b76570c69681a30b3a5102096d5d31bce574cadd90cd00820efcaeb812d0cd6368469490f5230104b633580691d8a3e647bd846b05021a3446c88e30ff2415444988570fee482c12b8f7100f6003c19a812d1f26023c79b815b1331575eae995d58bc23632ae9d5cf2b76010403483bf2b9a17848f288d911ba238c97a882d10f21fdc1ec807b014215146908d2b039a0ebc84081eb019e3462ae8c87b10120362ae7c0a11a6557360508d1eab9714846aa55c98856571e826855691fb01a4291913311f90e1e0b88386ab8716ec8fe846d09ba14a401495c32b8b05f42c555c380364e7c8d855c18ea219ac03483bf0b32147c9e9927b11b20f44adb55bf8da61de2adcc7630eea3ba436e84a709b23fccac3c495004e1002761c0412b7217641eb887d130a56ec76180a123c754b48294ec3ab7256ec02085d907ae21f44c28ec323c6561aadcd5b91d8656f60508de2ab7756d4ac05103a2064522adccec31a5d56de335868a9f03099c7c0559b8bc217646c95587ab361a32010c033004203a2761cec32b0e56d613393b6ab0f3b0cad780a11b1a36840e69587044a549aad9c0b920c956c66a2948b1bbd56b62f0904910fa20bc41e950b14464952761d5af1d8656bc0208d1f0bc256b4782552b8bc254ac82446638a0e1414331468f932e1a3c0a688d91a36224c8c28f711a5956be11d9426a33f10648cf55ad8ce23482ad5c83904a956a60508d8cab0f412443e883d2a1609ccabfc3af057d4336abf9587219a56b486383bb1bc6363413795ab1bce56a46ef952d2b6156ae33595aaab5b16fc0208f9507ae21fc3fb8d8d04de01ec1dd81c92b5a377c0ac81211a8956b61dd959783921dbcacb55ab8bb216fc020905311ba56bc43c95ab1bbd4336ac3957f0776378c86695ad1bbe54b4ad295b18b7e176482995af91ba21e4867907f1a8956b6ad285bf081a37442ec80412b52379c335905311ba21e4ad5c3d9092e4c62ad4c5bf081232e41dd876f2b4f11bc3e987cf0e4e1e2c9ced1b108024e74201559fab3e0722866d57f2b0e378c1dd90cd2b4a176402083d710fe1fdc03d90e1197205446a28d5f29b602e4a00811920ca08cc16050cda19a56961338da0a19b378c2ec80410776377c2de81c92b2e1d1ca9690ccab2f565c2b155a3a36223daad0c2671b4d567e07b81c4ab3719c476455978a0e1f4aac3c0a12b0d565631186dc9d8709bc7615591882234baac3d57f23c656061338d20a3c7560443e89851a5e478c690558180824c44697557fab0e5644aca95830b7e55fcacd84091bce11ac3358d8d2b02377cacb92172b3b125ca1855818bc201041df8547219e485c6a284970e4656022a3c06910fa21d443f898510ae1fdc348854700f5565e43e883d2b2d566eabf8d8d209221f441e8de72b2f46046d0557faafe560e13782671b0955fe1dd8685079e565c2048cb90b7e1c8cac187d1046e1e2c806927d0a32040c0e3557d88de1874abf92ff2afa4032accd3812019565e0208d8d0bc2412443e882f107a3684338910724aa09cc11290e2ab2b34a4ac8c0a12b21560e2df87232b061f4aac9c6d90c155646ac884092b0e0eec3428041079e347c2f0826f0b7e1c8c3e987472b0608947238d20ab230284ac882252b0e347c1379527039a3482ac8d5870776028468f904910fa0afc41e82732a163482ac7d457028956363919140ab17056c985502f82a2148481755898b7a0eec39191eaab0f08ec931558589ba11b42c55583aaf61bf433355818242146aabfc46f0c3a264c33292ff00ce1c94183957d851a1e2c35d557b8cce19942e3860a944708945114953896a254aabcc06308013aee3a88ebaaae71c8c33355659a9e12746f854db85c2536a3c6c78d0fa13bee6d294331aad09fe4b9947884fb09fc13e8efaaa830534a1992d2a7f7183c33153e98b364fa28f6c3351e65440630e86ba8a8719ac82940918a8602446d941338bb2010420693fa8123150c0998069077e024403184712aa64d3c4a791551bca37840b7827304da357cabc85230242440433584672866222c46c88e723d94406136915504e6010488088d911c641543fb8da100f6542c0a88d8d2a82377aaa8c5bf0f9d52fe39185bf0fa14bc61d981c2a3db414c0318de321e24f9c30791ed1bc1443605b9564a203379c9f594bea127183c87840918a86))))) (q (q (q (ReplayFast.packedGroup 6 0x365a22bc54308ae0d8409989d719bd150e22b8543047655fa2a1c45706c2150c4ebc3bb0579150e09980412a4a366222bc54306c20f3c4eb813306c2150c66f812d198201cc3428077079e0f24238934f129e05bc9a494a30db61b5436c93170d06115c29d844899bf19ac0208f311e09330633580412b363c122a1d5af0a8525c61dd817b0b6e0712392c7252285150e1b080412a4a04b4099854305f20bfc6cc88c9877616fc9b14543825a0a2c1438c9f292e0c1a1b0c2671b564b7c096827306c2099c02085432b4217641eb887d11de367c6d0861129e1150e3358041077e4d3c4a7816f1b4e176477d4361875e251cac14133826610242a183610f3a04b4a378de1218e11c44a7915500c6100c0bc828f20b21e6446485d912e23e52464cc7d0efa379a099c3610a8604cc464812d051e4554660804119be1764a968f0499bf3be4679924099830f3c66048c98a86379c1b08543026623240968041079e54242ec897113af10745df497199e611c4a518239284d23260208f952a12379a099c543025a09bc13381331df23dec67192408267150c1d7826704de0d8409682bd05820a1c14582251f763efc7bd8ce3026608e47da8471226d150e1b0812d0a861516205841108120f3c1df931d1bae52e479b8471129e455403184030ce237d40b78273051e183c6b2865f1bfd150e2a289d70a8625c41b0812d008233146ff8f371e0e4c446fc84231191275e1b0812d079e275c1479155198310747a149d786c21a141e786070a8a25c402089d71e0a3124211867119be10724b8c361025a01041df866b08ba3c1cac98cc11bda3cdc2dd80971bea3eac6a595411ac91516133826f025a15141338361025a11744b88ca51e6d3d0e34283cf0c0e566c6244cdf86c204b49a789708a8704b41b080410a8525c60208da71b4a4c44464c9732199150e77c85430ce23c1c66092408a873be42a145459b563be46c28543994a49021b0c12d0a860d846f38cb922bd0d862a18361081218c4096840b1192151422d8cdf08e24fac4a791552af225c46628179050e511c11d927d076a1ca4a7c4cdf8816376c659915e92e304b466f8069077e4fac4a791551b56365c0b782730ce207346b4852321e523262da89708a8b53fc6fc4543ab5e19ac1b0812d008201a41df95830a8a477c6f085431192178434688d9112650cc7b8827322aa55b46768f43233e3fb28efccb91e6f515414585b524e2018423a8f368a8b19ac096840b0a8a150c8ef88d923ca17846c58c9f22e6363a8efc40b077e224ca198f7104e645546e98cb3233e35722a2c45d081619ac204812d008201a41df91df28fe1d44aa5899711b2237444992f510f214742a29501242e36428efc40b025a16ec4b88cbf22ca37524b8c40b24e24f9c23a9455244a0184659828b060e49f44b84361ab5e0d820efc31b03bd467e2dd8faa9e6f49f489b8971876a4a221b0c3610ea225c4a95812d06c225c4a8394391b2d25c61b0812d00d20efc13782671e6e19ac4b88d9127a6225c99d8f7a92e309bc938817b0b6a5154030828b075e477a1b0c79d025a01041b08f3712e211dca208669233e1784782519f92e250e4096497186c23cdc4b8919f025a01044478d97209221fc43c87f7113601ec6fc90cd1ffa33dc2dd80971f563c8c0a68f4c9e6f04b466fc26f1f3e365a4b8c12d02f6515471782731b5648fc6cb4361a33e04b402083bf0d4a19acadc888f06c254242f08d91119243346c78c9f112e16ec7d594331aa923267c88cdf0b76025c7d58f032a823cda1b0d19f0d4a56e4447866b0c62066414f804104de099c6c8877d1ef643342ce8899113e21c447788c907ae3dc42ef86890f6a1ecc1b0831712e21c6aadcc12d008249c40bd85b508ea5154030828b2b0654242f091df076a327c89b51df838e327c93e519f825a4facac1919f1b5619c48ef55938ea2010403483bf0cd6552c4cb88d911ba215c43c95918a8a0f52a83c751008201a41df866b2a12552c2f0899711b226140a893d3113e364499d88d11e6d5106147945525761afc8af86d50f2d50e664f915ea3bf010478285e11b2d467e02095090bc21e74096934f129e05e43cc94391b2143362ce847e9df70f5c77d88749f3f0a3c96f4f318bb23802407d0e1101e433a761c1732b09275e2f085d91f3d21461ab885106a120a623488568a87119cae041ed8ea2552a096c543025a07b4add8ec30812010441490c71bc617648f188dd11c621e43fb83d900f6125c65c94270466275c6ef90e102a251c24ebc9d708de16eca879383038a56e493e86230cfe0a348ef49d788de0e8c1da939c905356bc0f6468f8c3a47fc2379105233e199426c85f70e52295c41445439d86570c761840903da102c096823b211218748ff86650e5202846498f31236107b62a190cd1bd21a3c2a18de31b1a3e5434283cf0c0e56ec76190cd03da485c43e898523c507b66f18041092e275c34988dd11c620b43fb807b03da351406781eb039a36820f6c497024203940f681b50c8a2faa347c543219a1a3c6f449d78e8e1d44a878dde905324bc8d8468f8d1e04b42a195d52b7620a46948dd108ca01644eb82250082368472392550e8e1d444178ddf10fa541ca8749d79e6232e41d789d7057e0a2493e49d7875e0afc0df8da104e6056c33881cd2055) (q (ReplayFast.packedGroup 6 0x176ca8455c184ca3992a14c1cd285156f6216905aab77099492a522588ea4892a92c0472a49332e6658306ab732064461857cab6321e41ec5235808e4eaca4786690ba648d2ad6c45d08b63aba726c47f1c9a539c2d48eb09c9b39548668e4cab23010403483bf0fde21c4445959100f556a60b781beab431df42ce95938b7631d2ab6c0f11151551622885290eee16bc2b2552b896e4962a93c77728415426137866b1251541e03d903123814e8e3b193a2a013169480455018b4e3fe2a7fcab714fe15c455a54e585c20d42a5cc4af0176038a7e0c2e11f8151fe6268c4b0c762deaa38c15302ae05246a28ddf096e51c27e0c04f1f8151069729168a47b48f40a153d5a5ca55fa9c2c6771b514c762538494a5cb08e411983069fdb05c41a094d49f830f5c1ea85d3092e55127cad14910f64134404849d14de02cc4fa815b270a034a0e1cf95038656f27cac1c31a5d26ae3b689aa8bbf086410e830683873e040e18f950bbe3fb404e95b11f8235da7f6cd290bbf02844f38fc10bbd3efe3b585bd28f53e567c08f9528863efa7cad4431f293f061d784510eee523c9ab92a50bde52a452482e7057221fe17b887e8387070cade92e490ff0bd414e41c3a5ca04cc9ea8f811fda010498e8cb91bbe070c2e9887f07ad070e34d8ddf02421d1c65c83af03864e0c15e82c10b2a0e048278fc11abd070e1d792870386428c2ca904f1abd50e620c9362a7e737ec6f5859d1be54f5697293d50267028409953d5a5123e0298ec0a125c94c5e2e99040826f04dc0098258a5cb4b9469751898d361dcc8c452e5a62e34a40908fed1f024c740208d2b25ca01ec3f8887907ae0f5424b93d51a5a16d49c152e599264b929eac51f0b2e3e047f680410ba64f5403d87f3209a15543a3869aa7ab05440728d1b01724a1c34d834d02854d8e2da93d4a63b4a2498bc9e71a514a2625b85bb290921fe43f87f700f605449448d5ea5cb054468d9289875e02e416094011f81490647286bca3db110c2b351e3895612527c0c0f91f6a3e027e1c2631f85477e05c80e0a33f35b41318d6e9f8308dc806902328393e761a680e89ebf3f041318f9c9eb73d7c7ad51798be649d27f6cfed013a02ac6945143a50e14dc4954fed9fda450c17080f9047607fc2f995af1afd450eade8d2ea0fb1ddc22886a0a0f3098c6d04fb784e60aea7c8cf9104c63eda7f6cf951f7f56a413193b69f6b02846f24f959a3e098c6904f8181f234c2482c46b0a46059c9724187830e24127a1c3790d7d239614488e49e63054c03d49ab876226aa782c3b105813bee16382cb03f933ce1d8894691cb0a34183420380be0ddc101461b82ae054c6a345df9a56522c68c4543a01a0aea292c23909870ea415f42038406126e16393f281f3010407c849b1bc617641eb887d130a56948f1449b81f23bec0968041066e3c1c05586711add0cde0558d7c85c7018c11986251fdd06262d9911a826345a483c40f981f20b8c0968d770c3604c46c6823b057503e6171812d1aee186c0988d8d2a5a03e46f0854300820efc1398287051e36846f38467031256c46a294fb0a5e054c03d87f50fe220f443c825707ae0cd42e98141197251ac7774189847632e403480c5031201ec0a481571abe377ca3892751e6612bc26185e7068a1b720c4cde71b4237843fa87ed107a51b4a1982571bbe47b46af41318082412443e887f107a1fdc03d814902ae054c6af8ddf1a8a3ccc19a8da1039a4b2a07cc54308ea3c1404c82e30a8604b46bb861b19e6363411d8cb7197632e4020815b0312062c0c28d5f029201ec3f687f1205a201c43c83d707aa174c2ef85d71b4251ac93a81ff060e351407c82cf041202cc24d8525026203444728337021604343ed4f0585c6150c0968d770c3633cc6c6823b08ea32e4143828b1e0a489404a830705b200a400d81fc9e0b0a1c65c8041030a475c6af814900f61fc4a35887922f133ce020904910fe1fdc03d814911a2357a30dd5a505c702ac2a18efb025a0b8c30d8225047635b4a9381cd1add186e23b828f025a326c84c8ef901320afc02f837707520c1a171c12d0a863bec02083bf1b0219aca8485d30bc235b47988f05291a34e411d8c9b28d633cc8b481ff1c6a0adc182830120fa186c171834901263d0c774814303213c160968d8100823beca8485d30bc23c146b64f4388ea475c110905a9e6304b42a180411df654242e985e11ada08ec33583bf050e3c1469c8cf3a8d645a471a8cf3012a10e423a8d7b2a8204fc6a94f05847649d277dc0ab04ce04b46b74cf399363bbc8eb8d532a8235ea671c06129c9337e1d882b8998321c48bc4be989be446a392c3b10579150e392854292e302ac6c148c9814234d2392c12d13cd150e09683619a5204ce04e8d76825b04b42a1915506c204cc4eb85459bd2102c6ee45438a8604b41478361026610242a290c708e2018c20189dd1bd216fc8b24543ab5e04b4a1385432b061c9434283cf0d9e1b6464f860b0bc22fa2392c23f1191150e099854304e604cc6d68d990ce2178487a950a8a8709bc7c0445782de05121b0c12d1f3e01041b084570a8636ac3388f071bfd150e22b81330e4a150c11d90e31c0d1c9622b8133025a0a2c70383bb12e21c94662812d08ae04cc4648e068a87115c1b08133008236ac70383bb2b5a) (ReplayFast.packedGroup 6 0x3520bfc3b123d50356097840b01f2011c1e783eb1afe34e40bf841d1afa17743258611280a547c46b800d0b2a21f443a887b0fbe22044048647231e1c4426485190a22042424b80d501a6076c0a6948d1aa64706228952682ff467c2058d390782523407c8d7f1ade19dc64d80472a8a1ddca4793ab246a35eca1685ef231609ccaa080991dd6129c6a9817f281104be09791879b1a35b40558d00a14b174c9b0481f883619822a3c52b28150cde0af91fb0a4656e207dcee90b721c8c2af851b0a221d6c07d86dd024e46b417a8329228104be8528547066e461c64d812f103635f469c8cff1af2056440f859529121db41d887251e0a1f4c143832f048d461e09780ab191a34342d2881b1a2218442078e4da8f2226444f889711de22048c784c91a06118c1e0867722f64784354851d0a42343c3bd8cfd08ea06142c9481f881e51e444b8881231e132440d844d1c9a4624254881e9c9b18441f586a5270e2c7240fc44d23120fa4943801f09290cde8528547025e113423183eb0d4a0cdc67f8cfb09661f646888611081e1ddca0391e919fa343c0a3859f2ba6207c44b8e4c903f570c2219258866f42942a3812f089a0f0405584b30fb235f42078777280e47a46a98d7b0a460cdc44c917b1add0cdea3c8595294e157a097c337230e33fc67d8d131a1a055484685a508c6207c23f8899113e25a48f285db1a22106c097481f8b4a19ac23183c10812103c688812f117a47046878475295a345c0f68ebb11b214742909055103e33f2a56c5b317c1470695b806f1a0504be335898511de552c8f281ed0e8e174c68b83b10e4604bc3e55187957600fc03483c10cd609bc0558d391af2056487094c3132e54243f68d830e8e35f49e983b10e4635ec2d987d2866f0cdc67f8cfb1a2642341e08463089619ac259924f230e4702927d1e9280e343ca708cfca3831d1c3b7954b1a2e26142d4943ea30f12cc646844b0812103c99883e31a22174c2fa85e5003e479477488d9205a41548c38d0f23f633f40a183352852340a8c3d1e9235a4e8a561c77d1585207e0c294ad1a050cde55d84b300d2112c23183c10cd609bc19b928f0b5e16e440f83c10cd6112c0348463251e16540a9814d1af6360c6a9877d280e1d1caa588d9130a2244449889f1ee21aa423f827307de10242bf83e302b6006c0494337807e09bc03d87f5130a47942e985db26ca0cda55dc0ab1afd207e0558d388a8f429468594fb0a8e41e465c94fb1bca206c6f18d0b1bbe35dc6a2815300d2118c1e086a521c21fb43f98881209a2aec40f8409215a015c6d0946d0cee570423a885704e6026c29081851abd2aee2268cb9078e01cc24b912d28fa378423a9186903f342c6a28de30c2253ec6f2844d1aee054c1f586a507c24e1c55d481b889a17c492787d9889a106c2f883e08a8f37942268d451aee0f042598777280e357c8f490791bc236840e680b3007e01a48fd881f103620f43ec91c100ae151aa7dcd771a1635140a98069078209bc79887ed11c2577ca7d95090836378aaefc51d1a8a342c6bb826f1e621fd441e87ed0cd601a46ef93d32bbb14846f08d5f08ea06146d094ad839a542c9658273066a52b404d54fb9a8a35dc137866b02a612cc99892298ba624a2852cdc31ae61ed60558d06825f429432e4049825e370c02487b4a3a74034a1a404988c60f046bb8de51b421154037867700fe006c0248d45221e377ca798de108ea518404a8d5f02b657723dacdc30f6a474c0238d771a16377c0ab92039b4201a423183c10cee098c03d87f50fda20f442b94290a3a148419a91d11abd474e3da812f1bca23063bb88c0a06f1ddc228948f2756529ca1685e30bde11042b384af22fd230622884b7294e159a3dacdc3025e1ed46bb8de51a8a342c30d8ddf093a368413190e1101e1fcc2e9904d26961a6c6f4874724051ed66e1812f008e118c1e08d771bca3514685845100d21ddc6d0867704c63cc43f687f110ae21e428e948f0ba60f6424b94070abe16bca7d41e5839a20bc41e81e5245247022a3c273285a416a097cd8d1b86577c6bb95e50bc2011c33584630782342c034826f025e377c0ab854700f6485c3fa87ed130a40dc470412f81f2368425b87b504de01a402383c11182357c0a4807b0fda415447091c123a604ba460c5e10cd63ccc19a90f528511ed61f5842d087211d46f0826f0bc2011c33585670ac21d1c3b785950d22151446f877d1182265c0d687b4abcb012403e55e3a3ce238a097d429025e473aaefcdc32bbe35daaf0c7512b6d39b61328e6cabbf3634aef8d450bc219ac6d08265221e43dc6ef55df9a8a17843358d0b04de054c49455dd8a4244ce8999116a4bf01bc92f5151a3c222d49f448e98cd6118c35588e711d220e444291512415576e8c5907c9e6300f479854198efa5062aecc069078209bc2ed88e111b24792a83c2632a0d455e418868c91b7099446d51118a46455c88848db8ce2176c46d847e828b10e40a255d3a05a2204ae991c6abaf463c2b786a8abab227ca9c541780de19dc0e694169197208446555c18cee1fd43f6883d11025702ae9c00d2159570e3b585b90d324e1c637456d88ba1fd43f687ef11de215c44c856d0d514e2633b93892381570612a800f21594d6620793589cb7570472d82671ef1570613795c0aa13))) (q (ReplayFast.packedGroup 6 0x4ba444c929a833b118c1e08d9d1b9601bc33b845500fe006c8878dc50b4a51e444c92e91116371c29094611ab50346231840b008e034469e8d4b0cee18442ee90d911ae21f411288ef1f6e1aaa068c04708161214308864b0bba4364a0281b3001a016c43e887510f616a42cf81af0fbe22044048647231e03440699347033a1e0a242cdfd08aa01fc00d910f1bda1694903910b1bea51846b241b788c60fac6c98c9f1942327469d8d851b2a4324207848508aa0f3c23f94e700fe10742d48d91036e006c6cc9151076e30ba913d0611b911fc60058fef0fe24184455d1991b951fc67f787f10092002c1e0840b115635346a38d3d08aa01bc33b807f0036489c6a8933b113245ec97485211a92518469b5227992e1a943b68f0507624d2c34f942d047e196433e809522a24a643e548ab8092102c23188ab0fe23fbc6f7919900153fbe3f887490092002c7f7922700161d243f880491fde43248308dc51b3a05541328abca44f41846a050c9a0c236227f7c40b219234ec7f78d3ca193102c23188ab1b1e368c7f7c2652a493e3e24b93d6928f102c2078dc892430cd482a92309157169495c47f1a21e002a024c74900161fc483080491f151fc63a483cf0e9f01246c64749a23e002a06ac3eb2191002e00580d51a151c2e060931c82630d3c15c40d5801603541f586a5026235dc6a28de302a618443858dc3083a431c07c8de51b4219dc3a4948f270e2bc23a4cd4500d2118c1e08ddf29e645246f088751102215ca12852100ae51846af470b9a8a054c3858ddf24ae09540868de48e17378c308803d02a609f46f2870b08120434029806907ca164421684310bae19ac23183c10fea1fb447788e127a61aa42908de10ef6357c0c2858f09d2164a385c03d02a601a413f85d7945a368213fc66b07821fb413f93d30a7f11d46f0427f8cd6184423183c10fea1fb4477888111c24f4c35590ad0a42378413980571abe061404d427d80a632e4928425580a63e3a098c00b01aa09fc6bb8d4502a604c42508de5016b02d4086c5d302173e346d040d9ab621fc205ac0f90812351411d95731bd203e40a98cb7197601040ff82cf1b4228b43f888070fea20f44c2866b02a60104133908f1f1a1d3c3a483d10bae036406b810b021a004c05a827d04a912862f9948e8263351402080691bbe1274a218de50cd653cc6f081310ba60f6443e89852bc233cc6f44131997208ec098427f81aa002c6e194431bca461c6bb8d4502a6368401e8a2d0fea261413385f90476377c0f68de9083655ca0bfc05308960f92098d46b1c6a4542005c46307d6002c1e7840b0a7e04c420e8cff19f6322c6478d11008a18440bf8d130cd6176498888d710fa21d443c898511de1f7c440889b2b6e1aa43558647284a539c3cf836f0e5e1c2c105831b00b624820bfc40b1a2205fc6868611191e322c1f586a51a061214a3c950d04fd121633b8611008a102c23183c11132227c44b887122f623bc44083d507ae12143549425231e12842ea87330aea22aa13fcc8d0b5247ac68b417f8b4a09fc8a441318a7e002c20580d508c608ec67f8cfb191a011491394431a2604c42e983d710f2226c23f94e70b52343c68b9225128e0aec143906a826319ac0228c8f191608ec20584630782340c0bf8899113e225c438920f11de0f541eb84850942175c91a860f1c6a3fbc098417f88c611fc2ca85a91a2e1c8c0bf4131991a51ac0988cfd29c245446874131a8d63bbc0985235910219ac23183c12a2d489e67d8d0d0b4a481c8858d0f11a233f28a8c475244d3ce629a8185249514fe00583cf07d614fc20e80ab081603e42318d7f1afa184479c948f1afa184420583eb0d4a543279ccd6f0cee34e46bc93752292360c43e88ef1e721c9229fc00b0816035405580f9288635fa005c0d50a7e4d848a88d0719f6344420792351a26103c67d800b28f2539c2d485a51a1e345c686924d889612cc3b791e8801719ac30884630782226444f8897103223bc44086a9215a463c3bd800b09921edc28e85751a1e11d42c485930b5e056c0c28d0d222e33f291acc8d0bfe45142268497096644b468686a102aa169491a5151a6c214fc06a8463078208ec6838cfb00a617e4a218d031a2601bc33b924d08120f941f3844b092e55cc6868d1702aa16943a8915124f6343c2908cfd1c6a5182926cd072886344c67d85f900a608ec20d918707ce55cc68684971a2e05542d2933b0ea249329b0c53f19fd4a56225905d00a64ccc2e985ed0d163ba494a453f815603546b98d3926c235fca048d7d0a7e35e482e844b081e326c23184b3264e174c2f68ee9281647944c295d50ac114fe207866b08c60f0429f940b84ce35ba29fc159007a01a487089970fda1fbc42b88990a7d50263358d391ade099c11d803d230e35e4a618d830e4604ba9b0c053193649462269250a46b51e43a3924ca30f17e49b2412f8bf2106c33340d5a30e04bc1e78049025e03549b092350816011c68885dd0c22501446b85a9044a3c1468b5235a6c20354097840b246a344c8469524a46b102c02384630d4a33ec91a8d170b524dd423f8d0d113221c41eb85d3291d48d63919234a6c3035467f5235a6961db478283b114920d4c3e987cb0b6644f2820d34b1e0a174c1129040a3d716e43b5845128f649fc34c40d58156) (q (ReplayFast.packedGroup 6 0x19ac3be8ebb0d52224c45a40fb8836112c9b284b30bca17d41f1801f01f507967ff859b200905fe2fc817e816b002c05a81e50f6a0dbc67d8d4b082203e21b7c27d008a1174335847100c602ac6888411262221f443c88ef11364554a7382731a1e559c35541e5816a002c0f287b484ff02ac67d41e583ca09f60558d0883cb11743358063015607948aa827304fa227c47790930d5509f6a7393e71a1d0796646806308e20efc22e866b0d4a1024abc84030992183c9f38d0f0b3e253c8aa815b04e6340c355806f11ce23ac9748839118a3434a85857f1a021df40f28d168217055474340b5816a35146858dc31bc6054c2ec810a816b02d43358d451a16370c6c6815304de178449440b59a1602d46e1424b82a600f42eb40b59a8a054c05a41e580c611c420186190c4255e49f384e109b208ec83595730e4616e42fb87d122821e1c36e40d1a0d64502005c00b2bca000400583eb0d4a35dc67f80d11afa07941258d6d04fa35fc2269135270e467c5f7427d807e103c231826f2bb2176c28e91e511c626143fb889f00f611fc2ca854113f235e2125c1e50002002c13e800107d6002c0f286a500a203441258d7d19fe502c5f7427d8fe235fa0f2c0011aee03446be840f0c2233fc00583eb1ae6107402081e51ada501486c85dd0b2a21f443a88d70fbe22041128647231e3c1438884c9291212dc28841e580020fac6bb800b01a210746be840f0c221a940278fee81a3000467f8d770016118c1f580d11ae606dc6bc8d6f07d6118c0688d730e9235b464d8c9d1afe09bc1e08ca10ba6479446c952f23c2354c2108d7a81a3326c039948701f235fc81b80d11ada467c6bc8d6f01f235fc33b81cd2b22226499d90411b050356226922c8003002caf28000809354bc44b40018016035400084090092103c0f280ab1a2107961e080ab131a34348db8ca11a2617e4680908d0cd632842e9868d11b254bc67e8421218e340a024c409131a01446858ddf0092378c30891b7097637941f183e7085a174cad2866b00d2118c1e0868d11b2224c47093e30d5614846f082732a06357a024c0510092379422693da8093012413787491b190126335898d1bbe055c03483c1194217e46c6803f00f61fb447093e30a4243046f0400181aa002c00081e50156344430880491c9a3432024cc8d00e601241ee8d12809334440249207191a192a024d09d0ba61844646827d1a2617a42fd80491dd2343ca95859f1a2e09fc44f947884ff23bc9a08d0284fb1844231866b23ca23644c288811126227c85686ab29ce015c13995191a1d07960558463036e34342d2847f11322f5c681400181aa002c68581e51bc60dbc6ef81570002379413e8d8d1a1600fc6ef920300150006ad2806904fe19ac0ab861108c601ec00090ad2426221c28f852111de37846af86ab08ea0614935436f9bc632dc65c8cbb00e614f484e85d3090a36341b783dd1bc90dbe01f861100d2118c1e0866b04de1a3446c88dd11c6220444988e111661fdc856918f0d521aac323864900f6017402d848706de1ccc2ba831b0292216c29344859972192a0f2cd0b1972035400581e51bbe055c2428d8d0e9e32746f2474f807e01a41e0866b04de01ec3fa87ed107a23849f1851d2bb912162fc8ca083cb121406ac1e50e9e251c06a474f83ca1dc43a780ab1a2234343088e4d8b4a39323a7c3eb03ca10743b8800b0d4a342c6ef874f1bc6055c027861104962bc20f2c3eb03ca421c05583eb03ca421c3b8800b0e9e370c02090c91b42099c7db50c98016377c0ab806900f61fb43fb8ddf08c60f043528da128da19dc44a8521218310846af41e5a1821ed486080ab0ee2430400590c91a0234340f28d03008e32341e082651a262f5c44c933b1a2e4d2c3928f050ba60a2c1eb900d10ea4894863d1e11a1d2f5e33b806f078245ec97485211a1e108467e41e58ee2430468685a50016432468086310782431c6898d03008e34340378677039a410468b933b17c22efc44c889f0a1613c427e850925d2079453c8bd7179a2fc4188956ca1931ed423183c1015608ec68685a501a2344c23f8899112e21c4a978cfd24ea51642e99504a183002c685874f1b8603e47dbc23b22f237923b8c00b1f6e1dc44a390c90f6a251c1f5841d0156340468890d9008e18442ee940510fa21d42ca87df1102191c8c784b70e224302864c00b0ee23edc055804f07d610743528d110c223fbe1258c4a8ee33edc055807300163edc3b88c8d206d3b862f78ee08ee31dc40558d128ee30fac3b88fef2192481c07c826f1b11481e8468d00a19302ac863cd072a4a34027f7c0ab210d3ede00583eb0d4a342c3a78dc3009e1dc4863841d1bc61844125947115e1092e12593870c1a08023b8c4b70ee13666227922c809301cc23a80489943014425d841b07cd1dc6027823b05c21dc264ec44d00a217c41f484b123110f7622683c70eee2634260909d07ba288621c85668fe317fc22691348ee303a4019937e8e9308ec2fc92748c970b844c684c1213a112c07285ed0a1652f2242c00b036f106c4c6419d847617e4ab940d1847645e2024c52908a212dcab191e90ee22882005c00b01a201248cc8d7e809303443a48049001635b46b7826520c235cc205952481a31d24024800b0fe23fbc0db80d1244e103c830819c8367) (ReplayFast.packedGroup 6 0x16947ba53318af632e28bdc3c122f54c762d894eaa63309749d352278bd6489a1bec0b906f90b5e37982d699270dac649470b8a561c2a67ac8c719e944660379118a10b119c84241d980860762129c06f04a543f603790fca1e701bc879507388ce41ca95cc46726ed484e2319212a39b00148e652818e7e112293ac8c3273149ae20a812109764d8a2c9c4f50b25493e29a818517ad28a60288121097628a2877c60f09921e2488d847321dd492e23b91639df24aec89b43b98772458a91ac7ed11224e62918c3c111c148be1dd95508093178c024522987ae22ec2aa522783a6188c65d50938ed6529c84952078e46106c33252038d0244728f7c4192af9150e84c805f051e3bac2a15171a132018c8b8519fa1323be494051938ba64d923b8c87300361dc28c8c49d0ab1460e35c892f14cd45e62f69128a21b023488b50f189d20ffa869c0451f2904e61368138a09f1d4482750c986b61cf41a3505182b2414487050c78ef615e2853d395214e184433584630d5543061c09320a15b0dd41c081c6986f41d461b88518f4e214261bc79f186d21463d68c888d630bd41cf837b10a1036602080d900f50dbe358821f06dd15d629c85749f3b3e74a0350938ed646424a3d081128e0d3cab7508d892e460a831c28f21c541062e38402a07311cc35e50378982503a802c01b23e53ffe2db90d29fdf1db49524fb78436173c3154f9d81723e747994e4d84ba55d216bc30f019a0b5a677d42d0d7d330e02782e1040932ee33d85d0996f13b42818400993b0f1c22592a09937416c1c0809499271cd419e4bef88e2528a5ebc47329ed2dde24880ff01852db65b682a916ed04de410883f026d2e6e2bd8ce88a4f014c11d852691af028464948c791ae231a53bccab0e9f1d3c2bd49ed80c611c420149478242464a489c44f20c5235e2bd80ad0e9e32aa463ccc323323232459c23b0be607fa449c4190c3a1992443c2272901216e22e8cee859701cc16582cd07924e8240bc67908a24a823a7c2c9058e1d3a3b8c44d0be2105c1f2474f875e0d42399c2c9059a05bc09e4711853e0bf417982cb058e09ac6648053040a07f42fc82488c9711342f886988c9311443bb91e88c0b014c302457ba07219242bd91991985192664d80ab191915ee3428cab0c92327c36c86cf05960b1c02590610af6180c1024649994a1a1436c86cf03ae09948308caf0c16178488795e5058e2e6c36782f30db60bfc0938c97098e29dc0668bca8af7012c2bd464788163e02302c2cb058e17fc102457b84763bea293c2cb058e47ba0c1c4970fb1048e228919a821b0a3c23b86790d7903ee29a945c816b14bca3240498bde45fa001c003021a0056005827c8007043405a8063002a000c07d934d1a22341c1df84110246343421085a519fa0124a3c4123991a018c23886a509ba16bc25b8407267e454409189130a2903ee055810c8007005408680b50d4a02ac07d866b1a0e32346878d11077e176420894e71132225c438943320924c441e98cfd1a02000c24b818325d2343213fcdc7082237d200ac06308e2043422e80b50cd6149c20b898d0806183c055827f2a6a343467e852100da253c8aa815b04e653c491988e7002a547213fc0b5021a149c055806308e2105c20186210c3255e4264898d079201cc028845d0cd6343c686857b04fe33f2293c06323fa02d408680ab1a0e343c1df85271a1a1064238845d0cd655e4264894f02b6340c037922e8a4f343c2cf845d0cd6341c1df8d0f191a018c23890f1083212dc3109579099254cc67e89ed02465372086c00b1ba202d40318d0b021a19ac3528de108ce149c30280fb80a2018c23883c900e612ec20a83e701f6100a302c05100c611c41e48073082e06dcabc84031bbe132430c86210af6357c13fc0b904fe00e2293cde108ce11c433586851b860efc07c84092af213243238ddf0c0a378c2ec84b70a4e357ca9985950b424c646f44527896e37843528f3328b253d489e86070a4e37a2323c3bf08ce01a482f922e8c0b018c2388dc301f2102420186210c3255e41df8de108ce19ac2648de11972136425b93a30ac6165427a953301ca357c16d89ec821b04349a68dc2821b018c8fe810c8baf236445a868d0aa6174c24b83e68af7166c0af95330af60054a8e88c28aeb02e41a281428a4f1df463e427f8e920752086d46f01f103ee9c5905720b200e4180910d145d02d6005810d04fa02d4031934d01f5092e06090da81f7043407d80b482ff09949c440fb84fe018c23884150806183c22e80ab1a1e167c07d8d0d0a3e45549cc82732a62231a07dcd0f08e21054abc84d909c2018c20186850d4a01cc22584b31e024cc42e380fb20ae41643028301145e1bf4a03819081f7171c259844b191a0f1c33586a501f617d468b8ee90dba1df495a92c10e7e29a4927410d9a8a05fc05a800b1a163744031934d0016374412587f3209a378c0a995091b1a37842438ddf28fa125c20a810d0b21121e02991f2890b205c88b43dd87ba15921b7c5cd0c5105fe05a800b1a8a342c6e88153082e11c4031824b2af2100c3f687f30992183c448904d02fe377c1b7934d1bc10dbe23393e90b36147c1b787470af237a43bd83b10e461f2a0bfcd45001637440a9841702fe36341378d450cd648a49b243dd89d2159a1b7c51f08ce)))) (q (q (ReplayFast.packedGroup 6 0x2acc15182ad1532085488f824104263034601854f159908562858ab3055a2a6480e82a3042a081c836821315fe30066008c0b0a963012600c54f0a9a300210ac241042608540498e9e8423398c2858667069e0c8c8b0807d024e036c1708f3515660a8c1568a990482084c41982109e6b35e40548d0c9cc7142c33395511e6a458403e8db51cc64e4e191812705c2361a731c34f1cc62aca8b0c3232aa53cd628586672aa20d3c1d98db51b7e36ec3a88c73164a152c62e4e4181221784aab8e9e98a736fc7e385a318e52e067eb8b7d84ce3e9257ecc5315f908464e7821095672acc5be8e4117c92df62a7854d17912a665c08b7d0a9a152454c4b8197022e342a58aa69caf47442ba91609ca3098472b4b7d96fa2a72720c54b17a138b617280db01ba0d241a782c70936086c51084470e8a28744198a82888f111c9c94a21888a10fc01c49db85c22a0c24d839d168920467288e40827304e45a24667869e20440de850114420d2419182c7024e142c1708f331c5a14342dc85af2a0a3cd4ab083bd06ea026433389daaac30b1c1918811037a0d3c2808a210a16049c1708e2d0a1a16e42d783491e66541479a8667069e20440de850114420c8c285812706923ccc716850d0b5e541416382e10b723cd41ce849b260e276e32189da9e6b1fa41ce82b5203a1974476809913b520461a4834f06460b1c2b1870701be049c25381b9073e5354061881103de07d480e849b2a4a549c2e8930c902338d41d79345069e3cd42b2842d10213cd69a284391023025474f45119022144471e81571e69393e0b391a491fb11a447e45119c9e2042246cb770186123428845938b261702aa9c0dd024d393e0a581511c9d55461a7869aaa8b0184590553382a2053c67d4aff95662bfc57e55318f5654ae1568dbe9e1f388c78d80ad1e1d3f167e28151029e38aa7e2ceab029a3caa590c30116413d467b78ea502923d427d4c42f08821a82590c0730432416a1f4c44d07d12c6e0308094961f01e46864afd96362bf42a48b0e95ff2c8457f8549162a2b645658fa916212bfe56b8b0315f62b2457f824f0c663f12590cad116422b7c5948fa9849e18cc1518fa8aa4f10d42178210aa4b111c2208210867f0da419f52ab886201fa466d2ab122d16ae46685aaaa3b18c48364f6199fe4ddc9b08f6095f72bec3d58b02aa33113486f532f8dca1bac5944c5786364cba58fc7ab0f422caa550caa1163d3156544808d159d312624e8c5491db23b46244a21885a2882629cc530a96153462b4c5398a6153c63655179b6a543669580a71bbd54266af80a71a352df65be854f171946fe21684310b1d0a5614a91bf052d173e2e7860d083218baa82c1b906ee064210ec375043a126a0c6c1b9031953ee033846f2ad153de592879f164d07460e88200a9eb10bc21f8560a9d7036c09349e786ee02621b0c9e706c152b60058d74a94733e468580a519fd51fe9e88143037251fc0c64af595da2bd43d58af6a3db10cc8f654a1a01a199aa46caf90f3e2bd2574cae915ee1524576547f8872529231ec63d28fe18e43228b90a9132c8c9818aa2a5231a7ca539290831b0ddc0c64af18c762a72550caf10c7219145504af1952e18ec578494587c6263421684311289521e24a87450db952061bc849a97270dd410f849a8c7b51fc63f863d1725063691e818c963f2bd4552863d163d23b6476948118952c365868a5e98f31eac2a68df29893312463c8c7b8c7231eaa40c63f18fd48f691e813c9507086c5414b0d8c82266a512c54f0a9a2892546cd2f01423442541c22127e115dea628dc88ae72a0c2b98b070aee2c622b9c5730ae22c32541ca85150615bc546530780c20a1c0494e0da90238340569306a90339cc7e380a11d9551ee0308092a8e312745824ab3956e2b042a48ab2a8df0c8c09353f181ba4fc2108c21504213b9646a885f0dc21cc43aa826506791f6e77287daa8db132446554098a3e165ca0453c1839a4f0492a545da29250e643c943391364a6aa12c6810891502e3a88a12a813056401e840b093a4b427bfd27d1efd483641c920f04ee005c90643d390b2498442b898510ea1a2c2a483d28423084401c54058e7e1e4a7c4c5e11f114ffe1df91e09087210c141504780e611dc82350d3829e434a941c43325054fa649f8385031e065453380fd0285429e14090a6a7b7372c9ebcdc90bb636229d3c5cb03a94e8636b86d10a75486636586d10c15195632a80eca067086c2e781d4906356ec4189032a3730f1c91091b8a407137423681210b6a558c20c91fd287243fc28c84bd0c321ca436e91b10a66571289fc67908e645d2761c5b50a6a3b0a465d1171196506a892c8b52249327652b8c9ca0eb0994875501b816601140a6907b26cd3e2613780d89cb317845bc4c3780b2497a5f3c431078e486488e4bdd8866480a525c293203528e629c85371f3528ce246848b028508be10582a7045d261e1638321060d25fe1c1913e87370da47c4439787360ba41cb497d92fa292c519857712fd25f64be8a390ae2261a5a2ce631cb12cf659e8bd5167e15dc5f34b3d97ba2cf42b78b4497bb15c42b98bdc90a330dc83a8851187140de2259036877316fc1dc4c378ef630da000c1990001338e11a8ce2a7170f04ab05377815a554a9b0c0ad27fd4cfe25b94a09eeb) (q (ReplayFast.packedGroup 6 0xe7c1d9911f093606d42f985f902d60a6c74f437184da2df21b6c741207d0a6e23a8b1a82d70ecc1d7834f0ac60d240b5829b1d3e3b6c0488b1b034610e459e814100f20cee7198e87029e387a14dc56305360bbe0488e9e85373fa478a81591d1105ae1d983af02d63a7c6fb80911e2a3a247c68fb082d715cc17781a2809b0134283804d01be0c8c5c0804d0e0e037caa88349069e0c8c88f8577024e140428284ef033206e41cf83b302d60a6c19d8b130b4636cc15682a306da1eac58f8aa5159e084ca40436d96522a9c56887a504265204596433b9b7e0cec75b82611ce10cee1368e0485df3be474f42ed815a345a14dd4ff156e2ae45608ab1157e1eac31f847d0b561a8a0b5c199223e05ac2a6849b04120a6c59f8ba117aa2f8c0958369058a1cc438780f3067e21844328855104e0c6c0b48b69011a084c5cc429b8a9a01e417482ad05350ba674187511cfd0a6e74f947b04262e2a0b5d11f058e05ac5f28c6d188e31dc03c86e30c7e126c0eb8209053639f40ef820717190a6e15682a3171a084c605416b853654cc0b5429b85d20a6c1b4837106da30546158c1b183e30b45fe915329022e4c47f82131846234c5ba83ef0b890a6e17782e916aa2d745a58b4916a2454c31f836711fe2d1c4698b9305362d5a0b5c2c702d62d545ae8b4316962d245a880790c7e0bb443092b1123e0cec5af872d049e52043cb87950d8e2d1a176c63f120622b48a986a305da0c6c2cc8b3709aa40741f78b5682d70b1c4118c151856306c60f80f30ae205ac4128903115a454c956831b07de2dd480e8c22904713445ed8c6918c6310403c863f104621844328903104e454c35182ed0b3205aa411c33f25620cec3968c6b049e1e5c3ca9481180e1b1e4cc8213039638f2268c0f30ae21342333c57102560da407984d182d6209441188ad10be1344363833e8aef15dc33391608aef0134383911f0cce3432108c37706f20e842c941f58aee531498d404d95fa2b2402680dd00fa08441f381f52aa255a45a68e73015e3a125a6d4a32ad2024257ecac9009a037403e81f519fd2b26090804c92734f448e8818d1dde10e421f95448ddf3aa474385e11cbd0136191804d024d107e20f89391c2d107e0aa814b1c29013602681f5042255441a4834f064606f41d781b9073e0ecc20f8afd0dde4ebc5644ae9829e38c2564cab315fa1a246828261055a0a8c70d8e6519962a6424e8213180927de5a2826b1ca11bbe5598689223e418403e808305ce007c00d842d08621bec0a180950dde390462946ef84d60984a848f791dfe053c377441f83720ebc0fa86671a1a01f4041801b085a0254a8b404d83ea08443339551069e0c8ca3781bd075e06e4026841f156637ba026c211009a4eba20fc39f075e0d241a78ac9223e01f404182e7003e006c21684310df6050c04a841f13ee2bf457486ef169a2d8c2a7854b188d2d8e61f854d18752d361e88b4c883f3f4420f8f96969b11f460b8b4d0256359a574d30f1fc52b267548e8d1c5239fc24d849d055a0a8c54c821318022b224fbc9f71fad2b5e47f82a51925233e9e692af0e5e2eaa3abc7571e26054c7b2475782ae056477946ef95d20f4456b421584de099c7be41f583ea06f41918127042a07d410880dd07ce06f42ca936105c2036caa8834907620e74377923d119e027468f8d251a6234d43ab8d1a919f35b46b98d7f1b06354c3abc26f209d1bbe1ce80db06920c8c163947e842b07d40de866706920c8c163821501b65294377839d28fd1bbe03b85ad9e6a36d210ac1f5037a51ba0fac34f03ea2accaab8211069208545dd8bed17962e8c5f58bdf15721eac37581af08fa4f342d688cf123108561a781f51566555c108834906460b1c10a8bb915622e745da8bc317821cc437787ab0eae245c4888903054a1c5462b833f0c662d8c59c8bbd06ee407210ac34f03ea2accaab82110cce0d2419182c7042a2f241e88bd1075e0e747aa94a11fd52f4603b8667275e37125e4cab317922f445cf8bcf0f561ba43518903122e4f329d7c21106460f9c1f0801b01ba10b40938b039d3e06e404a42158c7e2fc20fad557042255441a4834f042a2bf403c8ae903ea0f9c56b83d100f22bf46e5868916492b5e5828ad716062bec31f93c7275e1a8a0fac0dd069e0854108955106462e0403c807702722bf42c881f515320ab46dd8d3f1b5e1a24a384b81875e049a10ac6672aa208540eb826f1ebd08563339551042a2e041368dee9eab554c1f34f299e524f2c7aa443b887210eca435557aaae06d41d983b126c34d849bb8db2aaaf13ec28680770cce55441a787232aae0b84090956106ee0de41ce81390b1a2acc59e8f351fa9558606d834906460b1cab083bcaaaf084437d850d0cce55441a78323058e049c17383af073e081c2c8916115662bf454c8079055a2ba46dd8daf0d120f445825161aaae36d2108c50f04220ebc8b0807d2ace55a61d78323024e036c1ce8349058e51fca51556784220ebc191812701b60e741a482c72ac30d84a3fc49b15ff51fc57f9306a94b35e404e8d2a9cc73aa41328e6895ff06340c88475294908561d78323024e0b843338d8e8423398c3338349069e0c8c163821103720e7c1d9821515fe0874aab8d0d010610b404a950caaaf02b46ef4affaa1a51ec24d42158a16) (ReplayFast.packedGroup 6 0x2b4c3cf849b073a36fa110c3a1037a05ac1a4834f06460a8c1108b2915ba2a941b3824f212a082c43188450506021c62a94eb031908861d0834f069205ac280854f0b86142c2b9843b04160a8c11092c511fe2bdc56a82a52129170e2a7834f074205941518aa715521e7c15d8dbe8a9f0d3c0b585010ae60e84191834902ca0a8ca4084f504320824285854f154e2a4c53e8367049e42540468863108a0a0a2a7c70905460c6c962854e8ae74cbc3708b048a9f0a8c56a8a8115d60b141b3824f011a03cc421443b88762b7c5828af7165a093c9978ad709f510eea4686e10f3e2b8427d93f921290e8655e834f17e605ac5f88349174a0e845b58731058a1c24375854f063610ec1b4833f10c2219c481891b279a1e7c27d8573290213d4104885501e6142c5db45738a162f1227dc31b0c8a1c6a21dc6eb0a020d3c27d843b17e913ee0b281bd06460de4a408219077a082414f92c50a162ce221dc7310f3e10ec95743a182ca06f4280816b06920d3c5b28bcf173e0c6c398857317a61e7c27d83a12562052c0a8814f1caa579477e43a1874221822b9c50106922e7c162816b179e1c240b28323290213d410c8209178e2cec1b4833f01e6537a27dc50106922e7c0b58bcf0dc20d3c9e6843b922e0e86481822084330de40de85830f2e54142ba812682cb059410c87c10f3a14040b58349069e10ec1d088ff054a247427d854f1912193461344fb98be306439a92b10c6e0cfc094856b2a0a2d3a21dcc850a9e316a1d0c16504321f041d0879d0a020d241a78323058e10ec27d8573172617242a78c590a16170c61e45c988761e74640850b189e170e31c87148ae7170c2a78bf3172a30346448c27203a093c2b98c808b872f345bf8c0318be306480e824f18b215ce35386c089f70d3c280879d044110ee37286e118b9088618d850b0e321c7437286e10c8a30fa0b2c7c107420ec43ce816b06920d3c19182c715b62c8c55e8b25164e1b84398816511fe0884566824f0d821a9c58e901d0b922a8a110c79d07620e841a7834902d61f0456d8b23157a2c9c592873102ca23fc3708b9304422a8c109951d0e29088698193c882cb0dac38482c5054a247435192b10c6e1e0456681290ad61a94a828297150e0824109816515460c6c42942198692088456d82210f3a14040b5834f0432219c48d8b2316022c9437293cc8433088410c843b0f3a14040b5834f16462c045928aa30dca1cc49e686a3122e2b344818b9329124f22110c79d09f6170c2e586eb04421cc49e689171222240c152891d067e1f043ce816b0d8e2d642b98c868d8f1e742e446a3849e0d9c19e42218b86172c27d87c107420ec43ce81bd02d60d2419186a30936088471681268d4730a4375872f255e245c4818c2518424f222e5c349069e309c3e0879d069e172c152891d191219361a78735067e4ac431b81290ad654145ad45cb8b8613ec3ce816b069e23fc62b8c848b930c6c38c45c38a020d3c62e85010692306427d850102d6316c3ce831b0dc223349e644fb8432140427d8b7e843310ec1d8804d064607dc52480dd01b616e4120952700fe086227dc349069e13ea2b9d2b10c6e04a42b5950489f71f043ce85b316e213ec094812b2a0a2cca27dcb9725621cd4433891b255e2e5221dc7c10f3a06f42808349069e10ec2dc84fb157a2f3420f8129174a2fcc5fa857326024ac22b9c6eb119d13ee191843b009a42e40fd807c8877037403e85b90875133e30493cf07c510ee1d88db5037a3cd20b5c50d02d5086610c8e5f1cf209747344219843209a412f8f7c84333e141318fa4842b30042b9416b82d603740268219042a170c03e8e9e842b0d3c0b580df099e086410a8c0112c62acc163804d0e0a036c17084fb0c7e037419185c90876172c9f88061093609041d08a99036a0a842f1807d168910ee191816b024217242e2834f01be086427d80db009a1c141a482c7087619344f3849a8c9b0d3c0b580df009a0b1c38280db05c213ec31f80dd064655122e4c04d0432170e1d8824305750856163816b01b603741a483230b860864267804d02d6037c06d82e109f6048406e850f06924f442e4842d042a4b2404c821c842b0134287816b01ba0b841a780df0ac6048427d84cf06924f4406d82190b9210b4218858b08661a8c382864d0d7a1b1c10a8b3d0f7e068a363c16b01ba01f2351c07d1ea117261a785630e0a0b1c03f929107c6193430592190c0e172439182150d463d442c6837920721e52351c56b20de2cf210ac6a3042a3d7a351ce631cbd086626782c7069e0134382816b01be036c17084fb0c7e04842b180dd0a1e0c8c1ba821900e201d421a895512c638ec7a8929107c625f490c87bf0f2d133e163834f06920134382850f02d6037c17084ce843b0d84a51421986ea087410c463f878e0f3421792910c15170e1bb849b031a01841bb84fb024224e457f95050b8a11d42c4843f1641133e27d80c50ae62bcc5808b13164a2b6c58486eb058a1cc438784832672228c453909111ea246408b85c30eb22a1c72b86852a0a19342b58b1d07de133a0b5c32302d6049a2e2c3790f7e0ef22bbc045219e1274ae8457396022c4c2a48b2489ab19e4677410b8eae39140858e1e883f23e420f8e391c46051c725416b89f61434283804d064642e42e983af0372))) (q (ReplayFast.packedGroup 6 0x490c7178ca5197e10ee0ad92d887fb018c20a909913ba27b21d0c74f20c2333a1b5c1bb01290da63428367918e32e219fccc904ce3372191c4750b6205ec4f842e9881e32ca152c5d323c90a0e4ee821884e333b410cc41513d9085602c93ba84130b2c8aa8ce700a609cca858ce083c3166ca0d41dfa7161fb20c6c4ef07c505ae338866b19cd05a61e08465186d05966558117997202b464640df90e6006c20b910508661a041f183e509123e6a06ec5fb2371036e35e8794809b0c8c026812701be0e7406e807d01b60d24163947f0439037e191804d024e037403e82e101be0d9c0b2834f0b5a2acc08b93931a0a098c6cd4117855a0a8c54c824104260852026c04d0646045c88f807d01ba42e208bc3b303720ebc1b3816502d601341a4834f0646048485c8a49022e13bc27c816903be343454c82a50319077e0268a49064642e40dc83af06ce05942e98349069e042416782c7074245845598a99055a356469f81410aee46ec6d74169809a0c8c09090b914920ecc0dc83af06ce05940b585d3069e04241678169031a45845598a99055a34fc6cd857704ce36bc8b38dba831b10ec6868283153105a652490b907660ebc1a4834f091a0e8409582a5067d045e0b4804d0242292419190b9076606e41d7836702ca05ac1a4834f0212086408b8a99153a2a942238aa6822f075c52482cf05d20dac1fe82ad1b7e045c57d91610dd61d442a48b07162a2b6438780f306361e7c162836916325204104885503be21040c682711726078208bcb1716522b7c5828b0b0f4a1c2418d80f3022e2cb4458948104121852174c5d308760ab470e8e790aee39cc8a282e9164910ee5598ab7157e126c5604219949242e41d983af03320d241a7821907420a961528dbf1d560ab455943a1875e0d3c03c836b95664582152c2c7054a0ab45598d0c854b387473c814f1c6204f44cc8141018239ec29c91bb0b324de473982e91891086654c843b161e0e820b4c04d0646048485c8a4907660e7c0dc83af03320d9c0b2816b0e0a0d241a782c70a0a086424682a5074201e419f812b02d10cfe5988b3706d62cd20b4c3a100f20da42688b83171a03cc398833f10ca209c329816889a30da42688b8906d62e1a24dc7ab1d550e865b48b670cce2cba152c2a507420c6c26a84f50c8a13ec5a1812b093513ee39887ab0dc22cfc38d93f9067d13d659c8bb90cce2eda26ac2ad00f2387473c814f1c6228cc0a084c70a7245e21d0c3a1055a0a9a1d0cbe317b2199c5a042a59b7e3f14156849b054a2f8c5ec83a116810a9618d82a489372f945ed83a116850a9639886e10e3223fc48082a511aa0cfc9e6854d167d1236153843b055a2ea45d38c791741111e3d58df288772dbc5b08b7316ea01e41b5c7ab0a9a3aaa153cdb51a0a056469f4219854e0ff41b58219155e2b6456e953115250ff65458a89150a29f4a988a7e84330b14153836904310a9e5588a9715ea54aa10cc36b04322afc55282a716290dae58b8ac1154e0a9e23e82ad1b65086610c836b15362c1ca988ab484332a841538b930f5608646df436b81e61b841b58a9d08fa1eac2b885ab0e290dae384831b0e3623fc429820909350d9e0b2816b009a1c141a4834f0646158c38380df03e607ec9a281270a0a0ebc0dc839f29aa12341b58a2104220d9a1d0c36909a10dae24d80611d3d0d9e2b2843523910a9e58a8a9d0c8a2bb2115c22b1f42099c739422b84c209b4732421984322a3c1518a9084330a9c1568aaa84230f2c1e3842f0aca131a0f0cab715b2093c565418d96222bc458a416583c201340c68a4901b60374191850b03ee05940de85010fd20844a93823707c6181a108c323031a01340fb81bd02ca1fa41ce849a83c30d3c0de8501009a063411094a7285a292406d80dd03c2549c108849a83c30d3c0de8501009a063411094a7285a292406d80dd0d3e0844a92849a831b06f419181270a160b8406e8165037a14040268705064606341de837706f207842e382190c1613d44a24219809a0c8c0b281bd069e1c1428082e1031a0ef41ba81e10b8e0de41bb830101b60374163822b09aa4e9c34f92910c5e0ff4223418d8692036c14f82c7069e0134382850105c20e7427a8219031a01cc24d863f1506078210cc0dd074214041b383c720c20f8c21a81e1089a276a0f0c2e103c20e840de850102d60d241a7821886cf0b8406d850102d60134382834f058e0d9c948822b869e529ca16804d0e0a05ac0de850105c20dac0f083a102ca0d2421a842f0b2652045418219845608621b5d1ed131a4eac1b3d57b0c0d0cf61e3842f0d3e182a115c0770cca18f46c9822b04de3f0a141c2ad1a0908660f083a1037a14040b5804d06920d3c19186650c7a049c1708d93043208ac7368eb28457529c8e88511044347b49d54219a0c24b3c30341e182d62c8c551834f02d607845c9948907422c9418d834f02d606f4280832302ca0dd41de829f17260d2411084f5043242bc2b58b0116124c8c5434221863615cca7b93c915b6241c4808835164e2c741b5820d1dca08aa0f0c3a104422a440f0850b158d07861a78ad106922b14398816b159e1b840de8165064613ec47f8901054a23540f0829f077a0d741bc833d15a609843cf875483c305ac567834f15a21b84322816503c20d3c56882092902) (q (ReplayFast.packedGroup 6 0x1b5c05d88b11aba11c40318811091e1004203864f0c1204849d448b18eda35ac2d18d5b0ba6116420588ada8060f5a412c4c519320144412876123ee12c44564825898a014425d8825115b02ec4ad48258bf6113464c918b0d3d131634d8c9900d21db46b585a3098a02b46ac83af020235a422e8d570cee54646ad83bf024206fc072817b05b6526c5f7926108163572262c8631aae1db43b08747075e04042628d5505c24af4a72949d068d13166b486771ad611741d784970b4601a41318121039206fc995817b2936358c93d877d1385115e2e9934a804302b46ac802107ba34dc6b3812d1ab60ebc64c80a11a36048425d922d037e26b4072842d02ea009c16d8fa683a7048425d845680430f7469b80971ac2359c4568d65104a074c4588d5510c6359c64c83af025a52ac6ad94e500421cf42628778916301a42ed869311b241540508d1b1aae19c4a85827328aa45546b193e31ab9074e6b288ad00d2074c6aa803f0bb61a4c46c80a1015a346c6ac8d5720aa4974a85822504e6418ca2a91551ad2526c9188d5c83a7218c170937b0766539439e8c99025a356c01084b1138e436c0e98cc2915b099c6ab4825812e35841ee8d370e8e1d446b5882504de4dec1708d54904b1d446b587471aca20942ed8d5510ab52ac4314825904a236446e9055105a218c1d994ab1aaa00fc6ab8671039a09640f58335059e0d52412c68d0ce2355a04bcc9907ba34dc05080ad1a36025c6ac43dd818a054c0a68d530d8a357c42a8863104a1d1c3bb8d571ace04b46ad8c9900d2423c46c80a11a36457c1ee8d691aba0f0447088a38a3a4112412c8251ace04b44328d5a9113028468d486798e231cc3d68c3090cb12cca874825875e52a4412835690ab053436281531aa621542288777287a358c43283af06b60d5c84992a5036a24fc6b58d690efa01e43f448659abe218e0568d5890ab35946af88551acd217e94c81c490b716f49d64855993216ec0568d59025a356c2259045096614a4295852d2a1e50c46b193290e8e35ac22d8d5504de176c3498985113e02848668d1b081e45946ae484b87663ffa422c8e71ee1210e98694bd094e4e8a2e8c54724d90f7622583c722be01cc23884170ba227b499b84490c3248dc1ee484187661db48a348279f364d922e8c44b0a5614b47cd83e1097e10e42218ee90c32209c2e8482988a21ddc8ad930d0aca186421c8cbb104f00a42014825a756523c33e8a49278512b677484ad14ae4ad2411c2f905ea06520d0c0cf034103de07b83852039204e196832f0a31204634a8697089120364068bb10f3e2eba406c7a70f462fda3f4cbfb17661eb45fc42218eee08823e0c051089613047ce47bfa44244fa3dcc3eb0c224e1c63f47598a6e4de23abc7190d3d1d5633882650d191d3e2178731804601fa397cfa90e331d843b98a1c8e2b147c3a891a68dc70c0417a82488db31a7c34e87470ba648a236ac5dd24a91b1e915816f004e024a360c51f08ce49ea355c4111e0d1a8e24e83bf0aa622d445c885710f219a489890ce8d0722dc44592930aa9199e28f84f887a70efc1e9464d8ea2268ca05463f80a2428c2188a3907c918e63df87948c6f0c9c10982408a4f4d84682439d8a4e2044721402185c2014401080e919864dfc05d80b721b64b941ce834306a118962fc841b0b21094612890b6895f02ec02782e1095e03a214bcc9b052d172e2e58b2b0f522c522e5c7a70f622c622e4c41522cd170e64d81908b5b019c31284028b57382c23f45938c2209dc9c445778c2209dc474454388ee150a2b9c679275515c635d86bf0b9a18aa2a7c4091e01153602081510a424b42293cf5b04de3d5a288c0bd2881080e1478ce308ee08ec84c8099057e006c014820289f7416c02f82bb1dd64b9227cc06b105113d63dc92a289ab0cac39544d187024452240c3812a25104e29985888653203440990911112134c2098481079e131a026c04d065204742e243258df60c941734105820a3b4207ac0f50099044e0788112893703c424180cd09a625dc089448da80a1f8c34f43fd87763ffa1d0c06f0cee118c44a433f8cd611ac44a42ff94ee32e2174c263290509c6205945c82d709c417e82fb05e60bfc4258cab1972231c1d080770a4e05ac137833e82d732ac293816b193d082630794f082d732ac1d082e91972149c1fe857b118e1ccc64c848d0fea20f4477849b1966018c2389155082e42642018273041205ac307845d0d55123616382cd00f60544246931f1979126e22c83c1118e1a142bd8073074201a436c86d50fea1fb441e849b08ea490ca2a868302d609cc42b950b0a3a148495a8ce4893732943f683c1118e01a43389475197d0ba61748caa891b32640a68c9688af106c7734271995609c417444478b664e921fec03f193d0ba61d0828391ae32e2138c63119561b6436a82fd05f609c414793312486455431586bb13ae1e5a138ccab050615ec31889dd19ee002c138428386d232ac174863105060ff41d0840919ea32e465e844708ae3314659866b00d20f04909926100ae165c9388cbe88af116442d44478a3a148464c82c9059a115a174c631050632e431889dd05d2312c659861119890ff636c863105fa32ac99883fd0c5602d416382cd263e0e846598cb91932325c463814d088e33143088b1c888f) (ReplayFast.packedGroup 6 0x444789453f8556006c00f85ff0be6107427e84f1080e10e424a876126f10ca61558777003617fc2f985d3123e258c20e846d2a990aae0fc8023003a006c2f585f30d2a1a5c15583290a7e1db42cd82f305fa432c31e892313aa11242c084008b371d840fc82ab065214fc00f937912c618f427f91ac8a7f166c3518777009617fc3a385d31bc2342c6e1853f1bbd166e351859a8db7218c4ea86b88d470ca4155804f03f200ec00d85eb0bfe17cc34b86fd0ba61a8c3e385950e8e0b4c05080ad1a4a1b6c6d742d388220f5c43d8879209a226ca3c82d31a9205648c842d388b60b4c05080ad1a9e34fc84c8d188f8f1a8c19482ab0b2a013c025803b0bfe1d1c6878cfb1a0e147c24e841126bd1b6e15d828f05824b1c3e384d50c791a8e3bb804b1a1a0ca415585950eee07e401d85ff0ba637ac6e2845b08220f5c43c889b01564334a3c8d791be602840568df11a56418c6da4329855616543bb804f009617fc2f986970e8e174c36d83290d4637b46e48d4b1bea116c16943298db6012c00d85f306511b6e155804f009617fc2f987470ba61b6c74e85951e3e3f840ac849d25ce433a36dc7770be63fea351cea71c4e3a2c756851f093a4d7486742d38a3e01a40ac86a2855717cc15582d31bc514fe0ac849d0a3e1b6a169c2ab0eee013c025801b0bfe17cc34b82d30653344405580a11afa49c469742d3a64a37b46888dc91a9637d403480790a3e165c22d86a28557013c0fc804b007617fc34a86970e8e1a1419488c712360aac169886d26124c9429f8d071b8e02ac05080ad21a235cc6928daf20c6373a29fc53f19f6343c466c49d0a3e165c9af453f80f20284056853f0a3e165c36c453f9b6e34b414782ba85a70db434a89630a7d0aae48d832903f2006c2ff85f30dfa0aac0fa841111ee371c2cb8be1119a2e2c4be82ad058236ba155c91b06520db40fd81f90096006c2f585f303ae1bf499282d3270e18f4622897d0b4630bc1608b7b05561db46df42d385a64b1c8aa82bb1d3d246e194877706da07ec0fc804b003617ac2ff85f303ae1bf448d89ad1a1a371420882d301424b1c8aa8d2a85a718f42028c4512fa13b41698c3d0de6303a4d6d309270e374ca888df092371a1419488c70eee0db40fc804b0bd617cc34a86fd123621b4315886308ee25de68680a11a55246e31e86b912fa11dc49b486d803a1a5434b891b206a1cec9bc432986521ddc6ef43298652166e0278d448a7f11cc35c43298eee013c0fc804b0046007400d85ff0be61a5434b86fd12ee131c2458449065214fc2398de08a7f14fc2cd88f71bc1166e37e9387135a18f2194c3290bfe25dc02585d30a3e125c3a38c450b321db42cd46dba5ae433a2cdcfe71d46433c0ac92d68653013c37e85ff0eee25dc26386db09120db40fd81f90096006c2f9886d12c607d41f593371bc20ca44d688cc8653166c4eb864513b615bc6438c130a0e0c341948a7a93b726b463249d7972e15bc5c249ad92fa24da436c40503e90b4e6078bbf16f63144617830d05561ea41b2886d05a525de025801b0bfe17cc3a385d312ee1274867887b209a30f424e81f511ee342c6f0815927b1268e00d801f09b2125421c840092fb1f1426a49778bfe370a4b1c023003a17ac2f986950d2e248c22492c112b714c49bc49558a664de24a2cfc90bde3b6249ccecf03863b5248fccaf009e012c17f8c8d194a325c48f8cbc926740d420e436d8eda0db248fc25f101d0db61b6873703f217ac34a86970dfa1e5c17d893286db1cdc2f586950d2e1bf4342891f0f221e241b3836c923f07e4025801b0eda422c1bc8383285e247a49bc2c11d3d24ce499876d0fc524ce025876d0e6e006c1b6906f070a0e0c525891f85723a7a48dc01d003611bc200848f23350db69518023003a1e541b6929e92331efc22683e48c5b18ac31685cd0f2211cc35f48cd9716191463848a588c642aa240c32d090112963628ae91cf10c7606688cc83570c740d584a48c9f193c9c346e586ee0dd404c44a58dca1c6a089c48302262294252432981e20ca408a491786ea0ad41de42a18dda076c169928b054118de15a8636922345dc2be48fb88ba53ba47cc5bf03692386121869a85430a849df48d78a52159246ac4b30ac5234e8d88406919f46f404d48cd861e4ef2458c0cf019624da0a3c93307ba39140a38e329113087c18348638d72087c35f4855889a17fc34e48259f6e18ac1e68038876f1e24a6085b3121e1aec1d283b70886187c5f48306902319e435c480d8ed611448f5869f294e17f48c584a724b11fa6023867104ca3c1a2f7c27504f63eca09cc5ef027239bc47d8e608bdf04e44fb45e3901a1fa2010c0211abd12061098480898b4274513905d13f50b9684e84af21b5025e29692c10acd008601080ab1aa500864448021012e35841ee8d3710220b943698863075e0d5ca168eeb068d0b961ee8d37012e35840108889102220942628c9905ca178c2f786dd015a35641d78357292e50b41608343046e44da172cd5b0082174c6b2841107ae22c442a82e52952218a42ac8550c1122c643e883d0bd635540568d59075e04041ab8d691aae0cd41319428902320946ad8041098a174c64c87730ec21db46b588110dba178c6b2841107ae21e4056889b1ab24cec0808d689023326438c877300e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16bc66985610a0e278c0648948948f10fc217856509fe159a51cca3901360d6a51cc10b0d0610fc1e683cb006a1bec84d814313ae1ebe53187af1489279e8ce832493af042c4b7842f004600d428684ff01c60c948ce8a3882171a0c085809b0f55271621f80350286279c09f410b92de1a0c21f83c7006a297c08582c70e020d340a1891f138a29f4523874f13ad29f6217802300fe026c34182c70e02247c50587a513fa00d44b7843f069a050c51cc3c713ad2716491809b0d0610bc1e3802305c206e403f89b90f4e26a20dcc2c70e02247c21783c700460b8403f89b91389042e0118035021603a425b8023006a03a437f809b12461a0c3bc85010e6e291c51c89fc821728cc34183c707961ec43d3810b0dfe131c2ae8a44821725bc21783c7004606e45408a7d14fe01fc0854a7f92de10fc01a8a7f0286461449f4a8192de10bc1e3802314ee248c1e38f1712de10fc2178023006a050c1a08f0900fe042c70f918504ce4a8c4e24a7f878e10bc0118a76837325bc21f842f0ac20f341e383cb006a1dd40dc8a7d2042426c9d1813f19b2260c09589f294fb28c406789e883730f341e383cb037129de03f811094db0f341e39414919b00dc01188cd0409293652287b114bd291e5368a4d0f4e291a536c7b10f5229b2525ca6b0f522912521c3cd07964e8a51cc7a5141528ce04d8a0494431eac341460b879a0f1c37b860a93f70f341e386030c161964a2949dd97364e8a4d6ca5f14d61e7c53149638f4a297a115c43f0df208420dcccd32745051e27f80e28137026c1d78923087e0f1c01a874f137e06e41a78349028626e4170814683730ebc3a781b9004600d4070822a83730f1c01584370372258a115c96f137e1d3c1d7843f079a0f1c1e58035135a0d2c0a1822b022233ac9d149ad937e1d3c1d7843f078e00d40a3813f02de08ac709414792de10fc21783c7022227742b2409b935a248c04d89bf078e051c11d8a20828f26fc1e3814713f528863a789b8828f26fc21f83c7006e00d41a481430e9e25bc4dc937f028d285635f828f043927ee3a789b90476514a4fbc441086e27c61ba8f428bdf0f1c6e543778e9e087204dc441078e00ac21b89f1077a0dd41bc83770d7e026c2f789ce93e326b4491803700464e7c3a78139137d066e095819b1aa5276e82d821c935b1d3c491843f079a0f1c1e58035135a0d2c0a189bf12de01e46668e8d1c664e8c1158e87075e052c72249ad8d0626b436c843f006a276c0a1813f14c6297c3cf8a6b13cf160c49f49db8d0626b44b786d90e9e279c4f8834913b527c64b7874f12460f1c1ac82e1137e01e472d8e8c93cf1d3c1e38147075e27761758e0c93b70f1c28089d7822216ec0a34501804600d4070850101d126b626a86f7036a1d3c49183c7006e008c10289ad1373396c6e549ad836a135437b8037004608144dc8923078e4f6a344ca510d12298a1b5cb0d14a10cee1e683c905ee0c9c315886c8223044419d42eb805610dc1b542318dfe131a116c23105d608b24a2c7ab0cae2862499c4fd145517be4a289330bde0a047d049339d8e09dc765492392661a141e389230e3125c64cd83271409258e04a8e0c92671104217869e8f8f1f1c52f4923918e33a248fc7371439246e18780cd0225233612181fc90db297c52c87c78c76266a3d5ca6314be1eb450246d9948a298c3d58a5e8d2b29ac3d18a628d071d3c68b86950d061f1c6df4683853e0bfc34187571c091a0e34186d910da0f242a280f890ef27d48d781a5222d21b634a8dbf0db21f1e0548d828eb3142c4a44731842e18ba362c9711a2d1a561e38dcf004601f468b87310d8a1a5470083c9079a189c1e3841d142a37743088e068d2b37a434a8dbf005642644644731885e1cc43ac86310d2a36fc36281c31a2d1d6634a8dbf005610dc04a817505fe525c7d34757888210bc3ab46958d2a1b663a78d168d8b0f1c1e485451b9d1a8e989929a8d2b02b46f44683878e373a2c0c47500e614cca12436d84ca391a06ec44d01b90da617c88768653112c259841507c10b4e0b98998859b17cc68842ab859a03049bc41f98eda07e415584090eee013c01d85ff0be61d1c6f68dc91a96380424e82d3065237d2169c51f0b324d7a0fcc1f90bfe0b4c6e785ff1b860ca42ff82ab08120da41b688990b36371a1b6c7470d2e17fc025804f03f61ddc15584090b020db445b8dc70b3a31d46e282ab0eee013c00e85ff0be61a5434b874714261df408881591e3224cc3b087588b03387c7448e8708b6147c2ce929b182228fc5218899116e1a0c067855085a70ca415584090eee013c025803b0e8e174c1eb887911360b4c2c086c50d464a6c68746c59d363a64710851f0b3212749af46a39d4a166e22d90cc8b033ac47518e2b119a3aaa169c2ab0812174c01d877707ae21ec8268329009e1d1c16993f31bbe16040ac849d0aae147c6f045819e4a166478e453f9e56167479342d3855610242e9803b0eee0f5c43c889b10f6413419485ff03f2013c011801d003617cc34a86970e8e14fc05080ad28f20b4c2accdf11a5642646da453f883a10246ef853f0db2156428e851f093a11242368f1c8a7f01e45f041f985561ddc0fd81f9009617fc2f985d30652247c29f841d0b82142c28494271d3e45544a7821f131606ec19941118d8a) (ReplayFast.packedGroup 6 0x32e1e480cb0c620f1c27b40db878e0f2420e40cb81b60c6408a802b086e1d3c06582b520b60b361d7821c8197032c28780db0a9219745028723059915263a781150a1e110421780db0d32196c3d586830fa616fc6bf8d1301563792065c74f022a143c11b83cd00560f24065862f0f56426434191470439143e06d8441085e1a646fe83198d1226fa06dc115088210bc1e683c7086e0f2418c879d059a013434a8a0914e20ad41bc869f01b603b430186bd0d961e5206dc441078e10dc11d86512432036a18cc683088210bc1e683c706321a7c303860314da075c38f89e3124e297a18cc683085e008c01584370626042c220842f0d3e008c217811500fe0ad41e3823b0cb20c4c90c87cb0fa608741c185b3051e1e6a189c3bb228d0456531804d076204520d8c1b101e20c6208aca63009a143c15f81150c621e7414f83cd079215243e59017140a297c52c83130dc24f241068a528a93298c02687230a1d0456531804d0a1e152408a85ad0fa50456531804d0a1e152415f8723131e18c4026879d079a0f244ce87cb0dc20c5c80b87170cca242427890a10a16265449880f1036204522d6c723009915261d8804c8a1f0f1c1e484f783ea107450c44d38d3e180a266c04728750846302821081ef0cb407b44a388221fa20d0c6f303410e861e083a087bf18d463d420b841605aa1cec5b50f410dde02083d686e3179c8b5433b8bf22782195c3790c71086e10d85ce864b1134939431f8dea25f218ec46f0b590c6e1bc84cc809b1d1c02642eb829e3e52161c26522310a8601e9540845f01bc726422b807a530a108c05324a1082e136871080070664001420187821eda0cdc12123b9038e22194b2819b1c0c1ef40b5816a3eaa065c3cd07921952026c68301961b6410082f1009a1a540158a6b0416038c06689e3069227cc4b789c50a1625240cd89832656160c84c93e8819b08043ac820b04021a0c34a8a6b09e228dc071809b053e0bfc17887570dc21c241e683c701e20844424884f129642444538901256618c427e8a2b090603343c184a30ad61d2c83782c30d96180c5284211863a24ca071c2f10d2a032c5358379009a0b341de831f12e2278c071863106750806065820114bd082e0658a5e84031a540658a6b01360f341e486e1143208044cd831b0c8a1c6c4838835045e273c80b866529890806178804d0d2a29ac16686e11432084414f8201079a0f244b892c5041608344e7901714b10846178869514d60de402682cd077a0c7c4b889e30c8a038e50889be8197038c28480e309fe0bc434a809b0792032c2698c510e5e28c44f48243066213cc28689a114b628ec4a6830d0ba9032e3a7804d05e2038c19585c5053e0bfc3ab8211079a00ac1e4822b202e032c33084d5043a1b2c8a890708197038c02686f713f62714065896e845700ac21b89da84230cac100c02b086e0802071c2f106560134015843701c6080648b905b06ed038e17882010df21354318850701c6013419586830d2a29ac2e2829f05fe1d5c1e683c90422278c4df89fb0cc2405c4a4899b139e0c3c150421187960f3437c909b085e10fc01a83c902861594108874f137e0b841ce860b0cc2405c11589ef1396286c4b3422b878e169c2d48a511f221bba100c0e314320134178832b0d2a29ac2e2829f05fe1d5c21f842f006e157c100860b04864dfc37b843f079a0f2c01a909b02861d3c20f896e8403051c04d40e38a1e140c01b8023006a08ac4f181b50cb6195c0718201064908ae52286ed145625242a4831d019a213c45384f7267228da085c07f13b5032e21f842f004600d427f850d01c6159c4f3841e809b0b34502804d075e0baa026c3af0e1a1d3c4df8441085e1a7c34a8a6b087e00d409c88cd05c20d240268a4702861104217869f045626fc4b78a2b1292289479480cb06e2042a3d0c43f086e05dc3f3470d8e1a0ebc510470d8d061eac34186d905d710bc011807f05d63a7a34ac6830ef61a544d646fb8e9e3a7a34ac77b05e21a54269c2c709a51a56341869509fe28ac04d83c913c613cc284850d146e28644a48147061e0cc42ea8a588d2b298c3d08a448bab0fbc24d44d3888210fc37d8a1d06921d12161c2c30bba175416a82d685e32814166ca630d061ebc16684ff05e2026c1a6c14706990bc63418389079a0f2c1e482430dee0cc428686951456266c4a48a5909e6426c37583130e1a083451b89f3090603c4162835f10a60bc442488af0fca134c4f183ef128a06d2397ca1f14aa0f44518434d8a122862166c68307121eaa0dcc09b0486051e52883d11455042e21789e7058e06d431883250d06388c3a88e29059a1cba064c8b113b2032449e40cf9456033c4f1409b8d06279404d86951465026e4f2809b0d06042c088ca4b1409042e08583cd078e0f2c4ee85bb0217042c37a811112de248c220842f078e008c21b8779146a29da088c1110216008c01a89b28223042c4b7809b12461a0c21f842f078e008c01a89d7069a050c4fe807f022206e417089b9028e26a43d489b6828f008c01a850d028d27f64eb82c71485275e34189e50d2a042c16386fb143a279404d8683088210bc21b8a0b14121e844fe8a3513ad279604d89e5147228124d9c9b301d12796085896f124610fc21783c700461bd439b891f0ef20b1c17d84f513ca)) (q (ReplayFast.packedGroup 6 0xe20d8c6b512fd06be10b865113a906b63818ea0828f008c1c185de8273008c53392810f2d045e32189d50c79045601e83dd00f504460c888ce821737fc1138d96819f028476640c980c6455423882730412101a04dc0e90a0a0382026c2130d7900de9b78d7e806b37842058dd4806337642058de48057485c83394ca804700ac502804d006a008c52f809b00621a0c3d3803714d5026e31883cd07921b3c37e81150409008e01a86310062026c011850909ee286201ac0310d0600ac0268a050192297c3d38a6b006a1bf401bc91f006e0bfa01ac02b140a013401180310d06032452f87a714d640844c18363034e1cdc01a89e30616026c0678a2b028e28642788a3701e622a4959856b12161e5c4a0838305520e42067c03100460134220842f0d3a4cb2064c0310136008c27f834d004614344a4803109fe28ac01a89e30056090c158899b03b608b201ac03101361a0c011802b009a0f241638701123e281453587a714be13fc28684f30a12252451b8a19028e06e4198899b14b2083415881b08063013401187c30062033c3808139022e032401a83170f3a04441b2810b072504e630783cd078e18c43e3860303ee1822085c86f120603240858034822f00dc0644111804601343dd8a6a819f008c02687bb14d60134011811100560ac414f843708821eec018860f0d72033c154411193c603241b28035062e1e7408886e7073104460d6896e806b008c02687c314bd00c6011804d0f86297c0648023009a1eec3ce83cd07922964535803106ca18c408889e3240223fc48e803505920bf44f9862f0e6a4f1201ac0350099044602680230f7600c431880c914d60d9418b879d00560f341e583c9058e1c0436e872d0e3a23fc485891d12821e041c986a5202a0aa2085c3170f3a1c72064c02b1409008e217802300fe032408b82fe81930134521842f004601fc06440cf84260a5a064c0c9053e01341e683cb05fe033c4e38682819f00ac0268111021604e2064c0c90056033c09cca4d1409033e3ce802b009a110421786f5019e090c08887371029033e01582b1009a1bd401582ff123e0442064c04d079a0f2c1568682806f0abc4df4035879a0f2c4e3402b806a00ac21b8c9b085e008c03f839f043900d6067842f004601fc026843f079a0f2c01a834b028600dc06483bd05e606f409c93a3083e2562064c0cf085e008c03f804d079a0f2c1564037835e013401b842f004601fc067834f01921bfc1e3803501c20f2c26387770c09032601a802301c225944d780c900f2386c70e8cc704c21c6471441bd804600d477841af819e10bc011807f005610dc5814139869e0c9c38c94530271033e1d880ce83530874680812d1b29033e0678683052a06a44b18a4483530a54067829f05fe01340d786ff123e0f341e584370a0e140c27686dd082606a451b85d50ade37820d4c967128617540d481bc852b0a7c17f804d035e1bfc48f8a6a837b0ebc6bb41af806e28aa085c6f5123d033e01b804d078e0f2c515855d0dfe131c1a78500806f01341a78023092e00d4074803729ea10bc03f810b009a00ac4b780cf148a06bc2a581bd1c463c6c7878ef719ae028429f83b522a23af2120c0a11a3106f63ce87c513c6297c37981db062100de026834f0046125c01a80e9085e01fc026810b044a10fc01b834b028607f40ed8241037a25bc20f80cf079a0f2c66893a28483089401b802303fa125c01a80e90482257486e892c8483089401b802303fa032469d41db93c6076c4df422d85ae213441a822c840b0f341e5886d06d600c437e90ba80630f341e480310c4d042e0268441085e008c015843702161e744cd8327054627dc102829f056a426417f807f0d7e1af480e92a3073a0872102c9f7064e026c0268441087e10bc0158437006a0ef41a58143040a084c378829524e205d414c906f012200c435c86510d3908160268327086e11041e683c90d7e1af439b821701da194410282408547013418d85c50b9e0bc44e783750b9e1d3c02689bf05463a047d6834b00f2093c4af45cf8b8a013418d82b5137e0d2c4e783751b56093c4f9437594d61a9c52c42f186ea46a2085c99b009a1a0c1e683cb02161d3c156c165138d042e2178023005610dc1dd82b50215036e0578d728197024419e404d855a0bc402680cb0c161f4c39180db0b9d182e15682f1009a032c21780230b7e01fc29345ad8b5a35c2156c42f08821a7c156874f019618161d982ef01350ab6065874f0a4e0136026899b055a26fa2f7cdb1081636ca2f3c0412319173e2ea8db2867b379418cc0a71a6100c62208023006200ac21b80350792218c41286b88563266c1588a04822b03b42f3404d8b9e1814193860b03ae0cf42f78a63009a1e7410980cb063204544f18a5f140e18c41244297805610dc14b460b8b9e18dc302c35b067b17bc22083cd063207dc382833c8bdf10bc220869f004601fc0658e13012217ba301ca5f0bcf29643198a50840b0f3401b802307960814a5b904a822b196408a45d5948a11f450c45cf819610dc015905b0df517161e683c90e6116b60528d228553273c1548a048a930be42a4431186224cd49a34549860a092214cc02b086e42f40cb821320b50a5e14b82988a1f02446d744f787925312269c2bd0426091a08ac441085e0f341e386f709a5) (q (ReplayFast.packedGroup 6 0x17742f344a58eda212a21bc44d0aaa151c42d4325864a02042f984a5086e12c2252c3250be602042528477293e4aec77c8165226e1ace11e944e8adf02b468344a5864a020435986311d3e46ac2b78d28864b466419284a50a77087414f82ff0a850c968cc84a5053e0bfc8af86b30c6214ec192856f8ade153667c81c31a4914ee252829f05fe457c3598d28894b1294261d19909634d847b08527015e342a252c4a5259e129441983eb0cf23a7c0b2847725763be42619023226e0b6c1d580e52b5206fc0e4849702f616543a78459096214ec6ac8d051b6a36bc2f7854c8a7702b44038d008963192c8ba84b10ec214ea403c0ad210e341c023940307a91d3e2ca874f1f0639dc79e8fcd1f4600fc290815126a11d3e2ca8d0b1b1a357c6ef874f007e14840a892ea894b46642528e9f02ca11dc95d8ef90ffa44da3ffcd3f015a33ea3fec3ab024a56a23e3cd0b1bbe203c6e144a5a3321edc23b8ef925760f040b284c3226e1f1c3fe8d3f094a34146ac8d9b1b0e36d405982630a421f0e3e191ce8ffb02b46808cfb19fa343402183ab05d60c9468347e58f4e2c9a175c40b05d51f1e6d987b708ee059426183c11a8a342c3e2c0690f1a1d3c6c68d5f1b42377c87081cd016614843f687d50f87475442e47b7a3323a7a3d5c25f29151ace3598081010e3a7cad7821c8d6746643e287ab07d602940de8685118e1acc96f94970f6d1ace3e287ab07d602940de80a10d0a231c02c84650cf24eac1d792df1a1a0c94a4b8d0119fa09cc14682890a42341c3598307008e434c67d9023039206fc2ca815b02ee023c3e18d0e8f8b466484187aba3321eac3d7c08704391eae8cc87ab1b1a1ebc68547c38ff61ff43ff8871110a23141eb83f50afa174c307877b22761ae23d7c67927561ebc6af8ddf1b4205443ddc26315791ebea4b92df075e1eba3dbc8e5270214e48a147af85120a3414f82ff11ca49f4a0e47aba332194a3d0cdb3014635da3cbd50d1f99076640381d88f1b00fc01e8f0282c7058c85947839b1a32e422886790f030f34295852d26f241f23b3d3a90066330a3adc16f27a114062b085008eb3166475147578cf243ec9528de90e8e284a088c477051e48e433c844d079a043403987bf0e361c5c0d789d514ce0c1417b9063022108167db82048e9f09a412f8f7a8e97089c6804731805e4a92397c7bb25451c7638b8a668e3701d48fc831a8e33378c6d982271b190bf66f18db31b8636844438d8c85e70bcc17e82491df5008e1e6802312b51c5e18089d5125d1c46090805308961304a5c8a0f0b763fcc04b93288e1b0a3c363470b8a3a457236cc1210db1067620d819c8e0301d438046838b721a0a380c0b9053e05ac02982e10e024bdc2f692bc8e1305440104705a7c6371a240c1c509020722381c12129b504660278d251ab601cc0b7915d0172536c21c94010232047c20f88ce8c6f132427686368e0315d487294588df71144a0f42e58982025c17246f98f1e3afa37ad16709fa4512377d1290dcf1e3c209455588a2155236cc4bb25191b3e17092fd01ca00cc24b954719851af66868d071a064ffc68746b387d6421a353c34502810fb633b83ec8d3f106c8b346958296148475d46898b7e499a341c76f11a917462e885668d0304740bb90c28cff106c28d466182424e0a32dcd2f1e6e37d21d2c3a50f1919661dd85bf2b19039e16d80e68caf174495a46558be20a7c17f8fbf24ca453a31cd2ed02b6163225fc7470c7112b6225847700e60f8c1f284bf0bca12b2328c4c9218d18f63b786398766451a31bd3fb07ed189e22685f10c9642341f0460b9a6217c4697460989ce43b2302c67104ca4092301c67f1085177e3a389751a5917562df84771df24aec93e935a8b9f16940de45c59be2457c6954581875e434a2bbcd21012236722b0c4730ac115be2058d24831314d40c445618a661a0418d455f86fa0c1a2aec29b2999130e2288679079a3b8426145558cf245322a5d27f0abd14fe24b87148a0f34c40058e028a0711542a191708a0311cc81f831a89ef01b492344d18822452a261c7770d3111063388440889309bc812444184ce01a401f88db204a236447188570fee150403d436580b20d9221fc761254910de101821c8047008c2c040978046025a217c0232225109e01184d0883f008c2ef40f5804603d2082c02302090f3601190468797008c40b4049804601221e4c02323910f1e011917e873b008c359439980464daa1c9c02325810d8e01192a0869b008c80c431b8046112201cc02300710aee338950b13fe40920dec34d06c60c6c2bd81bd043a0a3c23b8ef90a860aec15e84fb0752091a1c8cf751ee50dd6291865f0742093c41090b086d702fc9bc41bd837a42d21b2c2810cee22921b1c31b19fd0d367b0831b9aea418418d4331a1d627fcaa5431b9ae6102c8cc8d7f1ade447c18bd0431ad90c4628f85aa861734740538d7085e3534c3b3875b12a6158216bc27529c50b26205910a83cf005c213915703cd0ac624e8552855f4e3484c42ad8a3e165c2aa42a98812175a151c261081e15da14cc8e7298d0a5e11f84c2852b1c2c52b422d8f7a4a8a106d1d7119d04c6459935704760a3c0984209851e11dc27d4205998606bc9bf41dba5ca53a20d6c51b035a14620ded4ad1b0106e601180b900a2) (ReplayFast.packedGroup 6 0x56c1fa8d07089a10548f8933728da1ffa144c2891d3d01968ff80650c150a2608882891a1e087433c8685118e33e43a78d070d46117c3c193ed1a211e0e02384d110f2226c94b84a51a2d1d3e34288c70bd34d3420a801b004a2462144c1110d0a231c33c85e91a0e0a24351c46f0812104468889cd0c3a264c14692ff0c1746c4806872911250a2610e8cf90ad611bc33c8685051234444e6861d051a2044305879d254624fc1d783568c17344446391ef1a2d0a26683804708be18c4268887911364a5c68b87251e0a0a2412383210c1517a60888cf90d0a231c3518409099f1dc4226843f207a47dc2f485fb0952268c26746a38222113422f846f0cf21a14463903d0e3633f40b38fef1a2e4a5c44c8819222e47c467d41118032374c3a786a302221e0a313d1750a3a189a3c1c0190f0302b46d84111803204446ea92430a8d044634288c7003204446eb915f0a8f02ac0de41118a3e165c14784770d0a231c00c86311b3e098c0888dc12612151c0558151013206f40b780208223006433c844d02221a6489a874720a2350a3a7c0191a111ba614f8e9e8d4700642e1d0891a11140e0a881cd257d13ee2e18094886f116c206c59711950fd6208951f110e21e4a198e6a866713bc8094325814a06f217ed0cf11760ac20ebd4fb060d033e0678a3d1f95033e0678e0f014e39d2067c0ad019d006600c81d708ee0bf404084b1053e0a3c17f84fa85fb0c94199840d07ea0fac0fa82fc87eb0fd4206c1d71df211dc14f828f21320bfc04c923900be0e1418383a905790cce00c833309850fd600c8395a0c212c2199c01907d606f40558685118e11640eb8ef9064a043484c85031a02183c4ea862b00ae344436b840f07ea220c43883332a3e341a199c44d23110ace3d08d2883af00648cc821c803300640eb82b306661e0c19984770032020408081651df24aec89b82f905660c941f5843707560b641ca81f5081a14b66d08dc31bbe35143d58db2866719e49d5801901020acc74f91ab1b860e6419283eb03ea10dc9a492df284e0e8c184c289075e0a7c17f8ddf1bd2239419983091a890cce0ac90d3044e357c1998de0886f006404082b31a150e8e1d7934b03ee0fa21ccc28d07460af2159c0190cf21a1446382b3086e0c941cc8019056604040568db9081e11dc34288c71df24aec040913708b236d41ca8daf07560b641f48dbf252e2264438927d22921b3c3ff439985661a1446380190cf20e6421bc4510f010e66192801901020acc08084770d0a231c77c92bb226e0be422c83eb072a07d468383ab05b20fa41cc87ff081b5394ad990c887d31db41ad43999a1a4dcc68b4395a3560062159c679275600640408e9f23561a1446382b3014234ac6929349075e4b7c472828d05120e541848d18872b0104a0482eb1a5a346c199c0bd23090ace19283eb0032020474f91ab03ea4b7c144828d075e4d248d580810d0a231c6838d0d11ca0acc67d8309809e0b8481192fa856711648a4804505d621e467e889b252e4e0468b876d294d089e2cc851f018d03be4b9859a818f127402292d080330c941f5840d003209140fa841d018e1c645bd40c7864a00641f581f52332031c0568d031a2234044438d06818f10348cc83eb064a031c23b92bb1df200641228165226e03bc3ff81f50ffa36bc6c38d0507ba36e46cd814d84c6151a00cc40d018e3be495d8477064a466400c824502ca44dc077d02307560b6c19981c909fe039200cd1990032342c00c80c708ee19e4039917523320c9420692bb1df205943a79137061236cc6a283ab0e3209140cc83c10d0a0f743e2852b0a5a1ddc21b91f7154e2a541cc8a9f0dd20e545544019881a46640638477064a0f0422c87ff0f1a05340568d011a2233f4681840f00321edc68640198032056c0bd91170d46343a00cc14f04ba0734059806d044e010c04c809504e6006c02b87dd0faa00649e088471006225c40e85d305664a5c88b83e901de448a0a6d19908ee19e403991750a3a0f040a647b78eee21920a6cd591a0a366c6c3814d0166098c3e1478d881a46640b280c71df24aec23b86790e9f05bc04a801b089a44dc38d83ab07ca0fa428295a88e9702b46c345e78e963442206c101018f1edc19283eb0cf20a7c06381f50bce4b3c9d583af25be24dc139828d0512089412392e1064206fc072860b06b60d440ad84970ec20d1c8ef803b0e9e10346e1923b26151d3e1f581f505d20fac0fa874f1a01179e8cc832507d6031c0fa829f0cf24eac1d792df126e09cc1448225048e4b84190860b0f1a0ba42f38dc3038617746c642e98142347c49c8d2105d234923c6c3eb03ea34043a7840d1d3a3a14a8f8875037e1fe4ac5474f88b234446868d071a2e4dc486c460b8eda52a2063c29f05fe0c942269061018e44d42f483af25be10fc49b8289048e4b8419090e501c9031e830844d053e0bfc33c93ab075e43ec49b903d254a08942e980c71a16179e3c68d8d1b4235146ef8263039a409c87041e982ce445a063c3250d0a031c2078d110142182a063c459018e028468f8d191a4234ac69a929704c625ac87040c79a0233e422c87470ba60f0403580591a0633ec6868d17039a010c01792970f7e226468788b710561f5c15680c703d115562178306881b38447648ed31dbe3b1420682e88a8f)))) (q (q (ReplayFast.packedGroup 6 0x13c26c80fd0a921b8c4c392bd080213f43e1849481fb10c48b48e350f061252027c22308aa12c405b877308de19e43b080e5244e115411181650dba1a5c218804f01ea45a471a84d90802401c24a404f816e1dcc3b080e5244e1154027822302ca1b743b68697089a513c0f1822d09b2204c20480fc845b182c0f742238cf202dc23786bf10c61db434b87610ee6113422a843101ca489c14f946b051a0a3c17f90cb23621d2c18386dd09ca02fc200849509fa0874147828d01ca51ac0eb860b27e61d641848dc283af0b746f440ff9f8a38fc1ee8eec81eb1b8c2a48249203a084c36140cd81fe16642d18fce816f013c22a8431086a0394913846f0cf21a6c2fe80b7058e0b640f981fb04460d244f880f5236200e411680cd03ae1f141de40ff9faa16747e640cd88de0ec41d784d50b8241bc36980cd0a2a03fc1fc9240845b19e4431874506d60c1a111c0e50d3602dc0fd81f305b20b1c22a8435045a088c17081d78f0a1e2c9bc91b1007202fc24881d685c3115405b822d044624fc1ab42238962088c3e788f90f95088e0da8222845b039434d874f016d088e3e5885103dd02de22a80b70962115405b816508de0d6c1cf83ab0f8907be6df810585da37a207ed3f30a5a1d62074c5e91bd1038663a8c730f4630c205bc0e50d3611bc33c8435053e0bfc05b823905c616b497291b1017e03f49bc809506b20d6c3a186f0817711bc14688e52362041420040b788de19e422a942705820ec41ac893f1429026e8d89211060d013e07282e101c20d6421a84310136013c913846f0cf21a6c05b85fd10c6439c05d909a81c30394170846f0d2e088a05bc46f0cf20394170946706b602dc02680e8816f0394170835b06b20dcca3380e1016e0ea40f7818f0da9026e170804f29b602e4851945906fa439c04d946528c613bc1169065266e208a0fec5fd244e11bc33c8501088a1f5c9bc40e98f8e013c074809b25fa0c7483681fd00520cca3ebc4e30b151f1e00f94ba809b1b8c193804c8f3f1e7c63a42e980ea0ba2378c6f10d7d1f163d58e9e845b0c7411647c3803e550a3dfc46f0f1a293a2f4c5e91c0104e61c281388a9b15344f647ab9df244da3b8c17b1d3d122623786b50ee2122420346a38d4634423b2c7d30f0a1d92026c549009a09223c6c38507021afa3c1c4fd0801013680e804c8ee31bfc85d47599d321d6474d42e388de0b8a3abd457027d1d3e0fb82c08e9746c4204831d2386404a070c04f053e0bfc05b80e101360c74811460b98ea31c43d38c3085bb232468b4223809e550c30540b7809e009c01980b725ca07f416e830711ca088a36ac307236213848d981068c17013c97e92bd01d213bc04d84008bd310446e745ad847246c41a64573851a15ca2c2d391043915d62cf8d788ae748e41bc82b885c70a3491c8379057908b6a2391b1202507be1478a2f08de48e41c280e505c60404039829f05fe07bc3c7820d296a558c9bc41ef809e0e140c8842f28c607cc0f7869b045a0ae21c8d0090721156e06180388ab313aca87454d89d6101a29dc7730d41149e0de80a51a4d03968cc80e4861716b4057830a89e3018c4f684f1080d140e6d784111b71133e0be87910b1912ae1dc924a85131694aaa411188de0a3c2528a2f24720e1495140e582223634072811100323742072c4ab1d3e0a2408880e5199e11bc33c861d097b24bc03244aba7d60392144c0e527d63a7c9f5828885d3515c8cd4289853e0bfc23786790c3a24bc3b88631022214ec6e181c30812264ca4b91b081cb15cc0888d0b05123a7c072844d007e0a24088846f00c60f3428e82e91972377c6d984ab1abe054403d87ed205a4ddc77c894f193644dc0ad885d25da35140588051282112ae08882891b664d549bb42e984c609a47d140e5822203946e142898222342c14f82ff01ca044401f8dc320f20a242f48de0851311346ef82891abe054403d87f3209a1d5a144c29f05fe1054226846f0cf201d438d91750d320f941f0801b0dfe100c311945681cb15cc0888d0b0222378c6ef80e51b663a7c9bb894f02de36842818d5e81cb04446f185dd1bbe0f3c9c8821d20f21f1c1448d4508120484072936324f2125c6af815101b103960889391043a048418e8cb908de0ebc9c18937037e091c190897901ca15d425e84ab2b2a43c2144c5dd06ee21f4417821d008e0ebc49b8da1044a1b52088c573003204446c58d010e9634049c895cc8223044414482e9099d129623784a4899f1a9405680a10ab2018c69544a5851e0f34517858524710ba62938e9f051202842a68527051204441748d250d0a231c20a84ce85d30a7c318803f079e1044268887911361294696859b1a6a0ba41128f04894b02ac68e855b0b46129469a455b807e13440558d1d10f6413423784dd0b6a4b6c68d89f50cc234622a6c5271d3e149c1448111014211bc34288c71a5e45b43b8861d051a1534204899325fe46c4806855a8a4f0a2401f811108de1a1446380630c16165c28f9391015a149c77c894f193644dc0ad816f1b363564131815110ba01ec3ff87f3023e0b6c82690c501c91a8e0568db88c170a2408893910c1602b49a785268c1702b46db4289851234321fac4c90af10a26088828907ea4fac68843f582220a24031909909624d3c687859708b6253c0b78cfd1a0a) (q (ReplayFast.packedGroup 6 0x3b423980e50d0a00640118127005a0a3c08682c1042e18b411c820c805b008c00c81fd0046039405d841d0032048c01680f50d0a049c08b81e301da04042da821c820323b408086b5057903d60ff81b50c8503b6072808103f202ec0768451207903b634280190046049c08b81cb044e11dc0f886790a921b8c95180f5065a008c20e80e50d0a006409381170ee6078c33c86b901da081436b81fa844f006401180cf0397008c0728123083a072c01181f101ca107409180bb04661a1400c8127022e078c01688ed01da1b5c3668205098e403c2ca85c10d0a00640118127073249f40fe8517099237448448c2f189a1e9c11341f183e207e68d580e483e302ec00c802303e210743218dd683e302ec34280190046049c08b80e5289e432a05dc6850032008c093811701ca19e42f585ff0bfa1a5c05d85010246107450b41ef927e0dec35d410198a2040430540bb81ca008c3428019024e045c05d8697049206be33c8477079a1c7436d41018f5230ba05dc6850032008c093811701ca048c2ff841d02021ddc05d41018d0a00640118127022e04041cc92a282031a1400c8023024e045c0728101046606bc0fc86790db61aec21e828d24fa08cc0f882390d0a049c21381be820303940408101126d049e4638cec822f008c33c811708e6049c3c486db2695049e952828503de045c34d867908e627c4011844d083a115421880e50bfa1b6c26a878f26f2558c26b812709620ad60bd9244824f11cc080828f021a275418282f7024e233c2c18518850b008c22a81ef00320b3406741ef83de1a6a116c5b5225d07be07285fd0bd6045c1168073004611cc33c85010db61c5c0f784550f1e0a14258817b058e07dc938802705690b1e116867901ca045c23980230db61e3c0f7871702f60b1c16c9162858f1f1c15ac13f068e0d4a142c023021a06bc160422d8d3608b40728023003207dc9528455019e52a410e42498102033a116d2a508aa24da083c4db020d045e1168117254a115412483b30961092611692a508aa12c408b80e50032008c11692a5285a11541f482d922c6033a116c1170d364a9422a822d04920b048cf821c8493008c0d7810d043908b60728117254a115408083bb074624da113ce931d1e3a4428f92a8840f1d0436e848f0916145a0fecff51d2e028476e4117822e1a6a0fdc4e7221107963518ff0824710248b381f4822f039404080190046048c07285ff1bae079420e8679019e11dc0fd804d1df2045a0fdc0230cf250b438b86db127e006409180e5019e0d4c16c87ab0961079607285fd09aa06d40118679285a1b6c49f8352824703948d5802303ea1074a1686790d361b6c952845108aa048c0e5c1010177170405d8c44824724fc16682c103ee0d4a05bc4d5016d00b674a81c31fb5008e0728685004600b41b393ed08de19e430e892f102217cc8b6922725461cbc27a87bd03961d9411e820709ca234a016c02326ae0392011c0230cf241f4011868506ce00b407285fd244e3ba44198122805b03942fe8451244e11bc33c829f254a0bfc3af8ee31dd24de44a9802d22dd02ee05d8249044e54047b441118ec20d0c1a9402f98e21e7c63940238cf2008c0f2869c8047044401780e503ca07f401141e588aa044425881e50b6a00ba0f2c67903ca1a740fd81fd810203920fdc0e503ca0444017802382ca008c74f41ef8a6225520f2c455022212c407281e5022211540b2802f0862489c237869b0ee61d8436e84e303dd079622a811103ca12c20f9c2d903e607ec2aa41e581ca00bc088845502ca07943c7937909c611bc21881ef8ee2162a0f2c43108de19e443191bf0d7e44bc142411181ca00bc14f82ff03ca04442da858483cb01c422a919b0ac2256c81e4111805e11bc33c829f05fe03949138111087e40f495284a526f217f40fe84e30a6214043c68589005a009424a8489043a0ebc0bb92e5056d0446072802f053e0bfc2c2843108de489c088869b28d61dcc3b086dd09c653ec2c584cf20d1044633c869702220b4c8c2834505550446218846f0222218c8df85890f1a4d24a234111875e1e443c7834706ad03a6022804119f5013e237939c805f0394040811102ca013c074802f1fde11bc0f2806303de0da427d41ef88de0eac8b141e59d3e044601780e5009e3fbc9528111075e020410e40bb872207947b6402f81ca0204027802f01d202ec7f781ee81d30394913867900ea46748cd85370a720594a2b93790a7502ee02786790d3a00bc072804f0cf202ec3b081f905e61cc49bc919b092603a403187bf07925122113c5a10b323d9a074c0e503f24b2474f40bb809e4a92017c0e5009e3fbc913829f235610fc81e92a502220bfc9bc85fd03f20ba496484d9017600b4222802f23c603a411340bba44e11bc33c903d0bfa0ba421f9379254a3fbc8cd9183092602ec1fd834d058102ee237867926f213640fc9013005208b435f828d01760d1c16c8350849316a47ba859d1edd08b6951893f033e15ca113c21d05ba37cc6e18f2521a63d3a05bc2430581013e072846f0cf202dc3b086970eda013c1a7906f03fe218c35f8327056a0922027c0b70eda115433c804f25461efc1718e9e8447370c6f08ddf044e351207ecfdd0b323f7a027c46f0cf202dc34b87610ee6115421880e5244e218c11181650dba) (ReplayFast.packedGroup 6 0x4c48cc8e991d0a147c1df8e6700de03f2066c131004603c405f80cd077e08e40b78da100d21df43ce801904be03f428e814106fe2fd211cc3bf00d2090c6d080fd88ce19dc13b8238819b03c47ee80fd01e202fc09880230a3e3ebc0668fd9042f19dc13b917b1089033623880630efa19dc8424023849203c401180cd233239da066c0f1042e008c7e680cd026202fc7d1851f1f8e3f2c233877d0cee4ffc8bd88751186239c2bc857d26821ab41f7815b04e60ddc04c85d32275090ea3485231e8d08e6a9d8f70804702fc09882ff042e1df43ce801925be008c9d9841d03ea314210bc2ff01e204c43be80bf00c611c410b80cd1f9a147c84286771f45085e23880630efa1e7400c8bef293a1e648cc82170eb2399c74c86770a3e421210bc3b5286a2fd41978079020d008e96f828b050e525c4c58023060d06ae82f91a481e7525c5f740f182621df405f879d003216740d580f1042e1e6489e879327660c0c1ae81790da61cb451784e70b7603ca10bc21701e1072e23880630b3a119c3be889f112e4ae447788910c1e3dc4203842907e903c60d58131017e1e7400c80f10f324ecc0bc8a2f015a466484386bd112e166a079c79d050a30746048b5318c20e2c162827704f21c3c07987da81e30ba40d58131017e1df42ce8c750396466405690871a1a314428f93750a16142427e841d255229ec6438c5f0c6203c20e5c46700c611c40e582e320b6183c23f827308121abc4a7840111d6056c26488c50afd085ead08130835704c405f879d00320b3417480470356114411c95a10f3250143f193b302f21a6451785d30bde085a11cc1ab026216743be80bf0f3a0064ac9956b0fc64ecc17082bf048616ec4334217a846166a0d5c2cd05d2011c05f879d003206ac10b8799276605e451785ef0b36226466082e0842f06ac16682e9026202fc3be8db514ca46646828d9b0a3e0efc2338677282e06cc13991550bdd06ae3ce801903564ecc96f41ab85d204c43be821681e303c40d5421794ca0efc233919925be2fd4139821704723432174c249026202fc00c877d0f3a36746e282e9078229a46e082f3a7664552174c51f0cee01bc2ce84670efa08b40d992e904e6230c47391550af23b5c9a042e3a572183c0e542e18f321f8c9d98179289a0262166c223017e466468091990d0a231c02f8d04858f017c05f42bb891a2fd2111c1310efa1e7400c81a304450ad62048a010bdd04c612e8019026246640ebc0ad1a2904c600c81311bcd017e96f828b050e0ebc160807326924b9489b805f227650b41a6876106d504c612480bf05fe00640988dcd008e03bc6de919900320ebc96f82c1050e0a2c0eb8eb5292e40344c58023a26e017ca16913b0ec2008c49541d7858208946d58dff039a098ca4b8bef226e376c89d840b262d04c605f8019056a36f48cc879d00320ebc96f82c127660aec31884110b3622644388d150f3a00641bb93670ba61a6c0f181d70262142c6cb87672ac90aee6cb949f1bfd0ad600c8dcc844f19dc1139318817f466405f428598ea55ac61841af8b7606ba05fce9f233202fa12ec0191bcd02fe05f824988a21ddca53897a844f23c435640ef882203bc26840bf844e342c1138de11bbe089c6e183bf0f3a0a7c17f80bf0032147c6c68de708ce4b7c13994171b41089e1138d071a1a343c1df80191a2a1df467c806b00323454ad692df04e608e611682338cee340a116d2e92855089e3ce8019014234cc696877d00324b7c9d9822397ea085e03c8b26841b47846c240b7a332006405b8e9f040b11341d7848d10a206d4a5440b7817e02da0fccc4f185e1e8c62840b79d3e00641d7869b28961e4c42886f7016d02fe04080be83ef2fc43d38bac83af182c0eb87b10f52321a0ebc60b18721e9461a40bf817e3a7a0cfc4d907fd02fe05f95af0eee02fc0cf914510aa1ce4895419f833e049c1d780bf0032067c94382bd0582078c119827303ae0a741bd8381028207dc68581f71b86378c6af81f902a24ee20fcc069077e37846ef8de71b42088ca4d84670cee0f7c91941f783f2341c6868d1119f607dc68a41f9814234cc6958d2f1a3234940fbc41126e9067e1d78019057a0b04119829d06f6067a098cc2f189a1e9c628412782421d9a083cb230fca2b92072c7990f260bd4365872a817f020474f869b01020ebc05f81f706b502fe1d78936817716ccaac402d89ae07e2011c0bf24fa041a00cc0e5005a02ec01186850032049c09893690be612c4359924a83ff11cc37c41fd84ca0cc20fdc25d0b250436036810c83f311d415a41f188da111a0f2c2650575072e23884f0837301d40dc41af883220a20cbc04510ed045e35287b8821b0efc881410188321a3a07ac30f093503b6035833e819f10bc0cb40bb8032008c01680e526d20132016c6850032008c09381170eda00b2026c5c31ba100b6072808101ca46ac07286850032008c0938117017601cc02680ed0059013601186850032049c08b80bb019e0394016c02d041211dc18f8679083a07940268642819f1a5c0d740bb8032008c05d80ce81db19e42f585fd0d2e140205dc2cd005b039404080e5235600b400c8023083a033c0f280e50d0a00640118127022e02ec07680f50c8623b42a486e3042e261c94392bd0962264435a822c81eb432c0f1944e805b))) (q (ReplayFast.packedGroup 6 0x78e25881e303a604120f1c41b0962078c02985f90c4a0f94254842d1d3e059408287230b7e081c097865d046a262c89b80990dca1f340d894be83c712c408b8165020a16fc0f1844b26ca179417841e3820a059474f8d45036a106c10284a903c6081e17c81250c1108160b28e9f036a3b9c09281e3a496342c6e88ddf03c6379a0fcd1291dcd06ee4cf81ba83c7147c03492310fda43820ddc7870fa106d6135826d1cb9045e6db8de1014e045c6f0906101e9069e20a9155065241644f641179b8e024469640fd8832047427090ec81eb02b468740f1872613a43e4873f040e0c6a070c76f10c902de14f816b103500be34288c7005e206c066402f81e203843ce80cd005e02dc83080f10d461df400c87e3089a1bd41228b9701ea321c31d86410c8a320c63e8c51082a4e1a07ac77d0f3a03d40f183eb270e50da070c0cd20c2038205bc0cd20c200642ce81a70efa03c4085402f8d0a231c066802f03ee192a017c0f10b3a0064017877d034e033483084b10d0a231c066879d00321bd405b82450d4606d408b956b07560e7c0dd8c87172e03f44a7863b289a4e1c64141178d461e7400c88510f324ecc170830122aa415c0eb81170c2230cc3d68c8083af1e0468441b581ca06d4644402f81e2167401740e18032042a017c0cd072a0384017410b83ae36f2070c685118e03343ce80190dea02dc1228dff01c255ac9d98dbd02162db2070c685118e038442883ab073e06eca1680fd963644da070c44d0f3a078c27985090bf64cdc26a8ddb081e07e2017c0cd0f3a00640d380e10ef60eac07e802e836b0f3c0da850d09fe13cc6098a7b18be319c376891a834f1e7463a956b0fc6069a07ac0e5036a143427f84f3182629ec62f80f518cd07de89687d883c713fc28483e081c31e7407081a781ca219a0b0d5cf1a2903c62ce80cd0f3a006407881a70efa05842e084b30441069e07880cd0032418485f40fd89aa432c2fd869a81e3033400c859d0d0a231c078877d02c21bd440d879d075e4b7c1608213040a03f43b086b125c2069cad4829c834f4b7c1d782c10426091c1908107a7620d42078c0cd0032041c31880f0820f0ebc16080cd20c20064226879d091a08140f18107034e01e468a41a78f3a07dc15d40fda36e066c12340f18d0a231c40d8dfe81c711443bb93ab294e152a066d1990047008c6f080231a1e02ac0098d7b0047466401180130961008e07180cd004603c49d5867b0cfa19a4228879d0032123414f82ff0b4209743be846701fa29941df8d5f0a46057c48840fd92a61bea071c023019a004c3ce85c1034e006410780e30efa168407e40e38b4200647fe8fd3071e386428f801908aa4b3c791815529ae0bf445a85d3205a1a6c34e91fb0ee63d34071834b15c5083e2d0879d1f8e3f941c7877d0509069e009879d0b8203342d08023003205843be825c82c31e741428c7507121f8c9d9886711c20ae2098c26325a503c60118dc2819b004c0118d76809350143c987410635008e00984c3233204c407880cd0046004c024845b0b3a15ec00c93ab0cfa19ec68a877d118233ec19b89530df633f2024c0190092394a098c0cd221e004c10e40f1804603348878d06819b008c009879d00321704066859d0f3a03c409891991a2903c62ce879d037a03c43be82f318e904c63be80fd98ea0a143cc8385034e2d4a066c59d0f3a02fc3be8c75050a1e6489e956b0f261f8c1c2886716a603940d3935716a615ec68e80cd02c502fe05f8d8081e3466472940bf814a34ca011c01300ee02fc07881310962006401180ab009301cc2bd81bd00c611c407e859b081210446be933713da253c8aa8c9b02061364444900d0092472a07ec47100c61df422d859d01f904c60098111815635ca07ec89703964ae444882730c1e28bc979840681e3004c1b040bf8b3a004c3ce80190b8202fc3be8c75050a1e6489e956b0f261f8c9d9830306020d741c28c1d10ce1b4c3688c7318122d4c16280e501e228bc0de84e70c5e0e340b0815f18c231bc9da870f041e537a078c59d0efa31d41c28b530af64d5c066816301563472066c6d10d960bd4ac780b905ce044205fc0130032008e0558d80802709240118de1017e004c5ff80231b8e03347528bff00323abc2d195ad077e4d54735803500de19dc9ba92610e163892066c0ad017e008c0098db70d0a231c040c16f075e4b7c98395a9051649f2009c023017e02047ef8ff91e9251a47fc83bf23323a6c0208fb90032400c8cc8e9b02a203347e7806d04be19dc03d87f50fda20f4816885711e6223c009905f25d903368cc8e9b0032400c67892df00be3ee413995071f25020601191991a1e02b40118da501021174011879d003219dc0668dc7077e010409883af25be03c49d980fd17ea098c6c840fd8efe03f2098c0691faa3e1c79f8263205d03f60cc87a70f5203f41ee807917e22f842868a79062a043a07ec7bb1b2103c66c882631759033634288c700460b1c6db4081804600646fc40238046516c066402381020efc098802301e2088c8cc8e371cce01b429180fc81030334098802301e2119c3be80bf010248ac9048345044e0aaca4740818262008c07884670efa08e47428081044d08e60788f410262008c291806d1f5e097c4de80fc844f3e2c7d78277044d0336066802301e2) (q (ReplayFast.packedGroup 6 0x236481285431b910bc639184190f96194499b41198232341a174c41923fa137403382e78b6a1c8c87683a524f9046608c82ff015602846b98d891a4a0ebc1738dcd08ba0ba407992df058237046ce8273051640341e0867704c6073491290f30a3e371a174c2e71b9a00fc6e482f105d2098c6ce42e9875e0ba2178c45d0fda1fbc44888991e6e371c2cb851f253610249cc930885d3438403d8d4102a2356c0b7875b2b524c1c1a0902285cf00649c8915f2486372c6e08dc903ea52441e084411b390b8e139872485971d1c189411985fe0b2c68380ab014235cc08c94ab075e04a4a72873d27620af2165c7b51a0e02846b98d4105963672170c26704550b2e17f8d2524923734165805f1b950b363be9084859719dc01e815900d228b47c687ed0ba651ac5f78dc11e6e1c120d2c0b3008a14840a582fd219e2de40d2907a858f1e74007418d831a1632162c26f2a5e4b4a15dc5990a3e1d4482842b9a42a0ace3f68a2c8557165c188429988be023c450847e850b40c48704279807e20c213ac167222e22fc156426b88b2102ca0193f684d305643a890e104561fcc21495c6847b485446c955a846308c437f95be846b15a487792dc81af14840599117216e155c06980d707360c3c43086132585083e1d5839f060d067e22180bb14ad045e290851f1e89040601f826900f5003e0078dbb020241840cf4101801e143c007810106163f1c04882b28203067c830800f1b7e08d408b800f1b7e067c6d78db3041e0bfc080911f1b0e50e48244101876616fc28194bf228e1cdc42f83b3228e1d1c39181011126361c11280470bc20db46cd420f841e08d61138db4841f16fc1d98db30b2e083c987907f17fe3c3479d814f1625083e88f83bf1b66165c28f83b3215216fc22d820f297e1dec0e2815b0afa230c438920f20923dda107c41d0c0e566c62141bba42a21d20cfc4b1041e045c0cf845b001e36fc2df8227037639e42cb82ef1ce6105411a8e1d1d3e253c99b815b02de13244658e308377003c6df85bf041e045c0cf845b0376105411a87ff1d3e253c99b8db502b605bc26485972222356211ac41523e2014409086d9097626c421683e70a36009c86b84028377003c0dd420f801e341408b819f001e36fc0dd80e100d236fc1d981990b7e075c83f8db5195a32a415387ff0a3e165c10786a3228e1d1ca679050841f165c28f83c108b6103c61881b30b560e5c337866d093e126486a41bb85de36ba0cfc00f1b6503c620a8a00809710b421c885a801f012c078800f01b603c40258dc2801f003c02580f1044e373a025c091067a003c1779345033e012c0488d350616003c0788091033e18f412286071a3e083c69741b59aaa54546cb419f814e012e048833d0122012c15941418bc254dc90b40cb8cd600aa025cde9001e18f4048800f01e23a7c797804b0469003e078800f1b96032c007c0f1028237140cf800f028203c406d81170a3e003c2cb814101e2116c0da930f1b9e362413581bb1b3a19c411e8dc122aa09cc883883b107a231444f939904bb102494d423d97fe356c0368caf0a3e116c11e84ab1b9908f61e084bf14c106ee12286070375088e26480c8837736241078dc8828305040cfd11f03690506048950d001e045c28f809108b6029c68f82231a41003e0788dc301221e5c0488d29036a0974025811701220efc0078da0820318742378ec1083203f43918101033e0c7432e823d0bee06ea007c46900d6147c3388261241e09d442c87fb21e620f400789d3011e0cd40ad81672a124aac0a0425d812234a408b84690a3e36341118da0846b1c6412286072b362e3a111c5e1077e487a103c7d306f21f220dac1b501e202b41778d06836b03c41778dc281e341840da80f102cb02b468940f1a0c203c425841058b2e15d2078c105036a045c2df80f102ca106c0568d0104d64c920b2c0f1048a02b42f38d0104d62daa078c5bf00a603c411185f90836189439183e5095204bc32e842d040e08d474f8165226e262c1d381b10131088e111844b27ba12cc99385d308b602b46848cfd0782148c90f8d02848f4a6c70482ac844716fc22d8223081202b46848d0d0782165c28f8a3f04872ab49304223815a34243518d0d081e165c62240f18b7e105407885f90676189439180fd085a10cc25c84a9025e19741b8823d046a18740dd82fb07664502078ce9f00a610542388063059627b407884310486088c25d859120b2416a078c073082a014c1f283e30c0203c20d8c7d303621f42121d33709c213644f682cb0b7e0ecc12180c302de45549788221024a2222121d33709b227b4165806300e6439c97b82430c51089e2de83b32b2d088e23784150b7e47c425d8121063a10cc28d89150e4e026a0dacde520c206d2078c2cb01e106d61ca81b501c237a20dac1b5072a089c1114243938e569a113cde91a16377c13682271d3d08e6233920d0531089e36c8d4502b2438481486d91a8a16fc20a83b3266e36848478f8d0e8e174c3e984ed0b21088e08b8395036a1b646858dd11bbe3514034826d21c21fb4a9693e283c74cdc9b684d9138d06d683081e3048a1c640da8b6a844305c41a0814081e311c4031933713da32dc27484ef0b8e03c40d6420f8bb64c520f1d061041e078a0ddc5bf0dba06ec04d420f882e3a7c102c9891401) (ReplayFast.packedGroup 6 0x53c447388eb118a0c246878da51ac6099c911411d9bee359c2068d4c81e714f49a780f30431039625d831a8183418407282ff02c2037c08e80c1014234c469781291a3605446908267157904a605081450252347a0a2c0a11a42099c3808d1902b22af2094c0a11a4219c4198821c8183087406f8cf91a2634440608cfd1a0604a468093490732105402741298ce2148422f806b1916323c1d782650bb618140e681e511b2237446f8273011a415435b8857105a413412c8009078a0f0c0f5833506724974167830d044a0d5487187471a2e168c2a881a10de60b52060c0df1a22344c1d7853d00ea340c0948d010182105417d824b063a18040b881f306b61de41a28350825319c4094845f1916323c13285db0c0a07340f288d911ba023482a8891105a096419a82d31a1e165c28f84f90afa00241e283c30e6a4ac40f58861145221a41688cfa823302946be40258232009208ec01902c1039683082ff043a0394352802481cb047417f80a11922325410e83af028a346c07280b71a620cec68f87490c4a067468c8d21092e0b74134c26704d10cee3358151015600fc137899700f604ee3a887530e9a1fb409d952e81cb047417f80a1028a346c6968597043a34bc0728d310cd60cec68c8d2104ce08ac15082dd0b7e26d219dc1510cd60ccc36c8d1e866700fc13795e30891039605081451a3646d468c841522ce028469086771a5a147c2cb821d075e02ac3528d1f063e0b74131877d054240ec82889c3134e4a9c07289c0828b02840a28417016e34c4ac0866b0142087435283331a3208ac11082dc866701d410e83af0d4a014405c863f280205b480682bf10fe107a0a2c21d014234b40348d2f028a34c433583331a3e1c0468c8159007a348451682670fda255c9e943338cd60cc6224826f11c61fdc0fed0e1145234620a2c0a11a5a11740a287f122ce451468c8409092e056415541458142348410e8d2d0d4a347c1988d1902b20c7c16e81a304c62b0a08ec2ff0d4a0874012821d19f2343c08e8cfd082a051467d91b702421b6468992d51a0634040958d16828b059c28f859708ba09d488b87471032230c2be89050ef648bc68b40118cd6004208ecd0f043a33e417f86a5023a02dc689866b1a060a041108d170ea23dc40fe88e71a0222dc29f862482770f141e1814480230a0413281cd21e60044815411d843a343c67c806b08ba1a9468883310666344c3358d030502079468080c11a2e068c3be8a69045903060298075075e4b542df83b9023a0714a09830725ca439c0e880c10276436c3ae83568667343c28f859719f201ac22e86a5082a459c681831f0cee0a0468b81a30efa3dc411688eb13a2231443f86b10af246c414e84c9043e1012198ca2904390c9e69880a11a250c463f5830881e745549aa847100e603cc963836f06210c6e5f7812529b9019e22680672311030e238806300e64cdc2038417258e18341b786d727420c6c06183db00710c469d0917480cf11342fd8310804b009420a846d269a13742da90ff0036019c82b862907ca1b4421895850b1205f43ca95a324fa26ea18fd2630e4a41dc49a42218626088432c4025882e11b49a684dd0b6a019c012817d1efe026a0a2c8f5140621ac1cb412b839a099428f859708ba1d440f6877d11b2237c82a8891209a4b2c2be812b0559024e33b9107285209cc19a80930132009c0a24311a3161c6a0fbc41b03ee189a187c415266d0c2622d8597283508863ae8221280210c4184402588da16d49a684dd2b0a006c012898117cd07e61d785b524d106b62df83bb08361c8ca5f878b0f0a07e42f281ad023a49f4806861f240d07e61dd94bf0f0a1e2c391841b2942197408e861703f10c2600f911c825f11cc11d8ec10c4a04bc89484ed0dcd09d60a7827486030bec3ae87690bda436ca2b912909b24d4a125c2fb0bda1804a2b87570d4e092a17dc41500a651ac1f2804f0862088217ac173041314d48c286a70182436c29a82210a22461208cc415063a11bc2da84dd21fe133c311927d0dde4d8a06fc46f0c3a037c25e4065a7da0192045c1190116117410482f51b3a19dc4558bff1ab6367417d827300fa006cade808285eb046404582091b3a349422e867705020bd46ad88ab05f7148488f95e51b1235040e68265029e0bea17acd2505021a9488f8d892332372c0fe81e50e8e37241d78357057a0b041a082370539082622e8d730b4a0bd40058d9d1b8219dc4a7815b0602356c0a586b7112e082499b8305881251e2181c209266d0c0617a800b1b82455413980631ae651846e388ab0a3e367433b845d1b3a579488f8d411b120554180425d8b2e253c0ad911711962074264889d04ba4cda180c1cd04ca0bee4ab90f2841311c403184e109ba13ea045c11905fe08246e68d250032117c6e582fb1ab6148403e911f2bca00ec6c48d411b3a053c0598671039a09944ab90fd011643ca17dc2ff023208246e682f51b3a447c6c480191b960ebc03e81ef0076372492e8a2303c90bd669280a51ae507be1d7808305820e64218959880cb187423791ff00ca47bc013828d03de24bc35d844326850bce9c691fe841337346ce80191c5e42649c88dcb00ae37041e08459041236241798dc7030a356c92f95e51a810bce00c8dcb1b3a08246c4826527223704338806f27c6))))) (q (q (q (ReplayFast.packedGroup 6 0x1760a8852108b20f0401f826f00f61fb490a8daa80b7016c02f8d9680b705441d783c100b651540bd927105360a2c02b8dab288a473c0598d4e80b700fc226806908b237e46d5826300f61fb43f793e3113219a487d91211c0e37fc2079296801b01d417f800d1e6e0f04a4d805b1ac637dca97813111b21fb46c88da504ce423c08a87472956352202dc3c100ba014c36c813b00b6106c11d85f92afe0744a3583e5051610b489b405b82a2165c03483c100b6103c6d38dfd04ce04f209dcd571ace34dc8f0826702571fb408a405d8b2e01a402e8151025636146ca91e104ce1fb409e803b00f504ae0a8803f026204ac6d44131807e0544162405d9aaa355c0108d67007e4784159405b8b2e23ec9c281b2801b01d417f8f3700d211641e08075010e0bfca4d800d016e196c308840f1b4a19dc930923305c637ea006d49b089a0ebc05b800d22ce451437a9006801b165c1e0800d23c21fb444b81451aca364c0a8803f271d00362cb806908b20f046538ca31aae369c6c281510c22103c0a2803f24c2226444f88970cd219cc33a87ef116e20643ef888121f601eca5893bb231e36b40ee86e1001a016c02e84cb0e261b249768615224d04ae8f08130822f345467e813b1a2605b41e08d152a5e22d444b88d90b2e05146888d03022e340467986250a7e345a08bc2650256045caa5413b99fa04ec0b6cf371a1d04ee03683c110363444207812f846606ca08fc2ff0101045e1658d16811b01d417f8d09011a151c00c8dd9213238bc921915f2496009c0ad816f022e375c6ae8d9f02a2099c338885d0666350c6c5811f27510236684807505fe376c0468d5d0a8e01d417f8199075e04bc6ec8d9f0276362c029816d0b2e3cdc6ea416d84ce05440348957027b19ac290952f055223ea09dc2670cd6054465a8cb1007e265c09d8a2c825f367c33b805f02a2362c01f826300f61fd441e910704e64b7a046cd090102151a03ad06105fe01d400c808d0b860f0422c821d025e16542d1847d0b2e0b7409e80a11a3634c4696852107fa34843a3921511b2423a09ec3c119f233f46898d0f046a14848d08882825f087422c83c1003204bc03480a11a3634c42908151075e34841338671242a22543f688b5026e045451694b1066a346401f874729fa347a097c21d003233e467e8d1300d604f40b683af1a0616d483f812f19f605a4680416d8a4200646898459078234442078242827b00646898cfd19f2087468783af027a06b416e875104ea33ec02884bb024226c49168bdd12c206fc019842d019f1e34067413d99f201ac68983c11a22103c55681b2811b01d417f808d0b86028410e813d03f234b209ec019014234c410e84590782147c6908267242a1fb40fe40bd916a4854690408d9a12087404685a30b2e0b744868d0e811b087467c845f00d605c4ad7821d1a0202340fc8d0e811b340c0e680191a2609943388cf900d6117c10e81710782147c97492b721e6230c41e8273011a09642be8335075e1dec1c382bf201a02f40b6813c82e30f0400c8d131a22103c23f889902e2340c33892e905ea343a0b8c0191a22344c68088db1a0501d617f949900ea05c40b081a1043a013405083c11a3634c4a9787ed03da16542d1847d0b2e0b7469681f31a5e074c0ce8d191a3e09bc87041f387821484034866b0856207410088e711061844909918f0d520034264877b0c7107b61e0952f116a225c050821d028a52c469781eb8e8e1d4418982dc834305c4a4c821d009a028468d852102a207ac69781a10b460b74108831e83d7510c6908d1f03730e84131803f23cd06860a88521192232541e080690c22103c0a292610b56226444b86730cea19dc45b8819110252c49dd83f10dd60034241886925da449c430839a82e3526468a8cf91a1233f40358521043a05c468982011106085468881a10b4611f42cb82dd0ad24b7468787230c1e132420d82e7046e19920d0ccf900d614841008883042a344447383c101da20fc400866b043a016447d84091a060a04a85808f0d5a34040ad81670ef608ec31285f91a1e18dc2da858c82e3087468a949902e2168c16e8211016e0c7a0b8cd0919f201e405b8d10828b103ca3c407585fe01d40fc821c81833444308840f06ca340a03ac21d08f252640b0804d0782030403480a11a5a147c5148d1902b200f403a8d3125ea1fb45168d2080eb165c1e08075028a34bc0fb8d2123c222d20a2c51f0b2e0f042079261025319dc69040c182c233e4687806b0b2e147c03c8d111036344c335820111ce088468182dd05023dc203cc215081e494a033c08b20c2022c06093910116030417f806700f103ce689800319fd01e603c84150605019e04580c100c6518406082ff00f242fc03c828902521174033841501e6000c67f8d7b1a7235bc0a2851f007a48d4516406788e2105499b84d900cd051629e861b02b234e2094c0630e0206e4819821881ff343c0558d7a81e72aec68940798a7a4d3c5f7935522aa253c17c815b01ca030c26480791a9e37e421b8d6880f314f49a7935522aa2fbc17c80e5018613244a7815b04e61174079811d0252105409292d513da03fc30794f111ce23ac4b488c503da0c2403c8d0e82534d3c9aa894f02b614f45f780e522aa0be406184c908ba03cc08e866b04e6526c20a89ed0c1e) (q (ReplayFast.packedGroup 6 0x4a5468041179a12367c6eb82671a86045c6c582550ba63e3434683dd11b2482449086c6822f079419982730d8e0f72010c2ff01f6068c79b9499035a077401093dd05fe045c1e0918703e719ac6c282671b2235541508d3a822f19ac08b4021a7ba09bc01f866b128e07dc0f6802103e507b613783c10cd60a849c58d3d11b207b484741f784de00fc3358d4907ba07ce4cb81ed8e8e21920eec2ff01f652640d181ad1a06077409e8d0f03da19ac9c588d923261d520f6d3dd19f906b63358d091b3e045c6a1813d1baa4f74133866b1aba0f744b682a0834f359401083328347087417f81a30f6e0c9a060c0c119f1068e0b094990b86068c0f680a11a424f740508d2f089606b468f87111a320f740d38f8c83db33e46888d03081e429a0d1c66b022e4f740d141d38b6205cc4cc954912e9068e1e0866b0896074c0508d211a363464133803d0345074e1e08cf919fa33ec68180590166074c0eed1871a01074e03581cd04ca43ac02191a283a3028469841ad814219ac19983dd128e34620d3c5d309664c9a0d1c3dd0542177c4cb4117931a102408b40fb81f6418400c8def1ba611641e082ff1a1a01a405080ab1a5635e4717924b22be490c0ad816f076a37b46f58d611b46103c291867104ce498442e859520fe351a07dd0611be2374c22c83c105fe343403480a1015634ac6bc80fb1bde368c33b81a31bda103c30880811ac23cdc6f585230cbe4984139872527e5068e2f8949481f7374c68680ab1af2028469580691be20f0417f866b01f637b420786111b46099c474827328aa37ac2b683af0102358408a85231a8e23ec2ca907e81f737c43358dd31a1a02ac6bc80a11a560f0417f8da304ce3cdc6f580811ac20a849c58d4711b20a94650401da0c2007204bcd79014a34aa00ec00705fe00749c8821d01f6068a00ec2ff000e068c07d821d034e11c420a91f30966268c00e844b012e209a07dc44b082a47cc2598329003603ea079ccf901e634520d1c1ad03464e4469541ad9a1a06b46f781d11a8e068c6958da30156253c6bc815b02f605bc6f58d612076098c2e48d8e83a306b48da8dee835b37c468681ad1a8e028469580031af24d3c9aa8deb1b46253c21d8d60835b37c40d18d2b000603946bc41a3814234320d0c5290b5e27e20c2d09900363be48af84b30b764ccc4ea92831ea5060e274933682e316e4071416da92607120a2c3af291e1ddca4b835b118242e209ec3af0b6249ba09dc5af272d04de9c588d8822f427408b85e50bea2614774889f2a72289a08bd09d0bca17d4774811682631174805412ba27a0d4a08fc44b0eee174208bc44b09824274852856681f716ec4218ff32081030e89e81a30eda0d5a02ec76d245d00368c586a0800f00346d79061001a030c00c8dbb1b5e341407d8d590a42054474f84b100ba4d3ca2a8db104e60f0422c8d9b04ce19c490a90f30fda001c03d405d801a34146d780c301f635640a8852100d200646dd8db708b6165c02e8db10782366c1338671242a49843f6840900f600ec2eb405d801a030c6db8daf1d3e12c407d8d5900ce017469f40fb9a0a01a400c8dbb0a7a3a7c23b84b102de253c04a80991b62009c13983c108b2366c8c282670ce236dc28f93e321e61fb4003807b14520a9a061c00d1b5e41840068dbd08ba36bc68280691d3e030c6dd866b01f6356429084b1022e49c49a7945502f6006c6d8827307820804919813111ce18446c38f2d1b721dec2fc85b5083646fc1f241179b7a341474f8dbb01f635642908151096201a46db8597022e1ffc0338db1078248c409888fb116a361c204840f0aa636e424b940c822f36dc6de8dbb022e36c41e081310db2361a08bc5970a4219ac0318471022742143be800e81f73a7c6de84b102de253c6d880fb11a236da07dc4b10cd63414034853d27c61fb451482a70ffe00f45168d9a818700346d78e9f1a0a01a46de845d0962030c23a9271269e05eca2a8b1b00ae36c41e080fb1ab2148408987ff007a02cc6cd83a10fee20843f082510229044e6ac8521269e36c41e0945504e6366ca0b87f11b0d03eea6680fa818700346d784b11d3e34146de845d1b6e165c28f81171ab205440618db10782044c3ff8d9b0cee478415088b504c6154c6c384972289044e0068dbd08ba36c42cb8daf089a031406a8121226a1fc48db8db90ba64e1c6c384090c22051412382ab113e225c37587df11024d648c78229022629ca061c597096214f48aa894f02b605d48da87ff28da030a08bc51f0b2e12c429e816f129e36c41e08a29054e366c8bd91e1113222d40a28553030636e2046c0532652436c27583e48117106c7cd83e080eb51542ae80fa80cf116c12e405d88e2018c82d81210976105499b84e105fe53748ed400d8116019c830807505fe023422c800d003211dc147809902b63e7c0de80ab1a26340c338805d19fa052c35b88b50d2a1c94362405d803202ac6898d030ce201bc147847701323be40c28eef01fe4f8c44b829700b702ac688840f29cd00360468075001a002c85f400d811a11641e0807505fe0ebc08f8117001a35a4290805b1c0601746fc945502f60a6c1458dab288a4854133812b1a9d01766b481510a4201a41d78459078201746cb8dab242a19c413387ed116a225409b8115055a0cd46a7874729f9) (ReplayFast.packedGroup 6 0x69c6a54213804e006c96641fd9ade35b42518d7c83f3353c0058d4283ef141c6ec41f39aa6029468d41ed88124bbc6ed41dfa5de08720eec0f91575074e687812d1bed06161e781c303090746ae68d00809b102c02641cb848233ea0ddc66b077e1484a9788d9116a53b434541b7825a07420d8cd0d025a37ba0d6c1ad025a34241748d10835b00c41748dfc834f165c72741a380460b7204ac3bb0b7e0b0415e8213012906160118d1681fb070c68840eb81fa443c07540fd81d6001c1df8db501fa02446dd8d2308be06146db851f223e361c6cd85e1242a23643aa4185800e03f4048830b1b7636d41e783bf05fe06142f7850308fa4fb476192031b7a356469f8193aa5e22d44fa4185800e03f4048830b01d606146ac853502e604fc00f807c830b36d429080eb000e03f40488d2308be36ec1df911f1b0e366c0dd904881fb4664075c4b1000e0bbc00380191d3e0ad400c80eb1d3e018400383cf01fa004c6df40fd81d6114468280070ed616f4a108d592ade1ffca1892d5092e042480d4061a4e20c8ca2a8061141903ae00c8dbd1a0a001c6da8e9f01d636dc2cb851f01fa36fc3be8185081217bc4f6933722aa183c264827320e506166da80191b7a001c03483bf036619dc6cd40fd803236f46da80eb1d3e001c1e782ff030a10242f7850313da455439180fd0b7e18844cf81b0830b36d400c8dbd01d636dc28f85971d3e34140038185054e031c3ff41858b7e04840c292771ab10616003804102a24a6c12388990e8e21c41eb81458ba61a6a075ce9f08ba001c1e7934f02f642a40758dbf26ea34fc2da8eb881d73a7c938806100ae001c1e7934f215236c4912817b08ea0bfc2db899f26b604843ff914921a621d46ac888101d63ce209bc1cb0b35047e8b48663250646b4aae93a2822f16c41ab856312ea0dfc1a384ef085a104a088c751252e108c34540fba4c60ee426940d185ee0be42df872701a1025609090ad0539005611d91fd0be638d2003c015000e41846d7402f9df24aecabb4007802a12c401780071b6a025423b92bb1df20bfcabb4095802a36bc0038db5012a03ec92b8dba81f7025400a8dbd096200bc6d780071b6a0bfc33580fb1b6e04446d884b327ba16ec94a81371ab1044600a80071b6a36bc243809481f712c4039852908ea0c8ca2a92b507061cfc9268794812b00542588daf000e36d404a87b71b75025600a8d871b7a1174258802f1a0a01a46d780071b6a112c335826f012a36c41e084b30b764a3a04acd8704de11c44a7934f28be056c6db8d5920763fdc69f40938e5219fa02dc0730a5251541ce83228087112c172402f802a3a7a010d00510e5005600a80071b8a443c00380151b8a0bfc6838021015602846b98d25005e006471792430e1a492c6e5815b1b8e356c6ce83b504ce40ec8408d40805f370401781f51b92028469280ab1ae611641e080691b9a18446ce86771e6e371c2dd80b51ab6148c8bd92611106239caeb402f814234940558d730782457c6e6802f293e372c6ce866b04ce3cdc6e380431a820a846ad922b02de1b1c2979381003e00cc983828b273e0c1a021c2670cd627ac6ad953f11b2552c3a394aa805f02ac6b9802f028a372a017c0ab1ae602846928d89027a371c335826f005e356c0b786c7016a367404982730b7a20e44228dce805f3624137866b015635cc1e082a1128e3502010c015000e371417f8d07032645cc088401d8b3a0b3200ad061000e007407d82ff002a006401081bd005e01cc23b8043012a0f0422c80ab2132344c6888d0300ae103c0378671022e33ec0d080ff00b6167ca70889711b6498467e88811a0214741f9905d256a132414a4117803200840de80950156344c68186710782010c3e08cfd034203fc02d953f112d0256010827d0379010e01790990036106c256402f843a00860c28019064e00842e18947005e028468c8043012a34b2021cd2f089634840e9867104ce0f7419989291a3e174c12a402f8042170c4a38459078200641938cf91a2233ec02c80431a1e12cc2dd93dd19fa148c0598d030ce2485401788d90359010e2949044805f010c2ed82c28043006419385c3004202840178d2d036e346404acd210ce2099c9ee81171a3500be050844b0b6240dc68c8d2103a600f4338826707ba265c3a388d680430f042258cf900b206dc67d84b308364d949ee83e30ba633f468180b3230e00ec1618d00802b001c00e80fb034600840de8015217d008600e800701f6068c17f8021023e34546ed8e030782495c79b8d971bf200bc6ff8947081e353c6d593dd04c635a41ee8115016640ec8e787ef02b6015c44c80950b36012c703402f9bf219540178e06823f001c00e802101f6068c17f81a7023e07743db894700d20f0479b8da91bee37f46a68677081e18442b693dd07ba359c1ba811483bb4f7c17f8f371b5237dc4a38d4d27ba19dc1e083dd1ace148c15083a122f6098c41088e71b2a42c4679824f1ee2381208fcd130966047a0d3c7b71bb1008607d81a305fe3cdc0108d151bb637e46d5867104ce4f740d389471a9d069e6b4811783be0452010c2ff01f6068c79b866b0042251c08b81dd034e4f741e08947089607cc12a85ed0b76210a0d3d3dd0cd6069c0f681f683bb19ac6818d0f1a2212cc2dd93dd19fa4e2c46c8605035b))) (q (ReplayFast.packedGroup 6 0x167416e404b875e072408481c5077e05bc03c8d1319fa44e4925806d0a46012c68a88fb0b3a345a03cc12d1a9a359c89c81cf2035017e00985bb075e092406381c502b60724092908101d2567c20583bf027a49a40be81cb064e191c67c8cfd00d60164059805f11ca425c07e931110ea1fe43ea930b1a0619c412686aa80bf004c12480c7027a191c67c80590b760ebc0e2817d039249f4193926902b6567c205845902c2017cac4900d056e09cc10f808f1a06045c3fd923f0e8e25a40d495b70ba6047a02fc6470181004e1d7805f00260c9c0d880c7025a102c02681d30b2e147c0c2404d8b6a030a009c05f079e013403c8095298a2104009854480f300640b094991a1a342467c8d0f0b2e01e40c14095809a017c00c8161077e01a40508d2b1a5a04a40d9404d80be01342da83af012a030e83f9269045102562da805f075e028483f92690469017e1d783bf1e6e017c0d880c703a6147c2058597012a344c0408cfd045201b447d8d152132084c92540958b2e147c79b9491075e04b47cf80951c0604840df868902b63814a0c933a80bf3cdc1e7801900be030c011854481873cdc1e7801900be4fcca4883af018634346878d150102345ca4d933b0efa08a444b81211122557c0df40c3879e006402f8f37018602041d783cf004600e202fcf37108201749a587250706017ca25879a81ef374c6ae90d31a85030e00c8f3729220ebc1e783bf024241fc06195a9037e1a242ca815b02ea05e407b811d0262008c7034131808201a41df847f1132225c43888911f8204c46c784cd27de37b2098d49b036619dc2be877d1b59047603480191e6e37ac6fc949b24c219dc6d240f78032374c6ea8d5d1bba376c9f781510efa107457c40c79a1204b46ec4095825a3534a048dd8802b03ac1d7800705fe00548cc910f00fa579488f801f0036020c216843101ee1024208847b08fa1004270809526aa500409f81371bfa37b46a58d931b4e566c338826521ed025603e801b010610b407b84090806183c20084c908220ebc2188095223e57948879199018e04ec0d340c788220f3c043939122aa253c08e827302b6031c07d81311b1e368c0bf85c482630efca4d89a5026103ee036806f1aad03de1d7807d010610b421880950076006c00f911f221e466407b9355280204fc9c0804f026e06b40d180ef9b2a37dc6fe80ef01f638120d6c0fb27e504de179822081ef0ebc03e8083085a10c404a803b0036447caf2910f2332066c07b804f026e04ec0d1d59b115904ee1d784190802100c31082250d620af209bc3af0b2a4fcc0e481c521821c9207bd39122aa2fbc10a8273077204dc12093750071025600d84dd0b6a1a04ac284070b1207240be812501ee222415b404f88be086201ccdf31ad6434c6a84015875e0efc04a8409082211ec23e80150b764e0c0e2959f024a2fbc54681af0276074c0db8d132b120b7401c8fed24fa46c43109197080613bc7f9403999f2430467e93210a460e140d191011a29005604a847d08f610441e783bf0072005454681830362074c0db8d1319f201ac02781cb093a393c67e806502c219ac0f586c0809f0f3c04a841108f611f401c8015030606dc67c8d130362074c28f8a8d08120ebc1df812120fe06fc344815b05ba013c032870302c2340c00881a8809f33e44bc8cfd03463454237804f0c3a0a349f041a380d619ac8bb890483072a3442081a2802b0f3c04a841108f611f401c840907d60ebc76185b511ee41fc02b81cb002a06c40d682dd036e344c6888cfd0ea24fb40a781bb02c100561df81831a1a33e46888cfd093a053c4fa806b0029060e1df806901420f746958d2f1a3612744fa8015802a148405988b5117207440ec82fc807310241d78073269e4d540319155129e2fbc0c1933713da0a1c0ad812509922ddc063823f0e521864a7c81d500aa00e2063c27f1bda352c4658d64812b0ebc04a80c7210216ec0749383038a567c0928bef1f02344c09d81d3046e089c16e859b0b3a2264068887100ca4c4407e4237812a031c2dd9383075e0714acf812517de04ec0e98f8119f2117c0358d132102072c0b0823719fa3fb46818281247e06a49729426846f19ac1df852328e623ec43a859d25f2567416e413b824a04ec26e817d2b460c1c28294fb2862422ca8740d183a63e0467e85230309031e04a83bf036203440e9845b0b2e147c0638f811a2633e40358242830b3e0468983bf19f201ac22d8242818f0ebc9aa8183018d03461d7934f1d8616d47c0907f0451031e0cd812d0451025604a84510eee52a42dd950f27061594383915924d9025600c83af012a4d540b08ec30186017416e818527e651e444c88712a3e074438181cb26ea25da04ac3af0476031c11b801902c2048404a818527e651e444c88712a3e1b3c0e840c780320ebc031915517de52740c1827301a2085411493f3048204dc1ee80c6826f37ac09b8df2818f526c06342419a9204dc6a8423b875e4d3c2da907f046f08a405082359a56346c8698d188453343467e90d319f5089636f9450826335a48d28d4e823b359c6f781311bee04740ad8167129e34c2110c419201a100c20082b70c4221fca23421988b634b210acd691be2434c6a7419b9ace37bc8698d4c83072fbc1d7907f0336060c18d41a7879e37b4697827f1aca) (q (ReplayFast.packedGroup 6 0xd414f8091061600d4053802b007200c401a829f0122000422e8d2d011e54342298079233a346c68f85bb1f1e032a047c031006a0a7c048802b1a5a00e4000845d079e147c047806f0aed01e614f809100da148c90e93451a3d00ae0188035053e02441858035014e00d401c866b000201e498e84970056114c018829f0122467468f4079806a029c01c866b006200d414f8091000234ac04a8d1b24f2346424e802b00f102560188035053e02446958039000211740368521011f487403cd11f1a3d00e601a8031053e024418c40358002005401c807d0106007c00d842d0862050c09f8341006a01e420484110816023c0ca81030802149a047c08f014a23dc0de408f9a5e47f46934079806a01e4000911f002a012c05283171add012e69090431a3d00d603c866b00720004075807d003e020c218813f02b610b400d911f221e579400a845d0d4a0efc00588d120b601d41398035009606f46e981f91baa367c28f91f529ad012e204845d266e27b4264860f29e2239c4758839118a012ca0d8da32a16363a025cda52a16364201ac015000203ac887803911a201d4005807900fa007c0418431027e056c88f845d08fe012c050808f113e00d4477822280f3000401c910f2bca005401883bf1afe00dc6a68def1b5223446fb91e121f100e6000910f2bca005422e86a500620efc03c8087014a00dc04b81f3007234e4335814f0a42043445a847d056101e600080eb221e579400a845d0d4a0efc03c866b0136002c04a8075018206f46ae81f929c23752060c45d129e11c403184fb0206032499b88ef081250fa04ac09b012a01e204dc0790002443caf28015077e025c0f98d1d1a3216940c94095800203ac88795e5002a1a941df800b012a102423e92ef1ba635740c981f8812b03ac00a800b0cd6000488795e508ba1a94060866b000203ac88795e505fe117404d84dd012a03249fe90488183374c6ae810d03f1026e8aa894f26920a1c8eb40959b1e35540868d3a80f30004075910f2bca005435280311afe34c40fb8d4d1bde359c2d281aa80eb04141448dea800300c400982ef00020a7c01140138062004c02fc29f05dd00c600c803123320136085829f002a42fa018d199009a017c018945b0001017e8cc804d003200c41e7800100260a7c0568e9f03ae01848438cfd1a1e16ec944948501d2125c1ea887504664e2a026d199003200c41e780010026013414f80ad1d3e075c8438d0d00aa343c28f929b113245ec681405582de01d2000c1bd09620874000827c809b00c434288c7079e0efc009829f015a3a7c8438d0d19fa01b4026812f1a1d013623a817b244a013458d820e806b0c4494d4031a332008c14f84b100460a7c00c810b00460a7c00c80311d3e11c4031877713be27b42ac84068063008c14f80ad1d3e45544a78d0d269e09cc0b78d0f2936165c01a840908224cdc4f686a30992183c4208030806b008c14f80ad1d3e4d3c6878d0d129e05bc67e806d077e04ba018d0730efa0bb2011c01501d6001c17f8031006a008c02f821d0082008c238806301564e448aa8c9b1ade35fc143867104ce03e435584091afa4cdc4f6809b0c3213641d48729274601546c193b30bc501561d887230b72081c8a04023879e05c401186c4806b00c400a80eb000e0bfc02a803500bf0874043939101e500d600a821d05fe001c0758015006201541df80ab01fe4e446b78d791afe116c2cb851f006a483c204927480ab0154686821d1a1e147c14480192b5a34541df8d0300de19dc9ff92e9112e230c182939880ab087402a8411081211c4031933709c202ac64d8fa723a635f202ac06900320efc85f80ab01fe35bc6bc8677036500c600a80eb000e0bfc018840903bd00e66c08d532a5e35fa018c0310b0a00d60ee8cff014a03ca018c0310032137423683cf043a01cc03192ef27ce00d4203821b22aa48947d392c726921b5c02a855a806b006426e846d00c64f9c08d840722aa3e9c96383a905b61b440834031aa6a087200ac0eb000e0efc17f801500264664887807d2bca447c01c949100be102c01880351ba6350c6c5851f093a485c43a92151b3d017e8cc910f00fa579488f8039292200ec1d7805f00f20254025808f014207bc28f83bf2b360f5c43a8271242a34f2050cd912086369204ac07d0076447c8cc83af03de03ba03cc19b01ee012c03c82711a7a410c69d40799a920bac6b1405fa92201f400f911f2bca443c8cc83af00be2ffca0080790096023c04a80a11a9e09c46fc40a1877e11fc1358897041a364204ad3f30cb206b2047cd8b2086367a03cc3bf1a6237bc6fb8d4d1c0636a4035851f22fa452202fd491223e57948879199075e066c07b807900be012a03cc3bf08fe09ac44b81b51b21017e2cb8d490b02358a01cc01f075e16d4340918503920714092815b0072102c0188dd31a86357472c8d8a807303ec1d781c502fa066c0258039042a239415e403981ee066c1df803904d6572c47d404b9b1e410c6d14039833619ac07b8459079e168c01c804b083a181cacd8aef0a820f4a025d00d24c5004e00a80eb075e001c17f80130b760924063840b21020724acf812500be074c02583270c8e01e468a822711ca0b742ce826b01a206a47f693d480f333e402c83af0b7607140ad840b1a06030414095890532) (ReplayFast.packedGroup 6 0x4dfa000c001000e00ac0568d070026443c6e2401380560004003829f014e004c3428577000200ac0098007003a37041e08459053e4c3c06d80ad1a0e00a45ff8d5b0a421a1411e8751058e373a014cbff1ab61484a2a8d9d04e6098433890f3039a447c6c4401d800200ac003829f261e00742378029000200ac6578007005e036a00ec0010056001c14f930f000200ac0188dc7002637343358029000e0a7c342806308e2036ca2f8d5b0a460072018c0010056001c14f8031261d00a6000802b005200040158dc5006a165c6e385a5269e35ca01ac02b0002001c14f930f005600046e28007006200d42b780010056018c009915504e6367488f8d8923fe07946e44035802600040158dcd0cd6371c28f847100c6001c14f8685022500c69a7802b0002036c003402b8002001c05690610002001c14f8e9f006a343401880af037a00ac23b8ef925763234abb402ba0c2345401a8d0d0056343c01c80370b3a1a0c68b4037a0c200dc6814039a0c200d468680310002001c05788a3037900de0379061006a34340188d0908b20f040098001000e08bc47d854f1a0100d68308c8d0002001c14f8e9f006202bc0de80351a2a492c0158d0f0a3e165c68483ab1a0611641e080130002001c14f806f0ce208f493087470ea2103c68b91470d4500d6830802b1a1e000400380311a1202bc0de8d03002619ac28f845907820004003829f00de09dc10b82a3047a08b468b86a30e8e4fd2015c03120c20004003829f1d3e02bc0de817b28aa11d458d802b1a1a112c191805b141900ae0188001000e02bc0de829f20c23a7c93880570036009c23a817b163651549128d0908b20f046468833002600d42ca85a31a2e1a1c2ea8125024201540a387ff19fa340c8df802b24be340201ac0310002001c05781bd053e418474f92710036009c23a817b16364894684845907823234009820f230a33f40368521006a345495d94451a061ffc1308671242a053c1549260806b00c40008007015e06f414f90611d3e51541399271003605ec68484590782004c47d82010812239c79685b50ef6071c8df818c8057163c2c68531005500c60008007053e00c48308e9e8063004c8aa827320c200d44c48d111a0607946808053006247cc6864031806241848aa8273006a262468880131a0607946808001000e0a7c258894f02de33f468780670db233ea01ac03120c2343c4a78001000e0a7c258816f19fa148c238806300261a1468a866b003b00740074031a2aa09cc0008007015e0a7c009934f19fe113c018909f1ade07948ce8d6c8063105c102402b8a660232011c5310175005600d89908027000400380131b9602b48308d12802746640008007015a341c015801324ae3432009c001000e0054056802b0026006402680af037a0f04a4c8023006234443088d0300de5322018c001000e02b434f8d06805700040038015015a004c00c804d293234040158d1103f6340a015c001000e02b401593df1a0d00ae0008007002a02b468080130032013405781bd078252646868023045e340a011c001000e0a7c74f80ad0032147c29080f500aa33f200ac0010026370483080130002005468440138046418400980010053001c14f930e8047004c00086e9000d004e01180011b9641840094023a332004e000800702ca004c00c8001000e0a7c0784015815a001a009c0010ade001a000c029014e00a400a83250002443c01140018052021c01580970052029c0098411005600a408c80eb00520004052802b006201d400984090af600a404381bd1af655f403285c1031e058c5a94031802610440158029006e0462009c02b002600a422f80a52bca34e48a48879113600c403a847e806300a4052802b0026579469c914910f2226c43e8985037a000401880371afa17640888d830f1207c401a8431233900de01480a5005606f49f68000806b00ac0188029014a07f2000c02b0052021c00080be806300a40438031006e00ae01480a70029004e014808700260872014c03100520a7c04880351a56443c0154035806200a414f8091079e00d4696851f1a62013c1df82c71a6a1d4411e8576806b00ac0148031053e024469883cf006a349c2058038806b00a414f8031012200ac69880011a660f3c01a8039a23e347ca9186710aed00ae018805f005300a48878039005600a400a80eb00620efc1578d311a3a34ac0278d2d0a3e579468c80bd29ad00e60158029002a000401883bf1bf23604701845b2bca443c6d58d4f1be201bc33894d8805703ac01482ff006200ac02580791a62349c205803880f311cc88795e500620f3c468828f213238bc2a18ef90036062c0ff807f068e10cc48791d707520adc190832d065e0d4c11887790d9a18ac2c386c2809700ac075802900624e4469880350073447c025402b8052443caf28015000234cc0158d4f1be223441f585cf059235a201ac41127da34ba015cddb1a6607b403188d1243657948878d6902b6353c5378df080530bfc00a80eb000200c41e783bf004606f485f80292922087407f80ab1df211dc147859f1a26342484380991a0601bc338826b24c234042918cfd0a4a3bba014c01501d6000401190bf037a0bfc0188473043a02ac84c8ef9244a0a3c689801b005202640c591d71a060ea484b8d110946076c68040018062)))) (q (q (ReplayFast.packedGroup 6 0x38402940df81d6037c038810b01b602fc071841b281a067403a849704d2013a071c15912da00f407580db01f6038c0ac846b057201d207dc0eb0216036c0388079017e14f406280570c2203ec03f8147030103ee1e0846b00d6148407689a510424432075c025013502262e58ae680e3042c09680db01d6021c0858089038601c48a4887511024e5423583bf00d6015c071885701d319dc03a40e38a42147c03f8ec301810226075849d01c60f3c0fa8071007a03ec03f80750a4202cc0ac846b077e00f4062806b0cee215c44a87ed104203a489391170112094a07dc3cf077e3b0c06080cd009e01d48f0887508ae0f62075c0530b76470403880750cee0efc03f88fd287a0302071c10b053e0bfc07580530b76038a075c10b00e2510c06fc031019f03fc03a40b18b6a0c1c93e817709be146428981c70b1a1c8426386d30655023e066804f0b7e0eec3918111057901c61e780710135000e06d80030135002e04d800b00ad016698c9031020100ce4a78056804b006406d807102de023c019816300b202c4012926b00a601fc0a885210062015c03a803f02f10096047816f00e2021c0b180b105060094019805300b201fc01880a500ae05a403a40b182de01c436c80cf011e00cc0b180ef00a6029401281510a4200f402b817900e9023e06080cf02ce01c40b7808f136202c4090803302c6014c0a892ed205a22d496a940b009d033e02c807e811f058c02c807f1276058cada80df02c500ce0b78071089612cca07807102de16ec02c8087011e01440908a2705be283c21c84430066033c99f40e9822a24ea047c05902c601c404784b3089605bc4328763208a14ac994807f2b06029406fd1950181023e03b80e9041603ac8ca808e80b3021c0b180771d3e058c00c8fb501be11cc0b781730b6a14d42c7878f00e205f496d84d7099203ec4868ec302c64f745148053009e029409e80570ea2438423280590fea1fb44c2888125ba0fdc307816500f218d43494165853e05ac8068f9b103d037e0b180191f6a01c406f8415030d037e0b180191f6a0594038829f02d6058c0b793dd145205fc2df83bb2b06014c05290e10fea26140c180df030a569a0c3c16f27ba058c5148180830b1d1c01880790bb604dc3484181830201d20bfc16300e205bc514817f0182029409e82bb009d05fe9ee805282cb058c00c8fb500e20a7c0b5816f030605fc0b193b700e2058c0b793dd1452014c0b280a48307058c9db816302de01c49ee8a290303014c02b80c1014a147c01e815902f105fe1dd85bf082a0c04ad3417d8a6a061a0bcc3c108ca0ae20b2c165009d05be099816380e2418400e415d87a24812038c01900e201dc0438e9f00e203f409980708283487c03a413b8b6a198208ec3bf21d101c600e95e5003201c207dc1810fcd028e9f687470ea239242a24071817e036c038809f00e2058c0254071803a03bc052813b0146013407d807100a6127403a804b028205d2038c5b508a6180c03840fb827603ec029811d00e903ee09d807508a6012c16b80fa814704ec051804a827704ec02b80a502ba0134887805300ea05bc03f816902e905be077911f03de00c403c81f50fd1057603a806b00ae0294887805302de030423280ef077e19c40ae807f0a6a05e402785b32236137c0be819f0e3e0ec4a8d417d8f1211cc35f886311ca41ac393951a82f302940aa849d240a22e443c921702eb447c018416f826e53ca0b2c67105c10576035852102ba44ca09dc13b00ee02fc17780bf01b604ec03b8087025a087209dc13b003a029406d80bf006217848878053219e21f44c2875500e904ee0b280770276194a0b2c13b003a02949a2805300ea012c05f80db0ce2098408e93ed00f2176487b411d817e0efc06d804b018211a428f823d023a1d44027413b8276058e07e81328277058c06d80bf014a01d4338816501824fb426e80790bb2433c43e89850276013c92d818902b62de403f4165893a0efc14f82ff0cce21d445a90cf22921c542ec8409009e55f403c416380a64d1400e407180e2114c1b14161ab364f5a0a3c173053e0bfc104413d84ce01d209dc7510d1504de338807480bf364c98c805e8263056c008412f81fa0072094d061017d047e0a780d6802311ac008411d80320b1a040c733010104662319520805b14c40164117893a065a089c3dd018201fc47e816712a104161df846b00d619ac08240098012079a088c7d112fe1f4a085c09f0095041e1409416820b223490b40ff84c60a148c040fd81b604b405f40fba33a00c2000c0010e3103de00087a081eb0004a3b40f380024c12077c001197103ae0008cf081d3000466a40db80023792068c0011f79032e0009000819300047b540c780023c82061c0011ed103060008de0817f00046e140bd80023f8a05dc0011fbd02be0008f62815b000478840ab80023c2a053c0011e3902960008d448143000477a409b8002379a04bc0011e8102560008f4a811f000466d407f8002357a03cc0011bc501d60008da080cf00047d7406580023ee202fc0011f75016e0008f5c80af00046e840538002377a027c0011bd101360008d76809700046d9403980023e2a01bc0011f2500d60008f98806300046c6402f80023d62015c0011e0500a60008d28803b00046854013893a0692003ccc32022) (q (ReplayFast.packedGroup 6 0x22c3268191122a013a002c67100d20f0423082b90856001401f881d238e00c4380807e801f12ec060851f0096007c00c80db001e0074227933d23e2174c02b83c108c20502007c01f0032036c25d80510182147c03b8037001e0f9c20a80570782118403a82b9007e00c494e84b0801f00dc00f801901b6174c09b804b0032036c13680c10d1a237c826940b001d00de0ab87091452013200fc0110096030428f80290136007c0318471082a46d420180db0c1e08e403a401f8182026c23384bb0a3e015c1e0803701b619ac01c85d3267a328400e800f00f201a42cc877d0ea2007a01cc4670096147c0a0403780ae026c25d91b70fe20354a8c8079048a000432786111721008e008802900e603bc02984750046026c9f28037007212ecab1804701b60374a8c40478022012c01493e500ae118c1e0866b008e01fc036852109ee48c444a88e70fda20fc02d801d0e12016202dc44f1b32467402f807480b302a408080cf0099011e0088421005100e600880ef0052008c9f280370096015c04d8053014a418400e804701b619ac136822b009e16cc01c84b0808f004405280ef0052008c9f2803720c20074029804b013600ee03a815900ae097c02c90e100621a7c09191d900f100e6008806908c600a413690e10fea1fb447792310a3a44bc3bd83ed00e900de79b800a806b3be423a828f203e4e448cf8099121e173415f91d7047e18aa011c0530032036c830801d006a012c13680370e1201d4338802326c2013c3a8822b132e0294013c03f019d008e008801901b601d403f801d009609b401480ef0b66009c1398291052600e405284bb023646cc8ed872701261454011817b0961008e025801901b6008c3c485b301de2f5c8df8533226a02342e98031000209e201cc0230f1216cc290801901b603bc870885d0fea056c41e8bd724b646fca858533011a00c2013c0110032036c03f8521003a012c136802908ea009c052939b10b9009e008802908ea03bc25d805114823be482d818b23ae46cc01380e6806f004400e801901b6012c136802900a614d49279361009e45740528137045500d6008802908ea0a3ca8180750022014c03f802924860134830801d0032036c14780ef006a013c3a88695117a261484740358762243ca8d871f033d0046038910f0022014a017c6d70d9a17acaed401f90ae222c49288e7003d00ae1dd9263269601743b68a49025500963358f70803f1aa431987b2802301c48cc95e5004a00ac0238011005e035c0638085093a032c00f8095013a1654727401f810610c403e801f00220214065802b004a03ac235806b0286034419a82810cee0734070825a8057466400890610179009600891992ae1004606b802f053e0bfc075806b0cd6004488f8025079e579403e83af0076038c01c803700564f4c24e8875116a0f5486787150812174c0b080352ae616fc24087248073038caf2802501d600e428f80a7093a027c0324039804a579400880eb01da041441f849d20ea02aa012d5e5223e004401780eb20c201f40418039015a007c21880250176147c076805b104207a404b4011a23e0efc075802f20c200942128087007201f4041801f0862016c04b80f30022019a02dc13f0262019a017d5e501d6418407480a1015e016c24e802f0186021404f80b8805f03ac1df95e50142478443a90cf223e4664064802e81d35794071812900ea029407583bf02aa127406091e12249038eaf2812901d2021407580e300e903a624e80a481c7027c0ba40d7810e012c06b91990679038641f811c81af012c0ba80f701d611ac03580250182147c90e81288173447c017409fa42e20dc83a408581b64664042405f8232017a042c0850f5d022e05c92cd0abd0216012807180e20072012c085009616d4012808b00fe03ac2da8521013e46641d7911f2bca0714063802b02b60044055409f813e16d424e8045013b053c05983af038a07240ad81090909022e0b9809d05a6022c1bf91be810b0214761809f077e009404d807f08d6035c07484f681af035caf280a481af239c012809b04f611ac0428ec300fe027c06f840921fe183ca57919901b5021604f802500ae038405280e3013620e406b807f05a60cd404280db13a601d206bc819100a22dc022849d0a42053c4fa917b01ad038e04f80250b6a03840528057013609ec23587fb11ce4c2c0ad80fb011601fc0718109038103ee22a91bf01b61dec79640e3808a127429080b3029e034c40583a100e9038601285b500ae026c13d927900fe148407087fb2616056c75c40e1a2f601d206fd14910f641344048875205a011424e910b021a19dc08f409f80e204a400e409d877649a2042c0852309022e971918480e301c449d808b013e0274025813b0099033e36c803081931784064408b81d611ac3528071010e0304052809f009602741b089470242014c28f83af27064b540df85952656013c0ad877d0afa230c40c808b14521c0c05f807500620efc083408b80fe1c2409a8ae714ea0c541af810e80e301c4099408989b214acac34071811201c400c809b017e084401887b7019e014a044c0eb01b619ac352810b053e0bfc0388087017e037c02993dd096616ec22583dd01c2013c1d788650ec61dd4a0789f902261f8c060852b12f21df4045872b0111038603880bf01be) (ReplayFast.packedGroup 6 0x9cc30883af00f2567c0b682be8027000c2dd804c801712cc05f4007800e002a008c00b04920012006d10f0009002e001804c800f003c002800b000e0182005c29f05fe3cda003c005248601cc1e58091017e03bc0bd85b5005a01cc29489c90896001c1ce8014800f11d403985290966327452e86fd2665000e0038005221e036c00e8003014a054c002910f003a04f455e4003800e036c0058005001e443c00e800d017e03e400180ef096e004c060800701b60014887801d027a004403f94591e6601d401883350ce207342f090f52595004e25b84090b5e558c97792830ac653147a986172745004600380db0016003c002910f0006007409e8041029201ec3f687f5130a03e420480750ce24e2c829805726fa01e2006c00f0016001c002910f000611dc06d801d027a01cc07784b3001a427402887c10086174c03f8031029200fc0d0807b01821fd43f6815f105e40b48e691c4801b0014887801d000e036c09e80a51e621fb481687f5130a0014259844b034203d4a03952900e9002e0cc84b1001e001c0488128800f06642618007001e00640cc800b00c611c400284510eee01cc07784a7096a0f1c00685c70a99001e00280ef003600142288777280e01fc0088031001e00640cc800b00ea11c404d80730f3a001caf28649003a0304024826302922b0a003c00508a21ddca03807f0032026c052800723d20302008c00f003206640058471000a1ddc03980ef00224514932865680230014077800f00e600640cc800b08e2004c008401b82e2013a009c02f291e12bc2fe83c6802300142508019033202fc077802f001e002c238801310fa21d4477902d22aa0044963954f01e9004e0029345003a0104077802f001e11c403980130ba617f41bb83d9078e102424b80888027523c0024011800a003c00c809b00ea19dc07791552a6a09cc0608f71101a013a007c0110051001e3be84670b420cda002c011000e036c0148005017e0244077805300ea003c052849d0036007c867887b209a008c02681550026535c902807f0182013ca9a80350015008e0088045093a00a45ff807f13ea165404e401f800a02fc003805300ea003c052801b01b617840ba401b802202fc24e80db0052024400e812f02b2099c02680d91f12000c2e985d90062080c03c400f8022001c06d80750ce201bc0148005017e024402980ef001e579400e812f01f20104133804d0812000c0ab828f26fa01ec02b87f50fda1fcc9f18985209a03041db80a3009e0574348400f8022036c05f800f009a00a404895e5003a03e40fa801100524e44001400f802200a405f80912bca04ba003c01100a600a4077800f0182001c79b804b0036029493c92cf00fe00740a8807504be2af200dc011001e0304014801901de001c79b801b00aa01fa00dc0110032026c00280bf00a6003c06080070036015c23180df0812008c0598521029e011424e80c5005205ec2da80ef28aa0a6c00f80b1215a01d408483a11016034a00fc12529a1006e008934f0051001e00780c10032026c0298005017e0134003801b00fe004c2e980750cee007c2d3934b009d008e05f805703ea118c06f401f8022148403683bf005227d488588b50812215c977846300ad006e00880530052001405f800f01820134003801f0046006c96484b080470044a308028803f006400592ef0812452443a887b205a202482681172a6a01fa003c011009a00a400780c108ea00640298005017e029403a801f0016137403192ef27ce1084203840900f201fc10d814b259e0074003814d0061007e96784b0802f056c019400f800a014c00780a500ea005c967801c802f147c00c809b08ce02fc1df8017092e007c025822f00624a749bb401f802202fc1df8019013601bc233851f0cee10ac46293ff10ea00a400f804f26961db41d885d306ee008c42089ab001616541784023881207d44f690592022337a00fc56b0199005e05f8041077e006404d93ff116a21d4233851f0ad651f41ec804d0ba6049c01885dd045e01e4047804a801f006404d846700a6147c00280bf077e12748cc801d00d2056403a93ff0cee21d4ae490cf0e8e0512002c0170022007c03f800f01b6001405280530046030428f802920c2007403a8027129e10540ad916710ba098c01840278022003c06d80190046030404d8053005201d405b8079000a147c02b800b22f6184401588e72682013a00fc00f01b6008c0608053002e01d400880190052007c040800a803f004400c809b0cee418400e8467005245544a78415061e4d54139815b22ce1324026803103c2073413195ab1185005e008800f01b600640298005014a00a407880190136418400e803b0095003e0028053004600440529061003a00f40ac8069018200a407780750ce2099c51687f50fda1fcc41e93e3209a015ca05806308e245544a78415061e013c64d827313da040ca85920b04ae22240188017066a0eb416c91e10136078c1aa40058046014c03a80110182003c489801d006e147c01480ef000a007c0728056803f007c06d83c108c2009c15c401f80321fc48da809b006206e402b40058022003c014800501b600648da800a800b004402680c1001e244c00e80370976014428f802901de1a141338003051e001402b8415061e47c42708a2f07ce0c7421884330ba6))) (q (ReplayFast.packedGroup 3 0x294150903b0782005a000c013000e0304233801101b619ac0028015001e024405f844b001a0074025826d00d203bc005856321be1314513873b0ba64a3c018852b1f360004004401380260012005c0150022003c00280910015005600880db000a000c0268227001a00740088003009a03f4225800f01de01cc003801508ee457c9c88e2f051e3be409c8570802b013c006801d0022000c02680fd0896003c0348007018201cc04d866b08ce1df400a805708e245549aa804904e601fc534953d00490056027809b000e03043be84670cd6003c001804d001a007403480ef0782004c05a807f0a46216447780250d52) (q (ReplayFast.packedGroup 2 0x60058005002a00440078091017e112c94280010136003400e804b01b609b401080790012238c3fb811523e20292004c0150022003c04880bf001a007402580db04da03bc002800b0d1a4a542ed80308003001400a8011001e024405f844b001a007402580db04da001c060800b0cd6004c942807f0002) (ReplayFast.packedGroup 1 0x14001804d0b76004406d81370016001400a8011001e024405f844b001a007402580db04da01a400380c10002015c1e08461251d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40506 : (runProg 6 (evenMask 217) (s40506,get4 s40506 0) p40506).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1043 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3915 := (m.poolC true [21] [4, 32] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [4] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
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
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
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
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h4 h8 h38 h56 h68 h78 h85 h86 h94 h104 h108 h120 h123
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s40506 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3390,(R Z7809 u104 104),(R u1 Z3 1)⟩,⟨(R Z932 u86 86),(R (R Z4538 u56 56) u120 120),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1813,Z5552,Z1813,Z1813⟩,⟨Z2587,(R (R Z6880 u4 4) u68 68),Z2587,Z2587⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),Z3642,(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1164,(R Z5063 u78 78),Z1164,Z1164⟩,⟨Z2064,(R (R Z5864 u56 56) u120 120),Z2064,Z2064⟩,⟨(R u101 Z2740 101),Z6980,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R u91 Z555 91),Z3859,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1387 91),(R (R (R Z5161 u56 56) u78 78) u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2262 108),(R (R Z6717 u4 4) u68 68),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2979 121),Z7205,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z763,(R (R Z4238 u56 56) u120 120),Z763,Z763⟩,⟨(R u91 Z1596 91),Z5388,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2409,(R (R Z6791 u4 4) u68 68),Z2409,Z2409⟩,⟨Z3233,(R Z7500 u85 85),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3449,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z982 91),Z4590,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1879 37),(R (R Z5698 u56 56) u120 120),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2630,(R Z6909 u104 104),Z2630,Z2630⟩⟩,⟨⟨(R u8 Z357 8),Z3696,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1202,(R Z5083 u78 78),Z1202,Z1202⟩,⟨Z2137,(R (R Z5975 u4 4) u68 68),Z2137,Z2137⟩,⟨(R Z2804 u86 86),(R Z7014 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u108 Z604 108),Z3883,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1422 91),(R Z5185 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u37 Z2285 37),(R (R (R Z6735 u4 4) u68 68) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u108 Z3092 108),(R Z7269 u104 104),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨(R u8 Z782 8),Z4312,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u94 Z1636 94),(R Z5447 u86 86),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2445,(R (R (R (R Z6810 u4 4) u68 68) u85 85) u104 104),Z2445,Z2445⟩,⟨Z3267,(R Z7568 u85 85),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3530,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1036 u68 68),(R (R Z4658 u56 56) u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R u101 Z1899 101),Z5766,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2662,Z6932,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z450 65),Z3750,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z5100 u78 78) u86 86),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2161,(R (R Z6014 u4 4) u68 68),Z2161,Z2161⟩,⟨(R Z2857 u120 120),(R Z7074 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z668 u78 78),Z4094,(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u94 Z1476 94),(R Z5219 u86 86),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2333,(R (R Z6754 u4 4) u68 68),Z2333,Z2333⟩,⟨(R u121 Z3143 121),(R Z7354 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4359 u86 86),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5470 u86 86),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2485 u104 104),(R (R Z6839 u4 4) u68 68),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3300,(R Z7620 u85 85),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1099,(R (R Z4714 u56 56) u120 120),Z1099,Z1099⟩,⟨(R u37 Z1969 37),(R (R Z5819 u56 56) u120 120),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2696 u120 120),Z6956,(R Z2696 u120 120),(R Z2696 u120 120)⟩⟩,⟨⟨(R Z506 u78 78),Z3816,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1350 94),(R Z5137 u78 78),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u108 Z2205 108),Z6394,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 Z2947 57),(R Z7149 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z731,(R Z4150 u78 78),Z731,Z731⟩,⟨(R u27 Z1558 27),(R Z5315 u86 86),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2377 u78 78),(R (R Z6773 u4 4) u68 68),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨(R u94 Z3193 94),(R Z7426 u104 104),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z898,(R (R Z4454 u56 56) u120 120),Z898,Z898⟩,⟨Z1759,(R (R (R Z5490 u56 56) u86 86) u120 120),Z1759,Z1759⟩,⟨Z2560,(R (R (R Z6858 u4 4) u68 68) u104 104),Z2560,Z2560⟩,⟨Z3327,(R Z7744 u104 104),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3417,Z7836,(R u1 Z7 1)⟩,⟨Z936,Z4548,Z936,Z936⟩,⟨Z1818,(R (R Z5568 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2591,Z6885,Z2591,Z2591⟩⟩,⟨⟨(R u8 Z305 8),Z3656,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨Z1181,(R Z5070 u78 78),Z1181,Z1181⟩,⟨(R u121 Z2093 121),(R (R Z5871 u56 56) u120 120),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2771,Z6996,Z2771,Z2771⟩⟩,⟨⟨Z565,Z3863,Z565,Z565⟩,⟨Z1394,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1394,Z1394⟩,⟨(R u108 Z2266 108),(R (R Z6722 u4 4) u68 68),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7217 u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z768,(R Z4254 u86 86),Z768,Z768⟩,⟨Z1606,Z5395,Z1606,Z1606⟩,⟨Z2429,(R (R Z6796 u4 4) u68 68),Z2429,Z2429⟩,⟨Z3245,Z7509,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3488,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1004,(R (R Z4606 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u37 Z1885 37),(R (R Z5704 u56 56) u120 120),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2642 u123 123),Z6914,(R Z2642 u123 123),(R Z2642 u123 123)⟩⟩,⟨⟨(R u8 Z367 8),Z3716,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u8 Z1209 8),(R Z5087 u78 78),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2145 108),(R (R Z5981 u4 4) u68 68),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R Z2827 u56 56),Z7024,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z618,Z3891,Z618,Z618⟩,⟨(R u91 Z1426 91),(R Z5190 u78 78),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2304 101),(R (R (R Z6740 u4 4) u68 68) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u108 Z3098 108),Z7280,(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u8 Z788 8),(R Z4328 u86 86),(R u8 Z788 8),(R u8 Z788 8)⟩,⟨(R u94 Z1643 94),(R Z5452 u86 86),(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2455,(R (R (R Z6815 u4 4) u68 68) u85 85),Z2455,Z2455⟩,⟨Z3274,(R Z7574 u85 85),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3563,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u68 68),Z4666,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u101 Z1904 101),(R (R Z5775 u56 56) u120 120),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R Z2670 u56 56),(R Z6938 u104 104),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨Z471,Z3756,Z471,Z471⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5106 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨(R u57 Z2929 57),(R (R Z7099 u85 85) u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z673,(R (R Z4108 u56 56) u120 120),Z673,Z673⟩,⟨(R u94 Z1527 94),Z5256,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2341,(R (R Z6759 u4 4) u68 68),Z2341,Z2341⟩,⟨Z3160,(R Z7372 u104 104),Z3160,Z3160⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),Z4386,(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5474 u86 86),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2519 121),(R (R Z6844 u4 4) u68 68),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨(R Z3311 u120 120),Z7650,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3613,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1107,(R (R Z4719 u56 56) u120 120),Z1107,Z1107⟩,⟨(R u37 Z1973 37),Z5835,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2700,(R Z6965 u85 85),Z2700,Z2700⟩⟩,⟨⟨(R Z510 u78 78),Z3821,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1363 27),(R Z5148 u78 78),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2250 108),(R Z6538 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 Z2951 57),(R Z7180 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z745,(R Z4166 u78 78),Z745,Z745⟩,⟨(R u27 Z1565 27),(R Z5320 u86 86),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2381 u78 78),(R (R Z6777 u4 4) u68 68),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u94 Z3197 94),(R Z7463 u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z907,Z4468,Z907,Z907⟩,⟨Z1763,(R (R (R Z5495 u56 56) u86 86) u120 120),Z1763,Z1763⟩,⟨Z2573,(R (R (R Z6862 u4 4) u68 68) u104 104),Z2573,Z2573⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3434,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z964 91),Z4562,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1830,(R (R Z5634 u56 56) u120 120),Z1830,Z1830⟩,⟨Z2600,(R Z6893 u104 104),Z2600,Z2600⟩⟩,⟨⟨Z343,Z3666,Z343,Z343⟩,⟨Z1193,(R Z5074 u78 78),Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R (R Z5957 u4 4) u68 68),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2778 u38 38),Z7003,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z588 u44 44),Z3873,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1398 27),(R Z5173 u78 78),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2270 108),(R (R Z6727 u4 4) u68 68),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3052,(R Z7249 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4274,Z773,Z773⟩,⟨(R Z1627 u30 30),(R (R Z5408 u56 56) u120 120),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨Z2433,(R (R Z6801 u4 4) u68 68),Z2433,Z2433⟩,⟨Z3257,(R Z7540 u104 104),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3496,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1015 u4 4),Z4620,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u101 Z1891 101),(R (R Z5734 u56 56) u120 120),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2647,Z6920,Z2647,Z2647⟩⟩,⟨⟨Z406,Z3724,Z406,Z406⟩,⟨(R u8 Z1218 8),(R (R Z5092 u78 78) u86 86),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2152,(R (R Z5993 u4 4) u68 68),Z2152,Z2152⟩,⟨Z2845,Z7030,Z2845,Z2845⟩⟩,⟨⟨Z639,Z4060,Z639,Z639⟩,⟨(R u91 Z1430 91),Z5201,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u101 Z2313 101),(R (R Z6745 u4 4) u68 68),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3112 57),(R Z7299 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R u8 Z794 8),(R Z4338 u86 86),(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u94 Z1647 94),(R Z5462 u86 86),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2465,(R (R Z6820 u4 4) u68 68),Z2465,Z2465⟩,⟨Z3283,(R Z7592 u85 85),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3570,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1047,(R (R Z4680 u56 56) u120 120),Z1047,Z1047⟩,⟨(R u101 Z1939 101),(R (R Z5785 u56 56) u120 120),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2677,Z6943,Z2677,Z2677⟩⟩,⟨⟨Z480,Z3763,Z480,Z480⟩,⟨Z1327,(R Z5113 u78 78),Z1327,Z1327⟩,⟨(R Z2193 u44 44),Z6178,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2939 121),Z7115,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,(R Z4123 u78 78),Z680,Z680⟩,⟨(R u94 (R (R Z1547 u78 78) u86 86) 94),Z5290,(R u94 (R (R Z1547 u78 78) u86 86) 94),(R u94 (R (R Z1547 u78 78) u86 86) 94)⟩,⟨(R Z2350 u38 38),(R (R Z6763 u4 4) u68 68),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3172,Z7383,Z3172,Z3172⟩⟩,⟨⟨(R u65 Z859 65),Z4419,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1726,(R Z5479 u86 86),Z1726,Z1726⟩,⟨Z2537,(R (R (R Z6848 u4 4) u68 68) u104 104),Z2537,Z2537⟩,⟨(R Z3315 u120 120),(R Z7664 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3619,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R Z1117 u30 30),Z4732,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u101 Z1997 101),(R (R Z5847 u56 56) u120 120),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u37 Z2710 37),(R Z6970 u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩⟩,⟨⟨(R u27 Z522 27),Z3825,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1377 27),(R Z5152 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2254 108),(R Z6610 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u57 Z2955 57),(R Z7189 u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z753,(R Z4182 u78 78),Z753,Z753⟩,⟨(R u27 Z1572 27),(R (R Z5359 u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2389,(R (R Z6781 u4 4) u68 68),Z2389,Z2389⟩,⟨Z3201,Z7475,Z3201,Z3201⟩⟩,⟨⟨Z913,(R (R Z4498 u56 56) u120 120),Z913,Z913⟩,⟨Z1786,(R (R (R Z5503 u56 56) u86 86) u120 120),Z1786,Z1786⟩,⟨Z2579,(R (R Z6872 u4 4) u68 68),Z2579,Z2579⟩,⟨Z3375,(R Z7772 u104 104),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3443,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z973 91),(R (R Z4576 u56 56) u120 120),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u108 Z1852 108),(R (R Z5676 u56 56) u120 120),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2623,Z6903,Z2623,Z2623⟩⟩,⟨⟨(R Z350 u72 72),Z3690,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R Z1197 u85 85),(R Z5079 u78 78),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2124,(R (R Z5966 u4 4) u68 68),Z2124,Z2124⟩,⟨(R Z2800 u120 120),(R Z7010 u104 104),(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z592,Z3878,Z592,Z592⟩,⟨(R u27 Z1402 27),(R Z5177 u78 78),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2274 108),(R (R Z6731 u4 4) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3075 u44 44),Z7255,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z777,(R (R Z4298 u56 56) u120 120),Z777,Z777⟩,⟨Z1631,(R Z5424 u86 86),Z1631,Z1631⟩,⟨Z2438,(R (R Z6805 u4 4) u68 68),Z2438,Z2438⟩,⟨(R Z3262 u123 123),(R Z7545 u104 104),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1026,Z4646,Z1026,Z1026⟩,⟨(R u101 Z1895 101),(R (R Z5749 u56 56) u120 120),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2655,Z6926,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z437 65),Z3745,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1249 u86 86) u120 120),(R (R Z5096 u78 78) u86 86),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R u108 Z2157 108),(R (R (R Z5998 u4 4) u68 68) u104 104),(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2853 u120 120),Z7037,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z644,Z4078,Z644,Z644⟩,⟨Z1467,(R Z5212 u86 86),Z1467,Z1467⟩,⟨(R u101 Z2322 101),(R (R Z6749 u4 4) u68 68),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z3136 121),(R Z7320 u85 85),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z809,(R Z4348 u86 86),Z809,Z809⟩,⟨Z1651,(R Z5466 u86 86),Z1651,Z1651⟩,⟨(R u108 Z2473 108),(R (R Z6825 u4 4) u68 68),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3291,(R (R Z7607 u85 85) u104 104),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3578,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1067,(R (R Z4696 u56 56) u120 120),Z1067,Z1067⟩,⟨(R u37 Z1959 37),(R (R Z5807 u56 56) u120 120),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2688,Z6947,Z2688,Z2688⟩⟩,⟨⟨Z485,Z3810,Z485,Z485⟩,⟨(R u94 Z1344 94),(R Z5131 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2198 108),Z6254,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u121 Z2943 121),Z7135,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z689,(R (R Z4132 u78 78) u86 86),Z689,Z689⟩,⟨(R u94 (R (R Z1551 u78 78) u86 86) 94),(R (R Z5307 u56 56) u120 120),(R u94 (R (R Z1551 u78 78) u86 86) 94),(R u94 (R (R Z1551 u78 78) u86 86) 94)⟩,⟨(R Z2355 u38 38),(R (R Z6767 u4 4) u68 68),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3183 u30 30),(R Z7403 u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z892,Z4436,Z892,Z892⟩,⟨(R Z1737 u38 38),(R Z5485 u86 86),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2553,(R (R Z6853 u4 4) u68 68),Z2553,Z2553⟩,⟨Z3321,(R Z7733 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u8 Z261 8),Z3635,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1155,(R (R (R Z4962 u56 56) u86 86) u120 120),Z1155,Z1155⟩,⟨(R Z2009 u104 104),(R (R Z5853 u56 56) u120 120),(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨(R u101 Z2729 101),Z6976,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u91 Z546 91),Z3837,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1381 91),(R Z5156 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2258 108),(R (R Z6713 u4 4) u68 68),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2975 121),Z7197,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z758,Z4214,Z758,Z758⟩,⟨(R u91 Z1586 91),Z5376,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2403,(R (R Z6787 u4 4) u68 68),Z2403,Z2403⟩,⟨Z3205,(R Z7491 u85 85),Z3205,Z3205⟩⟩,⟨⟨Z925,Z4522,Z925,Z925⟩,⟨Z1799,(R Z5507 u86 86),Z1799,Z1799⟩,⟨Z2583,(R (R Z6876 u4 4) u68 68),Z2583,Z2583⟩,⟨Z3382,(R Z7803 u104 104),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3412,(R Z7810 u104 104),(R u1 Z4 1)⟩,⟨Z933,(R (R Z4539 u56 56) u120 120),Z933,Z933⟩,⟨Z1814,(R (R Z5555 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2588,(R (R Z6881 u4 4) u68 68),Z2588,Z2588⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),Z3644,(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1169,(R Z5065 u78 78),Z1169,Z1169⟩,⟨(R u57 Z2067 57),(R (R Z5865 u56 56) u120 120),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2748 u85 85),Z6981,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R u91 Z557 91),Z3860,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1388 91),(R Z5162 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2263 108),(R (R (R Z6718 u4 4) u68 68) u85 85),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2980 121),(R Z7207 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z764,(R (R Z4240 u56 56) u120 120),Z764,Z764⟩,⟨(R u91 Z1597 91),Z5390,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2418,(R (R Z6792 u4 4) u68 68),Z2418,Z2418⟩,⟨Z3234,(R Z7504 u104 104),Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3462,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z985,Z4594,Z985,Z985⟩,⟨(R u37 Z1880 37),Z5700,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2632,Z6911,Z2632,Z2632⟩⟩,⟨⟨(R u8 Z361 8),Z3707,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u8 Z1204 8),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z2140 u44 44),(R (R (R Z5977 u4 4) u68 68) u85 85),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z7015 u104 104),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u108 Z607 108),Z3886,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1423 91),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u37 Z2291 37),(R (R Z6736 u4 4) u68 68),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u108 Z3095 108),(R Z7270 u104 104),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z783,(R Z4318 u86 86),Z783,Z783⟩,⟨Z1640,(R Z5448 u86 86),Z1640,Z1640⟩,⟨Z2449,(R (R (R Z6812 u4 4) u68 68) u85 85),Z2449,Z2449⟩,⟨Z3268,(R (R Z7570 u85 85) u104 104),Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3539,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1037,(R (R Z4659 u56 56) u120 120),Z1037,Z1037⟩,⟨(R u101 Z1901 101),Z5768,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2663,(R Z6933 u85 85),Z2663,Z2663⟩⟩,⟨⟨Z455,Z3752,Z455,Z455⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z5101 u78 78) u86 86),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2162,(R (R Z6018 u4 4) u68 68),Z2162,Z2162⟩,⟨Z2858,(R Z7082 u85 85),Z2858,Z2858⟩⟩,⟨⟨(R Z669 u78 78),Z4096,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R u94 Z1477 94),(R Z5220 u86 86),(R u94 Z1477 94),(R u94 Z1477 94)⟩,⟨Z2335,(R (R Z6755 u4 4) u68 68),Z2335,Z2335⟩,⟨(R u121 Z3144 121),(R Z7362 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z826 u78 78),(R Z4367 u86 86),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5471 u86 86),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2488,(R (R (R Z6840 u4 4) u68 68) u104 104),Z2488,Z2488⟩,⟨Z3302,(R Z7627 u85 85),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3594,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1101,(R (R Z4716 u56 56) u120 120),Z1101,Z1101⟩,⟨(R u37 Z1970 37),Z5826,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2697,(R Z6959 u85 85),Z2697,Z2697⟩⟩,⟨⟨(R Z507 u78 78),Z3817,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1351 94),(R Z5141 u78 78),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨Z2207,(R (R Z6418 u85 85) u104 104),Z2207,Z2207⟩,⟨(R u57 Z2948 57),Z7173,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z733,(R Z4154 u78 78),Z733,Z733⟩,⟨(R u27 Z1559 27),(R Z5317 u86 86),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2378 u78 78),(R (R Z6774 u4 4) u68 68),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨(R u94 Z3194 94),(R Z7445 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z901,(R (R Z4456 u56 56) u120 120),Z901,Z901⟩,⟨Z1760,(R Z5491 u86 86),Z1760,Z1760⟩,⟨Z2568,(R (R (R Z6859 u4 4) u68 68) u104 104),Z2568,Z2568⟩,⟨Z3331,(R Z7745 u104 104),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3420,Z7846,(R u1 Z8 1)⟩,⟨(R u27 Z941 27),Z4552,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1819,Z5570,Z1819,Z1819⟩,⟨Z2592,Z6886,Z2592,Z2592⟩⟩,⟨⟨(R u8 Z306 8),Z3661,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1182,(R Z5071 u78 78),Z1182,Z1182⟩,⟨(R u121 Z2096 121),(R (R Z5953 u4 4) u68 68),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6997,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z566,Z3864,Z566,Z566⟩,⟨(R u27 Z1395 27),(R Z5170 u78 78),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2267 108),(R (R (R Z6723 u4 4) u68 68) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7219 u85 85) u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z770,Z4262,Z770,Z770⟩,⟨Z1624,(R (R Z5399 u56 56) u120 120),Z1624,Z1624⟩,⟨Z2430,(R (R Z6797 u4 4) u68 68),Z2430,Z2430⟩,⟨Z3246,(R Z7523 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3489,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1011,(R (R Z4608 u56 56) u120 120),Z1011,Z1011⟩,⟨(R (R u37 Z1888 37) u38 38),Z5705,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R Z2644 u123 123),Z6916,(R Z2644 u123 123),(R Z2644 u123 123)⟩⟩,⟨⟨(R u8 Z368 8),Z3718,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1212,(R (R Z5088 u78 78) u86 86),Z1212,Z1212⟩,⟨(R u108 Z2147 108),(R (R Z5982 u4 4) u68 68),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R Z2829 u56 56),Z7026,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z621,(R Z3915 u86 86),Z621,Z621⟩,⟨(R u91 Z1427 91),(R Z5191 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2307 101),(R (R Z6742 u4 4) u68 68),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3100 u123 123),Z7282,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨Z790,(R Z4330 u86 86),Z790,Z790⟩,⟨(R u94 Z1644 94),(R Z5453 u86 86),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2460 u44 44),(R (R (R Z6816 u4 4) u68 68) u85 85),(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3276,(R Z7575 u85 85),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3564,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u68 68),Z4670,(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u101 Z1936 101),(R (R Z5779 u56 56) u120 120),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2672 u56 56),Z6940,(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨Z472,Z3757,Z472,Z472⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5108 u78 78),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2181,(R Z6050 u85 85),Z2181,Z2181⟩,⟨(R u121 Z2931 121),Z7108,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z675,Z4114,Z675,Z675⟩,⟨(R u94 Z1530 94),Z5275,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2342,(R (R Z6760 u4 4) u68 68),Z2342,Z2342⟩,⟨Z3161,(R Z7374 u104 104),Z3161,Z3161⟩⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5475 u86 86),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u121 Z2523 121),(R (R Z6845 u4 4) u68 68),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3312 u120 120),(R Z7652 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3614,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1108,(R (R Z4720 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u37 Z1974 37),Z5837,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u37 Z2703 37),(R Z6966 u85 85),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z511 u78 78),Z3822,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1364 27),(R Z5149 u78 78),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2251 108),Z6558,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u57 Z2952 57),Z7182,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z747,(R (R (R Z4174 u56 56) u78 78) u120 120),Z747,Z747⟩,⟨(R u27 Z1566 27),(R (R (R Z5323 u56 56) u86 86) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2382,(R (R Z6778 u4 4) u68 68),Z2382,Z2382⟩,⟨Z3198,(R Z7465 u104 104),Z3198,Z3198⟩⟩,⟨⟨Z908,Z4474,Z908,Z908⟩,⟨Z1765,(R Z5496 u86 86),Z1765,Z1765⟩,⟨Z2574,(R (R Z6869 u4 4) u68 68),Z2574,Z2574⟩,⟨Z3341,Z7755,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3436,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z967 91),Z4566,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1840 u4 4) u44 44),(R (R Z5649 u56 56) u120 120),(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨Z2616,Z6898,Z2616,Z2616⟩⟩,⟨⟨(R Z347 u72 72),Z3668,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1194,(R Z5076 u78 78),Z1194,Z1194⟩,⟨(R u121 Z2109 121),(R (R Z5958 u4 4) u68 68),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7004,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z3874,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u27 Z1399 27),(R (R (R Z5174 u56 56) u78 78) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2271 108),(R (R Z6728 u4 4) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3070,Z7251,Z3070,Z3070⟩⟩,⟨⟨Z774,Z4278,Z774,Z774⟩,⟨(R Z1628 u30 30),(R (R Z5412 u56 56) u120 120),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2434,(R (R Z6802 u4 4) u68 68),Z2434,Z2434⟩,⟨(R Z3258 u123 123),(R Z7541 u104 104),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1016,Z4622,Z1016,Z1016⟩,⟨(R u101 Z1892 101),(R (R Z5743 u56 56) u120 120),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2649,Z6922,Z2649,Z2649⟩⟩,⟨⟨(R u1 Z411 1),Z3741,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1223 u56 56),(R (R Z5093 u78 78) u86 86),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2154 108),(R (R Z5994 u4 4) u68 68),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨Z2847,Z7031,Z2847,Z2847⟩⟩,⟨⟨Z640,(R Z4062 u86 86),Z640,Z640⟩,⟨Z1446,(R (R Z5204 u56 56) u120 120),Z1446,Z1446⟩,⟨(R u101 Z2316 101),(R (R Z6746 u4 4) u68 68),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3117 57),Z7301,(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u8 Z795 8),(R Z4342 u86 86),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u94 Z1648 94),(R Z5463 u86 86),(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨(R u108 Z2467 108),(R (R (R Z6821 u4 4) u68 68) u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨(R Z3285 u56 56),(R Z7595 u85 85),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3572,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,Z4686,Z1051,Z1051⟩,⟨(R u101 Z1940 101),Z5796,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2681,Z6944,Z2681,Z2681⟩⟩,⟨⟨Z481,Z3784,Z481,Z481⟩,⟨(R Z1329 u30 30),(R Z5114 u78 78),(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R Z2194 u44 44),Z6194,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2940 121),(R Z7129 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z682,(R Z4126 u78 78),Z682,Z682⟩,⟨(R u94 (R Z1548 u86 86) 94),(R (R Z5294 u56 56) u120 120),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R Z2351 u38 38),(R (R Z6764 u4 4) u68 68),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3175,Z7384,Z3175,Z3175⟩⟩,⟨⟨(R u65 Z866 65),Z4426,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1733 u38 38),(R Z5480 u86 86),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2541,(R (R Z6850 u4 4) u68 68),Z2541,Z2541⟩,⟨(R Z3316 u120 120),(R Z7665 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z3620,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1148,(R Z4916 u78 78),Z1148,Z1148⟩,⟨(R u101 Z1998 101),(R (R Z5848 u56 56) u120 120),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u37 Z2712 37),Z6972,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R u27 Z531 27),Z3830,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1378 91),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2255 108),(R Z6614 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2956 57),Z7192,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z754,Z4190,Z754,Z754⟩,⟨(R u91 Z1580 91),Z5360,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2392,(R (R Z6783 u4 4) u68 68),Z2392,Z2392⟩,⟨(R u94 Z3202 94),Z7478,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z918,(R (R Z4500 u56 56) u120 120),Z918,Z918⟩,⟨Z1787,(R (R (R Z5504 u56 56) u86 86) u120 120),Z1787,Z1787⟩,⟨Z2580,(R (R Z6873 u4 4) u68 68),Z2580,Z2580⟩,⟨Z3376,(R Z7774 u104 104),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3445,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z4582,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u108 Z1858 108),Z5685,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨Z2624,(R Z6904 u85 85),Z2624,Z2624⟩⟩,⟨⟨Z352,Z3691,Z352,Z352⟩,⟨(R Z1198 u85 85),(R Z5080 u78 78),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2126,(R (R Z5970 u4 4) u68 68),Z2126,Z2126⟩,⟨(R (R Z2801 u86 86) u120 120),(R Z7011 u104 104),(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩⟩,⟨⟨(R u108 Z595 108),Z3879,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u27 Z1403 27),(R Z5181 u78 78),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2275 108),(R (R Z6732 u4 4) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R Z3076 u44 44),(R Z7266 u104 104),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z778,(R (R Z4300 u56 56) u120 120),Z778,Z778⟩,⟨(R Z1632 u30 30),(R Z5437 u86 86),(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨Z2439,(R (R (R Z6806 u4 4) u68 68) u85 85),Z2439,Z2439⟩,⟨(R Z3263 u123 123),Z7553,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨Z35,Z3522,Z35,Z35⟩,⟨Z1028,Z4648,Z1028,Z1028⟩,⟨(R u101 Z1896 101),Z5754,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2656,Z6927,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z441 65),Z3746,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z5097 u78 78) u86 86),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨(R u108 Z2158 108),(R (R (R Z5999 u4 4) u68 68) u104 104),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R Z2854 u120 120),Z7038,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z656,Z4082,Z656,Z656⟩,⟨(R Z1468 u30 30),(R Z5213 u86 86),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨Z2325,(R (R Z6750 u4 4) u68 68),Z2325,Z2325⟩,⟨(R u121 Z3137 121),Z7333,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z813,(R (R (R Z4354 u56 56) u86 86) u120 120),Z813,Z813⟩,⟨Z1652,(R Z5467 u86 86),Z1652,Z1652⟩,⟨(R u108 Z2474 108),(R (R Z6826 u4 4) u68 68),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3293,(R (R Z7608 u85 85) u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3579,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1068,Z4708,Z1068,Z1068⟩,⟨(R u37 Z1960 37),(R (R Z5811 u56 56) u120 120),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2693,Z6949,Z2693,Z2693⟩⟩,⟨⟨Z488,Z3811,Z488,Z488⟩,⟨(R u94 Z1345 94),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u108 Z2200 108),(R Z6262 u104 104),(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u121 Z2944 121),(R Z7137 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z724,(R Z4138 u78 78),Z724,Z724⟩,⟨(R u94 (R (R Z1552 u78 78) u86 86) 94),(R (R Z5308 u56 56) u120 120),(R u94 (R (R Z1552 u78 78) u86 86) 94),(R u94 (R (R Z1552 u78 78) u86 86) 94)⟩,⟨Z2361,(R (R Z6769 u4 4) u68 68),Z2361,Z2361⟩,⟨Z3187,Z7408,Z3187,Z3187⟩⟩,⟨⟨Z894,Z4438,Z894,Z894⟩,⟨Z1751,(R Z5486 u86 86),Z1751,Z1751⟩,⟨Z2554,(R (R Z6854 u4 4) u68 68),Z2554,Z2554⟩,⟨Z3323,Z7737,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z272 u38 38),Z3637,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1158,(R (R Z5053 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u8 Z2018 8),(R (R Z5857 u56 56) u120 120),(R u8 Z2018 8),(R u8 Z2018 8)⟩,⟨(R u101 Z2732 101),Z6977,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R u91 Z548 91),Z3841,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1383 91),(R Z5158 u78 78),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2259 108),(R (R Z6714 u4 4) u68 68),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2976 121),Z7199,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z759,Z4218,Z759,Z759⟩,⟨(R u91 Z1590 91),(R (R Z5378 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2404,(R (R Z6788 u4 4) u68 68),Z2404,Z2404⟩,⟨Z3211,(R (R Z7493 u85 85) u104 104),Z3211,Z3211⟩⟩,⟨⟨Z929,Z4526,Z929,Z929⟩,⟨Z1801,(R Z5508 u86 86),Z1801,Z1801⟩,⟨Z2584,(R (R Z6877 u4 4) u68 68),Z2584,Z2584⟩,⟨Z3384,(R Z7804 u104 104),Z3384,Z3384⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3413,(R Z7811 u104 104),(R u1 Z5 1)⟩,⟨(R Z934 u86 86),(R (R Z4540 u56 56) u120 120),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1815,Z5557,Z1815,Z1815⟩,⟨Z2589,(R (R Z6882 u4 4) u68 68),Z2589,Z2589⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3645,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1173,(R Z5066 u78 78),Z1173,Z1173⟩,⟨(R u57 Z2070 57),(R (R Z5869 u56 56) u120 120),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2753,(R Z6993 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R u91 Z558 91),Z3861,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1390 91),(R Z5163 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2264 108),(R (R Z6719 u4 4) u68 68),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2981 121),Z7209,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z765,Z4246,Z765,Z765⟩,⟨(R u91 Z1598 91),(R (R Z5393 u56 56) u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2424,(R (R (R Z6793 u4 4) u68 68) u85 85),Z2424,Z2424⟩,⟨Z3239,Z7506,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3463,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z989,Z4596,Z989,Z989⟩,⟨(R u37 Z1882 37),(R (R Z5702 u56 56) u120 120),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2639,Z6912,Z2639,Z2639⟩⟩,⟨⟨(R u8 Z362 8),Z3708,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1206,(R Z5085 u78 78),Z1206,Z1206⟩,⟨(R Z2141 u44 44),(R (R (R Z5978 u4 4) u68 68) u85 85),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨Z2806,Z7022,Z2806,Z2806⟩⟩,⟨⟨(R u108 Z610 108),Z3887,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1424 91),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u37 Z2296 37),(R (R Z6738 u4 4) u68 68),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3096,(R Z7271 u104 104),Z3096,Z3096⟩⟩,⟨⟨Z784,(R Z4326 u86 86),Z784,Z784⟩,⟨Z1641,(R (R (R Z5450 u56 56) u86 86) u120 120),Z1641,Z1641⟩,⟨Z2450,(R (R (R Z6813 u4 4) u68 68) u85 85),Z2450,Z2450⟩,⟨Z3270,(R Z7572 u85 85),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1038 u68 68),(R (R Z4660 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R u101 Z1902 101),(R (R Z5770 u56 56) u120 120),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2667,Z6936,Z2667,Z2667⟩⟩,⟨⟨Z459,Z3754,Z459,Z459⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5103 u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2163,(R (R Z6022 u4 4) u68 68),Z2163,Z2163⟩,⟨(R u57 Z2917 57),(R Z7087 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z670,Z4098,Z670,Z670⟩,⟨(R u94 Z1483 94),(R Z5221 u86 86),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2336,(R (R (R Z6756 u4 4) u68 68) u104 104),Z2336,Z2336⟩,⟨Z3155,Z7365,Z3155,Z3155⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4368 u86 86),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5472 u86 86),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u57 Z2490 57),(R (R Z6842 u4 4) u68 68),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3303,(R Z7629 u85 85),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3595,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1102,(R (R Z4717 u56 56) u120 120),Z1102,Z1102⟩,⟨(R u37 Z1971 37),(R (R Z5832 u56 56) u120 120),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2698 u120 120),(R Z6961 u85 85),(R Z2698 u120 120),(R Z2698 u120 120)⟩⟩,⟨⟨(R Z508 u78 78),Z3818,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1352 94),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2211,(R Z6426 u85 85),Z2211,Z2211⟩,⟨(R u57 Z2949 57),Z7174,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z737,(R Z4156 u78 78),Z737,Z737⟩,⟨(R u27 Z1560 27),(R Z5318 u86 86),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2379 u78 78),(R (R Z6775 u4 4) u68 68),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3195,Z7447,Z3195,Z3195⟩⟩,⟨⟨Z904,Z4462,Z904,Z904⟩,⟨Z1761,(R Z5492 u86 86),Z1761,Z1761⟩,⟨Z2570,(R (R (R Z6860 u4 4) u68 68) u104 104),Z2570,Z2570⟩,⟨Z3335,(R Z7746 u104 104),Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3432,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u27 Z945 27),Z4554,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1821,(R (R Z5582 u56 56) u120 120),Z1821,Z1821⟩,⟨Z2593,Z6891,Z2593,Z2593⟩⟩,⟨⟨(R u8 Z308 8),Z3663,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1183,(R Z5072 u78 78),Z1183,Z1183⟩,⟨(R u121 Z2100 121),(R (R Z5954 u4 4) u68 68),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6998,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨Z577,Z3866,Z577,Z577⟩,⟨(R u27 Z1396 27),(R Z5171 u78 78),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2268 108),(R (R Z6725 u4 4) u68 68),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7228,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z771,Z4270,Z771,Z771⟩,⟨Z1625,Z5401,Z1625,Z1625⟩,⟨Z2431,(R (R (R Z6798 u4 4) u68 68) u104 104),Z2431,Z2431⟩,⟨Z3247,Z7525,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3491,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1012 u4 4),Z4614,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u101 Z1889 101),Z5707,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2645 u123 123),Z6917,(R Z2645 u123 123),(R Z2645 u123 123)⟩⟩,⟨⟨(R u8 Z369 8),Z3719,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u8 Z1213 8),(R (R Z5089 u78 78) u86 86),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2148,(R (R Z5983 u4 4) u68 68),Z2148,Z2148⟩,⟨(R Z2830 u56 56),Z7027,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z628,(R Z4052 u78 78),Z628,Z628⟩,⟨(R u91 Z1428 91),(R Z5192 u78 78),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2310 101),(R (R Z6743 u4 4) u68 68),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3105,Z7297,Z3105,Z3105⟩⟩,⟨⟨(R u8 Z791 8),(R Z4334 u86 86),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u94 Z1645 94),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R Z2461 u44 44),(R (R (R Z6817 u4 4) u68 68) u85 85),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3277,(R Z7576 u85 85),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3568,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1043,Z4672,Z1043,Z1043⟩,⟨(R u101 Z1937 101),(R (R Z5783 u56 56) u120 120),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2675,Z6941,Z2675,Z2675⟩⟩,⟨⟨Z475,Z3760,Z475,Z475⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z5111 u56 56) u78 78) u120 120),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2188,Z6062,Z2188,Z2188⟩,⟨(R u121 Z2932 121),Z7109,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z676,Z4120,Z676,Z676⟩,⟨(R u94 Z1533 94),Z5278,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2345,(R (R Z6761 u4 4) u68 68),Z2345,Z2345⟩,⟨Z3166,(R Z7375 u104 104),Z3166,Z3166⟩⟩,⟨⟨(R u1 Z836 1),(R (R Z4406 u56 56) u120 120),(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u121 Z2525 121),(R (R Z6846 u4 4) u68 68),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3313,(R Z7661 u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3615,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,Z4728,Z1111,Z1111⟩,⟨(R u101 Z1995 101),Z5841,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u37 Z2706 37),(R Z6967 u85 85),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z512,Z3823,Z512,Z512⟩,⟨(R u27 Z1365 27),(R Z5150 u78 78),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2252 108),(R Z6570 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u57 Z2953 57),Z7187,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z751,(R (R (R Z4175 u56 56) u78 78) u120 120),Z751,Z751⟩,⟨(R u27 Z1570 27),(R (R Z5336 u56 56) u120 120),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2385,(R (R Z6779 u4 4) u68 68),Z2385,Z2385⟩,⟨(R u94 Z3199 94),(R Z7467 u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z909,Z4478,Z909,Z909⟩,⟨Z1772,(R Z5497 u86 86),Z1772,Z1772⟩,⟨Z2577,(R (R Z6870 u4 4) u68 68),Z2577,Z2577⟩,⟨Z3372,(R Z7770 u104 104),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3437,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u91 Z970 91),Z4572,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1846 108),Z5670,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2618,Z6901,Z2618,Z2618⟩⟩,⟨⟨(R Z348 u72 72),Z3670,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R Z1195 u85 85),(R Z5077 u78 78),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2112,(R (R Z5959 u4 4) u68 68),Z2112,Z2112⟩,⟨Z2784,Z7005,Z2784,Z2784⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),Z3875,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u27 Z1400 27),(R Z5175 u78 78),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2272 108),(R (R Z6729 u4 4) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R Z3073 u44 44),Z7252,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z775,Z4284,Z775,Z775⟩,⟨(R Z1629 u30 30),(R (R Z5413 u56 56) u120 120),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2435,(R (R Z6803 u4 4) u68 68),Z2435,Z2435⟩,⟨(R Z3259 u123 123),(R Z7542 u104 104),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3512,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1019,(R (R Z4634 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u101 Z1893 101),(R (R Z5747 u56 56) u120 120),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2650,Z6923,Z2650,Z2650⟩⟩,⟨⟨(R u1 Z415 1),Z3742,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1232,(R (R Z5094 u78 78) u86 86),Z1232,Z1232⟩,⟨(R u108 Z2155 108),(R (R Z5995 u4 4) u68 68),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨Z2850,Z7032,Z2850,Z2850⟩⟩,⟨⟨Z642,Z4070,Z642,Z642⟩,⟨Z1447,Z5205,Z1447,Z1447⟩,⟨(R u101 Z2317 101),(R (R Z6747 u4 4) u68 68),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z3118 57),Z7303,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z796,(R Z4343 u86 86),Z796,Z796⟩,⟨Z1649,(R Z5464 u86 86),Z1649,Z1649⟩,⟨(R u108 Z2468 108),(R (R Z6823 u4 4) u68 68),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨(R Z3288 u56 56),(R (R Z7597 u85 85) u104 104),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3574,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1065,Z4692,Z1065,Z1065⟩,⟨(R u101 Z1941 101),Z5800,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2682,Z6945,Z2682,Z2682⟩⟩,⟨⟨Z483,Z3795,Z483,Z483⟩,⟨(R Z1330 u30 30),(R Z5128 u78 78),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R Z2195 u44 44),(R Z6202 u104 104),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2941 121),Z7133,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z684,(R (R Z4130 u78 78) u86 86),Z684,Z684⟩,⟨(R u94 (R Z1549 u78 78) 94),Z5301,(R u94 (R Z1549 u78 78) 94),(R u94 (R Z1549 u78 78) 94)⟩,⟨(R Z2353 u38 38),(R (R Z6765 u4 4) u68 68),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R Z3180 u30 30),Z7385,(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨(R Z878 u85 85),Z4430,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R Z1734 u38 38),(R Z5481 u86 86),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2544,(R (R Z6851 u4 4) u68 68),Z2544,Z2544⟩,⟨Z3317,Z7673,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z3632,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1151,(R Z4920 u78 78),Z1151,Z1151⟩,⟨(R u101 Z1999 101),(R (R Z5849 u56 56) u120 120),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u37 Z2714 37),Z6973,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R u91 Z541 91),Z3833,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1379 91),(R Z5154 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2256 108),(R Z6618 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2973 121),(R Z7194 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z755,Z4202,Z755,Z755⟩,⟨(R u91 Z1584 91),Z5361,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2394,(R (R Z6784 u4 4) u68 68),Z2394,Z2394⟩,⟨(R u94 Z3203 94),Z7482,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z923,Z4514,Z923,Z923⟩,⟨Z1788,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1788,Z1788⟩,⟨Z2581,(R (R Z6874 u4 4) u68 68),Z2581,Z2581⟩,⟨Z3378,(R Z7775 u104 104),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3446,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z979 91),Z4586,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5689 u56 56) u120 120),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2626,Z6905,Z2626,Z2626⟩⟩,⟨⟨(R u8 Z355 8),Z3692,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R Z1200 u85 85),(R Z5081 u78 78),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2135,(R (R Z5973 u4 4) u68 68),Z2135,Z2135⟩,⟨(R (R Z2802 u86 86) u120 120),(R Z7012 u104 104),(R (R Z2802 u86 86) u120 120),(R (R Z2802 u86 86) u120 120)⟩⟩,⟨⟨(R u108 Z598 108),Z3880,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1404 27),(R (R (R Z5183 u56 56) u78 78) u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2276,(R (R Z6733 u4 4) u68 68),Z2276,Z2276⟩,⟨(R Z3077 u44 44),(R Z7267 u104 104),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u8 Z779 8),Z4304,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨(R u94 Z1634 94),(R Z5444 u86 86),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2443,(R (R (R Z6808 u4 4) u68 68) u85 85),Z2443,Z2443⟩,⟨Z3264,Z7554,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1030,Z4650,Z1030,Z1030⟩,⟨(R u101 Z1897 101),(R (R Z5757 u56 56) u120 120),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2657,Z6928,Z2657,Z2657⟩⟩,⟨⟨(R u65 Z443 65),Z3747,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨(R u108 Z2159 108),(R (R Z6006 u4 4) u68 68),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R Z2855 u120 120),Z7047,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R Z665 u78 78),Z4088,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1469 u30 30),(R Z5214 u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2329,(R (R (R Z6751 u4 4) u68 68) u85 85),Z2329,Z2329⟩,⟨(R u121 Z3138 121),(R Z7335 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z822,(R (R (R Z4355 u56 56) u86 86) u120 120),Z822,Z822⟩,⟨Z1657,(R Z5468 u86 86),Z1657,Z1657⟩,⟨Z2477,(R (R Z6827 u4 4) u68 68),Z2477,Z2477⟩,⟨Z3294,(R (R Z7609 u85 85) u104 104),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3589,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R (R Z4710 u56 56) u120 120),Z1096,Z1096⟩,⟨(R u37 Z1961 37),(R (R Z5812 u56 56) u120 120),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2694 u120 120),(R Z6951 u104 104),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z499,Z3813,Z499,Z499⟩,⟨Z1347,(R Z5135 u78 78),Z1347,Z1347⟩,⟨(R u108 Z2201 108),(R Z6350 u85 85),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R (R u121 Z2945 121) u123 123),Z7144,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z726,(R Z4140 u78 78),Z726,Z726⟩,⟨Z1553,Z5310,Z1553,Z1553⟩,⟨Z2367,(R (R Z6770 u4 4) u68 68),Z2367,Z2367⟩,⟨(R u94 Z3188 94),(R (R Z7415 u85 85) u104 104),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z896,Z4442,Z896,Z896⟩,⟨Z1752,(R Z5487 u86 86),Z1752,Z1752⟩,⟨Z2557,(R (R Z6855 u4 4) u68 68),Z2557,Z2557⟩,⟨Z3325,(R Z7742 u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),Z3639,(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1161,(R Z5057 u78 78),Z1161,Z1161⟩,⟨(R u8 Z2029 8),(R (R Z5859 u56 56) u120 120),(R u8 Z2029 8),(R u8 Z2029 8)⟩,⟨(R u101 Z2734 101),Z6978,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R u91 Z550 91),Z3854,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1384 91),(R Z5159 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2260 108),(R (R Z6715 u4 4) u68 68),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2977 121),Z7201,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z760,Z4222,Z760,Z760⟩,⟨(R u91 Z1591 91),Z5383,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2406,(R (R Z6789 u4 4) u68 68),Z2406,Z2406⟩,⟨Z3219,(R Z7495 u85 85),Z3219,Z3219⟩⟩,⟨⟨(R Z930 u86 86),Z4528,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1811,Z5530,Z1811,Z1811⟩,⟨Z2585,(R (R Z6878 u4 4) u68 68),Z2585,Z2585⟩,⟨Z3385,(R Z7806 u104 104),Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3415,Z7835,(R u1 Z6 1)⟩,⟨(R Z935 u86 86),Z4546,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1817,Z5564,Z1817,Z1817⟩,⟨Z2590,(R (R Z6883 u4 4) u68 68),Z2590,Z2590⟩⟩,⟨⟨Z300,Z3649,Z300,Z300⟩,⟨Z1180,(R (R (R Z5069 u56 56) u78 78) u120 120),Z1180,Z1180⟩,⟨(R u57 Z2076 57),(R (R Z5870 u56 56) u120 120),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2758,Z6995,Z2758,Z2758⟩⟩,⟨⟨Z560,Z3862,Z560,Z560⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z5165 u78 78),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u108 Z2265 108),(R (R Z6721 u4 4) u68 68),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2982 121),Z7211,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z766,Z4250,Z766,Z766⟩,⟨Z1603,Z5394,Z1603,Z1603⟩,⟨Z2427,(R (R Z6794 u4 4) u68 68),Z2427,Z2427⟩,⟨Z3241,Z7507,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3465,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z4598,Z1002,Z1002⟩,⟨(R u37 Z1883 37),(R (R Z5703 u56 56) u120 120),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2641 u123 123),Z6913,(R Z2641 u123 123),(R Z2641 u123 123)⟩⟩,⟨⟨(R u8 Z363 8),Z3713,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u8 Z1207 8),(R Z5086 u78 78),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2144 108),(R (R (R Z5979 u4 4) u68 68) u85 85),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2824,Z7023,Z2824,Z2824⟩⟩,⟨⟨(R Z612 u68 68),Z3890,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u91 Z1425 91),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2299,(R (R Z6739 u4 4) u68 68),Z2299,Z2299⟩,⟨(R u108 Z3097 108),Z7278,(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u8 Z785 8),(R Z4327 u86 86),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1642,(R Z5451 u86 86),Z1642,Z1642⟩,⟨Z2451,(R (R (R Z6814 u4 4) u68 68) u85 85),Z2451,Z2451⟩,⟨Z3271,(R Z7573 u85 85),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3550,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1039 u68 68),Z4664,(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R u101 Z1903 101),Z5772,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R Z2668 u56 56),Z6937,(R Z2668 u56 56),(R Z2668 u56 56)⟩⟩,⟨⟨Z465,Z3755,Z465,Z465⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5105 u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2168,Z6034,Z2168,Z2168⟩,⟨(R u57 Z2924 57),(R Z7097 u85 85),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z672,(R (R Z4106 u56 56) u120 120),Z672,Z672⟩,⟨(R Z1499 u85 85),Z5233,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2339,(R (R Z6758 u4 4) u68 68),Z2339,Z2339⟩,⟨Z3158,(R Z7371 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z828 u72 72),Z4382,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z5473 u86 86),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2516 121),(R (R Z6843 u4 4) u68 68),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3306,(R Z7644 u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1105,(R (R Z4718 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u37 Z1972 37),(R (R Z5834 u56 56) u120 120),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2699 u120 120),(R (R Z6963 u85 85) u104 104),(R Z2699 u120 120),(R Z2699 u120 120)⟩⟩,⟨⟨Z509,Z3820,Z509,Z509⟩,⟨Z1357,(R Z5147 u78 78),Z1357,Z1357⟩,⟨(R Z2222 u123 123),(R Z6442 u85 85),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u57 Z2950 57),Z7178,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z739,(R Z4164 u78 78),Z739,Z739⟩,⟨(R u27 Z1564 27),(R Z5319 u86 86),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2380 u78 78),(R (R Z6776 u4 4) u68 68),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3196,(R Z7462 u104 104),Z3196,Z3196⟩⟩,⟨⟨Z906,Z4466,Z906,Z906⟩,⟨Z1762,(R Z5493 u86 86),Z1762,Z1762⟩,⟨Z2571,(R (R (R Z6861 u4 4) u68 68) u104 104),Z2571,Z2571⟩,⟨Z3337,(R Z7747 u104 104),Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3433,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z954 27),Z4558,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1824,(R (R Z5613 u56 56) u120 120),Z1824,Z1824⟩,⟨Z2594,Z6892,Z2594,Z2594⟩⟩,⟨⟨Z326,Z3665,Z326,Z326⟩,⟨Z1184,(R (R Z5073 u78 78) u86 86),Z1184,Z1184⟩,⟨(R u121 Z2102 121),(R (R Z5955 u4 4) u68 68),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7001 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),Z3868,(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u27 Z1397 27),(R Z5172 u78 78),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2269 108),(R (R Z6726 u4 4) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7232,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z772,Z4272,Z772,Z772⟩,⟨Z1626,(R (R Z5404 u56 56) u120 120),Z1626,Z1626⟩,⟨Z2432,(R (R Z6800 u4 4) u68 68),Z2432,Z2432⟩,⟨Z3251,Z7527,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3495,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1014 u4 4),Z4618,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u101 Z1890 101),(R (R Z5713 u56 56) u120 120),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2646 u123 123),(R Z6919 u85 85),(R Z2646 u123 123),(R Z2646 u123 123)⟩⟩,⟨⟨(R u8 Z373 8),Z3722,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u8 Z1215 8),(R (R Z5090 u78 78) u86 86),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2150,(R (R Z5990 u4 4) u68 68),Z2150,Z2150⟩,⟨(R Z2831 u56 56),Z7029,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z637,Z4058,Z637,Z637⟩,⟨(R u91 Z1429 91),(R Z5193 u86 86),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u101 Z2311 101),(R (R Z6744 u4 4) u68 68),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z3106 57),Z7298,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u8 Z792 8),(R Z4336 u86 86),(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u94 Z1646 94),(R Z5461 u86 86),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u108 Z2462 108),(R (R Z6819 u4 4) u68 68),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3280,(R (R Z7589 u85 85) u104 104),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3569,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z4678 u56 56) u120 120),Z1044,Z1044⟩,⟨(R u101 Z1938 101),(R (R Z5784 u56 56) u120 120),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2676,Z6942,Z2676,Z2676⟩⟩,⟨⟨Z478,Z3762,Z478,Z478⟩,⟨Z1307,(R Z5112 u78 78),Z1307,Z1307⟩,⟨(R Z2191 u44 44),(R Z6070 u104 104),(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u121 Z2934 121),Z7114,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z678,(R Z4122 u78 78),Z678,Z678⟩,⟨(R u94 Z1539 94),(R (R Z5281 u56 56) u120 120),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨Z2348,(R (R Z6762 u4 4) u68 68),Z2348,Z2348⟩,⟨Z3169,(R Z7376 u104 104),Z3169,Z3169⟩⟩,⟨⟨(R u1 Z842 1),(R (R Z4408 u56 56) u120 120),(R u1 Z842 1),(R u1 Z842 1)⟩,⟨Z1712,(R Z5478 u86 86),Z1712,Z1712⟩,⟨(R u121 Z2529 121),(R (R Z6847 u4 4) u68 68),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨(R Z3314 u120 120),(R Z7662 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z3616,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨Z1114,Z4730,Z1114,Z1114⟩,⟨(R u101 Z1996 101),(R (R Z5843 u56 56) u120 120),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u37 Z2708 37),(R Z6968 u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u27 Z518 27),Z3824,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1371 27),(R Z5151 u78 78),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2253 108),Z6594,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u57 Z2954 57),Z7188,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z752,(R (R (R Z4176 u56 56) u78 78) u120 120),Z752,Z752⟩,⟨(R u27 Z1571 27),Z5356,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2388,(R (R (R Z6780 u4 4) u68 68) u85 85),Z2388,Z2388⟩,⟨(R u94 Z3200 94),Z7474,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z911,Z4488,Z911,Z911⟩,⟨Z1773,(R (R (R Z5499 u56 56) u86 86) u120 120),Z1773,Z1773⟩,⟨Z2578,(R (R Z6871 u4 4) u68 68),Z2578,Z2578⟩,⟨Z3373,(R Z7771 u104 104),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3441,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z971 91),(R (R Z4574 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1847,Z5673,Z1847,Z1847⟩,⟨Z2621,Z6902,Z2621,Z2621⟩⟩,⟨⟨(R Z349 u72 72),Z3689,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨(R Z1196 u85 85),(R Z5078 u78 78),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2117,(R (R Z5962 u4 4) u68 68),Z2117,Z2117⟩,⟨Z2796,Z7008,Z2796,Z2796⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z3876,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u27 Z1401 27),(R Z5176 u78 78),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2273 108),(R (R Z6730 u4 4) u68 68),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3074,Z7254,Z3074,Z3074⟩⟩,⟨⟨Z776,Z4286,Z776,Z776⟩,⟨(R Z1630 u30 30),(R (R Z5414 u56 56) u120 120),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨Z2437,(R (R Z6804 u4 4) u68 68),Z2437,Z2437⟩,⟨(R Z3260 u123 123),(R Z7543 u104 104),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1022,(R (R Z4636 u56 56) u120 120),Z1022,Z1022⟩,⟨(R u101 Z1894 101),(R (R Z5748 u56 56) u120 120),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2651,(R Z6924 u104 104),Z2651,Z2651⟩⟩,⟨⟨(R u65 Z434 65),Z3743,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1248 u72 72) u86 86),(R (R Z5095 u78 78) u86 86),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R u108 Z2156 108),(R (R (R Z5997 u4 4) u68 68) u104 104),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨Z2852,Z7035,Z2852,Z2852⟩⟩,⟨⟨Z643,Z4072,Z643,Z643⟩,⟨Z1461,Z5206,Z1461,Z1461⟩,⟨(R u101 Z2320 101),(R (R Z6748 u4 4) u68 68),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z3132 121),(R Z7312 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u8 Z797 8),(R Z4344 u86 86),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1650,(R Z5465 u86 86),Z1650,Z1650⟩,⟨Z2471,(R (R Z6824 u4 4) u68 68),Z2471,Z2471⟩,⟨(R Z3290 u56 56),(R (R Z7606 u85 85) u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩⟩,⟨⟨⟨Z88,Z3575,Z88,Z88⟩,⟨Z1066,(R (R Z4694 u56 56) u120 120),Z1066,Z1066⟩,⟨(R Z1957 u104 104),Z5805,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨Z2687,(R Z6946 u85 85),Z2687,Z2687⟩⟩,⟨⟨Z484,Z3799,Z484,Z484⟩,⟨Z1331,(R Z5129 u78 78),Z1331,Z1331⟩,⟨(R u108 Z2197 108),Z6210,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2942 121),Z7134,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z686,(R (R Z4131 u78 78) u86 86),Z686,Z686⟩,⟨(R u94 (R (R Z1550 u78 78) u86 86) 94),Z5305,(R u94 (R (R Z1550 u78 78) u86 86) 94),(R u94 (R (R Z1550 u78 78) u86 86) 94)⟩,⟨(R Z2354 u38 38),(R (R (R Z6766 u4 4) u68 68) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3181 u30 30),(R Z7398 u85 85),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z883,Z4434,Z883,Z883⟩,⟨(R Z1735 u38 38),(R (R (R Z5484 u56 56) u86 86) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2547,(R (R Z6852 u4 4) u68 68),Z2547,Z2547⟩,⟨Z3319,Z7675,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z247,Z3633,Z247,Z247⟩,⟨Z1152,(R Z4960 u86 86),Z1152,Z1152⟩,⟨(R u101 Z2000 101),Z5850,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u37 Z2716 37),(R Z6974 u104 104),(R u37 Z2716 37),(R u37 Z2716 37)⟩⟩,⟨⟨(R u91 Z544 91),Z3835,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1380 91),(R Z5155 u78 78),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2257 108),(R Z6622 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2974 121),Z7196,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z757,Z4210,Z757,Z757⟩,⟨(R u91 Z1585 91),(R (R Z5369 u56 56) u120 120),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2401,(R (R (R Z6785 u4 4) u68 68) u104 104),Z2401,Z2401⟩,⟨(R u94 Z3204 94),(R Z7489 u85 85),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z924,Z4518,Z924,Z924⟩,⟨Z1791,(R Z5506 u86 86),Z1791,Z1791⟩,⟨Z2582,(R (R Z6875 u4 4) u68 68),Z2582,Z2582⟩,⟨Z3380,Z7789,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3447,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z980 91),Z4588,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1878 37),Z5696,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2627,Z6907,Z2627,Z2627⟩⟩,⟨⟨(R u8 Z356 8),Z3694,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1201,(R Z5082 u78 78),Z1201,Z1201⟩,⟨Z2136,(R (R Z5974 u4 4) u68 68),Z2136,Z2136⟩,⟨(R (R Z2803 u86 86) u120 120),(R Z7013 u104 104),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩⟩,⟨⟨Z603,Z3881,Z603,Z603⟩,⟨(R u91 Z1421 91),(R Z5184 u78 78),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u37 Z2278 37),(R (R Z6734 u4 4) u68 68),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u108 Z3090 108),(R Z7268 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z780,Z4310,Z780,Z780⟩,⟨(R u94 Z1635 94),(R Z5445 u86 86),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2444,(R (R (R Z6809 u4 4) u68 68) u85 85),Z2444,Z2444⟩,⟨Z3265,Z7562,Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1033,(R (R Z4657 u56 56) u120 120),Z1033,Z1033⟩,⟨(R u101 Z1898 101),Z5759,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2661,Z6931,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z447 65),Z3749,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z5099 u78 78) u86 86),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2160,(R (R Z6010 u4 4) u68 68),Z2160,Z2160⟩,⟨(R Z2856 u120 120),Z7072,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z666 u78 78),Z4090,(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1470 u30 30),(R Z5215 u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2332,(R (R Z6752 u4 4) u68 68),Z2332,Z2332⟩,⟨(R u121 Z3142 121),Z7338,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R Z4356 u56 56) u86 86) u120 120),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R Z5469 u56 56) u86 86) u120 120),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u108 Z2480 108),(R (R Z6828 u4 4) u68 68),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3297,(R (R Z7610 u85 85) u104 104),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1098,(R (R Z4712 u56 56) u120 120),Z1098,Z1098⟩,⟨(R u37 Z1962 37),(R (R Z5813 u56 56) u120 120),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2695 u120 120),Z6953,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z501,Z3814,Z501,Z501⟩,⟨Z1348,(R Z5136 u78 78),Z1348,Z1348⟩,⟨(R u108 Z2203 108),(R Z6370 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨Z2946,(R Z7148 u104 104),Z2946,Z2946⟩⟩,⟨⟨Z728,(R Z4144 u78 78),Z728,Z728⟩,⟨(R u27 Z1554 27),Z5312,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2376,(R (R (R Z6771 u4 4) u68 68) u104 104),Z2376,Z2376⟩,⟨Z3192,(R Z7420 u85 85),Z3192,Z3192⟩⟩,⟨⟨Z897,Z4446,Z897,Z897⟩,⟨Z1755,(R Z5488 u86 86),Z1755,Z1755⟩,⟨Z2558,(R (R (R Z6857 u4 4) u68 68) u104 104),Z2558,Z2558⟩,⟨Z3326,(R Z7743 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z295 u72 72) u78 78),Z3641,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1163,(R (R Z5058 u78 78) u86 86),Z1163,Z1163⟩,⟨(R (R Z2032 u38 38) u56 56),(R (R Z5863 u56 56) u120 120),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u101 Z2738 101),Z6979,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u91 Z554 91),Z3858,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1385 91),(R Z5160 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2261 108),(R (R Z6716 u4 4) u68 68),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2978 121),(R Z7202 u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z761,Z4226,Z761,Z761⟩,⟨(R u91 Z1592 91),(R (R Z5386 u56 56) u120 120),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2407,(R (R Z6790 u4 4) u68 68),Z2407,Z2407⟩,⟨Z3220,(R Z7498 u85 85),Z3220,Z3220⟩⟩,⟨⟨(R Z931 u86 86),Z4530,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1812,(R (R Z5547 u56 56) u120 120),Z1812,Z1812⟩,⟨Z2586,(R (R Z6879 u4 4) u68 68),Z2586,Z2586⟩,⟨Z3386,(R Z7807 u104 104),Z3386,Z3386⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40506 ok40506)
