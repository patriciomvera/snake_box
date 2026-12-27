import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s40070 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3522875) (lf 891820483728162884) (lf 90119)) (node (lf 8412526040113556504708) (lf 131956428505155) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 565315) (lf 1080981571198697536) (lf 565315) (lf 565315)) (node (lf 1117024664419893416) (lf 8707583855704349605900) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 783713206245908614) (lf 3178861) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 15906218125) (lf 1144008873016803372) (lf 15906218125) (lf 15906218125)) (node (lf 14832738445) (lf 16577036300) (lf 14832738445) (lf 14832738445)) (node (lf 16175194289) (lf 8781370833098833657870) (lf 16175194289) (lf 16175194289))) (node (node (lf 85232590831888008332066826) (lf 900827138058944536) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417827) (lf 8412553050711841521688) (lf 417827) (lf 417827)) (node (lf 16711852185) (lf 1062937480237834272) (lf 16711852185) (lf 16711852185)) (node (lf 8523833435) (lf 96767358402586) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625756967207516225564) (lf 878300895061114926) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845856923) (lf 9298167905236374257692) (lf 16845856923) (lf 16845856923)) (node (lf 15504007331) (lf 1062958375723958342) (lf 15504007331) (lf 15504007331)) (node (lf 3195149) (lf 990879887542419488) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3342663) (lf 130855037943876) (lf 1597603)) (node (lf 1384489) (lf 139654084452478) (lf 1384489) (lf 1384489)) (node (lf 8412634141899923931268) (lf 1080987069293789256) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1925347) (lf 96766418878476) (lf 1925347) (lf 1925347))) (node (node (lf 221203) (lf 3408249) (lf 221203) (lf 221203)) (node (lf 97318524477583) (lf 1026930675867746376) (lf 97318524477583) (lf 97318524477583)) (node (lf 184724396580942) (lf 990869989521514510) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056419) (lf 8707655914397899292686) (lf 2056419) (lf 2056419))) (node (node (lf 51129237069837) (lf 900827138327379996) (lf 51129237069837) (lf 51129237069837)) (node (lf 93696104730989123072213014) (lf 9372080980121890029592) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255135771) (lf 990882084149420068) (lf 8255135771) (lf 8255135771)) (node (lf 70926889492573) (lf 10335420442) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 123708011454621) (lf 131954483036212) (lf 123708011454621) (lf 123708011454621)) (node (lf 12148121757) (lf 9371810772940340330536) (lf 12148121757) (lf 12148121757)) (node (lf 16443613413) (lf 130849870561360) (lf 16443613413) (lf 16443613413)) (node (lf 3162395) (lf 8117450188125295378468) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355835527) (lf 3490133) (lf 13288603718) (lf 13355835527)) (node (lf 12550791341) (lf 900805697045331996) (lf 12550791341) (lf 12550791341)) (node (lf 1646665) (lf 9372063005305799114848) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 990868890010124300) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1243039678521868306) (lf 3473791) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 35737416605737) (lf 131956428898400) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241820741) (lf 882803943590625306) (lf 6241820741) (lf 6241820741)) (node (lf 7852564533) (lf 9530114062) (lf 7852564533) (lf 7852564533))) (node (node (lf 990879889489084556) (lf 1135014319085289502) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1515577) (lf 1080958479038251036) (lf 1515577) (lf 1515577)) (node (lf 68725718556701) (lf 98418102501424) (lf 68725718556701) (lf 68725718556701)) (node (lf 14093889002893577470014) (lf 90170691190816) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1368227) (lf 1008913531800387648) (lf 1368227) (lf 1368227)) (node (lf 8523341883) (lf 9298023798844391161900) (lf 8523341883) (lf 8523341883)) (node (lf 13208400238163494748198) (lf 1466496) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3522851) (lf 120957285662756) (lf 3522851) (lf 3522851)))) (node (node (node (lf 112711552868493) (lf 3375457) (lf 14764998748) (lf 112711552868493)) (node (lf 15906250925) (lf 1134993977180651550) (lf 15906250925) (lf 15906250925)) (node (lf 12175328519692063621130) (lf 792710503654096908) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 140203907735787) (lf 6493947546356924235790) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1253401) (lf 117660831580246) (lf 1253401) (lf 1253401)) (node (lf 106114751766673) (lf 6862891440528599253016) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430134423) (lf 1112479278651703328) (lf 14430134423) (lf 14430134423)) (node (lf 974935) (lf 720660608143589402) (lf 974935) (lf 974935))) (node (node (lf 855771900802187406) (lf 1116999921246863400) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953526425) (lf 9297996768450533867548) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 13153894451) (lf 1843297) (lf 1843297)) (node (lf 70926620958785) (lf 8781532972581023940640) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10773348927599370608674) (lf 1144024269602144328) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 70922862583841) (lf 1080987067548958766) (lf 70922862583841) (lf 70922862583841)) (node (lf 16175128745) (lf 5903651734897633214476) (lf 16175128745) (lf 16175128745)) (node (lf 3375413) (lf 108863462883376) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286739) (lf 3440961) (lf 8781541999571487998020) (lf 286739)) (node (lf 3154452519) (lf 1144037463741677664) (lf 3154452519) (lf 3154452519)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (node (lf 7315742819) (lf 7231862344203410636812) (lf 7315742819) (lf 7315742819))) (node (node (lf 927837191354310790) (lf 3342701) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 34637904994319) (lf 1008908580776837178) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436465223) (lf 1071933685114978316) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 7305649321597894688782) (lf 1007735) (lf 1007735))) (node (node (lf 102815008776339) (lf 131951596077067) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466531) (lf 8265006119719660945432) (lf 1466531) (lf 1466531)) (node (lf 16711753881) (lf 1071955128343183392) (lf 16711753881) (lf 16711753881)) (node (lf 16980599019) (lf 8117450182627737239578) (lf 16980599019) (lf 16980599019))) (node (node (lf 123705863954589) (lf 1026927929101942830) (lf 123705863954589) (lf 123705863954589)) (node (lf 16980123835) (lf 1144046257217454108) (lf 16980123835) (lf 16980123835)) (node (lf 59930162520101) (lf 135802974634054) (lf 59930162520101) (lf 59930162520101)) (node (lf 3326221) (lf 8781713116566119088160) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 1071964472044535876) (lf 13221798021)) (node (lf 3288670245) (lf 702645114417414168) (lf 3288670245) (lf 3288670245)) (node (lf 56630151028807) (lf 1080990367828721736) (lf 56630151028807) (lf 56630151028807)) (node (lf 59930565189677) (lf 882782498147827724) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 14161207443) (lf 3539321) (lf 14161207443) (lf 14161207443)) (node (lf 11745419407) (lf 1135017066924834888) (lf 11745419407) (lf 11745419407)) (node (lf 6107619411) (lf 1062947927880466446) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 8117450176030667472910) (lf 1859763) (lf 1859763))) (node (node (lf 6241361933) (lf 131951864864796) (lf 6241361933) (lf 6241361933)) (node (lf 1515671) (lf 6346436651858344083484) (lf 1515671) (lf 1515671)) (node (lf 14832853147) (lf 16577232932) (lf 14832853147) (lf 14832853147)) (node (lf 14020088513050675347548) (lf 120956614574106) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 123708011454609) (lf 878307492936286266) (lf 123708011454609) (lf 123708011454609)) (node (lf 864793395117523100) (lf 9298167911833444024360) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16443547813) (lf 8590909520) (lf 16443547813) (lf 16443547813)) (node (lf 3326235) (lf 882795695508586532) (lf 3326235) (lf 3326235)))) (node (node (node (lf 145138219417606) (lf 3424599) (lf 14764703824) (lf 145138219417606)) (node (lf 128655344124076) (lf 1026906486611935260) (lf 128655344124076) (lf 128655344124076)) (node (lf 5436416069) (lf 1144052859924365436) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007368015970476) (lf 120955675049996) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1237015) (lf 85771571191836) (lf 1237015) (lf 1237015)) (node (lf 106114751783085) (lf 131956697333860) (lf 106114751783085) (lf 106114751783085)) (node (lf 14295916741) (lf 84667764465690) (lf 14295916741) (lf 14295916741)) (node (lf 16712114389) (lf 120955809267726) (lf 16712114389) (lf 16712114389))) (node (node (lf 17044242358287) (lf 878297596123529256) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639541) (lf 9150368772665060474908) (lf 8120639541) (lf 8120639541)) (node (lf 12839492372788973043740) (lf 990888683031461936) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1148555360443678910) (lf 7231916398394055458848) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 29139809902627) (lf 1116999922857476160) (lf 29139809902627) (lf 29139809902627)) (node (lf 12953575599) (lf 9371846803936382615596) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 5682236762817187397644) (lf 16040911047) (lf 16040911047)) (node (lf 3408169) (lf 129753378816036) (lf 3408169) (lf 3408169)))) (node (node (node (lf 918828892453732493) (lf 3375461) (lf 130857722298476) (lf 918828892453732493)) (node (lf 1417357) (lf 1008898685172187176) (lf 1417357) (lf 1417357)) (node (lf 1925325) (lf 891789696731340812) (lf 1925325) (lf 1925325)) (node (lf 140203907735759) (lf 8117261024846317568014) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 466969) (lf 16107724944) (lf 466969) (lf 466969)) (node (lf 132504104607913) (lf 9297861658262689251352) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430150857) (lf 882793492458659872) (lf 14430150857) (lf 14430150857)) (node (lf 2023639) (lf 8781370839695903424538) (lf 2023639) (lf 2023639))) (node (node (lf 18144022470681) (lf 878300894926897196) (lf 18144022470681) (lf 18144022470681)) (node (lf 9150449853405299277976) (lf 1080969474154692636) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010214945) (lf 1062957276212330564) (lf 70925010214945) (lf 70925010214945)) (node (lf 3195139) (lf 108862389141536) (lf 3195139) (lf 3195139))) (node (node (lf 125906229436579) (lf 1035944475614822484) (lf 125906229436579) (lf 125906229436579)) (node (lf 11806492703664705568800) (lf 7822257255745224917044) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16175112393) (lf 7305604284502109274124) (lf 16175112393) (lf 16175112393)) (node (lf 3522869) (lf 990888681219424304) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 1062957271447371844) (lf 1204357)) (node (lf 6912598055) (lf 1135032463510175844) (lf 6912598055) (lf 6912598055)) (node (lf 1613893) (lf 1135039060378615872) (lf 1613893) (lf 1613893)) (node (lf 13355992209000642732130) (lf 90169349013516) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 97317584773261) (lf 3309935) (lf 97317584773261) (lf 97317584773261)) (node (lf 61027123585039) (lf 900825488254632000) (lf 61027123585039) (lf 61027123585039)) (node (lf 5302181903) (lf 1112473779885522958) (lf 5302181903) (lf 5302181903)) (node (lf 2023669) (lf 8707601871202370748430) (lf 2023669) (lf 2023669))) (node (node (lf 981886983818403986) (lf 1135014318682636312) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 12416622757) (lf 9371846792941266337816) (lf 12416622757) (lf 12416622757)) (node (lf 1117010369560772760) (lf 882803944261713956) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17114816731) (lf 882790197950447642) (lf 17114816731) (lf 17114816731))) (node (node (lf 106113677910161) (lf 1144021519413788718) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980074669) (lf 9371846796239801221150) (lf 16980074669) (lf 16980074669)) (node (lf 13134604257418382426148) (lf 655411) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3260687) (lf 7305703376888051138596) (lf 3260687) (lf 3260687)))) (node (node (node (lf 188423) (lf 3178833) (lf 1071965570347958342) (lf 188423)) (node (lf 97318121824421) (lf 900803498022076440) (lf 97318121824421) (lf 97318121824421)) (node (lf 98531217785703672605851654) (lf 9298276015816687157320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517228) (lf 8781532961585907662860) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 5704458259) (lf 3391869) (lf 5704458259) (lf 5704458259)) (node (lf 16040452239) (lf 131955623592020) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 98415821193230) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 882783600880680974) (lf 8389599349) (lf 8389599349))) (node (node (lf 121506840682651) (lf 1144021518205829148) (lf 121506840682651) (lf 121506840682651)) (node (lf 1466519) (lf 8264898035527627112476) (lf 1466519) (lf 1466519)) (node (lf 1810525) (lf 98417297588260) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 129752707727386) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 8265006124671624773776) (lf 1026927929907249210) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1135009372759752860) (lf 9372062974519473537064) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 130307497435301) (lf 16577691740) (lf 130307497435301) (lf 130307497435301)) (node (lf 3490079) (lf 8707755005684329529380) (lf 3490079) (lf 3490079)))) (node (node (node (lf 106507) (lf 3391835) (lf 15838576720) (lf 106507)) (node (lf 26941055082509) (lf 1134992877669023772) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646791) (lf 1112467182681440268) (lf 1646791) (lf 1646791)) (node (lf 61030076833839) (lf 129751768203276) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10671562903) (lf 94567664214060) (lf 10671562903) (lf 10671562903)) (node (lf 97318524493969) (lf 1117019161089736806) (lf 97318524493969) (lf 97318524493969)) (node (lf 16443416773) (lf 990890334647713818) (lf 16443416773) (lf 16443416773)) (node (lf 16980549813) (lf 129751902421006) (lf 16980549813) (lf 16980549813))) (node (node (lf 88521357615247) (lf 900827139132686376) (lf 88521357615247) (lf 88521357615247)) (node (lf 3825541145) (lf 1080962877084827676) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218653) (lf 16577331248) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023841377) (lf 96767761055776) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 55528894275619) (lf 963880284506996808) (lf 55528894275619) (lf 55528894275619)) (node (lf 12819325087) (lf 9298167914032467279916) (lf 12819325087) (lf 12819325087)) (node (lf 131407143297191) (lf 7231763265011608305676) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359023) (lf 1071946879858491428) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9961593097067773902854) (lf 3539301) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318390243469) (lf 864785696119324716) (lf 97318390243469) (lf 97318390243469)) (node (lf 1794243) (lf 98415686582284) (lf 1794243) (lf 1794243)) (node (lf 9372026984762366017742) (lf 6051252710184853962766) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 101165808427158) (lf 878287699444989976) (lf 101165808427158) (lf 101165808427158)) (node (lf 8855301943827497320616) (lf 1080956279746527256) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16711950551) (lf 891811143248035872) (lf 16711950551) (lf 16711950551)) (node (lf 1693419988264583224) (lf 738675006653104154) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 53328528793625) (lf 954870334929666092) (lf 53328528793625) (lf 53328528793625)) (node (lf 11585104751532957909018) (lf 8265042150715703230492) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101304993) (lf 107760730431556) (lf 15101304993) (lf 15101304993)) (node (lf 3547567) (lf 990879885126402080) (lf 3547567) (lf 3547567))) (node (node (lf 99517145063557) (lf 1144030866671910996) (lf 99517145063557) (lf 99517145063557)) (node (lf 12953575601) (lf 1080969475765305396) (lf 12953575601) (lf 12953575601)) (node (lf 16712081609) (lf 693631317019148300) (lf 16712081609) (lf 16712081609)) (node (lf 3473719) (lf 120958090969136) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1335431) (lf 3342661) (lf 8707854102468317904964) (lf 1335431)) (node (lf 15503515811) (lf 1135033563021803622) (lf 15503515811) (lf 15503515811)) (node (lf 1459221260487139394) (lf 9372081002112122585152) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1941739) (lf 7231916387398939181068) (lf 1941739) (lf 1941739))) (node (node (lf 96767761850510) (lf 3473779) (lf 96767761850510) (lf 96767761850510)) (node (lf 11879702695) (lf 1135012668878323776) (lf 11879702695) (lf 11879702695)) (node (lf 16040714383) (lf 806241099852414990) (lf 16040714383) (lf 16040714383)) (node (lf 2007219) (lf 7305703364793423233038) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 878296495806578716) (lf 18143888236557) (lf 18143888236557)) (node (lf 466995) (lf 1117024659184746520) (lf 466995) (lf 466995)) (node (lf 6241869907) (lf 90165322604580) (lf 6241869907) (lf 6241869907)) (node (lf 9372081034554964132026) (lf 8707755000186771390490) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 106113677893785) (lf 963877534721294388) (lf 106113677893785) (lf 106113677893785)) (node (lf 16980123829) (lf 9297969753449839362088) (lf 16980123829) (lf 16980123829)) (node (lf 15369789605) (lf 129754385449040) (lf 15369789605) (lf 15369789605)) (node (lf 3195157) (lf 8707655926492527198244) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3293521) (lf 8781641079862801956934) (lf 2617368583)) (node (lf 11879653541) (lf 783712106733486108) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 1117024664016584800) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091621) (lf 108861046964236) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5704491033) (lf 3539325) (lf 5704491033) (lf 5704491033)) (node (lf 1450033) (lf 1117010364996714582) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 806234503587856410) (lf 1744981) (lf 1744981)) (node (lf 8389566565) (lf 8707754993589701623822) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805813389) (lf 1008913529518686238) (lf 10805813389) (lf 10805813389)) (node (lf 1368215) (lf 9371702679952213475356) (lf 1368215) (lf 1368215)) (node (lf 51133398294557) (lf 882802291974373424) (lf 51133398294557) (lf 51133398294557)) (node (lf 1139548161054703836) (lf 7231862355198526914592) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10699552943005363372067) (lf 1144021520219095098) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 4362592287) (lf 7379508371979579588652) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 15839158380) (lf 61029808365639) (lf 61029808365639)) (node (lf 3326241) (lf 11006509092) (lf 3326241) (lf 3326241)))) (node (node (node (lf 147336437276682) (lf 3244381) (lf 129750962896976) (lf 147336437276682)) (node (lf 1351139265060642852) (lf 900806796556959774) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 647179) (lf 1112477078286237708) (lf 647179) (lf 647179)) (node (lf 13503584176538450182190) (lf 1062926486464200716) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 10671546503) (lf 107214867136570) (lf 10671546503) (lf 10671546503)) (node (lf 132503030849681) (lf 1135043455203901560) (lf 132503030849681) (lf 132503030849681)) (node (lf 1540295949585891350) (lf 1112518860668239898) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 9298276040562678857908) (lf 1062927585975828494) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 87421577519247) (lf 1026927928699289640) (lf 87421577519247) (lf 87421577519247)) (node (lf 12416622761) (lf 8264979100320919928860) (lf 12416622761) (lf 12416622761)) (node (lf 9298167940976811344028) (lf 135802840023108) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70927023611969) (lf 882793493264105504) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 55528894341157) (lf 1035937878545055816) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325151) (lf 9372080991117006307372) (lf 17114325151) (lf 17114325151)) (node (lf 15504023753) (lf 78074720927756) (lf 15504023753) (lf 15504023753)) (node (lf 3178801) (lf 8707746005082144538672) (lf 3178801) (lf 3178801)))) (node (node (node (lf 96217938927759) (lf 3457383) (lf 96217938927759) (lf 96217938927759)) (node (lf 130304007577741) (lf 1026915282704957484) (lf 130304007577741) (lf 130304007577741)) (node (lf 14832738501) (lf 1112510063635562508) (lf 14832738501) (lf 14832738501)) (node (lf 9372026984762097385646) (lf 720654011073822734) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 32437673615379) (lf 878297595049787416) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855301943827363070096) (lf 7379535382582227583000) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 15101239497) (lf 990879885126164512) (lf 15101239497) (lf 15101239497)) (node (lf 2056315) (lf 7231916395095520575514) (lf 2056315) (lf 2056315))) (node (node (lf 53330676293661) (lf 131954482970668) (lf 53330676293661) (lf 53330676293661)) (node (lf 1532059) (lf 1080980469271134236) (lf 1532059) (lf 1532059)) (node (lf 7181492323) (lf 990900781685899334) (lf 7181492323) (lf 7181492323)) (node (lf 3227913) (lf 87969520812064) (lf 3227913) (lf 3227913))) (node (node (lf 6641602578041397330052) (lf 1135024766928781398) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953460897) (lf 8265042170506912530496) (lf 12953460897) (lf 12953460897)) (node (lf 1117024664420122824) (lf 7305631306099873546252) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3391803) (lf 129754184122416) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 8117459212916736180292) (lf 155655)) (node (lf 8412526040113757855876) (lf 131956429316192) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 581699) (lf 1080987068756918336) (lf 581699) (lf 581699)) (node (lf 1117024664285675688) (lf 8781370831999322030092) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 927828394321764486) (lf 3195245) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1433647) (lf 131953073455150) (lf 1433647) (lf 1433647)) (node (lf 15906480269) (lf 1062947927746248716) (lf 15906480269) (lf 15906480269)) (node (lf 16175177905) (lf 720654014295048206) (lf 16175177905) (lf 16175177905))) (node (node (lf 85232590957989897477251082) (lf 954870333587488792) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 417811) (lf 8486340027006813945880) (lf 417811) (lf 417811)) (node (lf 16711950537) (lf 1062947929088426016) (lf 16711950537) (lf 16711950537)) (node (lf 8523833403) (lf 8707655920994969059354) (lf 8523833403) (lf 8523833403))) (node (node (lf 10625756967207516225560) (lf 878307492130979886) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953542837) (lf 9371954881531346681884) (lf 12953542837) (lf 12953542837)) (node (lf 8634112179769926238370) (lf 1071965574978715718) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244301) (lf 129753110380576) (lf 3244301) (lf 3244301)))) (node (node (node (lf 873787397950718084) (lf 3457353) (lf 13154385988) (lf 873787397950718084)) (node (lf 2751782949) (lf 1135043458626453624) (lf 2751782949) (lf 2751782949)) (node (lf 8412670170696942895236) (lf 9298167929425630068808) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2056427) (lf 8707655913298387664908) (lf 2056427) (lf 2056427))) (node (node (lf 679955) (lf 3424633) (lf 679955) (lf 679955)) (node (lf 105015240155279) (lf 1035937875122503752) (lf 105015240155279) (lf 105015240155279)) (node (lf 184724396580936) (lf 1112510063769780238) (lf 184724396580936) (lf 184724396580936)) (node (lf 2056403) (lf 8781442890692871716878) (lf 2056403) (lf 2056403))) (node (node (lf 2214830093) (lf 954870333855924252) (lf 2214830093) (lf 2214830093)) (node (lf 1515699) (lf 6862900449926877265948) (lf 1515699) (lf 1515699)) (node (lf 12765696388745191374874) (lf 1112510065246175268) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 68727329366109) (lf 1062934181703188506) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 106113677861009) (lf 1116999922052169780) (lf 106113677861009) (lf 106113677861009)) (node (lf 16980025517) (lf 9371846801737359360040) (lf 16980025517) (lf 16980025517)) (node (lf 15906676933) (lf 135805658841168) (lf 15906676933) (lf 15906676933)) (node (lf 3195163) (lf 107763145932836) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355901063) (lf 3539285) (lf 8781713137456840015942) (lf 13355901063)) (node (lf 15772016813) (lf 954848892573876252) (lf 15772016813) (lf 15772016813)) (node (lf 44535120453701) (lf 9372081019704308629600) (lf 44535120453701) (lf 44535120453701)) (node (lf 9298240007368016167116) (lf 9395896332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1243039680132481042) (lf 3309953) (lf 1243039680132481042) (lf 1243039680132481042)) (node (lf 1369121227842879528) (lf 1117015862554853472) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 7852433477) (lf 1112496870435356698) (lf 7852433477) (lf 7852433477)) (node (lf 7852433461) (lf 1062927584633421838) (lf 7852433461) (lf 7852433461))) (node (node (lf 1302559) (lf 1144021518340046878) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 9297933718055750565916) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861204) (lf 96765009854512) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 14093884496544902529086) (lf 8707601881097975398432) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1859747) (lf 1026927930309902400) (lf 1859747) (lf 1859747)) (node (lf 4228243487) (lf 9371810775139363586092) (lf 4228243487) (lf 4228243487)) (node (lf 13208400242012120989734) (lf 1048695) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3227941) (lf 8707854084876131860516) (lf 3227941) (lf 3227941)))) (node (node (node (lf 774704907479523460) (lf 3440993) (lf 8781713149551467921500) (lf 774704907479523460)) (node (lf 1417381) (lf 864783497096069160) (lf 1417381) (lf 1417381)) (node (lf 1695949) (lf 792710508217499660) (lf 1695949) (lf 1695949)) (node (lf 132507192090799) (lf 7231817309306648477710) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 204823) (lf 123158389719136) (lf 204823) (lf 204823)) (node (lf 132504104607917) (lf 7084252369413516525592) (lf 132504104607917) (lf 132504104607917)) (node (lf 14430036119) (lf 792721498770374688) (lf 14430036119) (lf 14430036119)) (node (lf 2040055) (lf 8117288053041151606810) (lf 2040055) (lf 2040055))) (node (node (lf 855771900802154638) (lf 1135014319756378152) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 16711688377) (lf 7379562406379015110684) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 13154803780) (lf 70925010313297) (lf 70925010313297)) (node (lf 14167680482238421270592) (lf 882793496485330976) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 10773348927599370633253) (lf 963886881576763476) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 70922862534705) (lf 9150593962542034059310) (lf 70922862534705) (lf 70922862534705)) (node (lf 16711999689) (lf 6051225687487578062860) (lf 16711999689) (lf 16711999689)) (node (lf 3391797) (lf 8707755012281399296048) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3522881) (lf 891820486949388356) (lf 548883)) (node (lf 6912548903) (lf 1035953271707844708) (lf 6912548903) (lf 6912548903)) (node (lf 1630403) (lf 1080989267780206656) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 7305649320498383061004) (lf 8255283307) (lf 8255283307))) (node (node (lf 88520417992845) (lf 3162479) (lf 88520417992845) (lf 88520417992845)) (node (lf 61027123601455) (lf 1026922979286351930) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449747535) (lf 98415686975500) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 738668409583337486) (lf 1007699) (lf 1007699))) (node (node (lf 837756402579759250) (lf 131951596429336) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1466515) (lf 1080969473886257176) (lf 1466515) (lf 1466515)) (node (lf 1117015867253227720) (lf 1071944680231256096) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16980599003) (lf 107762474844186) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357598865) (lf 131954482987054) (lf 88521357598865) (lf 88521357598865)) (node (lf 12550840477) (lf 9298275991627431346204) (lf 12550840477) (lf 12550840477)) (node (lf 64328745918533) (lf 120952453726259) (lf 64328745918533) (lf 64328745918533)) (node (lf 3162383) (lf 1062937481580478496) (lf 3162383) (lf 3162383)))) (node (node (node (lf 107763146522757) (lf 3260747) (lf 990900775847329862) (lf 107763146522757)) (node (lf 3825541157) (lf 711652313672171544) (lf 3825541157) (lf 3825541157)) (node (lf 56630687899719) (lf 9371981927318366765128) (lf 56630687899719) (lf 56630687899719)) (node (lf 68726792429613) (lf 8117450174931155845132) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 1144024266179592264) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1112518859862933518) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 107761669537806) (lf 1728691) (lf 1728691))) (node (node (lf 10478164982626875817996) (lf 131954482839580) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 2023609) (lf 6862945485923151052828) (lf 2023609) (lf 2023609)) (node (lf 14698569883) (lf 1062947929356861476) (lf 14698569883) (lf 14698569883)) (node (lf 139105067180253) (lf 8707854079378573721626) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7084274890716363292816) (lf 900827140340645946) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1135012671697354924) (lf 9371954888128416448552) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 15369543845) (lf 16576938064) (lf 15369543845) (lf 15369543845)) (node (lf 3490077) (lf 891802891542118436) (lf 3490077) (lf 3490077)))) (node (node (node (lf 145140366901254) (lf 3473751) (lf 1062970465587003472) (lf 145140366901254)) (node (lf 128655344107682) (lf 1035913685866692636) (lf 128655344107682) (lf 128655344107682)) (node (lf 1477224663142154308) (lf 9372081032898448162936) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 9298226494919463764140) (lf 8707854071681992327180) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2080579607) (lf 107212853870620) (lf 2080579607) (lf 2080579607)) (node (lf 97318524526737) (lf 1117018061578109028) (lf 97318524526737) (lf 97318524526737)) (node (lf 121510330785989) (lf 98416626106394) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114357) (lf 8707854072781503954958) (lf 16712114357) (lf 16712114357))) (node (node (lf 10551816850933027127318) (lf 878300894658461736) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 4362543145) (lf 9297942725255005323292) (lf 4362543145) (lf 4362543145)) (node (lf 12839492374438441811996) (lf 1112510066051481648) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 140204511772862) (lf 7305703374689027883040) (lf 140204511772862) (lf 140204511772862))) (node (node (lf 55528088969251) (lf 1135014321366990912) (lf 55528088969251) (lf 55528088969251)) (node (lf 12953575583) (lf 8265096202707324796972) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 5903597691702104670220) (lf 16040911015) (lf 16040911015)) (node (lf 3457321) (lf 130852890460196) (lf 3457321) (lf 3457321)))) (node (node (node (lf 918828892453707908) (lf 3391845) (lf 15838740588) (lf 918828892453707908)) (node (lf 1941677) (lf 131952670801960) (lf 1941677) (lf 1941677)) (node (lf 1695939) (lf 891811141905858572) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 8707556835206096961550) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3825475609) (lf 136352529252472) (lf 3825475609) (lf 3825475609)) (node (lf 132503030800529) (lf 6862900447727854010392) (lf 132503030800529) (lf 132503030800529)) (node (lf 16711868629) (lf 882803943993278496) (lf 16711868629) (lf 16711868629)) (node (lf 2039929) (lf 6493992588950267789338) (lf 2039929) (lf 2039929))) (node (node (lf 35736342749213) (lf 864785690951942188) (lf 35736342749213) (lf 35736342749213)) (node (lf 1531963) (lf 9150449837458353291292) (lf 1531963) (lf 1531963)) (node (lf 1585337444088905760) (lf 1071964475467087940) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 3227907) (lf 8707755003485306273824) (lf 3227907) (lf 3227907))) (node (node (lf 99517413531813) (lf 131955624009812) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705503264) (lf 8264979113515059462196) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16175112361) (lf 693631313797922828) (lf 16175112361) (lf 16175112361)) (node (lf 3359031) (lf 11811815472) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 1071964470836330564) (lf 1335429)) (node (lf 11342766243) (lf 1144039662764933220) (lf 11342766243) (lf 11342766243)) (node (lf 55531042054213) (lf 1144046259633373248) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040960235) (lf 8707601870102859120652) (lf 16040960235) (lf 16040960235))) (node (node (lf 87970662170764) (lf 3482023) (lf 87970662170764) (lf 87970662170764)) (node (lf 11142112670088899641358) (lf 1008911879311720512) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 7449731087) (lf 806232303759261710) (lf 7449731087) (lf 7449731087)) (node (lf 2056437) (lf 8781388847497343172622) (lf 2056437) (lf 2056437))) (node (node (lf 981886983952621714) (lf 1144021517937393688) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702591025317) (lf 1080980469002698776) (lf 134702591025317) (lf 134702591025317)) (node (lf 1117015867253129368) (lf 1112496871106445348) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816699) (lf 891797393983979546) (lf 17114816699) (lf 17114816699))) (node (node (lf 123705863954577) (lf 878307492533633076) (lf 123705863954577) (lf 123705863954577)) (node (lf 16980074653) (lf 7379472340983537303592) (lf 16980074653) (lf 16980074653)) (node (lf 13134604253569890156580) (lf 1466448) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293455) (lf 792723699739787300) (lf 3293455) (lf 3293455)))) (node (node (node (lf 319495) (lf 3211601) (lf 108860241739846) (lf 319495)) (node (lf 11342766245) (lf 711654512695427100) (lf 11342766245) (lf 11342766245)) (node (lf 98531217821732469624815622) (lf 9372062992111659581512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13429788191944845590572) (lf 882782501369053196) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 5704491027) (lf 3416479) (lf 5704491027) (lf 5704491027)) (node (lf 131403384938639) (lf 1117009265485086804) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 135799216537614) (lf 14430134419) (lf 14430134419)) (node (lf 8121131109) (lf 891790796914212878) (lf 8121131109) (lf 8121131109))) (node (node (lf 10537361549) (lf 878294296917508126) (lf 10537361549) (lf 10537361549)) (node (lf 1564839) (lf 1080956280014962716) (lf 1564839) (lf 1564839)) (node (lf 53332555817045) (lf 135800692932644) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980549869) (lf 130852219371546) (lf 16980549869) (lf 16980549869))) (node (node (lf 8265006124671624741008) (lf 131954483085370) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1135012671294636188) (lf 9372080988917983051816) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 134705543946405) (lf 1112518865097424988) (lf 134705543946405) (lf 134705543946405)) (node (lf 3522847) (lf 8781541981979301953572) (lf 3522847) (lf 3522847)))) (node (node (node (lf 122891) (lf 3539291) (lf 15972810832) (lf 122891)) (node (lf 59926672416805) (lf 1144000076923781148) (lf 59926672416805) (lf 59926672416805)) (node (lf 1646789) (lf 720652909616037900) (lf 1646789) (lf 1646789)) (node (lf 69826438324271) (lf 130851279847436) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14429659287) (lf 107213927612460) (lf 14429659287) (lf 14429659287)) (node (lf 132503030849705) (lf 136355549151352) (lf 132503030849705) (lf 132503030849705)) (node (lf 134705007206597) (lf 12013748250) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443547861) (lf 130851414065166) (lf 16443547861) (lf 16443547861))) (node (node (lf 105014166282395) (lf 954870334661230632) (lf 105014166282395) (lf 105014166282395)) (node (lf 8120639529) (lf 7084387479601361141788) (lf 8120639529) (lf 8120639529)) (node (lf 139103053717661) (lf 891820490371940420) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023841345) (lf 8707655924293503942688) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 29140078370853) (lf 1008916274136809483) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 1144046258291195948) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 7305550241306580729868) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408175) (lf 882802289357127728) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9961593105863866925062) (lf 3359079) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 130304007577765) (lf 900814493138354220) (lf 130304007577765) (lf 130304007577765)) (node (lf 1925315) (lf 135799081926668) (lf 1925315) (lf 1925315)) (node (lf 9372026984762366017710) (lf 6493974567954688507918) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1269787) (lf 878294296514854936) (lf 1269787) (lf 1269787)) (node (lf 8855234388183685070992) (lf 7379472332187444281368) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101255833) (lf 87966299349024) (lf 15101255833) (lf 15101255833)) (node (lf 1693423836756623416) (lf 8117306067439661121562) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 53330676293663) (lf 1008913530458210348) (lf 53330676293663) (lf 53330676293663)) (node (lf 1414197357163462682) (lf 1080973872201269276) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 15101296800) (lf 135802840416324) (lf 15101296800) (lf 15101296800)) (node (lf 3383707) (lf 10738073632) (lf 3383707) (lf 3383707))) (node (node (lf 125906229469349) (lf 1026938375871692886) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575585) (lf 9298023803242437673012) (lf 12953575585) (lf 12953575585)) (node (lf 16712081577) (lf 6051252709085342334988) (lf 16712081577) (lf 16712081577)) (node (lf 3506487) (lf 8707854091473201627184) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1597575) (lf 3162439) (lf 8781641078763290329156) (lf 1597575)) (node (lf 11745419399) (lf 1144040762276560998) (lf 11745419399) (lf 11745419399)) (node (lf 125908377247941) (lf 9371900862525073948744) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040943843) (lf 7305703363693911605260) (lf 16040943843) (lf 16040943843))) (node (node (lf 96767761850508) (lf 3539315) (lf 96767761850508) (lf 96767761850508)) (node (lf 12819243183) (lf 1144019868133081152) (lf 12819243183) (lf 12819243183)) (node (lf 1513262256791076936) (lf 882803942785318926) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2056439) (lf 792711605111881742) (lf 2056439) (lf 2056439))) (node (node (lf 51129505521691) (lf 878297595318222876) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 1135039057694261272) (lf 516153) (lf 516153)) (node (lf 8255152219) (lf 98417297195044) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 8781541976481743814682) (lf 2072701) (lf 2072701))) (node (node (lf 123705863938201) (lf 1008913530995081268) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953428125) (lf 8265006128515753967656) (lf 12953428125) (lf 12953428125)) (node (lf 130307497681093) (lf 129750358917200) (lf 130307497681093) (lf 130307497681093)) (node (lf 3227925) (lf 8781442902787499622436) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764852231) (lf 3342673) (lf 990900778263347270) (lf 4764852231)) (node (lf 12416524453) (lf 810733704497758236) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 1135039062526099552) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057823917) (lf 8707754992490189996044) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 5704687641) (lf 3359103) (lf 5704687641) (lf 5704687641)) (node (lf 26941189365801) (lf 1135024763506229334) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995625029) (lf 792718200235491354) (lf 51132995625029) (lf 51132995625029)) (node (lf 8389566549) (lf 8781541969884674048014) (lf 8389566549) (lf 8389566549))) (node (node (lf 121506840682637) (lf 1026927928028200990) (lf 121506840682637) (lf 121506840682637)) (node (lf 2023591) (lf 7084324429206577840156) (lf 2023591) (lf 2023591)) (node (lf 68725987057749) (lf 1112496871911751728) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 7305649331493499338784) (lf 2089087) (lf 2089087))) (node (node (lf 11208532131) (lf 900827140743299136) (lf 11208532131) (lf 11208532131)) (node (lf 8523358271) (lf 1080962878158569516) (lf 8523358271) (lf 8523358271)) (node (lf 61029808136231) (lf 15972810803) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359011) (lf 1062939679261327396) (lf 3359011) (lf 3359011)))) (node (node (node (lf 147337511018506) (lf 3277149) (lf 130850474541136) (lf 147337511018506)) (node (lf 11879686309) (lf 1008893187614048286) (lf 11879686309) (lf 11879686309)) (node (lf 745539) (lf 738667308125552652) (lf 745539) (lf 745539)) (node (lf 13503516619794991923246) (lf 1071933685718958092) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14429708439) (lf 107215269789760) (lf 14429708439) (lf 14429708439)) (node (lf 106114751766697) (lf 1144050654458658936) (lf 106114751766697) (lf 106114751766697)) (node (lf 12618104419007622332438) (lf 738678303241830432) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 991351) (lf 1071934785230585870) (lf 991351) (lf 991351))) (node (node (lf 105014032031887) (lf 1035935127954047016) (lf 105014032031887) (lf 105014032031887)) (node (lf 12416622745) (lf 8412553052910864777244) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976811278492) (lf 990899676335603763) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889590881) (lf 8117450185926272122912) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10773132750418941878306) (lf 131954818703432) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1581121) (lf 9297969756748374245422) (lf 1581121) (lf 1581121)) (node (lf 15504023721) (lf 8707502790911056789516) (lf 15504023721) (lf 15504023721)) (node (lf 3211569) (lf 8781532981377116962864) (lf 3211569) (lf 3211569)))) (node (node (node (lf 113810124972175) (lf 3506535) (lf 113810124972175) (lf 113810124972175)) (node (lf 11611185293) (lf 131952939237420) (lf 11611185293) (lf 11611185293)) (node (lf 15906480325) (lf 9395658764) (lf 15906480325) (lf 15906480325)) (node (lf 9372022478413690945710) (lf 8117288046444081840142) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 50029859659795) (lf 878300893584719896) (lf 50029859659795) (lf 50029859659795)) (node (lf 1466419) (lf 7822257240352062128152) (lf 1466419) (lf 1466419)) (node (lf 16711950549) (lf 10737836064) (lf 16711950549) (lf 16711950549)) (node (lf 8523849851) (lf 7305703371390492999706) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293657) (lf 1116999921515298860) (lf 53330676293657) (lf 53330676293657)) (node (lf 2056379) (lf 9298113862040845713436) (lf 2056379) (lf 2056379)) (node (lf 6913024035) (lf 1112510067527876678) (lf 6913024035) (lf 6913024035)) (node (lf 3260681) (lf 120957017227296) (lf 3260681) (lf 3260681))) (node (node (lf 8412526040113757855906) (lf 1144031966183538774) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115288670369) (lf 1080973874617188416) (lf 106115288670369) (lf 106115288670369)) (node (lf 1117024664420122792) (lf 720652911562194956) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3440955) (lf 130853695766576) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286727) (lf 3375425) (lf 108864805060676) (lf 286727)) (node (lf 1368103) (lf 1117015865977405536) (lf 1368103) (lf 1368103)) (node (lf 680003) (lf 9150593972437638709312) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 720652914783420428) (lf 1925227) (lf 1925227))) (node (node (lf 927837190414786694) (lf 3244397) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26941189316623) (lf 900818891184865332) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062970472097415308) (lf 1071933684510515212) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507124990128) (lf 6493992582353198022670) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85232590957988797898440714) (lf 1008913529116033048) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1482931) (lf 9150422813661565763608) (lf 1482931) (lf 1482931)) (node (lf 15101141145) (lf 1062937480976498720) (lf 15101141145) (lf 15101141145)) (node (lf 8255266875) (lf 7305793443383040573466) (lf 8255266875) (lf 8255266875))) (node (node (lf 10625756967207516209176) (lf 900827139535339566) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953542829) (lf 1117024659453181980) (lf 12953542829) (lf 12953542829)) (node (lf 1876069) (lf 108860241657907) (lf 1876069) (lf 1876069)) (node (lf 3260685) (lf 130852622024736) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 8781713136357328388164) (lf 11074117765)) (node (lf 3288670247) (lf 1144050657881211000) (lf 3288670247) (lf 3288670247)) (node (lf 8412670172895966150788) (lf 9371954905720602493000) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1941613) (lf 8781442889593360089100) (lf 1941613) (lf 1941613))) (node (node (lf 1812127763) (lf 3449251) (lf 1812127763) (lf 1812127763)) (node (lf 131404458762415) (lf 131954818285640) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 9529876494) (lf 5839167571) (lf 5839167571)) (node (lf 2056371) (lf 7305793436785970806798) (lf 2056371) (lf 2056371))) (node (node (lf 6241394717) (lf 1008913529384468508) (lf 6241394717) (lf 6241394717)) (node (lf 1564857) (lf 7084261378811794538524) (lf 1564857) (lf 1564857)) (node (lf 14832853203) (lf 11006271524) (lf 14832853203) (lf 14832853203)) (node (lf 14020102025499227619436) (lf 1071941381092147226) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 123705863905425) (lf 1135014320561684532) (lf 123705863905425) (lf 123705863905425)) (node (lf 16980025501) (lf 1080987067146305576) (lf 16980025501) (lf 16980025501)) (node (lf 15906676901) (lf 8590590003) (lf 15906676901) (lf 15906676901)) (node (lf 3244315) (lf 8707745998485074772004) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13356032135) (lf 3359063) (lf 1062958372301406278) (lf 13356032135)) (node (lf 102266259734690) (lf 963856091828633628) (lf 102266259734690) (lf 102266259734690)) (node (lf 4899528773) (lf 1135043461646352504) (lf 4899528773) (lf 4899528773)) (node (lf 9298240007368016167084) (lf 1062926485121794060) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1243039680132513810) (lf 107215269134347) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 1369129474381430828) (lf 1135030261064368224) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 12544308438262509879364) (lf 891811142845382682) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980582645) (lf 1071934784022380558) (lf 16980582645) (lf 16980582645))) (node (node (lf 18144022454287) (lf 774711499381112872) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639465) (lf 6862972507520915324956) (lf 3825639465) (lf 3825639465)) (node (lf 12839366271999406669852) (lf 135801497845808) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 140204578824383) (lf 8781388857392947822624) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 1351717) (lf 1035935129564659776) (lf 1351717) (lf 1351717)) (node (lf 8523341855) (lf 8265042159511796252716) (lf 8523341855) (lf 8523341855)) (node (lf 16040911075) (lf 2023552) (lf 16040911075) (lf 16040911075)) (node (lf 3309861) (lf 8781641061171104284708) (lf 3309861) (lf 3309861)))) (node (node (node (lf 918820095555379332) (lf 3514795) (lf 1062970466929311836) (lf 918820095555379332)) (node (lf 11611185293) (lf 900812294115098664) (lf 11611185293) (lf 11611185293)) (node (lf 1679555) (lf 882803942651101196) (lf 1679555) (lf 1679555)) (node (lf 140203907735783) (lf 7305604285601620901902) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 2214797335) (lf 125357412974692) (lf 2214797335) (lf 2214797335)) (node (lf 132503030833297) (lf 8264843990133075312664) (lf 132503030833297) (lf 132503030833297)) (node (lf 1108003719927611542) (lf 792721503333777440) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089207) (lf 87971265249306) (lf 2089207) (lf 2089207))) (node (node (lf 855771350710796430) (lf 1144021519011135528) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12416524441) (lf 7896071240443822080028) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 13154312260) (lf 53332555735073) (lf 53332555735073)) (node (lf 14167680482238152835136) (lf 891800692518862880) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 95119098552483) (lf 1008922877850550356) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862469153) (lf 9298276001523035996206) (lf 70922862469153) (lf 70922862469153)) (node (lf 16711999657) (lf 6493947545257412608012) (lf 16711999657) (lf 16711999657)) (node (lf 3473717) (lf 8781541988576371720240) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 9518817198302440800262) (lf 3547567) (lf 990899676335702084) (lf 9518817198302440800262)) (node (lf 3154436131) (lf 131956697751652) (lf 3154436131) (lf 3154436131)) (node (lf 1728707) (lf 1080990367291850816) (lf 1728707) (lf 1728707)) (node (lf 7449960547) (lf 738667310071709708) (lf 7449960547) (lf 7449960547))) (node (node (lf 97316511015053) (lf 3211631) (lf 97316511015053) (lf 97316511015053)) (node (lf 61026184060943) (lf 1116994971833925690) (lf 61026184060943) (lf 61026184060943)) (node (lf 5436465167) (lf 135799082319884) (lf 5436465167) (lf 5436465167)) (node (lf 811091) (lf 8117306060842591354894) (lf 811091) (lf 811091))) (node (node (lf 981871590655615122) (lf 131954482806808) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1482805) (lf 9298023787849274884120) (lf 1482805) (lf 1482805)) (node (lf 1008923978503880856) (lf 792723697793630244) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980598971) (lf 8707745992987516633114) (lf 16980598971) (lf 16980598971))) (node (node (lf 106113677910169) (lf 1116999921649516590) (lf 106113677910169) (lf 106113677910169)) (node (lf 16980074677) (lf 9372062967922403770396) (lf 16980074677) (lf 16980074677)) (node (lf 59930162274341) (lf 120954265763920) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211535) (lf 1071944680835235872) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1105927) (lf 3293515) (lf 13288210502) (lf 1105927)) (node (lf 3825606697) (lf 756688309945958424) (lf 3825606697) (lf 3825606697)) (node (lf 56629748359175) (lf 1135039060915486792) (lf 56629748359175) (lf 56629748359175)) (node (lf 1639378441399517284) (lf 107761535320076) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 945853788618670227) (lf 3219847) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819226767) (lf 1008922874427998292) (lf 12819226767) (lf 12819226767)) (node (lf 14698586323) (lf 1071955127135223822) (lf 14698586323) (lf 14698586323)) (node (lf 9224480056518695862450) (lf 8707745986390446866446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 88521223397517) (lf 1116999920441557020) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564851) (lf 7084306414808068325404) (lf 1564851) (lf 1564851)) (node (lf 16846119067) (lf 1071955128611618852) (lf 16846119067) (lf 16846119067)) (node (lf 16980599021) (lf 8781641055673546145818) (lf 16980599021) (lf 16980599021))) (node (node (lf 8264866511433774596240) (lf 954870335869190202) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1135012671697354908) (lf 1135039058768003112) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134706081079493) (lf 14764703795) (lf 134706081079493) (lf 134706081079493)) (node (lf 3408159) (lf 8117459195324550135844) (lf 3408159) (lf 3408159)))) (node (node (node (lf 145140367032326) (lf 3490135) (lf 1071977664975962192) (lf 145140367032326)) (node (lf 128655344124066) (lf 131951865495580) (lf 128655344124066) (lf 128655344124066)) (node (lf 13490512069) (lf 135801497608240) (lf 13490512069) (lf 13490512069)) (node (lf 9298240007367613317292) (lf 8781641047976964751372) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5838675991) (lf 107212988088350) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849709) (lf 1135032460087623780) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832804037) (lf 135800021450778) (lf 14832804037) (lf 14832804037)) (node (lf 16980549861) (lf 8781641049076476379150) (lf 16980549861) (lf 16980549861))) (node (node (lf 10551816850933027094542) (lf 878304193193394216) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 4362543129) (lf 9371729701549977747484) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218709) (lf 11811577904) (lf 139103322218709) (lf 139103322218709)) (node (lf 140204243271870) (lf 792721500716531744) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 29140078338083) (lf 1144021520621748288) (lf 29140078338083) (lf 29140078338083)) (node (lf 17114341567) (lf 9298113870836938735660) (lf 17114341567) (lf 17114341567)) (node (lf 15503777959) (lf 6051171644292049518604) (lf 15503777959) (lf 15503777959)) (node (lf 3522857) (lf 11006902308) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1171471) (lf 3424613) (lf 15972958318) (lf 1171471)) (node (lf 15906218125) (lf 1134999474738790440) (lf 15906218125) (lf 15906218125)) (node (lf 1794255) (lf 891789700019830796) (lf 1794255) (lf 1794255)) (node (lf 140203773452463) (lf 8781343811501069385742) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10805780631) (lf 138551552508028) (lf 10805780631) (lf 10805780631)) (node (lf 132504104607889) (lf 6862945483724127797272) (lf 132504104607889) (lf 132504104607889)) (node (lf 14430150809) (lf 882793495881351200) (lf 14430150809) (lf 14430150809)) (node (lf 1693423836756623476) (lf 7231862351899992031258) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 53328528793629) (lf 878307491996762156) (lf 53328528793629) (lf 53328528793629)) (node (lf 1414164371814629402) (lf 9298023790048298139676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585337444088807456) (lf 107760730013747) (lf 1585337444088807456) (lf 1585337444088807456)) (node (lf 3252619) (lf 8781541979780278698016) (lf 3252619) (lf 3252619))) (node (node (lf 95119098552453) (lf 1117009268907638868) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228421268019740704) (lf 9150422829054728552500) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16711983305) (lf 8117261023746805940236) (lf 16711983305) (lf 16711983305)) (node (lf 3408183) (lf 1062946276331094064) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 107760730112068) (lf 1597573)) (node (lf 11745435815) (lf 131956831969382) (lf 11745435815) (lf 11745435815)) (node (lf 1459212463588810818) (lf 9298276011418640646208) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 15906726115) (lf 8781388846397831544844) (lf 15906726115) (lf 15906726115))) (node (node (lf 96766755192972) (lf 3359091) (lf 96766755192972) (lf 96766755192972)) (node (lf 11142328850567662002214) (lf 131954281414720) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16040714439) (lf 1112477078420455438) (lf 16040714439) (lf 16040714439)) (node (lf 2007267) (lf 738668412804562958) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 878294296783290396) (lf 1286173) (lf 1286173)) (node (lf 16443154597) (lf 9298167903037351002136) (lf 16443154597) (lf 16443154597)) (node (lf 1117015867118911640) (lf 891802890870874148) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16846250171) (lf 8117459189826991996954) (lf 16846250171) (lf 16846250171))) (node (node (lf 123708011454623) (lf 900827139937992756) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953493677) (lf 6862999535715749363752) (lf 12953493677) (lf 12953493677)) (node (lf 15906676963) (lf 974928) (lf 15906676963) (lf 15906676963)) (node (lf 3326223) (lf 8117360116132747804708) (lf 3326223) (lf 3326223)))) (node (node (node (lf 581639) (lf 3244369) (lf 120959567364166) (lf 581639)) (node (lf 11879653543) (lf 756690508969213980) (lf 11879653543) (lf 11879653543)) (node (lf 127008023060679) (lf 9372081006510169096264) (lf 127008023060679) (lf 127008023060679)) (node (lf 1639378441399468076) (lf 891789697402585100) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 5704687635) (lf 3441021) (lf 5704687635) (lf 5704687635)) (node (lf 131404458745999) (lf 1135023663994601556) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 720660606197432346) (lf 14698569875) (lf 14698569875)) (node (lf 8121131093) (lf 8117459183229922230286) (lf 8121131093) (lf 8121131093))) (node (node (lf 121506572230797) (lf 878307491057238046) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564823) (lf 9150341751067296202780) (lf 1564823) (lf 1564823)) (node (lf 68725987057755) (lf 882802288551682096) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549853) (lf 8781713113267584204826) (lf 16980549853) (lf 16980549853))) (node (node (lf 8265006124671490523280) (lf 1116999922454822970) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 4362592315) (lf 1080959579623637036) (lf 4362592315) (lf 4362592315)) (node (lf 9003074083391570215076) (lf 1071977669606621276) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211553) (lf 891802894763343908) (lf 3211553) (lf 3211553)))) (node (node (node (lf 221195) (lf 3178845) (lf 1048656) (lf 221195)) (node (lf 59926672416781) (lf 756691608480841758) (lf 59926672416781) (lf 59926672416781)) (node (lf 745551) (lf 806232303625043980) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 9396289548) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10671546515) (lf 107214061830190) (lf 10671546515) (lf 10671546515)) (node (lf 106114751783057) (lf 138554572406908) (lf 106114751783057) (lf 106114751783057)) (node (lf 1098999269653364932) (lf 16577151002) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16443547829) (lf 9530507278) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521357582479) (lf 963877533915988008) (lf 88521357582479) (lf 88521357582479)) (node (lf 8120639513) (lf 7379535384781250838556) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344076) (lf 1112497972765573188) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70927023808609) (lf 8781442900588476366880) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 55528357437477) (lf 1008916280780783688) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 9298276000423524368428) (lf 12819226783) (lf 12819226783)) (node (lf 16175128805) (lf 639588118269378572) (lf 16175128805) (lf 16175128805)) (node (lf 3440943) (lf 8117450194722365145136) (lf 3440943) (lf 3440943)))) (node (node (node (lf 9961593105864873598986) (lf 3408231) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11879686285) (lf 954857688666898476) (lf 11879686285) (lf 11879686285)) (node (lf 1925339) (lf 990868890009886732) (lf 1925339) (lf 1925339)) (node (lf 8855513644349823500462) (lf 7231844330904412749838) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 17044376608787) (lf 774702703288090648) (lf 17044376608787) (lf 17044376608787)) (node (lf 8855301943827497320592) (lf 8412490000317058220056) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14430052505) (lf 98417028759584) (lf 14430052505) (lf 14430052505)) (node (lf 2040053) (lf 90170288537626) (lf 2040053) (lf 2040053))) (node (node (lf 35736342732825) (lf 1026927928967725100) (lf 35736342732825) (lf 35736342732825)) (node (lf 1564859) (lf 9298059818845317169180) (lf 1564859) (lf 1564859)) (node (lf 6913040483) (lf 108863664291910) (lf 6913040483) (lf 6913040483)) (node (lf 3178761) (lf 1062937480238071840) (lf 3178761) (lf 3178761))) (node (node (lf 99517413499013) (lf 131955758227542) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691323553) (lf 9371846808334429126708) (lf 106115691323553) (lf 106115691323553)) (node (lf 16174882985) (lf 6493974566855176880140) (lf 16174882985) (lf 16174882985)) (node (lf 3522871) (lf 8781641067768174051376) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1335443) (lf 3211591) (lf 990899678751719492) (lf 1335443)) (node (lf 15503581351) (lf 136355549569144) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 9371909869724328706120) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16846282987) (lf 792710505600253964) (lf 16846282987) (lf 16846282987))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 11879702671) (lf 954873081829687368) (lf 11879702671) (lf 11879702671)) (node (lf 1513262256791076936) (lf 1112496869630050318) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2023651) (lf 8117360104038119899150) (lf 2023651) (lf 2023651))) (node (node (lf 1946378253) (lf 878300893853155356) (lf 1946378253) (lf 1946378253)) (node (lf 466983) (lf 9298275989428408090648) (lf 466983) (lf 466983)) (node (lf 6241869851) (lf 90167940087844) (lf 6241869851) (lf 6241869851)) (node (lf 70926889607277) (lf 891797397205205018) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 106113677893777) (lf 1026927929504596020) (lf 106113677893777) (lf 106113677893777)) (node (lf 16980123821) (lf 1080969474959999016) (lf 16980123821) (lf 16980123821)) (node (lf 130307497681061) (lf 135805524607056) (lf 130307497681061) (lf 130307497681061)) (node (lf 3277077) (lf 7305793448880598712356) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134610055) (lf 3375445) (lf 129755660517446) (lf 10134610055)) (node (lf 12416589993) (lf 837755302262030364) (lf 12416589993) (lf 12416589993)) (node (lf 8486466154191170060422) (lf 1144046261780856928) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091597) (lf 8781541968785162420236) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5704687645) (lf 3383707) (lf 5704687645) (lf 5704687645)) (node (lf 35737416622125) (lf 1026943870007279712) (lf 35737416622125) (lf 35737416622125)) (node (lf 5704933445) (lf 792718204798894106) (lf 5704933445) (lf 5704933445)) (node (lf 8389566517) (lf 891790800135438350) (lf 8389566517) (lf 8389566517))) (node (node (lf 14832378013) (lf 131954482855966) (lf 14832378013) (lf 14832378013)) (node (lf 2023575) (lf 7822194192156302082076) (lf 2023575) (lf 2023575)) (node (lf 53332555767837) (lf 891811144321777712) (lf 53332555767837) (lf 53332555767837)) (node (lf 70927023825007) (lf 738678305187987488) (lf 70927023825007) (lf 70927023825007))) (node (node (lf 1351843) (lf 954870336271843392) (lf 1351843) (lf 1351843)) (node (lf 4228341807) (lf 1080969475228434476) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219142) (lf 15973376110) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3391779) (lf 1071946878650286116) (lf 3391779) (lf 3391779)))) (node (node (node (lf 1206988891270258698) (lf 3342685) (lf 129757136912476) (lf 1206988891270258698)) (node (lf 1450157) (lf 1026907586123563038) (lf 1450157) (lf 1450157)) (node (lf 876611) (lf 806234502648332300) (lf 876611) (lf 876611)) (node (lf 13503584176538449985582) (lf 5903651735997144842254) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 14429642887) (lf 109964250185800) (lf 14429642887) (lf 14429642887)) (node (lf 97318390276241) (lf 1144052853481914492) (lf 97318390276241) (lf 97318390276241)) (node (lf 1540295949585793046) (lf 806234503990509600) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 1040503) (lf 6051252716781923729434) (lf 1040503) (lf 1040503))) (node (node (lf 720663361889681550) (lf 131952670171176) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 16711622837) (lf 8486340029205837201436) (lf 16711622837) (lf 16711622837)) (node (lf 9298154428528259072156) (lf 990899682174271556) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889590849) (lf 107762877497376) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10773348923201055662114) (lf 1117002671837872200) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 35738356162593) (lf 9150422825756193669166) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712081639) (lf 8781289767206029213708) (lf 16712081639) (lf 16712081639)) (node (lf 3309873) (lf 891809488611885104) (lf 3309873) (lf 3309873)))) (node (node (node (lf 113811198713999) (lf 3539303) (lf 113811198713999) (lf 113811198713999)) (node (lf 15906218149) (lf 1116987275252531244) (lf 15906218149) (lf 15906218149)) (node (lf 13758931085) (lf 12013633548) (lf 13758931085) (lf 13758931085)) (node (lf 16175194349) (lf 87970459942926) (lf 16175194349) (lf 16175194349))) (node (node (lf 50031738740763) (lf 878304192119652376) (lf 50031738740763) (lf 50031738740763)) (node (lf 434227) (lf 7896044216647034552344) (lf 434227) (lf 434227)) (node (lf 15101239449) (lf 12013797408) (lf 15101239449) (lf 15101239449)) (node (lf 8389615707) (lf 792718202181648410) (lf 8389615707) (lf 8389615707))) (node (node (lf 10625612834976808796184) (lf 1135014320024813612) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 16845856923) (lf 1080987066340999196) (lf 16845856923) (lf 16845856923)) (node (lf 15504023779) (lf 13289021510) (lf 15504023779) (lf 15504023779)) (node (lf 3326217) (lf 8707854082677108604960) (lf 3326217) (lf 3326217))) (node (node (lf 8412490009117514285188) (lf 1026943873429831776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 869299194036617376) (lf 9298059838636526469184) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1080990369708572840) (lf 8117288045344570212364) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3473723) (lf 11812208688) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 548871) (lf 3408193) (lf 8707755023276515573828) (lf 548871)) (node (lf 2751782947) (lf 1135030264486920288) (lf 2751782947) (lf 2751782947)) (node (lf 811075) (lf 9298167925027583557696) (lf 811075) (lf 811075)) (node (lf 7449976939) (lf 6493992581253686394892) (lf 7449976939) (lf 7449976939))) (node (node (lf 927837191354318991) (lf 3309933) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 61026184060967) (lf 131953476108340) (lf 61026184060967) (lf 61026184060967)) (node (lf 1695823) (lf 1071955127001006092) (lf 1695823) (lf 1695823)) (node (lf 1007733) (lf 7231862345302922264590) (lf 1007733) (lf 1007733))) (node (node (lf 120407194837147) (lf 1026927927625547800) (lf 120407194837147) (lf 120407194837147)) (node (lf 1532083) (lf 9297996766251510611992) (lf 1532083) (lf 1532083)) (node (lf 16711950489) (lf 1071944679626792992) (lf 16711950489) (lf 16711950489)) (node (lf 17114833147) (lf 882790194729222170) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357631633) (lf 954870335063883822) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953542813) (lf 1135039057962696732) (lf 12953542813) (lf 12953542813)) (node (lf 59930162520133) (lf 108863664685126) (lf 59930162520133) (lf 59930162520133)) (node (lf 3293453) (lf 10738466848) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 1062957272789778500) (lf 13221601413)) (node (lf 31339370061861) (lf 1144052856904466556) (lf 31339370061861) (lf 31339370061861)) (node (lf 1630279) (lf 9371972920119112007752) (lf 1630279) (lf 1630279)) (node (lf 68726792478821) (lf 7305793435686459179020) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 10403111059) (lf 3473785) (lf 10403111059) (lf 10403111059)) (node (lf 131403519221903) (lf 1117002668415320136) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 12013649934) (lf 6107603027) (lf 6107603027)) (node (lf 1859795) (lf 882783597659455502) (lf 1859795) (lf 1859795))) (node (node (lf 51129505521677) (lf 1026927927893983260) (lf 51129505521677) (lf 51129505521677)) (node (lf 1515687) (lf 9371657643955939688476) (lf 1515687) (lf 1515687)) (node (lf 16846135515) (lf 12013830180) (lf 16846135515) (lf 16846135515)) (node (lf 14020102025499227619420) (lf 84670985928730) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 123708011454617) (lf 1144021519816441908) (lf 123708011454617) (lf 123708011454617)) (node (lf 16979959965) (lf 9150593959243499175976) (lf 16979959965) (lf 16979959965)) (node (lf 16443547845) (lf 12013535312) (lf 16443547845) (lf 16443547845)) (node (lf 3277083) (lf 8781532974780047196196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4899282969) (lf 3408215) (lf 1071965571556163654) (lf 4899282969)) (node (lf 128654538801314) (lf 1008892088102420508) (lf 128654538801314) (lf 128654538801314)) (node (lf 5436416071) (lf 1144050660901109880) (lf 5436416071) (lf 5436416071)) (node (lf 8855504637150434525356) (lf 76974404534284) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1243039680132513816) (lf 107212585435160) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 1369129474381414440) (lf 1144037460319125600) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832804051) (lf 1112497969947000858) (lf 14832804051) (lf 14832804051)) (node (lf 16712114405) (lf 78073916162062) (lf 16712114405) (lf 16712114405))) (node (node (lf 18144022421519) (lf 878296496611885096) (lf 18144022421519) (lf 18144022421519)) (node (lf 3825639449) (lf 1080959578549895196) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441861148) (lf 990888681219186736) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140204511772910) (lf 738678308409212960) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 24741763391523) (lf 131954483134528) (lf 24741763391523) (lf 24741763391523)) (node (lf 12953575611) (lf 1080973873275011116) (lf 12953575611) (lf 12953575611)) (node (lf 15504007367) (lf 1071986465699643500) (lf 15504007367) (lf 15504007367)) (node (lf 3375401) (lf 990882086565675044) (lf 3375401) (lf 3375401)))) (node (node (node (lf 918828891648401540) (lf 3539297) (lf 1071977666184069212) (lf 918828891648401540)) (node (lf 15906218149) (lf 963862688898400296) (lf 15906218149) (lf 15906218149)) (node (lf 1794253) (lf 1112496869495832588) (lf 1794253) (lf 1794253)) (node (lf 132507192058031) (lf 693632413309550606) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 270361) (lf 126456924602470) (lf 270361) (lf 270361)) (node (lf 106114751733905) (lf 1080949682676662296) (lf 106114751733905) (lf 106114751733905)) (node (lf 15101255893) (lf 1112485875721568288) (lf 15101255893) (lf 15101255893)) (node (lf 2023655) (lf 8707583863400931000346) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 878297596391964716) (lf 1318945) (lf 1318945)) (node (lf 16711622825) (lf 8265006121918684200988) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 16577495108) (lf 70925010313249) (lf 70925010313249)) (node (lf 3162371) (lf 8117459193125526880288) (lf 3162371) (lf 3162371))) (node (node (lf 99517145063587) (lf 1026937276360065108) (lf 99517145063587) (lf 99517145063587)) (node (lf 11806208975238511067168) (lf 7379535397975390371892) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16712081637) (lf 7231817308207136849932) (lf 16712081637) (lf 16712081637)) (node (lf 3506485) (lf 891809491833110576) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 13153992772) (lf 1106053)) (node (lf 6912532515) (lf 1117018065000661092) (lf 6912532515) (lf 6912532515)) (node (lf 1859779) (lf 1117024661869101120) (lf 1859779) (lf 1859779)) (node (lf 8255299691) (lf 8117306059743079727116) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773263) (lf 3285391) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026049777679) (lf 1135009370343440442) (lf 61026049777679) (lf 61026049777679)) (node (lf 7449731143) (lf 806229005224329230) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 90169483231246) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 981886983952629915) (lf 1116999920173121560) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363716797751741530148) (lf 9371810764144247308312) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1117015867253227672) (lf 792723702357032996) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 17114816747) (lf 8781532969282489057306) (lf 17114816747) (lf 17114816747))) (node (node (lf 123705863954585) (lf 1135014320159031342) (lf 123705863954585) (lf 123705863954585)) (node (lf 12550774941) (lf 9372080982320913285148) (lf 12550774941) (lf 12550774941)) (node (lf 13134604257418382426180) (lf 135804450734160) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3244303) (lf 7231916400593078714404) (lf 3244303) (lf 3244303)))) (node (node (node (lf 122887) (lf 3342667) (lf 1062958370958999622) (lf 122887)) (node (lf 10920724719606218145828) (lf 864774701003046936) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 98530627489893313900199942) (lf 1144046260170244168) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639370194860933164) (lf 8707745985290935238668) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1946361875) (lf 3375485) (lf 1946361875) (lf 1946361875)) (node (lf 16040583343) (lf 1026937272937513044) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1112519959374577678) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 8781532962685419290638) (lf 2007157) (lf 2007157))) (node (node (lf 10805813403) (lf 1135014318951071772) (lf 10805813403) (lf 10805813403)) (node (lf 1466535) (lf 7379454319987958022172) (lf 1466535) (lf 1466535)) (node (lf 1126020867820241050) (lf 1071946879254511652) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 16980599005) (lf 990876589007536154) (lf 16980599005) (lf 16980599005))) (node (node (lf 8265006124671624773784) (lf 1008913531397734458) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1135012671697289372) (lf 9298275998224501112872) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 134706081079461) (lf 14765416540) (lf 134706081079461) (lf 134706081079461)) (node (lf 3440927) (lf 108862657576996) (lf 3440927) (lf 3440927)))) (node (node (node (lf 145140367032344) (lf 3539287) (lf 120954869743696) (lf 145140367032344)) (node (lf 1417261) (lf 1116978479159509020) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 806222408020246540) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 990868892426141708) (lf 1957999) (lf 1957999))) (node (node (lf 5838725143) (lf 107213659177000) (lf 5838725143) (lf 5838725143)) (node (lf 106114751783081) (lf 131956831551590) (lf 106114751783081) (lf 106114751783081)) (node (lf 16443482325) (lf 990876586591281178) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 990869991937769486) (lf 16980549845) (lf 16980549845))) (node (node (lf 10551816850382935736334) (lf 878307491728326696) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 8120705081) (lf 6862999529118679597084) (lf 8120705081) (lf 8120705081)) (node (lf 123709890928797) (lf 12013928496) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023841401) (lf 8117360113933724549152) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 55528357404707) (lf 954873085252239432) (lf 55528357404707) (lf 55528357404707)) (node (lf 12819325103) (lf 1080987067414741036) (lf 12819325103) (lf 12819325103)) (node (lf 131407143526599) (lf 6493893502061884063756) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391789) (lf 8781713118765142343716) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9961448981879698046982) (lf 3457381) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 11879686309) (lf 837764098355052588) (lf 11879686309) (lf 11879686309)) (node (lf 1925327) (lf 1112497969007476748) (lf 1925327) (lf 1925327)) (node (lf 140203773255855) (lf 693632416530776078) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 12416458905) (lf 139651064135806) (lf 12416458905) (lf 12416458905)) (node (lf 7084346957107568115856) (lf 8412471985918548705304) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 15101255881) (lf 1112496870838009888) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515448) (lf 7305649328194964455450) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 35736342749209) (lf 900827139401121836) (lf 35736342749209) (lf 35736342749209)) (node (lf 1414197357364863026) (lf 9371810766343270563868) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 12987084341976316379168) (lf 107764153057348) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 3326211) (lf 891800695740088352) (lf 3326211) (lf 3326211))) (node (node (lf 125905692598437) (lf 1135023667417153620) (lf 125905692598437) (lf 125905692598437)) (node (lf 11806492703664302850080) (lf 9297996781644673400884) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 16711983273) (lf 84671790792716) (lf 16711983273) (lf 16711983273)) (node (lf 3424567) (lf 1071953475720052784) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1204359) (lf 3293509) (lf 120959433146436) (lf 1204359)) (node (lf 15503532199) (lf 1117019164512288870) (lf 15503532199) (lf 15503532199)) (node (lf 1459221259681833026) (lf 9372062987713613070400) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 16846266603) (lf 738667313292935180) (lf 16846266603) (lf 16846266603))) (node (node (lf 792721505079378060) (lf 3391859) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 91277957943850287122137102) (lf 1116998270368809024) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 13893165199) (lf 806234502782550030) (lf 13893165199) (lf 13893165199)) (node (lf 2007251) (lf 7231916388498450808846) (lf 2007251) (lf 2007251))) (node (node (lf 2214830107) (lf 774704902311346204) (lf 2214830107) (lf 2214830107)) (node (lf 1098979476296319140) (lf 9371954879332323426328) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 891811143516471332) (lf 1794139) (lf 1794139)) (node (lf 16846119099) (lf 108861986488346) (lf 16846119099) (lf 16846119099))) (node (node (lf 88521223381137) (lf 954870335466537012) (lf 88521223381137) (lf 88521223381137)) (node (lf 12953493661) (lf 7379508369780556333096) (lf 12953493661) (lf 12953493661)) (node (lf 15369789637) (lf 2023504) (lf 15369789637) (lf 15369789637)) (node (lf 3178773) (lf 96768029491236) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543626759) (lf 3260753) (lf 8707854103567829532742) (lf 1543626759)) (node (lf 101716705222821) (lf 774704907478728732) (lf 101716705222821) (lf 101716705222821)) (node (lf 8486466157489772093634) (lf 9150621006130030886998) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091627) (lf 8117459182130410602508) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3557007385) (lf 3473789) (lf 3557007385) (lf 3557007385)) (node (lf 8781505959783715618958) (lf 1008923973939626070) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8043744303020015894674) (lf 738675004706947098) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131061) (lf 108861181181966) (lf 8121131061) (lf 8121131061))) (node (node (lf 14832345243) (lf 954870333990141982) (lf 14832345243) (lf 14832345243)) (node (lf 2023615) (lf 9297915703657241051164) (lf 2023615) (lf 2023615)) (node (lf 68725718605909) (lf 882803945067020336) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980484317) (lf 6493992592248802672672) (lf 16980484317) (lf 16980484317))) (node (node (lf 1335331) (lf 1135014320964337722) (lf 1335331) (lf 1335331)) (node (lf 4362592303) (lf 9297942734051098345516) (lf 4362592303) (lf 4362592303)) (node (lf 1892455) (lf 135804451029084) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 990882084149657636) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1155085) (lf 3195229) (lf 1071986461069115472) (lf 1155085)) (node (lf 59926403915789) (lf 774706006990356510) (lf 59926403915789) (lf 59926403915789)) (node (lf 876623) (lf 720652914179440652) (lf 876623) (lf 876623)) (node (lf 13503584176538450182222) (lf 8781713105571002810380) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 14429642899) (lf 107214464483380) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607919) (lf 139654084034686) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1062947928685772826) (lf 1761367) (lf 1761367)) (node (lf 16443416757) (lf 8781713106670514438158) (lf 16443416757) (lf 16443416757))) (node (node (lf 105014166282383) (lf 1008913530189774888) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526453) (lf 7822257242551085383708) (lf 12953526453) (lf 12953526453)) (node (lf 8265136760400524181660) (lf 107764152664132) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023808577) (lf 7305793446681575456800) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 55528894308389) (lf 1026930679290298440) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 9372062976718496792620) (lf 17114325167) (lf 17114325167)) (node (lf 16711999717) (lf 8117206980551277395980) (lf 16711999717) (lf 16711999717)) (node (lf 3457327) (lf 107763951239216) (lf 3457327) (lf 3457327)))) (node (node (node (lf 96216999387271) (lf 3424615) (lf 96216999387271) (lf 96216999387271)) (node (lf 15906250925) (lf 1008900884195442732) (lf 15906250925) (lf 15906250925)) (node (lf 1053962173398220994) (lf 990890333708189708) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9372026984762365821102) (lf 7305631307199385174030) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 32437673631771) (lf 878296495538143256) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855301943827497287824) (lf 6862999526919656341528) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 16711868569) (lf 87968916832288) (lf 16711868569) (lf 16711868569)) (node (lf 2039993) (lf 8707601877799440515098) (lf 2039993) (lf 2039993))) (node (node (lf 53328528777241) (lf 131952938606636) (lf 53328528777241) (lf 53328528777241)) (node (lf 12819325083) (lf 9371846795140289593372) (lf 12819325083) (lf 12819325083)) (node (lf 6778806307) (lf 135802974240838) (lf 6778806307) (lf 6778806307)) (node (lf 3211529) (lf 1071944679627030560) (lf 3211529) (lf 3211529))) (node (node (lf 125906229436549) (lf 1117010368419266646) (lf 125906229436549) (lf 125906229436549)) (node (lf 12953526433) (lf 9371846811632964010042) (lf 12953526433) (lf 12953526433)) (node (lf 16711753897) (lf 7231844329804901122060) (lf 16711753897) (lf 16711753897)) (node (lf 3359035) (lf 990888683635441712) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597587) (lf 3227975) (lf 129755526299716) (lf 1597587)) (node (lf 8486285992611741450374) (lf 138554572824700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7822338331541218279556) (lf 8486511190180933402696) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1958123) (lf 8117360102938608271372) (lf 1958123) (lf 1958123))) (node (node (lf 188435) (lf 3375481) (lf 188435) (lf 188435)) (node (lf 16040468655) (lf 1008916277358231624) (lf 16040468655) (lf 16040468655)) (node (lf 184723389923400) (lf 98415820800014) (lf 184723389923400) (lf 184723389923400)) (node (lf 2023603) (lf 96766553096206) (lf 2023603) (lf 2023603))) (node (node (lf 6241361947) (lf 878307490923020316) (lf 6241361947) (lf 6241361947)) (node (lf 417831) (lf 9372062965723380514840) (lf 417831) (lf 417831)) (node (lf 6107586587) (lf 135800692539428) (lf 6107586587) (lf 6107586587)) (node (lf 68727732019293) (lf 990876586591518746) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123705863938193) (lf 1035935128759353396) (lf 123705863938193) (lf 123705863938193)) (node (lf 16980123805) (lf 9298023796645367906344) (lf 16980123805) (lf 16980123805)) (node (lf 125909316706469) (lf 130853897093200) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326229) (lf 882795692287361060) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3391829) (lf 130855172161606) (lf 11208351879)) (node (lf 828759099802173604) (lf 864776900026302492) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 8486466157489704943750) (lf 9298276029010826690656) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091565) (lf 891789700623810572) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1243022086335823890) (lf 3441023) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 35737416622121) (lf 1035951069262037088) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 1112485875318915098) (lf 64327672045637) (lf 64327672045637)) (node (lf 7852564565) (lf 990869989521752078) (lf 7852564565) (lf 7852564565))) (node (node (lf 14832345229) (lf 1116999920575774750) (lf 14832345229) (lf 14832345229)) (node (lf 9076653869361316282518) (lf 8264916049926136627228) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 68725987057693) (lf 96762392371248) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023726655) (lf 8117306070738196004896) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 15235063971) (lf 963877535526600768) (lf 15235063971) (lf 15235063971)) (node (lf 4228341791) (lf 9150449846254446313516) (lf 4228341791) (lf 4228341791)) (node (lf 13208400242012121219110) (lf 1048627) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457315) (lf 90168544067620) (lf 3457315) (lf 3457315)))) (node (node (node (lf 95118293082253) (lf 3318163) (lf 130856648556636) (lf 95118293082253)) (node (lf 11879686285) (lf 1116979578671136798) (lf 11879686285) (lf 11879686285)) (node (lf 876635) (lf 738667312688955404) (lf 876635) (lf 876635)) (node (lf 13503584176538181550126) (lf 6051225688587089690638) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 7895918115861830975622) (lf 116561319952468) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132503030833321) (lf 6346382606463792283672) (lf 132503030833321) (lf 132503030833321)) (node (lf 14430134471) (lf 738678307805233184) (lf 14430134471) (lf 14430134471)) (node (lf 974951) (lf 7231844337501482516506) (lf 974951) (lf 974951))) (node (node (lf 855771900802187414) (lf 131954482937896) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 12953526441) (lf 9150422815860589019164) (lf 12953526441) (lf 12953526441)) (node (lf 9298167940976408625308) (lf 990899678147739716) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889394241) (lf 8707745996286051516448) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10773348927599102173218) (lf 1135017070347386952) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 70922862583857) (lf 9371846805035894243374) (lf 70922862583857) (lf 70922862583857)) (node (lf 16175128777) (lf 639588121490604044) (lf 16175128777) (lf 16175128777)) (node (lf 3326257) (lf 8117459201921619902512) (lf 3326257) (lf 3326257)))) (node (node (node (lf 113811198828687) (lf 3441003) (lf 113811198828687) (lf 113811198828687)) (node (lf 130303739076749) (lf 1135001673762045996) (lf 130303739076749) (lf 130303739076749)) (node (lf 15906611405) (lf 9396215820) (lf 15906611405) (lf 15906611405)) (node (lf 132507192107185) (lf 8707583856803861233678) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85231410240267290920763402) (lf 878307490654584856) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 483379) (lf 8264979098121896673304) (lf 483379) (lf 483379)) (node (lf 16711852233) (lf 16577200160) (lf 16711852233) (lf 16711852233)) (node (lf 8389615675) (lf 8117360110635189665818) (lf 8389615675) (lf 8389615675))) (node (node (lf 10625756950164884652056) (lf 1144021519279570988) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325083) (lf 9150593952646429409308) (lf 12819325083) (lf 12819325083)) (node (lf 15772475619) (lf 16577511494) (lf 15772475619) (lf 15772475619)) (node (lf 3178765) (lf 8781641058972081029152) (lf 3178765) (lf 3178765))) (node (node (lf 8412526037914533249156) (lf 131956428505099) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1597507) (lf 9371846814931498893376) (lf 1597507) (lf 1597507)) (node (lf 1117019166727536808) (lf 87970325725196) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3506491) (lf 8781713125362212110384) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p40070 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x56419f51d38a4a1ab28d8d1d323611fd6190880d0fe91e8e45687a2a3f709948c351a98c4246a242bc33f007e0aa404447b58f6a215a8fcc7770f0322b43c051f7881a11da8fac721182147ce2048029084147c6073804a911f27044e687551391216e42d888f102947be335918ea3db1c4483f50c3a1860b1a5d7cbaf17521d545d951eb855a0cfa8f4c01723cf0ac483e51e595362a4c3aa8a96a3c7159c2a351e18562187c12351df8f6e05f28eec6230d59476e13290caa3b309948ebc1bd049521de4528876a3ab187c12447df90061f7a8e9c48f20a5474625586aca2e3187c8b84897912e1a3a8e7c01903f946d6158861f23691ec643287b0a39b15148c988329107220c4568832a3970a0c16251c9897215723ccc8ad0f31471e0a18082a38b03143cdc89d0f35470e45188628f431e84455880e9093229442451c1881e188423b51bf8c4646f631086aca3770ac48c847b990061ee28dcc477236f187430d86aca36b093400c8088a367006412651b1a05a46be245903ea35b007c23b51ab86d6092a8d4c1c3049946560129194a34f103c35651a58c3e468e13290e0a34306f4122519f81ce01228cec12d00ca119c086519b802204428c4c025037a46223c4c8030f1144a62468eb688b3116422a9128a33313342ab5197803202128cac26500d51ede44787b6a32722b442b51918c3e19da8c7c61f049a008423b518d8562021a8c5c61f08ed462613281f8a30f0ac48c2c61f21c145ee204847d004e45ea8c1c5691ed145ee2d58420a2f3187c12651758902022c09d8064a2cf1f7441c516188ae45a28adc469055207041235155a2aa11e48bc9175091612342318ec922c2417a8aad17522aa122c246845908aa118c811856922a63aac8108f5d0082456c80f84811c5a459c8bd5181827a06d28bdc1511e16050c240917b1c5945fe047917d854e02128b3c469049e095412b8fd722ce3e8a8bdc05b0efe22ac3d0811d225145e68ba848b091a14c42b191531daa0104231915d20d945d6244917522ef158c8205175891240142448479206945ce1bc810ea24704648a580a122451e9e44787a6a2e306f4126516f8d5a0dec38c516d84c645ae0de81fca2d3458c02d5167854e43828b2c30b0612008a8b1d0870c614586020915ca2bf02143338aa4a2bb1724227843aa2b70ac404451598e3618c28abc2b10109455623f847b22a7408c8a8c563202d1f7642f87dca29f0544086514d9076217424e84550a8942de23f90b6a29701440918058a29305540ab833e83db082c0f651478aca128a8a2c05d210e18ba443c85f110d450e23e806aa28300a421146618cd2198423b50fb8dca0f4c87d513f80961e2e3c588ab0ee944f6194832502c920be4178460a2772044419513980b644de24e91358f12200c41d513380b61e0c0268779913a1de2898c8ad110544be2f9851286e30bfc07b8370a25b0bfc1b848bb917a22ea895c33507f944a60508100a24f447402d51258f1a20464568810a2470404890d08b0efd447e02c8415223b1e244018818a237207c44e878ea2331b7c0f6480b9016203445c47f7917a1fda88bc80707cd44562ca86aca227033c25284da8e971b943a5833509c9444626386aca21f1b3431c8738a21b0f2c1fe50ff8db60d2487f510587ae19d284dc6db0d6a42043788845a20a21123f4c22f0642426c3e347718ee21fa2885c6e50e0e1d1a41fc8b3107d44266fc8df7088637ea883c11f1dbd1fae19086f10fd6441645e889e8f97224c3e548a3914a228a881c7cb1126229a880c3530db60bf435b81d321ff1bc418781618fc622820aec15d066a05826f0c11f1bc11ed645687b4a1fb0f341fe4895909621e644988788ee71dcc44a868e8fc722cc3f150fb8e261d2a87cc7730fd60c82439c8bd10e543de36a8316900b20141f350f583f216d2879c3070dca1c4c3564317860a0c5a878cfd90e423f52877c3bd21db1bfc1b750eb83aa08ba874c873117a1f1a873c8bd108943963838748a1c71864870c1bd048d437e0dd821ea1bb20543cec88f0f39436e294810c87db0edc1f683212136201286ccc0f188a1d4c62350d7827643560138064a1a70f343a550d184fe120c0128066a19f2214409c89d1025137637084dca0f7009c83d50cd852e0c843ea88a50fdd10ee205843aa197009c23e8066a19309c403347d791261f5a863c25100b6431616190c38f0222b43ed50c1853e19d23b6c05b0f061db44098416a17f151c85ec7852177223c42d50b98802163420b50b78c3211da85ac61308ed42ce1368646a163205c3e2c85f0f8942be260854886ef0ddc0a9810aa15b0a348525085a10a016e028805aa15708a4854c445214f00d402650a580a601ca851c29d010942861b083fca13f13643478847213b22cc44b481b9156206a84dc8bd0fd5426601080190b9210ea84bc0e702fd425601d8072a1270f64848c70720fd423e3bf908d91561e2a845c8ab0f4142263d188ad0f19421e443885f0f0d42160ee87830f8722743e15083876a0dbe17f836ea103129426c507f8dca1d2a83ec499011141ee23e8420a0f31b943369077843a174a069c4e501a6145283ac34320e70bf40ec830ea0e308f411a833e986f1b7c3708c3697bb0ed41db8bdca0df010c21f41ed8aea16fa0f2c1e503da008a376c6db0dd9) (q (ReplayFast.packedGroup 6 0x16a973c8110ef2488a937c25100b6423c9375227805216c491352e584da019a971c49522454b8626080c0a5bf135c28652dd8c32098495352db8f02017296cc3db03654b5e38d8642a5ab00a42d88424a5a708a486352d1810a061c04452cf87a61c4c3a451158b424452966c59110d620a2965c46308de191a3f6c8790fd94b26041803d067d4b0e309867f0c8d073622292c3082a073440a879d01894b1e249926ea58b161432352c3880200d4222876f10321052960c6130cfa191a95fc29d21c54af626484d10d594aee28e8104a573206495bc78900b14ad627180dea567111485392b183aa105a957c5a503f94ab614190e2a55711ec2d6864b0d9e1092954c81b0ee94a9e23d86830b46191a952c4c108294a4694892a088c311843d392a0a54708ec1b452a18142047c080529f867e036606a80d900454a768468070a5371e9c3c88070a53315c42ad52978e4218d294ac09104be4a3c0098062a363161c8d85293a4ca189c2a452918f424992947c25f23f94a3687d867aa517172421b5289901e14743f75287836e45e2942c421083e132436985970d594a0e85292818f261f74161527f8506429293ec7210c6146ae050851d00a61e9414190a50f1a1e8c0069259036e46aa3d2c247049206dc1b5876b0f4a041293dd1d921c20a0c1b590a52112041293cc76f105d49de91e8416a4eb02840805273888a1052938c09124e1435623e90d4a4e3097c865526f805e42b2924c1bf249149b624b804105060222935c283247d49a628e8102a4cf004c12345b38b3e16cc356526589821062931c0e900914986448865aa4b7422c28e925b0201497e094805ca4bb422c28e810524b7002c3f752598a3a495e0508104a403480484a52558c3e494e24a92518b9219d2927c02f00e1493612a805aa497125421c52498b3217142c15247811e0a9c24c8086a43f00bc852520d88de091a901c4970082455a8ddc497008202222e5c5cb043d46d63c0805aa36306e43f651af851a42528afc00300e14576303828d0cb94516228843aa247172421d511f80822032889c4970082020a87fc02f0efe420684690a49187210426248bd86d622ce24c91b4916306e441448ad853a0222455c49922bd2296028911e913b0154891489b80a24512069c6e901a52266244920c912f122490148938d6e43fa445c401243d21fe370911283db1b7c0f645c18dbe17022e1c6df0b8516f636f85bc8b7f1b7c2df44158802105220cc4010831105e200841686db0bfc1b644d98dc21362437c6e121011bce36d86f28ddf1b6c37746f18db61bc226dc6e109b51d0636e87408e871b743a1437385fe0dca07fc05501fd041602a8104820701540814433880610ca218c4030861040602a810080eb014c03a430f85fa0c3a037c05300dd01c60298070885f100c217405980a2016202ec05100b9219643291b090db12648dd4865891246ba406c49522b91ef640687bc9003203440047cd901a1f323d9c80d0f651f0645287c090072294436476f90061dba3d4c8030f511e7e401879e8f2b200c3ca47f3915a1fca006c8ad00192136432884c9083219442047ab90ca1eaa0dcc893037121ae449886e9047224c411485f9166225a413c8b3104d1da6459876890a722cc4584851916621aa3fcc8b30ff11f3e45987ce8f7722f43dd47d1917a1f42416c85f11851dae44e876a903f227440f47ef91561fba3b3c8ab0ecd20ae455888a8d1f226c347482991321a3a308c87f0c21148e4298522904f2144291446190561182412c82908c11fce41384608fe320b423047ef904a1182190c7f306411fb63f883208f831fbc19047bf8fda0c820dcc7bf03711eee3dd81b88f7b1f040dc47698f7a06e2006c76900191dbe3b7800c8ed71dac00647678ece003284ac49100a64252872c6e521c945062049140a1a71b94869443f881610fa21bc40b086d41be205906e8e8f1b943a347498dca1d2225bc40d096d107e204841e8e9b1b943a640ad861602b283bc6e720ed174e37385d2a0eb1b0483a443d881610f221cc40b0871160e2078582883b102420e442588121092211c409084510862048420a133125484c44e58dd21392159c4990565438e13390e2986f1b6c61b507b881241ea922c4b90aad490e04792418082125c851523f84b6438291ec8110eed48ee12d81fca44710049118414a473161491bc23903f948d62b89198a467125423b51d38a4e474a8ccc479233148c6231846d0aad48be38d8558a45b0a8419f489190be2242915c25b03f548a62cb85a70d59489e23c8409099a10920e4c1c9017d48961538674a2fb12648be52238172012a039c03b00a6100c3bb878d103a012c026807100e610bc06683c324430824907521f84ae16343b6521d8e1a092a90dc0530eee1e34025807101c2050c0d6521987ea0a9417b5217899a143290ac091090204ec909c25f00d14836028920ca423181c32e520f809a012c1a887e8a1af11e404890d68fab0c843f788a50faa0a52874d0e9045d433e867862ea40b110c902849e8efb200c3be520da40a480a905c47921ad482626b80e10a19481e09890daa40b20cc3c08058a407111c24f52018506091a8ffc40908f21334014841ea3fb187c14f8246a13b0c84347909d0fd9080e11d833e83f7080c00981fa856700fc159808482b3) (ReplayFast.packedGroup 6 0x119c035947d8026092aa3dc043087551e60179422a24b449484a5477a11a425221ac4e5086a1452a3ac60709161fbaa39c02f253a1dfaa38c2550c6151be094944b28db42f42a2546ba8a6110ca34c83310224a92a33c4eb08711f4611782950fa21f1aa32c03b0861157e910805a8ab31564233855ea74b045c9d25213827e484a8b1d16300b9518e14e946187f20bd2a2fc03b085d4a8628e92a0a8bb09b4a2dc6190495516642d85488f531ea442e5457882a216c2a25455a26a1282910c02f243e01c4026804b0786032c15d9220a8a7110c9f2522f80b61e0441987831026119c20a84a3093e12e42b0922f22c15146234846706f2513e088944d803a092aa25c12900b1512601a842ea88f44ec20a544582420162949c401098204a402c877f0f061e143f7881321764a4a9d3c0e7022e02840608797211a422c9d3544386f20442414c7cb105151062f381fc8c9b1acc37646458c8a11a4326543f8e121c2c23b543d856a055c043543b88861272a1cc40908f211daa1bc4810276155a3b6c40108921db2a1ac61f247d50ce3838738a8631adc378416582be05940c3942f8082125c042542d9eb61c847af50e587ae19ac872542b8ea60eec1f454298cca1d32a13c457284b20d424f5423891a127c9f390a4a843184c324541f8baa003c21d540d812201a23e7c7830f02204c85c940d082d096611782590f9e1f22a0ec029037a16ac91b541b84ae016aa0cd3df112d505e138806aa82b158c24d54138e361552a08c6050e361922864c0252191503e43b88490d1b16fc34684d8a7e34fc40fe540d806a1ddc40e804b009a10c41a893708a3700d428d540b83ae0c3c11794098f961f92a02c22f280a1642159c6810565501e23a8646a80b21443e4540388ea155a911c833106a1e04408877924460162a00d3ff226a4f929ffc12700b14ff62b08554a7f74f8c24e534182764d029fcc52902214fde07780ed067d4fd694e8774a7e71b8c2fd53f1836e0032994c64d0c8e1c2499453ef873207ea9f6c5a325814fae30b861509a6132c35653e9a53a20c29f3c79510754f962b2849ca7c71df441d53e1806a4d4a9efc81f10694f7689a8058a7b718bc843d08700b54f6689a805aa7af14743f951b9881646e2858d0b1082d4f5628b8110a7a7184c33b52618c3e4c7a3f8d2610fe14f46002804ca78311149e053cf889e45ea9e6c5850e36192a9e5c5a308a641ea972c48325c94f2685881dca78702349e153c7877a43329e2c22105e54f0e12f829d00ce02142348019048d4f06855858d24ed4efe2c68418a77b00ec2488070a13f138c21c451b8a361464222842f0096033420a8417085e10c425f8575213d46e624a91b8a7770a3403a50ad892642b29dcc3490ddd4ede40a88190f3a1df49d8d3b101814ebe01a8445275d4ed62ad85570d9e1c2435653b388a24b8a9d8c00300954ebe8f893ada47a4a929d5c27900cd4ea631192bc8b5b14b4295859b8b3616b435653a7805e4d9a9d2c02f23e21ddc3ba87a3211a4d9a9d1c145249d4e86266844d083d4e7e23e9194a73b16ac0ff539b804e11f49ccc25f00d54e5e05a81e0a72b097c0335393804e11f42668453083d4e462c6935aa71f11fc323522d810648b4042538d8f3e21729c5c41313854e263428602a70f06f4985538582860dac07f51eb855247aa916c3d524594e0e3bb93818f0201629bfc78300b14df619f86f70c054dee0f48022a6f316ac8a053778c0e196a400c8010d1d4dd6192815ea6e7181c44d41c983921d9a9a9c12326a510ce26c843282b700f401f833e82b3056c0ac5353a6a601629b8c20b21d207b294dc51d028a4a6c080536f8cee175433d530f88164c3a9b6c17f0f6e1e429b5c5a308394da6022833ea6cf051422cc45900e14d9605080c0a6c71a0c3235361807612449afc14502324d76038908f00b14d6e303862ea47706f491d53598c0e18b29abc02f00954cbe9978058a6ab1e048a553538f064d463bc91f0a69f091c1258215269b0f3c15b534589064d129a5c247002601aa9a4c5c90bf94d1e241827f004a01aa9a2c26d00d54d0e1368068a683120c048827900d14cfe88e9264a67b1e743c2533b8b9a10f299cc25100b54cae39586ad2656171c99bc1c30b054cd626b84b90a214cce9969094a2af12648ab517f893245fa998c05b265f447420b532da36a1e32995c61726531854356532788620a0c2db8674a64b1c6c2a152f7888a4bda991c6170c2a4af2990d1d30d5a185c23b531f8562093298ec585082d4c6e204847b08ed4c66296838102214bae20092eaa62f0884026531584c2191a986c47b2619494630984950cfa4942989d2c70f1601220dfc1bf0b8e160a988c01d03f94c3e3099232a61b16c48f952ed84a208a497690a6a23710c488d9094a617099c0fe530984a208a4899530785064c1630c8261048d4c0e0208497011e444c04282a122920fec07781b4a603093c02d52f388fe16bc2ce92f2a5ff054404452478a561ab2159c08f248e0a9c159815702aa452483883fb05ed4bf615890e2a5f715d410585bf0d7e4be643a88510b2147de23f86430e631cc439591d323ee1ab297bc40325d54bd623f85a10b2a4bce8e9855b0aae1cac88852f1823a49d2977c25121564bb68fc805aa5d704a426088a4a5d320443bc92b3a566))) (q (ReplayFast.packedGroup 6 0x584e01a94acac2351a49f2560f8912111ca83539184a64e42b06c529026e15721bbc12f06ed582e12e837505360912b04c12f0219581e30c83750491217642e87892895581614690c6a23b447492f5603aade44d4aca560190665232affc585258557f645187faabf7008412355f9821a11b404155f7811609b4a5f55f5a91642e2af9d48b254957c6141921eabdf47e4027521b805e486aaf6c47f0aad57ae3c08059106a57a63bc94df806a537aaf3c11d00b14e3e30c938eabcb01049d951a7881a469a8e3c02d238d578e13f864aa76302348be514d88aa12723cfc565089213040738125229a1df43cf93b0abc3114c8bd5365822e4d92a89d513112d577e114953eabbb464c898854508be18ba9d4d3270ee94706204847723824ea29e2c2832789576e30f86812181576684c91fcabaf095caeac05b2ba71e044198896aba3139c21b55cf89ce10e2ae6c6750ce60f6430e907eab9704a4a7955c98b6e541aae3c779106a225aae2c529026248d2ae1c26d219557062d1950eab7f11ec226936aab7b186412352d588f64b529d0c47927414f269e48416a8bf093c1234679888a517a339c67908de19ca0b0d5b102c24ee2addc09121a150d63a690fb079a0ebaa15c29f2869202e37d880b285556e637f8726ab6f047408f8e4aab6b1acc1a986eeab670824117480b90161c92ad8c6b7061d56be1eb874cab5b1234a39d47300b122ee37d83bb0fc222ec3a055ab8fc60c3aad4c6ef2b4f1c9c429c85311415536249954cab4b20e425055a3a83644749df55a187ae42429c1c02f270601320f9c3590daa07cc18b537f8ed64dfaacfc585265d4b6e96d878c807300dc01c87c0a64f1244993559d8ef20122acdc7370c9120964098824ab33238c011519d82a204b48ce8065002e118c0415597843a0adaacac12700b9564e161834b0589564613494b6ab1f04fc8ca558d826a01aaac5c24f230d437e2e690deab1314a4a2155878e6a1ab28b9c529026e45caabcd5792b0b0cfc8f583750489560e1148251058d539e2b1952a820308a416140a5814a032c08040318062539aa6cd4d90b1d560645086f0aaff0104011557d840217ac0fc557b82463d7aabcc311047607e2abbc28323494a06963828d250155d69469178a947123484694a2aae709a4034557184d201aaab7c565094155b6239867aaad719ac3425097824a425aab4c365047d559e114919e945b039c5165565867208faab1c8350ef2039c02754fd81ce53f2ab0c61f0cf55536aa690a4aabf02c4006555d88d2092aaadc36b23b155662398022a41b097c9065557aa9e127a9fad3f500955556017849f106620c441a8781211a1de402c8071009604540a180e1035d554e1e6874caaa300bc8f8554fa6aa20ca8e7c00f239d55363c988910cb9552e2479506aa930914aa3c01d022155160a1954381c215840d95541891a00bc24f93e3009954fe223889727c6429aa9ec89726a34d4441a553b8226007412255398f1a54de3c0944aa3030fe48c05535827209d4031527b84ca49eaa99c2692a6304e4031552f84c64382971c04125c516be13e86192a1916762d7859d0d5954b61c681faaa575154a2555298112064c0425155893e4554251552789164082a03c467280d549614e808708de0922a91c48b254a44eca0a552185fe0efc3fa551f841617062ba85c0aa3b122c250551b86f209228d6c52d06fa46b2a8cc26723ad183e303860f2599545e309847f23da11da45fc8bf0e814f0e2d2848304fe4b02993c03b211a206c99390a4a41b023414e93c300ce003c009920d01094f0e14e846308d2499c9e1534389064d0aa8ac51d02360402a89c8830c5d54462248414aa1f114c26694c4aa1b06f4a85c3790495542623f84750c6e1572a83c0350861541612b862ea48b0454922550384aa4582a80c817110e18b2a7fc5a50c894ade2a392b710b953f6114804ea8db51b402e51f3889e47caa7dc0cf10dd4cee022933aa6d3010c9b454f988fa107aa7bc3d9022553d61b280f0a9e70164a78c489293d53be017848d009650963bc9424a9db22a43785223891a00bc911849ea9d700bc9a953fb805e12349fd804aa9d300d4222804aa9cf00cc87c5103845e440c37854e5837a0802980c781260144de89b8058a467102c91954e38f0220cc25154e1844a1faaa6fc0b9295953762ba909ca9b7010424b8438a517125494554d98de2214445051ada35a0442a6bc44d08395356224849ca9a7122c24f54d188f21092a67c571286d5336248945ea99700d43b354c9891a1272a63c02504ca019aa62c4790839530e5208a4308262922a60ca9f155a104c55e54bf890204ec03454bd8d6a1bbaa5dc54d0d9e1ce2a5cc3d90e9952de240813f00d552d636d835501961f022d9c5b300521092a59c02f27ea0132a4ac0a1292a0412a58c13d075d52be93b94ad8892012aa55c48d214952a6246913f805e44fc85254a785560abc19f54a58b2e171499b54a39062127aa50c8310941527e3c0949d9066127aa4dc59523a5526606b8022a92f171433a54958f4e1e1402e54938dae0c5a037c02f00dd524626791d290c322ec430548f857e08241f6548d891a127aa45d13b093d511ea23849ea7731adc9dc54898fee22baa43d12708295216244849ea9071b9c3728670a90300bc026547f88ea) (q (ReplayFast.packedGroup 6 0x354084568b84c6461aa13d0b90b1a094c4099427219d5a2630390cead07036c0af526d828649b23e1c7c325c2598e22484451aed4b8624b9662a4eb046c07380a125c149a61b592689a83045c93a4aef8a3a5a0a3e1c4110f860cc4191832f0d321aa42248d9918e2350467a84451aea102c0209165004a346c2da823f01e208a42c680e715dd1f0e3e1968588925a123dac1850f6a152ab43c887252d4a1e1b59286a697120409f826926955a16222902cad07046c2a25681890256322e5c1c10b9551fe0de947eacff015428e956f2cfb51d441842038466080aa3fc37904c609123e1c4491c861f0c828519f89821512442c3e520b11f0e7f584970882010421d85c708724b8c8298f7309c6137cb398fb9045216341299391110a1de43e181dd000a467a8cdc26906f204cca28947f233601aab3cc7f90f7d59ce020840b04ca00940de9673004647ac11d81fd0b521ab405686232cf159ee1bc83aeace701042058265004a06f4b398022acf3099401281bd23b208ec1c081fd0b521ab2b3bd3b508ed59d62b48e54ace746ec122810987a204240af47d990561f62b38d4910aae1cd48e954918ab652442ac566f823a048c0948ee2a6f707dc9bd566d83f60e6417c531180224c428e7c02d262e473ab35c3f9076559a623384750c91599e01f922caccb023c020911302aa48b2b31c6e70dd2010421f566182a2043aa84c47f0c8a5424325565f811e0a8c0ab80808f434a943d092a0acbb122c82f43fb87f608f417c565b8d4a41fab2cc277271d447688e92a4acaf4f6424f53158c324c52b2ad2a51ecd594e24584891ed9353623f87371a9a5912b28c5631f0d5926373843eac8b09dcacd532188fe4c82b12c48f2891587e18680bf81ce47c400180beac0f1a0ca7f55b1846e56c2ae7c51d1e41491e30c829d049147162a3854b08aa104c24e4d218c320a74a8d4cb7860a0c1c1d84ca586160c1c0884adb8ad2418217dc443093d0966221948483bf09ac12c8ca515b616140ef82fb196d0c66296924685f72b6c2c282fb2c3e0c64626c4492c790c662458d25230e36ea17dc31915b6077c17d8c4d1a4204f42b892f49a9b11d42ad4d2183be0c64b2496248633348456d858503be0c6465bcd3f2c3e169468c43198b0a077c6a68319196e1e0c4098d158892105a65bc5852c3e016465b8119238932de2d28cb686331614b0f873708fe014409b85292c1a0c642ad84b9005a158420c8813106a128c22084430c3216bc8b9951b1a2a01fcae751c58b4a336a690cadb03be3484b1285852c3e4714b034d2195b616140ef96452c3e16bc8e28d20ac9f08041c6864aac9b1054b25d13b0945592609781512c571864b155647803a042ab22d1c51a8d589665d96251a8d2b6e56d963188fe58c2650c46708ea192a0efc68303be096430c959b1941590ea2a8058ac83005401081f8ab630c440fd53f388c611bc32552c9a2924b22858c4c70ab933e637480db067d333e37393f283bf186414e824700321a0c0ef808508c656c20efc683257e0a7404781de996b048c99741df8c320924a8d8ccf0b0a32d4178822103be42c468c41df86020bf467c81df19e633243e281190f0e016265ac2fd07120e1c1c1864916a211fc65a50b199b632dc2248119265d33e622490b0999f0bf4323864508fe0e341c98b51196b333c65a962519f1333e0938119199d42c618082fd216158fe87d886ca16342c40ef5639905620c2b11c4432c725212b03c5a51a4156c630c829d0c9209241c482f4ab1f1614a9ac71b0c8932868e28ca090171d4c40548bb8ea222eaa47c34b291d4a162299284a6cf045c9b3529b82364a6a92ec05524b9496e02a925aa86b442ca1a54538912514aa57c449295d525608e9494a82b122ca0a4679892219e20b0c34902c1546635986f08f7b0c043de41b9860206e23ddc3010f751da6180876891270bf4449550d84d6581aa7cc3492b614676045919ca94b0244a9a546589225192a49c2632a1950f631094a4a4271204909541d84b65072a18c34928614cde24c943ca4b3047c92c50cfa19e105a924c4812b1d472630c95189b5b009ca7c4add8c424cda3b5c35b29250c7e30d92488633100418183010ece588c40781152392106212cc26b0c32100412c831908fe1cdc324867d1b761dacb0d8d3e863309641358619238a100402983030602351c017876b0ece36ec3bf87750cfa4ce456e8d21009a1694a8c82212a5a191212cc26b0c320ae4341959b0c4a4714200805306320c0c18f8301005e1d9c3bf8775101e016c56e8417009a09640ea804d15bb11246c54adba38a36b254dcadb15361d7456e563dac72127aacdc47f2b3558ee3b38775009958e689d8416ac6f14a4098855aac6b0f94162563387920adab18c6190e6e192a9b1c58526c5587e99c82510f0e1f14b0f562f88fe1cdc30c8648ac5b050c089562b86f25134085476b80a60c0c180802f258e1dac3c75629853e0bd2b12c121288a4484b125627853e546ab12c30305fe4aeab11c30306024dfa882d1050ce1471618182fd289613048e2533fa67e512ab10c5630941587e18082fd03c1471609491c50f05491620a924500b1587620088a4ac371234200805306060c040178449093e1dbc41d561989824efa8a1c0272285585e18182fd01ce02fab0ac0292741) (ReplayFast.packedGroup 6 0x533ab6acff92c72022cb6a80252dad57e600780110116054409695f8adaf3f24834822929a654fc4198835207a20443bc9511254a013c82e80b908a204ec52056d5ac725b54b599068adab45d482e56d3a1765b4628e84c1023e1512b67d53f112e08a497d56cdad3e203c952553184f654c2a99c08b2a6558e60459157001e54ca9fec08b22ad14862248520a42358e490845218a42388243dc5630945148629093fd0916394c244887b1066128c72485632bca38fa9fec52127f954f69528e4ca7fb127c419887b90224a94724452181ca3944290804110f6122471c487ba84e384424f88350ef220cc40884170b0a098c8e74847a36e4412290d53d0a42122c72984892bca38e2290c49f10662044a88887b1ca6181c0de8847097a1482423c49f10722244141865d0cb616dc4238e3921d3125c8a2484798f631fc24f88331022544441a87791062206ca9f94492c2643a42dd822d019a213c3fa873f1ca91486303849f1066204420b85872a221afc25c88350ef244c441885710a420224231846d08de15549fe82468a4331f463d8c7f190212e440d840102ae05540a88def00aa51d4290885f108e43a471c849708a250bc21c843b0316137c2e684350dee0cfa874d4492c260334437487b893e20cc40884172a2220d43bc88311036193caf28e390c1f00d4a9f944910f610c2306c60d0c1d219e30f95748f8705449034241876609041d6456d8dc6144a072c7c301ca43a47f5856d1ee51ece38d85588adb41449e48fb924924edc82440a5a54a205485d879d101e422c260811f014214743d09259018215142a480a5077e1c840a6856d0f66219ab65c4011036146c3f756c986f61ab2b63c6052ab55afe303848f0fdd5a56303848f0fe54f461328200a79342e42c68253045220649e4877d27a122f60a188bca76f039c95284c1024a4edab47d2a521bb437493a50e981ca390a0c1c4512d1d03963e180e5030643a4b4a96b589163feab4ac1832d6a5a5424f8833102242e47cb569583063d440c1849f2d2a1e7c7f85695906620d43cc88110ef2105c2c296bea1d3060cb5a95e51ea25a5432791fb01d653542b48ffc81d720cc40890b91f2220cc4088417106a1de4418881b006a541cb09804d03da082c07590e8ad7b0a0c33956b583063fe2b2ad5e51fc54bee01a8489106620c441a881110361de4a8884172a0e4bec0264183acaa5ad4a1381831e815ae6a1396b92bca3ceab5cc64f112e1224a9f8833106220d4408881b0ef2544420b94492a0e21eeb0984a5019a07b443d9673909a1362b2ac1832caa0104012840b22ca4b8424b8451087210ec27184df0b8e59cab2ad655112e534c8fd8f6cacab20cc40892492caa105c2c296bcad6b060cb5a8f432d72534c7c496c72bca3daab63d5df1e855ae641a877921563dac24b8229009a00b4027883310225444b5c92a51ef95ae611480b908a210ec09f8b730bc22cbab5ac18324923df4a3484a32cff158c7c550378b0a5a5a0c1d6b9030640dcb5a942708025b1cb64848b2cfe466c77a56c7a84e3f02b61c7f5094e1a3ab5ad6b9030640dca1396c7112e451c7d65037ad86534cb5a9147112e40dab61c8350ef253f43cf8fc283075ae4b6194270306225ca6984a30ad23ed4b64c04127663f2a9fec24f22b1060eb5c96c3106220cc89888111072224441a877910761ee4b6395110972509c20080e723e2013c00084970082120422893b3087616dc7e5848b0c0e51d432d851705060aec15f91bb0c62050c38d93fd03055b1eb6196b9106a1de4a1380e72c263ebab61d6b92d8e5b0ca6996b5884e5ad2b63c8350ef2039c02796c584523f22b5ad6b520d15b0e3f0903cad83584c02782291f615ae68fd92492d72534c8a3905ead7f120413280e7009e0884012806b03f60454b0f56bdad2e54fab5dd4d320d15ae64198811082e161441a87792d6f039cb4b804ead6b579481e56b3a54a5ac6409883529a55a7e02a969ead5f050c08156ad8c0e18c2b55c58522d55a5e110916b804a09948b5556381621d9a97cc57525f216fa3f0c897006a4d42072ce210fc21f0c072953da84e384298ed5b510f2229a3f0cdff2d161f0c72987e1092e558a3f0c7c30fc20394b4582831ca6534c41a8779107254f424586071122196c2db91452639558ea6988350ef2039cb098e38a63b026c04181430f865a2c72994d310761ee441a877901ce584cb4b8e3e8fc35a2c04d87c3285e1f8441a8779263a54f601691f0a63b0214237952e8fc3225ca698e3c8e4f08ec188931d03f51a2642f887503d900c6b0b80bf061e1f843b8803111721a2439345b990e6227c37840e581361f0c7008e2301ca384c11485b91cae558ca6945b99c26388c114953f240638ea072ce231c02026c3e181c52a7a395ca69883b0f72039471d91130286039cb4b8e5881cb534c4198811082e105435f88350ef220c440d848b2c26541ca2485b90b22039425288692d53439c26c553d8932380404d87c305620214a17802d2a7a38eab53c4990dca1b9cab0c2b12ac15a9630396991f715a8e7dc96990c0e414ab50c3a103fd5a7e28e9474ad3b181cb4c569b8b1a5a22b4cc58d04a6433ab4bc3e50ad2060ab4ac4891fc15a4e2b28ff0ad231304b26568f8d0a2a92b46c48b0912410a8b3d1670585427637e909c8213)))) (q (q (ReplayFast.packedGroup 6 0x6e644280a504aa111499885870b1649343c1877921520894a4393c10efe10040dc924d0f061de401a877f10361e1c44380510c0e5afca38954b094e1bf436f9371060222c20dcc0a5088a521c01a804b103601442009371097a038c0dc8769109621d42df8432aac7083c0dc554f8dee0da2a99c1290e42458aa98c8610a294dde09e96d7238d4dc6ab1804aa60300d40288401023a02849978059114a1afc3bf881b0ece552c10785770f771eec4348590a5f705648dd52e987ca0612951c52902252216075905082fb22140be40eb889203aa902d58506220fdc07786f72545448e36685b490c312ac27247418e8221842b550c5892e110402091229e9743149264efb89164dda532cfcf094103ae0528a6501d63d2c90296b5014a29940758f4b240a4ba477d888b093e20cc41c88111122105420b84b91f2e161497084970082093c7fd90e908a216dc2e6843926ee138c14191bb285e54a40ab818b0a2a1bdc2f2833f060a07ea77dc88b2d9a127c41988350f0220443bc8059082a537c7c891e9023a3bea974d6b52cad4816445864f240a3ffcaf292e89fff2264b1194851ffe20d4af48414a5d3562c7c85205acae039402d948722c21e0425c88330946158429d95e50e36471c7ef51cf8916595a7ffc80f1032206c3be960f214e584c1a881d526e13e66419883525d24bea7a5cf4b1ffe122c24f9657106620d4127878110221de402c8415082e16148e78f9903aa02e402751cfa39e4bac7f951cf817204748e74f4b8c9e3d2cb2a51cf809e57ac7814f4b8912588ca42953f2cae075497d40eb814a299402b809b01d6060cb66849f106620d43c088110ef2016420a94df22963d2a7f3c1232409335e24487ce81d7480c66b864f11163f9c79b8f91112e12240754fe7ab16016c3c08833290a128c7a585691fcd335e7a987e11fc529960528a6504aa222c92694870f0212e441994d3290a127c25195030ac21c6c29d8cd71f96473caf291c71f59473e0528cd714ca49343c088330946521444596b90ad257947da4cd7814a299492687811066128c12a9487093e540c29d871b0ac25214a6984b919ae473c8e3905ea39f579438d8561206a471e09e855899af0294532924d0f0220cc2518255290e127ca81853b0e361584a4294d30972015c04d8cd7238e11441318a72a38f121c22a96532072156409b8f1b26a6471c44e4cd7a49a1e0441984a304aa521c24f95030a7652143c187790f0e1f7425c93310b0a480c243845519ad3f3e2b4904099af1c6c2b091cf0ab23f3c09b822119ae00b402651cf9ece15a481d4fcf8e3615842ac813719ae003c00c96a1239d335e041808502860a0c162875f1ede227478e4a65814a299466b954f1f6309447e44cd7abca3f3cb469657260209447d84a6594ca0294a9895e52a9e54cc02c96bb049e20cc4088cd6abd7088498887c299af06f49708497008247a487484510e4e173421c84e32b0a047466b5533abca54caa98ca65014a3f3cb46849f10661e0402c9301023a47a478c5301893e20cc40895eb082947a60a896da9f9f193cb67903c94cb029402b809b14ca47a4901954f04a23f3ca5f8f42a3d354c4b4691e926724c047d855318c9e47a499c96cf1f6147a63c387830f021f743bc8833290a128c7b58fb12d8205ecac14a65814a015c04d91e92a62444ca1783d525c2125c020954f049e43a422885cd08722a9427185e10baa29940fd82c1060a2a44aabc357067d553e02d95338f0220ccb5d5531814a5a3424f8833106a1e04408877900b21054aab94df1ed547a605295e50c9e5b3c7b5958b00b61e0441991e8a9e33e142b4906ca307460c82054bfaa9e534a980c051290a481441987812672048c7a15291ac4652142c28833260207f28f4d0450a4315a425140e5a9e2016a052c0e52daa45d42908f2101ca0294b6a808b0a425b7c8ce84452a6600948169113028641247dc858d0a3a4a428cec08b04d252fa8c6c0252a6145d6afc919c902f05448f487c2814b148407296d501165b7c8ba80a5231a003c01295f901063bc477e8499217216341298f25102e4ff6443935aa31b0294b6f80e52daa022c290919d1dfa4634b4c40a581ca5b5404591752dbe14840b3806d2d3a003c0128081010612647f596a3014a4ff2b51c08b0ae204ec0d696a501de03b46cf8da323d55a7607295332da942be85d90aea7fb3edc826969d1fd1463607296d5011645d424c918ca2eb5b7c07296d5011614840a893fd1dfa45d400780251de242e440b88872722455c792517582a2022c8ba96999e4a181cb4c95311de145d60a891751e3e47ec77890b90b1a094c40b8887252e3c9a9fed6d52dba0094b6f852127fa5a8c7f553fd801e03949fe96d4adbb0394b6a85212dba5b82b71cd971b264522b70d17520915b7e2909050ad8f5b1c92c56dd82861e829c4c2030dee4e22b6dd49306f25b660978475021d5b5e1cc81aeadab390c290c4490a4158e68c996d0917b4a8445e92588a430394b1c8520ad9b122c2448fe4ac73022cb1c96d52dae5b3401295f908023e5c7fd8f0121721634303880f219e5a7c12794bf1fe15b368ce96d72daa58e420096d91ff65b3478056d9a2ea3fc2b6bd6d52c7254cc01295f9284e10047e58ef50916181ca698055106620c43f988112d3e145ca888fc10972) (q (ReplayFast.packedGroup 6 0x93c20b858503f60c149758433285632bc6978ecc9b7710cc7604d2f8ae204f40de8417082a161425c81fb19660e3490884690c4259c2219c06f111610cc6dd848d1a5d49aea468831106a4234911c779244136ee4458dbb092612447de920fa4063eaa6ddc88b1a3a34641278051080232b43c0881100b2105c20a81150c5212e43f985170a723edc2b8811d0aae51447784433a44608e4037824f05720fe493582f10d0210cc6d0c49320a510ce127888b08024bac0de90e128fe091423484750c42188c1838da11b7615c409e84330aae1cd425c84c7114a1ab408e8ccc9b7736346c58f1f241e579a6d0cda12a9a36ec656857123c549ae14196d5092650ac8295245ace2131c9da4d2f87f257a4340948d2c3620cc41c8831106a2044448908d0ef2105c910862907ba34ba656c7770f1a4882413c1bd21c20914234838d0ab901be17b888b2662016c2c28781106601bc4138e8b1d2a473c7498cad2cae128c3408451269245843af82e717f5209e037948709720ae411c8827248a5b5c34096dca48b473c02d87811066595c25191610ac61d7c38d83f904de32cc5de86811d993afe3409348904f01bc02d8787110e521c25c96c1223a209c75f406f80b61e0c3bc93310b0a222c15c806f2d3a346468e802f009a5b3c907822122b31a049a487cf1f5501be9988585047209bc0fd91592d3a222c15c96b90d0201ba8acc2392662161413781fb290e12e402d888b05725a74037868124d61c6c3908cb32caa36346c5920e996715c48e3406fad7603841fc805b0efe4234a4384b926621614178828300de425490f8143092632ccb2a9349223a40aa659c57126ed209e2b89159238d0bde17b8827248a552c6598257253b4bac7db4cb387f2095c2b8813d230206c407081432a9632cc017804b1f7a1dd4249929cadbf4bac8275245904e0bdc92296df0d0208e412783f905de552c141954d09265b5689f921f0f1a1e04408805901721052aa6d2eb20994916b6f86810472093c2b883f9027a460417781b10506050c1ea954d248a58a6182830707515536246948d27ce01d2922c28301c24914249913ea48b368c9224fd191163f4217bd54d104e0ae4b4e82f72d9d57be12e82ee85ef209caa686812d3a0fe4af7857105ed57be88e888b1f6d553611c81c5104e0ae4b6f86812d3a5ae4af783f904de0bbc141969d2caa181c017926b14e21d4caa655ef8ae2460407096baa48b0a649fb521184b6092a659c25d2421209e0288401104e32cc12782571d160fe49088e930c0e122ca6988330f0220443f98059082a145c29c81151d1a15c49229451023a397a908c6812c5132ce4138cb31d161634b448ec50d020a7caf74cb3904e32cc34096d5219e16348e78e929967209c659858d2daa433a659ccad196311445524cad81ca3a22413d6e12dbe1a04760824f047232c41fc82ef050632b439ec48b0c0e014420094d3242220cc41c88350e7a1e0440887f311221de402c8417082a3bec29c84a729be047405c8827009e21d4a8f4cad995a32bc14c829b25d64fdcb718ecc9963093c11c8cb119660fe40de82ef2c160a6497593f71d9e5b8e2b89180adc35b7c3408ec104de473c0728a7308a23aeab6fc23905f15b76b6b876d0c9e016c2c28cd726923af2b6bd1cf1db54d262289348adab115cb2b554baa96093ca3c828307f20bbab67c05b1116346468e920f1f7957be1fc95eead9b09bc53947cf89221f3ab60c60728563b12b5dc05b23f24d5a935c05b22c21e1c3bf8887211a49ac31856b99b4a36a482d96a5a41e016a17cc3f905f15a8e2c29330ad3b1234b2b520f892600bc3bf8783211a1de403890a5241e012ab46d68d03690bde02d802f0efe1e0c846877900960134070822105ed5a664458e8aad1b03440d85655a23a4132b29c319022557e625c944685f309bc17c55ef84ba0bd2af5c5a90da207eaaf4c24f2a9f51e414182f12a970884aa0539182864a72908d4d3091648429c4c6030c0215f42da526b8c0a49ac90f42f783660bdc0a1828300dd4e160a181aea41f032c1e1828f241d48167449203892a1724aed51e38f02204492251dd8b52166435651a98aaa444626791109163010421c4885824e196639091e287bb1b7436f865683eb4b846bd41e5849a46a48ee41b9845257bc99c417d88d2524a075c221061a07ea052c1bd092e010487484510b9a10e42719204806303ac7f580a5110a49343c388910fba221c3bf8255006206e402080eb07ba181c9c8935b28e216140be8283058a43a42db86590ea641520bed2e1008246ec0ab815502a243a422885cd1f7205f43278ccb27120cfa0bec40b008246ec0a88155092e114421c84df015a06f401190e90b9a50bc0c8818b21160474050817d2dc607940fa954e87bb03ac82995e5037105f68dd9385048900c60dc8497008203ac05280570136444ca178143050605f44588f73249a1e1c443825526b6162c3ee9593058a181ca3893910f0a1edc3c1879b0ef22244b1a83dd01ce048c0bf80310882104c21d80c70b6e0c3c45d86588063048c9a9911d006122c605280eb0372015c04d817d249a1e1c3ee8255285e0a0c4588f772c6a416a458c0a50372015c04d920282fb3dd407391130286048c8a587850f6e05f20dcc0eb037240b2219c1bd04c604f412384690ab5) (ReplayFast.packedGroup 6 0xc1408a95b102b2209cb3741038c520a74445862905721f3c52c94bf1ffe3ecc127888b0c3e47f4b13824900323bbc1b5907d0232050c02c877f0f02422c419810308aa127a52cc24f111601bc15c8f3b1462335c7a280590c3e589c08e8edc946300d4a69889910664b9c41a47cfa4061f3ca5f914b0f0220cc2908fd08f9f222c0378f408e7b114453946298c521cf402b806f012628c40178a59150a4d4c02d888b00de0ae46798cf71eca5a943e74a858c52015c03780930e7a28c452c8cb5005e016c3c18779009a0884998858511160ae468c8d1d2d9e5a948ac4a599116093c52c823905e60bbc34083f1247e06f431182450e920e0c1c481fb0bd2179c5548aab150a2a9c3a78160946301bc73c947900de5a645189699196b1144b664a31847239e412782f305de507ca3c462994625a74518848d11161cf402b806f0126093c65a823905e61a04a46961b106620e441888351b422044448908d0ef2105c910862907ba342a65ac88b00de00bc9a98cb49b4312344198831106a1e04846877900b2493c0b49356996b123466d8cdf24d528c639e805700de024c15c8a31239e016c3c08cd71066582451895e90472016c3c088330eda16148e7806f057232d46d085212db9368602d878110661a0425185692dad32d675f8e80946301bc1278a311b4208e41778e5d037a091465a858529d70e0c0fd4e5d9cee51fc44c811d1cb928c6127888b00de28c411c82f305de507e11c923f037a11bc122838303f607e42f4941e946339c490194bf1d251cf6518873d2caa0a0ca75806f1eca1244b6a565580de39e4a3cd3e11d651cf61419479146201bc15c873d239e016c3c08cd71066582673b85211d791cf6141947914620ae439e94bf053e3ffc75d473da8f201bc15c8e831cee1cf47ff4da1911601bc73893e11d1128c6518845100ae01bc0498ec1154a0a0c3408da12da92966445802f00de4d4c79e4a3188a2015c0378093146229cc1668aa494632a94b048239049e0a0ca3c806f0d020b5c5489655146220cca6984a30ad23b6a518c7811022016420b816b02ea161452c8a3103f60d6c06880f0acab1a04a3c806f1d061cf47405609850651e4af4c88b1d1d479639d91e50eae1d6456155d988de09329c4c449088a40ca99bc1512c1106ae09781aaa41f0c1c184824ca22f0a7417a510384420bba693c26f2b6101be693806f08921114921902c9a4f349c12d82391b3e01ba867c3532205421e77d88911072534a693c06f222e421c90784990d024cdc3028d270b1a433a693d20f1a4e01ba907d117210e483c4459388a10f483c03782b904ae421c7de8fff1f654e267de80e51f65445e9c496890b1a445a9c4d20f00de093c12b8faf1f72367c110953ea66f023c153933729064e2433b53fda2fe006415396a705660c1c8bc5389acb60aca693cd271a520aca907d24300dd445e8e78fb8a10f093c8bf801923f9367e04783f9053a0bba6bbc7e3222d347e30395328fe31c84b5641dd8b924ecc24a928b2692180426f85a90dee46dc9c4406f8fe250ac843806f0fe2367c68f8d77241e1e1c3e293fd044207740db9030a7fb1fc434083f927ab0a7c12e82f0a71344149b4520f9aee016a843cd9f0fe201bc222920e9a3f1a0422085850b1a347c68d84451f56172424a928b269251ec2fc84df20e21bd4423503184ba47f26cfc44900dd1fc66cf825b0fe1367e12e8d9e9d8b16d42ff4d9f80de35dc2248d9f1f72163484383f926b63b1402d8a790efe42343178457243e0a0c17785eb05e9367e0378d77088a112402d8787110e3ee42c6935b1b3e40c2949d3fd0f0d367e6bb805b0f06204c037844108921e1c4438fb9277e12e42c6862508224d6c6cf8da325264cfc8265293827a15c4af492310d2a171c0e1862128f610ecb05824720e24da416c86f7271135de12b824f00de35dc2228449088250acaec8faaa48b42ec2a44d77acaa093c3f8c06f088a112411c844108025b043f890530892124c6bb9049248a4cfc2c29310a48b01448248f21252604bc1bc93d49aef124c02890490a3a4a4a3f8c3f9027a58a43f88da3206259f4af447f18ae204f411c83f900a2181c24996c91aee16643108add03f6524c91f85b71e260a0c3f885172dc135de6bb84932c525b942c285a923a65b9c7899451248a524ab73c493023a5b8402c83b30f0e1c6c4439358adcb35dc98881fb062a474cb7094431e255b86186811d014201643bf8783211a1e6c90f80c5050612e441356c987f204f4b14967d1b2e57a2b60c06f08923b02b5cc6a30e7159f62cc9376acab01bc12b84491f7157a62b8813d07f2552cb358cb3075e1b5c26396c8aa971cbc39a91d30d5a131c26f9231096e005c21c53f5871a092a9bbc5c715b94a2638d8cb2a4234a24952423184620a641775205805e4fd26ddc6e50ce510ce08e8e6685ef050c07f406f8802222c037824f08660bdc7458dbb29a634bc41985170f02204402c8415097214e408a8e8d0ae204742ab94511cbd36ee15c8e931ffe4812697c051199f59f4a6942f79b7610cca1582f7195f122c76942f79b76522c17b92eb00de093c21982391b7601442008417082a161431484b903f6127c18288330f021fcc02c8517022a0474657921105060b6439e8ccf1a5e3b3a908d47f104e39a2657c23900de))) (q (ReplayFast.packedGroup 6 0x57bc22280ff241a3832af7c445006a42e491ed23d23e157a612e951aab6348346fd55898a5204dc3dd4d9f84b6367aac3d2412011555e9068e52a48f0984923554d8ad21282aa4c96903ae25d2aa3d14b0f0220ccaa1c4a10ad2408aa84c3f925cd52a6441935aa8f35ac485c5305853a4c12a29c5651bfd51462458e528937126ca1dd6751bfd4b9e14e95ee835705440d54bb98f02204402c8417082a04545dc52a9819a426a902d0f7075533ce67994529d8b1cbcac3469d8dc61b9c348869d1d892b6e2b28adaa37b159c824519183ae224a8afc25d048d451ea2a805a9dd316dc774513f898e12da853c14522be54527ccc0f50019353628e85488f434a9440a90bb0f3a13043d080a12da2050caa180c09a3b06dc3b34cad882e10545dcc585097254225c9cb9303ae2ee2452c273227d0836244943a840f0de41d440b3841a02cc103420d81660834973911d1d9102ce059820d1f32461c34192eb057203fc452811d1e3e04546c6824f03be1864a2896270c8e55342c28493195a105a452c401114902ce1068f9900ae02cc049824f01661a0c6a6848d01fe100415c9191082e10542c290a7262a0454a28966e81670fe41278683080201440178d1d022a46f420a80b901664d5ca548777050600340db95bca27f1a0c11c85a52cda581a7ccd2eb230e3b226a6d65928f2353268ec48d27060164110877f05e24234af84ca9891253542448051106620c441a878110221de49598f99082e1054b6586bf097618323ddc3792a91083610687bb01fe0ae4654802f01fe100415c93531eea2294246802f26a64bac7be8d051a0232b408e84151dce02e49549204841b08343dd820781fe100402882b900b6521c3bf87830ef2204c20b86bf040d32a602d94870f06204c20b86bf0ef21dfc2008051040f5aec017948106a24dc40e582068f7703fc768420d995203fc68e820d25d6412a106c0ff08020ae445280ff07f20454246840100a200bc8de8417082a1afc05c80b326ae44fc3bb800d0aee073c10687ba914b4cbc45290a780b21e0c3bc877f0d7e0144017938326ae4dc40ea9546995b00bc2008051103220443be8cad26ae52040e380af0edd347607f840100a20ae4853932f114a016435f877f0f061de468e9147005e4e0c9ab9371038a551e0748206a553050c8b951bd805e203c40c8813211a1df441a92a8a14f04f412783f92c5203fc76b8d9d023a32ac7914ed7a91a20cc41a88110ef2105405c9356995714a409e91bc995303fc76192eb1d9604f4aa384010ae232a4735811d265e229425c923129a63b5ca1590a6995304f41fc8cab1952093c29491bd86f252c4088872f0e6a007405591bd0495551e9758ecb195632a441988350f0220443bc8059082a045405c84b91966584ca5685711d7200b491884510876171caa54bc58ae62f12a9ac27720dd507e341941ea9d70984324532984ee19143999328a5cf016c3c1881325ce105a103c2070aee5012a5fc1c1049951e608a959ea83f161498a513b853654326a6c683218235342c28561082e44eca645407ac96105a9dad53523894e160b6817724094df6a03852b222946464078819211a1df48c852e78b0a1a0cb2c52a9a6ae1234a64807101c215849c2526b8e6e11fc3255191a9024f1490f51878d06456630c9644a28f3eec0ea9382a26b1a0c96550dfa11a487a853ced71d863a4490195db03aa3ae42db90a709124aa4a8350c18d064e3a837c7372a113ffe2db96bc9fa304dc08883912c193db637386e30c013d96182830903f13ba630f90c09d7f204c41a948c9cbb095c7dc4d1d80b234663c0960099ef1a0414f82f299e744d49ff4cd7826e562265ac3792a36091423a9546954f41c49be4a85860a555a414c829045d03ae07380ea94b3016c3c088330efe423424696bb249e05c4a644a31853e4642075c04f01d602fa3b6d1fd003241f2314c26f026e4c4486d41038246017207fc1030eda03fc11c805b0f061e6c3bc8629266103fe44580ff1f711db644580ff0eda08e47dc476d81fe040c3b6824f02464cbc02c85850f0607ec3bc879b2c3d209e24b81bd28fe582c122815f01b622c483785df0bb253ac17847cf90361dfa3b6c88b1f71040e07f81028e4f0a748dd410380de3dca07fc1031116473c15c805b19ae03fc3b68781106614843938fb48c531614314476d81fe040c02d82b9239e335c445806f1e7650ac7b640ff820603fc3e787278eda161411c805b0f061e6c3bc8629824602fc17bc30d245503fe3148103239e222c03782f7053a096c07f42f7abca3d12081c6290572093c0818727104e0a74a5f8fff230e48fc0de846f048a51fc1b58f1b2296048c9a980a10efe00b484582f70111209e11c824f053a209c03782b9230e3db4a3f8cd72bce3ba2413c06f080234bca69851710661e044088059082e105408a8585097214e40fd8a31104e3d9a393c1030c522964a15829d2376010411c90df25c2093c91f81bd2cfa11a423a82452c160c1c8a587830f02204c4198417082a1c9c2c284b919f207ec98884a3093e451c25b838b0ac24ed4b2e4a598c52010497081030472093c037829d21be46ec52c80ffa376050caf281bd28fe0914774836b0142047407f912100b1296611c806f080234bca69851710661e044088059082e10542c284b903f6) (q (ReplayFast.packedGroup 6 0x105c2c3858b2a2212e441a8779106251e407f84010c0e1e7c8f884bd00021fbc7248e11106a1de42c288330f3202fc12780eb022e193c22886291bdd02fe0738607107222441ee88350ef220cc3cc9131057218c438d86fd006604542ac826f092e114445884f315e500ce8f8803301ce013c05f961703990566303809f104e056471a90011f56048c1f8415982b2390a56fc29d115b0974ac44159904e00ac0ac812300b21e1c44388ad1f3e403412b95ee915b048c3038fb907e3163412b889a82b3056480742cb82fe050c45641599cba4b84020849701fe110421d85c70816459445884df1d8a138c8a587850f6e039c0ac829d04ba46ec0af832507e20dd47dc80f10756163487b8af482b34b840208497088210ec2e3840b22ca22c4271812301ce173409b8159047a09741654827813e40b41378239053a209c8dd4629a5c2010424b843b0b9a08e409b8529194a18a42d485c704de1eeca1a8ec50d5a58341be84690e310b2e24b844111624b841658adf0ac213b4aa5855885972ca4165804702fd0b2e24b8441116201040a1911301120b2c16a8b291676011c0b98adf09e62cfa3ddc4df0f750c4e18985a903f505660ac833f0546022289fd6ad110e20e444b4fe7ad3e20c2291c7f50a453d962d0949a9dcf110c07f4ee38c0e544a76fc257239d3b76236855c9b3714dcb564d9984723d92697c4531a4f12e46d648298dbe541a04fd20d013d1eee055913e813f027c3dd8e42839b0d14414409f839a027c3dd8445006a03fc95f9628839b027c3dd8d2f039a349c2d5900e9a4f1104807802908f210820e6cd270246039c69787bb013e452c3c38783110e1e6c0e68d991b3616142d5900d2be240526cdc441201e0bde11c8029084612e417b80c69b33027c3dd941d202134be9f08d27813e1eeca0e8f588c53349c0ac86288f771eec04f81c50572110ca69953f106620c441a881110361de4a88960f2c4a584c25e85bb01d2038c11796a90f8d2ee639b8bb898ab20cc41a878110221de402c94df2a2120de41b956e8f771eec04f8447283a56c23ddc7bb18aa027a66ed1d328253156a0e8df68f77587c04f941d1132047414e947f1dbd14862d5950e839f16ac2298602839b4afc04fc09f039a073c79e96551c19073e2478443039e37cc01a91f10ef220d4aa68e16839f1eec22180ff091e3d0c34185212cad073604f8411039a31540e7809f19ba110ca3c80350886123c8f88779106a553472c4d21806a110c4198831106a204440d8779082e583c02685850b6e08842fd4cdd806a1a0c221848f01ce58448f894af0ef2161441a954d2cb2393a62ac1cf013e110c62a94791c013156341844318aa11fc98a85852d62105a62ac4431bfa548c70241cf813e073c3ddc051091e3f9a24dc44327c1073e04f8035088603fc02884030936093c3dd829d25d63df4ac48ee7023a028402c932f0efe073c3b347bb8d06148601a844308064bac29096590b0a588a290c24f00a24c1469081b71dc659bc62a449b806a01442218403290e016c899877f0f061de4409841707c3072c9b8409f8a42027c7dc8447006a0f849f18df287c3587c223848f0806338466e9657049e053c7a18d2f1132145c08a811d053a1eec76e414fa6d64c8c953409f8a42027c0a783e11bfe095c24d4c5581424dfa24dc24f25ba0a74b258f7d2b123b9c08e889887c3053c22383e1091e31547008e051b3237f4a87858526b6221c41c849a9b33505444187f098ab316462a965a87c3111c247965683c3114c2fe414f888e00d49f1409f9ee6027c72140b5883a108c234926681470a7412e83790489027e29092dd01ce02d40918051006a100c04f824f04ae412c14e93ff0efe1e0c3c287790f361edc02481c9013a028482c8f230ace546c1bc817f08ea58b204fc12300ba1e0c3cd840300a200d43bf80e70ef201240e4809f0146028411582232c2e1e143db8787112201b40f08d9b209641642b3817f030a0f843e087af029d0786028848f08065afc303916311360f7435c86fd03ae16243b980c7107a14dc26240b5a182133423c80b5049e095c6cc8d9d053a114ca8785a70b2e562420f91d30022003c009960b048a457c1bd846f0d5a0224b4184b6816b048c07384cd00a200d4201805d0f0e1dfc3c187c50ef21e6c8f8804908820724a62809d001202842c281e1016a1334a62858508f2169c2cb93731b32367479191d3026e5834088839116795a96122969988d2188c0099284a32f0de4a8d824508de465ab3ac5652a5559b62c2950eacb711ec2d1868326d6132499453ab89724dae23d845326d5430613b85a3218114862908f9f1e72587c7044521a75600d40e684472cb637dc073804b0ef220d42908e32acb7587c8c38f5b2c9704a444c53aba7563d646fb95d71ebd587e22393e0a7574eacad8c03527c238a49f1d1f127c6534a9d5c447201d073690681cca23b120c9d54ee18df21ab20e6d61f2b62592c22280352c5209dcb2d8dfb1ee201442608129223a073469080a11dc1596e2229655276e3902b2ac44527c1592eb0f95b1088a00d48c396299eea4d4c722561fa41a56c48088f591c52014401a840301ce048c8c3900d27fe1dfc3c187790f3601240e480a11e0e582613b8d20abdf1fc480a55b1a01e57bc22280ff2b6157c63909358abdf) (ReplayFast.packedGroup 6 0xc2e184830b081655fa516c131104d22ee22180e491570c1c18283f904de0ea20f0c307060a09d40f0433188f60cc2331c453261913d6045813921a9126e22984208663168c227842083c30fe41d4417b860e0c2c0a8812f021505e68e58db8820f168c0f04075865e0c8c198849b057233448e580750062041c6818d690812026c0bc9165005234ac11f80f1045228b20bcd1cb020e01d468192a30082587c6c0410789364a8c12a93d919a2126c15c809b19e24a8c8e5807500623464a6984a3290a127c8aa8d7d090e115c12a832d0662102c020942f22264594141805b2a061e1c44387dd0c5e564c16282c30d7234b445588bb087e35ac331847719fa057c27a817b02f2041c5144d6b860a2a1c567830f03da21e43f248bb860a199c3368a8711762b5a455c041115610ea68cccd109360ae404d92a304aa472c03a8031088234642058041285e125c21d9165050616dc02d87870fba22441618efb190e34b669680291ad5346644b8d7c99e3126c95193390f0220cc44b8db500ea334424d82b9013650bc0e292a326721e1c3ee825519e2346416383e51b0d36d624d92a31a130a0c9694c8786120c1c930407599a2126c184830700ea0a0c6848c4f051a45e46434d09994e01d414191cb09360c24183828d1b8e09548bc920f1a121814234847500b612343c38781110e20cc318948d2ade128438d8db50ac2155426684491ad5371e184830722f2371a03accfd09360ae46ae824f254601d495393550fb54a9e15c8d5d049e0b0c1318229192d01d624692a700b601d43c387810fba20cc162817309414a9e3c68793211a1e043ee883100ba0b140bc84a0a547334463e48bb91760c3a94dc4990136021a936d0790c01499e23d85a30c85476e1279000a3b31594b0884c108aa515a8e5c26b20030c24183945a9ac7472c1264cd199a633448008d62a2c7110ca13500189360ae40188e5d84d235726d0c48928d5366622494269b0709946ae4d7980ce11a48ec4cd189360ae41348cd09abb0cbc1968309060e0914125861f056d34b61148d2c9a3308a468b4cd199a20c2418390cb048a01dc04c4cd386120c1ca2e4b198132476a32cc02704fe2c6224dcd4f093633f472e865899a3102401391648cb319646534af184e200946cc465995e2051432c81192b59320e22180b298ef12342238da11a3212749c2805895e3334c32c8d79022a452c3c08833091a56b40a18af12ade36ba578c30706164a8a32ccc7d0cb242342468309060e00bc41bd0a5050609d41224659906e31f432c848d10622bc46bc956f19a12bc68b1813319a120de63e865915e2334a3f0c4470fc119662469001106e320c63b811b0a3a360c42a8659191520de0a2848d01423574a8a87a7106d35762468d5d211a4e8a6aec775005e039c9d293a7295a110425c8dad1ab9458e246956ea183123484bc145249e4234418956ea00331f41848307060a484c09f827507520b541224fab9062547272ecb131a9d360e846908b214d35e61968331060e0c2c652c16302152c6618483050b620802589c309060e0984a2d4af586120c149ce46ab889202ca24dc49b19f912f63c088110efa4aca24dcd4f15ea126c3558565097a31f40acd44b0f0a1edc0ac90968d5712f46d7950f2bca168c6de80331b7112f625e84471af912f63f08c6b2296048c07393530f0a00b43db84bd1b060a9c83e814302fe15a46c344bd98d6122c01994011b0243046bc449b95ea353c25e869f0d561f8424d8c6a8d571a7c63293e11aa51a7e22484471aa512f6205830906160104011802b0d521aac34f84bd1ac62c4c6dc449b81d62c6424d8d8096330c249824b1381d631f257ad20d1a9d2bce15384990c2619fc33a4af1826a209a532c489088e242e01a935127c9242618d836e91634d14018483f81424a6a413c529194918a609f8737050232da261c2390b4a581c1d281fa897b08e413985a52c0e07ecaf583050e5a1ab2253c5a126410bde000800728e903ae22480fe806700cc04f80eb1c72122c8a580bf8f0220cc5324033806603ac17b80e70082125c970844f116210ec2db84a7097a049424b844f1162010421d92e1017e3922253c0bf094d12f6a8e883910761ee4448817f24da3bea253c5651c9102fe27184110a6202fca8784cd0ac213cc27885d50bb62c4ca8e8b191212242c57888310d6a51d41a986f1094e228441f84c485ef010424b848b22961e1c3c088911066127ca8e8441116210ec2db8efb050646ec06d856115b6010424b843b11624b8405fc5c709be02fa075c0eb1c850b2e36a86ac82b3050c39340eb806603ac229809f22961e0c3cd8787110e048c073860702b240ac81995f12a66161412b82f71f550566a8785210b0a54147d540eba2961e143db812301ce00cc02084970596125c22788b109be138c020843b0b8e4b842b080bf2092159c82a40bf881211e4a8784cd0b4e175c21a80f10646474c356943f0aa900ce0ac848b013e02fc0198e2722961e04419954d201500ce24586070572100422480ff28f2127c6368e0b106620d4073879f10221de40258e372a22105c00084c3097a16142c387f30066045c56f8de88067122c24f88350ef220cc3cc9131006603ac37e824f2d5902fe05f81cd1c590fc60928e2a839b122caa340bf8892122c24f88331022))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c1c1971f034e068c0c683f3021e2a143718cd51b8a5c46ba9974880570e641ca802b0c8a0e0c16b96faaccf0cecb33402b86660d6c01581a307f92ab655697109c9f047c08e8e4eaea75d34ba780f72ea3291c3ad8a50ae9f2a3c3ad8a88ae9b296c3ad8a60ae93293c54680f714bd4516523875b149d2d0e7bd8e4902323ca20ddc46508e6192a015c02b072a5d240dd876b2e9a0e649f98b43008a17348a2574d88f610925a1c399072a19141999749005606ec33e839726860e543b5906f06b60e648e180e1062e1a5c34986cb0e9213945a15737807e020a5a1c50b08825d2c5a18ff1037239225a1caad1686290cb9b8a46ae973f347e58fc11f46548c7dc402b87064724015533d8252512c99e80c680570e5c9a1876b26d600aaba4c395042a084c1c18244ae8f1124b2b51c3834e0ff23a0c6fb078a1d021b8c3bf06e11bbe45a88a30ddd1bb637691c30ad55d164938022aadb11acab6574394861ad4527574194a2294c3a78a4eae7f1ad435d8b8aae7b0d4c1f5573b8576433ab9cc35329795cde29d90612e6b1d6c3a88b8cae67007412657318906190a76ec4631db95cbeb508098ae5b4124a13905c9af300946bc4aad822a2ab45a145818b0211442e9421b8792086c542572b8eaa2e3a5c0cb7f17021d3c5c15729970e1d3c5c457278eb62e1ab92ceb10166377a0ddc1bb03f95c8e23284710aad5c860d180f0ae3f0d6c07850cf8412433a6fcce03013e37e212dc25b23415c7681a8445202d5c6e37283cd150908761e486e7043a2a12b8cc74f17555c5e239971580420932b89c5410a7e2792556c5410a7e2ab2150c03f05420202b88cb43148e14ec5214b4394a22ad429e8ac4967f0d4c84d4b3d967e2d0c29d8b3caacb0d94ab294f48fa71fe43e94d278882349ab87c48d293e512ab86d6bf110154dea9b8832ae1709fc0fe5709a20a424288dc03b0922446aac6c48104f25634b83c013251d040612981009a3b34741265705853e47526bcc2651af11c3e3878746ae071304a375701842a0adab7fc6d7040142d624c90b48f43047c3d0540388d2500ab7ed0fb07b205740b191ed01aa0442b7dc61904915be635386a10a5d5bde34986a10b695bd6068815eade70ccc192823eade34ef49f3820c9f5751d47d55137825244da9b9d37323715bbe0458cfca95352a4a8e559dab3a1e0ab76c04b23c61dda3d4d2570f525b42b2cc01d0225526e2349658a8d700249cb42b5856a41f29b9c52d0a5648a2875c4af095a0442392c6ff0e4a522489643ef83ae4dca1f5c209057643aa18dc3ef06360faa86cd49b21b251ac609563b880600d4223963aadd7009c13693452196594609d8098a9371ceca4d4c078eae301a3b6c167013d172e158876c8463096c11842ab8556172ab15c26b2c55581e2b29650a54f4b84953515d892645720f0c13903c12bd60148af48e070f04381431384760c4a3ddc52b0f75558e2bd9562a1d3010487455738c3e55ca139c2732c0d33d603a8cf4a357047c8d54073892201caa70c6db29c11e9602a87a4add31c3c23b56e78f024ce2842c229267242143c180052b395b960a8808f222548262669208a7d305149f443e187c201329f4c48d005e4fa4a6a511b8cee19c414185b7223549561419254adc3315444b56bf88065afab6ec48d2ce95b5e8e9918aad9f110cb4e50a79066429c41856cdaade577441956cb84520132253c595094d5b26136864aad83009c19856bd8f5e052ab58c13b23295a860468030accb08a4a40565b8b5645aab2cc61d250958b62249629891a57cab13c2832345585e41985352a3958460758030abdf112497552b18ef2204c9589480a7f715949fd55a5910e5692af5c80d001e0cc2af3c27f0c8d56c6338910523d94ea622293a88a37100c2228415082e42ac28d84bb097e1834417559589ce536aa38c60728e1347e12b8d1eaaff0dac8e453bb89264eea8efd1df0f2155ce12e9626a3af098c8eb546d898204a4a3650bf825242fc92f5547870e092aa8ad6a103f9544e33583d70e91541612882551f85519ea33901e83670f241ea81b2a9db0f3c12554dfa8d64362a4dd0d9293651ae3ab946aa9371d3c608546b8eba3122603c74f0eaa301aa33c25704aa3e3a95cd2b90831517680f8e1904a63822a2dc3f70369515e1349142a8334bc489095e6a417022c905532589724c922bec57d0875505e0188094a82b16143225413850252da853c7a3211a429aa00d3eb28714f8e20080510a3a1fbc3bf9444a7b304fcab953ad86d64962442c2552b2a1e1c3c28887217649f422f8884a73b05149de538581964dfea9094eca6e71d740b046898dbe15d43444a998e9e2a629aac6150b054d4627f9466a4ff423493f532185624942959c08507aa020a381c70306dd4a9e24b9664a547111c244940081af159c97440ad8966035c0565165804a505a8aac25f2819371e03a8d569b735064b0748ab80ea371c6dc878d0f02016408a88aa9b7312346dc921e9b8f01d40bc806f1b02326a6dcc2831b6b0c24183825b0489361e0bc862500ea1a9434c8307060a0fe4455826f027a1ce41d54d81805208e457a4d7d8082125c21d4d6b891a487a6b4c08f05e934b613982391a5716940fd4d0388a2340a68cd3ad2155340e2e4860099fb04e49a14cf18892534c668d3e7258d) (q (ReplayFast.packedGroup 6 0x1ece3c38b39110e12e43d98634948b0f6406d907f0d461392521c80d001e113c94584690c3a107c21084ab245128ce224802f091a127ca1194ef2a8220c41048351211a28cc1f54a3da84653bca9f883104120d44846822f146701c43e388538786032c87c46ef889253ba1b9c02f295d0db62b185671eb100ae1ad972106b600ac078421d95862b143a78ac680c711a43119284805700ac1ad8063231a43da031c18d2eaa5d64031802b06b643dc10e84ed03e60e5c1c183990dde214cb888399072a0e0c1cb83f903e61bbc4298a33155a0db4b6d8dec86db2ab41b696db1dfd0db612a837315b22a3c5368ab514c20efc1b683530d6a28e6afe86f086e728e4ba7875b0d621bfc1b98a5d14d128e65468ab30dfe0dcc35d94890e5128ce53f8aaf14f9214e5568e4f2db63cba377c853228a294210ec02b06b643dc0e281f3031a059cbaa975900c60e541cb838307321bbc5288a4f147a28d45228a33146e1ac436d835305fe033c1df86f12e76227c51c90f9043a082c52546ef8dde2a245468a8f2e9e14fc83046ef9486296c52a8a5f14c25d341a9853f0ddd290e07b83bf0d162aec37f80f706e21fec4518a4315862b1453483530d621bc2521c3bf0d16299c55c8abb06a61d6c3794853955a290c51a8a512e86293c51e95b910a65ce259ed57b1c5d2ce68938418959b103420484650ab613520fbcb7d2e4e2e120f4c1f703d21b54182937b2ab22b34565c719234d2afe34185b4957b16943424ab78e9e2d32550d73f0d622dea542cb370e9e2ce253cc89f115d29d61e482d507f929be1e482d707f929763fd88a3115f0d4c3784803877a0dba377c6b10dde56e2031c35b00c603c21f8ca8b07e237da3d6d66f154237b408b8dfc80c713dc283850100560d6c87b85090dc603840d183f3231a2a142d2933b0b56018a10dce41089238aa031c3f9072e0e6410d80628c9b379c08f8e2a8437156410d8031155a5c74b96421ba02e04a47164063872e0e642ac8aad2e3a2902015c8af0a020d6c01583f901e100ae457876b038a12e40158395072e0e0c1cc835b01c25d7c031821b01e213f42768167031a1932392ce5504aa41aa326c30d0c9a1c945478a61157603dc1df868b819e052c3d787ad10921fe426c868b06e11c9629f8abd14b629dc55b8a8915861acc31580f7077e1b8406782ff0dfe1c94896971b0ff6081440187c10b220d4c2ba8a69042e2afa326ca49146e29445278a470c561d6c99e8e5884370e5c1ca88af0ed65d7c031975500560e0c1ad83050436193452e8a7517a229ba52ec64d04360e5c1ca88af0ed65d7c03186d72eaa00ac1c1839906b600a407884d509fa06348758a5d14f209547fb97531dfd29761cb8399149e2b6452e8ac294f329ccba890648c9b5d7c326421b872e0e54457876b2ebe018cbaa8e1f2eaa31e445786d70ed612e41ca839707060d6c070830d060a46848eb821d043647aca53846f0c42188c6eb8e4d0d5a43ac2558ded087e028471b80c3235e42343cb4063804a018a326c39514fa29e41cc8a7f115e0e0c27e864c955f1d6c53b4aa9824a441a457c35b115e03c2550c1251bc122bebaf83970732069c55688ae9213047c6f248afaebe22bcbaa8395072e0e0c7248063121201a2545c12902463d6a457d75f06b622bc0d380f094af111407f48af94ae0e541cb8383073222bc59e8a7d14f229fc326ca770eb61934bad48af872e0e6455688ae8c9b214c3264a6fa3ae4684537916c94eb352c5e591d7234229be30f83c9042a47ac15b48b5aa0a3e52457cbcd2eaa00ac45788b508465c7c53748b587060e540159755179a22bc53a825704aa22d452b839707320d6c008810b15163c24ba4975320392a2e8a080f107f23e5253ad01908461074484c0132ab922d61ad818d01e122be52b8bcd2eaa00ac1cb838307325304a618aa914ba063453a862b15962abc545875b0d621bfcadc88b5115e228c3fb8909297929d6baa802b02463df252ec395072e0e0c52e862b14ea043c0858475289929d602b8a7294bb2b2c5458a5d0eb61ac437f8371291256e252bc057179a5d540158395072e0e0c1cc835b0dc61b2c28384f72ebe2ab4078831707f206341f99141150a08cc99d93110216295c53794c3155229cc12a862b1fbe11145504a73ab6e3caa537d01904aa3f5252bca7314f229bc51b8a7514ae104c07b8f08aebf0d6cb904bcd8a122f34b8fc3f92e3d2f361ad972117995d7619983fc979b1414baa839707322ab45e6971f07e636c45424bd19b66095463c4bcd86b60ccc1fe835b072e0e540159755088214145e68399155a2f440b3975f07065d7423791d6aebb0e5cbaa850507322ab40c697372eb95d7e18b95050d5e29fc53e8a770eb61bb2baec44101c25cb682494ef1d912f468c690d5202e5cb47e04bcdae3e1414220975500560e5c1cc80e103462ab47f484531faa00c4a778e9c97973fcc12b916d1f292cf659e8bcb179a2f425e5c5410a7e2f2aa82d5051c96094c7074bcd8a7a2f32badca7f14de29f435895b8959b11c40114aa9956a2b342098aa8aeab5d54bacc1a72e3d5d5e30185ff0b8a1a12baac397073215643b5839707320e0cbaa855b08d2475abaac47523ad1c963928a5b077e2a22392ca5b158a2b0c5448ac701ee1ac43a78724805700ac1cc83951942) (ReplayFast.packedGroup 6 0x30261fc8449088e330c78285711966133c263930306f61ab4b3e8bd98ed60c5c89e81ae97ab3104621875d18112f0633f942086cb0d941b38512977f2f545e0874f177d2f563ab875317a92f5e5ec8bc30eba2f5a94fcefd04a23bc2949c52508da129a93bd54700d549061e4824ca39b093cb2b51218b0a58f218ac3151cf139de2398465050232568838648862b0c5489084091cea105c40988350816096473b4c93a20e0a040dd4315a242102473a83151ce2102c73b8c95192616142c68e7f1cf2122488381bb0502093cb2b8dca862b473418a8dcb04ca490423280150132019a920c021002a09c491b521388e600848edc38b04950c5618a880b242639ca18ac021002a49048ed831503fd4906207840d192a324c8a6522ba20e09f40dd5213881239d489080b2a3b7102473a840b1cee088454751cd881e103464a8c930b52453645586aca28b13542d496fea24f18fc4e35121881239d42058e77088639e2883c72d0e66469a87fc1c1055256f2875c26d090618643259347072647223c5c2290f153fde09f906e9e5f122422393e49e5704cc9cd4e5da2424962727c48100d5379639b959b0c86093cb514de18422195488c4dbd877e44b40a58db58f621ffa6d7c209057e08ba2a1c815102642ec41a914d0a852156246921a8a8b1304200854510aa21643f788130c0a4b149324d87a3261fcca088546911309549ad88890f1249326c0c25304524a026bac5970b4e5b5a6aec44725d9354eaa280489a7b1234224948a9a4f1864241847697071bfc1b84b7f8b56114c8a04a51a39a1282524c2470492070c1bd92bc901709544058f829157188c1bd91d69017094440585a51e81202e40582511e81202e12782512c62186402b82b921c247242d7966f0282202c0fd8a49071222ac5284b6796fe2dac5b7875516cd2dfe5c18b8d0eb22dfa5c1c7570ec22e0a528c0570572026c52648ab80ae43942f9809b1476294c51f88ab149d292632283b306be29ba405c057049e0954b1885af028247241bd861921c20f3cb3782b9071a0e0c322809b1492294451f86b9058228d433e85f30e92293c529834f1015346e22293009a2f112401792b10f1e52aa67ac0310131329e30c91c909064d1c2d283930c95327e959815e993749dca404c99864a0ada2e8c0450ba210ea64bc26d2b7931e6a6992f92c1d20ae29a94708fbf4ea4a40478b805e52043c590ac85ef0a344408889110e0bdc41587df1072457416287592a3931aeaa09423093e53bc111822b1062423403883c301961f52632d42b1f111d063a8874098bb0d5435895a897a30f348f64bcd8d6a129442f4bcb87aa4a7a5ddc6bd061d2dee365835d062d037606e9498969b122cb104b39a68e12042d892d527d6154caf14b13827e4d0a57ac48d09163772578c71b256d2b1622280b2956b1614932482f8c0e124c4174ab39566353c1fc81790c4a2ad2561c13d24692ace03a8d92951b4e9469393a694bb4e8400793b294970a746da469f88a62a921ddc1d717750c260ca808283c30c241dd81e1049e297434246998272450a1ddd1db03c10c2658981790776078412783090d3e01d468d825718e10c260f0824f0d4a1a641848307060a091416b82d90756484c39c46a98122432a34fc3f915650eee0f0824f06120c145788d81047205e40fc81fb001e17a42ea8d87049e0c241838c711aae03fc222824b151a35d20f0c17907760784561807483c31a7c1dd81e114962b1404f86a91aea009c1854ac587762b0e31283f9156b0974559c6a50d320c1c18283ab075204f439c48ab8eae058234fcab50776078452588ab0d3e2b0c9068ab29587027c222806f2d36483462e469f9aea354c68b869f2d3522ae1dd8a4b03c222ac9204ab9892e0104a6d85df087d2ad61dd8a4b03c222ac1828af11b0208e43548ab5157250bc16681fb157717542f48d7c95732acc0378c6a956b0eec5788d81149607843548427156601bc63e4ab39aae1a7c8e78c649157023404786a9806633d20f0c1e114960eec3548c9f18e2124c12e8309060e09141418837a1fe016a354c6a90776097c1dd8309060e432c16c82448d53078452583bb06120c1c5788c9f1aae05e468d8493005e181c2c6862f1102423441b41e187761aa40f080748d532ad40bc862514960eec3548699156616142da81c511561124b444ab3956a05e45258ab326b6222444387891072016ca69844918c92ace55a8a4b02f20eec55c858d1566319255cc17900ea0c14455806f18ba08e49154ab594962ad41dd8ab382f2181c8b4871b00ea0c1c18283f915652ad603a83bb24e231f2559c25d075522ae63288ab1a21292e5258dbc955f1d3c4e64aada526016a547c05b23f242a2536c63f0e9e272a45fc4492a810eee5258a6c85ef122c303888110560f7444487df211a0a348ae90ad058a564c1dd82f700721c0445f4a8d88de10ea544c57510ea21442c94a6d82f21894342431b90be201c18d4a69a77214fcad34a6780be026a530c8ef14bf1d5c4754a5d990e3572525c6811496321c72e4a5b8452295624692829497321c6c98c7d14b63ff464c8a4b091a016c52a87811a6e20cc40684a1001e158c9d08dae94b70c2418391790506016c52a87870efe1f7484682c3044208a46b58c9b15ea325a52ac4492d3a329a525d5d51a79))) (q (ReplayFast.packedGroup 6 0x1be4566816715fa2bdc49b890315ff03dc8e34afd91e2247457dc0bb12452be6232846b23dd2bde05e80b911f529a613482ed112a025c534866b25352256aa98191079a0bb41fe832907360e1444a907e91fb0bbc47e8df695db243c575c0b7125923f608b8de6912b19ac388889482c30f34176816103220ff419388fd0cd601e415b48fd82c206441e682ed07fa0ca41cd838520fe1c44aa9889582be044400e917882c30e6c1c2839502c2225447e8b5f17d92b86176866b14d309ac34248fd912a0e6c1c283950be217cc47e8b95008e2f9a47ec8fd008e02dc5aa48fd816e2caa44ac16105da0f3431d8385160a22542ee8b02912b0e1417683cd0c760e5457b8aeb02c22c141cd8ae114d22be447e84eb230a225247ecae111fa2bda44ac4eb0bce17cc57e8b0115da10aca8f889509b929a627f88fd817a2bea0b0c3cd05da18ec0b0907e8c77068c8504161870a0e540b0834906aa2bda0b0c39b070a0bb41e6839502c206a41fe835f285229a457f8aed15ee23f43888893038a075c58080bd0c765bdc57d86850836198257fc0b7172a02e40238be909f22f9a534cb4f15c22d745918b2b04161adc17e86db0de2224c44f81d710a62d6c5a2863b2ad505861c2839b073a0bb41ca83db02c22bfc1108711021e1be434986a3049e29a45b08ae10eb63ff462e82c70a6214ec29a87db16ae1e043d1805d24ae37c426a85f50bd641ea534c6f917d62bdc58386b70eb629a20b0c6f9073a0e6c1c282ed072a2d645f78b4f16c22cac3ad8ffd045205825f7cbeb15ee2c1c35b875b0a7e56a25f5c0b717de1d6c29f8c5c96b30e6c1c2839515ff2fac5ac80b715fd2d7e05b8b5ea38f032c6de5185819e2bf2853c48d214e1282730c7210ac639828c0c6130cfa19c2870c1ef21c12f5e1c9824c977f2efc5eb456d8dd215b28a6d42b25fa00c28a3c5632b4a4a5a89ec61308fe1264a4191a723a642d288bd29321694216b8687f09e1b181c8b44f038a4e50fc2ae4ed7891a451a730d5030c413336455859c999730e461d875d1805310e2668cb2981312e49444695a8aa4ce2310d4552499167e33e942088674b249fb945a85df1a5442a82ef024604747728115199610cc66685710c421cdc8e384b9099a3c1c2cf8efd18863c4c730948708823022730cccd1996093c730929e9887111462194868b3f15c439b91c7011e167c13b966b0ed64602310c571199a332c7918621011e0fe4037918103625a3478380ef246a452423696668c43333466580310c411a5642a82ef024604747728057022a01b401785710d2a3bf404a8ed71e46493412a877f211a42b47928f0319661c6c8b08071214a050c14181b107120e748ea4f03805e49343bf908d215a3c943c18813199a332c25c84cd099e131c78393bf1de20c7c8a64ed78ae23334665847f17b31cdc662855b081e11b464846958ae23334665806d07f2167c76b8f2308fe1cdc13b8cc5238e59ac34a8bd89daf3334665806f0c431884783459f8ae23334665826f1cc23c8c0378f0708f200a42668cc50b3e5342730c47f0e6e4bcc650855a998b5244b3884c71d8932fe1319184997b1864135959a9977474cb3b4cb98dd21b9c21b4c9184d6186485b929324d5310e15c824f253e1694b184c41a49a423c85642ef85de215608e81291e51188691a85b38a4a149c21ad2292a1d0bbe091811d1dca18842668cb30e6e1c6c08a92350a4e149421a847910aa0bbc128825502f233642d98ef685df047421a811502463b943109235099a32cc38d873710aa149c292847915660bbc7818cbf04ae16cc7754855acae458479842ef8ae20fe462084cd19661cdc91a85270a4a11e412782ef192239ac2d982571cbd10d63108441088e10d2269c4790a4a149c914841d09a6215221ac123023a3b9408a92350ae211b429284cd298a04542ac8597086a33146638ec4886b1334a6285970b0a11e420f800f23fe045421c843b0dd2138c2eb9671086a2acc65c80e104a24212310c11d18861882647c5b721d12156236847523a6171c42a8582981311fc39b92f52922156c2e3846d26aa215600c843a8c431884091811d1dca045442a8f0b0c4a05e439b847f0ae2471c2ad84b9290e093c6508cd51e024bcc1288ef490ab048c08e8ee50ae2188402b811d02463b946048095022a21546478cbd19763be4730848d243635a64088a33082d323e08e82551e1a3b5c735485580ae302404a805b0f0220cc42a8c8f1cc2398c6488e6b29a6521c6cc8e6d097248bc72f831f2ce130260188f0a8c43048c08e8ee5022a0ae4559825d230e188438d8d69222e1104224844719863c3478286810ae2552c7878607181245a288bc3f90ae20bbc0598e631883123401794ef291a03844189391035d0bbe2b883f9011e5a340d88157053a0bbca178221188241c26b4c3f9188635a40479116988711247854c0984ae59f47764621a30e0fe4b3594b118121884224844719863c1465984cf098e310c24a85c9236e43ec3384c439e22330c1bd83750d5a1d24b3e8b7b21b118861fc8621188635a6059954f1cc5310e1538d6898130fe4a58966b230e30243408620988354fc66346218c4203fc79a848b2bf232ca310c3f92962330c7868f0f2a4e32cc26784c729a63b7c4188eed211a0dec356862121c20a0c14e921f1cc5) (q (ReplayFast.packedGroup 6 0x11cc23285a52bcd0be63238649243a4452002c2f9000a022c205856f2712146c75e86f31ffa3b1c244953f2c7a0884114858522d63a52002c40b0ade00149c4851b0de6008400a8ddf00621f7c2d28bc904424c2a5e4c005081638fca9f8e468fbf001420586f31c8e38fc7fe95df1c2d146e2058005179238fc01d851b1cb61f7c246847108ca11ac24f942310620a0c40d918f086216dc87d956c97932f242b787df0a36183e69e8415082e123444b8831106a206c3bc860e97932f242b787df08163ed469e841717bf1614b4b9540979315bc3ef86f31ffa2e5611488be8fbf146c3798ffd0ade11cc235840b2066416c5ca8fbf278208a482c867d0fbd2e562b780051c8e102c819847317921e343c788110ef2105ca40858504422e525e4d62721292e56002916b1c8d146e029806d0de63ff42b782f908ca102c249878b258e02543c6878f211a1e544088779103e20c4a698da9206636947df851b2d62413a5c8c021002a1694b8546f3800a0be40488e5483b7214c3e3822e800b15bc205800500da076c9c480b283b7015c5ca8004837302ec48340058ade102c3798b911ffa2f247da933904a21e1c3c193890f8a1de4a43822903725b2c00280bb03b52f265c88ffd0de615bc2058bdf00624e243128be71f7e34cc69884891792093c883912103752f9e2b78b9125de3ff25efcb911ffa1bcc2b78ec71d2a122422182512cad2e4602b856f05f210242058b909793016c9989487151e1dfc3c086bf044a206c4198c788de715bc02b82f90de6369c763808f1706505a379c56f00ae0be4204840b0de62e4604793892e491bce2b7805705f2102c379805b0f0220cc04a914d2712534c45d90468de73ff42b782550de600c476c46f3849e11cc010824b0b4a11cc2328021002a593a2b7c409004200542059015201612242b78ffd0de62e4471984472cae54fc1278255044207f42d29026972b0be403680949723102c204900b05f2022c758803b0de64054244847308ca0ffc8ca8265025a04ec78891ab20391bce2b78ffd08161024805901505f23ea43798e3301163ac401d84472b8e5b2a379c4091f5215bc7fe840b2016357480a456f88161024805901505f211cc2358091011e38cc75884470ade3ea437990271dbe095c02d90290efe1a0499346f3881235cc6b78bc88adf071420490150816402c17c8447012238cc0478eb1057235c46b6847300e61e0402d824f247e0fe416c954e85f310245ca90150de615bc7fe8b911f5208e446e8015247617a417c4b9188122e546b9856f15663ff45c8902717931a0c5d14b9188122e5480a86f3172238cc205900b0ade3ff4239801b08d63b7c12b805b20521dfc340917f264e3ac25d1c47308ca09dc64a4b958ade3ff42328015272a15bc5ca86f317463ff40598e54974715bc7fe801b08d6428a5cac56f1ffa006c235840b1722391c9c490a301652e462b78ffd08ca00549ca456f88ca00542b78b951722391a5cac56f08ca00542058b95172238fa5cacb950de62374244803511d2225ca9f94470be220c441a822d11d6206c3bc9449255252b25cac56f08ca102400a8e33172304e403246f38812102c5c8456f8812102c2b786f317234e24473c44720151bce2b788dd0de6239447485f10bbe17d447588e7119e56d435985750452227c453887310d6547cb7085928de723742f488e88adf1024205901520664e249778fbf11ba2e44463840b2066102480a816708e2119401080150036007c07492eb209e15c48f195990eee15bc85488630442228c37988eb09fe17b4a8a85569723102c819803508124054238846501c21414b7696de970736ac2068ccd24552dde222961c8fab00d422292a5101e2064846881b0efa42549de9465009a012c1e180cb041603a43ea4b61865244aa5afd08d24012d766f5811f1c812d6e23c84cd29ad2d6630c837904d659641254b578042092a5a7c12f169d2d5600f810d071e044a5a7c1512c552d161bc826b289d2cae8d78b23a7ce534a588d08f2955217642e8548960f516493244b7801e004426f84b708da10e2582c6e30a152c0eb99811095c309541468f4a9557113c945490990aa242470f484f86be0ba487e46c3931e1d744c6468b87960f2404344f781960ee487c416d89ee05b4588839b072a1a2a27bc6c309ed0b3e1e482cf07f913de1b184f7179205b45888ba306a230bc2f38a6f0bba309c5ef8c2b03aa0fac42785750f9230d442886b90c5616423a4c6bd03a61d24187484f873e0e64345c68b16ed1d26a0487488d1702dc5fa44f782da2c445558191172206745bb8167016e2fd41c18bf7077e03dc34580b9183a13ac60d416d95c2141c61284f717ea0e5c0158b7701a22e440b6850118360e6429e85591ef513de280836309ee0d145d18aab05ce44aca7a44f789ee309c2f38c2e89ef306c27b8ba30d8717cc61744f783ae1b0c1b184f701e230740688b9129f60c3c3b8884e95c3068c555489580be025a3a4c2bb2b6519a65e8806082c31b84190884d09b9018657082ed14d20e541c2839b073a058444a874900c20fdc04a83cd0dca07840ad86692aa5018614080610d092c061778dec95fb03dc29f8b830ffe1eac095c2ef02552be61aa95188cc303dc6de415b82b60222030c0610cc11d260d482ed079a18ec57c87490d26) (ReplayFast.packedGroup 6 0x111c80146f3943e1d6c50e42f985722acc17c448f94421d5c50e42f985f211cc010826104950be63418465081a1c3488a931482ff28843a98a1e82e3011c4884005881205c40028e3317ee2f9c44c9014800b2e0c5fb800508160be40bf8f8b0de64f820bfc2f917ee05fc0b8800508e6008400a840b091e1a0c7fe93890136234c46e880b04a222ec2fa85e919e64a449358fc6891f05fc23984650816191c2c2848f0f06204c9c48416891f0be42478ffd08e605fc23286470b4a192499c8d311a66441a247c2f917ee0084222930501650be65c1817f02e211cc2328021081a322c6468e5905f22fdc0b8844517063964002817f00420054341867d1cb6026c723848f11a62374b1e85f50bd254fc0ea81fd1c2d2e0e5f78bf7000a10245c18f6327c22fdc2048bed17072fbc5c1840b17d12fbe5c1817f02e2102401080151c662fbc2c2858d246e385a5f7c40902e238cc5fb8445170605fc010841723fa204c41a840902e238cc5fb84451cb6534c7234b8397ee05c40028409170638cc7028445006a2fbc2c2923d082d2fbe0b88b8317ee3ff42048e332782385c01a844502fe008400a81fd044201343bc8835112e391a5c1cffd02fe05c4002825517052fa69c480fe9707026c46948bb9b4e094412a8fbf170641621b9c35f059d0c5601080150036007cacc417f82e239542388465003e05fc18a84b91fa20c545fb8be906e6110c260904e86e72fa45fb824f11765b7a0bfc17f17ee093c5fa8be8862b2fa4127805b0f06204c18a417f82fe2fa4127805b0f06204c25c8315882a102c9c4417f862a04645f7824f17d2016c3c287b702e2001460d8c1d02fe026c1b9905482ff11c4232801b08d6020c46588df02860e9c1d0855511ae158405d817e983b2fdc1278be900b61e044198259209d306e0b880050a620504260892297ef102c8204bef8816410418a824f17d2016c3bf908d17de4d849de814316aa2fd645d8f2697df093c5f4805b0f0220cc12c8ec696ab11c45aa4315849e00145f783151ef12fbe002840b1ede2fa45f7826b00612fbe13b8a571f152fb6223901497d310248114be7881205c4719800502463d8a2b7c2170ba50c560b880051c0a15bcb4e831486e7093c02e877f103611cc204846b08160b341b9900b0eda583c81485b724490dce02e87831026102c9c4841701fe0dca166c01b08d60b34172808486e7161402e878110661e1485d847308ca102c1b9856519e6471496b904486e7001403a965508e6103c235840b1b1241148fb903a82e309a4205817120660dcc5f38be92d423b1c01d8491000a3de4232801500d652dc099904f107e3c9a5f4c465002a09a40334be784da119400a806b02e2369c6d580051ef20dcca0981331926413c7938585172343749324b578726092a485d1db03f11f7e05e89bc8de7111482243efa71626f21b9c171081240520b8c0050812005420583ef1ffa0dcc88e8279011a05c48058f631d62111c9d280e71e225a049fd901c82e30fbc7fe801506e64474046840b27121bcc0b88ebd006a48f43ef41718de6102c9c4848d0fbe203c40c8813211a1df441a924f26ae05c4a6a47df87de3ff41b9827908164e24239846526c6105a379c0051f0d0dce1f78ffd08ca102420586f30fbe242c8b2837320163ac42238b57026a4e947884b57888e3ac480e8f2f106a1de4aa8437387de3ff448582710fbe1bcc010801508160dcc75e803501ce48e4a5743738042005491c80e706e5242e1f78ffd0fbe1bcc2328409004200542058275296e01ac08a813312164e2494791d920ca3f1ca3c906692173ac480e90c11e21239e2398b568fbf119400a808d27291bce1f78ffd000a006c2058f6f0de63a0c9d8809f1f191bce002840b1ede00ec2b783ef1ffa11cc010825f048e146e141942287df0014204840b0572146c1f78f6f1ec615bc379868500623e2c18a803b284e508cabb8f468de7001420583ef1ede12242048f6305f620d43bc856f006a42ac0268f4704422e421f7c3ef0fbe102c204900b09120054a09901d0de6242a3efc40b08120fbc80584890a360ae400d86850fbe127c41987a3179204fc099901d1e22159485392a11d62050c8f347df87de1bce204840b11cd0fbe20582b917ce00c41f78ebd208a11943ef86f3284e46547da43ef802a564428d8be705721a14327844309120bec418881b10721f74018847308ca008400a83ef17d249dc5f58471003e093c02f83850cd20b1408882832ada16dc2ef946512423b3c08d8e6e97d7119400a8067073601921f7c51b0886119400a8beb00ce019446e83a7074217a42fa85f111da235c47288cf07de23aa5f5cbe7057200c4002809897d326ec2f485f50bbe17c44e1894f138a272498e81ec97cf001403a80150816504c9a2811517ce324c2c2962320764e248ec4be797d2362228dc00500ea102400a840b17ce146ca098e771b1235cc5f4cda11b6d146e00284091ec6102c7b7848917ce0bec41a87792156146c7a34be7857200144748cf511d22f9c204840b2016409c244849f10661e8c5e484730812017c09f813312f24074788825324b2556c7d44be78812102c3ef88e69793119400a95708fbf15bc15c8465002a102c22180311d7a55c4379c48d027e04cc81d90971e3915be002840908163dbc2218f628a37)))) (q (q (ReplayFast.packedGroup 6 0xfc4326839b072a0e1447e83fd06c23f1a47ec47300424902326c01500420fc4239846524ee11cc204802104960e1c1bc894c87e311cc2328021002a0fc493b826907e32abc4b98409000a11c400f83f107360e141ce811111fa24bc496874f126219a482c43f192e62464537832b05f22abc32181e1000a19344bd83f112fa1d3cab5897e87e3103c204840d07e124664b98643003611ac699809b01090fc61cf8ec507e224627e8c385049934ce4b9864308e2007c83b839b070a044404b9058955f25cc239802106c629bc55782e3048d2abe4b9836314de11cc0108d3307f925ce4b982691fa125ce7e882f912e60b8c1c284730042179c00a85f3072a07fc12685f10d0a2abc1588095119d2abe17c86850562025455788e49fa30be44b985f10be634441fc864d128e25bc46981a3008e23da4b9c2f91fa234441fc864d12e606a4469464d881211cc01080150c9a475c1c1957c92e70fcc002897b12e61d543ad897f212225f283bc4732bf5344623280151a213f4617182f9000a0e541cd868520ee06a40d38fd0a0ef0e141ce847300424054832c66b0499416e497892d0eb6249282cc40911fa232a6f6c4091adb0c742b888fc8c9b519ca2e464385c611cc01082d7048d190600284730042091c1258a750cd60e241b19014863b215432643098712092a17cc64305f2103418e81e10cfa19041848d6d07920adc13590590676416c0dd43098c8237b418e81e10c860be4002840f081a41641c283c703761684879901506120ff4195905b86f6445282cc473004209ac1255015a02a4164504874f140d41663aa875b144d40565118a250ea22812184c01b08d606a418450018706092a49cc939124a26bc57f89049bdb0c740f086e3220e37b2557c8d7155e23726f6cded06393f4646b88c7016e232a18ec47308ca0c7413586489f8f26844868f4b816e24aa4a6c8fd12550c7618e82211f8e3d2c4a64d1180d60674033494d8c860e6418e840912f226840e98d1112993f1e1ce86429ef31b3c26a4c95921a02ec4f54aaf8812102c0eb8f9d088e3e7a321c26b0c860c74002896d138e07841108473081200847a5824b155e270c64a81d51a252abe207840d0bce18e42d089c9139643cc5574f4b804200549574f4797d20f5c335874c9e5f103c205866720ed3c76aa481d303aa267273bc9bb19d617b45f44d3799d62fa42f689da99d717a42f38c1c8c870be432184091fad285e0b889de8c870c7417c800508120f943218a1719d616941148f3899d710246758c948c870c741608641000a190c0bf8d371d9e17c473b8e959d06289c3ac8a069d071d7c3a98a089cef39dc47689df034a05c273bc75311de27840d28da7808e244a321c31d0c820f6c002847308ca369c3218be9143e23a42f6875f13b6280c0d28df1808e24326d3c641063a19f46d38ded8bce09ac0dd4da7800a0afc1ed95af130534ee3af8761144529b66c48a230ec2281a320ca6d0c8134de3ab8e7712fd29b62398021116f0e8c9fa4641863a088417c8641116d285e69d83e519dd22de20488b7220e34ec1148d12916f34dc1148d108c83008400a85a503fd0c76536831d0dc6163e8e59106863b29b46b695a10639123e27c89ea863b123c18e8a6d1ada1894002840f0816163c0f0867d20ee19044b08a170bea2774883840908161ba46aa842b13ed19061a787571426286c359857529b1163e23984650c8e39dc50e448f863a29b40028639091e29b432085a108e6103c010840d21e6092a18eca6d1ada22dc002847308ca10344a78ded1b4e0c7437290e50e0e191c8009114863b272431289cd138e1d5431c85f50bc227044e189bb138a1acc2ba858f10d2214443988a10d661bc418e83550b8223fc21584f3137d37b645b912714db35b445b80051d2a37b46f88be90cfa3a0cad78a6c9d07001474a8df11bda3a0c73b8ecf944a1d4c5114e839ada3a5400288b71be23a0c5f44e959ada22dc002894f1a62257c741c67d2b5d29b64e489cd14da271a73bc75d0eae289c31f8a209cb700143ae87532972289272cc005139627243a794b9139937c623984650be617bc32148b7916e36f41358ded88e6119432485eb037536f623980211b6f0e246d5c39d0495369e23984650be617bc32348b78812008400a88b712be078431f8639128e25640fe8399129607644a6cd13220d22de002896312be19f445b89610e9e554c4b248b792be258c312847308ca17742f3895b0c9625642ba86b90b1e21ac45b839b070a24544a686ff0e5214fc2a0895709f6254a6d2c95f06be271a6d0c19f11d536263ae875f140935c6487875d11fd35be0428191011135b6239802104d6091a699c3c7049934c64b1875312c933ce0d488e8999b1b9438391a697770d0c5dd4c9588e61194883826b0c95324e239846b191b213c1af8a6f0cf5322e427819d076131e64ee89df0e9e27824c1c6c3130531766158962985f17bc0fc4c27984e28625afd48d16be20c2615c94f0eba2582613ca170eba271260ec9bb13ba1d744ef4c1b944228743ab89c685f310246b382f897ef0b844744bf5888e016c5f7c78100e50db61b6900d0ad23d6a5f6c47108ca1404283855497d3287c50e875d138d2f9e04988e88de71bcc50142f98d0611cc23282f929d52e0e476819f140d22ee204840b201a) (q (ReplayFast.packedGroup 6 0x6e44f341ef97d231742f58a110eba283a0e8c40f081215440e8912313fa1d8450741d1881e1034371905917ee2832081c0fd01f214c455782f9000a040c508899d0eba1d7c35e8a0d141e27f42a784f113ce27cc25288e5098a025c4218f1d0ee22eea081c0fd069603e4557830905f200142388465081e10242da96f720b21b4c5f485550206288c76789a32a261b0c3a4897b11d6025e0cf80968207001417c80fd20b22abc3ae89a5170644044be40fd86120be4002840f081203f408185850b6a416436686d51cee27244e58be913261d3c3ad901f0bd61754a1889cd129e271444f88a72202082c45d88731046170ca54844a820703e45578309000a103c20689c319e6078408189cb0aa227040e8894f0be627243aa89cd0dca3b120e8c3091386040c4e582f9081233cc80f81e101fa03e4557840f081a0e9c0f78ec51e3a344a081c2f9081233cc80f80fd01f22abc18480050c5625b40e889c90e9e27341668103129d0b3607c8aaf05f211cc01082df027a0e3c04b824d1a7607e61eb866b2e01074618482f919e603f407c8aaf020617cc4a741038812407c20590f11f3a102480f862b12da11cc010813d026e04fc1c790f11e723bb4704810326c21e1c74387dd059a358c7c740fd99e62abc07e830913860be4204901f03de264c36081d11a6627220f7c3a50742272c315896c83a3270c0e28021002a264c0ff94f90bc21f944e2886b1b8d03f60e28aaf061203f41d383a103de272c4c9894f0d7a0d1418787e3114233cc69988af139103f6557830908e603f40e8838b23ad07464e5800508e6008400a81f90bde27245f4874f139a3f1c87040fd88e60e4c8eb40f9955e242c239830901f22d5c4e540f98812001417c85a922420c2407c9059138603f44a781d703aa362207ec5f3138d03e6204800505f216a4890899f0e360c2446283ff081627245f4874f203e273439091270bc217d42f589c51376270c2158429085a18ac31389bf12da29141d0838f16aa24d44c989a91e12074407c80fd24f1449e184800513921d3c4e682f908121c6c5f4901f185643c44e18e770baa22ec4e250f18c56075c6c4c96d0742264a45dc44106120be4204840d081616dc21585ff137e5bdc3a545a9800a0be44cf84090e360c242078021002a10342058d8913922fa436d874f0d621d6c80f89cd13821c8445d9515185639dc2d485d506a643cc4e289a9041610ac4df8a4509e624d49c288fe917717d445d89ba9b1333cc699c021002a179c2f9951499e70c244e349998742476a485caaf1a66242c1d08cf304c62662679c90b0812001417c875d0e360c245f48cf321e20b944754cf3800a0be4204875d1b120f946d0942c9333102400282f92242267c3af90591332280c50689a109e227d40eb8cf312bd44867d287211f4133ce28185e513b610ac50a499f8812102c80387212005266617c9059000a1d7c204840b203e1c848018fa10be633cc2ee85f11332075c4ab895b12a210ac27889549333266c4cf8995085613c44cc4cf38816102480189fd0bba17c450589d7085613c44f9490b85f2242c89091270be641644bc8a0d0c5633ca893c2f920b20014204901f0e423e8489392130c563c744ac512788123e8417c9059128e2dec78e490b88e6008400a890b08e6008400a91210bde476c1005121800a1d7438d830908e600845f491211d9d34ce2398d33155e2d5e1d3802116ad34ce6998aaf000a288c3ab8a2706122fa42398021170644867e38246a23b103c20481d303aa269450886d50b693f1e23980212a261c4c1254d3b803611ac04180850cd652e204bc4730042025a5c1c00506122fa417c847300422e0c476809780be0b9404b8685071e4c7a5c1cd3b170534ce5578d331f8e0e848539097134a0be482c8a1112c6075c2048fa2a1bb1b2426a5059881e102482c50a7a11e008400a83a1212e07fa850c0bb12213f1e6998021002a3f1c84781fd212f17cc50f508f8bce287a7e3caaf05f2103c20492131f8e416636385b49f8f34cc508897d08e600844d286c120ea07643f2886b143e091c7978a191b8f15d42c94d33955e0be423980210d8a1ce438683a7049533ce204901e95f7103c20485b50bde5902557c30905f2001448f8aaf19e624b457d875f0eb224bc49886c528652bee57d891d19e624b437183050d96469c4558b7a95f72494679892d155e10242068d3311e2371c49786c509aa2bea6e3c30d19e624b4184891f000a103c206871b0ea624c41d690f30d922bea699ccf30a0e24b2679caaf0612247c17c80050eba1d843ab892f124a24c4a1986cf0da2248c48e80bb11e215cc49281a511952abe184891f000a103c2068aaf19e624b43ab893112561b945fb4cf38612247c557840f081a1b8c4958bf783c23b1257ec6e3081e10242068571159b371c7624aaf800a11c4232855b125e15743ae84fb125925ce50e8a210e9e287a326c75514390fc623886c915990c2632683f1155e0c240ce88e8861311cc01083091a2211c400f8973021a06444744aaf8c9a059c1f88471003e0e6c1c2839d125604444d98a1f12e62fac0c881a9127a2bf45014973925611c42328409063a33cc2ad464d88e600844b9824707e2193416a88e892e719341f88bf6929b07644494919804247f247ec465002a0194170806a8c9b) (ReplayFast.packedGroup 6 0x11244e7421b8812240c48084c1043505d608a80050eba0f6c04b8a6d020615dc17781750b5227b405c8d710db21b5450784130a0a307236cc35b14da04542328317232a1eb40d288ea8b53102420684c58dae13520bac115000a29b4081857707b62fa404b847108ca103c2048015081a102c2ae86d721e626d42b884fd09f2243c60e81751dca442407b8065127e52e40ae867d2d410c2608a80050ebe0c2407c81f90a0e266c05e89e486131d741ed8a6d134602dc05e8d7109fa27b20fccaf7132e02dc48140fd93d602f44d040f989f60fc204bc0050612025c07c84c50db207e418785a909f603f22d4c00503f216a404b86d90ea626943f380b712211f9e07c8005098a07e41848507061d16a604b80f90db20c244c980b7017a23fc28089bc861f3a544e689cb0ea227020fcc4c501f20c2400281f90fce16a418744298852271a2d4c1e1085216a23f3c1f915fa03e236cc473004222dc36c8005098a1f9c07c817f0be634c42f88a270eb2281c2838a168db3001426287e708e611c407c86e3060a1b2c8d387191d060df436c47e781f21b8c18286cb234e131404b811506120014239846508d627344e58751138246b436c44c5898a03e43628ccd0fcb0cb484844c5812e045407c84c50fbf11c4232855b09f615723b9ca1f0ebe280a38ed19516f51b6607c8097022a11945bd91951bd910b63688ccc85f310b444740f9812e0454184800508e6008407c8be90db227244e5874f0eb627344e0857705f21c4ca89824704d237b217cc097022a0c2436c800501f2272c4e4875b13821d3c4e6857705f210245f4901f0e421c7423980210ee624d48328e588ee726a408a847108ca102407b83711e121ffc2ae87ab025605a43b8c4fd11fd1b6604b811508ca0054ab88097022a001407c8a6d020615dc6f646c388e60084832457788e2007c2bb41039d9e1d743ab8a2681f3025c08a800508e2102400f80f902060c14368838d02223334361842d1ada045423280150db11b0e04b811508ca005436186d9874601aa361c309000a0c143688ccd139a1d544e0801f012e0454238838d022237b22c9c6e50e0e07848d34103812e0c24204840d0206264c2c980bd1ef226f22c9c0050612025c2d48593139a1d544e0854d0fbd16a60f089c68b271c1c37291a70d9e1f7a081c005081e102420687610eae040c36784d50a9a10b450186e50e0e07848884103820607e2262c097022a11c400f84c50aef43ec08841f9812e04542328409002a07e404b811508e2007ca2144c588120454232801503f355c418e4103812e11c408a840f0812103400f873501fa1b9484990f31d8a04340f08cc1127a03dc4d940fd93e202f44d340f9812e0c2400289c9020603f42a689ed01f2001404b83091392040c2a689ed022a11c400f838d022207e416fc0b9121d07e63688305022a11942078409081a0d6c18b8ec5232a330c08e8c6681fb10242068f79012e11cc01081f90e1a03f41d1824a83f327b417c80970e721b4407c4103885a281437287070b5207848d386cf0da203f64f680f9817a268a04bc309000a103c2068aaf01f203f404b81f902060b7c2a8842d0dca13145028bf70b5113160028309155e03e407e809703f2040c16f8551085a1b94207840d0ec22fdc50142df838a008400a8be914da153c16f8c5d03fe590467584c50eba224c4d244c597d2288c0238d7111d6066c1ffc2e514cd0b7e5f485eb0bc2309c16f887110a21dc445083ff13462eec51143ff8eba50c44d242df85be1d744f78a110aea1ad42c942df941e288c35c8dc683f307e40028aaf07fe025c07c830900420054a8a8bed1a6634dc486804712bd07e604b8aaf1a6617bc07e8005155e0ffc04b810303a2429c3af81c501f214c44d08a03141a1b045dd854f09e21f9c4f589f51082129426241d1804200546178200812f025c081caaf08e600844cc409781fa03e4557830905f200142078409081a040c2c281d10aee2fa4536901f0a9e1b6416f8a2313463b3c31590f312f6025c69d8409081604f409b813f03f230ac0eb8f9d1e723bb470493611d0d07e6239802103f10b7e0e881030b0a15dc55780f9000a03f4536854f0db20c24207840d0eba1d5c51390f317060eaa0fcc2df03f209322bbc1d101fa03e455780050aa215dc313ca030b531d8450e4577800a03f40e88aaf01f2154421686e50897103c2068bf6885b10b45048757140910b63b08759144907461ff81d0885328843ac8a0287ff1b8c07c8aaf081e1024206813d15990c3e371840f081a3b120e8c10301fa07444d283430d82425c4b181d7143e177450c85750b2621c4166c771061d074608180fd01f22abc17c800508121d7c0e882cd203e18ac21483ff133510a617c8409203e040c31580fd01f22abc1ff8969012e235a1ffc6b908120ffc20581d71f3a2eec09b813f0fca3bb4704886b00aa028402e85930efe15dca6542cd8d721d7c29889a1140613c40eb854f13ea2eec4f584a511861f9a0e8c0fd000a1d7c07c8aaf03a22684501854f13d607be05d85071219074608186b901fa00143af80f90a622abc17c8409203e1c742f9894b12ae0bf42a784f112a6255437084a5098a20f442187730ee216245dd410381fa03e4557830905f200140e8810303de4164508899d0ebe27f42a785070373))) (q (ReplayFast.packedGroup 6 0x1bc448889f9113e0334215887321f21cfc2e141618206288c4d286b7069203e44e580050e7625cc80a809702c22864378889f10e606e44b1820b03de17a463c8445142e23b42e18361034e29d432a898e83df17fc28290a083730014081873b12e6025c2f585f51422104c63c41618206001439d8973012e17540b0419b83520ff20b0ca110826177c4ef41038e76040c0b08171860a05c20b0c00502c2066c27d89eb03de26820cdca1f0ea2280a0b0c5f10bce0584508809713be104c4f785f30a02285c4b141618bce0784081873b000a1d440b089fd02e2141c2f3899d09f606e20b0c5f1000a1d440b0817f0336279428089050be6011c4ab419b8a0e13ec1eb85f312a505fe4ea84fb139d0586002875103c2040c39d8097082627542ee85f313b225440b8899502c213c44e8416183ae0d1404b84130d721bec25282cd02c105c6371847308e21b2c0b7d1a707061c620b0c5750dba1a3c17e82ff132a0e0c4d541038e7603e404b8005061e13ec4e389bd0bce140c4e18413137503e604b800507b603e439d8753061e040c0bf850309f6179c0a3c9df13de104c50840f981f2289c002814707b6288c1a7816114221acc0b885b902dd05c607c8a27000a051c53683db14460d3c0b08a110336307427789f90d661b6ca5c92cf128226dc1dc82ff019e1fac0028be902e217d462e419b9446025c002841313de546444f88a910e6439c0b794b912824b3c4db819b09ce27e20cdc6db019e5484002840f081608142e98c27085613720b7cbe90c9e19ac3328983184e084488c416182c200141ed814701f23d1c5134161800a0f6c0a380f9144e2fa4511816102de317460e809713060afc0cd897d0816112422288ed05ca3f720cdc2bf069e102c0cd8daf089211140e2911d0d063f720cdc34f0f8e1f343fb88a90de2103c20686870d5e420c87989b682e32fa41058209184e3cbc4c1416f800a17ac5f44161828e00141ed85e917d1051e07c908f01f2025c0028a11028e1dcc28189df082613ec4f7414781f2284404b85f30be2258c4ef841313de14040b840f9800a1d7c07c8147033605bc07c8147012e13ec10d82970a063cbc1a184f10cd6544ca5c86f90e26141c2f98309052a0ee41a5895313d2240c4f1816113590d2e20989591416241c4f989b102c30d2c10580cd08560bfc0b0430992a2273c4eb890113a226ac4ec834b04161aec06686e1094a0bfc1da94dc852f086c04b8175052d086e00283db081e10342f786c70bae141c2f3817f13d6257c4868a1509e243cc1a586df041627d44d984a5019a0bfc1da8321109a136c2158d3682df03e40a38005012e05bc18484fb04360edc0bf85030bce0d0a1dbc09708e611ac27890fb29721b6437c85070a060edc2eb85e70ce90ede32783b713b625444e789d713a226ac33286bb094a0bfc1f3c68913b10ede1f38413076e25621f3c95307af011c481421b8a0617cc10d89da86872784509841313e10c26002875f033505be07c8147000a1d7c0b7819b8ee617cc4ab80050ee617c44ea83090a02011c482416f81f2051c0b785f301f2051c27d816f0336179c28180970bba0d0c4eb89590a0e0ede023890686871ae4315834308260eda1a1c951130a0d0c4ec43b7930e254c4f48343857a0d2c10481d50aea50120b7c147000a103c206817f131624f427d84f1076e27ac4fa86e1068628342f786c712be141c879834b04120afc48689b302de0bfc27b88048687025c20982978a06276a0cdc0f9028e025c01080150036007c281819b1242179cba2841309f6248a0cdc0f9028e140c00d846b0112066c1a1896f052e23721a1c4fb012e0d0c46f84130bce23921a1c09701320b942f384fb12ea104c4b842959276104c49b419b81f2051c281819b033e237446385f3008e233a0c4c9d90bc225420a3c0050eba0f6c00d846b125a2fa453681030312051c4da87132a26022414a897b1b4223ac14bc2e511290a56239802128bd051e0c4800507b61d74239802106d61bfc14b8d71028e0d0c4d182938742092a0a3c005052a0f6c08187df2b5e0a54536819b05fe24fc1dc83db17d2103c205898311d60ffc4bd82bd10061fec3fe87f90fae201c1f38147040a08442e98c26828f1f040a38292852b29b40cd893f0772040c1ed8be90c9e19943358c271306084447583ff12f60af440187d305290a5e37f82ff07b600143ae81030fbe062449f83b917d20d340b780cb052e1f040a6c14d0cca19ac613821113050536102800517d2103c20585d3184e0844105898318ba0f5c16982b700da05346da836e8fbf00145f4840f08161b7c61386650ba60ccc3a64297800a1d740c4893f07721fec8764189800a040c53683db17d21d7420583d90312396c87d8a452852193c33589b513ee309c61b898317ba0bfc37f82110fbe00141ed8be914da040c1ec9429184e08440c780d101e6058c896806d0ffa53d43eb8c5d057e0a5a3efc90f069a03343e087fb21dd063e1ec818f2de91b661ec907e8613025c002877313ca179c20989fc8437025c2f785f302eb283420989ea81f30454002875f012e11cc232846b08160c2418281750dc61f7c07c86cb0e3a469c8d682ef04361dccb8985f11c6e11144ea421b88ca045438e847308d61b8c18286cb234e46b417780970a0e140c5ae821b0172) (q (ReplayFast.packedGroup 6 0x43f2095c44101920d8c0328a6f0bce040c04b812b0972104c1a1898921fa213c171895902c225d2095c44101920d8c0328a6f0bce040c04b812b0a020d0c4c390fd109e0b8c4a9897102c30d143a4412b81920d8c0328a6f020617cc095891311f223cc87e83450e920b8c47b412b81920d8c03281030be6011c4b290fd01fb0bb446740c981f204ac4e3819911fe03242f980fc819303e409580c908e211944dd84ff0aaa0652064c12b01f203244c980f909f626f428380bb11fd04ae07c80c9132600144e4875b138205844df84f309ce04aa0b0c00501f2040c4e680c913261af45f489c906921d6c4e090fb13521bfc10281611cb2063c33580f313060ef451c912c82c3081407c89c9000a03244c986bd17d20d243ad89c102c2307404b893509fa26f420989c30baa309c215887f108a1bc2102c00501f20194064899313921d6c4e0816111fe4cd44de85731326153c05b891e82c3141427c812b91fe02ec4de40c981f210342078103139a058487989a905fe019418489c90d6200143ad89c105261b9418291a70df215dc36d8be9012e04ac49a8e5907b2063c0ae864f0cd619940af88ff00da260c61380c906aa0ef410887f50ae6433445c853105721ca4312803082571034207810301f227340b090f300ca0c244e486b1000a1d6c4e08293123e11c42328143025605a447f84fd0409058607c830913921ac4002875b13820a4c48f80970dae1b544de89c3082630742828160852703e40028103139a0c544de8293183a13bc4df834b0d261b6449a80cf01f227240028be90bea2cfc62e434b9392307427789bf0db62fa418286e5081e10348d390f30df226a417f8e770bea177c4e18c5d184e15d41a98bcd2b010a4e07c8315052626f218ac409081a153c262429381f2040c4e6809708e6103c010840d0826270c36a90f305250c2607c89c70be20c244dd430f88e2119427d855d0e3a1eb2184c0f9033217cc47f80fd808e253a032c0f900ca03f44e3819911fe17cc2f8894f008e26ea0ccc5e71386025c28089bd082614244dd4195938e179c4e18097033226f420985f11375058605c88fe81fb019407e81a9032a058435290d2832b040c477416187e6068400f84fb002a069c0d4819506c61b8c010801b09e2037c19f814d072a2dec119944111d105360a688fb123a02e44cb414d83f2248c05d88f081fb03f40b0839b00ca0fc41c285e7029a040c2398021049a09ac2f880972ad60d0a166c13d0ab50586032814d1a2205820ccc409081a43720b0c5e70376040c239847108ca00841258383070e0a5c0e8855b126228244bf89a7142614fc0ec88b481fb11cc01080fd04960e1c23980212002040c51090fb076103f6032839b072a0fc407e892a829b040c3218a2107ea1d34239891905925c54081864321f62882032c00502c2053416680650eb6040c0cc8314859b0bb40d486f2829b058400280f917d205343408e58829b03e403280050eb627040a6810301f243ec4e64161820603e40b089cd21f60014032875b01f205844e082cd0326236a166c0f902c20014032875b138205360b3812b033e236a095c01f08e2044c07c893513521bfc002875b1382247c1b880f70ff61ffc3d5812b0a8226f43b883bf05fe040c07c89cd000a2fa4065814d2969058600280650eb6059c0818021002a006c00f8161022a066480a86f32b320f340c8863b052e26bc37f8938833300143ad816102ce06540d481a711d2233447788c703320a5c46c419981961bfc330416182c206840d488ca82c3008400a801b003e24940ce959880cb03e42398021139201941ca900080cb03e44e489a3059a01940b0890e80cb00143798a0501f227240818a2508e2119400a801f034606340cc893f021a24b42ad80650a7e0a5c4da80f716010a5e23980210e260e140dcd513048d0586475819d15d5040e07c80050e76040c80a897302c21d3c4e481b9052e0b360d488ea852f00143a781e9052e0f1c4d183fd070e0d845764297800a1d3c4d186fb0dba11cc2388021003e26d41e081e911ce0e6c4968111052e25841af8a6f04990a5e17e8345059a2634104829707fa0f2c49f837101ee1fec77287c102d202f4067890f13da13b44fb42cd94de0a5e1b080b7121d06e608180f9000a05843a789c90e7625cc80a847300420d5c0dc8a6f070609320f4c2ed11d506e6002874f02ce06540d381a1127e243c49680cb03720e0c4da41b98df619820b0c00502061cec80a80f9139606e44f781e90a0a24440b081a1043702e4497416181f2272c0b08397000a040c39d9015037211c423282058aba15ca0f4c1b913de03e44e5816106ae0014081873b12e6078480a8097081e102400d801f18f2104c50886d503de0e5c102802b23860cf455f838303d1081649789ef017224420dcc10301f2272c002873b12e606e417688ec83731cec002810312e6078407c89cb02c21b5c0f7901506ae06e41fe41ef88e611c419b83c7159506e60d488ec82c3040c51180f91396001439d8973202a26941a4816106be0ba42f08a190bd62844a8c889f10e637844c783c9059e470c0d08911016e24ba0b0c963020626940b089631422075c51186b706925464ad588a082c305844f781031446269435b834905fa001439d8973202a17542f48a1918f2082c36e84fd09ce) (ReplayFast.packedGroup 6 0x16ac8f941d786c643f20e8c2190b0106ee23d93ec833312542e8402b8e3600aa0cac4431951029697080a4831f08b4a7041699eda07720b0c525216104ae5168caa82231894b0840d1824a4762064c48b2a9900ce0b38032816f100cb4a406591da00ae05b8005025600ac379901501920194239802101a21904967824a81a30014095802b0042005400d801f11d61d6cacc40b781920014095802b202a1bcc032847108ca007c1cd8a6920b6156c5f5838502221eb2015c02b0a0a032408180b7122603441c18387032a269a068c10300ca032406880b71226239c0a1839b070a2d5449880f7137102de0688143016e03240328161073629a41c28b55118e236407b88ca82c3019406480b7025600ac0b0818f20ed058642782b905c60bb416b88eb119e235446985e90d62433c0ea88e481a302dc09580c900ca03440b0884f0aee0e5c0b482e305da23ac46788d32202235a0b4c577031e0e1cb8b4161805602dc09580c900ca040c512894302c20f2c1fe835f06ae25944d385e91126075c50940d1816e0324032810301a2250c1e5816116c2057a0b0c2ed11dd034605b80c900ca034414b818f2e2d034617688cd0d0252e205bc02b01920194081801b144213bc06886db13ea02dc15c816113420e0c1cb89b3125615dc17f8505121a0d5406680f7127a52e432796fd00da45f415382e71316257c10493c681ef05a407b8ee482c300ac0b085051219058601580bb091d03f6239802102e103460958a1c805704ac06480650206103c205802b14420f3406880fd07fa0d7c0b0926d1319058609580c9020628841e6806507fa0d5c4d18361121e03e46d283410e9225e41cd8aea81fb04ac01580d1019201942328015003611ac07e896106be0b9c16782db010a019c5f340fd825600ac0688103144203242398021044203f40b0817185c2091a0b0c12b11d503f6207840b24d903460648103025600ac510840f08161ac405b80d112be0d4c378889f0fee03f4936898a81fb23a417089790e9243bc4d0838313650346064806501f2276c05b80d108e60084167915e81a30d846f88da4816f03240818a21079a019407c83fd06c20d5c6d2890d134244044bc839b1e9500ae09580c900ca040c04b81e100560d7c174884f0bc20b3c1fe8a25143626441e583c703de1b6c3588211128626e42f583430dae269c1a4938502e100ae09580c900ca058401585d501a225844ad80fd0d621b6c1e68409081a43f45b0818f06820d841ab894911e6252c10882fd0de2227c429893301761b6405b895302be1a4c48a813709a9034606889dd06a62374176866921fa063c4b78357130a1d244ca40d18baa0f3437281e1012e008400d819906c213cc53790fd043e0bb419f80d111d61ac427e81bb21ce29e20ddc44511c2233443f88de83330664487835103d211cc01090fd031e0d5c4c689a30e923f444bd419986a606640dd90fd008e0d5c47d874911ee29a446341bb85da011c463419983320b5c02388f8833343f41ab818f130223e48808967073602dc48d418fa1fa0c9c23980212a2619ac3899633049629a469d402b82c204ac0648065020600145128c7912ca00ac4d3818f132229bc1b08913220225fc1cd8195816e24c20c7c10302c200140958c7912ca00ac4d38a2506a61ac406480650412063c1b0819507fa0b8c3a4897e832b0d4c36d83cb078e250c4dc84f313f622bc06795211151063e6d389648057040c0f080c908e611c41c186d50e32469c19e802b1b4d05860958103012e00140b0834318f22594023817189fa244a0b0c17101920194095809702c219a404d81bb2e5d05860b0835711d6233c472919111ad05c632180c882c329bc87e82e305da23ac46788e511a6235435881d52e7504ae06480650206025c1b1812b09f605842f38503068643f4176816c82c304ac281816082df3c744ac894b03b2251a0b0c12b09f60324081816102e227c44d385070176244a0b0c12b09f603241b186e300ca025c87e82b915662e8c0b7818f11fa2fac02f839714ea074482c8160831f0194064812b06c643f4371809705722acc5d1816f09f6063c0ca82c902da04ac06480650d8e2bec1cb8577061e232a0cac6e305722acc5d182f304de41640b6418f80ca03241b190fd025613ec04b847108ca006c2358a7501260b8404494b92b9a15cc2eb855d072e05860c78195082625bc4c2895102c226520cac98912b225d40b0899c831f254c4c3897102c2265a0b7c4fb012e17bc173816d91ca237420988de825703241b18065020604ac51090fd02da0b9c474416d819205bc364850102da01941b181030256288487e86e305722acc5d1840f0816063c4d083f1073625e457d85fd20f224344af898b068e1d220c7c40d081e1b24879847300420e54125416f825605b44ed806501920d8c0818a2121fa1b8c15c8ab3174611c4232855502de416413781d10d8e11c4207840d003e43cc1cb811111fa1eb4495416f82ea025a0b6c509019213fc0958021002a05b44d083950bee17b40fe8b7a82db3254095c0c900ca040c095816f031e05b428484ff122602ec4f8418f86c643f417685f111b905be0648363031e17c40b7412b81920d8c220812b031e05be2f381e10dc60324081809708e611c41a189a70d9205ba0c7c0c900ca29bc239802122be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x143728707060a05fc03282b905c22acc1de830f0a0a0e9c0ba434d8dca163a1a4c40b03f20d247d694f31c1d0d2626092a50ac6150a184d29d1c1905fe0bf840b2d0906e62a8857282eb07e4495416d88e6119423591ad0f5902f605e8065003611ac002817518360d0c0d4816d05ce0dcc1af819b0796022404c416d817a00140ba8c1b068601940d4818902da001460d81031eda1b342078409004200541ce8399220e43d20c4c323065a06220bac16d017a040c366800502fe11cc232846b081618e41b885eb0372443c0ba8309235a465416d83490f5a0d3c037844916b90d26a0b806486130e9c1d29640837302f40dc42db926224b43ab891e8373040c0f0817f081e103420596631d8905d61ce83992c8105b605e816d05b60c520b6c1b9017a0194239846b02da06a41a6860302ea0dcc33b416d837205b405e806506920c240d18065002a00141a182ed013622c404c434982da06e43678409081a13542b681b9017a001422583438692288218ac2f900090b6e0b68315037302f4081416d817a040c0bf80bd068605b42398021037236dc1f741b98eae00120bac60305b617e205ec361037202f40ba860300ca03e41aa83cd05ce066a1b0c0bd02ea0a521aac0f906be180a1a7c445089240ba1a3c3bd00090c16207840d060905d60dc80bd02fe1f941878174837306e43f28394859741e412340f7805601940d483cd05c20e6c1c2863b16c224bc2bb89b7122203dc0af8940852b1bcc00241b98056287c05ec6e500ca078405e83cd05da18ec0158295072a244451181b9134a0d5c1c182cb21fa26dc37c8167032206744a08aff125d06e603281e1072a19a4239802105d21c4c0dc42e9861a0194334802b12fa322c8808962852b02f4015806505da0f3431d8669052a25f44888a2314220d5457c86b311421f8c174907313490ba6032866908e60084800429580ca02f4334816b88e600848728246817b07840bf806505d203e48728ccd061e0e5484986af0da20a540b683ef069e0ee405e899713ce261c1a3892302d60d844b882e50c7e1a14327866513d208442dc911886c30af46bb9074868f0e9c4a68970817b05fc368806508260f2444980bb038a0efc0d280bd068e0e9c0b782eb2ac90d1e4918413124d0ba60f082e9072a03e2174c2e902fe07844e18413068e26f2174c1e102fe0ba41b0800514da0e563668ccc86c307844fe841313ca0d1e18780f885d307840028a6d0ec2333436786cd02d905fe4ed81e105d205fc1b08395068e03e21cac17f05d226ec4ea83b513b90d864dd89d513c21d6400242e982fe019417480fd06c20f3431d89db03c2333436786c50a290d86174817f13aa103c20689e113b60784002875513ba1b8c36286ad0e1a11cc0108daa86a701ac04d40fd81fa01920b8c2d502e103f616a80fd00c905fe0bf89da85d300ac4ef418995660ae41fe417f831225440bf89dd06a6001401589df05d2275c35986f1114e1f2c1b083950c7e1a142ff866513c21d5c1ce89ba872b27744a889d712de5cf44c28f2f0bfd0d8603282d905ca26141f5896e82ff254403281e10ac2103c20686e30a0e179c278817f005624044eb89d10d7e277c1a880cd0dc212943628ccd0d5a278437c870d13560bfc1e0834d13760d8416c8985041259e484143618056277c37181e1220e00ac4ef86e303c2103c20686c50d5a1c344d582ff0df2179c4eb86850c9e17741f3434d80ca119400a82ed0352026c1cf839d00d506260c485f313b906262f0806505d6078401589df05d2275c0c489bb03520d7c64983fd0d0a0cdc88341898d6600ac4ef80050442062403282eb03c20d3c3ab86f113c2227c45090e5199a21cc3f189850da208444ca911920ea193c4b7863f0d090ba603281e108ca1b341b88005199a27843ab89bb05da06a41cf9195013505b61a689ec80cb23a41b082e902da237c47481e100ca1b3c66683b714c20012174c4fb05d10d364ee8413141d05b625c8097069a0d841eb8507072a05b21ebc34d06c20f5c27883f1072a12e41db8097000a23941a184130eae27721f8c065081a102c383874a872b0edc0028a5f11d20194366839487af0d3425c88e906c20ba428843bf9202104c483434d876e0d842818505077e0d341a7890e877f01941df83d70d9a23921ebc3b711d200141eb87570bd2283a1ebc8e903c2019466685e914250f2636686d113390efe35f83b700ca0efc05e80bb11e2243c1d386f111ee22843f19074877f01941df89a3121e02e41d2892c877f0edc0028757077e23a40f0806511f610b448943bf80ca02e446583a511ad0c1618286d10d590ed63b0800486c30d840024371881e102431c85b486c30d841da88db06e2238a1dec627138d0ed603286c5076a238a1dbc36111b50ed61b088db00ca1d6447483958b2623ba1b8c76111d50d866de80648697102420684d48693193450143478d8a333218ac409081a15347bc43098d9e0c22187c6cf19990c26204840d0aa6135217ed0e710dd0ba604b85e70a0605b2171c0311c310b2e207840d060a0b2a16dc40f081615ba16bc355069a2722167c3cf239103e607c802b1395040e0158103144d0b260e2911c852f18645a2429385023fda10fc265194d086632c8b38840b1bac55041ef87b6537a0dfc599037d07a624093d883bb) (q (ReplayFast.packedGroup 6 0x8842c293f086033da416a83010692111c18192271be50d2631284472a7e0c0c1738df686033da49e58625043e54fc1738f3885c358f4a2386bf25f10b567b48489088e0b8416a83012bbe37d47a9834784ae595a180c3011bea592c7a743019f06225c4198781102249346fe8df306020d0e014953f044216ac8b64301888e4a946fb42d585c23da418083432bbe3d4c0028f4f068e3d546728ce319ce11f4223807505ae0b547394347888e100ca69801f10610d0e7b482e106860c047a091fb16310d0e18084032a7e225c110883106860d1c00f953f0442596c7a24347acb63d0a1a1d65b1e7d0c0624484470602577c7a495f51ea50c061808f4906133cdc2448447041b0834a9f430186020d0c1844315862a3ce21a1c64f006a111c44b883310220c3c9528315a3f6469428d8e74861f111c79c80310c1e39c2184c301088e100ca9f8897044220cc4188811211a0c148b58585082e3d7c7b0801fad3e007a182cf391e8a00c48d78e70860312242238f7d1eb63d3c6cc953f2c7a40dc79f42e19ed20b841808309060a577c22395cb1be90c267b482e106020c142238453261a572c6f943059bfa3d3c6ae86631e7d0c0e40580e486030b847b4844709120c0418182e91e910c0e244844705d20a546fb43019bfa0a547a742f9893a0bde2b18ffc85c34f2c7b482e105ee577c7a442f79ed20b8417495df1e9d0bb679f82e91e710b861768f6905d20b82176c21f1e710ba624484472be50b9e244844704b258f4a238db9106220d435f85750416206c3bc859125f25894a748869019a0bf2170c21f1e7d0b7e390856322c2128216dc0050c26126423f911723ed0b2e0028027293611f4153849905950b5e017848d18d50b5624c82b10c3e0b2e23b82c988fa009c229928520f61c449b742959016595a10dc51502e2144a106c22104035aacb1e41118222483410041118c9e48346fc824f013e015c0888f6b0d061864acd8f670402193c6fc809f02223dac96e95ef1ead044608882571eae507479d42018c9e37e404f805b0f0220cc106821b0401083602d878310261e1c4438585041a4d6c7b5421b813e086ca878f568437122cba3420d8b0a168c68a8f5684033d9c5a68f6e83ff024c51b41fd825e0de4b3041f9a2ea390a0dcc30106061d9a0bfc6d706b20c5a0bac80b00b505c636991d082df147444e416d84d2432a0b5c3812509051e7eb811380623a7a081c7530eae2b6207ec44508923f7207cd3dd019103de29495ec817b1b04a054097800a47b4b74907e80d70bbc02e406580a220aca3a406186f204bcb23824c8057583c3e7805a8043181c17b862e803f466c77240158dd22c12002c097002a001407c401b891208349ef8430800b00ac00d8015000a288c27f817e800b006c37580bd004217d400285e90b5200544b18a1123222692002c01b099e1bac00a8471003e11942ad8397134a0084207840d000a405487982e880431bac035801f803613ec27c80bc80370f6c00a806500360f3400f802101fa018407b819b005625f41ab8da5144644044d2406b802a0a52030c021002a007c14a4021803600540328473004205c401589ef079a01940eb863b033a086c488401f80360054032847100c20bb4015801f0bce17c40a3401f805600542398465017a288c2fa85e90c961a14335896313de263c4be82c90d6a5cea00dc103002b05fc00d801f002a05ac0024015873e05bc089801f003605fc2388465002a00141a184290dc61b141ce8189234e13fc035855702da24aa0b7c17f0be2044c00f801b00ca119400a800505f20e74176835282272f24089801f2e46007c00d817f00ca11cc232840f0042005423584ff02ea0e64002834303c217d42f482ed03fe505c31f873102de34a20bac01f00360c52089c01f003605fc03280050226068c28482f88227001400f801b02fe11042398409004200542358175035e044c1a185f70bc617b4338839903fe5d2c1ce816e822705fc00f801b022605d40d7800508821c6c0328021002a17d42f482ed282e18fc0fe8399069605bc1a4830882eb0014032819102d710a42f882f88227019400f801b000a1b141a182f905da1ccca0b401f82fe006c089816b02ea141427c83990a06001416d801f03721d5c16f41b98172244a0bac11302fe141427c839911fe26f428182d709de26fc0668399213627220b5c55100ca05360cf8572822701940dc817f0a0a13e40a6401f93e227b43ab89bc803705fc220806508ca008400a801b08d6102c3728707060a05d40b585612126007c0d4839f031201ac2bb83950136080417382d502de02240598e0d1c1637346f18df3028a5bc200fc70702ea1b94182801f21f60ea200fc16b212611c400f8393022607e4032819f0aa205020fcc16b02ea0194232801500d606e60cf81b882d705fc0fc85f700ca05ac0ba834d05960b9c1a342cb80ca119400a8031282e026409c806a83f305d41a6870700ca00540fc86c5199a1ce455994b70572505a0fcc1750dca1c1c182834d2c8207e40b58473081e008420582cb0bf507e62078409224505ae0b58175869a01940ba82e50d0a0e443614175869a1c1c0bf81750d8a1ce41d384ff0a065c8a0bac34d02ea00c43838065012a017c869817f00ca0d3467a80050dca1c1c18283bd125613e40d281f882eb) (ReplayFast.packedGroup 6 0x208204ece01088e027c73f96010f02016c02c8051006a100c44b953f106220ec0e3908d0ede4ef404e80f519ae3b920cac2190d064564058c305003608647b48489088e02c47008d051a023df40ca8f89061239fc1aa834c8613380418a824f06110c5624484472cfe44e2184c499054e380430f95db2a3616dc772960f0f9e51120cacf7d088e027cb878e7e816302c410c830500363da422381950c9e0c24127836d062a0e5c1d2945301663d721d2cdfd01663d6a1cbc489088e44e4a648c5718a60d546fe436d8912111c57985b72c1e207440f8781106a016c24e8dfd0ac63812184c64f0912111c1848093062a3afc1cb8585082e33b46748f5b06aa0db424e43978c261a0c01a84470c8a44d4993911b0eea013411082f3054a4242184c683006a122422382a709322bcc9e985b72c1e2074410881f10221df441a804d093a088417883090c8a161420b836d86da3d8a0cac305003608647b48447032a024c18a82610d06111c75f83970b0a105c6fb96010f022a2c02c4397aa7e29ec0ea8ac8872b380c0598f60862b372c0598e74832b0c1410c8f69022237e47bf8d071a1606547b04305860a4e4c18a4305862a006c10c8f69060a3d7c90683731cfd0e0e2ab94032462525c8e94373888e0dc62448403006a014c1b0c49f069f20cc418883510221de420b83e108290c1610c868304f212047b4807506c2167c96186130d9a1cac2c28595227a39f47ae8447082e326c4078221060a4c9c337834e86c3086413c868300363da4244844705da0d8424f81ed80a600d42448447080620cc41888351022423440d81b90ef242549de960f2892013410883c3019e1b7c11583210fea213443e81ed0ca21fbc25484d883db3d840f6841686c3111c7408e7529a600d40e28447106620d469088110ef22dec20b804d03aa0eea1a5c0530912111c20188331062423440d9095277a583ca24953f051e194414880cf04560d2a1aac053006a12242238403106620c441a908d10361de484a93bd2c1e512402682110786033c11587c10fea1ebc43e85bf0af21fcc28e814a869b59fc24e43159ed2086400d84471b72225ca9f85b7106620c411082230456204418a8681069a0d4c7be84531b5a180427d960718410d4e13c81ba869b1a042238489211a08842db834d254a3d7c13c848315e6167c73a9095060a0a0c383834fa1a60bc21a6cf5b1efa58f413c84832bfd0c562238489112e20c440d9449006a20d43bc804b019a42344198db90dbe100c18a920d25ba39fc6808f7d1f12014c84a93bd0ca20a441a5c7f30f821474b5e4315888e122444b88311036512401a88350ef2012c066908d106620446dc86df080648341a58315069a120c34193150b0a58f46748e7500a6425432882910fe60c8428c9672869b4a947af434b9eb63df4b1e8483283d0c569528f6086130f3484842eda41a086200dc01b04325074176821905723da401a8489088e100c66d8cdf1be6014418480931ce201cc5fa8781049e016418a8f452e0a33dc8fe8379044206dc7728f9929650c567b48cdf19b6086415c83091ce200d42448447147a534a184c2191ed204447a2868109323ba46dc42ed803608647b4941d05d90c1601a908d103652ac7ff960e85db337c66d82b9006a111c44b8831211a4834738942303b74ef46dc8211088e54fca77835103b50806184814a81634b7410c401b803608046fb8f3919d233b410c8f690912111ca4280e5106220d48468779244250ac73a81111ec1006e100821905723da424484470036027c0598dcb00a6511c37780b10629006e100801b05da08647b48c651dce50ac70142ed84320ae47b48625060506560ca85631f19006e10082191ed200d4223807519c237cc07580b31e8604443418f4515e616dc2e2960f00360b6c40e8f3f0f02204402c853d08290806176848104320ae47b4830504e200948649681011a3b9402a82011cea028418ac035088e100c44b8db92a7e53bc419820b06a20034117857b0ed21f22100c219060a08e41008f68860b08647b48f390572122422388971b72511ca9f8831106a082c40d8779289253a417ec351019a08bc17e87c685db3da410c8305088e122444b88311036512484682ed006a100c11c82011eb63d7ca158f61013e181cb4f8e7500a6508c9de87ef0522033c0a5851906131ebc42484d88403111c2448200860b086431282b91ed23d74181c489088e58f4a2382591b7254fc2ba86bf106a082c3bc940506a253a216ad34704f2130a10ccf690912111c10c83031ea60c146fa834706060c146fa82d51ed23cdcb7085211e910c1610c830305aa3da418483051ea60c3e24484472be90c261818f6905aa0c24182d3931e910c0e7b495df1ed20c0c16a8219060a0c3c2908df28607111c181430f9ed20b5410c9393060b0c3caef8304861f111c1818df7112e00c44188dcb211a46bc3074305860a492479c4305861e193c24484472c7a0964a9f858510620884846916b06090c3e1a5830f006a111c18a430f8912111cb1e953f0b0a08848b5830e8697111c7b080310c1e3a0210cc2191ea10c0628685f10a1d086610c95df1ed1086616a8f6906023cdc10c92271e91086610c96e11be908666738f37004a09fc10c96811e923b941a4c055014200d424484470806225ca9f963d1066))) (q (ReplayFast.packedGroup 6 0xc14244840306910f8e01d84890806186413691aa86df423440d909528ca0a142bc85bf10ee18421a4c49f284620cc418828505121e8c204881b24b2182c30494650b7e21d43fc836e85c34f2c2dc427f87c61d0c2a9420d884e12a4106830904fe0d241708371a8f23f02170c2e105722acc1878e8d1f8a348c159434984fe14142c942e18c4a00c4170860f094a3a32170c6250062193ca3c844a85b74ef484a9465299a0f0c10880cf0296503c3d7427f86e20c2413f95bb20b909fe184841104fe00c47f9859105c109fe1b8830921a2022c13f8eff1cd20b6c9e18f2c84ff09fc012834886e30c242f685e306e24834734437186e23bca2f6c3090bc63bfcaef8ef288ef11dc85545e385ce015401a8403069e09622e8c3f90f41172e21384a88b73109c25496ef0b7111de23b87768b7316e41748e970b8b577c74345b982ce0c242dc85c516563e3a2e2c1670f1634e469a834b29a516e67d180530912065424f45b5a856406a2d4d1a51e1d154e2b185528b3b21ec7fe45998ac2486a2c9c4470c1d164622394d3106242348d78ead05d23b2a170cdb92a7e08a4170458f888638b22c0d6c708110836244820c8aef00c480c456f8a0a38aa2a9c7210ec50b8622384892a7e082c170454f89320eea2a6cf65076d148e29485228a8716142a0c61904d649aa291c137052d1436221864f0c1d14260188ed0813b184c33e809d0932520a282c2db0c0e122422194d3107222441ee94792c36076a27fd3931fb113de3a98ad689e74e4c81144ef9066204426ec737050204fc65644db8ad23f320eac72103aa4d62262c25d06f254ea205c40b0941130e79581330132435225ec02708fa114c9428dad0c4629220b6c09902d912d66978aee823b04741dd44a98fc2006a0edc03b29a620c4a11908d03b5129e831809f1d9512960188ecb22c63a72247cb4d1c6511de4088473882e11c62c2846b8906186485944658b8a4d52225cfc51f2a0b6c746443182862d62217c2b1048d10b641f8f0a885315a480e440f9c56114c2238aa4881b0dac1bc92591bcd102e2b49066881301549eb42e785ce54fa1ffc60d0fe50fd61bd824a87e3158cb2142018076014c244840329a60c54a11883310620a4405b908d103614649de842f019e08021f7d6071ef50fae1dc852e87cf474c1dd4005800a32421f0c0051e050f5e0028cba81b3001406c43cd800a2f2a06ec00501b90f260028d268783001485a43bf800a129a1dec0052a2d0eee002918a87730014a1f43b7800a42da1dac00508ed008e0028022874b181c0288257283645a43bf87812c2e5afa1cac375055a09221b6c7f111062d321aad25b1dc90d36b038f80868f09f4a7f43159fce534a184d46904b10c16146942285b746bc9f3825884331304200919310221fcc2a492650c0a4f320f6cb4d1ec5047615882c88223001401290e3239206f4875807d00ee349c0118717096a167204ec0050c26120c85a867d09320b6c94985c52e62007eb8491808037027400d82191ed21224223801f022204741a381ec85db114c90b41ed8c9e0ae42238c5718a60b5c6e5411d9ed2086400d809d0222126408e802b84ae00aa08ecf690432006c04e801f022212640f68075023a001423c8c591aea543a08ec499088e37f408e887b1c09047608e883083db122422383470912111c0f6402b862a00aa0f6d5f51bed047640d834c8223007c04e801b1ed2111c088811d012607b41828053006a111c20184cd2a1e114c1768a9d0b0a534c771953f29de20cc0e3955e860b0bb42238edf29a6315c629834b1bf90bb62448447068e380a0f6ce811dbe372a08ec01f013a006c10c8f690912111c1a38df882233da400d809d0432111c08883951dbe51e46fb4111813a08640888df901d63d8200fc219003e047413a9707296d047610c801f0d02027400d8f6905da047413a8f2b22863b9402a928f2e0a06dc1c393d504420284b1d4195806a100c41881b910620d5440d86df2c1d04762448447023a57d473a411d8c9e111c1878f5b19da33a41aa887b1ec502c63738dba803f027400d82191ed200d424484470806007c29882ed023a02c4b4d94d3227e3b8ca9f8db9106620c441a81cb044608ac36f908d10361de4a24804b019a06540299423277a02dc0dc8767052212a407d86fd0a4506569c98e74823b111c12780b128f2534ca5b802703da39d200fc09d003608647b480350912111c20182ed023a02c4a69913f1dc654fc6dc8833106220d435c8589044608ac36f881b0ef2512402580cd003e014ca1180b703720a44254909c803f100c00f411d806a122422384030162181ca69953f1b7220cc4188835044608ac0ea81c70dbe44c4846881b0ef218b4a24804b019a007c0299423277a02dc00681b9052212a407d86fd0696148a00fc01f1cf502c615c84471a0e342c16b8e80813b02c4182801b04323da42448447032a380404e8f890612024c73f80b31ebe047402d91392d761dfc2b080e11036512422984cd25bd0476700824f2e0a33dc1bc82211dca04749c14309813a3e2470080350912111c1848f5f06da016c89c877f0f0615841cbc81b0ef25124025845324110db600284790932380412797050b96462c1bc81430a2e50647724309813a3e2424c8e0106120d36b0783158b6e576a184c81d097a) (q (ReplayFast.packedGroup 6 0x54222dcc4892cae095c80f4397806a15c4244950f099a114c2d38597002a474c91a811500b21dfc1cb87828b230bbcb2140f38b2203cc2dc4591abbe03cc2c845fb841a394217dc0311bb503ce24480f318aa0bea17bc12300350a5608a824f20dd03ce14a85b9052a03cc30485fb05ee3fd2304c2950bf6182417b8f948c130a542fd86090c223fe431c84472a6e534a31cc45308f6168c210801326d6353c6a59323088e083424488992cae2424313c24f2a150bde223848905ee44da308c4471dbd17ee213860b0c120a542fd460fab823fe2304c2951fad03be5a6902281db03bc07688568b33406cb109028852b16646ae82951f4516765a68fa8852b16642ce8489088e00d444c9353052a5714177459d884e167430545bf824e590a2cec59d041a122422388992cae04a41778b4f1169167613f889902523a32207d50f0ae2169c2cb859c81e716fc0798fd71aba3e8a079c5bf01e6103c30484270bf6182eb0f801a8bf7353c2fd460988a611e4266841f001e570410685c50c12026c8ab8d5d1d2118260bc85fb88a617b6266950f0b2e169c2b880150b3b474c09e9198881f16fc07985ed081e05e42298ff90c2619f49b5847b0b46499c210801308ca3a7c6a8849907724af2207c0f30b7e17b42ce8d5d081e158c7e6459d82f235742298fc31a463a34309867d26d611ec2d19267093216722f6c5c5091217b47ca8257088e595a2f6cf972836095c3c0883305be3ff22f1d43d2579171624484470a190f9e24c83e68b7f16642dc459d877210842ce92bc8b730834710459d802611922ccd5df0b2308347084581841a38b2079c0f30b0209fc2c884471f1e34e469a864f05ad164601d8427088e4d4c00d95c505de53ca2c0c20d01e6193c21384a90b02381c6308c63088e0b5a2c0c20d0b02577c7044581ab8257141068e512bbe08346f18447016d15ee128855f8ac63b5a27fc51d292a02841b58d1c881f1224a9542f988f6168c93393250839096695e936a81e709640798115113103ce12c844701e6083403680950c9e122421382f904fe3fcc7ea81bb049e15ea17cc447091209fc17c92a3088e00ec0298489080620cc4188835032a1e0484681b90ef2343c2af42dba546111c01d80530912100c44b8db92cae20c441a81950dbe42340dc922284ff111c244953f112e595c41882bb28ed0966079820d00da025412c8e4b0cfa103a12cc4270952059c22380530c9e083444b81951c26382433e869e81e713fc08a8899088e014c327820d084e12a40b382db084e12a40b3864f04fe03cc12c457b80b6296489c87810b32006a27fc20d00da025427f457787e23ff228fd2bd083913fe21384ff02ce12a227fc4470912109c00d851f0aee143427f84471f2a343c6868eeb17de51122bbc44700a6193c106827f05b70b6c703427f888e00ec327820d0912100c44b95df284636e441988391062378c7078c5f18b60a241428409105a4234304860b277a16fc0a4887d10f21fd4460827f1c2d147e079851e89ff095c27f941a8a3f193c12c42db85b6387a12cc447112e0964418450d84aa595a27fd1390f021662277d707273113662bb8eca841b111c10643e38ac63b52170c12d0122435216dc1950b390966846881b05b508368cd820c841f4d1423580130b0a325c20b82832249083621384a9041e4854106420f841e3c043f0820d0902109c00d813b22aa08349c982e104b218941078146861f465474242e185c200ec050825900aa083c244840307c60c3c69c8d351fb6127ca9f81db1066072e00681c703963b8a187c3e3041a109c00d813b04b2083c2408505061e46547cd43e3841e14347eb42598fc2109c00d820d04b2435c208820f09fe482c86b96ea86df0d3ca694259884e006c106813b090245541078ff9041e09647eb42e1a7260832107c427095208349c9820f041a04ec24082e1232a00d431282b906de00c41f183050c1d0b8610780b7abbe02da107c44b041a04ec2409195041e577c7e4420f841a57dc10785c504b308342778258841f0834136813b268a004c30c8b5e841b109c10684a8816f00d405080550912100c05b420d889608341709016816f225c4198831106a36e4006881b0ef2512402580e30af6083c02a95630f7a212c43e85bf016e147c26c42e1884e12a42c0927105c1160621384a9041a3c2c1708581041a16422d4c0912319164608f80a10a3a100c01a825f241a16442d48eaf062a3ab22d4c4030a3a028408f94a50272004ca0684690f4a092c141836b212a422492c4591853e187c3d2458185c2109c2548579812233f2170c2e1041a109c2548579043e1604050811f2bc2147424484031fb20c547ed803523f6187c93d8e968b03578477c45798af257842c88e63007616022c8c08b231916061829423050616a22bcc489080652743d185808aa704e49cf44a58aca006a170c20d084e12a41708fd7089704e4a2b434982724d12170c427095208341a482e106de13d41f1d5df1cbd0b861a484270952083417083e32bbe13d474743e3823e028428e84032bbe3e947438035062a3e9c30f82b104d21e921a4c42709520d24244849f1062206c846803b060a059c16d436fabbe3bb21a4c3e306920dbc3bb844a86df0d2401d83050912100c3d1840924b21c141b78775089759947e443498076) (ReplayFast.packedGroup 6 0x20c441a908d103606e43bc88292441076e2238489293e02dc02c8397005608340ed8ead167a47a417741db80e6076c0154231850632d20edc5a50a8103fe1fc81bd053a582c6cf823122be08dc23792c881cb080c2ff4073816e00ac0e280e5088e03fc0398d5b1abe09cc80c85c5093a076c2da427384e6039407f8073016e09fc7ea407385d202dc0368c83088e00ac0e28d491a8e5b3c6b4807285d309fc05b40e580560c1407280ff1d520ffc07280ff1d520c14015809f0b6903feb2580b681cb0c1415c8ab3016e110c07f82e901ca0df46418db305ee0e9415994d320c50e9662a80b686fb0c1422180b701664afc01540e5816e00ac0e280e500b10c1605b830506fa127409480b7060a0df424e8489074912762e28fd4874b17142bb437d860a189405b8489088600c428692eb1d390c16182837d016e00ac42a83a50b5e40621d2c129016d0df618282e906fa13621cbd6e1016d0df601580b7069716bc1774305913202da17bc42705ed0bee09182e785de47a400d42e384fa49aa05bc7e1016d08063a2867a816f02dc015942b040102de100864f016e164c1828580816f0c1410682e70c4a02dc1718dce816f111c24482e7112e20c440d944909ae20d43bc883310220c1417d8427003608342b8834b1ba20254a889613016e12e405c80e1072d0d2e173862500620804223830505f6109c00d820d016e205c6f342e7841a00ac100830505ce0bec23f85a5061309f4960430586fa0bee17d8447007608040159423050632fa181c2832a5d0bf621084692a5d0bee100802b041a0c7c22382fb18a2313c6eb83091ba22dfc45592bc85f70804b45802a85cf0bec717420184020834729420185ce109c00d8305074a0804223830329a620d43bc88311066204415c802b041a148417e85051c590bf640d8489289236e42dd802b038a08346e895112c260bf4a9f4303841a00aca0e8e2f057207141814201884e006c1738305074a129c106849d0b1e08042b78dd68403534c4198811041a08041a544a7841a392c24e82e91c5d1276a0e802a87ff08e46cf430585ce109c182801a872f3724180813114990c16223830486974a946e84305841a0d2c01581c51b721b7c1828c6103b6373a182c20d069600d41828dd8869700c41068e2d06960df6290802a8697111c1a54373825e0df4087434b805608342fd84031c920c548f48dee84e700ac13983219a5a0bb61c691c885cf00ac31281c505ce00ac331858085b7186415ac26b2a3508ae2cd841c83ab0f6c88141cb8a3a50620e3c3d9056906565a78eec8297512c75440f389760ffa015c20d01e600ac70840f3832a0dcc07940fb8ac63952079c0fb032a03cc15c8053006a111c2018db9112e1b7c41881b905ad03ee01580f3041a071c0ca8053006a111c213802b0952059c10684890806394463d8c7f199e534ca119541106620c4148828f0456423440d93bd2892033c19087b1029603ec0e54195884e00ac25480f3041a065416d81d502ee111ca3c85fa832b00ac079820d032a071e96e8e2c832b00ac1068e51088e03cc15c8427005612a4559820d032a071c16d808f154a114c63382b31c61075615c8ab303a90b6e1068dd883ab32041598e52838f08343408e52832b00ac0ca844729a620cc898953f041a392472a81d50fe10656079802b084e12a401a844729a620d43bc804b01c21224418881b2892135c1068195011e00d422394d3106a1de402580e12dc506566e8857105d905de34180f584c21902072c44309121dfc3c1881b0ef2204ca8390a92c26105420b820b06a215d435f9404805700acb2a8427003603cc0158443074a02ca015d61f005603940ca80f305722acc213801b01ea071c24480f30572111c1a5817705b50d2e01d805108061dfc3c0881b0372541c36f807285b7111cb4e41c7888e3f0410082da832b03cc213801b005606520bbc24f289605da0cac3a51d1d05de691814f1f8503d6223839681cb00ac7d140af84ee5182015c0f3015e00ac2f68489088e31dc072825701ea4b7482e4107aa9a41b2057c02b0bda03cc244844718ee039405780f5893e111c01d80510912100c4188195103606e4414834a815f095c2138c770036111c028848920321a0c1fc80af203655cc81893d51e1206dc1109383296603d4b1d40af888e00ec02884032a7e534c0e3889929de20c40578766805703cc0bb85ed020e00ac21392a300360e96047860880574b7415c8ab3084e0e9424c802b1b660acc30543a5888e1224b2b953f04ae0884253808f2a11041e08392dd074a1274a0d94452ae639aa24ec44709121e0441983e309390e96a25844709121e04419849d0ac63b641d28eda820f00d422382b91566122465185b91d9a1a04aeb8ecb029e093c02d91330efe088440d95c9020d16e665182b915663b7c76591cd029d10a6b5382b282ef17b407984890b72059c2148447006a4a8c754809f20362bcc2db9507103a208440f87810efa20d402c804b02ee1272214c489088e4a8c80c8257085244e22dcc5ed01e6109c00d85b92baa093c2238683091218e4320c08f28c518e67548eb10ac644da2f6c5ed0c7118ee2a6938e8c73109c30545ed888e17b4079868301ca093cb1745ed81e616e422985ec8b73111c2dc45ed85722acc2f64611a3a62b0a304d53f0442)))) (q (q (ReplayFast.packedGroup 6 0x158c2468ed48077111c01d8fb8888f00ec006902d0076111c638867d092a184c2e4910529064ecc228801926d24a2c37b84df0bf20d2488a4447a64200ec9018095088e09447f5447780324eca223c67d04d629ea1fad1f900b90ef659b875f16610ba65d48753175507e6020942f25fe026a01dc00d007607e471c403b801a00ec0fc82e92b824012174c67d08fe184c2248de483f300ec24a86130cfa17248c09105077900ee01d800d03f23eb41748e8d24a257ac1418fa11ad61124a5142e9807607e400693211f5907e601d8e1103f200ec23b41f9807657bcaf58fa280770fd40fc803b05d200bc03695eb202e112435593091fe10ba601d81f92bca3b220fcc3f5088e00ec17492512bd60a0c24e844903f235ac68b932c893b3aaca9c8d6a83f312740fc8e9e893b3a7cb65802d276501ce23d80730a5a147a1fac3f5088f4c8401d43f580760ba46ec802f2bd649441418e2d295611243c787792d96388217bc013083d0ba6901803a81fb4ecc021936920e21bdc681403b8076003481a403b888e57bc07e844700761264006861305d2158c7fe93390f0a42ec33e900b2636145c09482f685d3126400686130cfa3f8499c878521760ba4220900505f34c6c28b82f885d3538c99c403b8c4a05e4309867f05d2112401d801b0aca4ffc09387850f024cbc85d883304c20fd2174c613093219fc3128179001a00ec00d8565024e401498d92670a2e2bc207ec00d01fa38e481a93390f0220cc3c18779001a0ba4224966510f63af2174c00d1d6e4ce43c290bb0efe42343128179091a15ec927921f02860a0c33e80b1201619f4309926726d61c6c1748f1709720bbc6a640fd801a127407e8fdf25ba1aac80140fd801a127425386ab01f9129e006849d094e3f8400686130cfe3c5ca2281210a3a1e1485d82f7a00a0bdc93344a7801a129cab98fdf01fb03f497544a984ee09ca253c00d1fc2003496e9004893b374c70d8e3725ba389c017848d00a611242008e3f0ac60d3ca6a4477801a3eba232cc9f0105111e0068e3888871594764442f9af6430466343f58b0a4ed2139c4c104e64cfa1d2d26510b6467a1cbc4c1160d0dfe006902c86fb5114b69878486a71cdc621434984d60fd21a1c2830cf50c263ab8b88860b14b49be423787024452006c237001a19fc3098353005659142bc900f005641249d78f7284e7563c2a54237846e0034ab98273001a09dc0dd802b060909ce184800d0c2619fcb22834304fe1dfc846802b04e63dca1a1c02b1ee24d8478f4309801a0fe413b867f053e5c149ea90fb146219cc2ed9134860b0c1433f82612c7e5c12182cac51d4d0ba62d1847b26d6114c21080110026119436792bd0e1a594a01dc49929060aca006c03b00190ad630982b1269500ee01d867d00560ad472142e78502566a15ac26d2c5d083e2368bd10ced00ee015803b0c2619f41078fd3088a003423f8de4841f5704006403b80764bbc006802b2b82403a0fcd6e70eed00ee01d800d088a11fc309867d1bc900ee006802b08fe570417383091f3d0036015904900563fac0fc800d041e512c3bf908d212a0a0c01d80510c2600ac20182b505d2094427f8f0704d606ea174c03b00a2184c20190e31f3e3bc40dd824f09fd0ad60fc800d28961dfc84690950506184c15a41f980563fac006944b0f0a42ec094867d0c2600ac10782e903f23a9c73392670a3a0bde38d82f683f30034a25878521761dfc84581290cfa184c0158499060a07e2174c20f00563b0433e82e902a221b4459838106fe41fa174c499001a512c3c290bb0f061de433e861300560ba41a18f59006a559a1a1c129060b499c98d871b0a2e0bde9d5854885d300ac80786631f710b9e2d285a31f3d083e97b800c83f322f4783400d801a00ac824400d801a08dc0fc802b04da06ec80741f98c9e00ac0fc8d431a7e1f520fcd3c30cfa07e409c8445041d07e6174834883030f942b3818081af04bc14b400d8cfa00ac0068fe91c824f0c7db93cb201a111423b400d80560b9c06b830503f20d0c015840305ee4f2c7838fd3006a01540508229001a1ddc02480e72dde3d62006c613001a06dc136842e83f300ac0fc8e9b05d23a2a0fcd6ef03f10d2601593af1e790c1606b82e70cfa184c0158dd518e638746388e0d09320ba4714847b24ce4c6c1dc936b2df24af206bc2e70056035c18291751d363a2c9e582e91d4d0c1601583051cf24ebc1a1d3cb1d4d0c16241867d0c2600ac24c83c1290614ac29681f92796355c88a846a85ef00ac9e58f9e83f300ac9d78f4d05d23cf206bc02b1baa07e406b42e9888a346206bc02b006a383470e82291bf6049407380490ef61edc06b8e4685cf00ac9e18e4284ff51149ff8ee484e700ac9ce8f20846f00ac721420d8692026497241db87ca159c601412b8d461a4c26a40b7a1f64722039c5ad0769012e00b810a8057012c1a1802a80971224223804b041a01ca025c0b703b6171401a844700560714244877f0f061e0440d877910665124a83804d0096534c1a8820b019a08bc3e3887321ce1a32039c447091250942e5802b016e0e5c0ed805900b6111c01a804d044208dc127807307f2367c64e812b05dd08de2e28035088e109c74b935305cd076e223848903b6574c106c49f016e016c01a844700a200ac0e284890806) (q (ReplayFast.packedGroup 6 0x3dec133c48b2a55058639b862902c21b8c19583370dca0ff486c42278e1e1d1c38883b482eb51540ba416188fe0b9c39b813f050211bc0b083bf0c8904160468ac08077048c07c4003997a000c5a780030076403c8248f212b9e412400696ef1c86048407a8feb0c3209ac1ca874d020a089c7dc825100ba2f4c3c28751215d089eb778e4323920dac72e9444820b5bbc72180f51fd604147dc825128d90416b778e43024247241b587a88077000c00696ef007639247168e532dde37bc2b18b4d2c7220ca01dc003001a04141138267091600ec1be85630caa3f021bec6952c863bd40908fc0807700ac312817906fa029401d437d89161642133c00d20be3ccc2b1837c844f549c8a8952b202d04160018105091603d47f885ad1e020484b2141058006003407a8ffa815f023c953827707f500e622495f280070f3c0069053015e3fac760900f0006390c65e9049258e19443c64003879e364c1338fb9001a414c0578feb1d820a346c88d951b2e0944b02805b044e1e1c3bf8cbd0c7609ac3ee908d211641247908bb5058a42b4ae781212b5e0f7c001803917a604143fd8702879f32f41e786531d923aac2248471088d194e32c800d015e099c3298cf10916405c66896208cb300340578267079e194c2d68fd71f2e3a7c245802b09423f8441a845108924ac41368bc68ca740847fd8fcb20be3b4c2b1848d094220d43bc84492cc919464088ab508d515ee22492a4879f32f413380af001a19442bd848b0ca60f3c74f8dd91d92158c34a43cf8c4a05e41e786591c9232042b18b4d1066464c31d96d11bdd1966245865584a25d1a1e7c48b0c4a05e42d68d511fe2388476b824f2c8604841e78f008ca7122c31281791c223f0469485632c86048431d8ef48af73fec7e58e5320be15ec769465184ce02bc00691512a4e128441987811fae38b499c8fa28c7709ac1e740af8af202ba1abc2610c7502be057847f0e6e04f413b96692531052e96795af2df502be1fc814b1c860d5c059800d05722acc0a5827720a65a146cb8ec12092124c017861922760f3c3a68f21288a04849f1877f26ba42340a1921f0506194c8af80af05e22e2400e9071032e182a326c60b20e10f3e0978305860a0a5a1abd00f0297052c133827706ae0f3c355802b0892534c41a8dd91c724ac42288bc6879f1aac70784492a450d5e00686ab1ca5052e716800d22a2549c25088330f0220c48469643029609dc08a8d6b050632d418e432186ae0c843b08759188d0c861ab8c130eaa303a133c321001a0d1c8e490e3079e5c0413391c90b4a54b2321c451076216022f6c4df086d043e097810e86430c841a343f1a56e11541f845cb88aa5974b81945086132e141848b6889c329ac54a82bf1505129eb948b84859f438c1679700801b129c00640a981524fdc270403b8c7240b2006c03b001a172c2f64613a5c24bea1a2c46d2b61083e23a820e817b0d1405e411199a6044215ac0550569037600880dc8c17010c95a41718dd205c22fdc4491935122624491288693188c1a4451f88fe1cc2269d20f1491029613180a4831f1acc0c742e38d6a1bb215ac401242105a62288168800b472c00241fb889e134a05bc053105d003601d86630019007e894902c801b19f401d85a5001a17ec30982e327860ad404a801f03f602dc28f42ed85de182a0fdd033207638fcaf7900a803f19f401d83470b4a09f4965801f0bca07ea00fc67d0c26007a0fdc67d0076169413e834705da07ea320d0fb079e19ca31cc5632069138627080de8c1738dc08f8de889671b9438886ad096212b428840dd89660372304c5730b6a2a7a06ec0dd09c917ee2f6867d092a184c2e4801e8bdb19f41a3803a8b6b16d41f791bd1ee517667558f5d028a3c2a2b7cc390ade30ea2e7cc03179e0b045d245cb871247222e2c495033216ee65c85808b732ebc3a8875b176116d60dd905487df15a41f745ad9fe2158c7f5459fad263d422c9cad315ae1d3c56a458f987a30ec3a98c028b034da484f833e8adf1d3c61e451f952a2b4c3ab8ad68a172b54569875d15291416056802289ff2dbc5b6874f16d50d360a9834c89d32da459982bf168d040e54d810315322a5a26bcbaf2e322e9a26ac3d9012d129e97e803a893b2e04b9a972b171511ce5ea8c07187e1d4c60243b18dd259221bfcbf317320afc5ed4357987a30e43ab8c02869b33e49b4924a856b50ac01d41bb95b60d3201dc4d700760dfa04ec3b1075e0d5c87b403b894e003415a803b037612743128179013a3a2433e84d51f3a112469e8472894f003415a81bb0076127425384d5837600ec3128179013a5baa253c49d0c4a05e404e84d4893b18940bc809d2682563400d8fcf094e3c5c5468eb6856b00ec3128179037612743098495050252dc1738b130e6e003c00982b50132325c333843b087e13a4659449d89064c3c24a86130cfe09e45e094830e62173cad841bb801a06ec26b8fae87831ccc35641bb801a135c81a84d700760a0400681bb093a135414084830b3e1cb496085950b4219f431281790c2612641e096ef290656c418c852f0ae6175c2ec84b1095a142a24ec579093a006a26cc0e71ef5135e01d8483261e1254309867d0b9256c226aceb71fc22e5480244a79d6e3c5c9f49004893b1e7c80242e985d22e6a223d4072c7a) (ReplayFast.packedGroup 6 0x1ccc902864a8d3f51649df43818702594a31cc6390d3e00ac8bb469f805654ac34a8fac8d1f2dec1d9468d805638da343c46d000912a612b84a88cff1234afa467d8abe3ff233bd69d2cae19be2458ea28cd3513498c4661805640fa07bc13101ee1eecb1b92f5099e4caa31cc02b20763eb431c86948cb300aca73900a8cab00ac81a403784aa016c3c380370efd194e24594e68ca31cb432446298c3209ac9a745fb8ac641722e5c2571dae3a7a2e1c48d1bb116b6b4387868ad700ac7f04545805640f2282c02b200913ce0158e3889b35404932445f82521c8492f95330f0a117c92244a98b1a0f7a238cb87033e30ea223c02b1d690ad630382b487ef0fdc1f9833e884f12346574409ac0a3b52167c2cf270d0fee373843c87bf1ecc02d43d9893201042e491bb087e19cc1ec9682806f1f74448908d006d0f5e9708d54879f0afc60143c5a58e4f9ca8e410182023e9a1a2cc4d08922f7a0edc40103b64b1a191d1a5055e1712173c04129b606f48f4850485c70dac92e41098212008a121c3a71499037600e80dc84234af48a041cfad563132010c0211ff9019622885c91a0617e411085850bf5008683590550422019401081cf027612048ce824320460c8c1718273284e0b9a171c44905c50c8e2288571005614c40b3864f1daa17249d9802d04e6308461494230ad60a1443188770b850b9e8ca8cf11f950b8ea138481027609ee8ca8e8e848700ac1738344839f41540158211039e025413d8e390912401412a9746839f073c108c06527260194298802102ce084404a85710a42543c2668ac115620b8c56985ef1f9a08a45354211a0aa008403284790ae2543c2668453002a165c2d3841f074a125c25b813d1b820f5a032d06b04860844032905506463b548118cf120d90efe2579144868b3adc8028cf1207d0c8e17393b3005a3b54139925528450b9e0158eb7200a00bcb4293c9284655dc7d74243839e0846032844b0041066626481dd089e172424a8aab033232e42758d03047e0c8c8dc8a4306890196835905504220194121809504f7114455282738892408a121c065039f00c48114065842241540108e5500ca113c0e7906d04863b520e7c44f0b922aac0e785ab16fe13ac2fc41cf8c3e494c14192d31f99019672a911f089e35f42e6906d0b6e4b84020849704aa01940148b7f06164d440e78221047645248dd828305861f6477d4065891618848308fcd04aa181c99c87870efe45a444388910a7e019477d828325a224a2121cae104420a3412a88890b0a17f42db8efb236a22320f4ce2d00623762010cffd004209ec121809903d108461d290548043008482a824304f60efc04c821105ce32c2108c451154a09cc2b285731581008682a824304f60efc835844f20f616146d680992196093c1088cfb1cfa00841e28f8484230264865824f21aa113c83d85851b5a11f40ee8427078a084453582291d1e3f2c69280208423093c2c285ef2de60e842ed8ad32e022a1c5678a832772084444f88730b860a3422194a8878b113c2e484952ba206ec56043bf803600ac81a8eb72182466c78b427b848600c427980310486415403a83bf203e405c6b38f5d005640141e28fa3004a09ec22890e929b6173427181bd2af10f1601590050aca094caf290212a4e181ca8e8833233609a4785897708110efe82a824308fa0e9424b8041089e077421d907b0bb606ec2b98fcd04522e921d2c02b20810df612994a884873ff482a87251caa3e1c1218ed5091a580c830837d2e8e408a1bec02b208258547e693390452039c017959c8487415401590411f0e371472a872500ea00c424b804120462034836848b2c0641840fd809b287250bc1218a7a85cf11247ae42738892405a105d1bf287100de12a8607051a124c4448ae1215a45748d793bb2b26196c105951f006e0f143f640c5818a4e342a441db8f2a02da0b0c6150c2e0962099c6e70dc617e2046c1fb2b7e125ca004003800602340ba81db201e3dcc7f583e502c23dcc2da85732092300c140812516fa04cc1cf95cf0c8a16141d241db811a000c0ba816104e605d40468003001a15cc8cd82e70ad2120c14089ff0916076c1f28c030c3219241cf838928fa4d120edcf011fae3fc408f81da85cf0f7c810427382ea0234001816106f9076e28e854482eb32f40ba8e4300063dcc0468feb07ca403c2da85732092300c0938b7d073609ca0baccbd000602342b98175001a0b9c24583cf019220cc3c0881103b6452c1fd41db8ad203e45be8e211c92076c932839b073e5052173c5692042394c82f81270b96590a0bac003011a00346ff8f851ea2122c0ba8cbd0b6909e624993a2811b32f4001800d0b6a15cc173837d011a403c82483bf2b9e3c8408d919f271a49d2046c279088e04cc9a18b7d011a049476484d90ddd111e80b83bf824a04cc5be427984f2120c1df879f1e524fa40828ec887bf1e7c82f43bfaa4e408480b8f0b1552015428e8a011b0e20cc064437d800615cc2da8f731eba006c224845118410b9e00185b505ce0efc807904906fa390a139c12727fe42f413943bf801a000c2da82e7077e122c1e783df0f3e39221fdc1251c910f7e00185b505ce003401d83be879f38b4b3a9016877f4084729905f06fb049c9ff8785217612a2173c0030b6a00346ff8f851ee6))) (q (ReplayFast.packedGroup 6 0x56624592dd1ca24b74768802f04ba08d479881212c86158c0ac4235825e32d41418b112895056696e906a8017002c90682670016027c5598159190208d2133c00b02b2483471c4235853a114c04783f904ba4b9c17a823d046a17842f5914915ba02d4a9292bd0e2a134a0d5c3f9011e05440d582a127ee597c00b837683db4b74728415981d2015c019801b011e00ac298829d04ba465c176833f2081028e14e825d01465a64a8d40e9a5ba1512005cab30016122c074801b2ade20cc8c9802b094a05646e984c3096a39920acc48b01d2006cab78831211a00ac01794ab050638e400d802b0a6209d4261842f097903a601580e924e2374a074c02f0056122c9388c6f04ba03a441988310f46423403894ab02860a0c0ac8de9036b49641b596a5049103a60159271169a38fa071d1bf09a5002e00581b481830c6c4b5400b8056002c0608257283a3a22060c02b06da3af2005d41d0056002c094833f1f69002e01580510c0e122c12b941b06da3b5c9ed91690f0e1dfc3c186b90b121c7c29a853b0a7e224484694750f360f7490f800b080a361442f828f0522030407180e90f7d06d60da81ed00364b740158eb91c762a347958f1883db00ac96e92711c7506d601582670ac64b748224161819206d416582d32aae07b40b08f85024e10320b0c161241a101a0b0cf8527fe1e1485d8565092e4b84559816120d10b4e165866082c31a0c229816105f10b2e06481b5223e03240da82d3156600ac153868101620b2c71c42d3819206d40f682d30036049c19f83a485a7447c01582d283db07b417843f1811e0a7412e9196815f1a0c05742f1a48619820f6cab3085106d606481b503da0bc472983f10252103619f906c880f4b7472b43f1a5ba41a2178c3f1001a00ac178903c87e350ac1f882f10056101c2af9040880f095c7d743f1836a0c4e559802b05d638e20f6c0c9036a00ac18981ed24063b4a189c3131bba04a419f8eda86270c4c178812900563af419fc5630e420fc2189c02b15660bac6e941d5a856382a0c2c02f106220d441d908d0ef21ee4a558049030a0a0c0ea42f195660bae24a844d19721a042e48a43220a03f20dad271036a2acc17890c11f0a4304175801a85e30bc4740802b1d761594073844d1b5a12e4182caef271a4d92178c2f10036299475b42f195660bae24a8027089e1a042e48cb901fa526c88242df9cda003473542d3801a40f20f6cebb001a3ae20dacab3233600ac0da8f1b198e0a7c12f84bc836b480c79940c983da032455982df241a466c0488579294a09d48c68139001e004ca06846308d2407c30383f9091600ac16982eb005e582c1238283053252aca118793211a110444888310cb654742db8561087606d46aa93f685a72934755802f2c16091c141829905a6508c51a8441008e1a749fb8a2885d7047c73142df8192483416f42e3892e0104271846485bf0b7c7ae427f8c0e1474245951d1f5620cc4188407080a464c92e854721da1c8c13f42df819207b48cd8eab005e122c216427f8e3e20020f6d021019207b413f42b3892a0a942288cb884ff408413f920300350a9634085c9092a4ecc07e8017054a1904882867308ea53da13fc0c9241a09fc860802b2ae6480c782427f8056480c752426f86261ab20f6c139252904b60969294819303247164159898a11d403040ef8056480c71340c981922acc07782b3091659d40ac82770d060b7c67781ed10661e0402c826f04fd0b7e3418277091600ac1fc82df005e0b8ca2282eb106220d484687791ad601c4141814305e2088402480e122760b6cade8f051986007432642eb969a35cc31d8f1085c700bc1fc868304ee122c015877f0f061e048468779106635ac0388b4d0506050c17882210092038489d95bd003a402c11e82350c1635cc19f42dfaa6e2d34758426f822a0c120acc15905be09bca2542df8916014430382df1dbe095ca0d91690efe1e0441984a10a7e14d4a3a825d12ee234448b82eb032e251402388f485bf54dc2ce42b381de00ac06482b31f3a3a94804800d200e095c2af900a856703bc06482b3001a4082159c2b324064092159d2031d5e3e9c12b855f205103be0648ab301de0acc2b280ef091616fa159c2b305be05dc00d42df80560b7c4198781288a582417142df969a1a0c0578f62856700ac0ac92431f3a401c12b836d2015056679c8f5f04ae0db47b140ef80562acc07793ff024e1dfc8458159001a4024b048727248e3c3c0a1926882b300ac81081592bca401a0accab301de4ffc3c088330056480c7ce825702b103be01582b3001a03ba159c2b31e723d7c12b941b0f0220cc16f8f62856700ac1eb82b30056023cac3426f8f0220cc5a6902682b30b7c80540efa012490c7b040c9a85603bc0ac8e3109161ac46e8802f04de0324719415981de50ac0ac86af2dba3aba0acc0ef0aca00aca1586af02b24022077c02b285603bc6fb8e311c4e122c9218dd1005e123c137c83310621e8c846840d214a0a0c12d40ef84de512c3c0883301dd0b8e78292431dc909be015942b04de3d8480481292896490c3bf8eaf211a12346b58283247e51fc8d0860505c63c3a358c0331c5e1a0c0018e328d5f122cb3a416984721a040b446aba39609ac30c82db06f2092c00e81c103860adcb198337064a0f545ac965308ce) (q (ReplayFast.packedGroup 6 0x7347ae40719566002c00e902100e21a0c0ba902280e33aac80b8e2d00e215c401580d708823e8c80288ab2cfa359c09e85712a9644446594071a03e071401785710916059c3038edf2836095c9ed8ed708821e1c3bf91690b0a2244846871b00e2050c3a086570b6e04f41fc8cb3035e06c43b585012cd60b942fc40d78916058201dc68302ea407200ec00b003a035c32a818503765704290801b0056543c2c2803b20863ecc8238257024615a444d84572c8500ee019803b208906ee266857108f2114c0dd841e830b1954ae08185003600ac71d80331c7906ee14e808f001e004c851846d08de48c45eb8554830b1954559808f08f20a742b884cd2a1e114c2cb85a7002a107c8e9800f002648d42aa90a30726576206bc01d0016035a0bec48b20d1035e06b81099566125c97081fb2872113ca6d80e996b6137c2d391be81af2acc07492e1092e010422794db20ba05f408484e301ae0b74916417d847a042634180c081d305f40c2965d02123f14a0d87811066490c074418582fa00cc0c281098052010414e8727248606f4084825a830b490c79f941b0f0220cc2da951c82fb39340198163a48637f20b0c3f92aa903a62058f7e803b002c00e865509e603a4015903f0a4200ac7d7810784ae59b4556401d80162acc00e8ab302c2058c2268b5b23fe03547698585155a095c74740d5889a47fc213817d01aa3f2c7c2941b0f0220cc083417d96b616149d08011089a47fc30393db04ae03547a0812319ae56b40a28ef481ab4e84007844d16b6133423c80d4814745cc66b829b0145058e55981611bb211349d0800f029e2d6c2c284cd096e004c23c8427005e394c303843503f6169c0b185550aba15842b88115094252a40498dff049e039c0c241638e361c3431681e524fe22020b0cec91c92109c0b085b509423b5cb21883104ae42346b58283168651fc7e04161889a058412b941d1f8105861fc805b1dae1e1c3bf8887211a35ac141905f1b6241849ad96ad0ea216143af825d016a2f0c38784d2829f1ba41fd40d5827a15c406a40d78b46113489a8cb9029d035600a8cc5246215f2039c55d1dba0ec48e9401d884e007496e8e5120ba11e422785910ac213349d08b5b002a12dc91481fb0e5e155200ec25d02c20074039905d22e6335cac483d5014703540b14073ab8a028a00ec37904ba109c29186192276092c00e801303864aac03985b52c86045414b8ca5067a0c62039c3790c32092c00c807301ae11b41d84161a5ba392c66b80112741049e26d8f4081930fbc0dd40c3a1164eb2057c45324521072005c00b0ad602bc0058fd6815f002c057911f092e4b842988ab3089e35f4a6d81270b3e030c064847d004e41ec6d692850bae175427383b90042089c2b740c3889e536c26f8d7d0b8e125c97096c12b7e030c04d84d126360c64171412789ea03267fe80c9169a3fea064c8330f02512c71040c388f6185c991822a815f002c0618e9f092a02bc013847d0a622acc0648099089e2aac6d68cb909ce13aca4d92850b3e48cc1dc8711043a3ff2064c02f092a0034057802708fa2acc0648699049e113c83d8dad1972526c2c284b924660b241418ffd29563c047fc85630f1a047caee40c9892a02bc23e8ab3089e2aac83d8cb909be169c9b940c38016030c06480af0132432c12785310b3e113c83d85851ff252a47fd40c9815e0264ae140c38016112c057c0af0186003471080c91d4239cc093833f1ff9032624680c8818702bc71080c3019359d47a840af815e388474f848d1e0204842bb40af815e388474f880d0032187c313867c815f02540578e211ff23a7c7fd812f01923e5c0be81dc8193181c2e5941b04ae1e248b4853f0a6a232405b40c3891a19ba057cab31c42354474f8427005e0cc4adf85a300224ddc094935d257a13440a1838080e7113403940a3825e0fe412e837902b20ea436887390c4619a2039c61906f2035c125846d038601ca031c14502dd002e064816100c64834064816100c6002c55981cb0066181c057844d1afa4b8424580c3028637fc094944b0efe028c1aa41cb956602bc96e82671ca102be2268d7d0b6e125c02092e1011e4a9cb2f942f064e0a0c05781cb1df6223444887811072023ca8e85610866045402c80fa8397023c88981432dca3cc40e58e50818716dc88991bb011e0a0c77d889110722d347c340c1889e56fc2d184eb0c05018e005848b0182018c93884c3018639f42b2956f1066464c898844d20f636b42c284b92be22bbc73740c3818615942268dad09725b0473580e70609030eb608e7e80c703040058ab324e2130c2278dad097211f40ee848b04ea00bc03190c12ade3354418927f0979018e13a90cb24e200bc0138ee519fe3d0425e806301420a0c16c82d12356508ca55897712ba1e3402381d30f32030a060c00b018207b455982a1046a3762150c48b0a6254ac2b181ba83db07b406092dd04cf122ca25878110662d34ab78f8a82b304bcb3d40c182b2002c0608dd9156608d672a802f089e122c1b68b4d049e20cc4189131211a57c48528585050632049bb80b5257a188c26940c1818208d4a0e8e8e846b095c1b68ed481830304a0e86531f99030630383f902ce122c12b941b0abe3b5c8b493db0f0e1e24391871f0a6a162444880b707ba36fc202825d0181) (ReplayFast.packedGroup 6 0x23c0328ff0811f019400584490822023c04295f2811f0194005800d2d6a00e2042c48d028d0196032920d00ca02fc0058449156603540068085005603ac4328fcf29aa20cc047802b082238fc3418174811f1e044088059082a105c08a84b90b0a54d2042c0eb0036104407a808f053a4afc1308619048e00640e1808508da15c439b847f0c9615542678abe81d7125c97081b081ab002c01580d5207a00ac0758e3881ab2acc005806501aa041c72881232bca41a407c906a820f00cc07580412766394a06ac1070a8a041c00d83ff0852112407580d4820f041c9218f82820f03ac22481090082041c6ff808f285e0a0c6479086820f041c7294109adca37fa083c2a722fe1a041ec40658016019408384110d06000c76a4107801602fc083806502c250ac213810882c312042248ed11d1e51e4769813f09dd019608380bf001601940b0821f268200bc24680530892100424f834f1e8101960058161020e097c00580bf020e2acc0b4801b1f06058c0328f8482d3120409d940c820f002c22480b31bb2002c083802b001611240b4816b1c7a31b463482d703a905ae0058ab300ca394a0b4ce5102c7181c245844929a620e444883dd10624234a3c802f117e1bbcb0d9423249e032c1a88291051e1fa2088d05f001a417205fc0bf241a044206cc04122260b8c2328439087e074406c411182c6044401592031d6d058e0b48111017e002c2248ab302c605ac03280d082d700ac5598091001a112409680650ba23c620b1c00b02d204440b18449240603420b1c00b017e0244017844902d6058a032c5c9092a1a042288065197217b437a884701f9058e048802b089204b40b192030ba23bba0b4c111001605a401592031d6905a60158ab302d105ae13886810472146c179416982d63f040b4903482d71234224800d2bea4172088c111001605ac07f8449254a204c41a887b1db505ae005962d0221058e224867e82233b2400580bf20be03bc0b1905d02220b547e0416388920d141b8416181ce1bba088c02f00a611242008360821308e40e740ef891a122c76640bf817e002c07795ef001a03ac82e40ef81de00ac05f800b0892480c71f85632d2103be05f92030d1902fe07780bf00162acc08495ef20ba0444341802b082205d481d411182ee1a0c24b802b03ea1c9c923826121fe0f4422885810dee536c194823d0c06137c11b815e821302fc0058e51020f1a0c20881751ca903be0058449016603bc0058e4d15ea00e2068c0d1003503be00584490166002c05f80ef01ff122c01c40ef9bae392c077802f091611249568b23214903be6eb802f00a6383c224840106dd02fe0058ab3017e03bc07f80eb005638f4637803300e2006a07fc0eb0d1a2bd42248401005638f46348c6d1ba6534c029963d288e20cc6678a332262366a077c00b01de03fc0758e5281ff03ac224848b0066511c260816281df002c0758af501de00e472640ef801603ac57a80390c0e1124a69883911220f74418908d106644c4b1e85870b16511c2008c751bae014c01788bf0dde28cc92794ab199e0d4431883c301960a3c37e96c2817f002c0758449017e03560158e3d28f2382a05fc00b017e03ac2248e53080251e40198e0f1be60c54b728de2817f002c0758af5089202fc6428c891bba0b5c70a40bf88921004a3c860729a6383c6e68c5b18be58f4a23883300a628cc89887f30a6e18c2046c11121a100760de88ab04c609bcac2400b801600747eb400b81de002c00e80d5223e15aa005c00b01aa007404680bf0056386c7f2848b23fe110424f883305f64e0205fc00b2c2a023600580d5003a03fc046802b017d023697080ff156602347fc40ff8056042470d8fe5020e3e42074c0e92871035e227849708f2108420f85a70996035a06ac0d501df4e4c00540d7889e32e40fd820a81ab007400580d514ba15aa06ac00b003a00ac06a8e991b9e58547518e8501ae570475040d780563a6412b8aad0b0a2d6a06ac00b003a183c0158fe11c422acc06a40bfab823f8a058c495101a113c5558a430b9216ac18f93790086139c27584ed257a17fc10181b30401002e00e800b1fe101c604780fe803b002c00e80710162141405f802b241a3ada05fcab3272600ac6bd802708fa097cb8286a900362a340b58f148163480c038c01d241a007400580710a0a4e4c223802b24e2006c5468f2b1e2901c600e800b00e2405c75590212336485424685d9249e423441894d31eba55341394071804e01c49d08ec880e33cac9388027274201c45468f2880e3009c9d08f7a807705149b693a2803b0074038803b2bca141201dcab300160074038911f0caa11e415386812a1e02c401d4071803a01c4901850480e301c400e800b156603bc175801b017e00ac00d914b0f0220cc244954d1d7902fe015800d207a123401580d7017e016a077c0ef053e15c426684790d02543c05885a7027a0e0a077c2eb0ca9035e12b942b1f5d01c600e831301dd00ee2cb85a707cd00760058ab3003a01c401d802b01ae0614804801b006605820c2d0210076061401583d7092e06c63418356830b00ec06b901f00663d720b0d0070d0605d480540d7805615c404783d707f204f406b403ba03605847ad8033007640620b0c02b2486400a06bc1b12d1a055c83892e680e3007403890211c5a))))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc2468449093e20c4846924f019600bca558289117e0894114961b01d634f4a8884170d7e395c97c80d481df0194061802f091a112424f8831211a52ac14188bf045203ac69e802b017203d407f80f92c5a03ba07fc57b1c6d03d62468449093e20c4846802f29560a0c45f822901d634f407a80f92c5a46947e040f9891a15ec07c40f585061124a9e84950af6383c30f91710b924a32077d1a51f5903562e48aa3159e17c40c78ad08187006c03282b9006200ac0618cf51d6e00c42248451154a1a149d985c9251600b40688e7d0ad23b52068c4490946501c54f88350b0a13c43bc93170bfd030e06880ef0276019400d82b90062035406140ef8892019400d80c301a20ae420881e90a1a0954a438c0922c103566cc848104f50346032801b057200c4764806500360ae4018802b0892034400f95f281a3006c05c844900ca034415c84950062112420084510b924ecc84c928b197217b401683e309465934a038831106a12ec25f85850ef2013411093490bfe078427886f513a6307c8db81b90d12160c77040d1857200c421395f28187006c0618064817302e403282b90036034467a803101aa03bc24094c700ca0ae400d803101aa36646788e8e81df3664224848b288e534c41a8779189a161467884c11cf65adc74640d5857200c46788ed081a31124245944709720ae40188cf101863664068813b0902533c28b85290802333c02a91951cbd0346224848b288e33c42608ec881870ae428440b98036019415c941700560ae4018844919e202e475c8dd304aa473a05cc4490572193c0c1404f9eca013a01cc26d007102961358038811f16bc35540398c320064022824b269a56f200dc01b007200ac006903e8037023c052801a811f00e404784f2814b112424580d4803700e403280a5017200ac224800d0036034481c401b891631342c290eb0892534c41a8779003600ac06194fd1f59030e3cf801a81730294b7780b9007200ac224800d1d7658a481c40b980ca00e405296ef005611242458cf1288e130475a40a58072023c0158449001a38f4b598e368073112400680390172029426e8813106a109c24f40bf8c325b2205cc0a5092e4b8401c862502f2153402740a5811e02940068e52814b00e424585431899013e24b92e108fe1864136864b26ee147a01cc08f00ca0ae40068039014a013c05c820d0026009405f8ecd01de042205fc24f0892003431280f5045222fc95286192336092c40780c305bd02e6224800d017e3932027c0a50072093c047806505721124006848b29a633c46269447106a1de407f8dd7041a004c0128e8d0452076402780b908a21864314824b165e0e2c5cb40f5889258a474940a58c4a029408880a501ea5bbc08340a58c4a05e42458c4d0b0a03cc05240f5811e03d2052c0ff011e392201cc08f00ca00340528039014a023c03282b9089200342458cf1189a161407f8dd70502120c1068619002600943258629116e3a342288b92807300e476680ef1c9a042600688bf045203e61a28fc48073003401c848d1da502feb148ddc814b023c00680a5017e04247268281001a1124a7880f8821302fc0528107801a1e7c7c240f988a22f1205fc0a5011e0034b7780bf1c9903d600680bfa8a200e2052c48b189a1614047862502f209ac05280f3089202fc03240f38c3209ac24b92e109060f24235864b26ee2ae438584b1078102fe15c809b0e790296b7780ff1c91023e032802b001a023c05f80f3014a3aec075c48d01d65d1a079c02b0892003407980eb25d63ad2079c02b0892473c07940bf811e112400680bf0a821614432963c817f023c032802b0892003405f80f3a5d640e205fc05700561124a6991cf106609443c08059022a0bb4b1585af02a2048c79d408f8892023c291854105de567a052c44929a6473c419824f1771023e0328449001a023c05280bf01d64bac76640eb88921234a4688bf10620aec86f40bf88920034b4e95ef1d99029622494d319e2473c41982510f020164af7834b1d19023e02b80650572023c04d8449017d023e04780650c4a05e400695ef2cba5d1c12880a51f89023e02b806505721124047809b017f1144304408f889201948e78251011e18940bc80a51f81023e224806529a620cc3c08059107220b4448848b189a511c8e7853d09761afc128848b03be01443128401017e023c36e86db057a1d946e1408f811e18343f9865d0cb61c042ba92cc817f1afc200853901e5023e36e86df0cbd021602c878521764ae4ac7854880cb01940058449082202fc042808f1ff2313424f858d106220d48468779022600bcb0d88bf0dde493ca11820906a208bc3e3885323e23392047c00b0822019405f80850062023c22480eb02763fe4626849f0b1a20c484680f9005e058c07a40f989020c3a075c00b0822019405f80850892505c075864f1ff2313424f858d10624234089802f01eb22fc377924f284608241a883c30fa103ae20880850062112434280eb093e19dc4198831106a093c3c0908d0ef2016408a8ff9111650d456b86dd0226586c91040eb8062389471181631b9d0356a2384b901a902fe005844900ca0034b5a94470972023c05f80d5989a161414940bf80ca00347fd8065001a5ad4047800b0892534ca238c4d1066388425c85850f02016c14a8058811f) (q (ReplayFast.packedGroup 6 0x32406984f500ea12642298dad099241ec2d3847d1afe46dc08e40d3a0f6161427a802b01a6129481a40d38056006c0058001207e0df47d740c988a641ec2d385971b5a4e4c23e80270002006c00582b90c4a010424b92e109ea43a418594db26a24a142ea84ed09ce0ee48e0802109660fbc2b740c396fe0c7c95e40a580ae0274052801b0016000412a805b0f0220cc3c388870056030ca8785850c6a18bc38d84570942310c8c140c380560e9400d800b0002398481a40a58002006c005924d0f0e1f7412a809d0572113c061809501a602942d581dd26f2118c2348cb9037e032440685c91556010c27585f90bfe07841108203257a0b0c3a28342819349343bf908d1da60c0c6b540a5a49a1e0c3bc877f211a1e1c3ee825501aa203400793a101ae3b5c06480a51f82157c7e640d79d92398476a40d5a49a1e0c3bc877f211a1e1c3ee8255084e3f2c3109583084e3b4c92780a502e63e12069c01b00160ae40618001249a1e0441987871122221c12a802b0c4a193c2458607155a51c4a8e86b901aa0714074828701ae034a06ac01b001600049268781106654743c3888728e21dfc84692c70fba3a3c11495830ebe1022052c2292b060f6c05240c3813a006c00582b9223e125c061802903ba11a406a809b29260362075c0471451035604e80c3089e00a417340c381aa027488f80010036002c92687870fba0ae47e592d32b060a0ca17809b23760f6c2278d7d0082125c88f8625057254a40ab86850e9a00841908e610bae2d6c82f409d8036141400d8e2d0002006c005924d0f0220cc3bf908d013a03bc22080c30036002c00080eb204103bea468eaa81d749343bf908d258e3aaa074c255155a49343c3888728e21ae444887dd00563bec161822501ad0276074801b013a5794718409d8002006c005825501d203ac04e965681d75794a9340e98002006c005806d0c4a0ae406a81e881af2a242e040d58002181c245864f0036002c31282b9249a09548e7862122d21e1c22088911afa16dc069c6570ea2032a061c0b91d550296246802f249e354c76b409d88824b8c8104073abca4082000c0010a8a01ccae0801b00021412039c01b00e600049e5850480e701cc33180010036002c0158e39001a219431c40738002006c0158e27001a00ac804848b0cb2400a01cd1672a3900060528073004e11f4227841f20f6165c8bd8039000205e404e84950c3e2aac84c83bb02e21c5c134824a813b006c00582b9013a432c8a18139013102761278ed120d25b1494040678902393cb28806680e7006c000901e8073000405281790036002c01c849725c205e415c901f089e13d423e802720f635f4a6d841f0b2e169c2ea85d702e2470427384ed0772008425985b50add00e680f802701ad000605281790002087c00d800b057209b4006803909061864061813f2b361cdc2a0809d0baa17a42d0859506f610f40b8807281875b0400d800b001a0236a939153094220c48469021258e013e00d8eaa800302940bc92e1092e0f2402780a525c202340bc8000809b15947ae4001892e0f2400084411afa536c25884970792120c1368619233603cc29785d50ca10006b60801b202e09b4241849707925bbcb60801b01860034a938517093e20cc41a8779233603cc55485b5009a00040038abb1b0d030e00d800b04523e8a052c01b00160ae4061806d012a029480f8e5101a629748349615051a4b4c7e440d381a6417424681792cea035476b86950942590c1278f8310620454090908d1ad60a0c65a8f3519b202c477b40d58bf641aa069c02f215a1e343c0944b20b902960bc80d51c5a003415c806d014a034c2a08cbd08fe1cdc2d285e9029e3d94810828d078a4b4c2b082cd024d034e00682b900da023c810802f215a1e343c0885500b1030e00d80d302f2030c76880e902f2030c728844f1afa171ca6d849725c205e407580d120d2113c6be8fc90036002c0be85cd092e4b840bc82b904524ce412892d30d2a1e1c141828b0bf61f743e2942f237607e401095830136055c0aa9149032205940c585e10bba059c1a0836907d20c3440481e31146546459a812914e503ae45585ab042103a60bc80c30036407a061c0c301ab113c19885a32b7e003c0099377029e0d2495e40c380363aac00d8e2d25c2125c002801b0016030c419878100b2035407440c38036549c06140e980b609447d093ff288a065440540d58b5e0c72069c00d203e447c76840d183f603a2065c6850041030e2cc951d0036454a05cc4950c3e4ecc2e49099005a52ac032c2832ae9006e05c801b00ca0ae406180cb19ea034445f86ef0452039c24683451e810346075802f0056394ca1d8e39092a172422880d1086d032e03280c31a7a544425c802f091a112405c88bf0dde127c11480e110624234a55924f0506050c07780cb027603d42b881af286e500c91880d50a4e1494869820f0cf6177418085df01a503d609d848d0892127c418908d249e050c01794ab05061bbc07088bf045234f4a8884b90ae206bc2ac838901aa11dc8bc40d5891a0d147e540cb80ca030c00d80eb00560ae405c94171c721bbc2468449093e20c4846924f019622fc01794ab051220d43bc82250452586c69e9511082e014c15c802b080203d42c380f926e21ef443e85bd01a903e6224818281eb) (ReplayFast.packedGroup 6 0x187430d91b70dea07d42fc4045826a08bc139924d0efe422c84687870fba015c15c941704aa00bc1388195039e15c406b84950b924ecc00c804501ca0bbc07a84590286219c14182af058a4fdc96c40e5a766011400b849508a21724a3d8571039e06540989207069a12a41ef81530dee03242c280e484e749343c187790efe206c8468255005e014c2489333277a19e41448285019e10040dc881b04aa11149778a8f2662521c4149371045a46c2138c135045e49343c387dd04aa00bc0ab816126a658d422096850506426424a85c910cd08be5598271045e01bc088422f80ae01b404980d7022206540ab84950b92114415280fd01ce51ec19280f1045d09c603684450166044209ac13504e2058c06b93b3001e5642138d3c102c649240644135826a044490180d6826b058c0888445026a48540ab413589024e94aa880f50eee04d4408916521720322137c165022222140b0426780a614740a2846084cb083c0ab425b84a20fd40244253811e0bba106c06d0419092e1f583ba847b0c64183810a84771a5cb5c4237814252549438766846b14a41da422f80da083c0ae8a2a84570f9439087b4843f2a3407a421b913a11549ae4211a9da565a107c14501e9083601485b1059d082e146880b106d082614181430399028e05188ac840f487c41b878d04ae1e049ff809c84071a0c100c00302c107ee8cd800081530cf405441ab82f606aa0fcc51d0f5101c65258070817f120c05f41f58ada086a07ec68101f907b688587470e2215520f4c52d06e50736af484750989072e200849300a6181c0f44037839607340b9803702d507a641293be83c700bc114931280030004ae741df80022d720eec00119910766000905683ab00046ce41d38002363a0e8c0011c89073e0008d92839b00046c641cb8002362a0dfc0011eed06ee0008da8836700046fd41b1800237aa0ccc0011b4506560008d96831f00047dd4185800240ba0c1c00120a105f60008f7482f300047f6417580023fba0b9c0011fd105c60008d4482db0004720416b8002412a0b4c001209d0596000904882c700047214161800241520abc0011ee5053e0009010828f0004806413b8002403a093c0011eb104860008d58823b0004809411b8002414a089c001209904460008fea821300047a6410780023dc2080c0011e0d03fe0008f2281f7000479240f980023bc207ac0011e4103ce0008f1e81df000479340e980023c4a06cc0011df9035e000902c81ab000471a40d3800240aa068c0012065032e0008f9e819300047dc40b980023e4a058c0011f7d02960008f3c813b00047db409580023ef2046c0011c5101d60008c7280e70004760406780023a2a032c0011d65013e0008dd4809b0004761403980023b1a016c80b1ea100ae3498316804b09741ba9704803b04bc103401b86920dec26981c12c660eaa005c44b02d900060528025005638e4012809d08a6029401c85c30036002c15c8095003a172424a880d155651ec65c802d000216ac0ee937908d2574427585f90bfe078410180b101861d14a1d8c8d158e19ec25091e5050620c48408dde80030074012809d08a6125465c9099003a009404e880d005a12542e480a50072006c005800118fa37647088a4304a608a40328a54807300ac0528025003a027488f8e38803b009405284f3004a027401c9615003a029400d800b1bb2394c72480fb078900e6012801d014a514400d800b000237647298e11005e0a3412982292505007600e802b014a009471c401d804a027422794db00724de42558029061635f42e385cd25c2138c00e4039804a027401c80a5089e536c970849718fa034201cc039004a029407d8e48807300940529451094220cc8988025014a006c00580011ca63844724860704a649f472a4025803600ac0269005009a00e400d800b05721144027802500ce172424a90990bda49241328d8306461bdc11d918906b63aac8a2848d0172145484685612941019e02780250072006c00582b904ca019c00d800b00720134046404f88a2013401c80730b9212549d99099005a013c00d800b00023e8c129822914aa0a0c4334073809a00e4000801b00163aac8108fa3005e0a3403a404d80720134244939308a6578483d85850056006c0058001206a3ebc1299147208101369c9844f1b5a12e483d85a70b2e4f3c23e80270072006c00582b9009a172424a880d155657442f68cb9005a13ac0cc81e10bd646e40b8949b0a2e0c64385871105920a0c000801b001601cc7e080751d9101ce000801b001601cc1f185631f9a01d61298a5a80e7006c005800100e6094c1148a5509ae3b52039ce8f1dea123408f8a50809b113c01c844b084e36b425c907b0b0a006c00582b90002026486590d5049e0454026935b2952220484692c7088639f2026c00120be3e142b296cc8073006c0158075200a00e4012830b08a2536c27184df21d2171c2e68075003600ac1eb801c8073579403a8039233a006ca938f5d1f46550c00d800b0452000412988390fba0b1c1f29022807343a42db95e50036002c03a80010572189401c808b285e0a0c026883900e654748a880ca809b22443ee801b0016000477d81008073006c0058001202e40846b08d651eba3e8c02682530452466c01c8f0b0516015408d827e80eb00ac9c984532bc2))) (q (ReplayFast.packedGroup 6 0x6c3bf908d001642b408d401b8012006c02d914b00590026004801d008a006c09380e70926015c036809300c6053c3418261010a512c65e8146810b00bc3bf8783211a1de490f93c50091018e004801d008a018c065801b024e00bc249935f0202048c12b9473041220da031c009003a006c093802f008a124c9af810122961dfc846921f050651fa004c01b0016018c004817d037e124c3418261197a041c09484c128e602140a185170a3a2d647724009805e452c3bf908d21164d9c031806d0036015c049800b0012023c249921f249e0a0c0a181cd01fe438c064408f83b2229404a400981ce00bc8a587830ef20124110877f211a422c9b3879b0246018c03680b308020ae400d80570126002c02982230392023c004824f014a124c0ec80fb0a464cfc08940a5a43e493c141814305e6073434180fe811f104c05e80c6801300243c188130f0e1f149cb841880c71004017801b00a6018c12b941b2b4616343c3877f0f061f143bc879b011e048c073804928d60722047c25700162ab40df40638036055c005811b22961dfc8468123092651cc90f8283019251fc107401d8016006c01780a5016a02dc09180e7003a02540ba822904b5007600d801d014a02dc005806d018a57040b98063011e0362062c01b003a029405b80e7016a00bc85681e30f1a1e04a2595c1013902de00581bf0212124c10540b5814a0074005820c814b4b7400ec18301ca0074052944b0efe4234098801b00ae512c3bf908d0a620504249812928e6082490f40a58926007409485310036015c0368093289623243bf8789016e423428e813100ae01b4a0e825d03fe095c05280f90462081a00ec01d02ca543c2c28521019211e4266801b04ae506c3c3877f110e423407284930c0e493c319871b2c1a099200ec01b02fa05ac266847908a6107c0088cd701f9006e07b801d00360ae496e8ab303aa02d4207816a816b006c00e80f725ba039412e81d505722acc2498129289651cc3bf8143211a422c90f828300c206d407f401b803a03dc22980e5005e006c05a90ad0f1a1e04a2580e30cc6031200dc01d01ca124c00d926f02f1006e07281c501ee114c005802f00da4dac129801b215a094496d401b82e2006a071c18f23fe05aa05ac1790cc602e201bc45308f215c4a8784cd0b0a165c2d3801519ba18ca00ec0e50926189407b801d0efe423490f82830f0e221c0178c411566181c22980ef026a347c12b96ad27b61c6c2c28c43006e074c12e80b509a21324071413581ca124c31280f7003a1dfc846921f0506114c06480290b560bf2077c0ef04ae03940178c41022203dca0e80b081df03dc07284930c4a00743bf908d243e0a0c927814302a60a3c3c18779005e310407781bb00a600bc141814300c204d484582ff0372077422d9256826b00bc0b38135029203d20a9c06105dd03be072802f188203bc08883f904ba2cec09e816881df0394249862501ee00743bf908d249e050c90f828300c203bc31280e501ee00743c4802f1882147405b811107f209744b5413587da523c93140f781ee03940178135030631040884135827601bc07b818282634b1c08840f781ee512c072877f211a4b1c101811081ef04c409d968502ca11fc2b881cf032a03dc20080e5092600bc02982ef01ea0164050877f211a1d9c963921f036e4c1c088413182760394249806d01665b54146811081cb002c08d40c586a6027200ed44b005e310402d941b00b22acc127811505de571401b83f903a6027465a801d005206f4b6d829906220f32022c045023901861bc96d900c1030e094885c8037472c13586190992030c00d92bd0b362b740e18210803709ac30c84d10e5a0d2400d81c119320c5a061c26b0c3211ecade84d305ed007e0ab811b0eda035a005c00d0306007c061800b04ae0322005c00b003e039403581310efe422c3c3888700a60bbc0508165257600bc000836b026a04440b080c524fa0a0c22e8236826b0974b824131801603d2061c045032a073c45580c281cb011426680e50ae2114ca8780150b4e165c0e78610825b29341d38ad4803f058c022844b01c9002e00681832ae60114229800b01ca57140b2944b0f0e221c00f84950b924264433828302c20444062c255018a20da00fc04501ca002cae2816528961dfc846801f0c3e487c927828302860182005c12d008a058c036800a825b039402282e102c503c6388928481cb055c07280f101fb099407a8123005e086a078c06d008a00340728123030600bc9a9844101e255cc13740f18306015c23c84cd23fe107c064801104ae04dcb0693f9072207fa072c16302ae011410f804500da130a00fc06d0922007a022c00d027601140c140c588ae49f2048c25508bd0116048804501ca01bc0b281110982095422f816081230114072816302ca00bc048811102c21c8406293c9254a03244078819211a1df4a4082210c3e468c8b582830b0a429422b84d8818b05940b0872109821104b4293b32132003c8cd80f50002028408f80c5072e1a7c186858527a20322048c09101e25a1409685d101e903c634084c1039e065415980fd01ea000490c8161023e08e4390869f0191039602281cf02ae059407393b709820494220968501ca04440b085b50455039624a85c928f617b465c868101fa0c94882857301e2) (q (ReplayFast.packedGroup 6 0x406971800a81ff561400540fdaa52002a07dd2d1001503e6436800a81ef456c00540f19166002a04dc00701350206040800a81df41f400540898112002a03bc077001500fe01f800a807b00f400540eb800e05ca074c0070d090396003811081c70aa400540d98562002a063c00707f902e6156800a816f001c11f40b3800e02e2045c08b0015021e043800a8107020c00540a182a2002a049c155001501e603c800a80f701ec005407d892e002a038c07d001501be5178a91008e298a035d56100150126059804916421d7c58740498ea21d645864037a3d6002a01ad58b001500ce00383272eb900be8f0800a803f11cc00f875b0eaa1d8460c401f803e1d643af8c4a803f30543a88c16800f002c00f93fd0016007c9218006805b00040b240078016007c43282b91566001c02880b701ea065408d80d7080600b403781830276181c03880c904ae01ac3c3877f110e1fbc01b851d02c900b60058177003f055c00f80b701e9009600580f10a9d007e00f8025001a046a012c183005a012400580070232016415382b9156602dc01980c90276039c050802f01ae46ec01280c6805f1e0c3cd87790efe001c0288403006a00ba024d42b005900ce005800714ae579406b402f83920122016c00b000e007c0ec8057005d007e005800700ae00cc0c1800b003e125c00380b701b21dfc84580f502320a74130802d01260edc0b240d9a296001a00fc00b0c9e007a065d6a70015031e22680c70b89001e0038162818f0ca49ba40c5800a058a05fc00b09f2565205bc00b07e2002c56f80b6817b332c05e875f0eb6303a05ecc110ec2311205bc00b241a02dc3408683017902de2da8573018a55cc005816105722acc00f80bd21d21144a6d84e3000617342d180bf016d0316082800a817f002c15c8ab3064a0a8c30940bd801600bc0c140b782662a9a05aca4101d628d2059cb17162a1d4c58440a58a9e002a051c00b0932219a04fc11f03f102668f0839124c10256194886106c9024e28b8475048e092400c836b2d5e0222047d45924e50216560875115ad01fe362873880e70bbc0ef404f809e1d7c3ac8bb28083010488994db25665a0a036c0c90b5600a424d406980d2032202ac1610a6216d4005849701ae015409d844500da4bac0b1406f8016060c037803080db002c24b80d7088a019c08d848722ea001407a82b503050156005849701ae019c08d85310b6a01b40b1808b22ea432c9e580f50002093c0c18055210901b6005849701ae019c08d81950a6216d4028807f00da060c39096bf11021fc4a388257022201c4064406d88c6002c22985a30842004c33180c926d6132426881cf032a04a403980f500da495c1b5924703ca3424088407f8a6216d4000853300fe01cc0c1407f832a002c04881ab022101ce229846d0016118c2d1842100224cda036c7a70f0a5112034d2ef0275019e24c800a800f48340054005a796002c0038281296e2c4c009800508de01f41234005800e0654002400780165bbc2418165000e055a027cba10ea22e7a026cae716e6011c5994043904e14a41bc9173237e2c0c03f82348073150c95c401da57204ea004c4cd0275001e005800723360024003801d02c604ec01c8125022201643c290bb0f6e14c42da8161233e060428b8430803b002404f813b00720494260804301aa4ffc99f92eb0f0a161485d82770039010e9db92e10882536c26f82b91566058c99f86830b0a4ca201cc0310066060a004c13b00124ebc06b4009823604ec00590c5276d001e07a851d0a62002409d806700d2039c5c89275060a16143cb879d0f36159c8458785102a2164950925727fe15240a1836b0e36013c02180070e4e00e2021c0bf02c5001e0188cf5009a010c6bc9619000d013e02780d5241a02fc0184069898204ea033c4452d1d01961df8022800f001c033404f800e0192026c007009d010e003804c8073001c01c403b80760bbc0d9403b85de045c0d8402dac1248340b38043260a070492382b9156600ec03484970e4e0f44016815e80d303540b780e8808700340b3809f275e4b7408e403b801a059c0a18727003d00be0ab80330235006e00c92608017001c0394009824a045c0794007800e059400481630016046c924801b005e3604064401b8222006c07284930086002c036921504be055c073813f014650d40ae826501ea058408b806900761d645934069828a477c13c40638ebe3092029c4750c2a185c31b91a8808b186411a402f8036060c0178043800e0592017c483001601b48c3813f04da18649a280690026026412394ed056e0cec2b88cd309062f62016c329066a010c3214007800e006e0048162800f006c00385790059006e0c1802f019207ec022801b01c90116016800724e204ea017c0070b5200b68cd826501ca124c0168ee525421e9c3c8924e805b466c13280e501ea4a843d3879104f1001e0168157000e060c09c919b0222120c140914300020394249805301ea04ec963811f04321e32016d19b02ce0394088826527761e343d1816704ca00046a080f4800f04440038d8101c9001e08880072336039401680f90aa600040ed8100805b039428e80c90aa6076c09d4007800e466c07a400781ca181c249815704ce001c41f401d8d06191438d854b0ace4e2200dc4c1039500260048111005e) (ReplayFast.packedGroup 6 0x2ffa029c05318461d6461a40538ea6018a021cb1b185a011c5d6403b86c6031a017c5b909ad008600486910d361ce200dc0e500360084021805300b61e1c3ee8055150200bc3aa87590ea229ec53e8a712b06032453f85a50be64fba017c01b008600840178053007601545408129146e29dc0d08a710ea642fc000c12f00010156006955321f6021c3a6870f2216118c19293f30756192409a90f680a703140104043805e0084002804300420014072805300fa058c128806f149a00bc1f9803b03c2020437185f30be202d40d3818d27ee291c02a81408103293cba08893073228ea037c05300fa294c0728a3f149a0b043ab806f146901f6010800d003650d2029c02f025e008401d800501ca058c12880590efe422c07a80c92afe4962017c0090076008400680050036039401780b30ace0f940928573148e2a4c1cf9553043a0d8c0a48ac10097179c9f9402f803600242b985b514ed0086004804b02d60394010816d04aa006c53d802f01d1012e0c180210e42006c072802f02c6014c08d402f805e006408440438012045402180728043006c86580a88037008400d800521aa02a200dc04b0042293413580e90212036400d8019070a0e4405190fb0bba040a025c00900760084039807d024a06cc021c0a106f2012c021407d825200ea037c5f3149d00ee0048164804309ac010838f0037006c084402181520454074839b00760082021c105014211b4041403b8486142c00480e50ae6140c27d85070076138403780d92b5e13dc096403b86ce17bc211841d2282003c23180b701c603f2010ca95025a1d7c560400b80120054005847b0042119c01d816900e62e1c3a9875f0eba2e245be8b8521f6140c28383af075a01340f58b7a8077002400a800b08ce010c01d805f82d201ca01dc47b004203942348b41058205bc07b8b3321220c2401d8367016d010e0048015001611ec01080e508ce0e441d1810f00e62d4413180432b422e24184875916fa141c27d8ae701762de2021c4690302118c12684e9003202dc04480fd06ce424c190403b97120c243ac8b7d0a0613ec9bc4037801205b439081d0802b0024233846302d201cc5b4801501b203e407d90fb00350056005847b01ca00545de816304aa060a00ac00908ce05a40398b69001611ec01083a7071e2a542348463030e067c06895af23660222005c00904021212004c00b001211e40544009801602a49c98015001600242b880a9099a01f4074809b149a00ec294855d01ca335c39a801101561094021858503aa06644448074802b005400580090ae202a4266807d02c203a42a8813f01362b5c56a85930ea61b8c2818a95083e0e6c1b181550312004c1c380370489005600580090ae202a4266807d0e1e089c96794b9221656bc76e8249049a0064040805f0135002603e800b002a00240f6401581ce021400a40098062002208cc03101b7114c09d4015802a46640e7852501b5039e00580a8802b002c0188121099a114c00a40e186560cdc06340d181a2163c3af87591891036e266923107c202ba068c58f18261d446084085801601f40b080e9027e04f404d808515ae2b0456a8759073e2a52052c75117f101f60058031027611e409380cb0b66029202ec5c70265014e12a8f0c808b135401cd0fb01e100761ac80b6801700742b880050136002c01c8156801700742b8847f00fa1144022800a8073007400281632b8204ec2b080e501ce452c09196550f0a03443db92e8803b06543438cbd03c2014c23f83b50072036c26684b9000a058c02e824f0e6e49ac2ad8585022a007202eccbd03c2014c23f83b50072036c266813b197a00140b181e100a611fc1da807d0072036c25c87370ab6045402e8783102649cc06b40db80fa00140b18cbd08fe155c08a95c1060204ec07080590f061de4a7480d6807311fc01c87370aa900e623f8cbd03c2014c1da807d01ba001425c84cd098e13b427280db023200e408a90db035a00ea01cc00502c600e409d411988fe32f40f08053076a01f426684b901ba00140b1809b0232071e06b813b05de2dda0e1c19d003d01a603480d68293052406341c197e2224c60741bf86b207ac05b4137973a1d7c5d640258dca0092054c0310275010e09b804280a711a40294093812602a20ddc23d021906e603e85ba801701f400541b780ce4dba059c0b301c901860508060821f028408741b5807e0aaa06fc03d01bd06ae03386748337019c338406b80ce01aa0c7c0a103d1060607194be82fb03648ea417b817254320a7d62b00f20b6a075c61904d6191a043d4b92b5e021a04ec09d031d02ce40581b280d303940348162816300c40a7409d81660274058924d04aa16b2027c0eb21560272020c04f05d1002e020800a8037006c00540438086002a04cc0990015001e003910c82f32d3c0054021800e00820bbd14f001505d60e3800a82e735bc00540ed81da002a0b8d68b001505be1ca800a82d307f40054167800e55a20aec0070335056e42b800a82ab001c5b04153a1fe002a0a8c15b00150526345800a828b001c0eb4141ae6e002a09cc0072ead04d60038abc826735f4005413182f6002a093cc870015047e8f4800a823b536c00540318016001c01841198f86002a08bd0e900150446af2800a8213455c0054107a376002a082d6610015)))) (q (q (ReplayFast.packedGroup 6 0x39401c816b28961e1c3ee82c7006a3ec201cc03b007100f683d80a88077039412a82c70fb61e0492f4039801203940a3907b02da095401e4015802a00ec08c80e5000e088405e85ef20f6304460580370082060a00ac561002a12e427d80bf09ce13f4004803b007204640038c11181e300458580cd008605ac0c2842b181a176c83d8c0b006e2be4a37889f0a325aa2021c00901ca088439080d3085630342ed907b181600dc020c62b007b430c926403b801200c405891f5028d00560548119003636b460880370076107400a809a80770024003801b0bde07cc86c803b259e05341d6403b8bde07cc072822100760a0c86381c08077019c6d6801b0076107c23485db035500ee00780fd013500e608c8bfa805f0ccc10a81ab0e99009600d808b02c5005e050812f031e005a003c009003600940458007007600e401781e108a600f4039818f008206a40d185150ada132495e92290bfe04e42bf847b0c9501060048025007a006c04580730072056201ec03b003600940178453000e010c0748067022201040ce8197033e007c28a85130cd61324272803d01f5010601c801b004a0394003804100aa127402581a905822efa020c02f008603a401c90fb02f900be01c803b003600940728007005e01d40cf81a908a6129c27486010cda50d2017c0090076006c012808b000e045403980a1031e005c86c81a9034600bc2b784530081005e87d874720fe042c00b8174807309ac01d801b004a0394045800708a6018c026807103c203a40368067007201e433287450bfe106c04b4079804a001c00d81c3093900e600d802501d20394003819f032600e402a804b057e01e42ff866716922adc5a540798baa01aa038c03b08a6006c01280e5000e180430180750b2e067c0d480bf094e41e4274404d800e009401d826b00c6114c00d807100ea067c0d2804c80eb0094003801b017a06740fb40718076114c00d8025000e078407481b5019601c428a819727ee062c24e83d301e101c630f80d900ce006c0c980fd01e2003c87d81b70845018e00484530036022c039818f0262017c030852b01b203a4031406d8012114c25c84c900c603a42f181d503a6024403a40639eda48a43014043807611ec072804300aa08a40364043801a00ec00395af29721d343a3810706661a842e984530b4617fa01dc0a9007609ac004801b004a0034045814b00860156012801b000e00bc0cf8a8516690116004811502ee01ca01dc0090036009404580a90076010e0bc8072807700ec012800700360114025819d0085012e0128007003613fc0d4849c808b002401d80450db6006c01280e5044a08b4054800d000e4b3cad7955329721d343a38107066a1a8c09584e5008e2d4c5b28b25040a033c9bf4047832e067c28740458012006c01280530152003400380452b5e554ca5c874d0e8e041c5b583350d4604ac0cb819f09ca0c02022c025000e006c02281a9033a1272022c025000e006c5b58043833e007a01dc01b004a0394114800707b60b0415f804500761cec3a98757003e067c5c5403b87b6006c01280e5008a02a4006800700761d7444980432b5e007c0cf8b8e80872edc5a583a106fd00ee1ed80070076010cad7875f17c90116004801b004a022c0548115029e01ca021c025000e006c01d95af1692067c5f1403b804a001c00d801f033e2e32012c0070076011400d8043017a078404d8005015203a4013847d004901160048573003d01060208047008a2c843ad8b1e808b1d443aa8b1c8077002401d80070036018c04d80050152450c1c380f101d215cc2da95530add010e0048572808301043a8875b186501066188755186900ee1e58155010a466c0af4007803600ec0208191000d0106004801b007601e407280410316022c0c98187014201cc27485f10086011402383bd165901165748ae30ebe2b92021cb7516c61d7c5b840418082006c01d807b0152021423e80450092012a020c00d010600ec00d818b032652e4020403b8076010c006817b0e99010e01d90fb01e2002400d8087011602a401d80e50e9a1d1cad780e92aa60ccc22986a1020e174c2fe85850b5601c40cb819f0086015401b82290139021e004803b21f603942b985b5028a020c07895af01d22f841e78054810b026c00d40838036001404d407d82764bdc06b4053800602a201dc03b009303e42ee806a8077006c01d804b00e2065c0cf804181a2010402485f100a501c600d808b00fa03940e7807109d203a4871826b0d1d01c6371801b00e202e403b80e3048203b45bd835d035e22ac02d826309e2024c06f91dd262101f6004811500e6047c0308b7b0481012e004801b013615cc00280e901a100ee03e801b00de11b423780710076012c040839b070e092203ec009003606a42b9404b88de09ac02580828077006c02f803b00c605ba02fc0090116017a037c00906c61b8c00d806f0076022c0ce807d00e604c41bc815b014e042a03ec6e306c600ec03e80e3003601dc0ce815d039e056c04980810c3209ac04185e70bba1bd456e8ca122dd020e001847b0c9102060748b7d170e1d445c4407d839e0542037c6e3066a0cb419980b9078e022400c824507ee018e00d82690135001e1b1800680a7011c029405b837a098c07f4045808a089a02ac1371749014e0298bfd014a) (q (ReplayFast.packedGroup 5 0x1c6c25c84af012a12b40cf8193021a011401681c702da0354047808c803f0cac19d80b6803b002c00bc053002b11ec2d180ea80231b8c1b385f30bde179405b8053065e084c9b593552579002e004800f000e000c074800b00fe0d9c384870d030202da005c0090036022c0548003004208ec190819f0612002c039818f026252ec057400f8012001c00d800f06ce026c00280e90ae60c82007c0b704260854004832f0676000c00d809b000a09a411d80a901ee09141bd9229004e126a003c00307120e741af80b70426085412240038036001c001835f001e06440d4819d0022005405b803f042a0224077846d2aa6017c04040158012003c00d808b000606740d48015002e127408f8072802f0024007800307e6006c0ce81a90322022c003835f0dca554c869801700ce1a9403981510cd607da00ac011015216ac0038029000617dc2f985e50842118c234801502e2554a00ac00f0006006c0c8819b00dd0046008801b001e000c0d181a9000e0d7c05b8339042e045c00a85f50be654c48974015800e000c1af801b001e02dc10a8191007e022423780148023001c119801b0006003c0ce827d196e0fcc0069553034606a4045800706be0d1c2d285f50be644bc65081b9093a0374022400f80060384019800706be05540c4805b016d000e0088005010a003c008800d000600949b5870f21b213ec068400f801200bc008800d000e006c2fa85e10be604cc007801d04fa00ac00f81a5033e0ecc0f881e702f2438c03b8065004602b4288402b8012006c3a68747286a0cd4351812b09ca011a00ec0070be600440068031003a4b3c3a6874707560c94015401d80360044003801f033e0ecc0a9801c806309ac008400f800e17ac2f985f50022003400d847b26d6198c210822702fe003c00f819f048203f2017c011000e11bc01285eb04d64fca012c011002b499c0014011804a001c00880e90bea17840808031002a12e401a806a802b001c00885eb0bea03a42f080a90846004c035866b0145004601280570152001c00a83670bde17dc2f28133006200dc8a08423083a02dc008800f08c6119c234821501f601140d5802f01fa020201bc025097213ec0688035802e43ec0c1800900ae01cc02c877f211600b402880e50122034c07996bf25e2044c0a180f08063015c04240158012005401881ef017a036c2b980bd000e006c0cf90fb075e0eb41ac81bf03d643dc10b85f8804b046400a8007004a17bc2f581ef017a158401a80090036022c2b940358012006c01b809b08e2005c0394025807a058a00ac0070442006c00a80e90bea17ac01e8035004a026a01ac0090062) (ReplayFast.packedGroup 3 0x6c045811b0192060c0b28d1f02c500060ca80030e661cb40028007001601a4003800326d612e400a863f0012020c00280e500061c6c064816502c604a4061822904a20004594400b88a2017408e84df0d5a07840608052800f000c88580090006001c007800b0e5a00740f0910f0c6e17d42f0863f0c7a054c004801f0266000c3968011016e059c19480210d4e160c27280130a224a147bc40218012006c05b835902ce007c04580030e5a0044399871b0d5a0964010813b0a2a14442b0819f0326037425883a9037601141b5802d0046016495b878301a61de40274023801205b404f81b08043002400d808b0006))) (q (ReplayFast.packedGroup 2 0x44c06994931a3603ca005c07d02c5001e000827d000634ac1c691d680030004004801b000e022c03380030132036400c817300c2022407e80fb00e6424c0248b66800f0024001800d0476019c04280a9233611f412540018012001c00180e5000203a400585b50ae60214054826922860e7c2e7400b8012) (q (ReplayFast.packedGroup 1 0x2c00280a900525392005c009000a000400186cd000f22ac39c40058012000400680050c4a07140018663002e18dc00385f50bc204cc005814702da) (ReplayFast.packedGroup 0 0x584000826300120014000800300161b44003400b8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40070 : (runProg 6 (evenMask 217) (s40070,get4 s40070 0) p40070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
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
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3930 := (m.poolC true [31] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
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
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [24, 58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6685 := (m.poolC false [46, 63] [24] 0 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6687 := (m.poolC false [46, 63] [58] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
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
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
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
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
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
  intro h4 h8 h10 h38 h47 h56 h68 h74 h85 h94 h104 h108 h111 h116 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u10 (R u4 (R u1 Z37 1) 4) 10)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u52 := (R u116 Z2647 116)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s40070 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z7733 u104 104),(R u1 Z8 1)⟩,⟨Z934,(R Z4659 u56 56),Z934,Z934⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5728 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2698 116),Z6943,(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨(R Z347 u69 69),Z3810,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u94 Z1141 94),(R Z4812 u8 8),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u101 Z1940 101),(R (R Z6084 u47 47) u111 111),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u116 Z2892 116),Z7080,(R u116 Z2892 116),(R u116 Z2892 116)⟩⟩,⟨⟨Z640,Z4084,Z640,Z640⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4996,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2265 108),Z6337,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3117 57),(R (R Z7338 u47 47) u111 111),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z801 u8 8),Z4372,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1493 85),Z5176,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u121 Z2529 121),Z6590,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3373,(R Z7478 u128 128),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3651,(R (R Z7761 u47 47) u111 111),(R u65 Z33 65)⟩,⟨Z989,(R Z4720 u56 56),Z989,Z989⟩,⟨Z1761,(R Z5770 u56 56),Z1761,Z1761⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R Z6977 u47 47) u111 111),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3859,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1180,(R Z4862 u8 8),Z1180,Z1180⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z6145,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2939 121),Z7115,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z680,Z4152,Z680,Z680⟩,⟨(R u27 Z1377 27),Z5056,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2296 37),Z6377,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3172,(R (R (R Z7372 u47 47) u104 104) u111 111),Z3172,Z3172⟩⟩,⟨⟨Z819,(R Z4456 u56 56),Z819,Z819⟩,⟨(R u94 Z1543 94),Z5372,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u116 Z2578 116),(R Z6623 u104 104),(R u116 Z2578 116),(R u116 Z2578 116)⟩,⟨Z3441,Z7525,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3713,(R (R (R Z7790 u47 47) u111 111) u128 128),(R u65 Z127 65)⟩,⟨(R u85 Z1070 85),(R Z4758 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1818,Z5851,Z1818,Z1818⟩,⟨Z2797,(R Z7010 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3884,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨Z1212,(R (R Z4885 u8 8) u56 56),Z1212,Z1212⟩,⟨(R u10 Z2135 10),Z6254,(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨(R u57 Z2955 57),(R (R (R Z7147 u47 47) u104 104) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z719 u74 74),Z4248,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1394,(R Z5098 u56 56),Z1394,Z1394⟩,⟨Z2348,(R Z6462 u104 104),Z2348,Z2348⟩,⟨(R Z3234 u47 47),(R (R Z7406 u47 47) u111 111),(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4528,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1566 27),Z5462,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2618 u52 52),(R (R (R Z6686 u47 47) u111 111) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,⟨Z3486,(R (R Z7552 u47 47) u111 111),Z3486,Z3486⟩⟩⟩,⟨⟨⟨Z289,Z3758,(R (R (R Z7836 u47 47) u111 111) u128 128),Z289⟩,⟨(R u85 Z1125 85),(R Z4782 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R u37 Z1888 37) u38 38),Z6053,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2834,Z7056,Z2834,Z2834⟩⟩,⟨⟨Z565,(R Z4020 u8 8),Z565,Z565⟩,⟨Z1241,Z4909,Z1241,Z1241⟩,⟨(R u108 Z2200 108),Z6296,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7299 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R Z774 u111 111),Z4304,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u91 Z1426 91),Z5136,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R (R Z6549 u47 47) u111 111),Z2435,Z2435⟩,⟨Z3283,Z7451,Z3283,Z3283⟩⟩,⟨⟨(R Z908 u2 2),Z4588,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨Z1616,(R Z5568 u56 56),Z1616,Z1616⟩,⟨(R u116 Z2680 116),Z6917,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3563,(R (R Z7655 u47 47) u111 111),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3616,Z7739,(R u1 Z15 1)⟩,⟨(R u27 Z941 27),Z4672,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5737,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u37 Z2706 37),Z6949,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨(R Z352 u69 69),Z3817,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1156,(R Z4842 u8 8),Z1156,Z1156⟩,⟨(R u37 Z1959 37),Z6095,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2919 57),Z7086,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨Z656,(R Z4105 u56 56),Z656,Z656⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5005,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2269 108),Z6342,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3136 121),Z7356,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z807,Z4400,Z807,Z807⟩,⟨(R u94 Z1530 94),(R Z5189 u56 56),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2548,(R Z6600 u128 128),Z2548,Z2548⟩,⟨Z3380,Z7486,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R Z7768 u128 128),(R u65 Z71 65)⟩,⟨(R u4 Z1001 4),(R Z4733 u8 8),(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1771,(R Z5779 u56 56),Z1771,Z1771⟩,⟨Z2760,(R Z6993 u104 104),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z447 65),Z3864,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1186 85),(R Z4866 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u57 Z2076 57),Z6158,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),Z7131,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u10 Z689 10),(R Z4175 u56 56),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u91 Z1381 91),Z5073,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u101 Z2311 101),(R (R Z6384 u47 47) u111 111),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3183 u30 30),(R (R Z7383 u47 47) u111 111),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z823,Z4472,Z823,Z823⟩,⟨(R u94 Z1547 94),Z5401,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u116 Z2582 116),(R (R Z6627 u104 104) u128 128),(R u116 Z2582 116),(R u116 Z2582 116)⟩,⟨Z3449,(R Z7530 u128 128),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u2 2) 4) u8 8),Z3719,(R (R (R Z7803 u47 47) u104 104) u111 111),(R (R u4 (R Z162 u2 2) 4) u8 8)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4762 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u4 Z1831 4),(R Z5871 u56 56),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2803,(R (R Z7022 u47 47) u111 111),Z2803,Z2803⟩⟩,⟨⟨Z512,(R Z3979 u8 8),Z512,Z512⟩,⟨Z1229,(R (R Z4890 u8 8) u56 56),Z1229,Z1229⟩,⟨(R u108 Z2145 108),(R Z6261 u104 104),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u121 Z2975 121),(R (R Z7158 u47 47) u111 111),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z735,Z4260,Z735,Z735⟩,⟨(R u27 Z1398 27),Z5112,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2354 u38 38),Z6471,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R Z3259 u128 128),Z7424,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨Z885,Z4544,Z885,Z885⟩,⟨(R u91 Z1584 91),Z5472,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2626 116),Z6885,(R u116 Z2626 116),(R u116 Z2626 116)⟩,⟨Z3509,(R (R Z7558 u47 47) u111 111),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3775,(R (R Z7846 u47 47) u111 111),(R Z297 u69 69)⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4792 u8 8),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u101 Z1892 101),Z6065,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2840,Z7062,Z2840,Z2840⟩⟩,⟨⟨(R u10 (R u4 Z579 4) 10),(R (R Z4036 u8 8) u56 56),(R u10 (R u4 Z579 4) 10),(R u10 (R u4 Z579 4) 10)⟩,⟨Z1245,Z4919,Z1245,Z1245⟩,⟨(R u108 Z2251 108),Z6309,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7305,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z778,Z4320,Z778,Z778⟩,⟨Z1446,(R Z5144 u56 56),Z1446,Z1446⟩,⟨Z2455,Z6558,Z2455,Z2455⟩,⟨Z3319,(R (R Z7456 u47 47) u111 111),Z3319,Z3319⟩⟩,⟨⟨Z918,Z4604,Z918,Z918⟩,⟨(R Z1629 u30 30),Z5589,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u116 Z2685 116),Z6923,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3570,(R Z7661 u104 104),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,(R Z7745 u104 104),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4688,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1712,(R Z5748 u56 56),Z1712,Z1712⟩,⟨(R Z2722 u21 21),(R (R Z6954 u47 47) u111 111),(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z393,Z3824,Z393,Z393⟩,⟨Z1168,(R Z4849 u8 8),Z1168,Z1168⟩,⟨(R u37 Z1971 37),Z6108,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2930 121),Z7092,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4116,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 Z1344 94),Z5020,(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u108 Z2273 108),Z6362,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3143 121),(R Z7361 u128 128),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z811,Z4420,Z811,Z811⟩,⟨(R u94 Z1535 94),Z5276,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2563 u52 52),(R (R (R Z6609 u47 47) u104 104) u111 111),(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3386,Z7503,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3689,(R Z7774 u104 104),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1016,(R Z4741 u8 8),Z1016,Z1016⟩,⟨Z1788,Z5786,Z1788,Z1788⟩,⟨(R (R Z2777 u38 38) u56 56),Z6999,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z463 10),Z3874,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1190 85),(R (R Z4872 u8 8) u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2102 121),(R Z6166 u128 128),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2947 57),(R Z7136 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z701,Z4188,Z701,Z701⟩,⟨(R u91 Z1385 91),Z5081,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2329,(R Z6398 u128 128),Z2329,Z2329⟩,⟨Z3201,(R (R Z7389 u47 47) u111 111),Z3201,Z3201⟩⟩,⟨⟨Z827,Z4492,Z827,Z827⟩,⟨(R u94 Z1551 94),Z5416,(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2586,(R (R Z6656 u47 47) u111 111),Z2586,Z2586⟩,⟨Z3465,Z7536,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3735,(R (R (R Z7809 u47 47) u104 104) u111 111),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1107,(R Z4766 u8 8),Z1107,Z1107⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6032,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2819,(R (R Z7028 u47 47) u111 111),Z2819,Z2819⟩⟩,⟨⟨(R u91 Z544 91),(R Z3991 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1233,(R Z4895 u8 8),Z1233,Z1233⟩,⟨(R u108 Z2157 108),Z6270,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2979 121),(R (R Z7164 u47 47) u111 111),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z752,Z4276,Z752,Z752⟩,⟨(R u27 Z1402 27),(R Z5123 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2371,(R (R Z6476 u47 47) u111 111),Z2371,Z2371⟩,⟨Z3267,(R (R Z7429 u47 47) u111 111),Z3267,Z3267⟩⟩,⟨⟨Z892,Z4560,Z892,Z892⟩,⟨(R u91 Z1591 91),Z5492,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2639,Z6891,Z2639,Z2639⟩,⟨Z3536,(R Z7566 u128 128),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z322 u8 8),Z3783,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1133,(R Z4802 u8 8),Z1133,Z1133⟩,⟨(R u101 Z1898 101),(R Z6070 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2853,Z7068,Z2853,Z2853⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4052,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1249,(R Z4948 u56 56),Z1249,Z1249⟩,⟨(R u108 Z2255 108),Z6314,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7312 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨Z784,Z4336,Z784,Z784⟩,⟨(R Z1470 u30 30),Z5150,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u108 Z2474 108),(R Z6567 u128 128),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3339,(R Z7462 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z923,Z4620,Z923,Z923⟩,⟨(R u94 Z1634 94),(R Z5604 u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u116 Z2690 116),(R Z6931 u128 128),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3577,(R (R Z7673 u47 47) u111 111),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3641,Z7756,(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4704,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R Z1737 u2 2) u38 38),Z5752,(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6972,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R (R Z404 u68 68) u104 104),Z3839,(R (R Z404 u68 68) u104 104),(R (R Z404 u68 68) u104 104)⟩,⟨(R u85 Z1175 85),(R Z4857 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u101 Z2000 101),Z6122,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2934 121),Z7109,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z673,Z4132,Z673,Z673⟩,⟨(R u27 Z1362 27),(R Z5051 u56 56),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u37 Z2281 37),(R Z6369 u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3155,Z7367,Z3155,Z3155⟩⟩,⟨⟨Z815,Z4440,Z815,Z815⟩,⟨(R u94 Z1539 94),Z5350,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u116 Z2571 116),(R Z6618 u104 104),(R u116 Z2571 116),(R u116 Z2571 116)⟩,⟨Z3413,Z7509,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3694,Z7785,(R u1 Z100 1)⟩,⟨(R u116 Z1028 116),(R Z4754 u8 8),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1813,(R Z5847 u56 56),Z1813,Z1813⟩,⟨Z2790,(R (R Z7004 u47 47) u111 111),Z2790,Z2790⟩⟩,⟨⟨(R u10 Z472 10),Z3879,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1201,(R Z4880 u8 8),Z1201,Z1201⟩,⟨Z2117,Z6238,Z2117,Z2117⟩,⟨(R u57 Z2951 57),Z7142,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u94 Z711 94),Z4228,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u91 Z1390 91),Z5087,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2336,Z6455,Z2336,Z2336⟩,⟨(R Z3205 u128 128),Z7401,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z852 u21 21),Z4512,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u27 Z1559 27),Z5433,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,(R (R Z6678 u47 47) u111 111),Z2606,Z2606⟩,⟨Z3475,(R (R (R Z7541 u47 47) u104 104) u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u2 2) u8 8) u38 38),Z3745,(R (R Z7816 u104 104) u128 128),(R (R (R Z269 u2 2) u8 8) u38 38)⟩,⟨(R (R Z1117 u21 21) u30 30),(R Z4774 u8 8),(R (R Z1117 u21 21) u30 30),(R (R Z1117 u21 21) u30 30)⟩,⟨(R u37 Z1881 37),Z6044,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2828 u56 56),(R Z7035 u128 128),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4004 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1237,(R Z4901 u8 8),Z1237,Z1237⟩,⟨(R (R Z2193 u44 44) u47 47),Z6284,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,⟨Z2998,(R Z7171 u128 128),Z2998,Z2998⟩⟩,⟨⟨Z761,Z4292,Z761,Z761⟩,⟨(R u91 Z1422 91),Z5131,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2378,(R Z6540 u104 104),Z2378,Z2378⟩,⟨Z3274,(R Z7445 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z901,Z4572,Z901,Z901⟩,⟨(R u91 Z1598 91),Z5508,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2676 116),(R (R Z6896 u47 47) u111 111),(R u116 Z2676 116),(R u116 Z2676 116)⟩,⟨Z3545,Z7649,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z334,Z3789,Z334,Z334⟩,⟨Z1137,(R Z4807 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1936 101),Z6080,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2857,(R Z7074 u104 104),Z2857,Z2857⟩⟩,⟨⟨Z630,Z4068,Z630,Z630⟩,⟨Z1253,Z4992,Z1253,Z1253⟩,⟨(R u108 Z2260 108),Z6325,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨Z3105,Z7333,Z3105,Z3105⟩⟩,⟨⟨Z793,(R Z4356 u56 56),Z793,Z793⟩,⟨(R u94 (R u85 Z1481 85) 94),(R Z5161 u56 56),(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u57 Z2499 57),Z6578,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3353,(R (R Z7467 u104 104) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z930,Z4644,Z930,Z930⟩,⟨(R u94 Z1646 94),Z5710,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R u116 Z2694 116),Z6937,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3591,(R (R Z7679 u47 47) u111 111),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,Z7735,(R u1 Z9 1)⟩,⟨Z935,(R Z4660 u56 56),Z935,Z935⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5734 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2699 116),Z6944,(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨(R Z348 u69 69),Z3811,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1148,(R (R Z4822 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u101 Z1941 101),Z6090,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u116 Z2898 116),(R Z7081 u128 128),(R u116 Z2898 116),(R u116 Z2898 116)⟩⟩,⟨⟨Z642,Z4088,Z642,Z642⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4997,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2266 108),Z6338,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3118 57),Z7340,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z802 u8 8),Z4380,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u94 Z1527 94),Z5177,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨Z2537,Z6594,Z2537,Z2537⟩,⟨Z3375,(R (R Z7480 u47 47) u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3656,(R (R (R Z7762 u47 47) u111 111) u128 128),(R (R u65 Z34 65) u69 69)⟩,⟨(R u4 Z992 4),Z4724,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1762,Z5772,Z1762,Z1762⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6979,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3860,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1182,(R Z4863 u8 8),Z1182,Z1182⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6148,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),Z7116,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u10 Z682 10),Z4156,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R u91 Z1378 91),Z5061,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2299 u47 47),Z6380,(R Z2299 u47 47),(R Z2299 u47 47)⟩,⟨Z3175,(R Z7374 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z820,Z4460,Z820,Z820⟩,⟨(R u94 Z1544 94),Z5381,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u116 Z2579 116),(R Z6624 u104 104),(R u116 Z2579 116),(R u116 Z2579 116)⟩,⟨Z3443,(R (R Z7526 u47 47) u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3715,Z7794,(R u65 Z129 65)⟩,⟨(R u85 Z1072 85),(R Z4759 u8 8),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨Z1819,Z5852,Z1819,Z1819⟩,⟨Z2800,(R (R (R Z7011 u47 47) u104 104) u111 111),Z2800,Z2800⟩⟩,⟨⟨(R u10 (R Z483 u2 2) 10),Z3891,(R u10 (R Z483 u2 2) 10),(R u10 (R Z483 u2 2) 10)⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4886 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u10 Z2137 10),Z6256,(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨(R u57 Z2956 57),(R Z7149 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z724,Z4252,Z724,Z724⟩,⟨(R u27 Z1395 27),Z5100,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2350 u38 38),(R Z6463 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R Z3237 u47 47),Z7408,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4532,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1570 27),Z5463,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2619 u52 52),(R (R (R Z6687 u47 47) u111 111) u128 128),(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3491,Z7554,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3760,Z7840,(R Z294 u69 69)⟩,⟨(R u94 (R u85 Z1126 85) 94),(R Z4788 u8 8),(R u94 (R u85 Z1126 85) 94),(R u94 (R u85 Z1126 85) 94)⟩,⟨(R u101 Z1889 101),Z6055,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2836,Z7058,Z2836,Z2836⟩⟩,⟨⟨(R u10 (R u4 Z567 4) 10),(R Z4024 u8 8),(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,⟨Z1242,Z4910,Z1242,Z1242⟩,⟨(R u108 Z2205 108),Z6301,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7301,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z775 u111 111),Z4308,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u91 Z1427 91),Z5138,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,(R (R Z6550 u47 47) u111 111),Z2449,Z2449⟩,⟨(R Z3288 u56 56),(R Z7452 u128 128),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z909 u2 2),Z4592,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨Z1624,Z5569,Z1624,Z1624⟩,⟨(R u116 Z2681 116),Z6918,(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3564,Z7657,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3619,(R Z7740 u128 128),(R u1 Z16 1)⟩,⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5739 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u37 Z2708 37),Z6950,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z381,Z3818,Z381,Z381⟩,⟨Z1157,(R Z4843 u8 8),Z1157,Z1157⟩,⟨(R u37 Z1961 37),(R Z6098 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2924 57),(R Z7087 u104 104),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4107 u56 56),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5008 u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2270 108),Z6343,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3137 121),(R (R Z7357 u47 47) u111 111),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z808,(R Z4408 u56 56),Z808,Z808⟩,⟨(R u94 Z1532 94),Z5190,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2558,(R Z6605 u104 104),Z2558,Z2558⟩,⟨Z3382,(R Z7487 u128 128),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3666,(R Z7770 u104 104),(R (R Z87 u68 68) u74 74)⟩,⟨(R u4 Z1003 4),(R Z4734 u8 8),(R u4 Z1003 4),(R u4 Z1003 4)⟩,⟨Z1773,Z5782,Z1773,Z1773⟩,⟨Z2771,Z6995,Z2771,Z2771⟩⟩,⟨⟨(R u65 Z450 65),Z3866,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1187 85),(R Z4867 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2093 121),Z6160,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R (R Z7132 u47 47) u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4176 u56 56),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u91 Z1382 91),Z5076,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u101 Z2320 101),Z6390,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3192,Z7385,Z3192,Z3192⟩⟩,⟨⟨Z824,Z4476,Z824,Z824⟩,⟨(R u94 Z1548 94),Z5402,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R u116 Z2583 116),(R (R Z6628 u104 104) u128 128),(R u116 Z2583 116),(R u116 Z2583 116)⟩,⟨Z3456,(R Z7531 u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u2 2) 4) u8 8),Z3721,(R Z7805 u104 104),(R (R u4 (R Z163 u2 2) 4) u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4763 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5872,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2804,Z7024,Z2804,Z2804⟩⟩,⟨⟨(R u27 Z518 27),(R Z3980 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1230,(R Z4891 u8 8),Z1230,Z1230⟩,⟨Z2148,(R Z6262 u104 104),Z2148,Z2148⟩,⟨(R u121 Z2976 121),Z7160,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z747 u47 47),Z4264,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u27 Z1399 27),Z5113,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2355 u38 38),Z6472,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R (R Z3260 u111 111) u128 128),Z7425,(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩⟩,⟨⟨Z887,Z4548,Z887,Z887⟩,⟨(R u91 Z1585 91),Z5474,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u116 Z2627 116),Z6886,(R u116 Z2627 116),(R u116 Z2627 116)⟩,⟨Z3512,(R (R Z7559 u47 47) u111 111),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3776,(R (R (R Z7847 u47 47) u111 111) u128 128),(R Z298 u69 69)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R (R Z4795 u8 8) u56 56),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨(R u101 Z1894 101),Z6066,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,Z7065,Z2841,Z2841⟩⟩,⟨⟨(R u4 Z582 4),(R Z4040 u8 8),(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1246,Z4925,Z1246,Z1246⟩,⟨(R u108 Z2252 108),Z6310,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨Z3052,Z7308,Z3052,Z3052⟩⟩,⟨⟨Z780,Z4327,Z780,Z780⟩,⟨Z1447,Z5145,Z1447,Z1447⟩,⟨(R (R Z2458 u44 44) u47 47),Z6562,(R (R Z2458 u44 44) u47 47),(R (R Z2458 u44 44) u47 47)⟩,⟨Z3321,Z7458,Z3321,Z3321⟩⟩,⟨⟨Z920,(R Z4608 u56 56),Z920,Z920⟩,⟨(R Z1630 u30 30),Z5591,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u116 Z2686 116),(R Z6924 u104 104),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3572,(R (R (R Z7662 u47 47) u104 104) u111 111),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,(R Z7746 u104 104),(R u65 Z22 65)⟩,⟨(R u91 Z964 91),Z4692,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1726,(R Z5749 u56 56),Z1726,Z1726⟩,⟨(R u101 Z2729 101),Z6956,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z3830,(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R Z1169 u21 21),(R Z4852 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u37 Z1974 37),Z6110,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2931 121),Z7093,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4120,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1348,(R Z5025 u56 56),Z1348,Z1348⟩,⟨(R u108 Z2274 108),Z6364,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3144 121),(R Z7362 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z812,Z4428,Z812,Z812⟩,⟨(R u94 Z1536 94),Z5317,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R Z2565 u52 52),(R (R (R Z6610 u47 47) u104 104) u111 111),(R Z2565 u52 52),(R Z2565 u52 52)⟩,⟨Z3388,(R Z7504 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3690,(R (R Z7775 u104 104) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u116 Z1019 116),(R Z4751 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1789,Z5787,Z1789,Z1789⟩,⟨(R Z2778 u38 38),(R Z7000 u128 128),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u10 Z466 10),Z3875,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1193,(R Z4873 u8 8),Z1193,Z1193⟩,⟨(R u121 Z2106 121),(R Z6168 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2948 57),(R Z7137 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u94 Z705 94),Z4192,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u91 Z1387 91),(R Z5084 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2330,(R Z6400 u128 128),Z2330,Z2330⟩,⟨(R u94 Z3202 94),(R (R Z7390 u47 47) u111 111),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z828,(R Z4500 u56 56),Z828,Z828⟩,⟨(R u94 Z1552 94),Z5417,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨Z2587,Z6664,Z2587,Z2587⟩,⟨Z3467,Z7537,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3741,(R (R (R Z7810 u47 47) u104 104) u111 111),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1108,(R Z4767 u8 8),Z1108,Z1108⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6041,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2821,(R (R Z7029 u47 47) u111 111),Z2821,Z2821⟩⟩,⟨⟨(R u91 Z548 91),(R Z3992 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1234,(R (R Z4898 u8 8) u56 56),Z1234,Z1234⟩,⟨Z2160,(R (R Z6274 u47 47) u111 111),Z2160,Z2160⟩,⟨(R u121 Z2980 121),(R (R Z7165 u47 47) u111 111),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z753,Z4280,Z753,Z753⟩,⟨(R u27 Z1403 27),Z5127,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2374,Z6534,Z2374,Z2374⟩,⟨Z3268,Z7431,Z3268,Z3268⟩⟩,⟨⟨Z894,Z4561,Z894,Z894⟩,⟨(R u91 Z1592 91),(R Z5505 u56 56),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,Z6892,Z2646,Z2646⟩,⟨Z3538,(R Z7644 u104 104),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z323 u8 8),Z3784,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1134,(R Z4803 u8 8),Z1134,Z1134⟩,⟨(R u101 Z1899 101),(R Z6072 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2854,Z7070,Z2854,Z2854⟩⟩,⟨⟨Z618,Z4060,Z618,Z618⟩,⟨Z1250,Z4956,Z1250,Z1250⟩,⟨(R u108 Z2256 108),(R Z6317 u104 104),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7314,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨Z787,Z4344,Z787,Z787⟩,⟨(R (R Z1472 u21 21) u30 30),(R Z5153 u56 56),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),(R Z6568 u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,⟨Z3341,(R (R (R Z7463 u47 47) u104 104) u111 111),Z3341,Z3341⟩⟩,⟨⟨Z924,Z4628,Z924,Z924⟩,⟨(R u94 Z1635 94),Z5606,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u116 Z2691 116),Z6932,(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3578,Z7675,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3642,Z7757,(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4708,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1755,Z5760,Z1755,Z1755⟩,⟨(R u101 Z2738 101),Z6973,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z405 u68 68) u104 104),Z3841,(R (R Z405 u68 68) u104 104),(R (R Z405 u68 68) u104 104)⟩,⟨(R u85 Z1176 85),(R Z4858 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6130,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2935 121),(R Z7110 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z675,Z4136,Z675,Z675⟩,⟨(R u27 Z1363 27),(R Z5052 u56 56),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u37 Z2284 37),(R Z6370 u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,Z7368,Z3158,Z3158⟩⟩,⟨⟨Z816,Z4444,Z816,Z816⟩,⟨(R u94 Z1540 94),Z5366,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨Z2573,(R Z6619 u104 104),Z2573,Z2573⟩,⟨Z3415,Z7510,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3696,(R Z7786 u128 128),(R u1 Z101 1)⟩,⟨(R u116 Z1030 116),(R Z4755 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1814,(R Z5848 u56 56),Z1814,Z1814⟩,⟨Z2792,Z7006,Z2792,Z2792⟩⟩,⟨⟨(R u10 Z475 10),Z3880,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1202,(R Z4881 u8 8),Z1202,Z1202⟩,⟨Z2122,Z6245,Z2122,Z2122⟩,⟨(R u57 Z2952 57),Z7143,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z712,Z4232,Z712,Z712⟩,⟨(R u91 Z1391 91),Z5091,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2341,Z6456,Z2341,Z2341⟩,⟨Z3211,Z7402,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z859 65),Z4516,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1560 27),(R Z5439 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2613,(R (R Z6681 u47 47) u111 111),Z2613,Z2613⟩,⟨Z3477,(R Z7543 u104 104),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u8 8) u38 38),Z3746,(R (R Z7817 u104 104) u128 128),(R (R (R Z270 u2 2) u8 8) u38 38)⟩,⟨(R u85 Z1122 85),(R Z4777 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1882 37),Z6045,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2829 u56 56),(R Z7036 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4008 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1238,(R Z4902 u8 8),Z1238,Z1238⟩,⟨(R Z2194 u44 44),Z6293,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7172 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z764,Z4296,Z764,Z764⟩,⟨(R u91 Z1423 91),Z5132,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2379,Z6545,Z2379,Z2379⟩,⟨Z3276,Z7447,Z3276,Z3276⟩⟩,⟨⟨(R Z904 u2 2),(R Z4576 u56 56),(R Z904 u2 2),(R Z904 u2 2)⟩,⟨Z1606,Z5519,Z1606,Z1606⟩,⟨(R u116 Z2677 116),Z6898,(R u116 Z2677 116),(R u116 Z2677 116)⟩,⟨Z3546,Z7650,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z335,Z3791,Z335,Z335⟩,⟨(R u94 Z1138 94),(R (R Z4809 u8 8) u56 56),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨(R u101 Z1937 101),(R (R Z6081 u47 47) u111 111),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2858,Z7076,Z2858,Z2858⟩⟩,⟨⟨Z631,Z4072,Z631,Z631⟩,⟨Z1254,Z4993,Z1254,Z1254⟩,⟨(R u108 Z2261 108),(R (R Z6329 u47 47) u111 111),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3106 57),Z7334,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z796,Z4360,Z796,Z796⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5163,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u57 Z2503 57),Z6580,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3355,(R (R Z7474 u47 47) u111 111),Z3355,Z3355⟩⟩,⟨⟨Z931,Z4648,Z931,Z931⟩,⟨Z1649,(R Z5713 u56 56),Z1649,Z1649⟩,⟨(R u116 Z2695 116),(R Z6938 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3593,(R (R Z7680 u47 47) u111 111),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3614,(R (R Z7736 u47 47) u111 111),(R u1 Z10 1)⟩,⟨Z936,Z4664,Z936,Z936⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5735,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2700,(R Z6945 u128 128),Z2700,Z2700⟩⟩,⟨⟨(R Z349 u69 69),Z3813,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1154,(R Z4828 u8 8),Z1154,Z1154⟩,⟨(R Z1957 u104 104),Z6093,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2909 u104 104) u128 128),Z7083,(R (R Z2909 u104 104) u128 128),(R (R Z2909 u104 104) u128 128)⟩⟩,⟨⟨Z643,Z4096,Z643,Z643⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4999,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2267 108),Z6339,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3123 57),Z7353,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R Z803 u8 8),Z4384,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1528 94),(R Z5187 u56 56),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨Z2541,(R Z6597 u128 128),Z2541,Z2541⟩,⟨Z3376,(R (R Z7481 u47 47) u111 111),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,Z7766,(R u65 Z67 65)⟩,⟨(R u4 Z995 4),Z4728,(R u4 Z995 4),(R u4 Z995 4)⟩,⟨Z1763,Z5773,Z1763,Z1763⟩,⟨Z2753,Z6980,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z417 1),Z3861,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1183,(R (R Z4864 u8 8) u56 56),Z1183,Z1183⟩,⟨(R u57 Z2067 57),(R (R Z6149 u47 47) u111 111),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2941 121),Z7128,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u10 Z684 10),Z4164,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1379 91),Z5062,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2307 101),(R (R Z6381 u47 47) u111 111),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3180 u30 30),(R Z7375 u104 104),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z821,Z4464,Z821,Z821⟩,⟨(R u94 Z1545 94),(R Z5399 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u116 Z2580 116),(R (R Z6625 u104 104) u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,⟨Z3445,Z7528,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3716,(R Z7795 u128 128),(R u65 Z130 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4760 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u4 Z1822 4),(R Z5869 u56 56),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2801,(R Z7013 u104 104),Z2801,Z2801⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3930,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4887 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R Z2138 u44 44),Z6258,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2973 121),(R Z7150 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z726,Z4255,Z726,Z726⟩,⟨(R u27 Z1396 27),Z5103,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2351 u38 38),(R Z6464 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3252,Z7409,Z3252,Z3252⟩⟩,⟨⟨Z883,Z4536,Z883,Z883⟩,⟨(R u27 Z1572 27),Z5466,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u116 Z2621 116),(R (R (R Z6688 u47 47) u111 111) u128 128),(R u116 Z2621 116),(R u116 Z2621 116)⟩,⟨Z3495,Z7555,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3763,(R Z7841 u128 128),(R Z295 u69 69)⟩,⟨(R u85 Z1127 85),(R Z4789 u8 8),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z1890 101),Z6062,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2837,Z7059,Z2837,Z2837⟩⟩,⟨⟨(R u4 Z570 4),(R Z4028 u8 8),(R u4 Z570 4),(R u4 Z570 4)⟩,⟨Z1243,Z4914,Z1243,Z1243⟩,⟨(R Z2222 u111 111),Z6303,(R Z2222 u111 111),(R Z2222 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7302 u47 47) u111 111),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z776 u111 111),Z4312,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u91 Z1428 91),Z5140,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,(R (R Z6551 u47 47) u111 111),Z2450,Z2450⟩,⟨(R Z3289 u56 56),(R Z7453 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z910,Z4596,Z910,Z910⟩,⟨Z1626,Z5584,Z1626,Z1626⟩,⟨(R u116 Z2682 116),Z6920,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3568,Z7658,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3620,(R Z7742 u104 104),(R (R u1 Z18 1) u2 2)⟩,⟨(R u27 Z947 27),(R Z4680 u56 56),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5743 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u37 Z2712 37),(R Z6951 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z382,Z3820,Z382,Z382⟩,⟨Z1158,(R Z4846 u8 8),Z1158,Z1158⟩,⟨(R u37 Z1962 37),(R Z6100 u128 128),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2926 57),Z7089,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z666 u69 69),(R Z4108 u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1307,Z5010,Z1307,Z1307⟩,⟨(R u108 Z2271 108),Z6353,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3138 121),Z7359,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z809,Z4412,Z809,Z809⟩,⟨(R u94 Z1533 94),Z5191,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2560,(R Z6607 u104 104),Z2560,Z2560⟩,⟨Z3384,(R Z7488 u128 128),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z88,Z3668,(R (R (R Z7771 u47 47) u104 104) u111 111),Z88⟩,⟨(R u4 Z1006 4),(R Z4735 u8 8),(R u4 Z1006 4),(R u4 Z1006 4)⟩,⟨Z1775,(R Z5784 u56 56),Z1775,Z1775⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6996 u47 47) u111 111),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R Z455 u74 74),Z3868,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1188 85),(R Z4869 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2096 121),Z6162,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2945 121),Z7134,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z699,Z4180,Z699,Z699⟩,⟨(R u91 Z1383 91),Z5077,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2322 101),Z6394,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3193 94),Z7386,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z825,Z4480,Z825,Z825⟩,⟨(R u94 Z1549 94),(R Z5413 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2584,(R (R Z6653 u47 47) u111 111),Z2584,Z2584⟩,⟨Z3462,Z7533,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u2 2) 4) u8 8),Z3722,(R Z7806 u104 104),(R (R u4 (R Z164 u2 2) 4) u8 8)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4764 u8 8) u56 56),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u108 Z1846 108),Z5906,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2805,Z7025,Z2805,Z2805⟩⟩,⟨⟨(R u27 Z522 27),(R Z3984 u8 8),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1231,(R Z4892 u8 8),Z1231,Z1231⟩,⟨(R u108 Z2154 108),(R Z6264 u104 104),(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R u121 Z2977 121),Z7161,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z749 u47 47),Z4268,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u27 Z1400 27),Z5114,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2367,(R (R Z6473 u47 47) u111 111),Z2367,Z2367⟩,⟨(R (R Z3262 u111 111) u128 128),(R Z7426 u104 104),(R (R Z3262 u111 111) u128 128),(R (R Z3262 u111 111) u128 128)⟩⟩,⟨⟨Z888,Z4552,Z888,Z888⟩,⟨(R u91 Z1586 91),Z5479,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u116 Z2630 116),Z6887,(R u116 Z2630 116),(R u116 Z2630 116)⟩,⟨Z3515,(R (R (R Z7560 u47 47) u111 111) u128 128),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z300,Z3778,(R (R (R Z7848 u47 47) u111 111) u128 128),Z300⟩,⟨(R u85 Z1131 85),(R Z4797 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u101 Z1895 101),Z6067,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2850,Z7066,Z2850,Z2850⟩⟩,⟨⟨(R u108 Z598 108),(R Z4044 u8 8),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1247,Z4940,Z1247,Z1247⟩,⟨(R u108 Z2253 108),Z6311,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7310,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨Z781,Z4328,Z781,Z781⟩,⟨(R (R Z1468 u21 21) u30 30),Z5146,(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨(R (R Z2460 u44 44) u47 47),(R Z6565 u128 128),(R (R Z2460 u44 44) u47 47),(R (R Z2460 u44 44) u47 47)⟩,⟨Z3322,Z7459,Z3322,Z3322⟩⟩,⟨⟨Z921,Z4612,Z921,Z921⟩,⟨Z1631,Z5595,Z1631,Z1631⟩,⟨(R u116 Z2687 116),Z6926,(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3574,(R Z7664 u104 104),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,(R (R Z7747 u104 104) u128 128),(R u65 Z23 65)⟩,⟨(R u91 Z967 91),(R Z4696 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1734 u2 2) u38 38),Z5750,(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨(R u101 Z2732 101),Z6957,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z402 u68 68) u104 104),Z3833,(R (R Z402 u68 68) u104 104),(R (R Z402 u68 68) u104 104)⟩,⟨(R Z1170 u21 21),(R (R Z4855 u8 8) u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1996 101),Z6112,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2932 121),(R Z7094 u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z671,Z4128,Z671,Z671⟩,⟨(R u94 Z1351 94),Z5040,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u108 Z2275 108),Z6365,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3149 121),Z7364,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z813,Z4432,Z813,Z813⟩,⟨(R u94 Z1537 94),Z5340,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u116 Z2568 116),(R (R (R Z6611 u47 47) u104 104) u111 111),(R u116 Z2568 116),(R u116 Z2568 116)⟩,⟨Z3390,Z7506,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3691,(R (R Z7782 u47 47) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u116 Z1022 116),(R Z4752 u8 8),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1799,Z5788,Z1799,Z1799⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7001 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z469 10),Z3876,(R u10 Z469 10),(R u10 Z469 10)⟩,⟨Z1194,(R Z4874 u8 8),Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z6233,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2949 57),Z7139,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z706,Z4212,Z706,Z706⟩,⟨(R u91 Z1388 91),Z5085,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2332,Z6453,Z2332,Z2332⟩,⟨(R u94 Z3203 94),Z7395,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z829,Z4504,Z829,Z829⟩,⟨(R u27 Z1554 27),(R Z5427 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2592,Z6666,Z2592,Z2592⟩,⟨Z3470,(R Z7538 u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3742,(R (R (R (R Z7811 u47 47) u104 104) u111 111) u128 128),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1111,(R Z4768 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1879 37),Z6042,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,(R (R (R Z7030 u47 47) u111 111) u128 128),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z550 91),(R Z3996 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1235,(R (R Z4899 u8 8) u56 56),Z1235,Z1235⟩,⟨(R Z2168 u74 74),(R (R Z6276 u47 47) u111 111),(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨(R u121 Z2981 121),(R (R (R Z7166 u47 47) u111 111) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z755,Z4284,Z755,Z755⟩,⟨(R u27 Z1404 27),Z5128,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2376,Z6536,Z2376,Z2376⟩,⟨Z3270,Z7432,Z3270,Z3270⟩⟩,⟨⟨Z896,Z4564,Z896,Z896⟩,⟨(R u91 Z1596 91),Z5506,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2674 116),(R Z6893 u104 104),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3539,Z7646,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R Z324 u8 8),Z3786,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u94 Z1135 94),(R Z4804 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u101 Z1901 101),Z6077,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2855,Z7072,Z2855,Z2855⟩⟩,⟨⟨Z619,Z4063,Z619,Z619⟩,⟨Z1251,Z4960,Z1251,Z1251⟩,⟨(R u108 Z2258 108),(R Z6318 u104 104),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u116 (R u108 Z3092 108) 116),(R (R Z7315 u47 47) u111 111),(R u116 (R u108 Z3092 108) 116),(R u116 (R u108 Z3092 108) 116)⟩⟩,⟨⟨Z789,Z4348,Z789,Z789⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5155,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u57 Z2490 57),(R Z6570 u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3351,(R Z7465 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z926,(R Z4636 u56 56),Z926,Z926⟩,⟨Z1640,Z5616,Z1640,Z1640⟩,⟨(R u116 Z2692 116),Z6934,(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3579,Z7676,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3644,(R Z7758 u128 128),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),(R Z4712 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1759,Z5767,Z1759,Z1759⟩,⟨(R u101 Z2740 101),(R Z6974 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨(R u85 Z1177 85),(R Z4859 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6132,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2936 121),Z7112,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u10 Z676 10),Z4140,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1364 27),Z5054,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u37 Z2285 37),(R Z6371 u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3160,(R Z7369 u128 128),Z3160,Z3160⟩⟩,⟨⟨Z817,Z4448,Z817,Z817⟩,⟨(R u94 Z1541 94),(R Z5369 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2574,(R Z6620 u104 104),Z2574,Z2574⟩,⟨Z3417,Z7522,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3707,(R (R Z7788 u47 47) u111 111),(R u65 Z125 65)⟩,⟨(R u116 Z1033 116),(R Z4756 u8 8),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1815,(R Z5849 u56 56),Z1815,Z1815⟩,⟨Z2793,Z7007,Z2793,Z2793⟩⟩,⟨⟨(R u10 Z478 10),Z3881,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1203,(R Z4883 u8 8),Z1203,Z1203⟩,⟨(R u10 Z2126 10),Z6247,(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u57 Z2953 57),(R Z7144 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4240 u56 56),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u91 Z1392 91),Z5093,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2342,Z6458,Z2342,Z2342⟩,⟨Z3213,(R Z7403 u104 104),Z3213,Z3213⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4520,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u27 Z1564 27),(R Z5460 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2615 u52 52),(R (R Z6682 u47 47) u111 111),(R Z2615 u52 52),(R Z2615 u52 52)⟩,⟨Z3479,(R Z7544 u104 104),Z3479,Z3479⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z3749,(R (R Z7834 u47 47) u111 111),(R (R Z272 u2 2) u38 38)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4778 u8 8),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u37 Z1883 37),Z6046,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2830 u56 56),Z7053,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4012 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1239,(R Z4903 u8 8),Z1239,Z1239⟩,⟨(R (R Z2195 u44 44) u47 47),Z6294,(R (R Z2195 u44 44) u47 47),(R (R Z2195 u44 44) u47 47)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7293,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z772 u111 111),(R Z4299 u56 56),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u91 Z1424 91),Z5133,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2380,Z6546,Z2380,Z2380⟩,⟨Z3277,(R (R Z7448 u47 47) u111 111),Z3277,Z3277⟩⟩,⟨⟨(R Z906 u2 2),Z4580,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1614,Z5529,Z1614,Z1614⟩,⟨(R u116 Z2678 116),Z6899,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3550,(R Z7652 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z336,Z3792,Z336,Z336⟩,⟨(R u94 Z1139 94),(R Z4810 u8 8),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨(R u101 Z1938 101),(R (R Z6082 u47 47) u111 111),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u116 Z2886 116),(R (R Z7077 u47 47) u111 111),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨Z634,Z4076,Z634,Z634⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4994,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2262 108),(R (R Z6330 u47 47) u111 111),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3111 57),(R Z7335 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z798 u8 8),Z4364,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1483 94),(R Z5174 u56 56),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u121 Z2516 121),(R (R Z6582 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3359,Z7476,Z3359,Z3359⟩⟩,⟨⟨Z932,Z4652,Z932,Z932⟩,⟨(R Z1657 u128 128),Z5715,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u116 Z2696 116),Z6940,(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3594,(R (R (R Z7681 u47 47) u111 111) u128 128),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3615,Z7738,(R u1 Z11 1)⟩,⟨(R u27 Z938 27),Z4668,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z5736,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u37 Z2703 37),Z6947,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R Z350 u69 69),Z3816,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1155,(R (R Z4834 u8 8) u56 56),Z1155,Z1155⟩,⟨Z1958,Z6094,Z1958,Z1958⟩,⟨(R u57 Z2915 57),Z7085,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z648,Z4100,Z648,Z648⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5000,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2268 108),Z6341,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3132 121),(R Z7354 u104 104),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z805,Z4388,Z805,Z805⟩,⟨(R u94 Z1529 94),(R Z5188 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2547,(R Z6598 u128 128),Z2547,Z2547⟩,⟨Z3378,(R (R (R Z7482 u47 47) u111 111) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R Z7767 u128 128),(R u65 Z68 65)⟩,⟨Z1000,Z4732,Z1000,Z1000⟩,⟨Z1765,Z5778,Z1765,Z1765⟩,⟨Z2758,Z6992,Z2758,Z2758⟩⟩,⟨⟨(R u65 Z443 65),Z3862,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1184,(R Z4865 u8 8),Z1184,Z1184⟩,⟨(R u57 Z2070 57),(R (R Z6150 u47 47) u111 111),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2942 121),(R Z7129 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z686,Z4168,Z686,Z686⟩,⟨(R u91 Z1380 91),Z5072,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u101 Z2310 101),(R (R Z6382 u47 47) u111 111),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3181 u30 30),(R (R Z7376 u104 104) u128 128),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z822,Z4468,Z822,Z822⟩,⟨(R u94 Z1546 94),Z5400,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u116 Z2581 116),(R (R Z6626 u104 104) u128 128),(R u116 Z2581 116),(R u116 Z2581 116)⟩,⟨Z3446,Z7529,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3718,(R Z7796 u128 128),(R u4 Z161 4)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4761 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u4 Z1825 4),(R Z5870 u56 56),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2802,(R (R Z7015 u104 104) u128 128),Z2802,Z2802⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),(R Z3976 u8 8),(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4888 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2144 108),Z6260,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2974 121),(R (R Z7151 u104 104) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z729,Z4256,Z729,Z729⟩,⟨(R u27 Z1397 27),(R Z5111 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2353 u38 38),Z6469,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R (R Z3258 u111 111) u128 128),(R Z7410 u128 128),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩⟩,⟨⟨Z884,(R Z4540 u56 56),Z884,Z884⟩,⟨(R u91 Z1580 91),(R Z5469 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2623 116),Z6702,(R u116 Z2623 116),(R u116 Z2623 116)⟩,⟨Z3508,(R Z7556 u128 128),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3764,(R Z7842 u128 128),(R Z296 u69 69)⟩,⟨(R u85 Z1128 85),(R Z4791 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u101 Z1891 101),Z6064,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2839,(R Z7060 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u10 (R u4 Z576 4) 10),(R Z4032 u8 8),(R u10 (R u4 Z576 4) 10),(R u10 (R u4 Z576 4) 10)⟩,⟨Z1244,(R Z4917 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2250 108),Z6304,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7304,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z777,Z4316,Z777,Z777⟩,⟨(R u91 Z1429 91),Z5141,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,(R (R Z6552 u47 47) u111 111),Z2451,Z2451⟩,⟨Z3317,Z7455,Z3317,Z3317⟩⟩,⟨⟨Z911,Z4600,Z911,Z911⟩,⟨(R Z1627 u30 30),Z5588,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u116 Z2684 116),Z6922,(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3569,(R Z7659 u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R (R (R Z7743 u47 47) u104 104) u111 111),(R u65 Z19 65)⟩,⟨(R u27 Z951 27),Z4684,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5747 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2714 37),Z6953,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z387,Z3823,Z387,Z387⟩,⟨Z1167,(R Z4847 u8 8),Z1167,Z1167⟩,⟨(R u37 Z1970 37),Z6106,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2929 57),(R (R Z7090 u47 47) u111 111),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4112,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1329 u30 30),Z5011,(R Z1329 u30 30),(R Z1329 u30 30)⟩,⟨(R u108 Z2272 108),Z6355,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3142 121),Z7360,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z810,Z4416,Z810,Z810⟩,⟨(R u94 Z1534 94),Z5192,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R Z2562 u52 52),(R Z6608 u104 104),(R Z2562 u52 52),(R Z2562 u52 52)⟩,⟨Z3385,Z7502,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3670,(R Z7773 u104 104),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1011 u52 52),(R Z4740 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1787,(R Z5785 u56 56),Z1787,Z1787⟩,⟨(R (R Z2776 u38 38) u56 56),Z6998,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u10 Z460 10),Z3873,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨(R u85 Z1189 85),(R Z4870 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2100 121),Z6164,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2946,Z7135,Z2946,Z2946⟩⟩,⟨⟨(R u94 Z700 94),Z4184,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u91 Z1384 91),Z5078,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2325 u111 111),Z6395,(R Z2325 u111 111),(R Z2325 u111 111)⟩,⟨(R u94 Z3194 94),(R Z7387 u128 128),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z826,Z4488,Z826,Z826⟩,⟨(R u94 Z1550 94),Z5415,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨Z2585,(R (R Z6654 u47 47) u111 111),Z2585,Z2585⟩,⟨Z3463,(R (R Z7534 u47 47) u111 111),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z3724,(R (R Z7807 u104 104) u128 128),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,⟨Z1095,(R Z4765 u8 8),Z1095,Z1095⟩,⟨(R u116 Z1847 116),Z6030,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2806,(R Z7026 u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u27 Z531 27),(R Z3988 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1232,(R (R Z4894 u8 8) u56 56),Z1232,Z1232⟩,⟨(R u108 Z2155 108),Z6269,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),(R Z7162 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z750 u47 47),Z4272,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R u27 Z1401 27),Z5115,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2368,(R (R Z6474 u47 47) u111 111),Z2368,Z2368⟩,⟨Z3265,Z7428,Z3265,Z3265⟩⟩,⟨⟨Z890,Z4556,Z890,Z890⟩,⟨(R u91 Z1590 91),(R Z5490 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2632,Z6889,Z2632,Z2632⟩,⟨Z3528,Z7564,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z321 u8 8),Z3780,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u94 Z1132 94),(R Z4801 u8 8),(R u94 Z1132 94),(R u94 Z1132 94)⟩,⟨(R u101 Z1896 101),Z6068,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2852,(R Z7067 u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u108 Z610 108),(R Z4048 u8 8),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1248,Z4946,Z1248,Z1248⟩,⟨(R u108 Z2254 108),Z6312,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3074 u52 52),Z7311,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z783,Z4332,Z783,Z783⟩,⟨(R (R Z1469 u21 21) u30 30),Z5147,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2461 u44 44),(R Z6566 u128 128),(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3327,(R Z7460 u128 128),Z3327,Z3327⟩⟩,⟨⟨Z922,Z4616,Z922,Z922⟩,⟨(R Z1632 u30 30),Z5596,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u116 Z2688 116),(R (R Z6927 u47 47) u111 111),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3575,(R Z7665 u104 104),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3639,(R (R Z7754 u47 47) u111 111),(R u65 Z25 65)⟩,⟨(R u91 Z971 91),Z4700,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R Z1735 u2 2) u38 38),Z5751,(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u101 Z2734 101),(R Z6958 u128 128),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z403 u104 104),Z3835,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1173,(R Z4856 u8 8),Z1173,Z1173⟩,⟨(R u101 Z1997 101),Z6114,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2933 121),Z7108,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u10 Z672 10),Z4131,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1357 u74 74),Z5041,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2276,Z6366,Z2276,Z2276⟩,⟨(R u121 Z3150 121),(R (R Z7365 u47 47) u111 111),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z814,Z4436,Z814,Z814⟩,⟨(R u94 Z1538 94),Z5342,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u116 Z2570 116),(R (R (R Z6612 u47 47) u104 104) u111 111),(R u116 Z2570 116),(R u116 Z2570 116)⟩,⟨Z3412,(R (R Z7507 u47 47) u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3692,Z7784,(R u1 Z99 1)⟩,⟨Z1026,(R Z4753 u8 8),Z1026,Z1026⟩,⟨Z1812,Z5829,Z1812,Z1812⟩,⟨Z2781,Z7003,Z2781,Z2781⟩⟩,⟨⟨(R u10 Z471 10),Z3877,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1199,(R Z4876 u8 8),Z1199,Z1199⟩,⟨Z2112,Z6237,Z2112,Z2112⟩,⟨(R u57 Z2950 57),(R (R Z7140 u47 47) u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 Z707 94),Z4220,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u91 Z1389 91),Z5086,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2335,Z6454,Z2335,Z2335⟩,⟨(R u94 Z3204 94),Z7399,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z830,Z4508,Z830,Z830⟩,⟨(R u27 Z1558 27),Z5429,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2594,(R Z6672 u128 128),Z2594,Z2594⟩,⟨Z3472,(R Z7540 u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z247,Z3743,(R Z7815 u104 104),Z247⟩,⟨Z1114,(R Z4769 u8 8),Z1114,Z1114⟩,⟨(R u37 Z1880 37),Z6043,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2827 u56 56),Z7034,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4000 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1236,(R (R Z4900 u8 8) u56 56),Z1236,Z1236⟩,⟨Z2170,Z6282,Z2170,Z2170⟩,⟨(R u121 Z2982 121),Z7170,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z758,Z4288,Z758,Z758⟩,⟨(R u91 Z1421 91),Z5129,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2377,(R Z6538 u104 104),Z2377,Z2377⟩,⟨Z3271,Z7444,Z3271,Z3271⟩⟩,⟨⟨Z898,Z4568,Z898,Z898⟩,⟨(R u91 Z1597 91),Z5507,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 Z2675 116),Z6895,(R u116 Z2675 116),(R u116 Z2675 116)⟩,⟨Z3540,(R (R Z7647 u47 47) u111 111),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z332,Z3787,Z332,Z332⟩,⟨(R u94 Z1136 94),(R Z4806 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6078,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2856,Z7073,Z2856,Z2856⟩⟩,⟨⟨Z621,Z4064,Z621,Z621⟩,⟨Z1252,Z4979,Z1252,Z1252⟩,⟨(R u108 Z2259 108),(R Z6319 u104 104),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u116 (R u108 Z3098 108) 116),Z7317,(R u116 (R u108 Z3098 108) 116),(R u116 (R u108 Z3098 108) 116)⟩⟩,⟨⟨Z790,(R Z4355 u56 56),Z790,Z790⟩,⟨(R u94 Z1476 94),Z5156,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u57 Z2497 57),(R Z6572 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3352,(R Z7466 u104 104),Z3352,Z3352⟩⟩,⟨⟨Z929,Z4640,Z929,Z929⟩,⟨(R u94 Z1644 94),Z5671,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u116 Z2693 116),Z6936,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3589,(R Z7677 u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3645,(R (R Z7760 u47 47) u111 111),(R u65 Z32 65)⟩,⟨Z985,(R Z4716 u56 56),Z985,Z985⟩,⟨Z1760,Z5769,Z1760,Z1760⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6976,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),Z3858,(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u85 Z1178 85),(R Z4861 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6138 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2938 121),(R (R Z7113 u47 47) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u10 Z678 10),Z4148,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1368 27),Z5055,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u37 Z2294 37),(R Z6372 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3166,(R Z7371 u104 104),Z3166,Z3166⟩⟩,⟨⟨Z818,Z4452,Z818,Z818⟩,⟨(R u94 Z1542 94),Z5371,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2577,(R Z6622 u104 104),Z2577,Z2577⟩,⟨Z3420,(R Z7523 u104 104),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3708,(R (R Z7789 u47 47) u111 111),(R u65 Z126 65)⟩,⟨(R Z1036 u68 68),(R Z4757 u8 8),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨Z1817,Z5850,Z1817,Z1817⟩,⟨Z2794,(R Z7008 u128 128),Z2794,Z2794⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3883,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨Z1206,(R Z4884 u8 8),Z1206,Z1206⟩,⟨Z2134,Z6248,Z2134,Z2134⟩,⟨(R u57 Z2954 57),(R Z7146 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u94 Z717 94),Z4244,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u91 Z1393 91),Z5095,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2345,(R Z6461 u104 104),Z2345,Z2345⟩,⟨Z3220,Z7405,Z3220,Z3220⟩⟩,⟨⟨(R u65 Z866 65),Z4524,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u27 Z1565 27),Z5461,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2616 u52 52),(R (R (R Z6685 u47 47) u111 111) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3483,(R (R Z7545 u104 104) u128 128),Z3483,Z3483⟩⟩⟩,⟨⟨⟨Z287,Z3756,(R (R Z7835 u47 47) u111 111),Z287⟩,⟨(R u85 Z1124 85),(R Z4781 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u37 Z1885 37),Z6047,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2831 u56 56),Z7054,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z560,(R Z4016 u8 8),Z560,Z560⟩,⟨Z1240,Z4906,Z1240,Z1240⟩,⟨(R u108 Z2198 108),Z6295,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7297,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z773 u111 111),(R Z4300 u56 56),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u91 Z1425 91),Z5135,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2381,Z6547,Z2381,Z2381⟩,⟨Z3280,Z7450,Z3280,Z3280⟩⟩,⟨⟨(R Z907 u2 2),Z4584,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨Z1615,Z5550,Z1615,Z1615⟩,⟨(R u116 Z2679 116),(R Z6900 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3551,Z7654,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z346,Z3805,Z346,Z346⟩,⟨Z1140,(R Z4811 u8 8),Z1140,Z1140⟩,⟨(R u101 Z1939 101),(R (R Z6083 u47 47) u111 111),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2889,Z7079,Z2889,Z2889⟩⟩,⟨⟨Z639,Z4080,Z639,Z639⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4995,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2263 108),(R (R Z6332 u47 47) u111 111),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3112 57),Z7337,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4368,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1487 85),Z5175,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u121 Z2525 121),(R (R Z6584 u47 47) u111 111),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3372,Z7477,Z3372,Z3372⟩⟩,⟨⟨Z933,(R Z4657 u56 56),Z933,Z933⟩,⟨Z1659,Z5716,Z1659,Z1659⟩,⟨(R u116 Z2697 116),(R (R Z6941 u47 47) u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3595,Z7685,Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40070 ok40070)
