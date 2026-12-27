import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s32606 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342663) (lf 693635710502256660) (lf 57349)) (node (lf 125906229436579) (lf 1080981567642140758) (lf 125906229436579) (lf 125906229436579)) (node (lf 876623) (lf 8264916051025648255006) (lf 876623) (lf 876623)) (node (lf 132507192058031) (lf 1062947929356861476) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 92919001325701) (lf 13087473688) (lf 990876586591354906) (lf 92919001325701)) (node (lf 96768634421388) (lf 117658348077086) (lf 96768634421388) (lf 96768634421388)) (node (lf 15101255881) (lf 9372080988917983051816) (lf 15101255881) (lf 15101255881)) (node (lf 16980549845) (lf 8781280757807751200776) (lf 16980549845) (lf 16980549845))) (node (node (lf 7822230220957885309074) (lf 1080949681804935196) (lf 129757136912476) (lf 7822230220957885309074)) (node (lf 93091568025198314593337364) (lf 15436677222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332690001951) (lf 8412724209487914467392) (lf 53332690001951) (lf 53332690001951)) (node (lf 9445881521099734106334) (lf 8707854069482969071624) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 51129237020685) (lf 1144013270727770164) (lf 51129237020685) (lf 51129237020685)) (node (lf 33539064438813) (lf 8412471988117571960860) (lf 33539064438813) (lf 33539064438813)) (node (lf 6913040425) (lf 990866692798906376) (lf 6913040425) (lf 6913040425)) (node (lf 3326217) (lf 8781641047976964751372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3293533) (lf 9932603412) (lf 1204363)) (node (lf 6912598055) (lf 1144037463741677664) (lf 6912598055) (lf 6912598055)) (node (lf 1679501) (lf 8855211866882985787432) (lf 1679501) (lf 1679501)) (node (lf 8657969261) (lf 17180917811) (lf 8657969261) (lf 8657969261))) (node (node (lf 1206980094170578948) (lf 1638539) (lf 11006345252) (lf 1206980094170578948)) (node (lf 131404458745999) (lf 136350717116456) (lf 131404458745999) (lf 131404458745999)) (node (lf 1008923978503880856) (lf 9298023798844391161900) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 17249018101) (lf 6493920521460625080328) (lf 17249018101) (lf 17249018101))) (node (node (lf 14429642887) (lf 774711504212951080) (lf 8781641067768174051376) (lf 14429642887)) (node (lf 1564851) (lf 136354743648356) (lf 1564851) (lf 1564851)) (node (lf 1144037465621446814) (lf 1080989268317175908) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70926889590897) (lf 8117234002149041668108) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 2080563215) (lf 963875882702389312) (lf 2080563215) (lf 2080563215)) (node (lf 4362592287) (lf 900815593455075356) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 98415686500364) (lf 16040960235) (lf 16040960235)) (node (lf 3375385) (lf 8707529813608332689422) (lf 3375385) (lf 3375385)))) (node (node (node (lf 172037) (lf 3342701) (lf 999880487445512212) (lf 172037)) (node (lf 3825541157) (lf 1144046256076603504) (lf 3825541157) (lf 3825541157)) (node (lf 16107798728) (lf 8412580081105698816040) (lf 16107798728) (lf 16107798728)) (node (lf 2023669) (lf 120958292295750) (lf 2023669) (lf 2023669))) (node (node (lf 95667109314694) (lf 17046790270) (lf 990882084149575716) (lf 95667109314694)) (node (lf 11216124826914795126824) (lf 105564793733166) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846151899) (lf 9150620983040286703660) (lf 16846151899) (lf 16846151899)) (node (lf 16846250171) (lf 8781343808202534502408) (lf 16846250171) (lf 16846250171))) (node (node (lf 85231410240267290920763402) (lf 1144006673658003496) (lf 1153051255569743942) (lf 85231410240267290920763402)) (node (lf 4362543129) (lf 8412471985918548705304) (lf 4362543129) (lf 4362543129)) (node (lf 17248821469) (lf 8855473106447699329120) (lf 17248821469) (lf 17248821469)) (node (lf 141304358969585) (lf 6493992581253686394892) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8191210140077751713934) (lf 117661167083606) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325151) (lf 8855301932278463594524) (lf 17114325151) (lf 17114325151)) (node (lf 132507057873125) (lf 1112485874513608718) (lf 132507057873125) (lf 132507057873125)) (node (lf 3211569) (lf 96766553096206) (lf 3211569) (lf 3211569)))) (node (node (node (lf 9597689991) (lf 3539321) (lf 8191093043734633545754) (lf 9597689991)) (node (lf 828759099802157192) (lf 86871887822876) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 12544308438262509879316) (lf 8486511172588747358248) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2007157) (lf 1071986465699643500) (lf 2007157) (lf 2007157))) (node (node (lf 83418980732527781374738436) (lf 1134990678310223896) (lf 122057602613296) (lf 83418980732527781374738436)) (node (lf 1080969475564880044) (lf 126456320278586) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123709890977949) (lf 1026930678283665460) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653533) (lf 129751499767816) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1946378253) (lf 1080959577409585198) (lf 1946378253) (lf 1946378253)) (node (lf 1531963) (lf 6641539521041959993372) (lf 1531963) (lf 1531963)) (node (lf 134706081079461) (lf 9298240003512342544486) (lf 134706081079461) (lf 134706081079461)) (node (lf 9482770506747171569856) (lf 792710504929165324) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 1297089473536032792) (lf 963886877818667092) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 140750441922736) (lf 8412724189696705167388) (lf 140750441922736) (lf 140750441922736)) (node (lf 9298226494919463764140) (lf 999897533499818004) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3326269) (lf 999877188910628878) (lf 3326269) (lf 3326269))))) (node (node (node (node (lf 286727) (lf 3260747) (lf 8707556838504631844884) (lf 286727)) (node (lf 125906229469349) (lf 1144031962425442390) (lf 125906229469349) (lf 125906229469349)) (node (lf 1679555) (lf 900825489194090526) (lf 1679555) (lf 1679555)) (node (lf 1144046262788374758) (lf 12013928496) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 900812293645844612) (lf 13087522846) (lf 999883785980395546) (lf 900812293645844612)) (node (lf 129753983254668) (lf 139648580960286) (lf 129753983254668) (lf 129753983254668)) (node (lf 14430052505) (lf 8486285994806401679404) (lf 14430052505) (lf 14430052505)) (node (lf 16443416757) (lf 6051171642093026263048) (lf 16443416757) (lf 16443416757))) (node (node (lf 2080579607) (lf 837756401438113822) (lf 130856782774366) (lf 2080579607)) (node (lf 134702322458773) (lf 17047289982) (lf 134702322458773) (lf 134702322458773)) (node (lf 69825364418591) (lf 9371954901322555981888) (lf 69825364418591) (lf 69825364418591)) (node (lf 9408965512754617893054) (lf 8781650052977196253192) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 121506572230805) (lf 109964250529850) (lf 121506572230805) (lf 121506572230805)) (node (lf 35738221977629) (lf 9297915703657241051164) (lf 35738221977629) (lf 35738221977629)) (node (lf 8121098341) (lf 1062947927477813256) (lf 8121098341) (lf 8121098341)) (node (lf 3260685) (lf 9445732841830971326476) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3277151) (lf 129752305074196) (lf 1597587)) (node (lf 15503532199) (lf 1080989267981631588) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 900815594260381736) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363565) (lf 98418102419504) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 112711552966797) (lf 14362894422) (lf 129753378816036) (lf 112711552966797)) (node (lf 1071961176731410574) (lf 98967589650476) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1117015867118911640) (lf 1117002670294368300) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 2056315) (lf 8191020976244990836744) (lf 2056315) (lf 2056315))) (node (node (lf 1677893641) (lf 878307491728326696) (lf 120952453644348) (lf 1677893641)) (node (lf 1564823) (lf 136354877866086) (lf 1564823) (lf 1564823)) (node (lf 6510338141) (lf 1117019164847833190) (lf 6510338141) (lf 6510338141)) (node (lf 70926889525313) (lf 9445399575458545303564) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 87421577519247) (lf 1026927930309902400) (lf 87421577519247) (lf 87421577519247)) (node (lf 4228243487) (lf 9371729701549977747484) (lf 4228243487) (lf 4228243487)) (node (lf 16846282987) (lf 1112511163147206668) (lf 16846282987) (lf 16846282987)) (node (lf 3195163) (lf 6493947546356924235790) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11074084997) (lf 3285391) (lf 8191345242015231868948) (lf 11074084997)) (node (lf 97318121824421) (lf 1144050654123114616) (lf 97318121824421) (lf 97318121824421)) (node (lf 14430150867) (lf 9371810772940340330536) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 135805524607046) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 774702708119928856) (lf 8191345250811324891172) (lf 1812111379)) (node (lf 106114751783085) (lf 136351119769646) (lf 106114751783085) (lf 106114751783085)) (node (lf 9224371956933029675162) (lf 8264952088618760306734) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 70926889607261) (lf 738665109706276872) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 102815008792731) (lf 1008900883859898412) (lf 9445732885811436437596) (lf 102815008792731)) (node (lf 8120639513) (lf 6420241640352802766872) (lf 8120639513) (lf 8120639513)) (node (lf 15504023779) (lf 9372026976508780085344) (lf 15504023779) (lf 15504023779)) (node (lf 141304358772929) (lf 8191093036038052151308) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 4362330137) (lf 125357748478052) (lf 4362330137) (lf 4362330137)) (node (lf 8657575999) (lf 1026930676673052700) (lf 8657575999) (lf 8657575999)) (node (lf 130307900350637) (lf 1062947927880466446) (lf 130307900350637) (lf 130307900350637)) (node (lf 3375413) (lf 122055320911886) (lf 3375413) (lf 3375413)))) (node (node (node (lf 11208351879) (lf 3391869) (lf 10335256602) (lf 11208351879)) (node (lf 59926672416805) (lf 13423050780) (lf 59926672416805) (lf 59926672416805)) (node (lf 16443482325) (lf 9371954888128416448552) (lf 16443482325) (lf 16443482325)) (node (lf 8121131061) (lf 1153057310265835630) (lf 8121131061) (lf 8121131061))) (node (node (lf 86321931657363) (lf 711654512359882780) (lf 573500) (lf 86321931657363)) (node (lf 434227) (lf 13423345728) (lf 434227) (lf 434227)) (node (lf 139103322218701) (lf 9298185932829023305780) (lf 139103322218701) (lf 139103322218701)) (node (lf 1153060609606975708) (lf 8117360100739585015816) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 33537051025429) (lf 954862086377865268) (lf 33537051025429) (lf 33537051025429)) (node (lf 11585104751532957909018) (lf 8412426952121298173980) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 134155788370084) (lf 9372081028500401651824) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227907) (lf 8781442889593360089100) (lf 3227907) (lf 3227907))) (node (node (lf 29140078370853) (lf 1035944471856726100) (lf 29140078370853) (lf 29140078370853)) (node (lf 1859779) (lf 8486529180390187106332) (lf 1859779) (lf 1859779)) (node (lf 62129856929839) (lf 1153057304226037780) (lf 62129856929839) (lf 62129856929839)) (node (lf 3522881) (lf 8707854072781503954958) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138821) (lf 3490133) (lf 738671706776043540) (lf 1138821)) (node (lf 6641602578041397330052) (lf 1035951072684589152) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794243) (lf 9371954882630858309662) (lf 1794243) (lf 1794243)) (node (lf 1144045712696983726) (lf 1466438) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 106507) (lf 13087637548) (lf 8191345245313766752282) (lf 106507)) (node (lf 61026184060943) (lf 102265856147496) (lf 61026184060943) (lf 61026184060943)) (node (lf 16711852233) (lf 9297969755648862617644) (lf 16711852233) (lf 16711852233)) (node (lf 974951) (lf 639585918575034376) (lf 974951) (lf 974951))) (node (node (lf 10268893331) (lf 963857191004717086) (lf 140753461313646) (lf 10268893331)) (node (lf 1098977826827436180) (lf 139652339056726) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123710025195679) (lf 9372026958916594040896) (lf 123710025195679) (lf 123710025195679)) (node (lf 70927023841377) (lf 9445804897225986129928) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 990878240020267148) (lf 1035930178205564986) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 68723570810925) (lf 8264916049926136627228) (lf 68723570810925) (lf 68723570810925)) (node (lf 1621357445350457384) (lf 806225706555179020) (lf 1621357445350457384) (lf 1621357445350457384)) (node (lf 3211535) (lf 5682263785514463297550) (lf 3211535) (lf 3211535)))) (node (node (node (lf 872488965) (lf 3440993) (lf 8117360107336654782484) (lf 872488965)) (node (lf 15503581351) (lf 1135032463510175844) (lf 15503581351) (lf 15503581351)) (node (lf 6375989263) (lf 9150368779262130241576) (lf 6375989263) (lf 6375989263)) (node (lf 141303419363505) (lf 1062947930162167856) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 918828892453707914) (lf 15302418532) (lf 8117360116132747804708) (lf 918828892453707914)) (node (lf 26941189365801) (lf 116559775957036) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 8855446056262632734764) (lf 6241869851) (lf 6241869851)) (node (lf 8255266875) (lf 6051225685288554807304) (lf 8255266875) (lf 8255266875))) (node (node (lf 10268893321) (lf 1008913530189774888) (lf 999920069864292422) (lf 10268893321)) (node (lf 2023575) (lf 139654083887216) (lf 2023575) (lf 2023575)) (node (lf 15101321437) (lf 1135043458961997944) (lf 15101321437) (lf 15101321437)) (node (lf 70926620958785) (lf 693631312455745548) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122608365592731) (lf 1116998270033264704) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575599) (lf 8855247889082935050268) (lf 12953575599) (lf 12953575599)) (node (lf 59930565189677) (lf 1112519959240359948) (lf 59930565189677) (lf 59930565189677)) (node (lf 3326235) (lf 8707556835206096961550) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1105927) (lf 3391859) (lf 8707863083279293595668) (lf 1105927)) (node (lf 97318121808009) (lf 92369177608216) (lf 97318121808009) (lf 97318121808009)) (node (lf 14698569875) (lf 1035937876733116456) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 999920075568562268) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 963853892469833752) (lf 8707863092075386617892) (lf 14161240211)) (node (lf 132504104607919) (lf 123157382692916) (lf 132504104607919) (lf 132504104607919)) (node (lf 53332555767837) (lf 8486511175887282241582) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 8707601867903835865096) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 102815008776339) (lf 1080958477897957420) (lf 8781713150650979549278) (lf 102815008776339)) (node (lf 16711622837) (lf 9371729699350954491928) (lf 16711622837) (lf 16711622837)) (node (lf 8634112179769926238370) (lf 9298194966416557129828) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304224686305) (lf 9395732492) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 6509797401) (lf 131954818244720) (lf 6509797401) (lf 6509797401)) (node (lf 4362543153) (lf 1135017067730141212) (lf 4362543153) (lf 4362543153)) (node (lf 132507057823917) (lf 9932529684) (lf 132507057823917) (lf 132507057823917)) (node (lf 3359031) (lf 792711604440793102) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1188963496369373188) (lf 3383707) (lf 129752707727386) (lf 1188963496369373188)) (node (lf 33538124849165) (lf 131951865233436) (lf 33538124849165) (lf 33538124849165)) (node (lf 1098999269653364884) (lf 9371972902526925963304) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 6051162634893771505672) (lf 7852564565) (lf 7852564565))) (node (node (lf 86321931657349) (lf 837755301926486044) (lf 15972810812) (lf 86321931657349)) (node (lf 1482931) (lf 125357211287616) (lf 1482931) (lf 1482931)) (node (lf 9298167940976811344076) (lf 9298185936127558189114) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 2089087) (lf 990866690986704904) (lf 2089087) (lf 2089087))) (node (node (lf 51131384569883) (lf 1026919680415924276) (lf 51131384569883) (lf 51131384569883)) (node (lf 137451504287898) (lf 6346436651858344083484) (lf 137451504287898) (lf 137451504287898)) (node (lf 7449927751) (lf 806234502379896840) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 1071933684510588940) (lf 3514795) (lf 3514795))) (node (node (lf 88255274414894044227608610) (lf 1135023663659057236) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 178127595274244) (lf 9150620974244193681436) (lf 178127595274244) (lf 178127595274244)) (node (lf 69826438291503) (lf 990890334647713818) (lf 69826438291503) (lf 69826438291503)) (node (lf 3227973) (lf 8781650056275731136526) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1138823) (lf 3178845) (lf 8707601874500905631764) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1117015865977405536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925259) (lf 7822194198753371848744) (lf 1925259) (lf 1925259)) (node (lf 62129856946225) (lf 16577708126) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1171595) (lf 12483387450) (lf 8781650062872800903194) (lf 1171595)) (node (lf 105015240155279) (lf 123156577386536) (lf 105015240155279) (lf 105015240155279)) (node (lf 15101141145) (lf 9297996777246626889772) (lf 15101141145) (lf 15101141145)) (node (lf 2023655) (lf 9445372551661757775880) (lf 2023655) (lf 2023655))) (node (node (lf 10671546515) (lf 1080950781316562974) (lf 1062946276331012144) (lf 10671546515)) (node (lf 1564857) (lf 138553498501216) (lf 1564857) (lf 1564857)) (node (lf 140202699579551) (lf 1117009269243183188) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808577) (lf 81373255860236) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 120956816359564) (lf 1135009370007896122) (lf 120956816359564) (lf 120956816359564)) (node (lf 95509714816837451367415836) (lf 9150359765465805717532) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7315742819) (lf 1112479277309526028) (lf 7315742819) (lf 7315742819)) (node (lf 3326223) (lf 666610814203101198) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3195245) (lf 990873288056471572) (lf 1409392645)) (node (lf 3288670247) (lf 1117024658312331376) (lf 3288670247) (lf 3288670247)) (node (lf 16175079629) (lf 7084387486198430908456) (lf 16175079629) (lf 16175079629)) (node (lf 16175177905) (lf 120958292295740) (lf 16175177905) (lf 16175177905))) (node (node (lf 9961593105863866925062) (lf 16644137080) (lf 90164651589668) (lf 9961593105863866925062)) (node (lf 62126769446959) (lf 131952938975276) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832853203) (lf 8486529189186280128556) (lf 14832853203) (lf 14832853203)) (node (lf 16980598971) (lf 693629114103578632) (lf 16980598971) (lf 16980598971))) (node (node (lf 12416393353) (lf 1080956278874701864) (lf 1062971565098647622) (lf 12416393353)) (node (lf 3825639465) (lf 6198808653873847435288) (lf 3825639465) (lf 3825639465)) (node (lf 17248821471) (lf 9372081013107238862932) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002361) (lf 8707556834106585333772) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 999886538786652302) (lf 1144019867797536832) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819325087) (lf 8412553052910864777244) (lf 12819325087) (lf 12819325087)) (node (lf 13429734148749317144620) (lf 806234502782550030) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3260709) (lf 738668408241160206) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3375481) (lf 9445795896623801139220) (lf 2617368583)) (node (lf 828759099802173604) (lf 125354526933016) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5704933397) (lf 1144024267790204968) (lf 5704933397) (lf 5704933397)) (node (lf 1859795) (lf 1062971569863491678) (lf 1859795) (lf 1859795))) (node (node (lf 46731190542357) (lf 1035911486507892760) (lf 9445804912619148918820) (lf 46731190542357)) (node (lf 132504104607913) (lf 138550545711156) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441861148) (lf 7084387492795500675124) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304224768221) (lf 9127297032) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8043618171440365453450) (lf 1008901983371526190) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416524441) (lf 9150593950447406153752) (lf 12416524441) (lf 12416524441)) (node (lf 7315693605) (lf 9298276031209849946212) (lf 7315693605) (lf 7315693605)) (node (lf 141303956250817) (lf 129751768203276) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1297089471254331416) (lf 138551888011388) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 141300197695665) (lf 8265105201110486532124) (lf 141300197695665) (lf 141300197695665)) (node (lf 9298240007368016167116) (lf 135799618633748) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3359035) (lf 8781442890692871716878) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1188972293469052932) (lf 3178881) (lf 8117360110635189665818) (lf 1188972293469052932)) (node (lf 97318390243469) (lf 92369580261406) (lf 97318390243469) (lf 97318390243469)) (node (lf 14967038103) (lf 9371981909726180720680) (lf 14967038103) (lf 14967038103)) (node (lf 16712114405) (lf 630578719320277000) (lf 16712114405) (lf 16712114405))) (node (node (lf 117110136316053) (lf 1008892087766876188) (lf 15838576710) (lf 117110136316053)) (node (lf 1482805) (lf 138551351017536) (lf 1482805) (lf 1482805)) (node (lf 9298154428528259072156) (lf 1080973874617516096) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 115457138711701987074490430) (lf 999873890375745544) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 4093878285) (lf 1080971125033140276) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311931) (lf 900812294920142876) (lf 68723839311931) (lf 68723839311931)) (node (lf 135255904018598) (lf 16577003528) (lf 135255904018598) (lf 135255904018598)) (node (lf 3211529) (lf 1071933684510670860) (lf 3211529) (lf 3211529))) (node (node (lf 95119098552483) (lf 1008923973604081750) (lf 95119098552483) (lf 95119098552483)) (node (lf 1468229559387742214) (lf 6420223629252828135454) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 132507192090855) (lf 12013830180) (lf 132507192090855) (lf 132507192090855)) (node (lf 3162439) (lf 9445804900524521013262) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155653) (lf 3162443) (lf 693635711173345300) (lf 155653)) (node (lf 99517413531813) (lf 1080981571400237142) (lf 99517413531813) (lf 99517413531813)) (node (lf 647179) (lf 9371720695450234617886) (lf 647179) (lf 647179)) (node (lf 140203907735727) (lf 1071955128611618852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 110512261243017) (lf 10470121500) (lf 1062934181703024666) (lf 110512261243017)) (node (lf 129754184655012) (lf 123155906297886) (lf 129754184655012) (lf 129754184655012)) (node (lf 16711950551) (lf 900815594528817196) (lf 16711950551) (lf 16711950551)) (node (lf 16980549813) (lf 9445363544462503018504) (lf 16980549813) (lf 16980549813))) (node (node (lf 7822230218758660702340) (lf 1116978478823964700) (lf 130856648556636) (lf 7822230218758660702340)) (node (lf 93091568007182266614972436) (lf 16107765872) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 69825498701855) (lf 8486511185782886891584) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106302) (lf 8781641045777941495816) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 51131384569877) (lf 1144021519816441908) (lf 51131384569877) (lf 51131384569877)) (node (lf 68723570860077) (lf 8486258964412544385052) (lf 68723570860077) (lf 68723570860077)) (node (lf 8121098343) (lf 999873890375589896) (lf 8121098343) (lf 8121098343)) (node (lf 3178765) (lf 9445723834631716569100) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342685) (lf 9932685332) (lf 1335435)) (node (lf 11342766243) (lf 1035953267949748324) (lf 11342766243) (lf 11342766243)) (node (lf 15906611405) (lf 9150359772062875484200) (lf 15906611405) (lf 15906611405)) (node (lf 7584194609) (lf 17181335680) (lf 7584194609) (lf 7584194609))) (node (node (lf 1206988890263601156) (lf 1638595) (lf 11006427172) (lf 1206988890263601156)) (node (lf 855780697969049742) (lf 138549740404776) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1117015867253227672) (lf 9371810775139363586092) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16712114361) (lf 666607515668217864) (lf 16712114361) (lf 16712114361))) (node (node (lf 7895918115861830975622) (lf 810740301231980584) (lf 8707863098672456384560) (lf 7895918115861830975622)) (node (lf 1466535) (lf 138553766936676) (lf 1466535) (lf 1466535)) (node (lf 1144036915530088606) (lf 1117018065336205412) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70926889590881) (lf 8191020978444014092300) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6375596047) (lf 1008911878976176192) (lf 6375596047) (lf 6375596047)) (node (lf 8523358271) (lf 8412499009715336232988) (lf 8523358271) (lf 8523358271)) (node (lf 15906726115) (lf 990890333708189708) (lf 15906726115) (lf 15906726115)) (node (lf 3408153) (lf 8781316789903305113614) (lf 3408153) (lf 3408153)))) (node (node (node (lf 303109) (lf 3162479) (lf 1062930883168223252) (lf 303109)) (node (lf 2751766537) (lf 1144046259834699888) (lf 2751766537) (lf 2751766537)) (node (lf 16107962572) (lf 8855301938875533361192) (lf 16107962572) (lf 16107962572)) (node (lf 2056437) (lf 120954265763910) (lf 2056437) (lf 2056437))) (node (node (lf 95668115988618) (lf 17047249022) (lf 999889283538534436) (lf 95668115988618)) (node (lf 11216124835161333678124) (lf 123156980039726) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070875) (lf 9298276000423524368428) (lf 14967070875) (lf 14967070875)) (node (lf 16846119099) (lf 9445426594857286320136) (lf 16846119099) (lf 16846119099))) (node (node (lf 85232590831888008332066826) (lf 810742500255236140) (lf 1153052355081388102) (lf 85232590831888008332066826)) (node (lf 8120705081) (lf 8486258962213521129496) (lf 8120705081) (lf 8120705081)) (node (lf 2105569) (lf 9371981940512506298464) (lf 2105569) (lf 2105569)) (node (lf 141304358969537) (lf 738667308729532428) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 2080612377) (lf 117661167542358) (lf 2080612377) (lf 2080612377)) (node (lf 9371810785588751483038) (lf 9298023790048298139676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 139104396091627) (lf 98415820718094) (lf 139104396091627) (lf 139104396091627)) (node (lf 3244337) (lf 9529950222) (lf 3244337) (lf 3244337)))) (node (node (node (lf 10134560903) (lf 3187075) (lf 8707601877799440515098) (lf 10134560903)) (node (lf 1417261) (lf 92369446043676) (lf 1417261) (lf 1417261)) (node (lf 14832804051) (lf 8855446054063609479208) (lf 14832804051) (lf 14832804051)) (node (lf 8389599349) (lf 1112519965682810988) (lf 8389599349) (lf 8389599349))) (node (node (lf 83418980840616371656237074) (lf 1135014318682636312) (lf 129754184122416) (lf 83418980840616371656237074)) (node (lf 1080969475564880040) (lf 131953878499386) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 121510733455517) (lf 8412724202890844700724) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104664527069) (lf 130851011411976) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4093878299) (lf 864790093830291508) (lf 4093878299) (lf 4093878299)) (node (lf 67624059232283) (lf 7084261378811794538524) (lf 67624059232283) (lf 67624059232283)) (node (lf 134156258156770) (lf 9372026979807314968678) (lf 134156258156770) (lf 134156258156770)) (node (lf 9482770506746634698944) (lf 8117360102938608271372) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 11208532131) (lf 1008922874092453972) (lf 11208532131) (lf 11208532131)) (node (lf 1153027620231119024) (lf 8855446047466539712540) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 9298240007367613317292) (lf 1062947928283119636) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3350935) (lf 1062927584633339918) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3293515) (lf 8781343814799604269076) (lf 286739)) (node (lf 125905424130181) (lf 1026943869671735392) (lf 125905424130181) (lf 125905424130181)) (node (lf 1794253) (lf 8265006123018195828766) (lf 1794253) (lf 1794253)) (node (lf 1080995317913796782) (lf 491571) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 7379454317793297612932) (lf 11275427880) (lf 1062934181703106586) (lf 7379454317793297612932)) (node (lf 1062946280693858444) (lf 94569274638376) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16711868569) (lf 6862999537914772619308) (lf 16711868569) (lf 16711868569)) (node (lf 9298276040562678857908) (lf 78074452492296) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 5838675991) (lf 864777999202385950) (lf 140752387571806) (lf 5838675991)) (node (lf 828761849185206420) (lf 123159530176596) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 105784551419033653416149022) (lf 9298185939426093072448) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 2105473) (lf 9445732839631948070920) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230797) (lf 963872584167505978) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 6420241642551826022428) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584129065) (lf 1071955126732570632) (lf 7584129065) (lf 7584129065)) (node (lf 3293453) (lf 8781713105571002810380) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3318163) (lf 130851816718356) (lf 1597603)) (node (lf 11745419427) (lf 1117018061242564708) (lf 11745419427) (lf 11745419427)) (node (lf 7449731143) (lf 8264925063722461151272) (lf 7449731143) (lf 7449731143)) (node (lf 16175194349) (lf 135801497763888) (lf 16175194349) (lf 16175194349))) (node (node (lf 774704907278172292) (lf 15033524320) (lf 130852890460196) (lf 774704907278172292)) (node (lf 8781505959783715618958) (lf 102266124582956) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1794139) (lf 8265105209906579554348) (lf 1794139) (lf 1794139)) (node (lf 8523849851) (lf 8707529810309797806088) (lf 8523849851) (lf 8523849851))) (node (node (lf 10330428896601853558792) (lf 109962438205480) (lf 1062970465587003452) (lf 10330428896601853558792)) (node (lf 2023615) (lf 138553901154406) (lf 2023615) (lf 2023615)) (node (lf 8657838175) (lf 1135033563357347942) (lf 8657838175) (lf 8657838175)) (node (lf 70926889394241) (lf 6051225687487578062860) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218076311) (lf 1035933476740448320) (lf 122606218076311) (lf 122606218076311)) (node (lf 8523341871) (lf 6862999529118679597084) (lf 8523341871) (lf 8523341871)) (node (lf 1126030764565946594) (lf 1062947927746248716) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3244315) (lf 693632411967373326) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000375941) (lf 3309935) (lf 8707854076080038838292) (lf 10000375941)) (node (lf 92919941079177) (lf 1144050657881211000) (lf 92919941079177) (lf 92919941079177)) (node (lf 14698586323) (lf 954873083440300072) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 130853897093190) (lf 2056439) (lf 2056439))) (node (node (lf 10134659219) (lf 864774700667502616) (lf 8707854084876131860516) (lf 10134659219)) (node (lf 132503030849709) (lf 139649654702126) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810525) (lf 1026930677881012270) (lf 1810525) (lf 1810525)) (node (lf 70926889492573) (lf 738665110377365512) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 120407194837147) (lf 1026915282369413164) (lf 8781713149551467921500) (lf 120407194837147)) (node (lf 12953526453) (lf 6641611576436974796824) (lf 12953526453) (lf 12953526453)) (node (lf 15772459235) (lf 9372063005305799114848) (lf 15772459235) (lf 15772459235)) (node (lf 141304224751857) (lf 8707601870102859120652) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 6509813785) (lf 125357748936804) (lf 6509813785) (lf 6509813785)) (node (lf 4362575921) (lf 1035937875927810076) (lf 4362575921) (lf 4362575921)) (node (lf 139104127639725) (lf 1112518859862933518) (lf 139104127639725) (lf 139104127639725)) (node (lf 3391797) (lf 129751902421006) (lf 3391797) (lf 3391797)))) (node (node (node (lf 747680011046158471) (lf 3416479) (lf 10335338522) (lf 747680011046158471)) (node (lf 33538393350157) (lf 123155772080156) (lf 33538393350157) (lf 33538393350157)) (node (lf 14832803989) (lf 8486529186987256873000) (lf 14832803989) (lf 14832803989)) (node (lf 8389566565) (lf 5239505895649074839560) (lf 8389566565) (lf 8389566565))) (node (node (lf 99516071190675) (lf 756690508633669660) (lf 14764703804) (lf 99516071190675)) (node (lf 483379) (lf 116561118134336) (lf 483379) (lf 483379)) (node (lf 123709890863261) (lf 9371972909123995729972) (lf 123709890863261) (lf 123709890863261)) (node (lf 1153060609606910172) (lf 8707655911099364409352) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51129237069845) (lf 963869285632622644) (lf 51129237069845) (lf 51129237069845)) (node (lf 104466155454618) (lf 8855148809891132719132) (lf 104466155454618) (lf 104466155454618)) (node (lf 1099008066820260004) (lf 9372081032898448162936) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3252619) (lf 76970512056332) (lf 3252619) (lf 3252619))) (node (node (lf 55528357437477) (lf 1080980468130512980) (lf 55528357437477) (lf 55528357437477)) (node (lf 21744091220) (lf 9150611967044938924060) (lf 21744091220) (lf 21744091220)) (node (lf 69826572574823) (lf 10335182874) (lf 69826572574823) (lf 69826572574823)) (node (lf 3547567) (lf 8781641049076476379150) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 738671707447132180) (lf 1204357)) (node (lf 8412526040113757855906) (lf 1080987065200279648) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1925315) (lf 8855473070163815612446) (lf 1925315) (lf 1925315)) (node (lf 1974385) (lf 14764703795) (lf 1974385) (lf 1974385))) (node (node (lf 122891) (lf 11678081070) (lf 8707854079378573721626) (lf 122891)) (node (lf 11142112670088899641358) (lf 105564391079976) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14295834777) (lf 7084387488397454164012) (lf 14295834777) (lf 14295834777)) (node (lf 974935) (lf 8117206978352254140424) (lf 974935) (lf 974935))) (node (node (lf 10671562903) (lf 1008893187278503966) (lf 1062946276330930224) (lf 10671562903)) (node (lf 516119) (lf 125359358771296) (lf 516119) (lf 516119)) (node (lf 140202833862871) (lf 9298276011418640646208) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841345) (lf 78074720927756) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 120956816408724) (lf 1080966174479351866) (lf 120956816408724) (lf 120956816408724)) (node (lf 68723570745373) (lf 8412490002516081475612) (lf 68723570745373) (lf 68723570745373)) (node (lf 1621361844068057128) (lf 1112470481216372748) (lf 1621361844068057128) (lf 1621361844068057128)) (node (lf 3244303) (lf 6051198666989325418510) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8191147083631627206676) (lf 1409359877)) (node (lf 15503515783) (lf 1144039659006836836) (lf 15503515783) (lf 15503515783)) (node (lf 7449731087) (lf 9371729708147047514152) (lf 7449731087) (lf 7449731087)) (node (lf 16175194289) (lf 1112518862144634928) (lf 16175194289) (lf 16175194289))) (node (node (lf 7527046286980775231620) (lf 15436636262) (lf 8191147092427720228900) (lf 7527046286980775231620)) (node (lf 35737416622125) (lf 117659287601196) (lf 35737416622125) (lf 35737416622125)) (node (lf 8255168603) (lf 9150593961442522431532) (lf 8255168603) (lf 8255168603)) (node (lf 17114833147) (lf 84671522357256) (lf 17114833147) (lf 17114833147))) (node (node (lf 101715094446217) (lf 1026913083346157608) (lf 1062970465587003462) (lf 101715094446217)) (node (lf 9076653869361316282518) (lf 138555109113976) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 15101321437) (lf 1144050658216755320) (lf 15101321437) (lf 15101321437)) (node (lf 70926084087873) (lf 693631313126834188) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 122606218043535) (lf 1116999922857476160) (lf 122606218043535) (lf 122606218043535)) (node (lf 12953575583) (lf 9297969746852769595420) (lf 12953575583) (lf 12953575583)) (node (lf 68726792478765) (lf 1153019920293822476) (lf 68726792478765) (lf 68726792478765)) (node (lf 3178785) (lf 8781343811501069385742) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1006706695) (lf 3506547) (lf 8781650059574266019860) (lf 1006706695)) (node (lf 101716168319113) (lf 98966247473176) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043744303020015894674) (lf 1080973873006903336) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056419) (lf 1062970470351863900) (lf 2056419) (lf 2056419))) (node (node (lf 7748434236364146507923) (lf 1008889888743620632) (lf 8781650068370359042084) (lf 7748434236364146507923)) (node (lf 106114751766697) (lf 125356405981236) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057693) (lf 8855446057362144362542) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658419772) (lf 8781388844198808289288) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 6862900449933387776138) (lf 1116987274916986924) (lf 9445795937305731367006) (lf 6862900449933387776138)) (node (lf 12953526441) (lf 8264952076524132401176) (lf 12953526441) (lf 12953526441)) (node (lf 1876069) (lf 9371981942711529554020) (lf 1876069) (lf 1876069)) (node (lf 141304224686273) (lf 9395814412) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 6510092317) (lf 131954818703472) (lf 6510092317) (lf 6510092317)) (node (lf 8657575985) (lf 1144024266984898588) (lf 8657575985) (lf 8657575985)) (node (lf 139104396091565) (lf 12013699092) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408183) (lf 8117360104038119899150) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1188972292462395396) (lf 3408255) (lf 130852219371546) (lf 1188972292462395396)) (node (lf 59927477723173) (lf 136349911810076) (lf 59927477723173) (lf 59927477723173)) (node (lf 1761367) (lf 8855473075661373751336) (lf 1761367) (lf 1761367)) (node (lf 7852564533) (lf 76974940848136) (lf 7852564533) (lf 7852564533))) (node (node (lf 99516339658901) (lf 864776899690758172) (lf 17180917820) (lf 99516339658901)) (node (lf 1532083) (lf 126456722931776) (lf 1532083) (lf 1532083)) (node (lf 8265136760400524181660) (lf 9298194943326812946490) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 70927023726687) (lf 1062924286098374664) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1946329101) (lf 1026927929504596020) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998078618) (lf 6420223628153316507676) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 135255904018658) (lf 9127223304) (lf 135255904018658) (lf 135255904018658)) (node (lf 3547567) (lf 990868890010042380) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 1135023667417153620) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1468229559387799623) (lf 9150666010240467468316) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 110621361578709332567834702) (lf 999897533902471194) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3260741) (lf 9445732842930482954254) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3195229) (lf 8781388850795878055956) (lf 1204359)) (node (lf 8412526040113757855876) (lf 1135030260728823904) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1053962173263921290) (lf 8264916056523206393896) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 8657969263) (lf 15839158380) (lf 8657969263) (lf 8657969263))) (node (node (lf 1269899) (lf 13087752250) (lf 8781713113267584204826) (lf 1269899)) (node (lf 131404458762415) (lf 125355600674856) (lf 131404458762415) (lf 131404458762415)) (node (lf 16711950489) (lf 8265006130714777223212) (lf 16711950489) (lf 16711950489)) (node (lf 2023639) (lf 5682263782215928414216) (lf 2023639) (lf 2023639))) (node (node (lf 14429642899) (lf 1116979578335592478) (lf 1071953475719970864) (lf 14429642899)) (node (lf 1515687) (lf 139653010145376) (lf 1515687) (lf 1515687)) (node (lf 1144037465621479638) (lf 1026943873765376096) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 70927023743073) (lf 6493920523659648335884) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 1302559) (lf 1144016569262653498) (lf 1302559) (lf 1302559)) (node (lf 95509714830349899516968988) (lf 9297933718055750565916) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8255283307) (lf 12013633548) (lf 8255283307) (lf 8255283307)) (node (lf 3195157) (lf 666610814874189838) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3244397) (lf 1062930883168141332) (lf 2483134469)) (node (lf 2751782921) (lf 1117024662070427760) (lf 2751782921) (lf 2751782921)) (node (lf 16175079625) (lf 8412553059507934543912) (lf 16175079625) (lf 16175079625)) (node (lf 17248952497) (lf 135804450734140) (lf 17248952497) (lf 17248952497))) (node (node (lf 9961593105864873598986) (lf 16644595832) (lf 990882084149493796) (lf 9961593105864873598986)) (node (lf 62126769446957) (lf 136350985551916) (lf 62126769446957) (lf 62126769446957)) (node (lf 16846135515) (lf 9150611975841031946284) (lf 16846135515) (lf 16846135515)) (node (lf 17114816747) (lf 8117261021547782684680) (lf 17114816747) (lf 17114816747))) (node (node (lf 828746454143238280) (lf 1080971124227833896) (lf 1071978764487606342) (lf 828746454143238280)) (node (lf 3825639449) (lf 6641530511643681980440) (lf 3825639449) (lf 3825639449)) (node (lf 17248821471) (lf 9150612004428334268512) (lf 17248821471) (lf 17248821471)) (node (lf 141304359002353) (lf 8781343810401557757964) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 999903581552459926) (lf 1144021520621748288) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325179) (lf 8855274910680699322396) (lf 17114325179) (lf 17114325179)) (node (lf 13429788193594314407980) (lf 9529876494) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3309861) (lf 738668408912248846) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764852231) (lf 3408249) (lf 9445804903823055896596) (lf 4764852231)) (node (lf 792726454291169416) (lf 131951596797976) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7852499029) (lf 8412679160297501147176) (lf 7852499029) (lf 7852499029)) (node (lf 1859763) (lf 1112518865231642718) (lf 1859763) (lf 1859763))) (node (node (lf 46732801155093) (lf 1080947482781679640) (lf 11811651632) (lf 46732801155093)) (node (lf 864788446912544936) (lf 105565599039546) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 12839492372788973043740) (lf 9297996781644673400884) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 139105067180253) (lf 9127378952) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618172539877081226) (lf 1008913530592428078) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 16711622825) (lf 8855464059666025971736) (lf 16711622825) (lf 16711622825)) (node (lf 827429) (lf 9372063007504822370404) (lf 827429) (lf 827429)) (node (lf 141303956119745) (lf 130851279847436) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10625756967207314882584) (lf 138551888470140) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 106115624272048) (lf 8412679153700431380508) (lf 106115624272048) (lf 106115624272048)) (node (lf 9298240007368016167084) (lf 98416223371284) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3391803) (lf 78070023684110) (lf 3391803) (lf 3391803)))) (node (node (node (lf 92919001325703) (lf 3277185) (lf 8191147086930162090010) (lf 92919001325703)) (node (lf 130304007577765) (lf 95668115193886) (lf 130304007577765) (lf 130304007577765)) (node (lf 1108007568553951382) (lf 9150666016837537234984) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114389) (lf 8117197971152999383048) (lf 16712114389) (lf 16712114389))) (node (node (lf 117110136348821) (lf 1026906486276390940) (lf 15972810822) (lf 117110136348821)) (node (lf 33538661720085) (lf 139650862661696) (lf 33538661720085) (lf 33538661720085)) (node (lf 9298167940976408625308) (lf 8855392024062220468288) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 141304358985951) (lf 1062924286098456584) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 6241361933) (lf 1116991672963498036) (lf 6241361933) (lf 6241361933)) (node (lf 33539064504365) (lf 7822176177757792567324) (lf 33539064504365) (lf 33539064504365)) (node (lf 1108016365720846502) (lf 98415417982984) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3227913) (lf 1152998479011299340) (lf 3227913) (lf 3227913))) (node (node (lf 99517145063587) (lf 1008923977362178134) (lf 99517145063587) (lf 99517145063587)) (node (lf 12027736550504854511622) (lf 7084306415907579953182) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140203907735787) (lf 98417297031204) (lf 140203907735787) (lf 140203907735787)) (node (lf 3211591) (lf 6051225691885624573972) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286725) (lf 3195211) (lf 8117261028144852451348) (lf 286725)) (node (lf 125905692598437) (lf 1135024763170685014) (lf 125905692598437) (lf 125905692598437)) (node (lf 876635) (lf 7084333437505344225310) (lf 876635) (lf 876635)) (node (lf 140203773485231) (lf 1153019921904435236) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 756688309476966532) (lf 13087506460) (lf 1071941381091983386) (lf 756688309476966532)) (node (lf 1062946280693858444) (lf 125354929586206) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 15101255833) (lf 8264925065921484406828) (lf 15101255833) (lf 15101255833)) (node (lf 16443547861) (lf 5460875831733246869512) (lf 16443547861) (lf 16443547861))) (node (node (lf 7822230220957683957892) (lf 1144000076588236828) (lf 140752253354076) (lf 7822230220957683957892)) (node (lf 93091568025196665124454420) (lf 16644636792) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909938719) (lf 9150593972437638709312) (lf 52232909938719) (lf 52232909938719)) (node (lf 9445881521099733975230) (lf 9445723832432693313544) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 51131384569869) (lf 864793392365174842) (lf 51131384569869) (lf 51131384569869)) (node (lf 68723570860061) (lf 8855193845887406506012) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584145449) (lf 999897532694511624) (lf 7584145449) (lf 7584145449)) (node (lf 3195149) (lf 8707863078881247084556) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3162463) (lf 120956211920916) (lf 1597579)) (node (lf 11745435815) (lf 1035953271707844708) (lf 11745435815) (lf 11745435815)) (node (lf 14832738445) (lf 9297933724652820332584) (lf 14832738445) (lf 14832738445)) (node (lf 70926084186161) (lf 17181892736) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1206988891270258698) (lf 14228676692) (lf 120957285662756) (lf 1206988891270258698)) (node (lf 1071961176731410598) (lf 139649252048936) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1117010369560772760) (lf 1026930677746794540) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 17249018041) (lf 666607516339306504) (lf 17249018041) (lf 17249018041))) (node (node (lf 1253401) (lf 837761898996252712) (lf 8781650074967428808752) (lf 1253401)) (node (lf 1466519) (lf 139653278580836) (lf 1466519) (lf 1466519)) (node (lf 1843297) (lf 1135032463845720164) (lf 1843297) (lf 1843297)) (node (lf 70926889590849) (lf 8707529812508821061644) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 6375858207) (lf 1008913531800387648) (lf 6375858207) (lf 6375858207)) (node (lf 4228341807) (lf 8855220867485170778140) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 1112510063635562508) (lf 16846266603) (lf 16846266603)) (node (lf 3522841) (lf 9445399576558056931342) (lf 3522841) (lf 3522841)))) (node (node (node (lf 9463472261) (lf 3211631) (lf 1071938082557181972) (lf 9463472261)) (node (lf 3825606697) (lf 1135043454868357240) (lf 3825606697) (lf 3825606697)) (node (lf 16107962568) (lf 9150449844055423057960) (lf 16107962568) (lf 16107962568)) (node (lf 2007267) (lf 122057803939910) (lf 2007267) (lf 2007267))) (node (node (lf 783713206178758790) (lf 756688309610414104) (lf 1062939679261245476) (lf 783713206178758790)) (node (lf 11216124835161333661736) (lf 126455514972206) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14698569883) (lf 9372062976718496792620) (lf 14698569883) (lf 14698569883)) (node (lf 9372081034554964132026) (lf 90169080578056) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 85232590957989897477251082) (lf 864785695783780396) (lf 8707863122861712195676) (lf 85232590957989897477251082)) (node (lf 3825541145) (lf 8855193843688383250456) (lf 3825541145) (lf 3825541145)) (node (lf 6913040483) (lf 9150666047623862812768) (lf 6913040483) (lf 6913040483)) (node (lf 141304358904033) (lf 738667309400621068) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 4362330141) (lf 123158725222496) (lf 4362330141) (lf 4362330141)) (node (lf 1581121) (lf 954873082634993692) (lf 1581121) (lf 1581121)) (node (lf 132507057873069) (lf 990890333842407438) (lf 132507057873069) (lf 132507057873069)) (node (lf 3309873) (lf 9530032142) (lf 3309873) (lf 3309873)))) (node (node (node (lf 11208302727) (lf 3219847) (lf 8781388854094412939290) (lf 11208302727)) (node (lf 33538393350181) (lf 94568469331996) (lf 33538393350181) (lf 33538393350181)) (node (lf 14295916693) (lf 9150593959243499175976) (lf 14295916693) (lf 14295916693)) (node (lf 8121131109) (lf 1153051258992459884) (lf 8121131109) (lf 8121131109))) (node (node (lf 83418980840616371454885892) (lf 1143997877564981272) (lf 130853695766576) (lf 83418980840616371454885892)) (node (lf 1080969475564863656) (lf 136351925076026) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 139103053766813) (lf 8855446060660679245876) (lf 139103053766813) (lf 139103053766813)) (node (lf 9445872513900345131228) (lf 140746616209416) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6241361947) (lf 109963243511860) (lf 6241361947) (lf 6241361947)) (node (lf 11585104751533025091634) (lf 7895918118056491204636) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 1099008066820260004) (lf 9298276037806919712880) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770504547611443392) (lf 8191147079233580695564) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 15235063971) (lf 1008922877850550356) (lf 15235063971) (lf 15235063971)) (node (lf 140750441873584) (lf 9150593952646429409308) (lf 140750441873584) (lf 140750441873584)) (node (lf 1957999) (lf 1112518860265586708) (lf 1957999) (lf 1957999)) (node (lf 3375425) (lf 1071934784022298638) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 9518673074317735018500) (lf 3342667) (lf 90169885884436) (lf 9518673074317735018500)) (node (lf 125906229502117) (lf 1026943873429831776) (lf 125906229502117) (lf 125906229502117)) (node (lf 1925325) (lf 8412580075608140677150) (lf 1925325) (lf 1925325)) (node (lf 1144046262788374702) (lf 1466428) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 900812294652502150) (lf 13087604776) (lf 1071941381092065306) (lf 900812294652502150)) (node (lf 1433647) (lf 95668786282536) (lf 1433647) (lf 1433647)) (node (lf 15101239497) (lf 7084360466799689891884) (lf 15101239497) (lf 15101239497)) (node (lf 991351) (lf 6493893499862860808200) (lf 991351) (lf 991351))) (node (node (lf 5838725143) (lf 109961767116830) (lf 130857722298476) (lf 5838725143)) (node (lf 1098979476296319140) (lf 138552693194836) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 105785658228184424664121374) (lf 9150666030031676768320) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841401) (lf 8781713103371979554824) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 121506572181645) (lf 1008908580441292858) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723839311917) (lf 900814493943431196) (lf 68723839311917) (lf 68723839311917)) (node (lf 8120999977) (lf 1153019920025387016) (lf 8120999977) (lf 8120999977)) (node (lf 3326221) (lf 9445795892225754628108) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 140747421515796) (lf 7158066364012550996100)) (node (lf 15503515811) (lf 1117018065000661092) (lf 15503515811) (lf 15503515811)) (node (lf 5302181903) (lf 8412499016312405999656) (lf 5302181903) (lf 5302181903)) (node (lf 132507192107185) (lf 1112510066051481648) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 918820095354028164) (lf 15033983072) (lf 140748495257636) (lf 918820095354028164)) (node (lf 1071961176664227982) (lf 105564659515436) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6376104027) (lf 9371909854331165917228) (lf 6376104027) (lf 6376104027)) (node (lf 8389615675) (lf 8781316786604770230280) (lf 8389615675) (lf 8389615675))) (node (node (lf 84122774184073) (lf 109964250382376) (lf 1071977664975962172) (lf 84122774184073)) (node (lf 1368215) (lf 136355548954736) (lf 1368215) (lf 1368215)) (node (lf 8657838173) (lf 1117024662405972080) (lf 8657838173) (lf 8657838173)) (node (lf 70926621089889) (lf 84671790792716) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 105014032031887) (lf 1080969473014235200) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341855) (lf 7084360458003596869660) (lf 8523341855) (lf 8523341855)) (node (lf 1941613) (lf 1112518859728715788) (lf 1941613) (lf 1941613)) (node (lf 3277083) (lf 8117261024846317568014) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074117765) (lf 3342703) (lf 8781641052375011262484) (lf 11074117765)) (node (lf 97318121824393) (lf 1144052853146370172) (lf 97318121824393) (lf 97318121824393)) (node (lf 14698602707) (lf 1008916278968844328) (lf 14698602707) (lf 14698602707)) (node (lf 2023651) (lf 140749501890630) (lf 2023651) (lf 2023651))) (node (node (lf 10403094675) (lf 109961364463640) (lf 8781641061171104284708) (lf 10403094675)) (node (lf 106114751783081) (lf 102266661453876) (lf 106114751783081) (lf 106114751783081)) (node (lf 68725718605909) (lf 1035937877135769646) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889492541) (lf 8117306057544056471560) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 102814874558611) (lf 1026927928967725100) (lf 9445795936206219739228) (lf 102814874558611)) (node (lf 12416622761) (lf 8264925054926368129048) (lf 12416622761) (lf 12416622761)) (node (lf 15772475619) (lf 8855473108646722584676) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751841) (lf 9445471633052583362572) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 6510092319) (lf 126457260105830) (lf 6510092319) (lf 6510092319)) (node (lf 70922862567473) (lf 1080973872201596956) (lf 70922862567473) (lf 70922862567473)) (node (lf 139104396091621) (lf 1071955127135223822) (lf 139104396091621) (lf 139104396091621)) (node (lf 3424565) (lf 130851414065166) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1122313) (lf 3539325) (lf 120956614574106) (lf 1122313)) (node (lf 59927477755949) (lf 125354795368476) (lf 59927477755949) (lf 59927477755949)) (node (lf 16443416725) (lf 8855464068462118993960) (lf 16443416725) (lf 16443416725)) (node (lf 8389566549) (lf 5460866824533992112136) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516339626131) (lf 774704907143184412) (lf 14898937916) (lf 99516339626131)) (node (lf 417827) (lf 117660629778496) (lf 417827) (lf 417827)) (node (lf 139103322218653) (lf 9298023806540972556346) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 8781442887394336833544) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 33537051025421) (lf 1008905281906409524) (lf 33537051025421) (lf 33537051025421)) (node (lf 137451705688242) (lf 9150296715071022415900) (lf 137451705688242) (lf 137451705688242)) (node (lf 134156258156708) (lf 806221308240166920) (lf 134156258156708) (lf 134156258156708)) (node (lf 3318163) (lf 990868890009960460) (lf 3318163) (lf 3318163))) (node (node (lf 55528894308389) (lf 1080980471888609364) (lf 55528894308389) (lf 55528894308389)) (node (lf 21743960068) (lf 9298185919634883772444) (lf 21743960068) (lf 21743960068)) (node (lf 62129856897071) (lf 12013748250) (lf 62129856897071) (lf 62129856897071)) (node (lf 3178821) (lf 9445723835731228196878) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 8117306064141126238228) (lf 1335429)) (node (lf 8412490009117514285188) (lf 1080987068958376032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925339) (lf 9372026940224896368670) (lf 1925339) (lf 1925339)) (node (lf 7584211053) (lf 14765416540) (lf 7584211053) (lf 7584211053))) (node (node (lf 221195) (lf 13087653934) (lf 8781641055673546145818) (lf 221195)) (node (lf 97318524477583) (lf 13423149096) (lf 97318524477583) (lf 97318524477583)) (node (lf 16711852185) (lf 8412553061706957799468) (lf 16711852185) (lf 16711852185)) (node (lf 2040055) (lf 8190993954647226564616) (lf 2040055) (lf 2040055))) (node (node (lf 10268893319) (lf 1008913529518686238) (lf 990888681219342384) (lf 10268893319)) (node (lf 93696104730989123072213014) (lf 131956428636256) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 140202833862815) (lf 9372062987713613070400) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808625) (lf 5682263784414951669772) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 120956816408716) (lf 1080971125435793466) (lf 120956816408716) (lf 120956816408716)) (node (lf 95507501207548606221221916) (lf 8486276978811053899804) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1925227) (lf 1112473779751305228) (lf 1925227) (lf 1925227)) (node (lf 3260687) (lf 81373390077966) (lf 3260687) (lf 3260687)))) (node (node (node (lf 2483101701) (lf 3309929) (lf 8707655917696434176020) (lf 2483101701)) (node (lf 8486285992611741450374) (lf 1080990367493259366) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15101173961) (lf 7084360464600666636328) (lf 15101173961) (lf 15101173961)) (node (lf 17248952557) (lf 1071955129416925232) (lf 17248952557) (lf 17248952557))) (node (node (lf 1171471) (lf 16107266160) (lf 8707655926492527198244) (lf 1171471)) (node (lf 35737416622121) (lf 123156845821996) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 9298167914032467279916) (lf 6376087579) (lf 6376087579)) (node (lf 16980599019) (lf 6493947543058389352456) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268876937) (lf 1026927928699289640) (lf 1071977664975962182) (lf 10268876937)) (node (lf 1515577) (lf 139654620758136) (lf 1515577) (lf 1515577)) (node (lf 141302345490653) (lf 9298239993616737894484) (lf 141302345490653) (lf 141302345490653)) (node (lf 116061638510497148122693696) (lf 8117261023746805940236) (lf 116061638510497148122693696) (lf 116061638510497148122693696))) (node (node (lf 122608365592719) (lf 1135012668542779456) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114341567) (lf 7084387479601361141788) (lf 17114341567) (lf 17114341567)) (node (lf 62129722662957) (lf 1153057303689166860) (lf 62129722662957) (lf 62129722662957)) (node (lf 3211553) (lf 90169483231246) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4764803079) (lf 3539315) (lf 9445732846229017837588) (lf 4764803079)) (node (lf 101716705222793) (lf 105563317338136) (lf 101716705222793) (lf 101716705222793)) (node (lf 1744981) (lf 1117002670025932840) (lf 1744981) (lf 1744981)) (node (lf 2056403) (lf 1071977669606621276) (lf 2056403) (lf 2056403))) (node (node (lf 1220629) (lf 1008913529116033048) (lf 8781713118765142343716) (lf 1220629)) (node (lf 132503030833321) (lf 131953475846196) (lf 132503030833321) (lf 132503030833321)) (node (lf 68725718556701) (lf 9150593962542034059310) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658288700) (lf 9445471630853560107016) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8043492070650799079562) (lf 1144008872681259052) (lf 9445804944504986124382) (lf 8043492070650799079562)) (node (lf 12953526425) (lf 9298023787849274884120) (lf 12953526425) (lf 12953526425)) (node (lf 827491) (lf 9150666049822886068324) (lf 827491) (lf 827491)) (node (lf 141304224555201) (lf 120955675049996) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 6510092313) (lf 136352864755832) (lf 6510092313) (lf 6510092313)) (node (lf 96718788228421268288241712) (lf 8412670146501176623132) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 139104127590605) (lf 1112485874916261908) (lf 139104127590605) (lf 139104127590605)) (node (lf 3424567) (lf 8191147080333092323342) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740061028098481635332) (lf 3441023) (lf 140747824168986) (lf 9740061028098481635332)) (node (lf 59926403915789) (lf 138548935098396) (lf 59926403915789) (lf 59926403915789)) (node (lf 12618104422856248672278) (lf 9150620980841263448104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852433461) (lf 6493884492663606050824) (lf 7852433461) (lf 7852433461))) (node (node (lf 117108525703317) (lf 109961632899100) (lf 14764703814) (lf 117108525703317)) (node (lf 1466531) (lf 131954281152576) (lf 1466531) (lf 1466531)) (node (lf 9298167940976811344028) (lf 1008916280579457088) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 115457138711704186634747966) (lf 1071931485487333384) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 4093878293) (lf 1035926879670681652) (lf 4093878293) (lf 4093878293)) (node (lf 35738222026805) (lf 6862945485923151052828) (lf 35738222026805) (lf 35738222026805)) (node (lf 1108016365720846502) (lf 12013600776) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 999876089399001100) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414894044026257412) (lf 1144030862913814612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1468220762757849094) (lf 9298275991627431346204) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 110620845065368920025317422) (lf 1062947928685772826) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3293509) (lf 8781713106670514438158) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3244381) (lf 9445471637450629873684) (lf 1335431)) (node (lf 3154452519) (lf 1135030264486920288) (lf 3154452519) (lf 3154452519)) (node (lf 1810637) (lf 8412490009113151242280) (lf 1810637) (lf 1810637)) (node (lf 7584210993) (lf 16577822828) (lf 7584210993) (lf 7584210993))) (node (node (lf 1155085) (lf 12886040640) (lf 9445795899922336022554) (lf 1155085)) (node (lf 131403519221903) (lf 126455112319016) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711753881) (lf 8412580083304722071596) (lf 16711753881) (lf 16711753881)) (node (lf 2039929) (lf 6051198663690790535176) (lf 2039929) (lf 2039929))) (node (node (lf 10671546503) (lf 1134993976845107230) (lf 8191345257408394657840) (lf 10671546503)) (node (lf 1515671) (lf 126459138850916) (lf 1515671) (lf 1515671)) (node (lf 1008928926708973726) (lf 1117015866312949856) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 70927023743041) (lf 666609714691473420) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 2080595983) (lf 109964048818240) (lf 2080595983) (lf 2080595983)) (node (lf 4362592315) (lf 6641611578635998052380) (lf 4362592315) (lf 4362592315)) (node (lf 7449960547) (lf 16577036300) (lf 7449960547) (lf 7449960547)) (node (lf 3227925) (lf 8117234003248553295886) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3260781) (lf 1071938082557100052) (lf 106501)) (node (lf 26940786647049) (lf 1135039056821846128) (lf 26940786647049) (lf 26940786647049)) (node (lf 131956429390024) (lf 9297996775047603634216) (lf 131956429390024) (lf 131956429390024)) (node (lf 1153054011731837104) (lf 130853897093180) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 96217938911367) (lf 16912572540) (lf 1062939679261163556) (lf 96217938911367)) (node (lf 62126769446953) (lf 138550008840236) (lf 62126769446953) (lf 62126769446953)) (node (lf 14832853147) (lf 9298185928430976794668) (lf 14832853147) (lf 14832853147)) (node (lf 17114816731) (lf 8191047997842755108872) (lf 17114816731) (lf 17114816731))) (node (node (lf 1269787) (lf 1116999921246863400) (lf 1153043558988234822) (lf 1269787)) (node (lf 8120639541) (lf 8855139800492854706200) (lf 8120639541) (lf 8120639541)) (node (lf 1843421) (lf 9298185957018279116896) (lf 1843421) (lf 1843421)) (node (lf 141304359002337) (lf 9445426597056309575692) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 999903581552459918) (lf 116561655455828) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 9150422815860589019164) (lf 12819226783) (lf 12819226783)) (node (lf 13429788191944845590572) (lf 12013649934) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3440943) (lf 8191093037137563779086) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764917767) (lf 3424633) (lf 6493992588950267789338) (lf 4764917767)) (node (lf 828755251310133384) (lf 136349643374616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6241820693) (lf 8855401018067335692328) (lf 6241820693) (lf 6241820693)) (node (lf 1728691) (lf 1071978769118249054) (lf 1728691) (lf 1728691))) (node (node (lf 46732801187861) (lf 1080971123154092056) (lf 11811733552) (lf 46732801187861)) (node (lf 8855301943827497320616) (lf 123157785346106) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 12839492374438441811996) (lf 8412580087702768582708) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304224719085) (lf 120955406614536) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1035923581135798318) (lf 1286173) (lf 1286173)) (node (lf 16711622809) (lf 9150666008041444212760) (lf 16711622809) (lf 16711622809)) (node (lf 7315693605) (lf 9372081021903331885156) (lf 7315693605) (lf 7315693605)) (node (lf 141303419248833) (lf 140746884644876) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 1297089473536049180) (lf 139651399639166) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1153027620231119024) (lf 9150548916650155622428) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8855504637150434525356) (lf 990890334245060628) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3522875) (lf 990869989521588238) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187370119) (lf 3309953) (lf 8707655920994969059354) (lf 110511187370119)) (node (lf 130304007577741) (lf 105563719991326) (lf 130304007577741) (lf 130304007577741)) (node (lf 14430150857) (lf 9372026945722454507560) (lf 14430150857) (lf 14430150857)) (node (lf 16712114357) (lf 8190984947447971807240) (lf 16712114357) (lf 16712114357))) (node (node (lf 6641530511650192507012) (lf 1026927927893983260) (lf 17180917830) (lf 6641530511650192507012)) (node (lf 93089501971846011145191444) (lf 15034024032) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1826911) (lf 9298113881832055013440) (lf 1826911) (lf 1826911)) (node (lf 141304358887647) (lf 1071931485487415304) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6241624093) (lf 1135006071473012788) (lf 6241624093) (lf 6241624093)) (node (lf 33539064504349) (lf 7895963154052764991516) (lf 33539064504349) (lf 33539064504349)) (node (lf 7584145509) (lf 990866690986631176) (lf 7584145509) (lf 7584145509)) (node (lf 3260681) (lf 8191345237617185357836) (lf 3260681) (lf 3260681))) (node (node (lf 99517413499043) (lf 1026938372113596502) (lf 99517413499043) (lf 99517413499043)) (node (lf 1646729) (lf 8855193846986918133790) (lf 1646729) (lf 1646729)) (node (lf 132507192090799) (lf 98417297113124) (lf 132507192090799) (lf 132507192090799)) (node (lf 3227975) (lf 84672327663636) (lf 3227975) (lf 3227975)))))) (node (node (node (node (node (lf 155655) (lf 3244363) (lf 8191048004439824875540) (lf 155655)) (node (lf 99517145063557) (lf 1135024766928781398) (lf 99517145063557) (lf 99517145063557)) (node (lf 1486246157188972554) (lf 8855220868584682405918) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 140203773452463) (lf 11811577904) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 900803497552822404) (lf 10604339230) (lf 990876586591436826) (lf 900803497552822404)) (node (lf 129754184654988) (lf 131951999451166) (lf 129754184654988) (lf 129754184654988)) (node (lf 16711868617) (lf 8412499018511429255212) (lf 16711868617) (lf 16711868617)) (node (lf 16443547829) (lf 5682236760618164142088) (lf 16443547829) (lf 16443547829))) (node (node (lf 7822230220957885309060) (lf 756691608145297438) (lf 129757271130206) (lf 7822230220957885309060)) (node (lf 101716973625493) (lf 16913072252) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451359) (lf 9298167925027583557696) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881518900173848766) (lf 8707863076682223829000) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 86322065875085) (lf 109963646165050) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738221977645) (lf 9150341751067296202780) (lf 35738221977645) (lf 35738221977645)) (node (lf 8121016361) (lf 999873892053663752) (lf 8121016361) (lf 8121016361)) (node (lf 3244301) (lf 8781650055176219508748) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3211615) (lf 122055723565076) (lf 1335443)) (node (lf 11342766215) (lf 1080989264223535204) (lf 11342766215) (lf 11342766215)) (node (lf 15906480269) (lf 9371720700947792756776) (lf 15906480269) (lf 15906480269)) (node (lf 8657969201) (lf 98418102337584) (lf 8657969201) (lf 8657969201))) (node (node (lf 9887652997285959254020) (lf 14362435670) (lf 122056797306916) (lf 9887652997285959254020)) (node (lf 1071953480082833550) (lf 95669054717996) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1117015867253129368) (lf 1080973873275338796) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 1153058410315284664) (lf 8117233999950018412552) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1677910025) (lf 864783496760524840) (lf 8781713125362212110384) (lf 1677910025)) (node (lf 1564839) (lf 131956831289446) (lf 1564839) (lf 1564839)) (node (lf 70925010329693) (lf 1080990367828803686) (lf 70925010329693) (lf 70925010329693)) (node (lf 70926889525345) (lf 8781316788803793485836) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 52228882915343) (lf 1026926277485690944) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 9150368772665060474908) (lf 8523341883) (lf 8523341883)) (node (lf 16040943843) (lf 999897532962947084) (lf 16040943843) (lf 16040943843)) (node (lf 3162395) (lf 6051225688587089690638) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10000343173) (lf 3244399) (lf 1153002877057810452) (lf 10000343173)) (node (lf 3288670217) (lf 1135043458626453624) (lf 3288670217) (lf 3288670217)) (node (lf 5839167571) (lf 9298023796645367906344) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 129754385449030) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 878294296514854936) (lf 1153011673150832676) (lf 1204243)) (node (lf 97318524526761) (lf 131953073193006) (lf 97318524526761) (lf 97318524526761)) (node (lf 16846119067) (lf 9372080991117006307372) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 6493992579054663139336) (lf 2072701) (lf 2072701))) (node (node (lf 87421711769747) (lf 878307491996762156) (lf 8781650099156684619868) (lf 87421711769747)) (node (lf 8120639529) (lf 9371702677753190219800) (lf 8120639529) (lf 8120639529)) (node (lf 7181475939) (lf 9298240000213807661152) (lf 7181475939) (lf 7181475939)) (node (lf 141304358904001) (lf 8117306059743079727116) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 6509813789) (lf 123158725681248) (lf 6509813789) (lf 6509813789)) (node (lf 4362592305) (lf 1008916278163537948) (lf 4362592305) (lf 4362592305)) (node (lf 139104127639781) (lf 999897533097164814) (lf 139104127639781) (lf 139104127639781)) (node (lf 3326257) (lf 120955809267726) (lf 3326257) (lf 3326257)))) (node (node (node (lf 10134610055) (lf 3375485) (lf 96767358402586) (lf 10134610055)) (node (lf 26941055082509) (lf 105563585773596) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785941) (lf 9298167911833444024360) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131093) (lf 1153052358504087662) (lf 8121131093) (lf 8121131093))) (node (node (lf 83418980840616371656237060) (lf 1144021517937393688) (lf 140749300564016) (lf 83418980840616371656237060)) (node (lf 1466419) (lf 138550948364346) (lf 1466419) (lf 1466419)) (node (lf 139103322218709) (lf 9150611980239078457396) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975724) (lf 792708305905909768) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15944730714125) (lf 109964250480692) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 8264852999531353325596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 129757741858980) (lf 9372063014101892137072) (lf 129757741858980) (lf 129757741858980)) (node (lf 9482761497348356702400) (lf 8707655913298387664908) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1351717) (lf 1026937272601968724) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 9371954881531346681884) (lf 1728707) (lf 1728707)) (node (lf 69826572574827) (lf 1071955127537877012) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408193) (lf 1152999578522927118) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 6493992585651732906004) (lf 1106053)) (node (lf 125906229436549) (lf 1035951068926492768) (lf 125906229436549) (lf 125906229436549)) (node (lf 1679499) (lf 8855301933377975222302) (lf 1679499) (lf 1679499)) (node (lf 1144046262788341934) (lf 573491) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 900812294652502148) (lf 11543863340) (lf 1153006175592693786) (lf 900812294652502148)) (node (lf 34637904994319) (lf 98967321215016) (lf 34637904994319) (lf 34637904994319)) (node (lf 16711950549) (lf 8412526040109193527340) (lf 16711950549) (lf 16711950549)) (node (lf 1040503) (lf 639585917903945736) (lf 1040503) (lf 1040503))) (node (node (lf 5838659591) (lf 954849991749959710) (lf 140753327095916) (lf 5838659591)) (node (lf 1098979476296319124) (lf 123159664394326) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 140202833862875) (lf 9298239982621621616704) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841393) (lf 9445795890026731372552) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 86321998758028) (lf 1026927929907249210) (lf 86321998758028) (lf 86321998758028)) (node (lf 33538661785629) (lf 7822194192156302082076) (lf 33538661785629) (lf 33538661785629)) (node (lf 8121098281) (lf 806222408020246540) (lf 8121098281) (lf 8121098281)) (node (lf 3162383) (lf 9445804899425009385484) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3375457) (lf 792714902975676436) (lf 1089541)) (node (lf 11745419399) (lf 1135032459752079460) (lf 11745419399) (lf 11745419399)) (node (lf 7449862223) (lf 8486285992607378423848) (lf 7449862223) (lf 7449862223)) (node (lf 17248952559) (lf 1112511165563125808) (lf 17248952559) (lf 17248952559))) (node (node (lf 918828891447050372) (lf 15301959780) (lf 792723699068698660) (lf 918828891447050372)) (node (lf 1450033) (lf 13423181868) (lf 1450033) (lf 1450033)) (node (lf 8255152219) (lf 8412724198492798189612) (lf 8255152219) (lf 8255152219)) (node (lf 8523833403) (lf 9445399573259522048008) (lf 8523833403) (lf 8523833403))) (node (node (lf 10268893333) (lf 1008898684836642856) (lf 1062971565098647612) (lf 10268893333)) (node (lf 2023591) (lf 138554572243056) (lf 2023591) (lf 2023591)) (node (lf 1585337444088922204) (lf 1135039060915486832) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926621089857) (lf 6493947545257412608012) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 122606218076303) (lf 1080971125838446656) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953575611) (lf 8264952078723155656732) (lf 12953575611) (lf 12953575611)) (node (lf 68727060930667) (lf 1071955127001006092) (lf 68727060930667) (lf 68727060930667)) (node (lf 3293467) (lf 8191048001141289992206) (lf 3293467) (lf 3293467)))) (node (node (node (lf 11074183301) (lf 3359091) (lf 9445723839029763080212) (lf 11074183301)) (node (lf 101716705222821) (lf 1144052856904466556) (lf 101716705222821) (lf 101716705222821)) (node (lf 14430134419) (lf 1026930677478359080) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 140754065293382) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 109964250251288) (lf 9445723847825856102436) (lf 14161191059)) (node (lf 132503030849705) (lf 105565196386356) (lf 132503030849705) (lf 132503030849705)) (node (lf 68725987057749) (lf 1117002670428586030) (lf 68725987057749) (lf 68725987057749)) (node (lf 70926889361469) (lf 8191093033839028895752) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 120407060603027) (lf 1035922481624170540) (lf 9445804943405474496604) (lf 120407060603027)) (node (lf 12416622745) (lf 9150368770466037219352) (lf 12416622745) (lf 12416622745)) (node (lf 15504007331) (lf 9150621013826612281444) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751809) (lf 96766418878476) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 4362313753) (lf 126457260564582) (lf 4362313753) (lf 4362313753)) (node (lf 8657575997) (lf 1117002669220626460) (lf 8657575997) (lf 8657575997)) (node (lf 132507057823949) (lf 1153019920428040206) (lf 132507057823949) (lf 132507057823949)) (node (lf 3522869) (lf 140747018862606) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740061028098481635332) (lf 3359103) (lf 122056126218266) (lf 9740061028098481635332)) (node (lf 59926672416781) (lf 126454307012636) (lf 59926672416781) (lf 59926672416781)) (node (lf 134705007206549) (lf 9150611973642008690728) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566517) (lf 5682227753418909384712) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 810733704162213916) (lf 15838576700) (lf 117110136283283)) (node (lf 417811) (lf 123158187999296) (lf 417811) (lf 417811)) (node (lf 139103053717661) (lf 8486529196882861523002) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609204256988) (lf 74771488800776) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 51129237069837) (lf 1008913530995081268) (lf 51129237069837) (lf 51129237069837)) (node (lf 1126004372998078618) (lf 9371657643955939688476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1892455) (lf 806222407751811080) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 1062926485121630220) (lf 3416479) (lf 3416479))) (node (node (lf 55528894341157) (lf 1117009265149542484) (lf 55528894341157) (lf 55528894341157)) (node (lf 21744091140) (lf 8855473069064303984668) (lf 21744091140) (lf 21744091140)) (node (lf 69826438324271) (lf 98416625942554) (lf 69826438324271) (lf 69826438324271)) (node (lf 3195205) (lf 8707863079980758712334) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 8191093040436098662420) (lf 1597573)) (node (lf 8412526037914533249156) (lf 1117015862219309152) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794187) (lf 900814494748737576) (lf 1794187) (lf 1794187)) (node (lf 70926084202605) (lf 14899634270) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 1155211) (lf 13087703092) (lf 8707863086577828479002) (lf 1155211)) (node (lf 131403519221927) (lf 116559507521576) (lf 131403519221927) (lf 131403519221927)) (node (lf 16711950537) (lf 9150422824656682041388) (lf 16711950537) (lf 16711950537)) (node (lf 2089207) (lf 8707502788712033533960) (lf 2089207) (lf 2089207))) (node (node (lf 14429659287) (lf 1035914785042776094) (lf 999895880608301104) (lf 14429659287)) (node (lf 1515699) (lf 136354475212896) (lf 1515699) (lf 1515699)) (node (lf 140202699612319) (lf 9372081002112122585152) (lf 140202699612319) (lf 140202699612319)) (node (lf 70927023808609) (lf 6051198665889813790732) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 990878240020267148) (lf 1116994971498381370) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 95509714830349899919622172) (lf 8855211860285916020764) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 7449976939) (lf 806234502648332300) (lf 7449976939) (lf 7449976939)) (node (lf 3293455) (lf 6493920524759159963662) (lf 3293455) (lf 3293455)))) (node (node (node (lf 73733) (lf 3178861) (lf 8781442893991406600212) (lf 73733)) (node (lf 1384489) (lf 1117019164512288870) (lf 1384489) (lf 1384489)) (node (lf 16174915785) (lf 8412526037910170271784) (lf 16174915785) (lf 16174915785)) (node (lf 141303419347121) (lf 120952453562419) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 9961593097067773902854) (lf 16107724912) (lf 8781442902787499622436) (lf 9961593097067773902854)) (node (lf 62125695688745) (lf 125355869110316) (lf 62125695688745) (lf 62125695688745)) (node (lf 14967087323) (lf 9371954890327439704108) (lf 14967087323) (lf 14967087323)) (node (lf 16980599003) (lf 693629113432489992) (lf 16980599003) (lf 16980599003))) (node (node (lf 12416393365) (lf 1035935127954047016) (lf 1153042459476590662) (lf 12416393365)) (node (lf 4362543157) (lf 139654889193596) (lf 4362543157) (lf 4362543157)) (node (lf 1843423) (lf 9372026969911710318676) (lf 1843423) (lf 1843423)) (node (lf 116061638510494949099438144) (lf 8191048000041778364428) (lf 116061638510494949099438144) (lf 116061638510494949099438144))) (node (node (lf 855771350710796430) (lf 1135014321366990912) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819325103) (lf 900822190524940316) (lf 12819325103) (lf 12819325103)) (node (lf 13429788193594314408036) (lf 806229005224329230) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277089) (lf 6493992582353198022670) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1543626759) (lf 3252619) (lf 8781713109969049321492) (lf 1543626759)) (node (lf 6789194545579406164104) (lf 13423018008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 6241820755) (lf 1135017068535447592) (lf 6241820755) (lf 6241820755)) (node (lf 2056371) (lf 1153057309057876060) (lf 2056371) (lf 2056371))) (node (node (lf 29139004497941) (lf 1026904287253135384) (lf 9445795905419894161444) (lf 29139004497941)) (node (lf 132504104607917) (lf 136351522422836) (lf 132504104607917) (lf 132504104607917)) (node (lf 12839366271999406669852) (lf 9371954891426951331886) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 141304224768237) (lf 96766150443016) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 8043618172539944263818) (lf 963865987097739310) (lf 9445804952201567518828) (lf 8043618172539944263818)) (node (lf 16711688377) (lf 8855446045267516456984) (lf 16711688377) (lf 16711688377)) (node (lf 893029) (lf 9298240002412830916708) (lf 893029) (lf 893029)) (node (lf 141303956250849) (lf 122055186694156) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1297071879068287000) (lf 136352865214584) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 141300197744817) (lf 9150539909450900865052) (lf 141300197744817) (lf 141300197744817)) (node (lf 139104127590573) (lf 98416223289364) (lf 139104127590573) (lf 139104127590573)) (node (lf 3506487) (lf 8707655914397899292686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1188972293469052934) (lf 3539327) (lf 792718201510559770) (lf 1188972293469052934)) (node (lf 59927477723149) (lf 139648446742556) (lf 59927477723149) (lf 59927477723149)) (node (lf 14967038163) (lf 9298194933431208296488) (lf 14967038163) (lf 14967038163)) (node (lf 16980582645) (lf 630578718649188360) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516071190661) (lf 109964250284060) (lf 14898937926) (lf 99516071190661)) (node (lf 1466515) (lf 136352327729216) (lf 1466515) (lf 1466515)) (node (lf 9298167940976811278492) (lf 1026930679088971840) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 115457138711704186634616894) (lf 990866690986786824) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 6241361941) (lf 1080962875944468532) (lf 6241361941) (lf 6241361941)) (node (lf 35738222026797) (lf 7084306414808068325404) (lf 35738222026797) (lf 35738222026797)) (node (lf 135255434215590) (lf 9127780360) (lf 135255434215590) (lf 135255434215590)) (node (lf 3178761) (lf 1062926485121712140) (lf 3178761) (lf 3178761))) (node (node (lf 88255274414894044227608580) (lf 1144030866671910996) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1468229558850871302) (lf 9372062967922403770396) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 110621361578709332567638062) (lf 11006271524) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 3342661) (lf 9445795893325266255886) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1597575) (lf 3277149) (lf 96766955749396) (lf 1597575)) (node (lf 6912548903) (lf 1144037459983581280) (lf 6912548903) (lf 6912548903)) (node (lf 1941709) (lf 8486276985408123666472) (lf 1941709) (lf 1941709)) (node (lf 70926084202545) (lf 15973376110) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 24740957888517) (lf 13087801408) (lf 96768029491236) (lf 24740957888517)) (node (lf 131403384938639) (lf 131952670539816) (lf 131403384938639) (lf 131403384938639)) (node (lf 1117015867253227720) (lf 9150449846254446313516) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 13872528070710259515448) (lf 81372987424776) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429708439) (lf 1144001176099864606) (lf 8707854091473201627184) (lf 14429708439)) (node (lf 2023609) (lf 131956697071716) (lf 2023609) (lf 2023609)) (node (lf 1144037465621479582) (lf 1035953272043389028) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 70927023611969) (lf 666609715362562060) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 6375596059) (lf 954868683447631936) (lf 6375596059) (lf 6375596059)) (node (lf 4362592303) (lf 7084333436405832597532) (lf 4362592303) (lf 4362592303)) (node (lf 8255299691) (lf 135799081762828) (lf 8255299691) (lf 8255299691)) (node (lf 3277077) (lf 8191020979543525720078) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3309933) (lf 990873288056553492) (lf 2483200005)) (node (lf 3288670245) (lf 1135039060579942512) (lf 3288670245) (lf 3288670245)) (node (lf 15034056904) (lf 8265006128515753967656) (lf 15034056904) (lf 15034056904)) (node (lf 111830139851395718072385586) (lf 120952453644339) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 86871016292486) (lf 16913031292) (lf 1071946878650122276) (lf 86871016292486)) (node (lf 11215908654132681343016) (lf 139649520484396) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 9371972904725949218860) (lf 14967070931) (lf 14967070931)) (node (lf 17114816699) (lf 8707556831907562078216) (lf 17114816699) (lf 17114816699))) (node (node (lf 32437673631771) (lf 1134999474403246120) (lf 1071986461069115462) (lf 32437673631771)) (node (lf 4362543145) (lf 8412426949922274918424) (lf 4362543145) (lf 4362543145)) (node (lf 17248821469) (lf 9371972933313251541088) (lf 17248821469) (lf 17248821469)) (node (lf 141304359002305) (lf 90169349013516) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 999903581552427150) (lf 116561655914580) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 17114325167) (lf 9297996768450533867548) (lf 17114325167) (lf 17114325167)) (node (lf 13429788193594314358828) (lf 9530433550) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3178801) (lf 8707601871202370748430) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4765048839) (lf 3449251) (lf 738675005310926874) (lf 4765048839)) (node (lf 828759099802173576) (lf 138548666662936) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7852433429) (lf 8412724196293774934056) (lf 7852433429) (lf 7852433429)) (node (lf 9224480056518695862450) (lf 1153043562411065438) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 83417800140907063963435012) (lf 1116976279800709144) (lf 120958090969136) (lf 83417800140907063963435012)) (node (lf 1080961229026328744) (lf 125356808634426) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 139103322218715) (lf 9298023803242437673012) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 122054918258696) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1946378261) (lf 1035935128356700206) (lf 1946378261) (lf 1946378261)) (node (lf 9150449853405299277976) (lf 6198817663272125448220) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 130307497681061) (lf 9150666050922397696102) (lf 130307497681061) (lf 130307497681061)) (node (lf 9482770506747171700960) (lf 792710504258076684) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 1297089473536049176) (lf 139651400097918) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 140750441922744) (lf 9371909845535072895004) (lf 140750441922744) (lf 140750441922744)) (node (lf 9298240007368015970476) (lf 1112510064172433428) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3309885) (lf 1071934784022216718) (lf 3309885) (lf 3309885)))) (node (node (node (lf 110512261111943) (lf 10201686040) (lf 8781442897289941483546) (lf 110512261111943)) (node (lf 130303739076749) (lf 13423067166) (lf 130303739076749) (lf 130303739076749)) (node (lf 16711868629) (lf 9298275998224501112872) (lf 16711868629) (lf 16711868629)) (node (lf 16980549861) (lf 8707493781512778776584) (lf 16980549861) (lf 16980549861))) (node (node (lf 7822122132367603810436) (lf 1035913685531148316) (lf 122060555403356) (lf 7822122132367603810436)) (node (lf 93091568025198314593337380) (lf 15302459492) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 69825498701911) (lf 9371900858127027437632) (lf 69825498701911) (lf 69825498701911)) (node (lf 140203773386943) (lf 1152996279988043784) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 33537050976269) (lf 1135014320561684532) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570860085) (lf 8264898035527627112476) (lf 68723570860085) (lf 68723570860085)) (node (lf 8121016421) (lf 990890333439754248) (lf 8121016421) (lf 8121016421)) (node (lf 3293449) (lf 8707854071681992327180) (lf 3293449) (lf 3293449))) (node (node (lf 125905692565667) (lf 1035945571368353878) (lf 125905692565667) (lf 125905692565667)) (node (lf 745551) (lf 7895981169550786134046) (lf 745551) (lf 745551)) (node (lf 140203907735783) (lf 999897534573559844) (lf 140203907735783) (lf 140203907735783)) (node (lf 3293511) (lf 6493947549655459119124) (lf 3293511) (lf 3293511)))))))
set_option maxRecDepth 524288 in
private def p32606 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1acc38281b70a3926864cf89a3082e103c27889b5099e40924abc693074e08ea1b9c09b06e61ae435f89b50e2226e23e8c473004a008420b845306320c5c34987d1021607544f1867501b626843298957131a1ae44a58a1b0e26287a4abc6750d26255a4d0c09b06e626344abc39d0475213e3ba884f0c7d239640991608fa30094010841708a6106401191e111a6481447241c18ada11cc0128021082e22842488453092e0d743518357062e222c19c86950832008c0e089570fa2478446988e58e661c7c46d88e50d66197c2a8898b8b9a1b9a3e8c31906721f4408582e90d26026c223867501b604ac3d087a30eea1dbc40987cb101e4584180846106ea149c8e5898c92af1a4c4cf89a31196111c33a80db021604ac3d087a30eea1dbc409880f22c2149c23041c19142124424b835d06ae0c7418d831911160ce417c82e90ada1a54011801112b2085c0e0899f1196269c33a80db021607b40958303121a1e8a0e0c02100220be40818473082e026c04c92051316255c28d81c103aa105c239851b13c6282c50f891301b607b4284901693170754509858b141525662a4857692af17fc2bc490f8fce243643587ca91a31afc38247d1863a0c6404d8099039206dc487423b86720ba4121823b22ea0c0a303c7750fa20c522b6c56d090625622b6c6950c0e1a9c1ae83570ada121c4d088d103aa27e22b6c6950c0e1a9c2b68957138a1a54353835d09420d5c18e831913161a543538357133a1a5435383190e3e24341ae88cc921b04244ee86b30e0a1464486498b813602648f08109131626d448e871f03821464526498b8e5626724b0c97d0e56258a303c67d0c0e008c33e80110cf2085c33d86771116105c207802112c2121c241848b09e2040c4e289bd131607b44e4498b919a036c80a84cf13b1261e472871111c125ae01180190e061c1430185ff08f247ba4b0c6790cee190c34a888b13fa28144ac89f90e561c9c38889a1140228241da85810e0617fc4ff4959892e27022b6c56d0922255e23f89c08adb255c2b689e1090e26f24abc3510c0f25ac24389648adb0d5c2b686912412181c24388a08c0f0c7418c809b013226840e481b7122115b61ab831b0632222c04c896112b226844c5856d043a255c15686010c0e280438e8a0892b30d5c243899d1116258418d869512b2194c2bb4961930e481a4acc319062e026c1b984831116261c904831b013225840ea8a1f131a1c742b68a13043a256430082ac92c30c6418b809b06e6121c241869511161c0c2ff8607138a1ccc4c98961043a15b2904c35d06ae0c6434a88cb11b22344241920591a64784399871f11b6239435985ff0e05261e10f92050ada261c4c5c319062e026c4c583730d7e1ae450487131409481e4ff84871399261e18c83170136121c24189c5130e1c7c1b986bf13b948161ab89a1090e26722b6c67505d20d743518357066a0e741ba83150fa21dd43e4830105fe036c0f381e903da234446488d7090647842eb856ca40708c43008578a40319dc35351ff876a1acc8fed1f70e0947ee04d8905123e25544cd813f070241a28fcc657066547de20b809b0132009401180190022147408881b6a3eb035c80851f393621ccc50b51f182460cca8f7c235066547b60bd8f14a3d705840b28f20a3d314640e0494b85e61a5c35f865e9287250c0f581e912e1250e4a581ed1285479e178830ca3cb025c011801123c70a1c10a51e191a6238439588caa3bf04d404551dda13e438c13a8f4ea3b709dc86d436585d60d928ecc87110250aa63598702854f0a9c19382a8a3af03848eac7f30f3f21243cf51d3897a05528e8c2f306da192c199430b85e20c2a377c6ef0c861baa8e7c2f30d720dc28e6c67f0dda194c2b251cb85e60daa8e4c6810dd9159e34c822d0a9e15d21f2c5670c8a15b21f0c3e506320f82622cc49187e1c5c6224d6786320c9c12e4d0d9a1a35943898d66a38f1a142b151c58e920ed438251c386b2097a8e0c04d22c546fe04b804b015946f61ec83d7066520d63fa85910edb1db441a51bb812e09fc213804d015d46e68cc91b7a33a20ee41d91b590ae1fc28d9c32707b946c6212804b031a02b28d7ca49142e1c7c4d851ad84f202ba8d5c6fd0a76183420a851a84c308a42bc425b84b60c6c13041118226044428e8417005946a604c80c0925724ac2c389cc929f253c2c38920a34f00ec13391a58146468e16091a18f0a21943e0519f8c4646628b1c09722c546762ab803707dd466e051876b8f0e1dac3f883eea333155c2dc519786960f7a8cac7892327212440f51918aba010c1f7518f806a090c039518d8b42106a8c5c639088546263fa87bb90561eea8c3c62b0b4217728c2c2910171460e261841a814702440515181808608f48bfc05500e502e604980b8a2fb010c11f855b03e545ee23a863f102a45e643588508ff3218c3fc51778c3216e28bac3150f9221c43e8517384a202228b8c05b017145be20f862b088103c61e086b301e145b63c1916b90c61e3a8b4c8630f4d459e3d488650f21459641f882b0f15458e21080aea2c3111c23a40f18d2e145439e870481d303a4078802ca2bf1a6411483329abf1afc1b7457b846215ea63ad15f1abe162c63a515f8afa160463d515d8afa34b28adc2290ae9045e23d81170951456619b837507a9) (ReplayFast.packedGroup 6 0xd24346888b117a226410e82eb07061ab41d283650fb61dbc3e983150216228424088a69223026c04c8515037123ee34b802100321c0c382896b126614548f847cb81360bcc6af40d781ae23920f6c1c1076a07b41a583dd05ae0e3a375c10b021224420f6c38f012e0b5c0f68286871f22f439088b483db025c011801105ae174410b828083d722ac0f5838f03821cb439187170dd624840f688fb0f962502490c93f124224e41bec5d30ddd07b60e08723117a1bac0e0872d03d60e3c04d809700460044359894512a215b437789bd0dd2065c4c985d70d06240410b8a2712ee0df40f689c4928b1bac1da86970d661c0c2ff81eb071e25140e0494f8d021ba24a2c6ef0ba6253a375c1c10e621c5c39681eb071e267c4a289ad1372174c35986ea83d707040f588d712ea26ae4dc8731143d25d60e081eb135624bc4d1872f12ea284a42ec85f10b926ae0e0899f0d661cb439889ad1337249c34b85870b1a26ac4d389998bfe15242ba83270e0507ae1c781eb038125d634b85870b1a283c50585ff0a9215ca4aac941143e1c3450d49418e461c5c52648c981320b444644933804600642ff8603046924962c3897483d7098c04d8097004600442b688ab0e5a1c8c38b895503d624fc49289410dde1acc4de85cd0dd2065c10a89330d0623ac491838103de27120f5c26311561cb4391871712aa15b40f5899913360ed44e441eb84c622ac39687230e2e25544e081eb076a272445e49c58136025c4e249c98d2e1bbc35985cd0e0617fc2c3858d144507ae131809b012e008c0088905149a0e0437785cd042a28cc0f589c5a176417c0b78f429383230404b809b032e22f44dec02100221acc37486810d06040a4aac419081e290451e86ef0d66177447cc67f0dd10f265098715143d0e3e0e0869d004200441c784a311f2040c1e4834b07be0ed4469c8ab0e2e23021e4c8d711a61cc446589b90792072c48548d391ae234c4d18a1f0792072448948fb8e5a1c5c52082d712a923e61c7840f082e13cc476c09b012e063a188c2f106210e3e0e0846b08d20e3a46bc7170e32268a464c603054d15b604d82f30ad91f2e04b8a4112aa174c143438f882e103c04d8097031e13dc8e7838f11ae23e439687cb07c223240e8890105ae23b2464c8c905ae236a47cc09b012e063c4b688d311f2263406b837d1e3a23c60b0900091af026c04b818f05e20c3c1a588d70f971cb438b8731137225144d686b30ba61b9a1c7c09b081e105c04b818f09ee008c0088263071e0bc4188830f042a0d2c46b872d0e2e1cc44dc87cb1359235e46988f9039e268a1c7c2630136103c20b8097031e13dc8e780230022084446b892f12da234c47c81e9071e47d246bc26300460044108809b012e063c39687170e6223ec46b88f11196074447948d78db6235a478c3e10136473c04b818f0dce26f40f4838f2022417c0af863912010e3e1c7837b11e126f64bb89810c5a1a5c1da870291f7026c04b818f118a074447548d78b1a0f9447d81d111ad2686486885a933f267c50d87251345267e39187311369250e08983c1036d06f61d981b6837306e419481bc91cb026c04b894311c9261e34b91fe92fb1e143dac8650f6925c633f85cd12c7158c32986e487930f041e44961942e0d2c1ef83b30396246a4abc6830dd11fa63b987e891cb026c04b88e4928747ac8f648e5a3d64012466c53d09e51f462a485628adb0ebc1b543c98136026408f91e886e70d2c34482f1004600441b941c1838222e21b9c30d061e11ac37785cd0ba608520e0c1c104760dcc248896486e708ec0e0856d0d2a222c1b9896d079219e4353835712c62584399871f12ee26043e5c5cd0f471acc37343c9847625b423980250042105c22986950832008c4b883c90d4e0c5c18c835712c62584399871f12ee2604359865f0e0617fc2a843c98d2a190c33b896112fa1c9c388897713020ed438185ff0b0225d21b9c23b092e259219cc6950cf2256418d86a684771a5433e83510d4d070634a888b0046008400c801105f2070435386450cf219ec10b823b0936125c081808b137a27240f688cd01b63a742c585810aae091c4e889cd2032403c31685728477008c17c80110d2a07043538679042e19ec33b86610c86222c2b6823b06e60ce44f889e70e4e1c444f589f5076a1c0c2ff858113d10ce6445856d0d2a070435386610cf219dc33d802305f2004410b83730476103c20b84f10c860ce423980210f4628bc3938711144e28cc1da870523ee040c46b83c912860b5c1f147a3881e105c27884730d2a1e8c24e89d90e2227741da91fc8f4707b419c82f90042004408183c911c2261c1da87030e4e236c2c085ff11b10f2617486930216036c18190150f92149c3ba88e486e7103c20b84f100220ce417c82e90d2600844f18a0b1436111c0f689c5093a040c46980db060640543e486c90aaa213a11dc33905d21a4c1b987d113c6282c50d81ed07160bfc3e5876f0f46271424e91e10216036c09583c904751f461b9872b03aa478424e89d886e7103c20b84f100220be4010899f1346269c4da81ed099e267424e810323c2036c80a41c191160be42b684730d2a105c04d80990042004418b8319063a0d5c351835d1142125c248810303821f444cf89a3119619d406d810b06e626144ab89b91342)) (q (ReplayFast.packedGroup 6 0x220c44c838505d604fc1b34961813602640dc85391282246c44e4959813602644aac31d063206da48dc09b0132246a4a0c95521ce1c4c4a08911118125064a0888692ab250404d8099110e14e40dc495382c205947b1487190e221ba4a0c941078a026c04b819b032a07124a0c531128225464438949813602644a2907b033a3f524a2c09b0132067c0d18fa89283026c04c8911037214d48738713118124fe25a81a7028524e619483e2926703240a1492f8fca028a493c7910fdf21943f7492590760fba48dc3b307c60c740db4909828624168b4878291f7237c05048e188d613ca46fc3ed0fcb1e343f187f68eeb1ff442b879282231dd43f240198136009401180110032026446d81b90a320f040db81111156075443f48db910e073445548cb910e072443f48a180220064449c135010d1f3642f87cc8f97036c18044e79436075447043c9877a0a8a06ec0dd079210ec45041c5910607144434373845215da06ec8b507920374247868109ce24cc44940dd81ae0e941a980dd020b0ed41ef40dd81ae0e941a983c9114e026c0108011123203741788683118a473c18680ff040612641ef83b323f61c544ea40dd914e1f2c04d80990042004408288cb0a6206e406e871511b60dcc48f40dd813602640dc89ef12f6246c06e83729197008400888a7020a03643e54893912622e23e5c9030e2a24123b8c32902750e9646f83c901ae24644d8871513720e9433f8589134d0e96078890b133a123424c88cb074a14c43b887ca874b126449984ed0749237e1e480d70e5e249434b86b3121224bc2468499124e1c1447d83270782246c46f86450aed249e04d80970a621dc449348df8d2e242446f893309da070c48149338d661ba2497c69712122752493c0d9124d23ee3598697083223ea493c1911205249638e872f01ae246452449238d2a4802490c3fd087d23be231865e91af19fc2e686e48b6b089415643c98b6a08ec1e480d711de235c1e449178caa1ba21e4c0d70b6a0bc41a68683061a0824101830f0832105c20785dd0dde1b9c23586b309e60f24079823b122e258446f45b581ae16d448cc69512130d6c90048fb8e0a1f64409c3bf0c1516d645c890901ae23ec48b8353004600441e48813076a0f7416982190b69242606b88fb122e0d4c011801114720f241da83dd05a616d44848218922f245c5098a390e6226b248bd1f3122e1cb44d145b591f6026c8e785b5121222e4409c0d708320f2448b872d0d2e1acc40989a29213035c20c8a1314721cc41e489ad0d2e1acc409c353076a1c0c1ee82cd1026182a2dac909081e10642ee899712f628ac4a985b51471242648c872d12ee264c513890912a1246620784190bba26344b68a13141625242dac1ef06f616d485e49178e5e1cc4509490983de0dec85049078cfe262a47fc3270632097a47dc8d701ae23be47288b911561cc444e48e586a60ed416c83dc91af035c46982d907c1234e46991ae87930f24396871714811a9e34a835b0d4d223e34a86a6902708a44ac480f81f213ca0e0c38f1025035e447880f0382035c46986b311ae24bc4d1872f14261a5c2c3858d141e266450548d783821cc406b880f111e234c39689ad0d66266a469c8d71355035e06b888f101e070446c88d291b7260406e89f491b3122445048d3930e234a464c1831e69036606c88e4911f0704407899f12aa0ed406b87cf86aa0f7a3b9c7730f9d0c061748300901f035c24c88a08fb31a5c3598700838b071444e43738136025c1b98f2302c2401a1b9c09b0132068c0cf8f9083db194c2b141eb90d6203a06cc09b012e232206bc1ed1182070406b870d1179035e43f81eb114e026c04c888301ae14c40dc81c3110d035e0f587d9114e220c1b988c5111e035c06c488f8fb20dcc46281eb114e12344b280d711e90dce0f588a70042004407e87d903da07ac0e080210022229c07f848d06e6223a464c17302be05dc79a48a789da229a462c2f106961a0c18748a78136025c0ca48938e2a2302447c9dd0e2a27423ecc1ed0382227438c88c08eeb1dd43ec836491171a644ac47718136025c01080110a27065407f43a5813602640dc88f31196070c48541ed83d6070434b81ed0d660e943b8853109da24448e28513111623cc0e188ca91171cbc0e488da8ee307040f581ed074a026c04b87711116231449383b5137a0f7c0ca834b11d6035c491488b838207ac0f6858f11151f2e04d809703221f2a06cc96901b223ba445c3a511691dc639788b48a27242c3978918874b1dc448886b30d2e0e9429884ed0e0217fc2898893111e07243e5c1c311e51bae2c388fe8a27222c46243a58d661a5c34e83a50a2614dc380451386521acc34b86ff087618ac37286470d0211ec25243a58ee2244435986970f961c0c38285ff0c0613f428988a706921bac44583a505d626140e489089117249c0e489068ee32444359888b0d2e471428988c9076a1f2c27e87030bfe229c3758349074a0b9c17488fb069624921d2c68d0b0e25744c889ff043a0e9418a87d70ee2205c8b089e9091a24aa1c7c87110b107b60f6838e914f2314449c58711b1223e2c389168edf1dbc392872113591dbe51e872f13690e3e0e088bd0e4a22720f6c1ed111e07041c7876f1192224a3b7c1eb03821dbc43f40d981b223923b7c3b50f96) (ReplayFast.packedGroup 6 0x1f6a415c82b10f91f7e41587de904b212443d400d90ae00323fec8570ff91f5643187d49017218c421480990c6209231fc8550c7d201e429863e880f20242034805900e101a401c805080d1f5e40584068fab200c20343158fae0c523e9c7d506291da63e98314801b1da40065171885a024c8b843738d320dca154c6970551474e34c920291cb1d1c472515b8136474a130c69904c1055e04d815682a7026c0a94159813605620adc09b02b5031604c80c48e031a5c380437185e60dc2384c6970e111c0e34b870282ab026c0aa445387ce114a058c097016102ce04b80b28157025c05547078d2e1c1a069c2f701a50c3e178830e8aef1a642bb457b8d3215ea2b9c6990ae5242634c915a8aeb1a642ba45798d3215e22a8c3e90aa102fe04c80be815f025c05740ad812e02b223dc69b08f519463288908a3df1d2c48c40d78e16035a8d8c097236147b622a84f29053212441451eb8fde1de26afc4bb1abd47a614a8332909720ac42551e38de617da8f0c04f042947161f7883b0b71023e22a808e8f031f8c3c0408f88e60494250408d811a003c04751af883a150422151a78da213628d2c05511d145e629c876484370c5431f91790fa5084e10d80150425030604c8069053e0302848c67f0dd940460d483329abf12e432f4c7f8f6607724c0c76313021d923d4c8650f5129361a983da903707843dac7b51035292633b86e6941f026426181af141d29165228f3102ca3db2522c16102f64202520c26f1ea128f6123807694671de43c2c8650f0928be102825a94570f4c3658af8944f09bc8774a2387a61b2c6874a1f8a6e2bba50dc5370879285e01889c4936726944dd87171365207e40f88490fe5284e25b84f2941f055400d80be9417282c7be81711e6d282e0b681852121282635e836a940b1b442dd4a018062091c05191a1058927fe63f8c670e2e32024fed1a1058527e60308047010927d64bd84f693b30ecc4ec81be8f870d543e1813a93e3091c54949ef82f2058c0be8f3493d71b3457c49e98a7612124f3c4210885278e57d8aef0e2e2bda4f0c52d09b10dbe179836e93bb14b468349d9863a0f6a4eac46b09e127463db81d6939b0f2c16147c78fc61f1a3d3c00f0f4d1fc642b87f12339238629888e09393091c03749c5848e45fa428c8510c7d267e00e82148f4f007410841db8f4e267c0ed49c1807a155c8cd49bd95ea26e621d8ae8936b007c20d479b8ef201e6432879a80ef01e400080768f870ca41ed477b858a1dec42b87c2924b46642ab892492b3014c4ac479d90ae1e724d8c7a710c61fb24d6c225054926ae23e851c86db0bcc1b649a782520ffc4d1c1d70f4e267e43187b292a71bf44a9499d80c2266e0228088933316a42d3865e8187026406149978796077241fc03d107e028a4c9c00f003a478a4c8c217060e0cca41fc78b105620fc8cc498d825200cc4c5c0c901bd1e8e25b89510f46147a4c3c6ff0a3d261632286530dd9260633b86ec92f71ae41b6497787d2197a4bac3fd1db524ce29384d888070c1c08143ff88060ffc499496d8a76110a4b5c26d04d63dda3c6c7e30f1925a603091a88f6f21243db496588d6040a4b0c86510352566123807292a714e428f4951896e1bf429a851e92931a04373491f812e247a4a2c17d09b1250e04d80cd23a5250604c891f80c202fa48ec0310145246e20589138d361a5c28d490b8aae156c86a49098646196c2ba4835906a0fba47dc4690d46128a474c03100e523660b0886f019224223d6c8490f59234611f91a6919716ec45ec839104122d617b82f50059229e137889d8062091c8d2408b824a0754045823705891f1641587c4913300f447d487f8042004c21380b290df024401c8173014120e6415883e901b105428e47458d7a1a5c3a2850f0e011e3e2fd841a8e0b1a5c1dd88d086d71a5c382430d85e60c3c186836b009e07f4066802c8edf0d6c12f452385e203cc1a7830e890b18bc22143ad8ede26c4522872914710e3e3c788630eed06f64068406827f215c3bd4019827e22f400c83e1071e006439f81bd11310e3e09f88bd071e00643aa891b110d0e3e4a4838f1106071c1d6853111550e3e4a48019027e0e3c0de88bd0e7e0f821c7c13f114e22f20e2c38f10dd006644e809b013207140dc84170032121428d852311b221fa291c1d51155139e432883881bb1c2c06e4485813602640e281b9027e22f429c80dd21cd071600c813f038a439c273848501ba26d2242d0e7027e105c45a89490a46121446548b581ba2472273c1c521ce006420b851f1292244c485871f123d071600c8417038a147c44c41c58136025c44c81c50a6a06521d2c90f06010066273813f003222d445e873d074a439a273c13f01360264474873b0e8a26d450d81cd09ce250c48e48e9a1ce04fc06e88bc918306444744019803222720dec4170136026428f851b08f206f23a4c3b50e8e0f8a09fc13f11561d24460887f0396221c4ac88db87660f6a460c8990e9204fc46c841723ee0ed428d4899813602640dc89508e9304fc04c88ab0d8e105c04d889d0e56006446d81d521ce1d840dc887f0916146a09fc941113a0f844a0813f11390eb604d809712a63cbc1b3c17b20f104fe3a4870b12c2026c04b8887118225144a4868f075a1aac29a86f710e621ac3ed81950ada))) (q (q (ReplayFast.packedGroup 6 0x348a9a6c5a10bbd4d2e359836aa693107c21e4933895a24ca982c093034e12d498280b6a68f12dc20d53458c5a182a2c8c5910eda1ffa9a1c3c10e114c6e29f931aa683165436385dea67f13cc27d84ab0d8e4cf63ea88370b75214e0268852901b203428d83c10e054cee2d085d8a58f4b1c8f95339882a177299bc4bd09e54cd629a9220a667012c0c680b2a4e300cc938533188c611a4931532f89864cb60c391f2a65700c4994c17b01414c9e90d8776a64b09d48775323801a1e1a990c19d016d4b9e8fe859725cd4c7e25b851aa63b0154808c03120214c6e37084f0a633459405153178962200a98ac86f20414c4e01c80a2a62345ac3df530f8862068c05d530d8aae188c8e2530ba2d64ba2984c4c3037d4c1e2d0860ca60b1e640de5303806e10b48b0892707dd4b8e34392e2a603032c19952ef806e4bba97fc36d0d82106a97ec62323714bee35c836ea3031ddc8c0517d808645f297cc78100e54bde91683eea5eb47a4979c1b3017d4bc600d8102a5df46042ae920ca5db001c03747d790721f5a975c0430aba0fc2974c05b085a02da973c7fd10094b963f7919c91c312dc0c688e0a5c708348f352e1836a247a96fc29101754b760ac927902a946162199184a5b710940c580aca5b31174921881f24654b5e148917125ab1e4c3fe91fca5a71b2c29684dca5470cb4152517da45646248be515ba546456a968c80910314b3e3f987f70f3e1e0496780e0a593010402a92c8a59f001c03852cd81924a5a1ddc6bf07761c0a965c05300824b2693891eb24854b1e1dc8158a487010492152c5835e247a961c27d015d4b060d1852903b14afe02a8033257d101e8c98406a57f49c495ec77725771fe48fe52b989ce45da95bd233250e1e6441143ff8066014c93887790eee1ea48b583fea56b06748b052b38a6213c2099c333026627e28bbc59722ed04c609c813106654ac621787d4a3d302fc8f491a8a55f0d3c18752ad8ed6029a955c3b706d90a8614f82a10665119e2339262a3eb04d403091f4a55306cc0da8332a3d30ef48f452338a5248ca953c189254b03340ac52a3835a4a8620d81590d820db294fc7790f0a47c294ec7f10f0d4a6e100802c8fbb1f7431f5299863206ea94bc19f252b12d40a1524d8a7e13c2808c173249a49c2201c137080520560338069066520460d69010900f20444034475888e11d423081eb10294866258819d2432050a949c01d042d4a464cc9182a51f04dc0978332a51b013c8f341d9a50e0764945c7b70f29477e02391dea50f10c494343ff833a0ffc05b528981920382943c1a3016d4a16066804708d604d407f528388ee114a940c17324e949fe02d842d033a058493ec0b722da028293dc5a12307026c8c1527987721f8a93bc05300e149d601e855724e71dac0505271825201c2937c045015949b6213827f009a02ca3f2c7e5240149ae9329170a4d310c40d380baa4cf03f434480fe87e710ac2b883f2a33700f4133855b233549963c887850145498e2d285a30cbd498607e80ff0d12479a92fc687062149761fb828d0ade182a92dcd5f0cbe169420d5229885648a292cc23700e5491e2189246a4af009c10a51e1a3c20c3a083c3f70eea45c2080c1070026040292ac031048648ac8f588e88db7108c2b0855f0db5494e262865ea4a3013c10a802701fd1b6e6af84f709e61b6c477524f876e1f8a925d24b142d493651980a0a473168413d9238a49728cc48e5249830211744325247834e02da922c45d01c1490e22e83eca4831e443c280a4a47f1d9c3b286b30e1148f61dd86bf0e1148ee2a48574a3fb10ac8fe52398c5a1772905c43324151eb63d68406a46f154c2ee5235848e01cc8f583eca46712b426b52318fee48be3c680a0a453156c914522d8ff21fb2915c55b07dd48a61f785710fda1fe41fb52278ff61e1405052258ff21dda909d1b52425485e90b921ea447013413c80aa9077010441d52138082484a910c6fd0a35487e064816b0285487608c811d0059486e8b580b6a4331eb43ca80b68b671b2c31285be8b63117402085b30b62136c40f9200a42f26c490052158036021a909c5572401484635e865ea41f1b2c31285baa41b47ac1f7483b8b7220ec900520b80a64612904c58b00e5481e2b885f4a40b11cc1fd5203895a06f243bc7dd10ed480622e83f0a3ff12c43ea51fd8ae20fda8fdc5f523ef212c3ff51f58092094404251f3819a05528f8c031014146b614e91a8a2c3014c05b515d84de24728acc29d018527d602980b8934f147c4bdc6bf07760db249fc29122e123660d388551133001c05b487d8b2e0a442fb487b849a0954199486b80a61e0c8b580b890d30bcc4fa486581222262431c09511b1217e0af89a6822f1a6c08b485784da290242ac095127d214e04b91ac86d30bac1b444758d2611d2428c69322c11a7e346869e8def1a3c37b46f98d1e1be237ac68f0de9050604a8140828b02540a248338afe45720a1c095028502ee04980ba860b0ba418242fd85d20bf217fc2e905fd0c0e1748302816f024c05b47eb873a4562050c0910141029604880a4814f024405347e385e625ea3eec7eb0fb91e963f587a48fa7217c3e947e18fc61f823d8c7e30f611e663f187989007219440148179066205a408c833102121264358850908721ac43447db90d6) (ReplayFast.packedGroup 6 0x250aa45c2eb05d205e41e58394a77f01549df5489883a14f421f52b3896e4aca96cc17725b14e2629484ad271121a620e853310d1521e2998442a90b107c31c8440a5af016c96b5173809245ca902c56f240a1472a41c5711069462e20f918aa90303ac01644df89be106aa3fc053250d51f625684d8a8f714f4221547984de27024bbc3e712ed51de2c083f6a8eb091c97c919ca59b014c938515b831612f421080972706004c00b915aa513057c96641f38252057c944400980de00240f954738c661102a38c031142e28cc9fc546f895a10a43ea546d8c16183c1e085a928d714541b554698fee1e0451e5337884a4cda285c1a3086214a4256850aa8cf10c405b52f9a5f21fda958c4ad256151962cb86150b714dee03091ac90ef099c05341d98346076237ac06112824dec4b44365874e1abc1b288770de9518e21380b2a8c303340a946d588f21472302c60508351ab635686d48ce719cc180545f8136025ca2ec9ef14894abe280810c81f31a2407c92ae91db03cc476545b86924f0aa2cc6af06c9515e1db82a2a8ab0d2ca29c68323cd4c9685093251ea15146079818ea7cf19a49f3544f84a20852a26c2510511512e04b8e72a8930efc38354478d561bdaa22c3b70c19486e90d91f0a8870efc9a5544191d6163c481543f8d5e1bda94fc03100a64a7c039543d8aa649caa1dc58b24e550e61d983dea86f0d44187543586a219f48f3525d885a4972455c8ad115600b29bdc3bd26f550ce23584a09127011c44954318de211cc28d542f858a4684052479b8cf21a9a285c79b0a1520b63cc882ca62302ec98882c2a85b05ec052542b84ca2732a14c18b0165509e25b85330a3d50960c391be90bf05a40ce83cb0252217a9e3c431278d508e98882c090bf217c0eb928b22c10e5e1e68396a84315fc550541f869e0c2a0d0c05b23f9015e02b81a1016d507609a808ca64f4c9c038541b84c60b6a4cfc00f133d506621583f6a3f710ac8fd83f6a82f15242b9479b905a1e6405b40df80ea1e6c06f5225a44a01d2a0ac00f22c5504e0229162a57b015495e917e872f1b3c1cb5411884a062c937540f869a0c2aa06c5610abe197a99cc40b2671502e0d18ca6a6eb10b49ba525d80b645ac3fc925d017150262108852a80f14dc21f5405896205940a151a782fa14a425691a6a80705e4053538d807a0fb29bac7f922d6016c9ba80b708e64e32a00c41d0a7a10f29ffc05324a94ff621184150b8613e21fbc05507ed4fee299843ea7f309bc05151ed82ba47b29fbc24320354fd63fa88390b6d4fce0bd9274a7e3150c22253efa2ea4d529f6c17b245f13649178822a7d7034422953e9920a02829c3d38701494c6e25b885188464c6a086c10d10a14f9e19e869ea7cb1084937528d8202033433e8351251a03fa59dc3cf16754cde0c59336a7c706bc0ad53e187fa04d425453df822e127a9eec55b24e54f6e0138015020511862238460a2270ecc0dd831d07bd2cee1e991128a8b04a417d8b3a8437151410d53d982c24d8a9ebc10d08e94f565398a6d0b1a298a949c00f25251dc61aa877107bd4f4e4d08302a7a31e1c8da922b808648aa9e7c04f0206009c10b53cd86ee2b3a9e5c42d26e94f2614882c0a78f069c8b053c584e2029a9e1c6670d3d477628a8f6f87821c1a694c55b0aae3efa646c277191931566948c550b063142653c053264e01ca64ccca7194a16246544c9384d6476c8714873a3ba3dbc4394c91a3b63d3a646c2712151322e6458ca119220dd464c4c8b9916324c1bf8c8c99170de41c58c8aa78309b413490a0a41b48349dfc03700e14ef601e80a2a7772a6c2c78b1ea773014c02a8dc2a76f36e40298d70a76b08fc6364f6f84de3dba9d9c7ed07d923668b4916b086223629d8c23f05f607da9cec55707dd18a6314934ca6af014c02d8e78a3d747ac8bf5273807a49ca08dc11b00593d7e9ce8f5e9edf3dbc889827121693dbe1358267217921ce9d48f6f04ca3d2a421c6ab26ae1b544218872a75f1dcc31f53ad89fe21429d5c247047e3b429d4c26f04d209b47a153a7882a102c31485d890db1dcc4364bef8b0e2fba694c58f0b0a34a29d2c41527471a6434b8608a743016c0298ee6a73f014c039539d84e63d029cdc7ef0f8148d601b9234a73303248b3526985864c448b85167a4d221568b38854a603013c08080ff05e24c029cbd397273234842c68d2ca733162c2c78d22a72f314c62a8589189d4e563c180a2a72718bc21e521b80a6486c3c15391835e25029c7c26f0c3216ea9c6c19b0a394e2e0b784b102854e260c09369270f465426b53858fde490a27dc05b07ed13d627a840b09f54e0e21080ac87ff057c1ff538182c209bc052537f884211029bec03d26514dee0438089044a04c226ed19309b94de602292c2a6ef1bcc286537580b60fd29b9c6d109b5487e258921ea6e3207c26d536f8f62208a9b6c3ed26d7207c26b536980720604050536780aa0fd29b2c16f26c700f405052c3884e4b0a2f1c23b0421176e2ed840d0bc51806300857aa6c3089412c535f8986055a9aec02d116a08ac19946b58d6a1adc20d45cf8b9e158a9adc3ab0de94d66007801d04314d5e35586f4a6ab19b41a0838b0f954d4e3c78702a6a31a0c291534fa69e3154628857f189d4d3e9a7858d0b0e347a9a7cd290b02)) (q (ReplayFast.packedGroup 6 0x539e2ae94e7232153ce30b94f2a997185ca65554b8d2a1a5c3b255498c9a158aaa3c557299520fe2cb8615107d4c6601e93188b7b15742de55458f0a1fbc8f655438812110aaa0c13708da12a2a9fc4f111df11a4477553d883a15049c9553b82f62782a9cc161033e531a4f0c6cb13c154de01e84f109ee11540ae8478aa6b3ab422e8f02aa67011c37a49d5883a14f44ea54c38312530aa98c41d256551f6294947ca943130ca50552f8b2e18548cc539d807a4e729b9c45d095a4dca201c04f0805494e2149252a7d3091c95e529782c24fa494b552d87a60782a95c3e903ca00b20efc52b07a6077a2cfc2f1020512ce2cf84b30fa954a61188578aa4f11ec24f5525897a056a94bc161252d548e224847aa347468c9fc5521826a11ac254551f86960cca90bc4b1242d546e2179252a3d700dc8ce824723d54dbe23683090205487ea8d936f243d547645e85beaa3712c422e816b09ad54661838100aa2f44542b891208f77025425887baaa2b1a6c34b8520aa2709b436885be85531cfc154551181f20c3ca87c68309e9543634a84a6aa170ec4152498b82c604a417d898aaa131fc440e55078f0249c2972d2e50ef1268e0cf89a3251154162cb842b0fa9205e40b810ca2f7116c22b917aa59f00dc094924308ba05dc9675245a486475492255038eba0f823ddc6d10f7511960388073024a08dc9e740cf88ca033aa80c52d162553fe3f6919ca9fb490c22e817709bb13743f954fb883653e6360837091c3067c25a850c819f033c4705469a8d24672915d22b0ef115460f28550a9ef11dc91054f587a61bcc39a4807888e201c230522b8fde48aa986c041261953ce2cb85baa9e3490c76e52a5830e4a92a77c307279d53b61238a8aa9d7102c28d54e9854a25a2a70c5970c325382951c3292545539e3fa94e5907216faa71c6590ac55386021855d04d24712a6fc2f105ea085a4d8c9b1251153762cb90e494631b4451854db8406503a8bcc6fd22f153662c68b2ca9af2cb4a6ac587164d534e17882f50c92196c2b18216a9a30c9c0dd425384a6092c19954cf93321832a66c1130665273613689cc82a304640a8543f833e50fa4d0c9a127cd532e2cb91c4a9930edc152543f82c6265a99ec3bf07621d82922c165006e04a40649244940b09b450247e1835e50fc0ad47bb8b2e186499e47af8fc22102004c12925121ebc3d587bb027e0022a5fd4bf0b7d50a62129428a98f0f4c29581dca98b20648d345f78de217daa61c4bd09f1530641c85bc8f5b025425a87ad251152fea5e82c49197469c36888caa97b139c3e0523382ee48caa5dc6f31a2148ce22e9232a4a70254929549d898652720a8c3b902a206eaa5cc18728c152de1e982c4a96b05f429491a70f6a265a953c4bd254d52ce29694b1879e0772a57c09900c2012445a54ad8532030c1d982e0a95705cca54c16102f6401294dc20f2535495e0099256a4b3014492c899e91e305e40b988f0a94f056c17b80d124c552960cc949d0329528e8ca80a6a5e7019c97954a1835e031400d815aa93f102c20a85dea3d301a48f453fd8532030a9b5c4230bb64ff42f048df88ba4dac921447991be029a097c12f215506ce92189b1243d04be13890f08247019c0d98479019604bc091525b8846496aa3bc17b24654d9e21185d9082a13c297ac42b26cd494e25a87d49c6f084c9ac8e21859e46a2709c787027e1e0c3fc842928ee4692705c05523f9381e03092f4828b12d40cf814487330bdc1798158801b494c006839904c600f4051878b1c161f7c17582e902f20e5470383cf0c7246bc7104399a4a600f4006826301461e2c3ef82eb05d2384c71b8e0b07321b3c703918b0a863882a45c1af017d50fe00d80be801b0034929c03d287e02843c587df2916382a6ddc5370a3d07d62639252801b381c0068dbb0c7207d2a4ec0cd02b547861d787e295c31a1c8f342e78c86194c2b441f583ea154ca1f927283eb0b9c8f081f50bb6107c8c585dd0b462b8416f82e10186093c1d9875507bd2b861758295053215d43f18ae315be15f457051e1853a16848f091ad0c1a0b7c17080c3023a0f041a9915e9bef1a6c08f833283eb382c0bc81f51bed526e16f82e129330d4c12e4e3782f205ec71b51e3885e478aa4bc5710c361bcc6b154938cfe15a2096c12d13f150fe0bc8e0aa817186c3798b30a8070ff4a4241f5807a02843c587df05d60ba413881f50732154c36385daa76300fc9d8530588624c1290cc1652431485e0209216a3ff02548ff53338862502a914c043245116c620285b090fb186443e52838062500a8edc26f23b5480631d91aea3c30a749a251ab80824802707c62f235537ae1d987ce89f710b427d4dd1874e50fa4a1c4210161238625f928285df109447042ed884a4cca0a0cb3515f61c9459b40b7a3c2084a006d4931c1e382c0a0803d01260bbc176805b085a0034991879302ba05fc05b8dd10336250c6f541f5807a09c40fa80a2920b0624942414185de0bac0b0819d26c624140a05493a926384aa4ac6190be907d63c587bb03e9524e049817b2646016c70745ef8bde1432a48c52726ed523e1b5860ca91709aca45532385de0bb401e932326c5204e4098608a89f0124a2753698fda0fba3f2c03d0fca4da20fac2ed05d200ec0fa51eda71a47b49b1548d8312) (q (ReplayFast.packedGroup 6 0x1eba2c8c55b0ae2090c2c852f588e64bd2a0cc4c3035e0552a01c1af29394f16258816513c14e4604a84b125cf015421592e6a45b48b4705537b80aa47f4916919ca6d3015491452258ae2185412185590b231644a0c51f580aa090c91291fc8f5f55a43d785be9e2f1a0c1884d99aaf609eca694d9780764f1258ec5d309ed1bd61fe86f4933b1564ad344cd8caa1b9a096c99d23ea56b40964295899a0faa096d37b2b463d6c58e899d26f625a414a857928060f9414c828d2b463c5c6cc8d971e8a04b42b885570c2a0b3c6a64f178b2e46443fa8f53109610ac2b886150be92c769bd8969052a15e4a0183e52b463d2c58e8f76933b26740309578933b4e444ce937b2155381e2ab9368933b25a4703899d2825381e03095791c0d211e42288470fde1ff41f7800123f9381e4b48299051a4e44a0195a31e9636646cb8f170b2e01042ab861507de1fd442595ab25e6381c43d813907fa0232ad5cf492b56478c9008f4cab6f158c1094de59bca378c1995391a72256b6a098969133b0b1c1fe899c963b15c42ad8b1ca7234decad18f5b1282066c4b4828d2806568cad68f5727223cb478c81b3250a3d52ad6cf590b2e46443fa8f192b5a212c30a920123c63d72adac64d0ad156ce6ce8d9b0665524e1f484090826177ca4985dcab630124abd48278f52209c28654838ab6520aad7c4050a191ee63cf87b8ab5b4b647aa55ab9e2e3d1c96c8f48ab53507c04655a7997230742c38cbaab4b059c84055a38386500cad18e1b1c3a0ff4a99558f82f6563a84ac161212949860899260ab474a140e194031282066c814910125b206cc8389391220d56767308e630665245e3238916ab331a6c25141338de62c6a096c12d0265562e0b9817b02f240e2a46c84b0be5513608981baa3f3192c8fc54058dce420e32285aa9a5b05ec0bc8fdc98ab31546968d270b0e314a18ac3152106070c04e83fd155e4a148958a6903325134a0e528587fa5222841d58b062a070c770803d01461e1c8da83ef027e1e0c3fc939f0b0213ec0e190f8a07705840bc9082991b4c240ac4afd80b648a218ac31504c6070c81d8c8d24e6154c814924915fa09444cf957895fb156c865855b07fa565c29e841d15fa18eca0390d70a56434293bc41d102e14cc3c187ed23d949460e190eea0770c540e1803d2b1640ec050878322d64944acc9277250e3c1c40b8efaa4ef016c77d5251807a02843c187f924e6070c029929f0b0213ec897d011208540ee18a8c8d838621a60b981792075093e127824906650c56646804f04c6070c18a825110d249cc2a9944f133e084c0f281e3010a15dc0798ef394c61604537486982f205748958161250a420a18ad58b038621a418a8ee09133067444c9404862b00f40508787027e1e0c3fc916b062a2192434c1c31de621a4895c17902f644aa779c1791de521a60e1816102ba3234ac58263007a05e40299083254e12f4a4683b910d244bc0df9333250e044c11b92510f210c560e1809100a649dc991831521f132360e1959d191956861fe8afeab3f107425e88cd88d62332acec27121dd42f62ad90ca991b070c64690bcab3714f48c5535da6ba08bc19942ad86360ab2ac8c4230bb6527cac884f6ab333aac9248f00ab2f0ff4a00559587fa1112aa6c16f11b1205e299954c862b00f49cf834500a610b49e583f725d245c4349810b043e0ea418a9287102d0ab618c82acab2700f40c294a30d9e24ca493c3ef124e4a1a993c431264d56460ae943c942714cc509558f82c2424a928c7ef24a156360ce9404838f071c0e89326ab17070c7e55377886612d40d393768387070c4e0557784a25072903c1a325d1070e0e1803d04ee4c549bd8969051a43c42ab8597240d4c5613b803d0aae0fbc3fb878d262a09dc7e190e9007a155c1f787f70f1a1fb48b5827724ea4df40b090eb2aee41a2ac4d57b05be0b941d891bd0f9d561e33c8216ab0b0ccc14d82e32b070ed4306525187de0fb42a9845524a1560614482deaaff05cc0bc8f9885370a5c14d459f85ee167aabec3fd088155ee17882f5042155e61fe9172aaef5234abac19b25d1557631d93f0a83b0ff4a0e554987fa501a14dc29b0665070e0e189c0a93318ccab7525988aa54c20e1c27703863b6216dc5370a39070e2d6803d233a1fdc3c081c3293249d44e0817904c6557406191a9001e0074028806900ce4964474823705b608441d9951f0d0e5522aaec29d21e246743f687f91c1643a2a4cc1c3233a1fdc3c085570b5a00f41f292751382098caba8b1f0c2a55748d482e105be01a4a4c555d853a5572abacaff08762c4c0e881d300e22bc402882d12351070e8ce87f70f02155c01e9275138209dc7e1927703864c0c8744991809e537c00e80671321530e29b8444a4f352349539279298555ce0858474a90f1074a4355718a86110aa8fc2f12a3d55be20e947aaadb14e4910556b8ff21e0aab4c6cd079e0e6aab3c1130275559637889e30e321c7c58b51c58b2e155c30a91c4a40f18541f787f5109643a42159206aac715dcab0c65306d5557e36694f2aabb09d48555319a63216fa69ecd3d1ab21cc4685555b8d9653caa72d4e50f15556600e8015010d555e22a815d10c955562cb86150b6d4c9e0299326aaa71a5c307555182fe0614827554f88161102aa6c4b726e9) (ReplayFast.packedGroup 6 0xe94377863b055e044433986ed2c2a22ec35a46738cee1a0c56b41118dde1c2c19b81110dda19fc33b8ae516421fac1ba890f0ce50446377870b0d522b541ce87eb06ea044256ac89b0d690e96a7d91b100964b0c377863b0e161084a1291cf055e035404b91cd15aa2b8c1d2858f15212b8e06a91cf15aa0f14571858f151d2b8e34e86ef0d061bb4359961a95ab1bbc3858ae3116e0e9456a86830d6a1bb21d2c34307494736a7d83432362012c96186ef0c761c2c2109425239e502415780d51956473457183a515a94736a048cab29f60d0c8d8804b25861bbc3858421284a473c15780d50b12473456f8ad3074b19a41d254fba362012c96186ef0c7610848b1940929f60b4c57a961915ee16248e68af0ac33585437754fba362012c96186ef0c765024a7d86ef15262a7c3a78aa10b12473454d54fba362012c96186ef0c7653ec57a96190b1e2bdab0dc5430ec9586637784212c2b1d3422154fba362012c96186ef0c7610843aa844294bf297c59994fb165e585455185890b062c8c595854906e55856a7d8b2f14be163c59954fb94be2ccc45f8421284a025cb0a94fb15cd297e58394090096458c9618a5f15460b54597961916560f942be8b22ac330d6c11483fd04b9297e1f28b230b162cbc16b843b093a2be458c81d514bd585e2c28b2eac2b012c8b182d715f218ec21080ad160e10ec58c873121e60dd40ea8ad901e6297ab09c53b13cd58468e5836d019a131c9504257864e0c6412b55e38506458aa62c05328eb00dca3a532d8842552297fc4c3265a4a940d892fe934f130c4d3949ca44f00c491384faa713183430482310aed4a7694e932a91b3058446c878327b148ae25695052989471e20a925c9b2f4f446cb4d11883e578a686c45d2711336e23492b299b302340448065026132b6915939e8d0b1a142388659238d32ae1a6945298f70bc41a6833298070e441c18cd898031c6438e8c7a97ff2ffc6558c010a1232da5ffccad17fe13fc6014cad8a02140c656437786ee0e341c38cda99d3344c6868ce91a21580e123823f1d9140e60bd81732071324e64996029a271bc468946ad86fe1ab2aa0c6a32a814dbe027936e90fb10cc43e52c7884251ca6ebc0cd258d19d60bc8dd6843346ec10c43038cea0c0aa2cc3a728b14fee20e93faa543026c95040df8066037ab07c6bb083551268ee944901854e4e2a19392a86714f4a19523580a648d2b06c97d26c547d601a91f4ac1745ac19d560980b61bf4083c60d0c120a342b78106ac0f10c404987d4ac0b14ec8765603a3b643bab00c7830f0e1fe48da84fb0afa0fbaaffc3ef103e1362afec27f0bb957ee30488131411288e3128a22abf30f4c87955f787fa45ba96fc3fd25bd4e3e2cb938ea96f189ca5b52df8c6a150c9a4521588664b7a69cc639062927464e887949a6f0f4c3138af49a6b05cc43242958aae165c27387ef10060a54aaa4cff8d961b448794cfd8026485267dccfb19fa33fc3948d3899fb1c3c38e8cfc99f734d467d87131a6d57d60c28d96abe709bc86e55f1a6ea1e0a8fbc1a123ee57be30a85710b2e10ac2fa55ed8c0657ae1df8702abd3004c00d8088a84757741524d6b99d234346b4cce91ad5344e6898d0d19d235a2689c7150e3a1c3c6894d6b8e5235aa674c72f0e3233a26b4c7150e1a343a674c7251ad1337666e8d0b070e33a266ec38d07223372918c03d24620fc29b0c5570ab63d2a05cd42301710b3e1679360a8ef05dc9604f6f8a561bcc5418f6f1635208ea3b817b256e208c000878d26514dce0c19372abcf0a4416154a5a94a4d7aaf2d16b2309576601e809109621f543c195d8a993522c0d787e100d253240614a058b2e186450253118c324c42a9dc1af0a3d483e137942d0f161e2441c9193241e1014a9d55e38c56110aa7dc3710d8653ea2a7c22d0a9e15da19dc19d25d10c0e19d80db060504560898115017d3cc67b68f1d02d63cc2af0c70d15f1577eab28b1aabbb46a41de80beabb7108c3708628abb305bc050552d8a5a54b2aebc42528f5519e0299466abab2a7c54982b91519050e3d4814284230c8c18b825f04210bd617a82f1009e085a108c2f505e2013413f8210aba716842119346a54f160c2c78a9c90eb08fc6b847cd8f9a21d271cce1f052236f26f7c23f1bf9375e179817b02e6058471c8dd7254e37baae8d5bd2b9f09ac70655cd8796227aae5c2651c19251e1e58946ab9304a452855c785e60bc4ae2cacf15b60dfc57c42198cb6192417a82f104f201342b18218ab8745b49b1530985e60bdca9245af8b5e200a1ccc321064a0bcc17b815326120e62ae0c0d5033156fe13d95b09ba7374c9538deca6174c2c3c155b184a256c2adec32306420c5c19295b2ab730c8c1908317064a070cad95345853a16849a24bc3831656e23f0c4c30fc10e961ba83a50fd52ed65e1837f1769167e02381350b3d1ab633786acab77032490c55b9897a0e62ad6c78326f956ae01e80a70f1620e4a9755a38a9a15d295dd1c52a5e000495d8836a91b03340ca47ffa91a1ffaab4d5690141557e30a85ba904b28cc9b143d987b21d9a39ac3cf0d9a557c39a8825107954461a79510a6cf06bc06244778a6211dc40653318c6e14fc370842326ce4cc42ec55698f061fe47054827833e4a2425a88268f5f05d417d82730d9a))))) (q (q (q (ReplayFast.packedGroup 6 0x23f49a4815100fa547c03583b3018513562a9856d09a923f61a784f910870ff409d462d845a18b400a804f289d18b627c8499045a154c10a81e3133e13e401180b7108637ac3e7832b076a0ec4ac4862d01e655e43b848c9833254940c7462d8aa6267c06292572a56085407c82f12446054c31688c92a1e23f2316c567091218b448783150aae43bc4c7c1631e71243e2908b65062a155c7c248fd9192357c20e84f29193517477948438aa608b405b80f905e246f434c8641045e148c31b8753244613d45b7884311fa49446cf4171921e232478a81711e4123260b488c8921f05fca5448ed8e1a31a21c9c39316ea2e241c18b70872714845058bff07260e0461e48838e2243ca27ccb050b1a2a5220ccb790b1a2f3a11ac30f0c8e034a011c553045a03e40088023081e105c4768235042a09ec16b822f0832231427c945e88331a644768419082e103c11680f9069e0bc4184945f09e613e43aa87cf0dce0c9c32995850ae908b607c9455045a103ca0f80f3082e13e4a2f88828fc703cca2f823592061634475422d869e479c3228641283e03cca2a943515c202dc178822d2a3e46f41da8235121e15dc4c787e319de2fa46a78d511aa60e0438690f28fc71f8c590498f91fa43cc4c785812841263e594858d18ee1c3463c490f869e479c322943515c20b6412e8577010620ce1c28d231a3e160c690438590662c0211ac34f286a2b8411a82d905a609740418c98846b507c07980eb0766054c1a791e70c8a03dca2a943515c203e42bb822f05ae02acad38385108608d4877936b1489210e5cc857f172908d62ac8f4320be0584532422d869e479c3228641283e03cc07580f728aa50d457080b701f20bc41938235044e054411782d70156243c11688432b4d08b699288fd0459243e487822e908708bc16b898f070b0e142bf858d10850e166618b99070a325a4f7cc1b0b1a32ca4c7c2d70f9e1d7431b84f521de156485d8f4302f62e3a487c6370f9d23f647e838307262dd42c68bbc91fb23f41c08b890b1a2fd247eccf30b0230f2116c22d07260e04678487b9ab635643888d3a8fc7161c54d43af991a054a116cbed17720e0c5c94151845a054211ac3270812104420984f902b208d416c82cd05a6457c43d85d90c1646fc1d7898f129a23f41c09324875f2b544f78884846b00ac00f83af046a0b4411743af864e08c42b983af0c621f3a1d7c413081217641d7456d8b1a162449d44d5927a28ec2c58a2c875f46fcac040b7869e0ebc05b8b9123cd08be1d28c751aaa243c6a7415184664d2205bc3af0ada0d3c17891d10f9e0f6c5cd8b670fc625ec1b6864b0c86194c8fc824f045e2f9c00f8233016e0542269c4d509a62c2a05bc34f18a20b5c31b8563016d210e5c18c1f072631da268c4d11602161c5e78ccf1a66346468e8ca91a62134c1d585f10cda210a268caa1153a30a46268b7918ae316460b8c4b075617c4268866310870e4c4214c518a721d7c24e82df041a313e6278c5118a616046934c519a42313e6288c4f0b0a347a627cc4f18a315f42c58c5097cf08bc1a783af06da47e41ed864305e2192c12786c10ca625ec3e791d1046a2f7c306857297bf0b5c3189417016d08be1a783af06da47e4321830f05e20f6c325824f0d82194c3f191d10ada0b2411782d1016e4d242048bd98bbe158a5cdcb910a452dbe5b78da502fa367a5b7c17b02f238ea5b3cb9b075e2d9c8f991ca96cf1044b084b6596ca2d9c5ec850917cd2d9e281850117bd2d965b38b6509fe2dbab17c069017d2e6e1a783af061e2e46321836c961b29d458684d116312e3e5c88b9b099e2e3aa27c34f061e04ec343944e82a30ebc8e881bf02a20f6c034812d005a013c09d51d183c64742a40d29b15c14d2607b9480844f089c9a4562d809a4e0ab15d3750eed58a630182a4ac4f130c9ba562582ee4adab11c6cb126558462059610a6db11749b6532783464c9ab10d16d250d499601e9265250d587e31a90eeac3b4d8cb0dce1324e5586621693cb2c1211cc20a9220a4ef12dc93b555784c616c40ae80b08ed700dc3b5891ca68b1684060829d268a222c061860d01e21762083c05b085a041aa7dc1a3242932ae1018caaa693088c016531b8d761c028e6c423096e1b8498d955709ed46363159348800b0bec00250b9807a0614956506d81324632636c6e109e907de38283c1037206fc504811902b107c627686ee800b07dc00281f08b5f16bc85882471d9916be11f82431dd104468d8811118da42e436890f5239a1084a1291b1022231b485c86cd0da241b4a7d91052c2606e404a90ff1f8e067c25a84292c323b748b08a870b5e1e42b0ccc6d022242e436891b10d9a53ec882961587fa4fc2a7dc63b22094736636811121721b4436691b1281204b48e694fb0c7618cc78290cf244a453aa7dc4210886150c88251cd98da044485c86d1236243d2836cc6d022242e436891b10842509483650b980964b0c8d8811118da108488086cf221e31ce31d957098db012c96190ef022246c487586cb21e618ec571c54313cd2b5687785592176417c85f8ec9272242e252fc6590ca613224dac63b2c25243e2c28c6e8ce726d48d443a5874a19cc636857f18e519ce2c685871a990e962c785830b1231aa088c421284a012c8d892c301aa025c52f91cf29f6) (ReplayFast.packedGroup 6 0x3e424c848916ca173c97180aa8b9f2fac5b48bd517da12ec5ed86630b5f133c9eb44d381f20d3c5708bd517da2e0420c85af0932134a2b3c13507070d3c05480b301d6507c187813b009a191433e8687059210241c180ab040613e21c1c04d012e01f401681fd01550b26a0f8157809a02b2059c0f3032502a61eb83b3004602dc07c80a9081a10540ab815b26a203cc103801307c2507c92682c90ace0ff4af440a987ae0ecc47e8023016e03e4059840b02ae056c29180f3040e191433e8687283e02a420e819881530344054925701060f841c1845327bd0e0e3ae8373106502ce07c80b326a2148c07982070c8a19f4343941f0092173c1c182c90ace0ff427c46c596462ccc2c68aa28b9f008c059820701e6507c2918687009219f41f0875d093214fc16493970acf080c05744f98aee4d3a1c1c4bd09e102ce01180b32a060e0c05b83d70766054ca3080d126be11ec27c4501838a374220cc419179113e61a7830f0cfa03e424f4383816e0f5c1d98157069e518418786870c8a507c462801500460e0c2f0820307c24e9c2ba8ef314d9134e26784bb97ca2f842c68b7e870702dc1eb83b3069e5184011813b069e5184187868702a6004c04180ad050e0e0a059c3af016e0f5c1d9834f28c20c3c343867d0c8a231447e80230c1a0f843af8499016500561eb83b3075e23f401180b7069e057425d83e10eba1d6c00a946102ae0c3c20a86450d0e126430680b38aea20ca00ac15d01d6140404b84d30826103427c80b3001e005411a44f982ba134c20685010ace46fca0f44d3869e008c25d83e10eba1d5428084d30b9e4b8c357853f09f11abe21385d889a7140426985cf82ba173c02680aa8b9f507c07b80aa89a7008c2698567869e4b8c01184bb07c21d743ad820309324e5a269c5ad050512ee0ae83d7076602dc25d946109a61406280850982c605e479645019ea205848344181830243ba27cc4f902fa43ba27cd0ef02c6424a269c15d097610848df44d18af24d3a25dc3d7076623f405b88c5283e0d3c09d804902ba544425d935f08a602b40b844bba83e0d3c09d804902ba544406c830f0cfa191c07c84bb015a02ac204840b03fa055c075823500fa4f7a25dc0f909760d3c187864702ba544423d820121da05e47be44bb82ba134c58644538816147a100c20108a62a2427f8a8088a714042818b1087af0d3c01183da875f008c1a783b107b508d61a79349005a507c024813a81d70d3c0758234840f0d3c10343938c76110a1c1d46102a6495ca0f421583c608520c0d03b131d05c60b8838329520604ad2438382e23cc2116c75904750436284810c84032c6c5878509150507b63ad84f482b31a5434b875e82a32f145e884cf178d008e05b80f9069e0bc411680230d2a19f411d849d09360c3c29183d7237a1d643a784f501d6093c911815902a251748f483ae82a32f345bc88f70b0a05445e54159a8be23d204fcbd1176e0e0c5c6406b80d6027c5c185831709027e2c78bee80d72e1c5f9858517e1008e0ac822d016e03e41a7809f10860b5c0118687061e148c911806b03da08046f5946108a612ec26885cd0f9e51741da8489072613e2268c0f91086008c343852300d607b410084bb013e114c6f5822d24460d3c18780b705ae056426888fd0acd12ee27a89070ca612ec2e784f28acf1bbca30856707275184244945d0726161c53745678912517427cc52116ca43b2268c3270f9d114e2a485670f9d080631d884283db01ac11680230d0e148c1a7830f016e13e442182d7013e056407c82f108a61bc410081ed0f9e1c2c3a984d083db0d1c911832b07660f5ca30945d09ea1b6c0f689068403008c2a482010acf0c9c2bb4201845a008c1a786870402210c0ac856688a7114c421456797be1f3a229cb09076a1d1c3e7434796f2161c5e5406b80461a1c1a7830f09f2210c04f81590eba1f3c6f58327068e04d4035438588a61b1432f43478eba1f3c1da832706560d3c343830f01d608b410780b705e212641a3952b2536104420989770d8a0e062e68562868f222c4954023816e08b427c884305ae027c0ac802301f20bc41c280f701e6085491181e311fa2c941a384990a9e4d3a1a3cb1315be1c5c357838117022e8c5ea83470b0e199c34f8be910b2159c43885e526b50e0616b890f21e60e0455b490fa37a1d4c27a8b6e91fb1a5c1da951e870b210c16b822d02b2267c1a7838522e604ea45cc7170e463572421c4f9045a056416f8023041a4eec04f462d81d654ac2bb456d80fa01ae061806a89f3027c0ac82d109f215b42c794d48adb4a9c54f44f987621a64118951e84931614594409f816e2b9427c8abb069e008c5908687061e04d41248a73069e08b4011824916421a1c18780eb244604941c08f511db2027c45c88bb2902014490644f982b2008c116834f05e2083416b88af145a4e5c1178699070a05442bb85790b4e56121c2c34f1085092601185230d0e2c82103c0f3027505661168251016e082416c82cd05a607ec12482070046056457f4023804602dc11681fb0492081c128834f05a60b3416c82f102b20e148af826106e60ed42d3860c82b30d3c09d80f301d61264aa18443081e102c016815900d652b40618c7b123606ea164c0f30331008e27c80230aa608b431681fd05920b5c117869909aa)) (q (ReplayFast.packedGroup 6 0x132428b8d7500fe0c841038323054a030c18b88db0cb615d4704825f048e2a345498a9d154a0f2c2f88e3c8a430c8c19094e8883322e443d440f896e06ea1b2c0310976028a03fc07f1c1108d62e8957a80ff0c8c19082070556195c3248317064a148c71c807f046a567431a8703111e159c7334235840e148c71c832306420aac2908e1080ff184c103807f0a4608d41b28e3906460c8415585ad1c3e10cc20c8097008a148420794d31bdd14862b88ac4883354bc41b8841101657943c695ef0002028c6d043658a4608d403f83230642081c1558dc31c72081c6e68571185e322411f8db90832154c2e88dc92bde4ae442242358a4601fc1918321040e0aac32b8649062e08d42b68dc91ade18d41238703111e373c1b28c330a4230c421d8717185515b603f83230642081c155856d048e0d94546456d846a148c1918321040e0aac32b8649062e362c6c482910c6a1c0c4478d8d0acf148421d8ac315921c5c5654235840e184c11a85670ada362c2ab8d6d0b2e16e441b884122d61e348c28001014515b61238053017236bc71c889c8acf37346b785571b1e24748b29176846b081c2d6807f06460c84155865b0c92159c2b182348acf081c30982b10ace15b42ac8e03276e02e22b6c2070b5a192432d8565056238e461645679b9a35bc6dc92251b85148e103865086cb38e4704407f840e19441918321055619241b286350d4e01fc7048e390a4333346418ccf0ba215fc665407f862e0d9431a86490d4e081c19182590ca2097c02482370c2610ec03f8e09062e0c841ee86570e060c8c1558e390a42148c7338e3d079a278a291c5711c9a370c4698433081d14864ae895f11690d9618b832304be0ff410383170646096419082ab06ca382410282071c722a9a1b2c613040e08dc1b28e351c624aec71443658a420d94a9792bb1082370c3e393c88a430c8c1908317064a56742ab8afe89a74aec6e140b9852210cc05c43659b920d9472344bb9466469220cc04929bd105ea8287828707165c70f436580b610b414880b8843330d461c837f188d081e3158e1b062e19241038631111e0e0c1b2865b0cae0c8c10c86e704ba159420b8559083238146fd86cd1545105e17982f115a62b7c55b8b2316420b5c1bf841715e1106617982f10b1a15645728ad716660dfc6fd4207870618bc10390e70cae1924190831705e60bc41ee86e71c4e1b3410795c6840f0c5c324888f0646097c32b832105e20f743738207048e2a845478a9315460e2c20bc72521e5081e6c682071af50e0e32d8649070618cc3158e310ac6155cad0440f912a02e402888b487af155c54d43838c5618bc32482af0cae0c8418b83dd0dce38341038e2286cb18cc704862f0c56184c70d8365046e56f41798e23241e0f4c70a82c50f821e1443793811ba50d963158383075237e43158e1b0c92196c2b28633047e0d921d7c03d27f10ea602494d2870718bc30983831aea388c6cd838587a628021c1c6331c110d962ab828518390d3e1238d74868f2a8454e857f15350c266378c5f18e21c5c1b242b1848e21d211ac04d29bd083e56c837515cd081e1e695c683fb14641e0811f06d6195423d41fb8752042430341ed9a021c9469d40f9807a24bc1f840f78e1a2a92075c3b105a20f8a05bcf5521be099c85240a984de437a04fc7230e223312040c417082200b203ec41f124101ee19791e8804739d41218f40802b0d3c0118015064e0f6a00ac023016e0d3c1d78015015201f4a28807b0cfa08ec116830f0e9e127409a825f013e4b8c040409f84be2f24531858b14e101ee054807d28a203ac00a8023069e01ec07c840f0812027ca4093d4813f0f5c00a80a901d601f4a28802300f60ecc1d7809f0ada106204fc34f016e005405480eb00fa514407b802300f603e41d78ae125c6020421b81fc81032de404f8ba1171a0ac486d407b869e09648e1808100f6020c0fd88f511ee00b207cc0a900fa514400a93d5015201f4a2880f701d600541eb83b306560ebc47e80b703da222c103856d069e1a1c570820f01f20bc4a40952b0822104c2448384840f240c37588ea83db0d3c34392e3004603dc054807d28a200541a387d1247618a41f040f7875e0f5c00a80a900fa51441a79453118a008c0f681fd046a4e5c03583b3040e0f8437080f70fc622ba07bc0f70ada18b211ac1352385081e00a80a901d601f4a28834f28a6231401181ed03fa03dc03591e50aee264ca9541fd8412222c03541ed80461d4c1f040b3a1b62904877407d815203ac01180f9012e02cc21281ed26a2148c079820707c2191c33e941f009214fc959924d082201f411a81fd015d0b26613858d197d01f603e952683db02cc01180f907c20c24164874f03d90c263a9950309e90b260598015084a008c1f082c905da0e0c07c853f09ea32ac1844383816614948d8951086132f945f1858f16fd02ce0599351069e514c93686ef0ea61d3c00a834f28a64d4402680ab25c629cc538858914d90546391871117ed02ce1c180f901520f5c0598015076623f4011856723860c2424e849b091614845b2815121fd0c2606a80f90612154c20c8499091212ec5b284d317ae2db45fa8bdd0ce216ba269c6650b1a2dec5af8b890b5e2df2184c0f701aa134c184926d0b9e0d1c3e88418868f0d1c5e745cf869e) (q (ReplayFast.packedGroup 6 0x14d48e646738c5e46ba314c03d0c5119beaee81ba8ccb107c8c3462d8c561832314d25d27290e3e029939f071e4612307c1bb0782183c2a6c60d0a9a15da2e7c7751c1513a631c841f268a462a26fca6314e20af453341c189d2137a086c667021a070434f456d86ae223a2b5c3b5141111961de94cc85ff19bc1c582fe824319f4a1b411b8242046a1ead31b0fb2177a158c07f1c120ac429b89e70ad60f548c58daa87ab0ac429b85cf1c1215ac01b807f0cb6192417883d50ac60c54723838300aa4c74ab7862924aa378c9b188651c021e1c22a813f08c90f568c58e08856315b432d832307aa15dc2e7856b0cae0c843168543091a125c24c836b1c2200dc03f832306420c5c192931d056219946f386090b423792332c05524aa0bc417b810102060574027961d1bfd18b62b58e090c5a462c72c462d9c2219d4b0e456d87aa196c19185770752382403f8649062e366ca048421088615a412e856c87ab01fca008e090ad60f52314c17b02c237c21eac07f088252141ea84211ca636ac0bd92731606162458245cf875235d22b6c497045d15ae1d48e090ada50242108323062e097432d86490b5a15ac03f85770b9e08bc24b84428b9f01fc2d7c3d5272d15b6adc8e08837b165c21981bc883305c453843d580fe192418b93f1111d0ea61fe84190bca01fc328865b0c920ea42b4831707aa01fc9f844198832159603f84f987fa530a1d4ce092b7e09441d444199c22385c1928e09025a0c840df841900fe0bcc17b959707fa553c0ad84f91b5e4f94088819289f34b1c6cd44d387fa4b1a20cce09025a36f417882f700b64a1c3c887850832011c09a80fd02ba4d8a20cc07f26fa21bcacb8ddc87ab223c41943a7874e068c0cf8dc5261236da1d3cdc71ca206749848df287070bcc17b84c327c50d1e8b593c686131bf44c042c982c2067453042b18ae24af4594858f164d08d63798826840f160c45b41ed884255f20f4cd131ad6345a04fc577045d01fe03f81e92b9e027a0f4c1ed040e07a404f807f04da383204fc09f1c1107a604f807f04c60c8c18b8e011b5607a4a09825e840f07b403f8263013e37e46cd9413042107b604f807f2b96382204fc6391c36027c03f8d9b04ee38320f4c65b0c920bc4adb409f8c6601fc13194132812027c0f48e031ae24dec6fe41e980fe098ca04809f0aae18e4324865b0aca0c8c18b941304ba18ec44783210cae18cc381865105e24d3c21d81ed048607a46c68ceb19c61c5c67341ed80fe027c13982632812155c31c86490cb6159419183172826097431d888f0642195c31987030ca20abc17982f118de30ec61b8c6b18e2317c19e830928b20e9c2f887170fb630b43f382d107aa310204fc6390c92196ca04856500fe098c19183172826097431d888f0642195c31987030ca236241c18e6504864d3c2ad8c6f087631c438b8c5e80ff01fc04f86391c35027e04f807f03da04b411a409f80fe027c0e18da0813f01fc10382cb03da46a4028809f0b2e184c8fe87fb09ce4662103c5ad0cb619242b183170c9201fc31d888f03da081c328812d06460bc471b825d05920ac44ce8e04859332ec611858119810ac603f81ed025a0c8c18b82f11c6e09741908657040e18ec38182c900fe07b40968323062e0bc471b825d0c9218ec44782070ca21c5c158934f087627ba158c3170c92223cad341ed813e01fc103865b0cae19241908317056218e431d86510e06223c0f695b1282615941a385af0aae32e465f8cbb0be21c6464382d1193907b603f86391c36027c309855703da1b1c2df88370ff2134c0d08e1083db01fc2b686390c92196c2b28557013e18ec10385af05aa0b5c18b888f0642195c381832303da10ec27c41ed9a7a10640f645afa57639322b6c07f05aa0ac40248d988a4721ac48e42b180fe18e411a82b1068f0c546d542b1813e165c30991b900fe18e411a83151ad908d6103865100fe196c3248323062e08d444782b103ce15a412e834704fa156cad3434786460c5c15881e704ba010c3248235111e0c8432b82070e06194404f807f0ab64d3cad391c508760b5c1a38e650dce090c29042b180fe18e41588383a81238021a3c6391b110ac604f807f0c26165c8dc94091ae108d631d807e813f081c70f407f8642081c03f83230a460c84103807f064653a418b83830c6a192444782070ca23824191825f046a0ac42b6809f068d15b67048383062e0c8c12f8235056218d4324888f0ada174460b456d8cb60c8c27c4567854a030a291c00f054a46a204fc31706460e0c12f843b0c9218d444783210cae081c38185d10b9a306c612809f1c4508d611a94de8a4331144ff87130e4a1cac6a543838a420e0c6d582071cc2382403f86130cb60c8c2ba8e470ae2105c6c4896911660a34a5788d11c01105e01893e8881f067c379852b18210e0e290840f070656f470a809500fe0c841038323054a25a470484b11c3e35d4708841722b90e0e2078323040e01fc19082a512d20e0c2908e0905e635d47088d9b1bda38548ae80910fc21e0ca378e16881f01fc190820706460a9406186570cb616ac04c841d0ce60c8425e8325081d148603f8099040e196c32b832306420c942108521054a16ac8d480c30ce6003c9c1814b081e01fc190820706460a9406191a9001e4e0c0a586570cba) (ReplayFast.packedGroup 6 0x1c743948a4e85a7290c3898a3e83e3528c26c40b98ee207c42bd8f8d16ca439c31c82d303e215ec74180370ee23e346da8db321fa02e4209840907ce17742ef94930aa650343598b0d16163e3a2bdc9350ee243f42bd86330c7234e41198adf22ad15ee3b8840907d2007c49b8315235202fc45b91ad088615ec8ab91dd118d24de87e82af056224dc02a803d0172104c20483e70bba177ca49855307de1fb43fc91fd161e50343598b0d222124de1698ee48ee324dc0e1877092e7068c93e4937a1fa0b4c0f890e7126e47ac741494784da43ca49bd0e7017209bc44842d385a604b43b883fd290a0c5249acae121ce02e487983e1128d1d761b988b28b0b161c45d40b987d21d7416989350b0a0b1c2bd80b88b0b007c8d48973126a1dc43ae861321fa43cc13183e90ae6550cab784970a6e161485c85890afa28da2c2cfed127a452205cc3e90b0a24dc2c5858f144a02e451b49738eba184c2048440926b0b4c3ae861308260fa449a89730c160dcc2bb831b064e0f7c17149738c2610241f482970882550c2bb849712e524f602d9264926b0b4c3ae8613082615bc30582c705a61d742c2c3e90b0616142be893d017224d24b9c6130826182c51b82c70b1e24da05cc679017124a625d92828ebb2d94873875d116e43f413186330c7207c469c8f8d25763e3a3aec75d116d231e45985eb11851dc60f88f5c8ebb007c3ae42d3964e43ca0f8c1f10ee20b4c00b92c307c11dc60f8877104fa2dea3b8c409002e02ba169c409002e02bc0f8897304fa09fc873825b16ea24a20f8cb7905a62dc42048017281202bc05683e5113e155c16b90f32a8655bc0f88a3122090b4e5b889730812005c7878b7d21ae2de408880af20b2227c09482d30ee2090c4634b7996fa25cc5bc4b7d96e250241f0889e96f7439c1e590f296e32dc487994090796439a344c68906212de61f290e704b62dd4591893496eb091c11f8ed492e725cc8794b7187ca22c4591c557164525ce4b98b2787c257348734973a826098c20983e9002e0444a0492c307ca2dc4163837329b60b543058b7512e62c9c8634b75a0b2411c95d905a96e3007c00b83fd011128a651489350b1e28b24b9c2fb0ab625ca5b6c581139d2da6887827321592d9e2c788ba96cb0abc1f095cd21e52c3e2098b0e96534a7c913858124e52c9e86b92bb21b12c8e2ad90d6961f4e8c734438f848e0e3a56fc571116524e633f856290f7090c6564755863a24e236bcbb506ea0e2c5df44cd8c8e1332316c5a10c59173694589968423107c13d86390bbd082e97891de82ff094404640118b9a175c56f817f009e082c02686c700220b94108852512ba066426f8f1b29fa3d8a008c0110eaa084235bc45d246917567058f1e842317342ea844282ff05fc924855324e6154c2e6867f0bae2b7c108817f009e0134009815d030a05c46ec86b725b905fe00886d715be013c02680130aa605fc6ef8ddd281a2c3c939417f8aa649cc2a985cd0cfe175c56f821100221b5c027804d002605fc71d8b0f28191ade35b887a80232b7c0084b1191163152008c0170022175433f86b50dd12c3e0ae8171098a4b724aec95d02f205f40ba8f20961b257c445860889bb117426e91aa961748b41f74aff98fa13fc62e4ae78982503224fc695093d2b86879826b21cd2b7e2e685d50b8e004400b81c108852b6612393328423012415882111ae92b5e19385771025084603682af062e0c8c108825f2af6013c56b82472ba2364432e8c210c3a189c6d78db32bb611c46d1845d18312b5eae8876a817315a413d85628003186413780b9052200048d14ad5ac4221ba565c4450886121ca754ac980664db2562c95528712a9e2e9874b0ddd11961ac8464862713fc43891d9288e0c4c9d64a9d89de253a546c3c50c260af4aea4a898cf2158a540cf1b02ee3d8a4aed03912ba3db2538c4c32a750ece1d983b101850e8608483a10c0d299633187230d3d29863a7856c949b175c8484a4589de47221dcc14907724bea3abc757047529061a982d307b5282e1a583da93df12dc27b49a18cd21c5c4d08300933b091c6534993ac1e4d4a40ac8150189263e348822103f5260634c82310665236e4aa88da92bf1824118860c92bb05dc0be8f1c8a9f153c2bb83e900592336416850c83130624acf4637883a2332231c6e1084618dc13d93310bbe527c2b0926308c621424a4c3cb02f250ba059c0b3192609b47a7492f8aae20ea462c03d014e1e1c8da939c916b231445a492b8d365432487c40b087d1196112846482cf05fc0b39068920f165c3ea4903847e520a119c57923a608cc8d448fd8de610bc3ffc5710ffe382a47bc563045d23d69fc916d230923ae18e8319037d234e1ac835b094d23462e385d5083523164628ca10e1a327a462c7190e26330a45accc719461c94662487b898a503243ac34b06a6085a26dc7f323261fd441c81830da2136c20285b684af095c526430f8d060c3a435c23d006a0e3a422c6b51291210e2ef85dd0d8e154caff47e78a564dda3f1c45d09ae206440e87d5236a165491b91aa8fb72584401934109b11f4625696068f8314dc8c5475f801e1d7616591a88eb71b2ca8e96228dd709bc8bb8837108245ac3c6918500024fe236dc50d051a1bc4306467d84d2436a0a1c1430f2119d625f841a8a6b)))) (q (q (ReplayFast.packedGroup 6 0x3d6a00ac08307d222fc06d86350c5e15cc4598015111a16042c28a891161047e27e84ff023e22a21a4c03d25590bfe334866a8413140c44440258826005c012801f0052257c2a78608810722fc33a80da802b00541f48083097222dc45d85830eb9020e0418225002a22c410488b70afa22ca104c3e90aed020e00a8413010618340f588b7116615f445884b9020b160c45d4083802a22fc06d80830e8622dc45d810508260fa40e24105820a07ae1f48908838b0dcc30541058b0622ca041c895113e005445b82b9056222fc06d869707d20f9c04186fd0df6197c29c889f002a22dc15c80db0d1e1044204802b002e007c01487671156041433d88b309e222942f684cf2241020e44a889f002a22dc15c868f08260414305923d11360de486d4015917e036c2a18409087e0ff4041801501b618d434780db0e160fa41b988b3113e22041a987590e8e097c33188bb118608941a4869f0d56071444a4083802a102421f80db0d1e10440158017003e00a41fe88ff01061d04243876f0a360cb411291a9037e220445581cb1111020e06d86350cc60fa41b9868f04b6079c04188b3112e22ec104857f1161020e06d870b066e0bfc486885b0e450056204843f01b618d43478359093a020c331825b2386079c196813b01aa005424980db0e1600ac00b801f005222ac45281eb11760d0c9e141eb90b2216c8ec81eb08c1005606d870b117619ac44b8015113d19ae19e93d327cd047e1f3811f08f507160e2870e8cc70fa433086630cd6158c51647238d3e22ea38dc22523511c3e2f8935a8d2300ac00b801f0052227c45581d5110112e6209840907d212e433c820517b11a3e45f80db0c7619d2230c4930912229445484cf255e118444480d52acd19d62a1954289730fa449a439f89720e7a303c415101918061df962886271c44189457b87ce19d21d3c19b074d12ce0968ed8871b0e34601433f8e3a0cfa241c03d07dd11de20e8a12888f19dc53042a9876a0aa206dc6c701b500260198008874310b4b04439f8caa11da1cec06913210cfe3098d68867310bc25942eb806a262a169c15f1345088620a94a683fb05f4a59410b84ca4ec2082c3e906e5036e05c80db020a00ac00b801f005222ec39188aa820b042c21d8104821702e40fe80db0442042c1da83df05a602e406d8721118e042a169c0db1175041606d89d7020a02e439089d28443292c3908a42820b036c08580b9020a2394512410581b604144968adf0af5041606d8a250171036e4c7810b06ae02e40fe80db020a088206dc10b03fa02e42088409002e00a416982f905d62884584849d0922239c24384f113ee040c06d851b099e14ac82442eb86ae1d241da856d0c8618cc38142d382160d5c16981fd0476260a169c1050215088652187271441042e085889e843f174410283e48437067c83941fd83fa22fc51880b883fb02e410d821f03fa02e4387821b16fa087e10f870f0e22285210fca3f0e36287210dc6f10172104420480170052086c10f849d092e12444718487143a08ec4f984f1140e146c4bf810309fe036c2969048843f276c10dc3a101721c4410d8a0d0742125c4e5421b8d5602e4388868f0cd6087c24e849709222354243823b13ca27ec10d896e843f02e4388821f138e123c4df421f8d5602e4388868f138e19ac24d823b0906233c4b389c30437111c174855b0aaa4ebc181410b81720f1408586f10e2626dc52381fd892e276a085c8bf01721cac39281fd02162c2c52795ed0c861a9c498410b83fa1c94247822116fe125c30089df090657b432186a90d7e126c353892d137e272c46789c31312273c19f821f0cda042c349844705d60e7410d422181721ca41f483e70f3619e419c849b07420b4c4f6893b11ba28d4241894b0cda0cfc348821f1406265408582eb073a0de430387c90f9608ec4bc41fd8e4a24540fe8221073e125c4ef439f81721ca420991dd092e0e7c19c83a10c150e7e4e9892d139617fc5b64221892e277c4dd86430d4d07f605c872b07d22c2c4ad81fd073e27ec349893704761a9c1b9896f0cf62844174833713ca08844e3849d11aa042c9f749378172293c4988b0a922b1c9405c872b16f62c2c527895b122a2e04498c931141a0e861d08936926324c456f858114212e061cf80b90e560fa411d86a706e625bc33d8a1105d20cdc4f286910442271c24e88d526aa04248ba49378f3624da5bfc0b90e522df624b89d296f71c944c7c49711450e862e88a8886830d041f483a1131e08744598373111926ee1e0946a8e4b02e439288ba936f2c2c4dd89b70e222692527ca4f147e1ccc50e4a4f8e521cac50a49b396f626ca523ca470e4a1c6452749778d2e1acc03f897695130fa45444b7b96f6288438c8a1896f71cc438f8a4a96f312442784b758cee1acc3724b7188262d961d89582964f0b5c1f04b0f892e110256fc3e915bd28a62c288b289ab135451448c787d20c6c1a98577118d18061f4860096172c2c527871f14392c2e39587131441291e5258713148d2b7e2ff857294770c6c8d94a378d2e1acc4bb4611923222ea17fc33705fd03ae20988e506a603ac3084a318e1a22ea512c9d713b61c344ef45858b0a223249bc3e90056005c2f189358cf215a2463ca3b146a161c49d4771862e1924447457b93ae161c4e742d385a6) (ReplayFast.packedGroup 6 0x14fe29f8c6c8287050c97440e5819205a4072475180264b723a7cfbd025a3b3a3a6d2050c15022e04581d68e9300dc43d901a8e87062c25e842509ee172c43f92dc8e7f03c41368ec88e7b04b47e3473ba0ae4de47564733a036406426b90168e4f1ddc9df4725884a214a391c5a711dd1c3e82592bf22950c2634d83088df70114213819301590e8e02d83a28def1fb4921445184d20994877408188a20202371c18724d91b7e2598e8a8dbb546498046d98eb24d3a35cd1bb1d891ad626083e68d670f84355c67d15d11aa61f08cf88d3f130cab6469b898216a41f343fb87f650c42f94691ac1620da347c3cb05a51a361f0867d19e91a062d1849e8cfb198487383cf21b519ee2128097083506de198832b036e545233ac6e319b519ae1a5830a8cd31b444a24413819a375c2094667a74a244a331c129264d19861e595f88cbf05f4a3e4611812a4c5a00ac01511a1181600a89928bff005442241c1802a07022f6c0152439161600a935c8237005408d454f802a4bfa113c015044d140600a934889df005483644d7802a49ea26ac0152ba512e600a94ae893f005492d4461802a1812223c0150d69106e00a9346882700549504411802a4a42204c01523050fa600a878e87cf005420d40e9802a03a2016c01500590f761e08517040d0ed6a0795a887472154923438988ba135a1c0c7db0f210dce00a891f084e41b40a5926e86cf1b0c1b843438086240a1a0c81d0f3a038a19bc6992aa50c3e01a887a861b0ed439f934a86031bf458642f3a5522052178c4b726690ba612d8a9e859b191c264415582aa2fec60282b7181d05560aa8bf905722ff20aac2b5057a301a08ec18d05da025c25e8015019a012c95281551bae06fc4758113023a499c18680fc85531c4c38c8b3281cf13f40d18f6e81c7039c00180e2848323ac93081be8413108c93c4207802a2824b07836a83df536458f41eb96224e5a097c1bb1029047e0b092410675045e0b08366821b09043e940f5848e090c85940f184e619f2075c17b12e5036e34d849e8173364c96c8da880570ed41ab874307bd00a631186152241009618b8321025d007e1488017807a49aa00ac017002a10ec4514015803e02e400b80db002a227c45b80250e5e03c445d8889093607244404025803e02e406d889f116e1c74461401f804a007c00b80150ea2081a012c017002a1d3445d401f802e005439e8751004a22ca00bc0db113e00ac00b801f005222ac075801504121cc416640eb81d6005408f84ef114a0fa41f380b90dbe1b6407a8897066e045c1ba889b05e60ee44a5865f1112230c34d86951152043445d4117802a03ac36c86df022d047e07580150822102444284f30d02047c05c86d901ea225c1c4811783d601fcaa140f5802a03ac36c86df07d20f9c178865f063e0c3c07a846b020b1a54acc40f5882210249a8880e81d7005400b840901ea02bc05680db082200ac1f3801f0052227c45595430ba62a9c1be88bb0e161cec3468105112e03ac17493e70d720ee49278859148a222428f889523b222949578341115222042448116820b03d4aa180150812005c05680af06fa1cec46180db113e2a9c45d870b0ba600ac014801f11561a0c9a881050dda220445286a903de516a07ac01501ea0aa433b811f01721d2caa142a9805600a400b801f1156036c44f82af002a22ec39880b90552225c1788683146e18ec3b242a981b6227c45d8731002a4f9c43087e9039a1fac444889b0772074c44240eb8056005c00f8029115622ec461889b01d6225c28093e6820b03ec08241ef8746216443880eb0ded03d60f780f5023f082445640f5817203d400a95430e9622ea07ac1ef023e03d405c411f8d3a036c00a89b306e628dc3968731055103d600a811f01b61a4407a9351115a227c385801506860734452889727862224333885b0772243444d83752b820c020f7c0150cee07bc45d88ad0172036c398889e83df047c0f780150d06225a0f7c015033219dc45d80d5002a1b74385867f0cc2036c9f3866b067a216c0f3890d05160c040f7894d070e26a20f7c1ef11210dce06d89a5002a26cc50c8a370e5e01fc50a42a980fe26ba104c0db113e0054399871f116e25dc461411f802a104401492dd023d07ae0158029002e007c455801508220fa41f38a370cbe230c48980eb21d9047ea2e888481eb03d408f41c58ea62c9a08fc681020b0f9c2778470804b0fa4012857281b7036c00a83e90056005c1f3801f0052041405c811f0d2e1acc1da82a903d622ac10488b7038a1cb432f82cd8cee22ea104c0150d661a5c11b83e907ce01fc2ff865f116619dc2c241eb802a047c15480db046e07ac45b898f0bfe28a20f5c015023e0ed408286b30d2e036c11b83e907ce184c0e2865f0cfe19dc26a41c5862e04be15882af07b9047e08280b9002a230c09788b70e2a047a097c01507d204bc33f8380825f041409788ad131e22ec06d858d116104be05c80150e2e047e22388ba820b036c00a87530e9e2d9c45b40eb823e082206dc015111a036c15481eb118622cc07588b7025e1d3c082412f802a02e438a861081d7005415488c30ea647bc05c88bb11461c5c21d88ac81b7223400a83e901b60dcc3a980ea81b722340128b7101b60d4c00a873f07c5036e20983e905b20b340e24083825e)) (q (ReplayFast.packedGroup 6 0x588c8794a0788ba281a525d3a91ebd291e0c584f68a733a5429c8ea88a0f45ac2834a4589860f9a521c29122190ba6157824705d1262e1e5898a93cb4f640ce89e4947f05847594a378aba1eba51ac59b1d7a067474a45b58b6a0b82518c427012e1ad40d787e12556030a516d2a30cdd28a608b9362944f12dc513867a8ea3109425e818b25b61d4427b4a278a6219d41cf891324c528961ff908a944344ac9b148a5809e229250ec425012e106c34d85310b4e23bc99b4a118486284250cc0350066405250ac32d29a1284e16c8140942303240b482fb01bd1b261db836c8d8723fc4d6459b8346166a360c6c10d850db61b686c10d9128364ae819914e916d66b385b4941309f421392c30162012c0c946c38d860f9a503c0c9008212c40b283892356485c0e591d69083155c1f28a848f8f1864502829110821f1c4e649f98da2157497589f90fea1014a6049f9a6e24baa2e6c17d0a52173237dc0610132109c96292e112d249bc37d82a5135a27e411580e89407130ca5245cd83461734a7d49ff8f3255d229cc539139527f636686cf223d27ee1da8ce093ef09ac51349f3889213c24f6c26f01f1028e1378539014527968b6921492d725ac877826f1ed5215e42b8c931eb11d663ac879093c74fd48d549df8aae0f946ab49db8522440a4ebc29121f526669ba93b290ef188c2ab89a28beb0a448fb45398bea1e2a23cc4150a7226621f9c03b10ed043e8fe83f308f2043c4c449d38c3a0d0a4e7d30b014917d642585f4939709bc989459b833e3a1a2ccc623058911662cd859908b1271e0af9166934b2694a7d49c3930a24e2483c669117a544a283c507120d26ee31189ba937f10c4461c031118510660c884188a0f21f42839214937715649da49b7834652d24d9c4ad02f614a49c349af80624fb2013c43101d5004e013801289b7117426d92429353430c17d90408beb18642cb829108661bac00085810be926963cc81bc934700f413794e527f1268621992b4932b54e44be93d89327068ca3f928b1091264601e93ec931f4c6c38086bd07cd231e46381792c1905b60b691f08e9f1d3c859498b84d627f49de49798d9e25e24bfcc43180231f2484cb2d0e1a2cc2166c2cd07cd1ffeaea87ff151a25fa3ffcaf5056a2b1a364c9092396026c1f345398a7253da257c4af0d91113e21587fe867b0cf44d040138026113a03dc32300f5201e04893228ceb108c33a43dd812e10841f4862f0c060f7406146938d26201a059c5ad0165241e04989068a27013c28949898d2645ea4a4c26b1291260e29b8aca837b024c0de407b865a01ea2a7c09b0a9d25fe15b8ac092f3061491746458c8a194c3744977863e0cbc12f4973877e030a4b7c4272bf9259e5818b050b062c024adc09707cd253665b8c9b0e2632d2227c44f0235225e44b8b068237046c23d494b847615b419f42a396ca0a8a25fc4bf15cd1c665788b210e322c92398c9e32aca577c3988b34928b29d4535872b14cd24ee5968b310e1a2cba2c4c58914d9162e2c5893b0e5e1c7459a493b965a1c645984937828224d610790f286f32b74577837916310dde1bb90f291a30dec46845898b1229ca498cbc117760dd45d8492d925a2f045c282b5174924b649682b9056e2dda496cb73057a2e7a36bc6d717562ecc1bc8bac85532b94599837915ed05060a082a92bc22bda07bcaa301ee2a82476c9ff11da3192480c3c1040d11e601e84788b1f083c2c74897960a1c34584415194ea0544535458fa1e60e1eab2814086f70e1c1bd93cc870f2b341c38ada8b172bd457b871515f50e2e44b81ef83de163c2c58b208547257c151860c841f5714107837907162b321dec3c1077a1832390d44112010ddeaa88f2903063e0a19fc37719160e3466f837b19d907a668981e919d20cfc3908d1486ef0f141bb8c8a8217156c08549158ab60e22486c17707112426361836c920704a4029947691cf25eca22836c919f233c61f48e5a1b60bec7cb48e38096061ca3148dd8306237a46ac3c1269523465548aab06ea2ab2467cc670e2631a2463c1a302f22122461c05301d522fe11f94b68cdf19bc05f410b821646aa45dc1791b2d09c685182711ea50e268d5881f071122de135959284e309c4874475d88461d72459c6412b6922c61138258909314aca58410ba312042a364c52d0d92136222fc58107f1116622c845f109122b61e9852d03b922ae0bd929e91532bdc578857f15e5225644a823f1ce1229604d80cd00590b3622382cd0dd1228e15f82c5051a15f41fb83f90dbb10a42398e0f1f09140612190b4873b150c2424249a9ae163c12441e5ac06436a077c1e5009e02641ce952b042e140407680ef0db9227e0278103291a1b7244dcb0d05ce22141b54897953e2a6c2c48aa0912b091c011489180aa090c444488d80aa222601b92f907dd2216193888b1025220613b90ea90f721ec76b487fa63a415a43dc26b1db121860e1912a90b706148764859a4c60f9a42ac17b02e6412a429c17b02f244b2422d4232351203e13590ea901b09ac878446f82f2436a233c46f08cd1fae2d084230fd3026c25e83e6848b09141e882c48fb7165492e47d38a0a4f2a3e5d3750f371ddc4e244a188aa12823c7d3850ff51ad62d286b48ebb135406e92b28eb3098c3ed47338e663fea3a9c5530905) (q (ReplayFast.packedGroup 6 0x24f4813416780b640cc02cd1db24c9015e098817f071243e40b9805700b21f9487a405987fa500430995f30aae48c4086931880af059c3a687e504de21bc3c1916b0f161f1441c8173226238fc721843115aa4c3c31185572332091402b8059051e11623a6d115222e1174411416787fa1074a00953d0c2621bc3c588392be646642ca90dd0fd2059a1c4c131250221bc3c1803d24fe0e2429b92772492134eb1390928713016c56a9106867713e489c417f816a0c52098d285026205fc210833b09a640d41fe939307124162269c42127ca504c269826302ba0ff499693930882184c1be874d07c228ac816474da1ce40cc37bc5570eb5134e81883fd2726413c1c4c3e1052d0cee0bf842102624a1419d838927ca057421083fd265a4e4c1f0845d09a61bdc89c914103461ed491946f780b64adc14b915289a74b648914389a23e0ff49c983e1052e453219dc17f02624a1419d941304c610841fe8441087e184c292855710761014486433b88420ff49c983e121be441414bc3d315d105fe78c8041250a05fc7bb8f7f085a016c22e96252b763e1479c8537098626620bfc041250a0b6c22e817702fe14dc14b862f06762b5c7bd433b82ee11742ab8a0723561fb43f9919325a6589c79e42979ea64a1402082db02fe0ff450d840d081614dc14b86f682ff0cec0bf85291ee90cee22e805b2c4a3d5a16dcf7300b6155c1f787ed22d61fe419d928725d24f2c79a8f7d033611cc26182da852f016c216916b0ff24ba48b8819b051a1d32098c4d31e3218cc94283fd09f25574a398445081a14940988f7f25b23e12098c13102ff3dcc7ba8177095a155c1c44131a746010415783a90aae0fbc3f687f30ff2464c27d8a890ade188430588131a420a5c1f2813102fd218e0dc8840874703240af83a28ed3068ca6343af9d9a3b540bb845d1109059e0b383af0f121edc3c5883904de1da4837819d10c610148cf476991b2068ca63907488b31da422c9230925f184c4974ad7a5a6484c40e4885a356207e40f92d28fcb155c3f24347868e1fb22b5c56b0c8a4e22186cb0d110a081a102c30d0545065e20f862b0b42226c58688851726081c5838205032d1c8631585a115ae2e420cbc09b032e05c43904ad78c8a4e2456b934a978753e41b383e68fb710b404987db0fa92f068c9962282df41bc885816f09621b2c9174bbf8c421d6a5dec03700a601cc3bc878513ee247256ec78d15b92ee68e39374976f107420d444b889648421d0c62f0dfa14ec1d045879a6234ac2c38c56976b026c596801497671b2c31085b6975718cc4f343bd877a49ca5d1c483160b098c5824ba181761e0a5cfc63913cd2e562d0841f012e2e541f34b9b84fa250a5ccc5a1083e025c1f393e5172b1384688446788ce17625c9cb0d110a4d2a5c8c41f0c561684108889b0bb124d60f4893491cf18acab74467961a0dac58583271115082625e809b07ce119c10442418b42107c04d83e7098e135c31580cd030e239c1204b058aa619921dec553160902ee218862b22d6202405d850d051a1bc49834241a9720ef41204b8fa5d244d25c6c2b515312e26137910c970f2e1c0b2817b1e752e1e84a8f8092a306740d19098879306241e443098c5e14ec18448f38136517c0ca88f290af0abc42b43c987c2236c4a841b18dfe103420580cd03620f244d384390c1926de76f89b71db12cd676e8edf1ce6062459a4b859eae26dc7a84b839cde3a0c5c0c19d16ff05949e287b58f6a22b2541ca8308762a1a3e6c2fd0f9a1be253cca8714f20af453e4857850e215c55643c98792515c0ad4b7da98a3a7a544ca891f1127fe45e92d287430e84b0c8415100227fc28f4a399aca28e456d4b7ba4ee4492054c0a913812dce22a851296e309741174b6da32a50b25b3cfff11b240ca405c4cb02f62a02283c80b0a0d2cd646c8eb29667382c8994b2fa2ca5192596c4c5098e503499c4b27ac0a43ca308c6110f224c82592d56b03412c8676e8b1da4ee3b6a588c5972929141e219850685d301b417446fba6f21bea073c70b01cd2a360218a8c943b2f0c50e4adf8a562b7a42bc2af10ad2c2e20a95fa80f70c6c03d4b07883e4d32582c41f24712bce26293ea8027008400944ef883e13ba26bc41f09ad2b9e2a9822e8b1f1d842c740e78bca039a077c64d01dd2b962cb8f5a95bf187ca7a4adda3b6247256dc4470dc92b3602d80531d492b2e3ec87010d7a13c243ec98f292d1f761538ac28a7343048649497219d0da63ee836887574fe43c58783109645ac219887d0a0e485437883ab0a7109de13b80a6958f18742cb826d237120d601b838e8f7b187413689cd297a54ba1f5c635235d0eae0cd9426843b155c27387ef043a555202fc1a300bd08761f5810d8d8e496202fc19d1e6d01762ad80430ae210ac2cb8615108e017caf79229106a17cc3de83ab043a017408649ef8a6627ba555c2732a8d2aa630d893a8bff14cc23b85ff13dd2a9e1488f4e8eeb1dd49054a8d8aba09cca6545b58b6a0b92530c445121e2c72149ca611ead017e42395ef085618542b885970be60eac914805b00be0a4a423c557108d2a267c192331e5103968ea80e494e7067493e4a47884a291a4fed0db13fa439a523c4bd148d29863798f5c823b40cc08e907a93f3068c420418384e611740c189f8949f) (ReplayFast.packedGroup 6 0xff409a9473011a224c206824d04aa094403193a306660a6c5b2828905c1065e02b91b1032d135e05a81b91d7a3ad476181a30a560f4c6054197816a015c0c481b90a7a10740cb956f0c2618bc26b8e7d1d0610fc0d1852b1505135e05a81b907fa0f8402f867d1811065e02b84cb0c66565c59a41438a52233206cc7830fda2e8c48e405780ae036409ec5371a21036606c813d013a135c02b841f0c5616840a1916f1a220e7424b81970cca098c48e878324ba410421888c3207d04f626b80d900ae18ac2d0856f1e461adc819813d200e06748208037085a4c0c6538553047a25bc80b413d8b42107c04b83e71bc218ac9d185ad0bca04f43cd830f0e6515be0a184d701b2015c2b78431006e18240d18ca70cbe091c817465f886200dc0d18ca728fe1e54414862b0b42041c37882471ffe40c429488e08c1300dc2d0862b2746107c04d83e70c12197c78f902f1bb64ccc11e879b2025197e2d0841f006e18ac92e87770fda20649cf83ef0aa6176436382470cbe436a304c5a1083e026c1f3862b27463774790903f20621e6c92e9181202915be218814309ae036402b85a10c561adc790947f034614a425687930f2a1ff4414850d0de218242b783f71e3d1b6e13d8b2c8d6f107c31585a104fa50241ce889b0cc9135e02b814301b204a426b8037259e198c89844d78c56168436d414391ce015a06cc0570286036435b803d09ae107c3158a1b07fa3a9493f8e9a8d6f015c26b841f0c56168429b8a1b07fa3a947368e9b24ba0e8433d8b9f033a1ecc7578ea71d4218b60b288ac8c5318a492e82630fda1d4c33240d98286015c06c86b70c5a3a9c7548529034612b45d0937c8c5b015c96f83fd231a521440f882329564d8c3c487b70f0602745b3862d200e41540ce88ac9047412446c9004903f015c1fe918d290a4b7c2d0841f01360f9c26384c5103e12ac292803d013a168431593a3083e05ec9be922f0f161e0c36387c50c5a1764a4f8de120aa40cca068263117e405a40fc05707fa521481f80570b42107c04d83e7007a18ac9d1881f00b610b40759026903f37748249031127a098c1338b2d20291ade06c814300ae107c31585a10fd2565c75488d91d35036602b81430d6e0364753805702863aa475281a30a5212b42d084310c564ba43ca88290a1a1bc408340d980ae1684315841f25be0ff48c6948526fe149478d8f231e423ca40d184ad01761ecca6380d907ce2c2c78f856f10274ba43c987fd09f51ade315940107fa3a7a0a1c057083e18ac2d086b709ae286c1fe81431d7206740d98ef70cf62c8473c4143883e18ac50d83fd09ae168431887830fda490c4098ebb028621bc255895b1cf5204e2d08bb724ee512a316d16b0a4a107c2d081a3261e02ec14684ab0c5a0f9c04d891111811d6ea0087e907fa3ae446c8ef88d6f015c35b881322de0ff43ad48138c5625d4a0047b5a71215dc19382068f3709fc59646b780ae239c31585a122de0ff492e87ed29e118c68e386308a1758ac96644d38a6e2eaa0b3c4210a15015e0b3902900ae0d1c3da816700ae00dc29b881317561e6c35b84d3103d1ade965913289a71adc96683ff09a61dda40fd1192592447a3cdc537175612dc4898a1d103e289440b879a903f0ffc83e4813a59a4b2c3bb8f7f102e3dda3dac1670f6a40a23f2c247048640d480c831528123c923dac16700ae014c3f290110f691f9621085a91cb2396c1ff92cb212e4514285c53d0a151ed601b86631f09059e3da816700ae14dc3f281c31026208a3f2c1670a6e1ed402b87e51756207c411d4c5205d207e29b8bab102753148ce85570fda4c0c9ba819d09863ffa3f2c05702ce1ed429b94c5233a3c6c3f6863317723c7a3eac81f07d91f4e36586211766555c2df47b58b62015a36ad37529fd06ae0d586d48e9b4efc5dc877682cf059c813872300ad1c9e8ce8add0fed1c8e01b855707de1fb48b5947e82d75314870416780ae059c0b592cf21fd1b6e92e87268153070c054416b8b52015a0b3c05702d61b6ca6280b5062a059c81746db82d6015c1a3c053202105ae02b94c500ae05ac1a39499205d0d1ea4c85a9222d05ae1588057083a1c8c0b58dd51e3640cc29e850b233a0d1c7ff416b8db605ac7914723883a0ac4a4c85a91c5e3d9429e850b07fe41ea2d8d2e5259905ae319919d0fda1f6c8b587f902d516a601b866282d71f4ca33405782d6015c770450b8fd24cdc2d4872282d705aca3c816b00ae136e05a83151dad05ae02b8edb0e9a015c3f287d50f6a108404b874d00ae0104285816b1dba188c2ab84db1db105ae77485570742490c87387f50d96188441c89e30b7e16542d88a4502d63ad2285c50b0fab015c76d87d50e9a015c3f2cb7d1d411f5602b804100b61f520a1c0c902be06740a147d59dbe155c49347b580ae39ca3a6c0570c6639cc21084430a6e1b6c3a68ea50eb73bdc96c8ef88e9b3a7c36d8421012e010421686330886024c2a1855707de1fb43f987f9232613ec2b78b0b07ce16543ea8edd08ba12b40bb92d31e151b6e210863328f518c629b93748a17205c70344598dfa18c4306895f053646f43529178826318bc9f8408f8a164b0404792b680af04c402b817f051f0a3c81143898862068c29484ad0db64c3a147d029051e51e49f99030851f49dc0b3c16704de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x168420f875b01b245aca3f90f685b7022c16d800a820f022c005810700ad094e0bd805b085a024c0d184ad250e1d644e7410787fa107c50d94852b2e4b7c2d0803d020e0b6c19e937d0f061e243db83fd231a149420f8a1b25be16840bd8253227a22b40ce908901360f9c87684ab12f10cf696f9131226e231c89442db8b4218a2083c107222e44540fbc2532b59041e05a810724ba1c143c1936302ba045c0fb94608517091c455408b8516022c16d433ba8f21c9c77342db801655bc15182db06133bec88c8301848e2ef216dc00b032e18c43c18a20832f10b40cb805b085a00f416d817b01d62ca478342dba28a2b647804197a246447c4618eea81ff445477389bf222d03e60bd8b288117015c005828b2ade0b6c045913326fa1e0c129833a81170b6c27c808a818f155c09a804721ea4df40bd8783246245a422a84a90476040c06380cd2b1a41dc907908e81170ff409a8047032e03348ed855701f2115407f815d23b64ef43c487b70f0645ac3c587c50116094c87691170da221da129c80922d61f442ca83888117445489891290c46068c94383cb132e01440454197832e1e2c3c1883922d645a4404825304de467c200859506020e2444c90888603421c46c913085b700f4216805b054643bc895936324fa1e0c3fc86312c0249cc3ed93cb09f614142c0894922450a8e8ed89c0851705fc0054253a22a41dcaa69116832f00f49fc8a2882d7057422a923080472254011405f885a329a005c05f027a002a031d40d12dd002e02f80630016025c21080b500ae065c0b5853705de094c151828b006e41c40ce8247194e10b487c42a3a98a0a2e4fe825521bd094e31786fd04a60c2212ac6ef07c2439c33e89dc84a7236c4a98415054505ae0b5805684974cb476b41978842153a0b5d32d08420bbc2a78ee1265a3b5c76e932d1db23b6c2ab86232a261a44759400b80c6017c02b800b02d6065c216803704963ce47b3819d1339092e05a819703620e8412541b1aade18bc1e4867d050e215c6488aac82d7017c29b84c300c6002c01b819702d61f2c7b3416b89861b52005c06300be015c0b5800b1cfe3ce47b383fd026a06747bb92e90f261e541d087fd0f6e3e349e58473286618b47bf400b80be018c0b5805703620f9429b936104a60c04208862f07fa0a2c0058f331ef62e047b0400b885a016c16d8f2d033a486412a800b04d245f216dd0e70a5a346a145cf4700860b6a129c8af0a6e035405a84b72ade10744ea862f17861a6c1f486e70792292c1458c950cee1a0c64e8c8f195e32fc65d8375067906c602f806302d6015c0d882530362104627c83019cf639d45c186230aae18bc4f48b1f081a0c02129c62f04973d547a78f2d033a2dfc7ae41b18a6e12dc235956f13aa18bc1438e73009e04d49f091ef04764f6c2f1416b80c6017c02b818902d639fc7bf853707fa3ddc1d08f8d035714b4346416b80c605ac9b083e5050a21cc55b416b80be02d402b818900c605ac31786ef07c206ac73d8e7514563a0a0d5c07f098614dc48981ab019a033c09a936f0822507412581b104a505ae02f816b09f239e20b5c05f00c6015c0c4816b0c6220dc27c8e751cee155c311951282d739ec7b18f6d07fa188c1e58f7307421aa2031c0570222017c02b80630a9205ac3198537006e014c23c8f771efe3ce421686310e9a0c3c90c87ed024a3d2c0638b7307d911e6319856b1ea51166a8493c482d7017c2a480630a6e18cc01b805302d63ddc7bf863107421ddc3f68f8d07de14b49048b1482d7015c15782b10a6e18cc33384c303560334304816b061e1a7c22c8f45081a11e421e848926dd05ae7b9816b1ef51826319856b8c6253fa2a4c05f0c66521a250c67f12c5071eacb8e7282d714b431086cb0dde351a02fc057016a05ac02f824123620a6a05dc43103462d8c0e38c0a80bf05ac20f862b017602d425081b90ad655bc8b78d11073a125c20f862b0b42017c443854907cd15ae0b5839b9a2214f41cd44a1817605ac20f862b0b42026c3f483e7094245bc688839d092e152618685d90ad615247b28d371f11152601b81ef266512860b585a1083e1fa41cdc41f073a1c820b5c39b017612842a4816b220d152625087230a9115bea3f8793027e00dc029806d231e4ccc9d590b48a9300dc999824721c5135e01b8959223d12860888056873702ec7ab947f0f221fbc8ce8f58873346747b341979ec253147bb40bb832e02ec02b91b1016a0be6120829b8b42107c04b83e714be0e742d0841f07ce18ac3da8b0a8483012c471827f0481093612d80b50372135c33e819d16c62fec0b181e48177065c73983fd290a18acacb805725be02d41f0867d017606e402f945d032a2d8a05dd2df0c56168420f83fd290a19f4acb83e111e60f9c58584ab231a149409a8047274602d406684c70536057405d8da71efa3e2487686cf09b220843ef839904c60e6c17c810308da2a7412681f4873318ac33288f9160d02ee8c68525034602ec63f429b898e03341cc926703ea1ba4126c5490bb1065e0cb824d05363b8402b811105363b5c4db8edc8537108402b811107fa4dfc9c9843f07c2184c33e89bc849b065c031824c84ab3cac5bf8f4c84a311cc250424d9eb23d5c7aa8b850346436c8d3881922d64ba47b040639ce60abc158863300ae) (ReplayFast.packedGroup 6 0x2414407411f801620349de878322d6002c87d893d023e4ba4884839720e5072600590e521b600f421990dd24fe05e402d906724fa066c0d182dd21c1000600091db03920a3c0b6803d0712241488f82c926fa448c3c1916b22324ba41cbc19b05b90e260e4803d20fa49fc88c41c993ee00061fe828f02da04d400580b507120a4400f93bd0f161e0c3e2916b230a485402891df046e000415f82c10c3e45040e481cd0a860a9c5a64389a1c620fc147c28f04a2002c5c442dd8a6e269a147c389277a1e1c8da800b05ba0a3a1c4d3bd0f0645ac005893d261e275c88d42dd8a6e4ef43c1803d0016270489f927f2c4e426a147d39d22a105b601c828e81f350741fe853d08d65484222890f23de0d1a02cc2dd01f20e5c029805905ba03e41c483e902da0e5c83d8189253a447207cc0f907d20b74871438987d20e5c1c4843300720b7481981a308de486a16ec0f902fd088680b9369208103fe0f792bc81f3088420082dd03120fa41cb838901fe101407c911c880b17944df81a32a2e204a16ec3e9079108862008397071210cc11089bf28fe068c3c8921b0f0a1fbc0bc82dd031243aa16ec41f2b1614f425e91ec84430e5c8768179253e0e5c029822104f649548534221846e0e5c1c4843321da05e49b1878322d627d41468787027e486c0cd86390802107c018805300720b74939807127fe154c09285db0bba409c70c90a723c20884066936e880305b41cb83890866101431c906f00a602740d1947f24ca486c3c8826302ba23c4a2e87ef0c6e1054200440587d205b483343e987120fa41cb416d82da0e5c9e387910f0a4f62200c41f0ea617720b6c397071205b43c1916b134105b60b690ec87d300c41c743c98072407a1dec4ad29210e5e1cb8eda87434b5c775439780b60e2496a92071dbd0e2600583972206002c884800b0712062446c9072872f065c4df885b032e002c594913a871300e481542c9a6520b243c14375883e501a11ac52b04690d864918495068f1074278433d87fa5572164c80922d610cc19e428b8ed24a2c94340a38cea498a01cc28b0072437401c80a3051621bc3c1800b0ff2016c56a805b23fa2dea145c0a310de1e0c3fc800b016a0a2c02d931d15aa47f493b8d392b2e3c22145c0a3051621bc3c3813f259a1074aa48b1c851743dc145886f0f0645aca3f8ad500a255e476d428b814602d414582a39a72565a145c28b10de1e1c09f8173259a49cc2ad8eca8517028c93b805b15aa4c7476f40a3816a028c18a80390591028e051886f0f061fe40d0828b007221bc3c3813f249244c488a863909f24b3477b428b90de1e248c9878322d6068c91992e921e9028e437878923261e0c8b5800b0146068c9198b8e814700e400580a3068e0a8c31c84f924923c0a051d249228d00e600580a31a6a11744ed8173001621bc3c1916b0f121edc01c92811a6a115422e836101460a2c4eb436183462364a6392e9211a450c89f9135097a2142051c86f0f0645ac8b8800b21f600e6437878322d648540cd89e529f624fc148920b00720d8405190f886c310cc437878b1096107c76d90f720d60ff429b84c31436026c522851f0c2616542fb433d8a5212b40d187d10bde4c3a19dc793027e2722184ca4f21d90b6e70591388593492486f42a3a4924482145d277221109d600590fa84a3002c87242498b2e185447e41ef83de505c124422d80163c32113c41f088507de3c791fc8363155c37541abab8624fa0cbc00b1dc5050e01d82750ab22cbc0534117940a22f433440eb857e17a416240c787a60f2c369408b8862068c0a1947e80af09b42cc40278b5a1bbc1f08f0513d63bc2005c08b0c6603ac005862b00ae009c063833b223244cc1458efa818f022c319800b00ae03ac013862b061202d404e8189036202d40dc927528f205741649076804f18cc317862b013a02d408b802722824464899937d07a605ec296878b0f121f7c3db81dd0ed2066c0ce9139211652741b0896b072e43ba013c0b50c5618bc08b83fd026a011c319803d013a031c2ab8537087250740439559114233f41138051004e09bc9fc89ed0f16115441c8103233e1d5c1a68595094a09641f3811b098a144a013d117004e445208bc1f70025041e4f08405176503ae0458633001600f431580eb020e14dc93b8117032e06ac261822c835700f43e593752b5a3c020cbceeb01f2447a08bd479273a49d43f69627022d041e00586330c56015c08382a3032d041e319803d0c56062408381ab045b49fc1808ebe835741f446c9122820f016ca3c939d0fda45ac94390e081d7022c005805701d6015c29b83fd026a002c0d58107016a18ac31781f7220106ae02b800b0c5618cc31783fd0a6e02d40fb947921ce0a8c0d5911e83ef14dc1fe846b120a54c4a9089230cee25543d140eb8c5e004c3158633026a0ff402380eb28f2295c67e910126fa1e0c3c3916b0ff246d497493cb271a0724239845515d212941168102820f4df43c187870ff246d49e58251271903ae02d842d007a0a8c88f80eb2245004e1fe8135008e11ac29e9521286608ec009810281b312fc332408b811604f416d808b0016041c20f80d9067a03fc1ce83e10cfa07dc57a862722790cf6045800b020e07dc77c913127fe05ec1de90c283ef07dc0d184311dee44a40bc921a81b3)) (q (ReplayFast.packedGroup 6 0x1ad486d867d07c21b3c68386e911f2191433b8d011a0a15cc2bf8d02819f04a4070406381c6150c031805b000607dc2b888130336067483389a7203d018e0d890e3003e1084071932d1c12000c21980970d6a18d47158ee727424b3c187902f215e033c2a7806320ee165430841b1811643840d887990f02000c0de80030866007c125916103360944833932f259a40ba128d067098636ec37885970c2a113a125c24b003d06c600185970a8610cc00f87f7109a2004071932d0362094426193a1233a098477342519d6a382c83b41b1837a000a071d0e10117068c29480030866002c05a808b052248542e6879510520ef487985430fb9022e001801f0126437402d90db2456438c8dd9229213d00862cb86d10361000e005800321ca007ca0481110016000c010808b01c63ab4829873b2036504c9f2833d0aba098c20340e3803e002c00180210116023caae80e283fb12b4294891481c71174020817725b23c248aa93790faa4542047c3fd25b23c22045c4cb265a3bb408887c1136a3ab4a9a8f0d1e2205dc56b4021a596008429b800b003e094408894090f8226d482b905b07ca155ca80407993fa0952010c0210006002c00f8903224a01e4a0490d280f3240c047803300a604a4037877921da01e40bb82fb08ba038a010c1fd0042022a047c2370006002c00f808f04ea3bb4996941d224a4b6481b4275811e002c00f811104ea3ab439d9413265a4f9419e855704c6414c203c15d177e416a13ac01f011e002c0bb804108ba09d499687c1136a3c343ea8f1084eb002c96c910883fb007ca04811100161d22045c003001644942568529011651fc37887910f2a25843db90db02fa469c0fe947d03ba449c87386c7078a150c31a8762811f023c128c00304a1023e005801f0222502496593f68043068c001800b003e414c08880208007023c1238003080e09d4047800b003e00dca62830f00be4ccc8a890d30dc62542001c08f04ea091c0018537001600dc3e584c320e5101e13a808f0822014c21695bb001641cc13a808f0822101c00591090a6e130c2854411880e09d4047800b20a614dc12380032016130c01b87ca800710b4029819d2432000c02f4407811e240c202c00b2055100630383e90a350a2e12d8b5e811f002c771828b003e0ff49f2815d265a150c00590fb011e4422145c00b003e065c99693e502ba43ec02d911105164422047c05b011d0feea07830b06960b921f4c4c10d760f9a1e4c6590b5615ea1d5d2ef20890e5e31c937e86eb1bcc552401f803e00e60008f52803f016421680390126007a151c0011eb106ae8db82a28073000401c8f5881a312c420393c48073002c00080d11eae06ac01c837507fa00047a7830180020c021c4c9d31cf10c0641a8e7285ef173c90542dd8c3e52ea068c529007202d40d582a7035603440d58001154e12b427e84330002024ca7d81a30f221e5440188290a1a0a4c2f386350a86334a0d5c0010356002c7ad41ab80023d4c02d84330f823d5c0d182dd1ce60cf40d58f5c85bb173ca3f428f895a165c14741b18fae06c2164c8472bdd0a8e2ab9554837b12c42cb84330c2206f400387b12b190a3e203937284c315c430a83fa836309cc2de417fa01e48a4817416da06a410c2c89409203105ae3f8880481a300047a74059801600e60008f5a803f068414a87fa8003000402c816d0072107c0bf936302ba007c2618412803f007c0b5817f26c6014c219809d0a120344834417f803e05ac0b680530002016429b84330f0645ac3fc91611c16066c4d380d120d505b60b6801f00620e3c0b5416d8072000402c853723160f2200fc01f00022c7402c401f82d6000476e801f1db500e60bf80b50002016401c816d24ee0c5488c416d82fe05b40008059096e18dc0ae89d50d8e06c40e191da83eb111ca0241b182d6165c052878b1072557a068c16101a100e60bf816b0866000405a8291007209bc29181b1007a0eaa0d8c03902d6000402c817f096e09bc31b89d502ba1b1c0529165271d00e60bf816b000200e41808eab0312279475f417f82d605fc0d88053006207d490588f50f2604fc26b816b036207d4905879104a71e1499541f582fe07d49f990e283eb05fc86f416d82fe05b20d8c1f502d600040d88ee083eb000426d416b801605aa0e4c97d115905ae87d816b0002016493b8853165105ae00080590a6e00f477e927f24ee3b0478184c32be24df200fcb2526f9000600080b5054605ac0058039205605ac00590fb000202d418a800107fa55dc00f816b001618e420f84f9088a14940e4825321a5072601d93d12651007e0b58001067a0ff40058039016a41340239577026a50748668cfd04c2156c18a801f0c7208ec4b3416b82d643d40b5800b000200e405a833d07fa072482783150c3618e458141c98ae20ff4a0e8261160105ae000816b2a92107c0bf416b82d607249be87830ff200e40d09040839305ac1fe800111260144abb937d0f061fe40e491fd2185072691490f683574a1c41683bc82d700f4164411fa5a20ef2068c03d14e500860d19124803f03f40b581028003000401c83c92046002c01c92d72055005e17b802101a207d442c40018002107c1fe81c9023e0a4400b826b277a007c3c1916b131653ec3098a1b21ed005e14890e913ca06ac00b906902f6) (ReplayFast.packedGroup 6 0x13dc234849106ce110c188863507c2263c2c7405f8086071c00f81a10c7218d402f9413045b0f842e8867d0ab62bc202fc05f00063b720d0c05f00063b740058043038e000c05a93792c2a0a9c33e83e11582276c86f405f8016017ca3f8793027e007c029918e80bf09d4021801f000621ac02f87c126d244c202fd3692229010e00191010086071c02f81a122323bac99694112362448c83e83a32069068602f81a10016071c130822d265a50448d8915121360e8c82b4261852214f400f893f0f2e1f1477083fd088a43bc309942a8343017c00581c7227e3bec14893e5265a50448d8815d2272422c9cc904280bf43e4021805f038d010e0e381110842025c00f80030016010caa4853713ce26d430982610bfe062c0d0822d20ae0ffc84d41a1838e007c21080432a9206840e38003003e002c21080432a9214dc4f3861304c226d404b85ff03160444157816d0b222892130d14b1e0216448994043a20e09840e38111003e0a4c1fe804300b60a54914822c852b071c088801f006a02d433187e52665010e00f90431df6010c33142938a7a002caae8293227e039c8a04293838e14f422286132aba007c0f383e50016044414a855b05250a8e16a808900cb0234032813906c2134214ad0ef03ce455c82c85910ab60bec4fd8f0e838f00040e3800b1f16007c14a8f670c3a0d0c7bb4295838e00047bb81c70002002c7c580031efe007c0f3829526d239fa14ac53d083a55241fe833d1f0a0f949b08f8d052714ac68d41c7823a002c0008f5b00b218e4acb8039003e00049b48e72823b000c0008f54804353ec14881c6803f007c01091bb02390a3e1cf857a84eb000c881411da1f20084a04811d21de0984a09826300160ff429e84450c26438c1e58a4324d109860019100823b0084a048003001604748a58f01223e1dd4599411d80425024130805f801602d402f91270ae200dc40992bd257e06740d187e505de047202fc037048e0e3c4e2805f0eee068c40b915084c30e8411641c78c3e071a010c0210545071e3ca88290f2e212c21986f30a56068cad791e28043000c0008f55004201660008f4f00b24b5c01c40218042000431c81c68043008402c406391de0d1a010c06d0a7a002c20f8001060236746cd8f4f08c618e413d8f530ae2382c4008799004212dc285881313423c640cd89a71e5900867a985711eba186c14983d5089e358c2ca94170bb9007e0008f3f003e000c01090cb0a6e4cb417784b71da2406428590c48043000c0058537265a2e7c01090b1219a20d476640218a6e2e7c996800b0842025c17784b707ce1d0c01090b71da6406c85f885f20c900867628835201e0ffc82e401f803e000479f401f803e008400590d521a2000c86590b529f61e443d480631da2504407c906325124062031c01f004215bc8684021800602d4005802121624324866829121760a9c0d183cb14f627645604021801642ac29e80b5004250441fe81b9088a18d433e83e1214e068c53e402180423b3c41a90b28043002c29e802100c6291c0c486e10fb2403c80e866107c2038e379852b1a11018e0718063106a3ac2071d1b1201d018ea7d879510521f9c03188351d39018e0c6846b0a7e42b2010c53d008200843318eca8043068c2d492e91d8e1e443cb87a910564a247588a470d8e1b8456f8ed4803f42a400f8b9b26f2000c0108ecf2192062c1ff90608043007c961802f26f2000c331959b1d99007e5cd815d26f204440019017202a3a74900901d13264282001c093003e1084001843300c60444a04802101c6098480c93790f8209f45cd86391d3a405c0ae947f095a14a41c0426181c6008400f8063000610cc04992cb04c2502413a9379215109d60bb940908423b3c76884ad0a5209f431c87e284c3502499687c11da1038e010801f00c6502408880030996038c99689b504a209842ab83ae84c3000c00f80630222502401080e3265a4b2c128ce9d26f6404a071c0030b2e008400f80632812044404980e3202e4ac440c91a72141038e0718021003e018ca0480030866024c14790a081c7007c0319409214e0086071801f00c60444157800304a2008429b932d13ce184c0d092cb02d9068657e8efa8043094401080e3003e018c088800320a200fc22e855b07e21fb43fc81a122710946010801f00c60444128902704ab060c8764251803e4cb4128801f00c6044456680030866024c14a92290ef2463c7524251803e4cb412880030866024c0bb803f052a117496587fb0faa068477f425181c6007c0319409000618ec1f285570c2a2c7a010c4ad03fa007c03180e30222000c21980932052008481041fd82ee07f20decea5292e3aba071c01f00c6002c05a80e18c7209f49bc94090b6a038c16f83531ace0382071c2ad076203861ef808b8a86462a031c06300064b5c070808b01c6094431a81bd2c2a3be2128c0e30006018c148808b001602d489e83d307c2092e1538ac0837b000c41a806281c7007c9968063000620d476d40e180c6038407181bd106a000a0dec01f265a3b82071c0e10116441a070c06301c2000c3e390e905ee000a070c06301c603820d8c5f51ddd038e00f932d000617d476d40e18006018c3e3808b21d901e629b863d13cd018e265806301c614dc03c801f01c614dc03190e70a5a002c21080970996))) (q (q (ReplayFast.packedGroup 6 0xa4177932d205e3b9c2d8801e81cf016c02c40a38c2e1eba037c02100023d5c014841d00a6007c000954926ae00e402cd1fd043a1fea029c029001600040298f790002007c00580211f0e1074aa48e81233a205c3f64053805200840058053224a14f417784b7265a40dc776850b2235014e010800b221200a4177800b265a014c01b80411d59014e00f94090176002c17793fb0aae12dc212809707ce165429889e70c2626d405a892507de1fd441c85b70d8e54c4234847d062214748788bc3158a0e32014c0210016000c000802922423e048a39409265a43341878f0280530474010800321fe014c001932d00523ba2029c021000643fc036824d00530444a048003136a014c50c800303b200a48604053803e000c7788ecd151a3c12014d37b003d00860108723003d008602980290042007c005811100b206340c493e51dda3ad42cb93a12609016602980210222012c014801f0016000c890827522c5014e0148431003e002c001800100a63d8c7c08e7b067a3e0c30a86f303423dca029c021003e002c000818900a63a04737859726ae4c12029c0f9004100a6014800b0002039c7ad40298042014c0d180b509fa06e4157801f0016000c02c806f00523c0c2ab9413283a2a1c10f8a8480df014c02c8021001606349f28ee280b3007c21080210862024c2cb861900b20634176853d00bf11ac131933e80b3007c00189a5045a12d4840405380421084a12402180de016405d84fd016a00841fe81b9034629fa010c197001600840298ec1045a3ada029c0a30066014c094833b28fd00860cb802100be028a0cbc021014610c400f800b034e065c77685970f59065e0518197052206da0cbc197034f069c1259466804301bc900806f00b213f400f85ad016a0084a0480bb037227e205dc53d0ea1017e2d48eb48043017c03783e10a7a008202fc3e10cfa01bc02f853d0a562bba02fc1a300de016405184fd001602d48798175017609b49f28f10804313f400f800b0cfa008487390db0de61b342958d090fb2341a010c1a30862007c02f8021128d017e330805e84a34aec765424d8006437a0ecc01f0006489430a8aab225101be02c8251281201bc12681d9055e007c0058003067a3c0c6be8d8100ba3bda0ecc003067a3b32002c273000901be02c82512812028c001826100a600cc094947f0f2604fc037829303b214ac12190ce8527000c0ba90ea84c3028c02c825104c2502400f800b000643348a7912d0c4228da130c2612826098c0019105003e14ac37986170e6a000c875426180b20944a0480a3003e000c7828ecd0c2e15643d78ef084a3098402c80a3003e000c12885a91dd2504c13ac26325764452128c27504c2068c05184310b52094213ac26129f61e44273801f0b2e0164a098263233d09b60d1812913a251fa130c00b04e90946001801f1dd23bc413683cb00bd08b600f83cb045909362d480a2833b016c020819c81cf007c30c829108620004a7d87970f8a212c4e68b110ae23daa02cc0e700b106de06489c681cf000407380031ea906862cb81a081cf039c000833d26ae06dc943824b8f221fbc8ce801e836f039c000833d1ce5039e051853d001600040738f5a834315c442385f281cf0104073801f00023dec02d819da3fa155c97b40a38342002c0ce80a32812092c81b40a3836e13f400f800b0346093405182512035028e27e80a3036e068c126801f0b5a02d42ae853d07ca2c4c54281d511d6559c52c424d816a50440dc801f0b5a21020cec19d01460f2c41a800b207906760db81a309fa02d40ce83fd282206e453f419d81460f2c75140a3836e0684005902b014650240ce824b803e1c8c750941304c64aec817419d8496028e806801f033a028c20285970a7a071c56693050ea23ff20e3d41305ae565a051c4fd003e002c2d680b5038e40dc13481a301463ab4a088862838f071c57e902e838f007c13481c6849701340e3801f0016098c1369429207a400425a89a4833b40840ce81a0845b09b40e3c01f0c32579c28387be8343000478c419d833a068c0e381a109fa007c00580b5045a406c53e81b928220942116d409203d071e00f826d0862002c0d1805f205502ee0c580ba8343000c80a800300164134a049031052202d4125403584e600d48e2419d803e09cc000819d080a068478d81c71cda51fc3c987fd000217520e3c00100063c8429e81e7003e16b419e8f2907ca15642958d00834306840dbc0032049068600f855d04e610142cb81a303ce13f42d680b503420f9430a8c0d237206e4a088ea48343007c13992ba833b068c218800b0002017c793800b0862068c02f8003209a13f405a80a31d5a504405dc1b914f9028e00f800b0862068c1d5805f803e0a449884043882a168c2d285c32a7d007e02f853d0086462c0e38043005e0f8400f402f884202b200fc1c700be00bc0c5800b0086108404b80b5015a19f400f81b9096e279c0db828f07ce01fc05140ad8c6a110a00fca7d003e079c0e3805f015a096c017818b033a2a4c11f82431d6902b600f81c70086504c9bc83fd088a18d4116402f838e1084021805f01621d44056802f17364f9400f81e7016a096c0d086e10ba619f41f09487049a06e405d80f51525068602181c70842017c0588a610ea22e6c00591b1012e007c0f389ef09ea) (ReplayFast.packedGroup 6 0x104c5ca8b990fd249b45cd81b7080e06e4200840502c6095a0c6c18d2bee0d1c120826d09fa06e4088862b0b4210e41b0859b07962e545b1853d08d6081427a426d82ba4f941a38163075d0636088862b0b4213f4036826d04fe06340ae827307460cec86d823d0a7a11ac12d84f50a7e156c2eb82050cfa3102139c15d04fe01b412081110c5616840b1847907620eac1e5823d0a7a11ac12d84f50ab6175c1028c4084db0bb4001418d80da13f412081b9022209fc0c683a30676436c1ea8b95047a067c145418d82220934136818d000509b61e5862b048209fc03684fd037204442d0825708f20eac11e853d08d6096c27a820516ed095e1e5806d033e2d8c12b8b5f047a0d0a12ac01f04da46c41534187846a132c27e82f90287007c13a40e1884e509414d401f803e1794070401f803e093401b8247257a092a01fcb47168617ac5a24035812e0264156402f98921c44623401f803e504c0d3401f806a0ff4126803500da00bc00f827f26fe18d42e885d307c219f41d081b10d9e0d0c2ad8d0a805f00d48d8827f07fa14f41da802f07c209541a183a105f608d201ac27f06860e84126823f04fe069c1e5825b152618741f0863505d100ce01f823d02524bb40194001806a00041268ac70741000600081a6806b00040a1818704e600d495d8380806b050c01a818782860004282922504c1050ea048001061e4dec0a14001854609e4000932d2826098c9f285970752061c20884050802186446543a984f20004996941304c61434116823121da0ea421587ba8a1b09e400084ad0a52143408b81d907620254915450da826098c95d82608547504c13182790b2e0a8c4979614854709e422e941304c64f940ae850d036109e6036805284ab19f4567400187fa1794a09804500da16b413c955d07ca0004014853d2b2e243c151400187fa557430a85ad282609e427b8111055e4cb49f2815d04c601b42cb85b9107a464c18491a700020954208454f80aa00dc1e5877b00e515264048878894334bc2508d208a63191ca7145238c564cea28fc63b12d9147691980e68a2709bc12643d98d4a0f62286c9ff2ab5142e04c841a83b74a240cf852b03b50006000874e8a1300044724507800255fa282c0010dbd13ee0008d2c89ef000469444e38002372226dc0011b95135e0008dc689a3000474b44c180023fa223cc0011f5911be0008fe288d300047eb446380023f4a21cc0011d1910ce0008dc0886300047d2442d80023e82209c0011f3910460008f9e880f00047c8440580023e5a200c0011f310ffe0008fe487e300047ef43d580023eaa1e1c0011f650ec60008fa8875f000474343ab80023e9a1d4c0011f5d0e8e0008fdc874300047e1439f800236fa1c7c0011f350e360008dc287030004748436780023eda1b0c0011d250d1e0008e8e868700047da433b80023ee2187c0011d110c060008f9285ef000473542df80023ec2156c0011e250a9e0008fa2852b00047f8429380023f62148c0011ff109d60008fcc84db00047f5426180023f6a126c0011f81092e0008fc4846b00047ca423180023f82116c0011fa908860008fc8843b00047f741f580023fca0ecc0011fa1072e0008fe6838f00047fa41b780023a120d8c0011f9d069e0008e8a833b00047df414380023eea08ec0011fed03f60008fca81f3000474c40e780023ef2072c0011add033e0008dc4816b00046e64093847e1874162406f8de610bc295882680bf006c00780fc80bb006c201405b835e269a019c033019d016613795aa80a74a14014403987c219f46844029803e3b7401480011fa638b41d483fd0dea54cc022804920623d8c85881730072050c88f403980023f4c1d48e2d0dea012485883fd2a6640c402289410132179420f92df280e11044c790e70ab6447421786f3046a41e401c814b07ce17142e080b7197d00e60008fd3075238b437a80451ec60ff4a99903102e62f4a014c0010e7a3b72010d2bb21e9007e76e80030bca0abc4b480612bba0a9411890f50ae20ff4580400b8d2a1cc2001cfc7000300a400f94c50006002c00080211e063bdc96b8028804300a401c80010042007c0058003265a451c2fa913080730474000c053001600047ad8059003e039c01c805380b6014c00f8029298a016400f932d005206c402dc01f005253140058059265a3b8a02cc0210016442401090ed00a700a414887bd003d00a600f805b00b20084037802900a614f421285970866024c30a805d2066063402f82ec80bb016c010805900a6007c0ce911680b7016403780290042007c02d845508d614f4a0480bb21da02d402e8ea91d7a039476740b5803e16b4014805b00de50241f2853d084a002c022926f28260ff419e959709c60a8a02dc059005201bc212800b016a016c02283a9015e4b6c0dc853d07fa0cf4acb81c7121e036c56582cb05aa13c466c91cf0785016e014853d00de00a499b806f0222502402d805d803e16b41f280590042155c87680b503720174a0f8a851626072c52c405b80b200846c3805a80bb0164029802115a6088495f89a880b701640298021003e3b3c6c1805d1df10166014801f01f2016c02c805281cb0bec01f80e525d503e607c8029096e14c40378425012e007c00585ad136a068e9fd83e7032e11f40fa9530832f10041f340f980de)) (q (ReplayFast.packedGroup 6 0x110c067809f813e09d2067d4790c5603f205ac24724962c14446409fa7d2069a012c07f004a14dc22182b106460c5c05a82af04be033c04f8649083e196c0128563083a108420585370aee01fc311822f189e121c910851b0de2068407282cc834336bc6d0842b03410396137817b1189033e20e841f084202d401284e31b56362472983830562091c7238df5234a28cc9b2409f8c92107c32d807f0ac602d419183170ee20ac4157825f013d02d62b280258cb619241588025083e158c05a83fd083e033c157807f06460c5c27184b90555033e311855700fe2c7a05acd7505620c8c18b82af04be192432d8025083e158c20e81bf05620c8c1908317064a51e48cd8e531c024b3c17a8de4804b06fc158807f056e0ff401284d72ade0394067838d277200c412393291c262222012c3230cb615dc0df809d0562009403f8099073a55bc58580b509de386a166ce531c8251c46bf42b780fe1102155c2590b5d06fe1908323062e0c94ad982b1055e009403f865b0cae19241918321062e279c21081ed08820e7412f849706d615dc9c485a111ed02d632485ad15b602d4711920f1c2902d618b82af06420f8c03f8da3144636ca012c2b100fe0094aca89e7016a392c6c58daf28e2089c73040b586460abc19082a50ca202d415780250642195c384807f06460c5c4b4825f037e0aac16682b719ae17ac66842ab98c631842f58c68837f01fc01280b513ce25a40df8da71b0a105c72241bf816a25a432e832508f60c8432b870906460c5c157825f00fe18741a78afe816b0abc01283210cae1c2403f8323064a135c05a82ab037e194416e861d0a520e9c6038c130be2305216ec2af06420c8c15580b500fe194430e82cd9a8235242f88cd2804b0c8432b8709004a0b342a18e2285a702440bd93630f1a480a166c2b10a7a150c292807f06420c5c15783d307c60b7472a84ad059a0b4c22e8de70b3e362c01b82e91b5e25e471e42e988420b9e587858a85a701fc32b86490dd233ea166c07f0cae123c4a781e8804b150c0128e5f0562397430f83d313790a8e237800107fd0a2e07e800104e909fe18a82ac84f32534650871f198d090678390d1227247d48a841f79cee43bc7b8937b1ed5079618d8844828f4a8c05e866f108a051c115802c83830efc1034033806607048dd85a5084e025c1f3844704821abc31581f70bc209f40f2825b0b5a587c1f082738cfa2a4a120c03323760b9a0e0c0330ca6190c32b86550c96025c24f40338066566c01992850066070431595d6838300248dd803303ca096c1f583e1038243b4879915b084e025c102824107ce0954007938309ca138429588ce84ab28b48d4424183ca096c87983e10a7a105421f84430b862de429041c1a376109c04b84d50cf6521c29984b727f618d42e1825b09e2065c87983e103ca11fc4d585190a4100ce019824104aa43ac8dd826d03ca096c27e90db152a07044f38a9f0c4e2c9a0e0c63508760702136c00914622822120c009237600cc2d090ed040a43ac12090db2142044412bc1fd204109068dd85a104aa090476c4255a82617140f64241a1e20abc036825b048e18741ba82e90c6a43ca102d34312e61c220ded2d9037906360c681b7848643320c6c2430a7100ce213809723760f9c01986470cb215ec2628a0921d608140db8569031906de213809707ce00cc2bd84c5141243ac102844113ce46ec0fb825b03ca06da102d0ed098a19643238009237618d4315891721e607dc380825b03ca15a42938205087608cc9a7888f06360c64073420591da15b446740e7908a019c0dd8566806743ac213809707ce039c0fb803321d107de004891f27ca4de403089690df6052c5164033884e46ec0bf825b03ca00cc2218635038343cc1f0867d0a5a30fa019c0092376109c04b83e701ce05fc0f2825b036e553c31a823321e6096c0f281b72a9e1d1486d853721da1324a1280330de615c463c4033a07a3bd401990be836f436c21d85370a86125c38083e121e6189c4bf417f884e09f431c918b0bba177c2a188f882eb40bc0d9907682c701540fb817e8287448488a90b10b223ba2085c0291e05039e6888427012e0f9c07385370991039e00484e922de344421391bb08120dcca1290ed0932096c0f290212b924b64778401f873a19142bb8b0a8013109c04b8163003e050c2d083e70956002420487e901ce0d1c87683a30a5205dc56440e78286109c2d0800908121adc0b181750286109c2d080090fd2102400f80d52376039c1b384390a1208b42318129246611741a040e7884e050c2d080090fd2000c1e5816302ea050c2d084270012102400f810b061e039c28e81290a52206a085c10b02c500260a1813d028618ac00f816301aa07040db926d1736154c92f8009061e0eac0738367067604a4347400983720354004817505f62d841028545146908163e18bad0cfa07342a18bae801306e486d834707aa43b411e812902be067c00482d305762daa0e0c14302c603545ca8192836f050c21380970b4218ac0c6c6af0b4234441ce81c1059900ce0bb845d2466207409f879d0065007e00f95f704e9061e31585a104fe3c5c92f86ae82c7061c0a18427012e16840b1841b0005058e0b18220830f050c0b184cb030e0be42084187827a050a0b1c18704aa168427e8427031a) (q (ReplayFast.packedGroup 6 0x31e0138e7310f6007c76f870b1dae009c7398d771ae6029477185ad1366031c76d40a5814a069a01ac41f034e00d435e80938b4a025a01ac01f040a069a00fc01f006a3b12045c6cf04d605a201ac0271ce600d4299918b10f6022c37082cc8117069c04580359db205e40498ee5079e00d43e083e110f62ab201ac27b0069024e0d380a50216107c76c81791ae63b8c04c86b509fa009c31a853b072600ec76b887b1d660dc40ca942d0c3a1e0c5dd87f906c6016c215810f0b3a5762045c0a5013214cc25b8913051d00ee0d78a7112f6280a011cec5003f00ec00f8ed70046079c12d86351dc608fc30e8a9e8077022c011c0271ce6069c0c580230f823b5a011c03b00463b740bd826701260fca0c5c02303163b5c2f281e704b6107c04c898f1dca3b7c379823f1549062e01185e5083e02644c7863900f615e476d83251dbd008e0118347014a3b8a01dc023034e029477a80271ce600ec031c635015d00eeacd8ed7083e062c03f80c5007610542d285a30b8635e4031403b84ce00ec3f48a3f014e024e3c587c5037a024a0c5d59b0315008e01181a6837f0c9476d40a589d2007a011c09903ce107c01388bb0ab602940df8ed7003e096c01182651d0218740fe8635050230820fec0271d0239f4741898f0de6309c63e85d118e106fe45d8027014a39f404c841f231613a431c807b1d02150c73c857910fa3a0a052c8bb004e02943e08e74814b22ec157801f004e0e24740409b885e0ef201ac01f031609cc77280351e1214ac128843b068100d600f82731dca009c04d8e7d0de6107c01a898f07c22bea04dc2731dae007c772826303fa107c052810b0a5a50b43c487b71dbe1bcca9c8eb30136263c0df40a5831609cc76b85c51dca098c20f80a50f121edc3f48eb32a723b7a139cee50316107c2e282730a16069a139c18b068210ec00f810b0a5a09461f08aee83fb189c30e8f10837b0f4c772418b9dae0f8469b8ee4818f14a406341698a5a05ec5b684d8803f05a427780990b4218ac20f8d1101820e7429b853d061a007c2ec41699dae0bb420f80cf070103160138e72815f107c19d409781320f9a047c28f0dc2018e29e806280df0db40d683b7018500e629e8038804f009c76b808f034e025c2108111281201bc019918b09d218e45cd827d2586042ca4391af03160fec0078bc30306444c05f406f80de3b82047c06f1dc2069c04785e500f65024088918b0c7209f43e0854329365124a9481bd1dbd023e05794090222069c210806f011e13a43198ed11d56110c29b81fc811f3c3475687c1011d02be0378397258e3c32037c0271dae069c013806f02d2502408880af021603147624169834e46c4392802700de480405781688307109405884ed067d05a62ab8ee31d8a3b940518e9e815f009c0d3806f08423b5c08894090c663a7c7628443030614f476e406f8966436a013c027084a01bc0ab818b1d6601340578263237646c477081a71d3e155c986804107de16543f6850b22d24a2476f406f80de3b1208bc6352ae1009e0b4806f004e10847668ed1055e3b2439f86d1079609cc1288ed2804f108415781171e02042c778839d0796009a08bcee1034e470413184211db23b6c08b8edf05d214dc75989e70962184c2ab92bb120e3b8c296839d1dc9045e2108ed92382098c0ab815d0a5212b408b8ee3073a3b94134c6250ded05a635c806f82d201bc770416982d2522414d416982d246443fa876d0aba069c03782af03ce0f9412d8269053619cc7728625047e26eca73859308760f7436388b90e1a34fa14dcedd00de0a6c77041fd83fa3c1a14dc2690aba4644a7087f5107216cc7728ae30c5e3b8a139c39d05061bbc1f08ca082d3538477140c583063a7a037c1e7018a00cc04e82ed23620fac8ad8eb31d3e05a415783e100de18ac5ca825b09bd01be04e82ed23620fac8ad8ee51d3e3acc6ba8ee300de289c76f40c5818a3b6c4e98ee2818b00cc213809d05da13bc68884ab1dba149446e8e9f284a14dc14d407d883e0ada02dc05b0a6e462c03e827306723d4c01b823704964cac3c1878722d204fc0398051000e1b0c062936703364e2c835405b8a6e462c86e82731ea60ce4125853704e64b3c12384cb02f6408c02d819514c509ce19c853700fa462c4f391bb0c6a096c1f08273068b090c12390ae867314dc03e8eda8627105c125428f8cea009420e84b707ce0a3c3404303899a27ca11ed129225a489485d41dd848e14020d2c4cf09fe0c4c417852e81d74d8c5198a3c818f05ec256845d08b6115c048899126c61e2c3c187890f8a1f7ca3783390f6e167431f884f0ee61e9443380c70da607840ee943f04d604240d2836901d60e541a28303047a04aa017c02f0e561c7c64043418b5a1acc31a8ee08677150437082f4864b525c772432389de030426385a1003e0e7423343218de606fa18bc32d00ce2112187c7e1077629c217cc6f30a5615c46a142f7836a4ff217ad59104c64ef4a9b8787082a46d43a985d885db002417b42e9884206bc3f086c901850b7602581112bc50b3620e84b70a6654da15bc63512d90aae38181b512e506fe58d8b0908762cc20d0c3e11a1d03e609b94ee819f51e406785430a7a039426884c1142e28cc9be40e5813e02d415780f907a6189c1f089bc813f00f404f40cf807a) (ReplayFast.packedGroup 6 0xf402c811c807b00f400680190026000c0bd80a70f161e243e287b700ca0f4c0d840658362000c0bd805b00da010406a8627296e22b4a968245058608e4084812b0f420e7c0fd405384d60e8200cc01900a603f202cc4690006132c37789f721de564c36783cd043a14dc1f089dc80a7019402c82ad007a014c00186cb0aae188404890db262a0614a728276812318842ab80030d96268a032c059055a0064009800327e6047202cc019002606c407e80410096000c36585570c42016400f919d0fea1fcc41c91930b7e098c055815d020d01662ab80030d96132c020813507fa0234a0981ed0dde087c692405380320104088827e8033006409e8009055a004c00184cb1a2245bc1fe801f09f6014c072936324e6384c116405383b2072c11888b704c100663e0839a8027004c2a180190262344424283fd08de108400f82ad062a11a44fb924a8033000c2a1805b07fa111431a80fc80270104009811103860ab2009c013055a000402084210b5a150c0019425090a0f0c02d829309620ff42ab8623019e0192009c5131381000e001841d00a6034406b80590122004caa48018812318ec05783148027016406b827500a60c540298013003e01040c480911c161fec3c280c726c5016606b827500820624235853d083a042c04f846907d62b2c02c409f813e0fac07e409f81ae014c0858013008211ac29e841d159606240dc83e10cfa2bbc57d8a7d0a06027c118401380260102085c04108d614f420e8019256655bc023813507fa54843a5823b1232082a06bc0530082062447382df062a11a4ab786130c5e04744ca821d21de2524020846b083a4acc29e8237048e035c00f869b07fa2924a9040d1800603444e0805281a34c54029405983720ec4116840f21cd014e02091b105590106020800300a6034402c84f9003d014e029801f00b34b3c11a405380a608d4004810e80a7014c31d862f02ce10b420282a70216000402c82ac80a7014c0b3c0d1265a043a029c0d1085a10c499682ad062a014a085c15d02f64f9415640d18216034415682211a1a08d2087d2490559034608580d1021e104492187f51072002410e855708420e743e981f4821f4b6411a40d18082000c110810f01a20a9c216842f0002165c16982ac81a33434068410f844208d40048d0d0559042e0208002819f149421f4065838e0a4c48383f080a7483c20240418082014c2029285003e00dc032842d11ce09d49f4838e80cb1014942801f23d60e3a029c53d083a248400f8041071e033c208805300120ab4283961c80a701041c78315055a502427b8891060101060298041021609fc29e841d07fa243ca399597067a504ca0482d507ca01944cd410b808252640298041003e04a413a8315055a5024000819d23ea0a8a020c053250a007c01280cf0082042c156810f086611a41168167233a26c41d8410f8252009451e87790f521fbc8ce821d09b64a240b382de821704a40b9931d021d010600f827500820ab40b9931d08de01640ec40418082000423793e908d1034614582ac80a7132c473810b02d203440368053052503460b483fd0a7a1114067822100120ab40b9816907fa034406788e70a7a062c148852b0d19062e3098009055a4d8c3c487b70f1620ac1fe81b10a560f4c37981e10e6e049434e84a70952112423d83290eaa1c1c684416980120ab40b9801f263a04a4087c0eb03b1042e4738009055a18e4acb8091263a007a067c0cf055a4cb40678019003e092c15685331756002407e8037233a1fdc3c089c50499033e067801f083a5522067c06d0032042c17880cf02e64c744329273039611542ab875d08dd033e036841d071e033c202959b0629042e036801927f612dc299841d2a8a1fec3bc8473091211f4243847702ba49cc085838f00aa117c8d2410ba4e604a498e807701d650ec2c681d90c662d7206ec1e9075a081a068c41d0a8218d421e40c782c205e41ea40918c72565c00c82310a7a002415683ff083a02bc17a81cb0fb2502a00cc05b04ea007c00c82ad0012000426082ef08de4afc216401980b6000c13a801f0122031c00c8469082e11ba00cc533096e244c03e824b082e006414740c7862a18e400f82750a6612dc489841d0a6a551417a828f0ff6037470581ca812309d400f81c326f651e40ec405b803e031c156929d003e031c156827500b60d0c1d095f50f061fe4087405b81fa034431a805b018e0ab400f809104ea0e840b48595021609ec189824c82d310bc25688050ffa043e705824a8217061420f943d0bb903460d8805b018e0ab400f8527095a00c44bc83a080b703f4068805b0441034600f80c7055a09d470582530ff5031e13a8009000203f2062c031265205ecb0d4023813202fc8d48811053e051a00fc01f018a008c4e040a5863a548c4694023804621ea045c643210500e628f807b0c660a7422180c328da14542a6401f803e3b8201ac6c106dd009e04a80d08047009c739801f03863b8200fc027014a39cc011810b02f6007a011d59b0071007e01381a7004600e4739803d00f618e420f918b0a4a0294771801f1dbe09ec01a84ad1086168c2a18575037d00e60138e73018e3b9400f8edf014a00e408584ad1dae022c76c4039814a3b8c00f8edf018e3b94379852b006a00e2063c0271ce6029406380630215))))) (q (q (q (ReplayFast.packedGroup 6 0x150c01d41538002043c2a1863b004a020c01f810700f638740a8c333237a1a9491f410f800200fc049810f020e14dc09e812d003e4cac3c187f9023e031487c413d800201ec319829d018651b42bb86530b4e523a087c001012600fc083810f000201ec096801f027a18cc14e8013081a05363069563015504f699587830ff21c1c08f910f0a5a2c6c379910c823f0b6c8a8410f835e04f2049c001004a020c01f810700f604b400f810f0c7618cc08f814d0e0e3d6408894090126414409482408127132c377809322ae435c82c812923ea4502049d0ef01260f3c68b86f320ae398c86a81290666090c5aa8359188d05360008537061d047e000803f05ae0b448d4800f22c63d62087c001004a020c01f807b021e047c2a191bd13ce36b208fc4cb021e047c01f8f590287000c0008025007e041c03d8421022250249bf89e7040e19ac37783df07ca12042468497063e0d4c345822f15e615e414e94ce823f000404785370075043e00084cb007e043c08f854313ce00ec7c2411f8002047c0d78537027b030c14e830e823f000c01f81071f0a454c210937f13ce081c09e410f8006043c27e84cb007e041c96c811f084204449bf89e7040e416409ec6ef0257125c0f4411f807e3d62087c03f0a86279c7ac410b85c60b84127828882030004102923d0d7a056a06ec06f000102ce25680b2817325740cc815081271b3c36590ee8107000403381a9017d01ae05c8da4807f00040018093021e06a43e08107290a462c2928639083e13a403d812d003e009429e848d0a86126424b8579131e0374095833300d60d4ca8f810101060444019822f11f200fc8858aa9228e414c36794fc807f000c0008111025a007c20f84e92316150c4c7807b0c7215e4a428497093214f401f92d920562aa4816403f831a00fc5548a510252413201fd04f229e04a401f408381063d6c11788f915523dec02a810a81072b9c1a48483010648b413840938002107c263809280d7000400187c1083e13a48c58543131e18e4a4284970b1601aa08ec42f023e24ca080c15d173604044ae41099eea0154084406b8002043c20f8639231614f4a428543092e1264246806f21e601ac4ab88f9023a025c0bf814b020225742c48930823b00048c5854321e6107c037811c80d700048c5854321e6043c0d4807b004a041c096841f0c72521424b84e90af203740958481091a2bcc037806b24c604f43438c7b045d04f634585c9067d01ae000918b0a8643cc096807b020e107c31c810f0a7a521424b84e90af203740958499091a01bc0d4809702fe052c0358c7b0dae04041bb406b80d605e40be8f8282570c7c4598b7081bb462ca4284970a8614f431c841f0f82041c095831f0c82192c1ef86e901b904ae000827b23165214240848d15e6009408781a90c72107c083807b0db6093c04b82e50b4a547ca068212823b083c2e588d0821f00043e08107083e02fc00d806f02a6056c20a84bd098e043a06ec0dd1c49043e00084e902ba02fc00792c300a2006ca42918b0c72107c24685430932125c464810312ae465c2ef82110bb2037413185530692042e7a68f7b24523e3a084cf751f0e48a47a4410780020a640d680c2816700c40f8409980ee05c40c883e514da2c8c04c809f8aae42f204cc00100ee05c40c88099013e01ec31d8579083215f4537409f813e007c1fe8a68813f01b4059825b14c5026631786fd07ca01dc0b881910832260c2c440778842029c04c8077013e27a429b932d09a6007c12d83e501662a6c591852d1531027e04f853713ce064c06340b3848e090c1a292c9201d027e0c98001014e4bcc9c193e5001e007c05f91a92bba21140cd89ad063604ec04f853b2c26184c059824714a2298c0e88a98813f01e404cc0030002029c210807d006602640c9826d07c22f0c9c180b1041e003c04f4077884201dcaa4801e814f1084053815680ef041c81f9133025246743fb878100ee28f4121911528124302083c0010842041ca0480390e1e155c9bd81b71119041e02a910101fb4674a3a87f72a0e40c2072c001025a039486590c105924332072c01f22064da487a40c78002108406340d7a82a46a2068c613036605b482b40cfa0163fec80492252005031e9c1875f016102ce00f814302ea058c83f81b3206d029e0538000815f000403d829d235a18cc05582e3001e007444588748157000414e86330c15029e1748192813f061c0f2830a8133000420f8a3103264e0c058800f0b96174c05f80970a22279a048ca5b14aa0af4528408f85d20002032d4c90001016e64980b31eb101660018001098606bc20e8533284e261c230836d2941014e00087e1141e05340009419035e130c0ad806f12f613ac22940418002000c20e850b0b461ad425b853312260094047403d800619541e44019a50a007a009c633088500260c9938280070264000c013003200242d68001055a0c540098019001200f42d6800300b60ff4265863d21ce155c3658621094100f600082ad000609bc01e817b2b5500f600082ad01220a42000c00300b601040888001265a4f94a09829105260a540ae826304d1002600180190026132c020803d055a002408881c7023a11a431e86ef21de2cec30e86cf034100f6001801900b60ff401e8053290a0932029c31508d100f600982af00a6) (ReplayFast.packedGroup 6 0x31c319863b28120444210800b22c6003c8d495dd05a200d4850819301160cfc05cc30b0d1254c402f408b8006000422384e50dce022c04b40b387ca2dc2055d48700ed024e000800b02224dfc4f394090b5a575c0048193001e250c8d491ad058e024a051ca5f012d024e24b83e52a5208ba002c00501250026088800b0011024eaeb8001025a007c121855902224dfc4f38499281216b403d800b00ee0f9404981291ffa409481381652322150c3f98bc12059024e000800b025a2d6c5a0861504ba017c8ac8b3f04364422002c0010c660444096801f000a40ac9129022800b000400581110c7618cc049812d003e058c121855905d61ee400240939ffa41d483990690ab2028a037c12f0001017e18e9298807f108c104400b8016480431d854313ce042a01dc001025a007c0e180219f024dec7b9400b800600840598093007e041c005803b0a6e14f424b843b086a1bbc06b82070c4224ea01dc0ab004200ec02f8001012604b400f8021029a1b34099405f8386024a01dc001012600fc09681c303ed002e000809301660084a448107010600ec01f86ef00de035c08786cd01561c1c222802500f6002c4958a0d0666550405c823b0ada03bc8d480c300be052410740ef8d9a0b2c13c88811ea902e604194890076129ca9184a880171f3c0058333251e0d7405c406f800201bc0838083012602cc0109489007600fc377802500f604f406b83e50e0e03bc08786cd141a03349b785630c9a0ccc12781530806123c0f541538002009403d8333049e0c1c2018143091e0d7a0a1c2d702a5043e0e18f6c80df041c04980b30042522401d803f0dde04f406b806f0e0e03be3e7849b028101be000810f02ba041c0418025012602cc0109489007601bc09e807b028603bc12792751b4903be00080ef0aea4d3c247823b279d050e000809301660084a448107010600ec01f86ef01ae009403780cd027a1c1c03d812d003e027c0b481430d2a123c11d833302060d5c0078579047a46a46278cdd0d9a0b2c65e4169800204b400f825d069a0d6c1a981e905aa22d466e823c821f000404980b3004252240838083007600fc37780d7004a01bc09e870700f629a45b78333021e050c63d835300be38840f4414380024d3c1199396821f123c94640d783863e0a037c19912ba155c536402180060004037915b007e1bbc08382e90842081ca0480b3012604b400f80d70886050c09e849703d2440c11e8b690041035e00080b322b65024210803f013e0f943778111012604b400f86130c66031c0ac9103047a052c2cb809701160c440b482d105ae035a037c0010166456ca048421007e027c1f286ef00de0444049807b025a007ca39937f0c26031c0ac814b012e1654ad1808b062208f4087934f0ada05a666e91b8821f0b5416c833e816702cc2108c73021d059e1f2934e821f000405984212812132c01d8093007e041c03d8cff0dde043c0b38169088604f424b85790aae277c6a885831ab105a600084cb007e02cc377842100de5024088803b012604b43098633018e05640a580970b2a022c188816904c6458c00791a905a20cfc850825721d905a68dc801e82cf0004059803f09961bbc0498cff084201bca048111007651cc9bf8613018e05740ac814b012e1654045831102ce098c16b85bb107a464c107830882cf00049bf842128e65024096801f22c6003c8d482d1067e42840b1d0e9244a43c20acc001017e030c00782cb22c5043ea0483e4816700040b1810f06a21a8c0ac849b091e041c265810b007604f418f8525012600fc03d812d003e33fc3778a0d019a4a3444f810302ba003c05f81490512252c0fb90ed264a02ca087c00102b2043c21d807b020e132c085803b027a15e40b1831f0126009404181510d96059c127934f12e2161a0b3c0010126132c01d810b020e056409e8151021e10ec2ab807b0af21c1c01f83e5269e0b6438c410f800201ec08381590996042c01d813d0af21c1c0b18093010600fc0878151045e0d4c2c5410f800201ec2bc831f099600941f2824f19fe1bbc08741638002132c085803f0106041c03d91f9004a0ccc32086e50d2a193434c81590076024c09e81630ac6054441986210d9610d451c8d610afe355a0b1c001007e024c265803b02160564041807b004a041c19991f906d61904372813d08761a5432686410d32158c9a78a1302a10566265810b0156024c0a886cb02af0004096801f038604ca0a9c00100f60b44a8f87a723510546000812d003e070c0a6cf7b26f63e3a099c1ab1eb5043e5959617154502ae31980aa8217000401d8025010600fc083807b0c76150c087810b02a1043e320864b0dda056201dc001035e023c3f0853714e2030c35f829d007657aa055c00108861034083807b053a183405580c30aee06bcab04093800200fc083807b0126054c0878633053a004c4f380c3081a042c0d7814c821f00040018107007e024c0a9812d003e055c20e80bb2402014c25e87e9031255bc10385950c26056c0878055227e44e4295813282b73e348a0931d20b1055e01f80932201054e29e9100821f043c8978f76821f043c705844f0ff61bcc3c287ef23da3e12087c87f1f15024e2658093013a043c01d8153021700042a1863b088610340128083007e041c03d829d274646f4085403b8002)) (q (ReplayFast.packedGroup 6 0x43e00282588217001412f406180c20002084c00504b5041e00290b481ff001485940ef800a42da016c0030059030e0618000817f02fc00040e5a352000206bc1af000103460da8000819f00147b240c7800a3d3a05cc0051ed102ce0028f1a815f001435540ab800a18f2051c0012a5215e403491a880e7000400280728143316c63884ff18bd025e00281dc812b0014439409380020ecc99e87610782030a03dc001000a085c94981e3108901ce10a899f108900e60008005062d00d600080970aa2112a018c00100d21c6a013c5291ed900860028a3a802700148738f7b2282272c823400b8006000448081c10185002600085a70145001e14280058006000403d800b004e14f420e80130af204b49008009131e001c002801f004200d4018913f21360584b0d8038806b0004005812d003e425c08f956b007100c6005803121160be484e4031800204b400f80390f061fe470590f8804f001c0028035004e070c00485430062441a01dcb33229500c6002809d0016065453585292201009e00380350012009c018803b000204b400f800526c649cc70990f88077454404a913880630004096801f000a00c4050878923260274005803b02a214b4b11816e806b218400240078012107c8c5948518e614f424b8003000213a431c918b0a4a107c4c78035025a007c0028031000e03fc00084e90c72001c000812d003e0014018809d00162e1c0f7882522fd001e0f790f5000204b400f80050062002c9958787027e01cc003929720d500d60008005001604b400f910b006a44ec84491310962186c48489ae806b0004002812d003e00d48a381ef011712ec9954035800204b400f8005006203fa004c2af0562001400487c10a6e00d448984b70386398c04a8e48806b000401a8005001604b400f87c1290e4bcc17b807b0666024c0e1908b2b1e44cc9ee886524e6491486284550aa6022c8214093a90e1f0400080050016070cac78009025a007c018931d01422194939878708aa04fc8d28237012a154c82b80f9121500d60008009000a002c096801f0f8214dc31d92f305ee01ec199809300aa070c98e80ab2136415c0b0925510ca49cc86a84550aa600d407c40ab8002000c096801f000a025420e84b72a8a065c3fd92f4812b0004096801f000a070c018800b2b1e55a2049c02121f100e69ec8004806b000417b824e8043070c002400980020a742748005013a04b4319807b0072035a002c001000a008427480091eb1009e31980928013000401091ad001e526400440218042009c7ab87c10002009c010800500f604b400f8dab1f1636b47c292f305ee3ddc1998055006e382c3fd87ef006a3c9491483ef07da3d2c2a984550117093c07c4035800204b400f800500163ce49228f7f240200d2013c02702220084002800b220e01dc001802708424804aeb80c7011614cc9fd84b72a6211f40cb402780060004a0481110842002c31c918b00662e6c961827d01560252010c0030002002c27e802108420444a0480270c72462c0198b9b258609f404ac00f03262f0c1fd80bf2402444c0c1402780425024002802713ce184c063815902ba066c04a90ef221a00040888005025a007ca0482af02da032494a87ab0f3a1ff41758e0b21890256000800b025a007c84d90630b22422a013c001004250240888005001604b400f82af0a4a009c063815902ba066c29e8009001e46a414680e5095a237c06880ce804f00040108027017e003caeb8008804f0004010937f281213f403d800b025a125c02f8579016500867a98f5b000a008420f8f58804331cc000807b0af23d74001857109fa001438586f30c36263c6b186391eb1001600085ad00f604b40028027004203bc0008021015e1b1c0138025012a00142d6807b025a007c9b083e50af255bc08492f305ee14dc221891b06660f640a686210d9635347b985711f0100860008005004e00e4096956f003e00840008027025a00e405780050b5a1b440fb40af804e001405c8157007300048d68067053a0cdc012807b012600e417b82f3081a093c05740b98002009c00285ad00f604b405c80ef853a035e144949a81730004002812d0266007a04ac001004e13f40498005001604b400f80951e664dec79d4095800212d404a8027025a001427e8093003e3d6c2cb842f02d5024e000807b00160a748d680c300ce183a013c001000a04b400f8633004e02e47ad8597012653fa05cc0010c6618ec002812d029a007a013c001000a009c3198f87025a007c9bd8f7481270004005812d003e024c79982491e75024e929951b1ef1009e013863b0c6616b401ac0030a66107425b81a2804f00043198005025a007c0108001000a00d4365802705ee4bcc319807f0c26002c096801f012636547998f3b244a382c2b885971e561fec8fd824f09ce0a340a1941b29e5024e22c801e806b0004319863b001604b400f8f3d1f1e3e0c9c88f7a804f0004319863b000a002c096801f15ca024c01a80271e7a3e3c04a84b525cd009e0008429000a002c096801f04923cec0138f8081270004319800b025a007c79b8f871efa025425892e71ee900d67998f731ef205942cb842f23fe2064b118f7a800b001400194090126056406386330c76044421085ad001600d416b90a11786064c04580b9041d00d6000800302b2) (q (ReplayFast.packedGroup 6 0x13698e804d083a00dca438053047e184c0ac8595008200240b6892501e2058a026c1a30176033a002d2cf025e000409680530342521c309841d096e05d42ca8037008206448ce85570fea1fcc41c879f0b6e04340f9400182220004967931d00aa05fc93892bf0ef202e43d487ef251208e43f58158800310a402a84fd24e21de43bb87a90ff24a241fb80052ade015493887790f524a2421080d50a7a000402680bb257e0592026c06d021210841ce862b03a20f942958b131532155c04b40058842015496780d502d200140db804d032d01de04780768083071c020405d8c562c1a026c62b048100f60f08242806b04ac220400980da47048dd804d000246c4a128233007a00d41ce81530012087403c81d903a201741c3823b041d01e601a8009043a47041ce8153018201b48dd804d000246c401e94250466051c0368203035624da02ec035001210ec1ce8153015d00268e08035073a054c060806d2376013400091b1007a509411989e726fe14dc24b8009001607a42bb81d10cc2040457b8203041a0e9201ac06d238246ec0268001284a00d403c80ab0496279c9bf801b00d2123424c84970806040c085820d071500d603691c12376013400091b1007a509411980d504c6079c2a189e7006a06bc106807b00ba1c2c1238a9915462a4454b8a8f099e19b4356837f10da0c1203dc543087e0354248805d0e16091c54782ff154100d62a189e70c2610fc02680a300da47048dd8001236200f4a12823304c658b401280d3014e03ec248846d00f6024c10b8a410ec200d42ca820f01f9034e01c80e50486072c104832f063601ec07681e4814f150c21f89e7007201b48e091bb009a00048d8803d284a08cc131962d004a006c02880690806042c053807b01e6041419980930e82121c02e870b02ae0f2c1bc8af915f62bac0d28aec80bb184c0c981b5031900f60d691c90dde2934376839d0d0601ec018810b00ba090a000d1c104c658b48dd80012ade184c01e84e5038a05d42ca813b01a602ac3a5814f032746e40c6414f814655bc30988a9079603f68dc961e81a705d409d81ad073a17e437382110cee22a201ec001017608cc29e956f238200f41ce821d02a6034c08d81d1070e048407e411b8422083ca6d89f081a708448798afb15f21c44122403d8002522405d8233009a55bc29e84cb238246ec01280ab00721c2c08d814f09fa08fc25b92b3122600f44d5847d01a6146c35d87470b56152c0de805100d206fc19a819302ae07620c9c20f29b60de4154852f1062217453286c4823746ec000956f015602ec11994890242046c24895310496014407e820f02af51d4b0f402f805e233a0a7c0ab0496024c03480e68277152c49c411b83de0d5c0ab40a7809a07bc0a981f5073a01ea000d1c12c5a064c04180a700da000408d813b0242536c0a781ef03e9053e0d9800b015e053c21d838a829f0e1c0e88147848e019209dc06d0106046c8e080dd027607ec52080310356053a09dd1bb0202013403d839d028d046e02691bb035a472437786ed0a860e7435086470d0611ec03d84a3006206a2000d1c12c5a064c06e8083014e01348dd806d03fe0834342853102360404000813b04360d744e1814f829e06ce2a1839d03661d820a7c00b126d04064f3937f0a86125c00581530dde24d2000c0dd0002158c49c8679028e150c251400181ba19342a5898502ea051c0a5814f0a860e740ee80c3020210fc116820f000243b20d9c2050d76131c0ba40018a8600943b086a5090e000410080690365051e0058153042202bc21d824515f6083c4418af881fb083c0ec40658422054c5494005800a03f202dc00500c9008e002805a80030004002802281cf00140738000800700140008003028d092e002825500010816102800084930aac0004245800a0942121c005108a0002120c323000108fe2858000847b000c1f44079800a01e211cc005073108d6001830c8467000c5e1423180062eda117c005101508b6002950a8443000c00288b0843f000c4c7421d87ba000210dc0050f85046e001811a842f00144bb42158cde0002108c0050cf903c600280f081eb001407a420b800a1802104c0051359081e0028ae083fb00145404015800600520fdc00511fd07de001860483eb001450541f1902a00020f7c3b3000107b6001857a83d7000c2f641e58006161205bc005016d0786277800083bb58bc00041d9800a436a0e8c00521cd045608a80008397577400041c7800613520e1d40300010706a458000837f4aa400041bd800654aa0dcc2a1000106de0029516836b0014a6e41b390220002091c123000106c60018460835f001451741ad8006111a060c0c1000106ae002876e835300148e141a7800a449a0d1c00520f501a6034800080cf019c00041a1800a41da0cec0051ecd065e002911e8323001488c418d800a438a0c5c0052245061e002911c830b00147194183800a44820bfc0051ec505f6002903082eb000c1f340e9800603a20b8c005206d05be00282a482db001483e416b800a419a0b4c00520f10596002907e82c7001482e4159800a3cba05ec0bd0001055e00283da82a700141f04151800a0f8a0a6c005050d0526002828282870014872413d800a407a099c005213d04be0029114825b001488b411f800a40ba088c00521b9) (ReplayFast.packedGroup 6 0x43e4065801880ff006406294791ef5015e00c807f2362028406294791ed60f2c02b40a18002006203fc0190002006493a807f010b04a4066407f8032019c038c0c51e3d019e01f80190232017e12383e50245013e00c803f019a0602020c0fd088100fe29e804f0846043431a80410d2e1a54195831f00be00fc027862b02a21cc4727808f1cd1010e9b18787027e04a4063404188460434000842300be00fc033804f0c5601040218635043e12f4876815321e608444ca80e32109019e02f803f084604340278613000209ac1e580de8087108c027807f008605d202fc0bb0846034c0278635236201fc070853d021a000431a80330c56054c125800f22c6174c08d403f884600fc29e810c80b3513402f801f011a0124167403f806e0004027862b0c26108c31a803f00823de47bd821f1eea14ac190403f809e18d4315807f015e029c7c78db10efa0f4c3db80591e4e00fc79d80411f0e3dc4295943e80b304a4027862b1b6218d47c7807f084614f402080431f0e1fa40768f3a80a3091c07b404f884651ea00dc22500d9004e034806126b2267c1a6806c8007039405f80452706458c001808503c2052c10a4005883a00f4339843f088600bc0028125022a04342448493006e4c7c00d84bd042a014403887790efa1e143db801280371074221803d09e205d427985fd01464d44072814d26b1004e0008023277a3d5c100819b03be03247c64005883a19cc221802f007a001402780a10036115400981530e61006e050841d000a19cc01e801b0946019c02c818f08ed019e18e847b0c8e113403340a1807a013c20e8443087e0014339802f0c261244243801b11f60c7418c931f00ce12f401181bb0186080414680dd1ead019e27881ad0dcd013e20e810c805f002c2fd823e802700dc1f687f70f1a1e040538012803b07bc0a8401b883a110c33980c1007a009408681050162006c0e580e5017e04b40a8820b037e128c491888f0cf2007403d802e803b056c885807b0141006e20e810d0162041433980c1004a003c00e806703720ccc06180d10036128c11d9587111d006e23d844d0605001620e84430ce6030401e801b009e04ac235936f029a223c251812d00ce267c2988005046211ea096c025039637dc05f412b883a10fc221801b009e02c407e404f809e0c1c4b2401b883a006c02980e50bfa08fa03cc1ef00f1049e058835306b61cc204bc3e5010e025c54d411f858223a4146805101c9036606c81e0816300c4036403d88420094058811f00120184083811101fa044c05f81cb01820e749bf9407066206ec0a5803c8247021c1eb40a18aae028208fc0230292458c0228001048e021c54540b1884202c4b16814882331084004408981fa0222011c02304c6458c8e0804500024f04011826322c6011400091c108a242a208bc0c51ea5044e030810701fa012408080be8223018408380fd0092090c1128088821b03f421f40ab84520d6c0364085863a046408981eb010a07e4110403d82ea00f42fe80aa821751e442a410986360c640b7410780c2039202bc07b233a4e6c02b41018112119400f406d80da042a043c06d0211007e043801e8113022400f4085810a007a046c08d003d03f61fe801e81f304d400f40f58272007a022c045003d011e023801e8093012400f406180c2007a01ac035088503c62eb8bb4816b02d40004043881a010a076c15f03b503ae075800081c3071c51340df9402000206ec89d00010336a34800080a70334029404d809a087a069c0dd0465032e9258000819351d400040c7947a0002062d1eb000102be03d92bc81534bf400040a780f645fa051c5c70275024e39c8b74811f105c000408780c2021a044c06101110216030808480f7091c000407986a6054203ac1fd045e05cc0be406382a60502002c54b0ac50006002842100120002029c01b01960852000c11100aa00040a192290265013611e8248801b143c28a81b101850006002842100020034026800905b90136688853701c1001600280c6801b001400091b1018d0006000813c800b000409e800d00a60034265800100aa018c0b5816127b2201c43292730f061e1c33887f9027e46949df8005024e0132031c189001b0444031811100aa0004006807900ea4d8c43292730f061e1c3388e130b021fe409f83f92ae64efa006c11126561e1c09f91a502f6107c006811703a1018e03180a9032d018e062932b0f0e04fc9df8127234a08dc0bd92730aa6219422a8789232646d43c187f900aa201c158939d0b0247f40318097031606141fc81a7095e03e409184730372383c0e8407986ca223413185530cca00dc95e818280eb05e40ec400da6c61e1c09f93bf0f12464c00684af024e018e9b187830ff249cc43280550aaa1604709898907f1014e000811f031206840b093d90f0e1e248da87b7233a0644020812d03b2067c424806303a1013623a845e800b45a4338842924a605141fa85470d621a4a000d2cf0002001402680d5030e4c7403b817e809b0004002804d0192107402a8129263a057c02980750082067400481071422076203ac001000a015402680c902524c740af8053083a08fc2ca94870c26057c01b8557124a0fbc3fa87f310721e7c2db898d07220762029c41d006e033c00480f501fe01d406f82fb0ef200cc3f7919d0315)))) (q (q (ReplayFast.packedGroup 6 0xbc00b8001001e00e401980851efd00e600294790216010c8254035842200bc00b8001259e01ec019808b28f2410a019c017042200bc00780711e4900be20f80ac801f005c00083cb001d00ae877805f0001005e030802b002e000c01e4017842200bc20f8016805f002c017802b0422150c07e8445006200cc24584950e961d0404a8007156a2acc55f8ab1034a2af2019c10701fa084403081cb017e00ac2a1844500b2020c012802f006203d44c082cf02cd00c607e8445020e019c167835b014a12a2017c211005b0014012854301fa044c320864f08e2036a015c211000a002c03081c100fa03f404c813102210086002800b1f063ca496c910a803b01840e0803880334ef43c3813f0f161f1403d861d023d005e31a8040802b01b419381f080270c9c18c806c8023008c065400f806600f2005c00b04c60044011841f00ba003c030810703960824009806709360432009c00f002a041a007c0010e16002c011841f001a0044007807900ae0142007c0010e16002c011841f001a00440078141009e125c043824715d22a8c3898aa4801f005c009800f01ca0056008800b04c61c2c011841f00ba0034084801d0281004e00a80110016098c011805d00e600c40094017802a002c131870b007e08ec10940158016098c008870b0046107c02e8561001a006400a800f01ca090c08480210e16223c00b40198e16002c011841f001a0044131805d00621a9c121806101620d4c0a040158022002c131802300ba107c385801504861e9c11d80190696007200cc70b001a005e0088140802b002c011841f0abe1584034832f03c600b400b85610e160c6c44781dd065e107c0068011004a008450a81e9097e17040ba40118016098c0158023003201a419780c1006200540f1801100e5005638580190636248c010800b0046107c006802b009200042c5873108760a5a008c41f035a0094008940d0102005200cc0050016008c20f81ad0e160034131802b0026235c0178019009900be002800b0046107c0d6870b04c600ac00988d701460034012940d01e200bc0f680e703de0132009c6650026090a017c41f004a199431580d90b4208d2015c0050016011405b804b00c202fc0cd802b005e05ec0e49362805f0014015800b008a02dc296804b00461b1c38580fd00ee45bc0178f5a8057001400580450046012c05b86c7006a00ac07e916e806b14b4005802302f6014c03080bf0336107c07e801f22de501c01a80fe80a7156c26e801f0279012e002800b008a02dc296800107a61c2c0a9870b0016008c20f800d15de26e40264045800a002c011841f035a098c38591630066003c0a9895701ca493c1bd403980c2072c05f80fd020e107ca038059088100d6256811d02e22454077402f80c202fc0cd801f07a6287c01781771e462b7c2a4809a805f018405f819b003e04747a48f230ab61372015c0050d8e000405c817f00c2007c29680bf00ea02cc0cd811d243e033c02d8158801700ac385802f083e003401c800b0ba60132005c0390e1600bc20f800d001600d421d804e80731c2c0a9402f807a0222005c04500561c2c017842126fe501c8df800b01e603ec025916f0b8a08ec0ba8039094a113423d404b807a00ba005c005005e108421f870b280e002c022805300564dfc1be81530096050424d848f020500be385802f00ae011400f8297000100be015870b00fe018c03f870b005e02260a6802a80ff0014015870b112e054c1be858a803f03f400f4077803a01e41aa808c80cf03f4046405786ae0072026c2e708850116002802b0e16054c022806706fa1bbc29b841f00ae0b9a022c0050e160114026842100ee002a026c005008a1c2c0a9802b12ba066402680638016107c0a6404d8a6e2512022c0050e16054c022895d03320132022c70b02a6018c090803f007a0114000842100660f3406982470431018e3858062808b01140444067800a0df411386ee80af510c46a80c2809f013c57d8af90e222bba027c04f166e1cac58d404f8e261c7c58c404d94ee299c3898a74803f03e4023801e807f00c4012869506b602c4089810e805700ac55f803f155a1c7438f8ab9156a10ec557403f80562afc385801d06ae2abc55d87150e2e2ae421d8ab480571c2c015800d801a002a015c02b157210dc557402b800a107c0158aad0e5e1ca455d8093157900ae0158abb155e1cb421a8ab4801b013400686ff088607dc3018517018500be20f804d001a344200cc31f06560542002c019000200bc027803f004600641c28004805f189c0274005807e00f400c8023000a00bc0648ae5015100be01f803d1ea5001601f803d2ade0064050803f004614f420e804f0e1600bc0028127000e53b2027c019000201fc027809d00ce0342027c07f009e00fc02b809710d2034204bc04f0032000406680c528f204a478f407f8032000402b807f007e006408c80671646025a027c04f00ad01fe03f80ba809f00fc29e815d08d613d436381892362006400080dd009e01ec06285570c46073c4b594be81bb00fc0c48180817700fc7c6817302c241640c4909c80af015c01f80bb01ba034401e8f8c81bb006401b93630f0e04fc0538019007e010c82140d1807e19cc064803d1eed032601f8019006e02bc01e8f8a8177015c01f91b11eb200fc00c800113ee) (ReplayFast.packedGroup 5 0x8c162861d227e43bc0058009000201ec00a8f8d1eee00dc4468055014e153c2be877f0eee1f143fc82bf07ee0fe414686dc802b01ec49490f88027037c004c0090421003e0058f5c8013003c00f80130c2618d400083cb002a0a3400b8009114e03147b54017801e007c009863500020f2c8774015801e007c009862f0c6a000400a80cd002d002600f8421001200aa00bc005006e031c01e87790eee1e143fc803b26523e2c0578f76802b00540ea800f003e150c56180b11719005609280130c6a003c00f83c50d4a00541af830700020f2c01540158d4a0d34007801f03aa150c06a80168027150c007801f01aa0f140008013026e1a943b380150572006c019834d004e075466a80451991009e5a780451695006e007801f0002005415e8543078a004c3528767026e0f2c4f380d50036009c0e98a5d006a010459c4035869a011452940278036003c09b801f01aa00d45ac834d008a2d4a00dc00f003e03540ea8035069a005e58b804515a100560078013026e150c52d81d51629004e002800f003e00041e285432a96279c01280170072006c00a87650156004c036808700d20cb411188a500de13f40138043007e07540e7819517c500fe01f8b5703a62cf2021c48b093a146c205843c807f00140ca402783ce0f1c1e583d101aa0aec15c802703a60754021803f009603a45a4403f8572079c1e383cb07a20354655804d05fa00fc0748b4a809b002c3e488710c3a1be2021cba901d22d42013c00b19ae32146688cab0bd61f346644015801e00e400d8017003e00041e5854313ce035439c80150086013415d82b9004e3354642804519563322013c027001d013600780d5003e010c1e589e7009a009e0ea83b902ba009a026cd4519a601141598ce5195632c2021c0431956012c02681d319a60acc658404d974a0acc5cb404b85760ae45c581d31909010e02182b9007e011466a81d3174d010e021804519ca074c5d8404580160bfc0f38086802b0f1400780390036007c2a1954b004a0052021cbf303a6351201fccc903a62e7200dc01b003d00e600b800f003e00041e285432a96009401c876500660efc01a81d303aa00fc02280bd00860242022c1cd078a29e2021c0e904564a3a020d24f004d00fe1e284de804f009c00f4033801e007c00083cb0a86279c1e2803303a607340ea892d02aa0ee4013c005032a070c87680eb004d00e6007801f0002150c1e28038802f003c00f8001002e006c1e285430ece00e601a81d527e21274048403595320af458a403380660af415c8c2a8067334c15a8c62802f041c05883c5020e1ffc000400f8422150c01a80050422)) (q (ReplayFast.packedGroup 4 0xc0104009800e00f400740078002006c00380530072492401a40078002027407e8077000e45bc00e801100a1001e00380230011004600080fd003600a40088d0d002d006e000801e80230004014804104ce00ac092808d046e006c0208011277900a60008029007500ae0208267004e4ef40bd897d0065009e0cd801480370a340094019801a072a00ac00d017d004e0008106801b0184000c001001a51e400685ad007a045c0064011a342009a006c057006e004420f802f001a01ec009801b00aa02bc44480150aa618ac0274013802200bc20f800d0002016c026876b002600642a986130056013e29185a1009e4e2202dc07b011e02d4045803a809b0044017804c80af00448dd8001048e021c032802f8a8600ba012c0250201014e0128112800b0014035400b8016001404c40518016442a014c0050051013e0028644809b002c103404b804a2602022c02508c9010e002809e8083002c0e8400980122ab201fc00919ed00ee0058005229d00e6002800b1cad00d60058de8806700240eb402b8016450a013c009057d006e0058f7a802f002c80e401580163e3a008c015013a004200ac03d033a3ddc03d888d0046002c00480371f1a015403d80a7015e1dfc3bb8f8b0f8a1fe44514011800a002403d8001002244cc9be878b0f8a) (q (ReplayFast.packedGroup 3 0x240054003800e000c0214005a6fa0012005c00b001e3292008c17b0009000601380010065003600180070291000609280008017000c00383e48003000c000800b001a00c2001c01b000200b4001400f800203f2006c5430005002e00580d70029002e00c800100260054003800301fa007c9f8802d00160162004c007004500160068001000e00140e080090092011c00540098002001407e80030026000400a853b004a243c4894005800a001c01e40058002007c0008015002600640018007000a150c07e802d27e200c41f29361022a03d4022803f00961b62003c02f00070004006800701fa007c004841f280e) (ReplayFast.packedGroup 0 0x1c0018005002225f40004007801a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32606 : (runProg 6 (evenMask 217) (s32606,get4 s32606 0) p32606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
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
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [4] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 20] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 20] [58] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 20] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 20] [24] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6405 := (m.poolC false [20, 29] [24] 0 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6445 := (m.poolC false [20, 63] [24] 0 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h21 h34 h36 h38 h52 h72 h80 h85 h94 h98 h99 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s32606 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3651,(R Z7177 u94 94),(R u1 Z3 1)⟩,⟨Z918,Z4634,Z918,Z918⟩,⟨(R u37 Z1880 37),Z5215,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2839,Z6390,Z2839,Z2839⟩⟩,⟨⟨Z181,(R (R Z3976 u8 8) u72 72),(R Z7347 u94 94),Z181⟩,⟨(R (R Z1142 u85 85) u94 94),(R (R Z4776 u8 8) u72 72),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨(R u108 Z2254 108),Z5417,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2978 121),Z6729,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z508,Z4174,(R (R Z7620 u21 21) u85 85),Z508⟩,⟨Z1330,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1330,Z1330⟩,⟨Z2389,Z5732,Z2389,Z2389⟩,⟨Z3258,Z6871,Z3258,Z3258⟩⟩,⟨⟨Z689,Z4466,Z689,Z689⟩,⟨Z1508,Z5082,Z1508,Z1508⟩,⟨(R u52 Z2651 52),Z6007,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3359,Z7025,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3747,(R (R (R Z7216 u21 21) u85 85) u94 94),(R u65 Z28 65)⟩,⟨(R u27 Z954 27),Z4672,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u104 (R u101 Z1935 101) 104),Z5323,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u52 Z2870 52),(R (R Z6445 u21 21) u85 85),(R u52 Z2870 52),(R u52 Z2870 52)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R (R Z4010 u8 8) u36 36) u72 72),(R (R (R Z7490 u21 21) u85 85) u94 94),(R (R Z269 u8 8) u38 38)⟩,⟨Z1194,(R (R Z4796 u8 8) u72 72),Z1194,Z1194⟩,⟨(R u108 Z2271 108),Z5462,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3090 108),Z6752,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u91 Z558 91),Z4254,Z7676,(R u91 Z558 91)⟩,⟨(R u91 Z1383 91),(R (R Z4891 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2433 u103 103),(R Z5775 u36 36),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3275,Z6911,Z3275,Z3275⟩⟩,⟨⟨(R u16 Z729 16),Z4522,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1559 27),(R Z5105 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u101 Z2729 101),(R Z6066 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3432,Z7050,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3817,(R Z7260 u99 99),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u52 Z1004 52),Z4718,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨(R u104 (R (R Z2060 u72 72) u103 103) 104),Z5367,(R u104 (R (R Z2060 u72 72) u103 103) 104),(R u104 (R (R Z2060 u72 72) u103 103) 104)⟩,⟨(R u121 Z2930 121),(R Z6578 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4046 u8 8) u72 72),(R Z7533 u99 99),(R (R Z349 u72 72) u103 103)⟩,⟨(R Z1224 u8 8),(R (R Z4815 u8 8) u72 72),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2316 101),Z5500,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z3149 121),Z6777,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z639,Z4310,(R Z7795 u99 99),Z639⟩,⟨(R u27 Z1400 27),Z4946,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u104 Z2475 104),Z5843,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨Z3295,Z6947,Z3295,Z3295⟩⟩,⟨⟨Z776,(R Z4558 u36 36),Z776,Z776⟩,⟨(R u91 Z1598 91),Z5144,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2780,Z6124,Z2780,Z2780⟩,⟨Z3546,(R (R Z7095 u21 21) u85 85),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3864,Z7315,(R u65 Z115 65)⟩,⟨(R Z1041 u116 116),(R (R Z4751 u8 8) u72 72),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z2140 u44 44),Z5398,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨Z2946,Z6702,Z2946,Z2946⟩⟩,⟨⟨Z481,Z4114,(R (R Z7573 u21 21) u85 85),Z481⟩,⟨(R Z1251 u72 72),(R (R Z4844 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2359,(R Z5611 u36 36),Z2359,Z2359⟩,⟨Z3198,(R (R Z6815 u21 21) u85 85),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z673 16),Z4406,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1447,Z5060,Z1447,Z1447⟩,⟨Z2585,Z5864,Z2585,Z2585⟩,⟨Z3313,(R Z6973 u99 99),Z3313,Z3313⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4590,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5172,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2804,Z6214,Z2804,Z2804⟩,⟨Z3604,(R Z7140 u99 99),Z3604,Z3604⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3666,Z7185,(R u1 Z10 1)⟩,⟨Z924,Z4646,Z924,Z924⟩,⟨(R u101 Z1890 101),(R Z5258 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R Z2853 u103 103),(R (R Z6402 u21 21) u85 85),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R Z190 u72 72),(R (R Z3984 u8 8) u72 72),(R Z7365 u99 99),(R Z190 u72 72)⟩,⟨(R (R Z1146 u85 85) u94 94),(R (R Z4783 u8 8) u72 72),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R u108 Z2258 108),Z5426,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u121 Z2982 121),Z6734,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4206,(R (R Z7625 u21 21) u85 85),(R u27 Z518 27)⟩,⟨Z1353,(R (R (R Z4867 u8 8) u36 36) u72 72),Z1353,Z1353⟩,⟨Z2401,Z5737,Z2401,Z2401⟩,⟨Z3263,Z6876,Z3263,Z3263⟩⟩,⟨⟨Z704,(R Z4476 u36 36),Z704,Z704⟩,⟨Z1512,Z5086,Z1512,Z1512⟩,⟨(R u52 Z2658 52),Z6018,(R u52 Z2658 52),(R u52 Z2658 52)⟩,⟨Z3376,Z7030,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R (R Z7224 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R u91 Z971 91),Z4680,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),(R Z5330 u36 36),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2887,(R Z6458 u99 99),Z2887,Z2887⟩⟩,⟨⟨Z293,(R (R Z4020 u8 8) u72 72),(R (R Z7498 u21 21) u85 85),Z293⟩,⟨(R Z1198 u85 85),(R (R Z4800 u8 8) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2275 108),(R Z5470 u36 36),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3105,Z6759,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z576 16),Z4272,(R (R Z7699 u94 94) u99 99),(R u16 Z576 16)⟩,⟨(R u91 Z1388 91),(R (R Z4895 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u16 Z2439 16),(R Z5780 u36 36),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3279,Z6916,Z3279,Z3279⟩⟩,⟨⟨Z761,Z4532,Z761,Z761⟩,⟨(R u27 Z1570 27),Z5114,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u101 Z2740 101),Z6084,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3443,Z7056,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3823,Z7278,(R u65 Z64 65)⟩,⟨Z1016,Z4726,Z1016,Z1016⟩,⟨(R u121 Z2093 121),Z5372,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R Z6592 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z411 1),Z4062,Z7552,(R u1 Z411 1)⟩,⟨Z1229,(R (R Z4823 u8 8) u72 72),Z1229,Z1229⟩,⟨Z2325,Z5514,Z2325,Z2325⟩,⟨Z3161,(R Z6795 u94 94),Z3161,Z3161⟩⟩,⟨⟨Z647,Z4342,Z7836,Z647⟩,⟨(R u27 Z1404 27),Z4952,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u121 Z2516 121),Z5849,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3300,Z6954,Z3300,Z3300⟩⟩,⟨⟨(R u16 Z783 16),(R Z4566 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1616 16),(R Z5151 u36 36),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨Z2786,Z6158,Z2786,Z2786⟩,⟨Z3563,(R (R Z7102 u21 21) u85 85),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3874,(R (R (R Z7321 u21 21) u85 85) u94 94),(R u65 Z126 65)⟩,⟨Z1108,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1108,Z1108⟩,⟨(R u108 Z2155 108),Z5402,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2950 57),Z6712,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z486,Z4122,(R (R (R (R Z7579 u21 21) u85 85) u94 94) u99 99),Z486⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2369,Z5641,Z2369,Z2369⟩,⟨(R Z3207 u94 94),Z6823,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z677,Z4434,Z677,Z677⟩,⟨(R Z1473 u21 21),Z5067,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R (R Z2591 u98 98) u116 116),Z5871,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3321,Z6980,Z3321,Z3321⟩⟩,⟨⟨Z894,Z4602,Z894,Z894⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5178,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2810,Z6232,Z2810,Z2810⟩,⟨Z3619,Z7160,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3713,(R Z7204 u94 94),(R u65 Z20 65)⟩,⟨Z930,Z4656,Z930,Z930⟩,⟨(R u101 Z1898 101),Z5297,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2858 u103 103),(R (R (R Z6414 u21 21) u85 85) u99 99),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z3992 u8 8) u72 72),Z7383,(R u37 (R u1 Z201 1) 37)⟩,⟨Z1158,(R (R Z4787 u8 8) u72 72),Z1158,Z1158⟩,⟨(R u108 Z2263 108),Z5441,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6739 u99 99),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4222,(R (R Z7632 u21 21) u85 85),(R u91 Z541 91)⟩,⟨(R Z1358 u94 94),(R (R Z4882 u8 8) u72 72),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2412,Z5749,Z2412,Z2412⟩,⟨Z3267,Z6883,Z3267,Z3267⟩⟩,⟨⟨(R Z719 u80 80),Z4494,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1518,Z5095,Z1518,Z1518⟩,⟨(R u52 (R Z2670 u36 36) 52),Z6034,(R u52 (R Z2670 u36 36) 52),(R u52 (R Z2670 u36 36) 52)⟩,⟨Z3384,Z7037,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,Z7232,(R u1 Z36 1)⟩,⟨(R u91 Z980 91),Z4688,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1973 37),Z5337,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2894,Z6482,Z2894,Z2894⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4028 u8 8) u72 72),Z7506,(R Z297 u72 72)⟩,⟨Z1202,(R (R Z4804 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u37 Z2285 37),Z5490,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z3123 57),Z6765,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4288,(R Z7782 u99 99),(R u108 Z600 108)⟩,⟨(R u91 Z1392 91),(R (R Z4900 u8 8) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2462 108),(R Z5786 u36 36),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3283,(R Z6921 u94 94),Z3283,Z3283⟩⟩,⟨⟨Z766,Z4542,Z766,Z766⟩,⟨(R u91 Z1584 91),Z5123,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2760,Z6096,Z2760,Z2760⟩,⟨Z3449,Z7065,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z88,Z3835,Z7284,Z88⟩,⟨Z1027,(R (R Z4735 u8 8) u72 72),Z1027,Z1027⟩,⟨(R u121 Z2109 121),(R Z5377 u36 36),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2938 121),Z6654,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4090,Z7558,(R u65 Z450 65)⟩,⟨Z1236,(R (R Z4831 u8 8) u72 72),Z1236,Z1236⟩,⟨Z2342,Z5567,Z2342,Z2342⟩,⟨Z3178,Z6803,Z3178,Z3178⟩⟩,⟨⟨Z656,Z4354,Z7846,Z656⟩,⟨(R u91 Z1424 91),Z4978,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2537,Z5855,Z2537,Z2537⟩,⟨Z3304,(R (R (R Z6960 u21 21) u85 85) u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u16 Z790 16),(R Z4574 u36 36),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1623 16),(R Z5155 u36 36),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2792,(R (R Z6181 u21 21) u85 85),Z2792,Z2792⟩,⟨Z3572,(R Z7109 u99 99),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3881,(R (R Z7329 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨Z1112,(R (R Z4764 u8 8) u72 72),Z1112,Z1112⟩,⟨(R Z2168 u98 98),Z5407,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2954 57),Z6717,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z496,Z4142,(R (R (R Z7586 u21 21) u85 85) u94 94),Z496⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4853 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2376,Z5696,Z2376,Z2376⟩,⟨Z3211,(R Z6833 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z681,Z4446,Z681,Z681⟩,⟨(R (R Z1498 u85 85) u94 94),Z5073,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨(R u52 Z2600 52),Z5974,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3337,(R Z6990 u94 94),Z3337,Z3337⟩⟩,⟨⟨Z905,Z4614,Z905,Z905⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),Z5184,(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2824,Z6270,Z2824,Z2824⟩,⟨Z3635,Z7165,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3742,Z7212,(R u65 Z24 65)⟩,⟨Z934,Z4664,Z934,Z934⟩,⟨(R u101 Z1903 101),Z5318,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2863,(R (R Z6432 u21 21) u85 85),Z2863,Z2863⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4002 u8 8) u72 72),Z7390,(R u101 (R u65 Z233 65) 101)⟩,⟨Z1182,(R (R Z4792 u8 8) u72 72),Z1182,Z1182⟩,⟨(R u108 Z2267 108),Z5452,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6747,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4238,(R Z7657 u99 99),(R u91 Z550 91)⟩,⟨(R u91 Z1379 91),(R (R Z4887 u8 8) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2427,(R Z5758 u36 36),Z2427,Z2427⟩,⟨Z3271,(R (R Z6904 u21 21) u85 85),Z3271,Z3271⟩⟩,⟨⟨(R (R Z723 u80 80) u94 94),Z4506,(R (R Z723 u80 80) u94 94),(R (R Z723 u80 80) u94 94)⟩,⟨Z1525,Z5099,Z1525,Z1525⟩,⟨(R u37 Z2706 37),Z6048,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3390,(R Z7042 u94 94),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3811,(R Z7242 u94 94),(R u1 Z40 1)⟩,⟨(R u52 Z996 52),Z4710,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u104 Z2051 104),Z5352,(R u104 Z2051 104),(R u104 Z2051 104)⟩,⟨(R u104 Z2901 104),(R Z6510 u94 94),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨(R Z323 u8 8),(R (R Z4038 u8 8) u72 72),(R (R Z7513 u94 94) u99 99),(R Z323 u8 8)⟩,⟨Z1210,(R (R Z4809 u8 8) u72 72),Z1210,Z1210⟩,⟨(R u101 Z2307 101),Z5494,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z3138 121),(R Z6770 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4298,(R Z7788 u99 99),(R u108 Z611 108)⟩,⟨(R u27 Z1396 27),Z4905,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2467 108),Z5816,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3291,Z6929,Z3291,Z3291⟩⟩,⟨⟨(R Z772 u80 80),Z4550,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u91 Z1591 91),Z5132,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2776 u38 38),Z6114,(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3493,(R Z7084 u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,Z7291,(R u1 Z100 1)⟩,⟨(R Z1037 u116 116),(R (R Z4745 u8 8) u72 72),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u34 Z2126 34),(R Z5381 u36 36),(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u121 Z2942 121),Z6678,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z472,Z4102,Z7566,Z472⟩,⟨Z1245,(R (R Z4836 u8 8) u72 72),Z1245,Z1245⟩,⟨(R Z2353 u38 38),Z5587,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3187,(R (R (R Z6807 u21 21) u85 85) u94 94),Z3187,Z3187⟩⟩,⟨⟨Z669,Z4394,Z669,Z669⟩,⟨(R u91 Z1428 91),Z5039,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u52 Z2554 52),Z5860,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3308,(R (R Z6968 u21 21) u85 85),Z3308,Z3308⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4582 u36 36),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1650,Z5165,Z1650,Z1650⟩,⟨Z2800,(R Z6192 u94 94),Z2800,Z2800⟩,⟨Z3589,Z7116,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3887,Z7337,(R (R Z167 u8 8) u36 36)⟩,⟨Z1133,(R (R Z4768 u8 8) u72 72),Z1133,Z1133⟩,⟨(R u108 Z2203 108),Z5411,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2974 121),(R Z6722 u99 99),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z501,Z4162,(R (R (R Z7602 u21 21) u85 85) u99 99),Z501⟩,⟨Z1307,(R (R Z4857 u8 8) u72 72),Z1307,Z1307⟩,⟨Z2380,(R Z5713 u36 36),Z2380,Z2380⟩,⟨Z3236,(R Z6851 u99 99),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z685 16),Z4456,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1504,(R Z5078 u36 36),Z1504,Z1504⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z5980 u21 21) u85 85),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3352,(R Z7007 u99 99),Z3352,Z3352⟩⟩,⟨⟨Z910,Z4622,Z910,Z910⟩,⟨(R (R Z1789 u33 33) u36 36),Z5194,(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2833,(R (R Z6350 u21 21) u85 85),Z2833,Z2833⟩,⟨Z3642,Z7172,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3661,(R Z7179 u99 99),(R u1 Z5 1)⟩,⟨Z920,Z4636,Z920,Z920⟩,⟨(R u37 Z1881 37),Z5221,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2841,Z6394,Z2841,Z2841⟩⟩,⟨⟨Z187,(R (R Z3978 u8 8) u72 72),(R Z7350 u94 94),Z187⟩,⟨(R (R Z1143 u85 85) u94 94),(R (R Z4777 u8 8) u72 72),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2255 108),(R Z5421 u36 36),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2979 121),Z6730,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z509,Z4178,(R (R Z7621 u21 21) u85 85),Z509⟩,⟨Z1331,(R (R (R Z4864 u8 8) u36 36) u72 72),Z1331,Z1331⟩,⟨Z2392,Z5733,Z2392,Z2392⟩,⟨Z3259,Z6872,Z3259,Z3259⟩⟩,⟨⟨Z690,Z4468,Z690,Z690⟩,⟨Z1509,Z5083,Z1509,Z1509⟩,⟨(R u52 Z2652 52),Z6009,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3372,Z7026,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3749,(R (R (R Z7218 u21 21) u85 85) u99 99),(R u65 Z29 65)⟩,⟨(R u91 Z964 91),Z4674,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1939 101),Z5324,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u52 Z2872 52),(R (R Z6446 u21 21) u85 85),(R u52 Z2872 52),(R u52 Z2872 52)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R (R (R Z4012 u8 8) u36 36) u72 72),(R (R (R Z7492 u21 21) u85 85) u99 99),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1195 u85 85),(R (R Z4797 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2272 108),Z5463,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u108 Z3094 108),(R Z6753 u94 94),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z560,Z4262,Z7679,Z560⟩,⟨(R u91 Z1384 91),(R (R Z4892 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2434 u103 103),(R Z5776 u36 36),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3276,Z6912,Z3276,Z3276⟩⟩,⟨⟨(R u16 Z733 16),Z4526,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1560 27),Z5109,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u101 Z2732 101),Z6078,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3433,Z7051,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3818,(R Z7262 u99 99),(R u34 (R u1 Z45 1) 34)⟩,⟨(R u52 Z1005 52),Z4720,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u104 (R (R Z2061 u72 72) u103 103) 104),Z5369,(R u104 (R (R Z2061 u72 72) u103 103) 104),(R u104 (R (R Z2061 u72 72) u103 103) 104)⟩,⟨(R u121 Z2931 121),(R Z6579 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4048 u8 8) u72 72),(R Z7534 u99 99),(R (R Z350 u72 72) u103 103)⟩,⟨(R Z1225 u8 8),(R (R Z4819 u8 8) u72 72),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2317 101),Z5506,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z3150 121),Z6778,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z640,Z4318,(R Z7796 u99 99),Z640⟩,⟨(R u27 Z1401 27),Z4947,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 (R u104 Z2478 104) 108),Z5846,(R u108 (R u104 Z2478 104) 108),(R u108 (R u104 Z2478 104) 108)⟩,⟨Z3297,(R Z6948 u94 94),Z3297,Z3297⟩⟩,⟨⟨(R u16 Z778 16),(R Z4560 u36 36),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1603,Z5146,Z1603,Z1603⟩,⟨Z2781,(R Z6134 u99 99),Z2781,Z2781⟩,⟨Z3547,(R (R (R Z7096 u21 21) u85 85) u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3866,Z7317,(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4752 u8 8) u72 72),Z1095,Z1095⟩,⟨(R u108 Z2144 108),Z5399,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2947 57),Z6704,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z482,Z4116,(R (R Z7575 u21 21) u85 85),Z482⟩,⟨(R Z1252 u72 72),(R (R Z4845 u8 8) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2362,Z5632,Z2362,Z2362⟩,⟨Z3201,(R (R Z6816 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z674 16),Z4426,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1457,Z5062,Z1457,Z1457⟩,⟨(R (R Z2588 u98 98) u116 116),Z5865,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3314,Z6976,Z3314,Z3314⟩⟩,⟨⟨(R u65 Z859 65),Z4594,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R Z1657 u80 80),Z5174,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2805,Z6222,Z2805,Z2805⟩,⟨Z3613,(R Z7142 u99 99),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3668,Z7186,(R u1 Z15 1)⟩,⟨Z925,Z4650,Z925,Z925⟩,⟨(R u101 Z1891 101),Z5261,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2855 u103 103),(R (R (R Z6405 u21 21) u85 85) u94 94),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z191,(R (R Z3986 u8 8) u72 72),(R Z7367 u99 99),Z191⟩,⟨(R Z1147 u94 94),(R (R Z4784 u8 8) u72 72),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2259 108),Z5431,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z2998,(R (R Z6735 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨(R u27 Z522 27),Z4210,(R (R Z7626 u21 21) u85 85),(R u27 Z522 27)⟩,⟨(R Z1354 u94 94),(R (R Z4869 u8 8) u72 72),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2404,Z5741,Z2404,Z2404⟩,⟨Z3264,Z6877,Z3264,Z3264⟩⟩,⟨⟨Z706,Z4482,Z706,Z706⟩,⟨Z1513,Z5088,Z1513,Z1513⟩,⟨(R u52 Z2660 52),Z6022,(R u52 Z2660 52),(R u52 Z2660 52)⟩,⟨Z3378,Z7034,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R (R Z7225 u21 21) u85 85),(R u65 Z33 65)⟩,⟨(R u91 Z973 91),Z4682,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1970 37),Z5333,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u104 Z2888 104),(R Z6460 u99 99),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4022 u8 8) u72 72),(R (R Z7499 u21 21) u85 85),(R Z294 u72 72)⟩,⟨Z1199,(R (R Z4801 u8 8) u72 72),Z1199,Z1199⟩,⟨Z2276,Z5481,Z2276,Z2276⟩,⟨(R u57 Z3106 57),Z6761,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4274 u36 36),(R Z7720 u94 94),(R Z589 u44 44)⟩,⟨(R u91 Z1389 91),(R (R Z4896 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u16 Z2445 16),(R Z5781 u36 36),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3280,Z6918,Z3280,Z3280⟩⟩,⟨⟨Z763,Z4534,Z763,Z763⟩,⟨(R u27 Z1571 27),Z5115,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2748 u85 85),Z6090,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3445,(R Z7057 u94 94),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3824,Z7280,(R u65 Z66 65)⟩,⟨Z1018,Z4728,Z1018,Z1018⟩,⟨(R u121 Z2096 121),(R Z5373 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2935 121),(R Z6594 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4078,Z7554,(R u65 Z434 65)⟩,⟨Z1231,(R (R Z4825 u8 8) u72 72),Z1231,Z1231⟩,⟨Z2329,(R Z5545 u36 36),Z2329,Z2329⟩,⟨Z3172,(R Z6797 u99 99),Z3172,Z3172⟩⟩,⟨⟨Z648,Z4346,Z7840,Z648⟩,⟨(R u91 Z1421 91),Z4966,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u121 Z2519 121),Z5851,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3301,Z6956,Z3301,Z3301⟩⟩,⟨⟨(R u16 Z784 16),(R Z4568 u36 36),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1620 16),(R Z5152 u36 36),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2788,Z6160,Z2788,Z2788⟩,⟨Z3564,(R (R Z7104 u21 21) u85 85),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3875,(R (R (R Z7323 u21 21) u85 85) u99 99),(R Z139 u99 99)⟩,⟨Z1109,(R (R Z4761 u8 8) u72 72),Z1109,Z1109⟩,⟨(R u108 Z2156 108),Z5403,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u57 Z2951 57),Z6713,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z488,Z4126,(R (R (R Z7582 u21 21) u85 85) u94 94),Z488⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4850 u8 8) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2370,Z5642,Z2370,Z2370⟩,⟨(R Z3208 u94 94),Z6826,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z678,Z4438,Z678,Z678⟩,⟨(R (R Z1494 u85 85) u94 94),Z5069,(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R Z2592 u98 98),Z5872,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3322,(R (R Z6983 u94 94) u99 99),Z3322,Z3322⟩⟩,⟨⟨Z896,Z4606,Z896,Z896⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5180,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2811,(R (R Z6241 u21 21) u85 85),Z2811,Z2811⟩,⟨Z3620,Z7161,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R Z7206 u99 99),(R u65 Z21 65)⟩,⟨Z931,Z4658,Z931,Z931⟩,⟨(R u101 Z1899 101),Z5303,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2859,(R (R Z6425 u21 21) u85 85),Z2859,Z2859⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R (R Z3994 u8 8) u72 72),Z7385,(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z1169 u21 21),(R (R Z4788 u8 8) u72 72),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u108 Z2264 108),Z5443,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6742,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4226,(R Z7640 u94 94),(R u91 Z544 91)⟩,⟨(R u27 Z1372 27),(R (R Z4883 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2414,Z5750,Z2414,Z2414⟩,⟨Z3268,(R (R Z6888 u21 21) u85 85),Z3268,Z3268⟩⟩,⟨⟨(R (R Z720 u80 80) u94 94),Z4498,(R (R Z720 u80 80) u94 94),(R (R Z720 u80 80) u94 94)⟩,⟨Z1520,Z5096,Z1520,Z1520⟩,⟨(R u52 (R Z2673 u36 36) 52),Z6036,(R u52 (R Z2673 u36 36) 52),(R u52 (R Z2673 u36 36) 52)⟩,⟨Z3385,Z7039,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,Z7233,(R u1 Z37 1)⟩,⟨(R u91 Z982 91),Z4690,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1974 37),Z5339,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u104 Z2895 104),Z6484,(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨Z298,(R (R Z4032 u8 8) u72 72),Z7507,Z298⟩,⟨Z1203,(R (R Z4805 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u37 Z2290 37),Z5491,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3132 121),(R (R Z6766 u21 21) u85 85),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z605,Z4290,(R Z7784 u99 99),Z605⟩,⟨(R u91 Z1393 91),(R (R Z4901 u8 8) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u104 Z2463 104),(R Z5787 u36 36),(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3284,(R Z6923 u99 99),Z3284,Z3284⟩⟩,⟨⟨Z768,Z4544,Z768,Z768⟩,⟨(R u91 Z1585 91),Z5125,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2762,Z6098,Z2762,Z2762⟩,⟨Z3469,Z7066,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3840,Z7285,(R u1 Z89 1)⟩,⟨Z1029,(R (R Z4738 u8 8) u72 72),Z1029,Z1029⟩,⟨Z2112,(R Z5378 u36 36),Z2112,Z2112⟩,⟨(R u121 Z2939 121),Z6662,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z455,Z4094,Z7559,Z455⟩,⟨Z1238,(R (R Z4832 u8 8) u72 72),Z1238,Z1238⟩,⟨Z2345,Z5568,Z2345,Z2345⟩,⟨Z3180,Z6804,Z3180,Z3180⟩⟩,⟨⟨Z665,Z4358,Z7847,Z665⟩,⟨(R u91 Z1425 91),Z4984,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2541,Z5856,Z2541,Z2541⟩,⟨Z3305,(R (R (R Z6962 u21 21) u85 85) u99 99),Z3305,Z3305⟩⟩,⟨⟨(R u16 Z793 16),(R Z4576 u36 36),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1626 16),(R Z5156 u36 36),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨Z2794,(R (R Z6182 u21 21) u85 85),Z2794,Z2794⟩,⟨Z3574,Z7112,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3882,(R (R Z7330 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨Z1113,(R (R Z4765 u8 8) u72 72),Z1113,Z1113⟩,⟨Z2170,Z5408,Z2170,Z2170⟩,⟨(R u57 Z2955 57),(R (R Z6718 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z497,Z4146,(R (R (R Z7587 u21 21) u85 85) u94 94),Z497⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4854 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2377,Z5700,Z2377,Z2377⟩,⟨Z3219,(R Z6836 u94 94),Z3219,Z3219⟩⟩,⟨⟨(R u16 Z682 16),Z4448,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1499 u85 85),Z5074,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z5977 u21 21) u85 85),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3339,(R Z7003 u99 99),Z3339,Z3339⟩⟩,⟨⟨Z906,Z4616,Z906,Z906⟩,⟨(R (R Z1786 u33 33) u36 36),Z5187,(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2827,Z6274,Z2827,Z2827⟩,⟨Z3637,Z7166,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3743,Z7213,(R u65 Z25 65)⟩,⟨Z935,Z4666,Z935,Z935⟩,⟨(R (R u101 Z1904 101) u103 103),Z5320,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u52 Z2864 52),(R (R Z6438 u21 21) u85 85),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4004 u8 8) u72 72),Z7395,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1183,(R (R Z4793 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2268 108),Z5457,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6748,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4242,(R Z7658 u99 99),(R u91 Z554 91)⟩,⟨(R u91 Z1380 91),(R (R Z4888 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2429 u103 103),(R Z5768 u36 36),(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3272,Z6905,Z3272,Z3272⟩⟩,⟨⟨Z724,Z4510,Z724,Z724⟩,⟨Z1526,Z5100,Z1526,Z1526⟩,⟨(R u37 Z2708 37),(R (R Z6050 u21 21) u85 85),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3413,(R Z7044 u99 99),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3813,(R Z7245 u94 94),(R u1 Z41 1)⟩,⟨(R u52 Z999 52),Z4712,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u104 Z2054 104),Z5357,(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u104 Z2905 104),(R Z6512 u94 94),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z324 u8 8),(R (R Z4040 u8 8) u72 72),(R Z7516 u94 94),(R Z324 u8 8)⟩,⟨Z1216,(R (R Z4810 u8 8) u72 72),Z1216,Z1216⟩,⟨(R u101 Z2310 101),Z5496,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z3142 121),Z6773,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z612 u80 80),Z4300,(R Z7789 u99 99),(R Z612 u80 80)⟩,⟨(R u27 Z1397 27),Z4908,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u104 Z2469 104),Z5840,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3292,Z6930,Z3292,Z3292⟩⟩,⟨⟨(R Z773 u80 80),Z4552,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1592 91),Z5134,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2777 u38 38),(R (R Z6117 u21 21) u85 85),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3495,(R Z7086 u99 99),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,Z7292,(R u1 Z101 1)⟩,⟨(R Z1038 u116 116),(R (R Z4747 u8 8) u72 72),(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u34 Z2134 34),Z5391,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u121 Z2943 121),Z6680,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z475,Z4106,(R (R (R Z7567 u21 21) u85 85) u94 94),Z475⟩,⟨(R Z1248 u72 72),(R (R Z4838 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2354 u38 38),Z5596,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3192,(R (R (R Z6809 u21 21) u85 85) u99 99),Z3192,Z3192⟩⟩,⟨⟨Z670,Z4396,Z670,Z670⟩,⟨(R u91 Z1429 91),Z5043,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u52 (R u34 Z2557 34) 52),Z5861,(R u52 (R u34 Z2557 34) 52),(R u52 (R u34 Z2557 34) 52)⟩,⟨Z3309,(R (R Z6969 u21 21) u85 85),Z3309,Z3309⟩⟩,⟨⟨(R u16 Z800 16),(R Z4584 u36 36),(R u16 Z800 16),(R u16 Z800 16)⟩,⟨(R (R Z1653 u80 80) u94 94),Z5166,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2801,(R Z6198 u99 99),Z2801,Z2801⟩,⟨Z3591,(R (R Z7119 u94 94) u99 99),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z175,Z3890,Z7338,Z175⟩,⟨Z1134,(R (R Z4770 u8 8) u72 72),Z1134,Z1134⟩,⟨(R Z2222 u99 99),Z5412,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2975 121),Z6725,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z504,Z4166,(R (R (R Z7603 u21 21) u85 85) u99 99),Z504⟩,⟨Z1324,(R (R Z4858 u8 8) u72 72),Z1324,Z1324⟩,⟨Z2381,Z5721,Z2381,Z2381⟩,⟨Z3240,(R Z6853 u99 99),Z3240,Z3240⟩⟩,⟨⟨(R u16 Z686 16),Z4458,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨Z1505,Z5079,Z1505,Z1505⟩,⟨(R Z2646 u99 99),(R Z5986 u94 94),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3353,(R Z7008 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z911,Z4624,Z911,Z911⟩,⟨(R Z1791 u33 33),Z5197,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2834,(R Z6358 u94 94),Z2834,Z2834⟩,⟨Z3644,Z7174,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3663,Z7182,(R u1 Z6 1)⟩,⟨Z922,Z4642,Z922,Z922⟩,⟨(R u37 Z1885 37),Z5224,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2847,Z6398,Z2847,Z2847⟩⟩,⟨⟨(R Z188 u72 72),(R (R Z3980 u8 8) u72 72),(R Z7351 u94 94),(R Z188 u72 72)⟩,⟨(R Z1144 u85 85),(R (R Z4778 u8 8) u72 72),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u108 Z2256 108),Z5424,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u121 Z2980 121),Z6731,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z510,Z4186,(R (R Z7622 u21 21) u85 85),Z510⟩,⟨Z1332,(R (R (R Z4865 u8 8) u36 36) u72 72),Z1332,Z1332⟩,⟨Z2395,Z5735,Z2395,Z2395⟩,⟨Z3260,Z6873,Z3260,Z3260⟩⟩,⟨⟨Z691,Z4470,Z691,Z691⟩,⟨Z1510,Z5084,Z1510,Z1510⟩,⟨(R u52 Z2654 52),Z6010,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3373,Z7028,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3750,(R (R Z7221 u21 21) u85 85),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),Z4676,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1940 101),Z5325,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2874,(R (R Z6448 u21 21) u85 85),Z2874,Z2874⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R (R Z4016 u8 8) u72 72),(R (R Z7495 u21 21) u85 85),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1196 u85 85),(R (R Z4798 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2273 108),(R Z5467 u36 36),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u108 Z3097 108),(R Z6755 u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z565,Z4266,Z7680,Z565⟩,⟨(R u91 Z1385 91),(R (R Z4893 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2435,(R Z5777 u36 36),Z2435,Z2435⟩,⟨Z3277,Z6914,Z3277,Z3277⟩⟩,⟨⟨(R u16 Z734 16),Z4528,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u27 Z1564 27),Z5111,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u101 Z2734 101),Z6080,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3439,Z7052,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3820,(R Z7263 u99 99),(R u65 Z62 65)⟩,⟨(R u52 Z1007 52),Z4722,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u104 (R (R Z2062 u72 72) u103 103) 104),Z5370,(R u104 (R (R Z2062 u72 72) u103 103) 104),(R u104 (R (R Z2062 u72 72) u103 103) 104)⟩,⟨(R u121 Z2932 121),(R Z6582 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4058,(R Z7536 u99 99),(R Z352 u103 103)⟩,⟨(R Z1227 u8 8),(R (R Z4821 u8 8) u72 72),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2320 101),Z5507,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3155,(R (R Z6793 u21 21) u85 85),Z3155,Z3155⟩⟩,⟨⟨Z642,Z4326,Z7834,Z642⟩,⟨(R u27 Z1402 27),Z4948,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u57 Z2490 57),Z5847,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3298,(R Z6950 u99 99),Z3298,Z3298⟩⟩,⟨⟨(R u16 Z780 16),(R Z4562 u36 36),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1606,(R Z5148 u36 36),Z1606,Z1606⟩,⟨Z2783,Z6146,Z2783,Z2783⟩,⟨Z3550,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3868,Z7318,(R u65 Z117 65)⟩,⟨Z1106,(R (R Z4753 u8 8) u72 72),Z1106,Z1106⟩,⟨(R u108 Z2147 108),Z5400,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2948 57),Z6706,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z484,Z4118,(R (R Z7576 u21 21) u85 85),Z484⟩,⟨(R Z1253 u72 72),(R (R Z4846 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2365,Z5634,Z2365,Z2365⟩,⟨Z3205,(R (R Z6817 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u16 Z675 16),(R Z4430 u36 36),(R u16 Z675 16),(R u16 Z675 16)⟩,⟨(R Z1469 u21 21),Z5065,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R Z2589 u116 116),Z5869,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3315,Z6977,Z3315,Z3315⟩⟩,⟨⟨(R u65 Z866 65),Z4596,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5175,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2806,Z6224,Z2806,Z2806⟩,⟨Z3614,(R Z7143 u99 99),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3670,(R (R Z7202 u21 21) u85 85),(R (R u1 Z18 1) u33 33)⟩,⟨Z927,Z4652,Z927,Z927⟩,⟨(R u101 Z1892 101),Z5262,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R Z2856 u103 103),(R (R (R Z6406 u21 21) u85 85) u94 94),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R Z192 u72 72),(R (R Z3988 u8 8) u72 72),(R Z7368 u99 99),(R Z192 u72 72)⟩,⟨Z1148,(R (R Z4785 u8 8) u72 72),Z1148,Z1148⟩,⟨(R u108 Z2260 108),Z5432,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6736,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4214 u36 36),(R (R Z7630 u21 21) u85 85),(R u27 Z531 27)⟩,⟨(R Z1355 u94 94),(R (R Z4874 u8 8) u72 72),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2406,Z5747,Z2406,Z2406⟩,⟨Z3265,Z6881,Z3265,Z3265⟩⟩,⟨⟨Z715,Z4486,Z715,Z715⟩,⟨Z1515,(R Z5092 u36 36),Z1515,Z1515⟩,⟨(R u52 Z2662 52),Z6026,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3380,Z7035,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R (R Z7226 u21 21) u85 85),(R u65 Z34 65)⟩,⟨(R u91 Z977 91),Z4684,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1971 37),Z5334,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2889,Z6472,Z2889,Z2889⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4024 u8 8) u72 72),(R (R Z7500 u21 21) u85 85),(R Z295 u72 72)⟩,⟨(R Z1200 u85 85),(R (R Z4802 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u37 Z2278 37),Z5487,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z3112 57),Z6762,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z593,(R Z4276 u36 36),(R Z7721 u94 94),Z593⟩,⟨(R u91 Z1390 91),(R (R Z4898 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u16 Z2451 16),(R Z5783 u36 36),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3281,(R (R Z6919 u21 21) u85 85),Z3281,Z3281⟩⟩,⟨⟨Z764,Z4538,Z764,Z764⟩,⟨(R u27 Z1572 27),Z5116,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2753,Z6092,Z2753,Z2753⟩,⟨Z3446,Z7062,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3825,Z7281,(R u65 Z67 65)⟩,⟨Z1021,Z4730,Z1021,Z1021⟩,⟨(R u121 Z2102 121),(R Z5375 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2936 121),(R Z6598 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4082 u36 36),Z7555,(R u65 Z437 65)⟩,⟨Z1232,(R (R Z4826 u8 8) u72 72),Z1232,Z1232⟩,⟨Z2335,(R Z5546 u36 36),Z2335,Z2335⟩,⟨Z3173,Z6800,Z3173,Z3173⟩⟩,⟨⟨Z650,Z4348,Z7841,Z650⟩,⟨(R u91 Z1422 91),Z4972,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u121 Z2525 121),Z5853,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3302,Z6958,Z3302,Z3302⟩⟩,⟨⟨(R u16 Z787 16),(R Z4570 u36 36),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1621,(R Z5153 u36 36),Z1621,Z1621⟩,⟨Z2790,Z6162,Z2790,Z2790⟩,⟨Z3566,(R (R Z7105 u21 21) u85 85),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z141,Z3879,(R (R Z7326 u21 21) u85 85),Z141⟩,⟨Z1110,(R (R Z4762 u8 8) u72 72),Z1110,Z1110⟩,⟨(R u108 Z2159 108),Z5404,(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u57 Z2952 57),Z6714,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z491,Z4130,(R (R (R Z7583 u21 21) u85 85) u94 94),Z491⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4851 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2371,Z5661,Z2371,Z2371⟩,⟨(R Z3209 u94 94),Z6827,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z679,Z4442,Z679,Z679⟩,⟨(R (R Z1495 u85 85) u94 94),Z5070,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z5954,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3326,(R Z6986 u94 94),Z3326,Z3326⟩⟩,⟨⟨Z898,Z4608,Z898,Z898⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5181,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2813,(R (R Z6242 u21 21) u85 85),Z2813,Z2813⟩,⟨Z3632,Z7162,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,Z7209,(R u65 Z22 65)⟩,⟨Z932,Z4660,Z932,Z932⟩,⟨(R u101 Z1901 101),Z5309,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u52 Z2860 52),(R (R Z6426 u21 21) u85 85),(R u52 Z2860 52),(R u52 Z2860 52)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z3996 u8 8) u72 72),Z7386,(R u37 (R u1 Z212 1) 37)⟩,⟨Z1180,(R (R (R Z4789 u8 8) u36 36) u72 72),Z1180,Z1180⟩,⟨(R u108 Z2265 108),Z5448,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6743,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4228,(R Z7654 u99 99),(R u91 Z546 91)⟩,⟨(R u27 Z1377 27),(R (R Z4885 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2418,Z5751,Z2418,Z2418⟩,⟨Z3269,Z6901,Z3269,Z3269⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4500,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨Z1521,Z5097,Z1521,Z1521⟩,⟨Z2700,Z6040,Z2700,Z2700⟩,⟨Z3386,(R (R Z7040 u21 21) u85 85),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3799,Z7235,(R u1 Z38 1)⟩,⟨Z985,Z4696,Z985,Z985⟩,⟨(R u104 Z2048 104),Z5341,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u104 Z2899 104),Z6486,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z300,(R (R Z4034 u8 8) u72 72),Z7509,Z300⟩,⟨Z1206,(R (R Z4806 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u37 Z2291 37),Z5492,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z3136 121),Z6767,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4292,(R Z7785 u99 99),(R u108 Z606 108)⟩,⟨Z1394,(R (R Z4902 u8 8) u72 72),Z1394,Z1394⟩,⟨Z2464,Z5812,Z2464,Z2464⟩,⟨Z3288,Z6926,Z3288,Z3288⟩⟩,⟨⟨Z770,Z4546,Z770,Z770⟩,⟨(R u91 Z1586 91),Z5127,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2766,Z6100,Z2766,Z2766⟩,⟨Z3470,(R (R Z7082 u21 21) u85 85),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3841,Z7286,(R u1 Z92 1)⟩,⟨Z1032,(R (R Z4740 u8 8) u72 72),Z1032,Z1032⟩,⟨Z2117,(R Z5379 u36 36),Z2117,Z2117⟩,⟨(R u121 Z2940 121),Z6666,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z459,Z4096,Z7564,Z459⟩,⟨Z1240,(R (R Z4834 u8 8) u72 72),Z1240,Z1240⟩,⟨Z2348,Z5569,Z2348,Z2348⟩,⟨Z3181,Z6805,Z3181,Z3181⟩⟩,⟨⟨Z666,Z4366,Z7848,Z666⟩,⟨(R u91 Z1426 91),Z5010,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z5857,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3306,(R (R Z6965 u21 21) u85 85),Z3306,Z3306⟩⟩,⟨⟨(R u16 Z796 16),(R Z4578 u36 36),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1628,Z5159,Z1628,Z1628⟩,⟨Z2796,Z6188,Z2796,Z2796⟩,⟨Z3575,Z7113,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3883,(R (R Z7331 u21 21) u85 85),(R Z165 u36 36)⟩,⟨Z1114,(R (R Z4766 u8 8) u72 72),Z1114,Z1114⟩,⟨(R Z2193 u44 44),Z5409,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 Z2956 57),Z6719,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z498,(R Z4150 u36 36),(R (R (R Z7599 u21 21) u85 85) u99 99),Z498⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4855 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2378,(R Z5710 u36 36),Z2378,Z2378⟩,⟨Z3233,(R Z6837 u94 94),Z3233,Z3233⟩⟩,⟨⟨(R u16 Z683 16),Z4450,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1501,Z5076,Z1501,Z1501⟩,⟨(R Z2642 u116 116),(R (R Z5978 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3341,(R Z7004 u99 99),Z3341,Z3341⟩⟩,⟨⟨Z908,Z4618,Z908,Z908⟩,⟨(R (R Z1787 u33 33) u36 36),Z5190,(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2829,Z6282,Z2829,Z2829⟩,⟨Z3639,Z7170,Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3745,Z7214,(R u65 Z26 65)⟩,⟨(R u27 Z941 27),Z4668,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z5321,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u52 Z2866 52),(R (R Z6440 u21 21) u85 85),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨Z247,(R (R Z4006 u8 8) u72 72),Z7396,Z247⟩,⟨Z1184,(R (R Z4794 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u108 Z2269 108),Z5458,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3052,Z6750,Z3052,Z3052⟩⟩,⟨⟨(R u91 Z555 91),Z4246,Z7673,(R u91 Z555 91)⟩,⟨(R u91 Z1381 91),(R (R Z4889 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2430 u103 103),(R Z5771 u36 36),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3273,(R Z6906 u94 94),Z3273,Z3273⟩⟩,⟨⟨(R u16 Z726 16),(R Z4514 u36 36),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1554 27),Z5102,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u37 Z2712 37),(R (R Z6052 u21 21) u85 85),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3415,Z7047,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3814,(R Z7246 u94 94),(R u34 (R u1 Z42 1) 34)⟩,⟨Z1001,Z4714,Z1001,Z1001⟩,⟨(R u104 (R Z2058 u103 103) 104),Z5361,(R u104 (R Z2058 u103 103) 104),(R u104 (R Z2058 u103 103) 104)⟩,⟨(R Z2907 u116 116),(R Z6526 u94 94),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z343,(R (R Z4042 u8 8) u72 72),(R Z7519 u94 94),Z343⟩,⟨Z1219,(R (R Z4811 u8 8) u72 72),Z1219,Z1219⟩,⟨(R u101 Z2311 101),Z5497,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z3143 121),Z6774,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z618,Z4304,(R Z7790 u99 99),Z618⟩,⟨(R u27 Z1398 27),Z4917,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 (R u104 Z2472 104) 108),Z5841,(R u108 (R u104 Z2472 104) 108),(R u108 (R u104 Z2472 104) 108)⟩,⟨Z3293,Z6931,Z3293,Z3293⟩⟩,⟨⟨(R Z774 u80 80),(R Z4554 u36 36),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u91 Z1596 91),Z5135,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2778 u38 38),(R (R Z6118 u21 21) u85 85),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3539,Z7090,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3860,Z7308,(R u1 Z103 1)⟩,⟨(R Z1039 u116 116),(R (R Z4748 u8 8) u72 72),(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u34 Z2135 34),Z5393,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2944 121),Z6682,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z478,Z4108,(R (R (R Z7569 u21 21) u85 85) u99 99),Z478⟩,⟨Z1249,(R (R Z4842 u8 8) u72 72),Z1249,Z1249⟩,⟨(R Z2355 u38 38),Z5602,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3195,(R (R Z6812 u21 21) u85 85),Z3195,Z3195⟩⟩,⟨⟨Z671,Z4402,Z671,Z671⟩,⟨(R u91 Z1430 91),Z5051,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u34 Z2560 34),Z5862,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3310,(R (R Z6970 u21 21) u85 85),Z3310,Z3310⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4586 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R Z1654 u94 94),Z5169,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2802,Z6210,Z2802,Z2802⟩,⟨Z3596,(R Z7122 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z176,Z3891,Z7340,Z176⟩,⟨Z1137,(R (R Z4773 u8 8) u72 72),Z1137,Z1137⟩,⟨(R u108 Z2251 108),Z5414,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2976 121),Z6726,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z506,Z4168,(R (R (R Z7604 u21 21) u85 85) u99 99),Z506⟩,⟨Z1328,(R (R (R Z4861 u8 8) u36 36) u72 72),Z1328,Z1328⟩,⟨Z2382,Z5723,Z2382,Z2382⟩,⟨Z3245,(R Z6854 u99 99),Z3245,Z3245⟩⟩,⟨⟨(R u16 Z687 16),Z4462,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1506,Z5080,Z1506,Z1506⟩,⟨(R u52 Z2648 52),Z6005,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3355,Z7022,Z3355,Z3355⟩⟩,⟨⟨Z914,Z4626,Z914,Z914⟩,⟨(R u108 (R u104 Z1862 104) 108),Z5204,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,⟨Z2836,(R Z6366 u99 99),Z2836,Z2836⟩,⟨Z3645,(R (R Z7175 u21 21) u85 85),Z3645,Z3645⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3665,Z7183,(R u1 Z9 1)⟩,⟨Z923,Z4644,Z923,Z923⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),Z5231,(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨Z2850,(R (R Z6401 u21 21) u85 85),Z2850,Z2850⟩⟩,⟨⟨(R Z189 u72 72),(R (R Z3982 u8 8) u72 72),(R Z7364 u99 99),(R Z189 u72 72)⟩,⟨(R (R Z1145 u85 85) u94 94),(R (R Z4780 u8 8) u72 72),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u108 Z2257 108),Z5425,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u121 Z2981 121),Z6732,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z511,Z4190,(R (R Z7624 u21 21) u85 85),Z511⟩,⟨Z1347,(R (R (R Z4866 u8 8) u36 36) u72 72),Z1347,Z1347⟩,⟨Z2398,Z5736,Z2398,Z2398⟩,⟨Z3262,Z6875,Z3262,Z3262⟩⟩,⟨⟨Z702,(R Z4474 u36 36),Z702,Z702⟩,⟨Z1511,Z5085,Z1511,Z1511⟩,⟨(R u52 Z2656 52),Z6011,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3375,Z7029,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3752,(R (R Z7222 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R u91 Z970 91),Z4678,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1941 101),Z5326,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u52 Z2877 52),(R Z6450 u94 94),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4018 u8 8) u72 72),(R (R Z7496 u21 21) u85 85),(R Z272 u38 38)⟩,⟨(R Z1197 u85 85),(R (R Z4799 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2274 108),(R Z5469 u36 36),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R Z3100 u116 116),Z6758,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u16 Z570 16),Z4270,Z7685,(R u16 Z570 16)⟩,⟨(R u91 Z1387 91),(R (R Z4894 u8 8) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2438,(R Z5779 u36 36),Z2438,Z2438⟩,⟨Z3278,Z6915,Z3278,Z3278⟩⟩,⟨⟨Z739,Z4530,Z739,Z739⟩,⟨(R u27 Z1566 27),Z5112,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u101 Z2738 101),Z6082,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3441,Z7054,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3821,(R Z7264 u99 99),(R u65 Z63 65)⟩,⟨(R u52 Z1008 52),Z4724,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u57 Z2067 57),Z5371,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),(R Z6590 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z406,Z4060,(R Z7538 u99 99),Z406⟩,⟨Z1228,(R (R Z4822 u8 8) u72 72),Z1228,Z1228⟩,⟨(R u101 Z2322 101),Z5508,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3158,Z6794,Z3158,Z3158⟩⟩,⟨⟨Z645,Z4328,Z7835,Z645⟩,⟨(R u27 Z1403 27),Z4951,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u57 Z2493 57),Z5848,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3299,Z6953,Z3299,Z3299⟩⟩,⟨⟨(R u16 Z781 16),(R Z4564 u36 36),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1614 16),(R Z5150 u36 36),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2784,Z6150,Z2784,Z2784⟩,⟨Z3551,(R (R Z7101 u21 21) u85 85),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3873,(R (R Z7320 u21 21) u85 85),(R u65 Z125 65)⟩,⟨Z1107,(R (R Z4757 u8 8) u72 72),Z1107,Z1107⟩,⟨Z2150,Z5401,Z2150,Z2150⟩,⟨(R u57 Z2949 57),Z6710,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z485,Z4120,(R (R Z7577 u21 21) u85 85),Z485⟩,⟨Z1254,(R (R Z4847 u8 8) u72 72),Z1254,Z1254⟩,⟨Z2367,Z5640,Z2367,Z2367⟩,⟨(R Z3206 u94 94),(R Z6820 u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z676,(R Z4432 u36 36),Z676,Z676⟩,⟨Z1470,Z5066,Z1470,Z1470⟩,⟨(R (R Z2590 u98 98) u116 116),Z5870,(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3316,Z6979,Z3316,Z3316⟩⟩,⟨⟨Z883,Z4598,Z883,Z883⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5177,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2808,Z6226,Z2808,Z2808⟩,⟨Z3615,(R Z7144 u99 99),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,Z7203,(R u65 Z19 65)⟩,⟨Z929,Z4654,Z929,Z929⟩,⟨(R u101 Z1893 101),Z5264,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R Z2857 u103 103),(R (R (R Z6413 u21 21) u85 85) u99 99),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R Z193 u72 72),(R (R Z3990 u8 8) u72 72),(R Z7369 u99 99),(R Z193 u72 72)⟩,⟨Z1156,(R (R Z4786 u8 8) u72 72),Z1156,Z1156⟩,⟨(R u108 Z2261 108),Z5437,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6737 u94 94),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z532 27),Z4218,(R (R Z7631 u21 21) u85 85),(R u27 Z532 27)⟩,⟨(R Z1356 u94 94),(R (R Z4876 u8 8) u72 72),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2411,Z5748,Z2411,Z2411⟩,⟨Z3266,Z6882,Z3266,Z3266⟩⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z4492,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1517,Z5093,Z1517,Z1517⟩,⟨(R u52 Z2665 52),Z6030,(R u52 Z2665 52),(R u52 Z2665 52)⟩,⟨Z3382,Z7036,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7229 u99 99),Z35⟩,⟨(R u91 Z979 91),Z4686,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1972 37),Z5335,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u104 Z2893 104),Z6476,(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4026 u8 8) u72 72),(R Z7503 u99 99),(R Z296 u72 72)⟩,⟨Z1201,(R (R (R Z4803 u8 8) u36 36) u72 72),Z1201,Z1201⟩,⟨(R u37 Z2284 37),Z5488,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z3118 57),Z6763,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4286,(R Z7724 u94 94),(R u108 Z595 108)⟩,⟨(R u91 Z1391 91),(R (R Z4899 u8 8) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2456 u40 40) u44 44),(R Z5784 u36 36),(R (R Z2456 u40 40) u44 44),(R (R Z2456 u40 40) u44 44)⟩,⟨Z3282,Z6920,Z3282,Z3282⟩⟩,⟨⟨Z765,Z4540,Z765,Z765⟩,⟨(R u91 Z1580 91),Z5120,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2755,Z6094,Z2755,Z2755⟩,⟨Z3447,Z7063,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3833,Z7282,(R u65 Z69 65)⟩,⟨Z1026,Z4732,Z1026,Z1026⟩,⟨(R u121 Z2106 121),(R Z5376 u36 36),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2937 121),(R Z6600 u99 99),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4084 u36 36),Z7556,(R u65 Z441 65)⟩,⟨Z1234,(R (R Z4827 u8 8) u72 72),Z1234,Z1234⟩,⟨Z2341,(R Z5548 u36 36),Z2341,Z2341⟩,⟨Z3174,Z6801,Z3174,Z3174⟩⟩,⟨⟨Z651,Z4350,Z7842,Z651⟩,⟨(R u91 Z1423 91),Z4976,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u121 Z2529 121),Z5854,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3303,(R (R Z6959 u21 21) u85 85),Z3303,Z3303⟩⟩,⟨⟨(R u16 Z789 16),(R Z4572 u36 36),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u16 Z1622 16),(R Z5154 u36 36),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨Z2791,Z6166,Z2791,Z2791⟩,⟨Z3570,(R (R Z7106 u21 21) u85 85),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3880,(R (R Z7327 u21 21) u85 85),(R Z162 u8 8)⟩,⟨Z1111,(R (R Z4763 u8 8) u72 72),Z1111,Z1111⟩,⟨Z2162,Z5405,Z2162,Z2162⟩,⟨(R u57 Z2953 57),Z6715,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z495,Z4138,(R (R (R Z7585 u21 21) u85 85) u94 94),Z495⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4852 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2374,Z5693,Z2374,Z2374⟩,⟨(R Z3210 u94 94),(R (R Z6830 u94 94) u99 99),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z680,Z4444,Z680,Z680⟩,⟨(R Z1496 u94 94),Z5072,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2594,Z5958,Z2594,Z2594⟩,⟨Z3331,(R Z6989 u94 94),Z3331,Z3331⟩⟩,⟨⟨Z901,Z4610,Z901,Z901⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),Z5183,(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2821,(R Z6250 u94 94),Z2821,Z2821⟩,⟨Z3633,Z7164,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,Z7210,(R u65 Z23 65)⟩,⟨Z933,Z4662,Z933,Z933⟩,⟨(R u101 Z1902 101),(R Z5317 u36 36),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2861,(R (R Z6430 u21 21) u85 85),Z2861,Z2861⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R Z4000 u8 8) u72 72),Z7389,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1181,(R (R Z4790 u8 8) u72 72),Z1181,Z1181⟩,⟨(R u108 Z2266 108),Z5451,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6745,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4234,(R Z7655 u99 99),(R u91 Z548 91)⟩,⟨(R u91 Z1378 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2424,Z5752,Z2424,Z2424⟩,⟨Z3270,Z6903,Z3270,Z3270⟩⟩,⟨⟨(R Z722 u94 94),Z4502,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1524,Z5098,Z1524,Z1524⟩,⟨(R u37 Z2703 37),Z6046,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3388,Z7041,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3810,Z7236,(R u34 (R u1 Z39 1) 34)⟩,⟨Z989,Z4700,Z989,Z989⟩,⟨(R u104 Z2049 104),Z5346,(R u104 Z2049 104),(R u104 Z2049 104)⟩,⟨Z2900,(R Z6509 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R Z322 u8 8),(R (R Z4036 u8 8) u72 72),Z7510,(R Z322 u8 8)⟩,⟨Z1208,(R (R Z4807 u8 8) u72 72),Z1208,Z1208⟩,⟨(R u101 Z2304 101),Z5493,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z3137 121),(R Z6768 u94 94),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4296,(R Z7786 u99 99),(R u108 Z607 108)⟩,⟨(R u27 Z1395 27),(R (R Z4903 u8 8) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 (R u104 Z2466 104) 108),Z5813,(R u108 (R u104 Z2466 104) 108),(R u108 (R u104 Z2466 104) 108)⟩,⟨Z3289,Z6927,Z3289,Z3289⟩⟩,⟨⟨(R Z771 u80 80),Z4548,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1590 91),(R Z5128 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2774 u38 38),Z6106,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3472,Z7083,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3854,Z7290,(R u1 Z99 1)⟩,⟨Z1036,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1036,Z1036⟩,⟨(R u34 Z2122 34),(R Z5380 u36 36),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u121 Z2941 121),Z6672,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z471,Z4098,Z7565,Z471⟩,⟨Z1242,(R (R Z4835 u8 8) u72 72),Z1242,Z1242⟩,⟨(R Z2351 u38 38),Z5571,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3186,(R (R Z6806 u21 21) u85 85),Z3186,Z3186⟩⟩,⟨⟨Z668,Z4390,Z7852,Z668⟩,⟨(R u91 Z1427 91),Z5038,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u52 (R u34 Z2553 34) 52),Z5858,(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3307,(R (R Z6966 u21 21) u85 85),Z3307,Z3307⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4580 u36 36),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨Z1641,Z5162,Z1641,Z1641⟩,⟨Z2797,(R Z6190 u94 94),Z2797,Z2797⟩,⟨Z3578,Z7115,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3886,(R Z7334 u99 99),(R (R Z166 u8 8) u36 36)⟩,⟨Z1115,(R (R Z4767 u8 8) u72 72),Z1115,Z1115⟩,⟨(R u108 Z2197 108),Z5410,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2973 121),(R Z6720 u94 94),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z499,(R Z4152 u36 36),(R (R (R Z7600 u21 21) u85 85) u99 99),Z499⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4856 u8 8) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2379,(R Z5711 u36 36),Z2379,Z2379⟩,⟨Z3234,(R Z6850 u99 99),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z684 16),Z4454,(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1502,Z5077,Z1502,Z1502⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z5979 u21 21) u85 85),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3351,(R Z7006 u99 99),Z3351,Z3351⟩⟩,⟨⟨Z909,Z4620,Z909,Z909⟩,⟨(R (R Z1788 u33 33) u36 36),Z5191,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2830,(R (R Z6349 u21 21) u85 85),Z2830,Z2830⟩,⟨Z3641,Z7171,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3746,(R (R Z7215 u21 21) u85 85),(R u65 Z27 65)⟩,⟨(R u27 Z945 27),Z4670,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z5322,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2868,(R (R Z6442 u21 21) u85 85),Z2868,Z2868⟩⟩,⟨⟨Z264,(R (R Z4008 u8 8) u72 72),(R (R Z7489 u21 21) u85 85),Z264⟩,⟨Z1193,(R (R Z4795 u8 8) u72 72),Z1193,Z1193⟩,⟨(R u108 Z2270 108),Z5461,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R Z3075 u44 44),(R (R Z6751 u21 21) u85 85),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z557 91),Z4250,Z7675,(R u91 Z557 91)⟩,⟨(R u91 Z1382 91),(R (R Z4890 u8 8) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2432 u103 103),(R Z5774 u36 36),(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3274,(R Z6908 u99 99),Z3274,Z3274⟩⟩,⟨⟨(R u16 Z728 16),Z4518,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1558 27),Z5104,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u37 Z2714 37),(R Z6060 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3417,Z7048,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R Z7259 u99 99),(R u1 Z43 1)⟩,⟨(R u52 Z1002 52),Z4716,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),Z5366,(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨(R u57 Z2929 57),(R Z6577 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4044 u8 8) u72 72),(R Z7520 u94 94),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1222 u8 8),(R (R Z4812 u8 8) u72 72),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2313 101),Z5498,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z3144 121),Z6776,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z621,Z4306,(R Z7794 u99 99),Z621⟩,⟨(R u27 Z1399 27),Z4931,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2473 108),Z5842,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3294,(R (R Z6946 u21 21) u85 85),Z3294,Z3294⟩⟩,⟨⟨(R Z775 u80 80),(R Z4556 u36 36),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u91 Z1597 91),Z5136,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2779 u38 38),(R (R Z6119 u21 21) u85 85),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3545,Z7092,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3861,(R Z7309 u94 94),(R u1 Z104 1)⟩,⟨(R Z1040 u116 116),(R (R Z4749 u8 8) u72 72),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u34 Z2137 34),Z5397,(R u34 Z2137 34),(R u34 Z2137 34)⟩,⟨(R u121 Z2945 121),Z6686,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z480,Z4110,(R (R Z7572 u21 21) u85 85),Z480⟩,⟨(R Z1250 u72 72),(R (R Z4843 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2358,Z5606,Z2358,Z2358⟩,⟨Z3196,(R (R Z6813 u21 21) u85 85),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z672 16),Z4404,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1446,Z5057,Z1446,Z1446⟩,⟨Z2574,Z5863,Z2574,Z2574⟩,⟨Z3311,(R Z6971 u94 94),Z3311,Z3311⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),(R Z4588 u36 36),(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5171,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨Z2803,Z6212,Z2803,Z2803⟩,⟨Z3603,(R Z7126 u94 94),Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z177,(R (R Z3974 u8 8) u72 72),Z7341,Z177⟩,⟨Z1140,(R (R (R Z4774 u8 8) u36 36) u72 72),Z1140,Z1140⟩,⟨(R u108 Z2252 108),Z5415,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2977 121),Z6728,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z507,Z4170,(R (R Z7618 u21 21) u85 85),Z507⟩,⟨Z1329,(R (R (R Z4862 u8 8) u36 36) u72 72),Z1329,Z1329⟩,⟨Z2388,Z5724,Z2388,Z2388⟩,⟨Z3257,(R Z6855 u99 99),Z3257,Z3257⟩⟩,⟨⟨Z688,Z4464,Z688,Z688⟩,⟨Z1507,Z5081,Z1507,Z1507⟩,⟨(R u52 Z2649 52),Z6006,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3357,Z7024,Z3357,Z3357⟩⟩,⟨⟨Z916,Z4630,Z916,Z916⟩,⟨(R u37 Z1879 37),Z5214,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2837,Z6382,Z2837,Z2837⟩,⟨Z3649,Z7176,Z3649,Z3649⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32606 ok32606)
