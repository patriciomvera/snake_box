import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s24459 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1116999922857476160) (lf 155655) (lf 155655)) (node (lf 7449468943) (lf 8264952087519248678956) (lf 7449468943) (lf 7449468943)) (node (lf 8053768216) (lf 1071986465699643500) (lf 8053768216) (lf 8053768216)) (lf 113643749955258445950943288)) (node (node (lf 11611119757) (lf 6641539518842936737816) (lf 11611119757) (lf 11611119757)) (node (lf 16711622825) (lf 1144046258425413678) (lf 16711622825) (lf 16711622825)) (node (lf 8657838175) (lf 90169349013516) (lf 8657838175) (lf 8657838175)) (lf 140204578824415)) (node (node (lf 6241361947) (lf 8264952078723155656732) (lf 6241361947) (lf 6241361947)) (node (lf 4362592287) (lf 1117018065336205412) (lf 4362592287) (lf 4362592287)) (node (lf 128108608659657) (lf 8117504219226196017166) (lf 128108608659657) (lf 128108608659657)) (lf 3547567)) (node (node (lf 8412526040113757855876) (lf 8412490009113151242280) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1925259) (lf 16577052686) (lf 1925259) (lf 1925259)) (node (lf 9372026984762366017710) (lf 140752253354076) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 1116999920575774750))) (node (node (node (lf 1335443) (lf 123159530987616) (lf 1335443) (lf 1335443)) (node (lf 483379) (lf 1026930677746794540) (lf 483379) (lf 483379)) (node (lf 68725987057693) (lf 6051171642093026263048) (lf 68725987057693) (lf 68725987057693)) (lf 17114816747)) (node (node (lf 14026907785) (lf 8486340027006813945880) (lf 14026907785) (lf 14026907785)) (node (lf 35738222026805) (lf 9150593965840568942644) (lf 35738222026805) (lf 35738222026805)) (node (lf 15504023779) (lf 1062926485121482764) (lf 15504023779) (lf 15504023779)) (lf 70926889394241)) (node (node (lf 990895282651873420) (lf 9150449837458353291292) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325151) (lf 1135039062526099552) (lf 17114325151) (lf 17114325151)) (node (lf 9150666052579048063144) (lf 7674584209669826576410) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391869)) (node (node (lf 57727112224777) (lf 8412526037910170271784) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448463) (lf 16577232932) (lf 14027448463) (lf 14027448463)) (node (lf 1153054011731837136) (lf 1153030364848504874) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 878304193461829676))) (node (node (node (lf 10134610055) (lf 131956428857440) (lf 10134610055) (lf 10134610055)) (node (lf 1515699) (lf 1144046258291195948) (lf 1515699) (lf 1515699)) (node (lf 1135030266232520860) (lf 127552476479496) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 114852675792886373586534460)) (node (node (lf 2080579607) (lf 6862900449926877265948) (lf 2080579607) (lf 2080579607)) (node (lf 33538661785629) (lf 1008916280579457088) (lf 33538661785629) (lf 33538661785629)) (node (lf 134705812644005) (lf 8560280119092047478796) (lf 134705812644005) (lf 134705812644005)) (lf 141304224555201)) (node (node (lf 8191210140077751713934) (lf 1080987066340999196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 56080328089606) (lf 846775145363636232) (lf 56080328089606) (lf 56080328089606)) (node (lf 132507057873125) (lf 13959299114) (lf 132507057873125) (lf 132507057873125)) (lf 963877532842246168)) (node (node (lf 2140029502325308801034) (lf 1026930677478359080) (lf 2140029502325308801034) (lf 2140029502325308801034)) (node (lf 15101206729) (lf 1062947929356861476) (lf 15101206729) (lf 15101206729)) (node (lf 2056371) (lf 9445723866517553774662) (lf 2056371) (lf 2056371)) (lf 1035935128356700206))) (node (node (node (lf 110512261243017) (lf 136355549569144) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362543157) (lf 116561655742510) (lf 4362543157) (lf 4362543157)) (node (lf 140202699612375) (lf 9445723832432693313544) (lf 140202699612375) (lf 140202699612375)) (lf 139104127525053)) (node (node (lf 101165338640520) (lf 9297915703657241051164) (lf 101165338640520) (lf 101165338640520)) (node (lf 106115557073053) (lf 1144046259633373248) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777063) (lf 122055320911886) (lf 131407277777063) (lf 131407277777063)) (lf 3408169)) (node (node (lf 99517413499043) (lf 8264916051025648255006) (lf 99517413499043) (lf 99517413499043)) (node (lf 127556839325832) (lf 806234502648332300) (lf 127556839325832) (lf 127556839325832)) (node (lf 499957839600140334) (lf 120959567364166) (lf 499957839600140334) (lf 499957839600140334)) (lf 1008913529384468508)) (node (node (lf 4094009357) (lf 1080989266169593896) (lf 4094009357) (lf 4094009357)) (node (lf 16376365269) (lf 1112510067527876678) (lf 16376365269) (lf 16376365269)) (lf 16980549861) (lf 1008908580441292858)))) (node (node (node (node (lf 1106053) (lf 1144021520621748288) (lf 1106053) (lf 1106053)) (node (lf 130854635823270) (lf 8264979109117012951084) (lf 130854635823270) (lf 130854635823270)) (node (lf 6376087579) (lf 76974940848136) (lf 6376087579) (lf 6376087579)) (lf 9445854497302812360888)) (node (node (lf 351297264616030214) (lf 900812294651707416) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 33539064422427) (lf 8264979113515059462196) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010313297) (lf 114358605185036) (lf 70925010313297) (lf 70925010313297)) (lf 9445881521099733975230)) (node (node (lf 4093878285) (lf 7084387479601361141788) (lf 4093878285) (lf 4093878285)) (node (lf 4228243487) (lf 136355549610104) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404841) (lf 9445723835731228196878) (lf 132506789404841) (lf 132506789404841)) (lf 3457381)) (node (node (lf 6912598055) (lf 7084333443002902364200) (lf 6912598055) (lf 6912598055)) (node (lf 6376005711) (lf 891811142040076302) (lf 6376005711) (lf 6376005711)) (node (lf 9372022478413690945710) (lf 129757942218856) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 878307491728326696))) (node (node (node (lf 9463472261) (lf 16107864259) (lf 9463472261) (lf 9463472261)) (node (lf 1466515) (lf 1144024268058640428) (lf 1466515) (lf 1466515)) (node (lf 68175962783772) (lf 8117206978352254140424) (lf 68175962783772) (lf 68175962783772)) (lf 16846119099)) (node (node (lf 13959807112) (lf 963880281621315608) (lf 13959807112) (lf 13959807112)) (node (lf 33539064504365) (lf 9371972909123995729972) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772442787) (lf 8560136003903971360780) (lf 15772442787) (lf 15772442787)) (lf 141304359002337)) (node (node (lf 10551960982613777399830) (lf 1026930676673052700) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197728441) (lf 9372081019704308629600) (lf 141300197728441) (lf 141300197728441)) (node (lf 7315742763) (lf 11006197796) (lf 7315742763) (lf 7315742763)) (lf 3408255)) (node (node (lf 128104447402149) (lf 900822191330246696) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040845519) (lf 16577429564) (lf 16040845519) (lf 16040845519)) (node (lf 1007715) (lf 1153042459476590634) (lf 1007715) (lf 1007715)) (lf 109964250415148))) (node (node (node (lf 13356032135) (lf 1135030260728823904) (lf 13356032135) (lf 13356032135)) (node (lf 2023609) (lf 6862999539014284247086) (lf 2023609) (lf 2023609)) (node (lf 53332690001999) (lf 7674584199774221926408) (lf 53332690001999) (lf 53332690001999)) (lf 139105067180253)) (node (node (lf 10268893331) (lf 9371657643955939688476) (lf 10268893331) (lf 10268893331)) (node (lf 4575080794195117834268) (lf 1144024269400817728) (lf 4575080794195117834268) (lf 4575080794195117834268)) (node (lf 1062977070778040484) (lf 8781650055176219508748) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 141303419248833)) (node (node (lf 15235080355) (lf 8486529180390187106332) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489772093634) (lf 1112503466297262088) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104127639725) (lf 15838576682) (lf 139104127639725) (lf 139104127639725)) (lf 131954482806808)) (node (node (lf 1417261) (lf 1135017068535447592) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 108863664209962) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056518695862450) (lf 9445777909713082318918) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 878304193998700596))) (node (node (node (lf 221195) (lf 1135043458626453624) (lf 221195) (lf 221195)) (node (lf 4362543129) (lf 131954818531374) (lf 4362543129) (lf 4362543129)) (node (lf 140202699514015) (lf 639588115719241740) (lf 140202699514015) (lf 140202699514015)) (lf 9445872513899808129212)) (node (node (lf 32437539397651) (lf 900814493943431196) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100905971885) (lf 16107864264) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394278) (lf 140747018862606) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391797)) (node (node (lf 95119098552453) (lf 900822190659158046) (lf 95119098552453) (lf 95119098552453)) (node (lf 876623) (lf 1112492471449255948) (lf 876623) (lf 876623)) (node (lf 132507192090799) (lf 130855172161606) (lf 132507192090799) (lf 132507192090799)) (lf 1116999920441557020)) (node (node (lf 103915460010125) (lf 1117024660258488360) (lf 103915460010125) (lf 103915460010125)) (node (lf 118211661586583) (lf 1153057307581481030) (lf 118211661586583) (lf 118211661586583)) (lf 16443547829) (lf 1135014320964337722)))) (node (node (node (node (lf 1597573) (lf 125357748936804) (lf 1597573) (lf 1597573)) (node (lf 3154485289) (lf 900825490133614636) (lf 3154485289) (lf 3154485289)) (node (lf 14832853147) (lf 7305541231908302716936) (lf 14832853147) (lf 14832853147)) (lf 2056315)) (node (node (lf 10671480967) (lf 1080958478769815576) (lf 10671480967) (lf 10671480967)) (node (lf 138001528627387) (lf 8265006135112823734324) (lf 138001528627387) (lf 138001528627387)) (node (lf 141302345490641) (lf 129751768203276) (lf 141302345490641) (lf 141302345490641)) (lf 70927023841401)) (node (node (lf 103914386186381) (lf 1080966175619760156) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953575599) (lf 1008923978503028822) (lf 12953575599) (lf 12953575599)) (node (lf 132506789388457) (lf 108861986488346) (lf 132506789388457) (lf 132506789388457)) (lf 3539303)) (node (node (lf 15503515811) (lf 8486285992607378423848) (lf 15503515811) (lf 15503515811)) (node (lf 7449731143) (lf 1044933529370951694) (lf 7449731143) (lf 7449731143)) (node (lf 141303419363561) (lf 140753461313646) (lf 141303419363561) (lf 141303419363561)) (lf 1008913530189774888))) (node (node (node (lf 1105927) (lf 1008923977362178134) (lf 1105927) (lf 1105927)) (node (lf 103916265447589) (lf 1117009267364134956) (lf 103916265447589) (lf 103916265447589)) (node (lf 121510733455517) (lf 7674539163777948139528) (lf 121510733455517) (lf 121510733455517)) (lf 70926889492541)) (node (node (lf 14161207443) (lf 1144024266716463128) (lf 14161207443) (lf 14161207443)) (node (lf 68723570860077) (lf 9371810782835944980538) (lf 68723570860077) (lf 68723570860077)) (node (lf 59930430971941) (lf 8191246158425383026700) (lf 59930430971941) (lf 59930430971941)) (lf 141304358904033)) (node (node (lf 122606218076303) (lf 1144024266984898588) (lf 122606218076303) (lf 122606218076303)) (node (lf 140750441922748) (lf 1144046262183510118) (lf 140750441922748) (lf 140750441922748)) (node (lf 16846266603) (lf 120957285662756) (lf 16846266603) (lf 16846266603)) (lf 878294296514854936)) (node (node (lf 828755251310133384) (lf 900825489865179176) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 6443114574) (lf 15570722920) (lf 6443114574) (lf 6443114574)) (node (lf 2007267) (lf 8560280145480326545468) (lf 2007267) (lf 2007267)) (lf 1026927928967725100))) (node (node (node (lf 2684428294) (lf 1035953271707844708) (lf 2684428294) (lf 2684428294)) (node (lf 1564839) (lf 9297969756748374245422) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 999873890375516168) (lf 69825364451359) (lf 69825364451359)) (lf 141304224719069)) (node (node (lf 14429642899) (lf 7084306414808068325404) (lf 14429642899) (lf 14429642899)) (node (lf 103916399665325) (lf 9150593972437638709312) (lf 103916399665325) (lf 103916399665325)) (node (lf 1892455) (lf 84671925010446) (lf 1892455) (lf 1892455)) (lf 9482770506746634698944)) (node (node (lf 55528357437477) (lf 1080990364875931676) (lf 55528357437477) (lf 55528357437477)) (node (lf 8486466157489704943750) (lf 1112516660436992008) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104127590573) (lf 114361826410556) (lf 139104127590573) (lf 139104127590573)) (lf 878294296783290396)) (node (node (lf 7315234859) (lf 1135023665605214248) (lf 7315234859) (lf 7315234859)) (node (lf 14430134419) (lf 120958292295722) (lf 14430134419) (lf 14430134419)) (node (lf 8121131061) (lf 9445732879214366670928) (lf 8121131061) (lf 8121131061)) (lf 1008913530995081268))) (node (node (node (lf 1269899) (lf 5829873772398985314328) (lf 1269899) (lf 1269899)) (node (lf 12953526453) (lf 131955623837742) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 8190993956846249820172) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 70927023726687)) (node (node (lf 6862900449933387776138) (lf 9150359765465805717532) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9298023808194401697964) (lf 1117010368754810966) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1908841) (lf 9445471634152094990350) (lf 1908841) (lf 1908841)) (lf 3473719)) (node (node (lf 99517413499013) (lf 8486511167091189219358) (lf 99517413499013) (lf 99517413499013)) (node (lf 1695939) (lf 1112510063635562508) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 127557308317776) (lf 140203907735727) (lf 140203907735727)) (lf 878296495940796446)) (node (node (lf 103365704188044) (lf 6862972516317008347180) (lf 103365704188044) (lf 103365704188044)) (node (lf 1108003719927611542) (lf 1112516665268830288) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 974951) (lf 963877535526600768)))) (node (node (node (node (lf 1597575) (lf 136352865214584) (lf 1597575) (lf 1597575)) (node (lf 3087368232) (lf 9298023798844391161900) (lf 3087368232) (lf 3087368232)) (node (lf 14698569883) (lf 8559919828922833928200) (lf 14698569883) (lf 14698569883)) (lf 17114833147)) (node (node (lf 7600842271574514024582) (lf 7896017195049270280216) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9224227824150620029082) (lf 9371810779537410097204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564942032) (lf 8707601870102859120652) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023808577)) (node (node (lf 103364630364300) (lf 954868684588318748) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819325087) (lf 8412724221582542372950) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803273) (lf 127553684439066) (lf 136905372803273) (lf 136905372803273)) (lf 3449251)) (node (node (lf 8486285992611741450374) (lf 6862999535715749363752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7449731087) (lf 12013748250) (lf 7449731087) (lf 7449731087)) (node (lf 132507057856721) (lf 8117414159328276348964) (lf 132507057856721) (lf 132507057856721)) (lf 1135014319756378152))) (node (node (node (lf 9597689991) (lf 1135024766928781398) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675520925874) (lf 9150593961442522431532) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 139103322218653) (lf 108860778528776) (lf 139103322218653) (lf 139103322218653)) (lf 114852675792889672658419772)) (node (node (lf 1879244818) (lf 1117009266021957656) (lf 1879244818) (lf 1879244818)) (node (lf 68723839311925) (lf 8486511182484352008250) (lf 68723839311925) (lf 68723839311925)) (node (lf 130307766132963) (lf 8191291194421656813580) (lf 130307766132963) (lf 130307766132963)) (lf 141304224751841)) (node (node (lf 999886538786652302) (lf 1080981568782778396) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 806229004821676040) (lf 1728707) (lf 1728707)) (node (lf 1941613) (lf 130852890460196) (lf 1941613) (lf 1941613)) (lf 878304192119652376)) (node (node (lf 1044936279962452104) (lf 9150449844055423057960) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 786513) (lf 98417296883748) (lf 786513) (lf 786513)) (node (lf 2023635) (lf 8560226107782356140102) (lf 2023635) (lf 2023635)) (lf 878307492130979886))) (node (node (node (lf 11342520455) (lf 1117019164512288870) (lf 11342520455) (lf 11342520455)) (node (lf 2023591) (lf 900825490267832366) (lf 2023591) (lf 2023591)) (node (lf 140202833862871) (lf 8191291192222633558024) (lf 140202833862871) (lf 140202833862871)) (lf 141304224522429)) (node (node (lf 1253401) (lf 8412471988117571960860) (lf 1253401) (lf 1253401)) (node (lf 139100906021037) (lf 9298185939426093072448) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214755541699262988326) (lf 103363622961166) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3383707)) (node (node (lf 450388552992464930) (lf 9372062967922403770396) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 128107132035209) (lf 806222408020246540) (lf 128107132035209) (lf 128107132035209)) (node (lf 1135037413930598572) (lf 129754989428796) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 109964250284060)) (node (node (lf 59926403964941) (lf 1080987067146305576) (lf 59926403964941) (lf 59926403964941)) (node (lf 14765695186) (lf 1112510066856788028) (lf 14765695186) (lf 14765695186)) (lf 16980582645) (lf 1135014320561684532))) (node (node (node (lf 24191134965770) (lf 954848893110288408) (lf 24191134965770) (lf 24191134965770)) (node (lf 12953526441) (lf 9298167915131978907694) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 84671790792716) (lf 6510338141) (lf 6510338141)) (lf 141304358985967)) (node (node (lf 8043618172539877081226) (lf 8264925057125391384604) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9298023808193998979228) (lf 1135030264822464608) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 66527500738601) (lf 8560181040999756775438) (lf 66527500738601) (lf 66527500738601)) (lf 3506491)) (node (node (lf 8412526040113757855906) (lf 6862963506918730334248) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1794243) (lf 1071955127001006092) (lf 1794243) (lf 1794243)) (node (lf 140203773452495) (lf 122060555403356) (lf 140203773452495) (lf 140203773452495)) (lf 878307491057238046)) (node (node (lf 1062952877763625100) (lf 8486285994806401679404) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510272537) (lf 1071984266676387944) (lf 6510272537) (lf 6510272537)) (lf 2023655) (lf 1035935129564659776))))) (node (node (node (node (node (lf 286727) (lf 1135012668542779456) (lf 286727) (lf 286727)) (node (lf 131403384938639) (lf 9150395803058917769260) (lf 131403384938639) (lf 131403384938639)) (node (lf 1794139) (lf 1112519965682810988) (lf 1794139) (lf 1794139)) (lf 141303956283625)) (node (node (lf 95118293049477) (lf 7895918115857467949080) (lf 95118293049477) (lf 95118293049477)) (node (lf 16711622809) (lf 9298276001523035996206) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329681) (lf 9395585036) (lf 70925010329681) (lf 70925010329681)) (lf 140203773386943)) (node (node (lf 33537051025421) (lf 1080962877084827676) (lf 33537051025421) (lf 33537051025421)) (node (lf 8523358271) (lf 1144039663100477540) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659625) (lf 8191291195521168441358) (lf 128108608659625) (lf 128108608659625)) (lf 3514795)) (node (node (lf 1368103) (lf 1080958479843557416) (lf 1368103) (lf 1368103)) (node (lf 1053962173398139018) (lf 806234502782550030) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 8855513644349823500462) (lf 129757271130206) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1144021518340046878))) (node (node (node (lf 1597587) (lf 125358554243172) (lf 1597587) (lf 1597587)) (node (lf 1482931) (lf 1035937877001551916) (lf 1482931) (lf 1482931)) (node (lf 68176164135002) (lf 639585916695986184) (lf 68176164135002) (lf 68176164135002)) (lf 17114816731)) (node (node (lf 9530605704) (lf 9150422813661565763608) (lf 9530605704) (lf 9530605704)) (node (lf 35738222026797) (lf 9298167918430513791028) (lf 35738222026797) (lf 35738222026797)) (node (lf 15772459235) (lf 1152998479011069964) (lf 15772459235) (lf 15772459235)) (lf 70926620958785)) (node (node (lf 120958896808076) (lf 9298023790048298139676) (lf 120958896808076) (lf 120958896808076)) (node (lf 1581121) (lf 1144046261780856928) (lf 1581121) (lf 1581121)) (node (lf 9150634525732254580904) (lf 936833390257455130) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3416479)) (node (node (lf 7046766601) (lf 1080962877890134056) (lf 7046766601) (lf 7046766601)) (node (lf 14966972615) (lf 1466410) (lf 14966972615) (lf 14966972615)) (node (lf 1153054011731804368) (lf 990906273405468714) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 864785695783780396))) (node (node (node (lf 11208351879) (lf 131956429316192) (lf 11208351879) (lf 11208351879)) (node (lf 1564857) (lf 9298276000423524368428) (lf 1564857) (lf 1564857)) (node (lf 1135028616763703452) (lf 129751499767816) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 141304224768237)) (node (node (lf 5838675991) (lf 7895918118056491204636) (lf 5838675991) (lf 5838675991)) (node (lf 68723570810925) (lf 131954818678848) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081079461) (lf 8781641047976964751372) (lf 134706081079461) (lf 134706081079461)) (lf 141303956250849)) (node (node (lf 2885984291) (lf 9150593952646429409308) (lf 2885984291) (lf 2885984291)) (node (lf 127008023060679) (lf 891811141637423112) (lf 127008023060679) (lf 127008023060679)) (node (lf 139104396091627) (lf 14764703786) (lf 139104396091627) (lf 139104396091627)) (lf 1008913529116033048)) (node (node (lf 3910916933401425756170) (lf 1035937876733116456) (lf 3910916933401425756170) (lf 3910916933401425756170)) (node (lf 16174948553) (lf 1071955128611618852) (lf 16174948553) (lf 16174948553)) (node (lf 1859795) (lf 8560289158177139441734) (lf 1859795) (lf 1859795)) (lf 131954482987054))) (node (node (node (lf 7379454317793297612932) (lf 138554572824700) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 3825639465) (lf 1008916279371497518) (lf 3825639465) (lf 3825639465)) (node (lf 122610245099679) (lf 9445777875628221857800) (lf 122610245099679) (lf 122610245099679)) (lf 9445872513900345131228)) (node (node (lf 101165338640520) (lf 6641602571436743295004) (lf 101165338640520) (lf 101165338640520)) (node (lf 139101174472877) (lf 9298276011418640646208) (lf 139101174472877) (lf 139101174472877)) (node (lf 131407143526599) (lf 127552879132686) (lf 131407143526599) (lf 131407143526599)) (lf 3457321)) (node (node (lf 125905692565667) (lf 6862999530218191224862) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044949476249747592) (lf 98415686270988) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 567514583058202670) (lf 122059079008326) (lf 567514583058202670) (lf 567514583058202670)) (lf 1026927927893983260)) (node (node (lf 7315365933) (lf 9150611973642008690728) (lf 7315365933) (lf 7315365933)) (node (lf 1761367) (lf 1112511167039520838) (lf 1761367) (lf 1761367)) (lf 16980549845) (lf 1008913531397734458)))) (node (node (node (node (lf 1138821) (lf 14228717763) (lf 1138821) (lf 1138821)) (node (lf 130853629116558) (lf 1080966176693501996) (lf 130853629116558) (lf 130853629116558)) (node (lf 14967087323) (lf 6051162634893771505672) (lf 14967087323) (lf 14967087323)) (lf 1153058410315284664)) (node (node (lf 351306060709052422) (lf 8264898033328603856920) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 94905178124558541550665770) (lf 8486340042399976734772) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8657838161) (lf 120955675049996) (lf 8657838161) (lf 8657838161)) (lf 9445881518900173848766)) (node (node (lf 6241361933) (lf 900822190524940316) (lf 6241361933) (lf 6241361933)) (node (lf 8523341871) (lf 139654084493438) (lf 8523341871) (lf 8523341871)) (node (lf 136904835915977) (lf 90170288537626) (lf 136904835915977) (lf 136904835915977)) (lf 3359079)) (node (node (lf 11342766243) (lf 900815594260381736) (lf 11342766243) (lf 11342766243)) (node (lf 7449747535) (lf 1112497969141694478) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107241) (lf 140753058660456) (lf 132507192107241) (lf 132507192107241)) (lf 109964250382376))) (node (node (node (lf 11074084997) (lf 136353670520952) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 963886880033259564) (lf 1482805) (lf 1482805)) (node (lf 68176164134940) (lf 8559928836122088685576) (lf 68176164134940) (lf 68176164134940)) (lf 9372081034554964132026)) (node (node (lf 13959790728) (lf 1008916277895102488) (lf 13959790728) (lf 13959790728)) (node (lf 33539064504349) (lf 8265006138411358617658) (lf 33539064504349) (lf 33539064504349)) (node (lf 8634112179769926238370) (lf 8781496932788888633356) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 141304359002305)) (node (node (lf 10551960982613777367054) (lf 131954818383900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 106115624304824) (lf 1080990369707769956) (lf 106115624304824) (lf 106115624304824)) (node (lf 7449960491) (lf 103365099356196) (lf 7449960491) (lf 7449960491)) (lf 3539327)) (node (node (lf 101716168319113) (lf 8412553059507934543912) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966972559) (lf 16577511494) (lf 14966972559) (lf 14966972559)) (node (lf 1007667) (lf 1044957166320730154) (lf 1007667) (lf 1007667)) (lf 116561320181804))) (node (node (node (lf 1122313) (lf 1135030264486920288) (lf 1122313) (lf 1122313)) (node (lf 1564851) (lf 7084360467899201519662) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 8117306057544056471560) (lf 69825498701911) (lf 69825498701911)) (lf 139105067180221)) (node (node (lf 10671562903) (lf 6346436651858344083484) (lf 10671562903) (lf 10671562903)) (node (lf 106115557187765) (lf 8412724209487914467392) (lf 106115557187765) (lf 106115557187765)) (node (lf 1099005867797004452) (lf 9445732841830971326476) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 9482770506747171700960)) (node (node (lf 1017911383462019235) (lf 1080989265364287516) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 7896134315035445444742) (lf 990890333439754248) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091621) (lf 15972810794) (lf 139104396091621) (lf 139104396091621)) (lf 1116999920173121560)) (node (node (lf 3020251173) (lf 1144024267790204968) (lf 3020251173) (lf 3020251173)) (node (lf 14698586323) (lf 135802974158890) (lf 14698586323) (lf 14698586323)) (node (lf 2007157) (lf 8191345275000580702288) (lf 2007157) (lf 2007157)) (lf 878307492533633076))) (node (node (node (lf 352267) (lf 1144050654123114616) (lf 352267) (lf 352267)) (node (lf 8120705081) (lf 1117002670428586030) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161194702) (lf 6936615359831718608908) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9335178535360133824700)) (node (node (lf 3320549056651515281418) (lf 8264916049926136627228) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 139100905971869) (lf 139652205445246) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076843046387410583718) (lf 6936714440123032567822) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3473717)) (node (node (lf 125905692598437) (lf 131954818400286) (lf 125905692598437) (lf 125905692598437)) (node (lf 647179) (lf 891811141905858572) (lf 647179) (lf 647179)) (node (lf 140203907735783) (lf 140750776959046) (lf 140203907735783) (lf 140203907735783)) (lf 1135014318951071772)) (node (node (lf 130304812884133) (lf 9298275998224501112872) (lf 130304812884133) (lf 130304812884133)) (node (lf 122609976533143) (lf 990906279244038224) (lf 122609976533143) (lf 122609976533143)) (lf 16443416757) (lf 1144021520219095098)))) (node (node (node (node (lf 1138823) (lf 126457260564582) (lf 1138823) (lf 1138823)) (node (lf 4362461229) (lf 8265006130714777223212) (lf 4362461229) (lf 4362461229)) (node (lf 14967070931) (lf 7674476113383164837896) (lf 14967070931) (lf 14967070931)) (lf 8523849851)) (node (node (lf 11745222791) (lf 6862972505321892069400) (lf 11745222791) (lf 11745222791)) (node (lf 138001394393243) (lf 8412580087702768582708) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345474257) (lf 130851279847436) (lf 141302345474257) (lf 141302345474257)) (lf 70927023841377)) (node (node (lf 121506572230797) (lf 9150422815860589019164) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953575583) (lf 1117010369560117334) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899593) (lf 114359544709146) (lf 136904835899593) (lf 136904835899593)) (lf 3482023)) (node (node (lf 11745419399) (lf 9150368779262130241576) (lf 11745419399) (lf 11745419399)) (node (lf 5302181903) (lf 1062947927880466446) (lf 5302181903) (lf 5302181903)) (node (lf 132507192074449) (lf 846766893926006820) (lf 132507192074449) (lf 132507192074449)) (lf 1026927928699289640))) (node (node (node (lf 1006706695) (lf 1026938375871692886) (lf 1006706695) (lf 1006706695)) (node (lf 134702859460773) (lf 8412724198492798189612) (lf 134702859460773) (lf 134702859460773)) (node (lf 139103053766813) (lf 90169080578056) (lf 139103053766813) (lf 139103053766813)) (lf 70926889361469)) (node (node (lf 14161240211) (lf 963886878691082264) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860061) (lf 1135017069743407162) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 8560181039900245147660) (lf 7047258149) (lf 7047258149)) (lf 141304358904001)) (node (node (lf 122606218043535) (lf 1008922875233304604) (lf 122606218043535) (lf 122606218043535)) (node (lf 140750441922744) (lf 1144050660901109880) (lf 140750441922744) (lf 140750441922744)) (node (lf 16040943843) (lf 122056797306916) (lf 16040943843) (lf 16040943843)) (lf 878296495538143256)) (node (node (lf 1044936279962468516) (lf 8265006128515753967656) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 663630) (lf 15839158380) (lf 663630) (lf 663630)) (node (lf 2007251) (lf 8781713131959281877052) (lf 2007251) (lf 2007251)) (lf 131954482970668))) (node (node (node (lf 21991843241990) (lf 131956697751652) (lf 21991843241990) (lf 21991843241990)) (node (lf 1564823) (lf 7084387489496965791790) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 1152996279987814408) (lf 69825364418591) (lf 69825364418591)) (lf 141304224719037)) (node (node (lf 14429708439) (lf 900812294920142876) (lf 14429708439) (lf 14429708439)) (node (lf 103916399665309) (lf 9298167925027583557696) (lf 103916399665309) (lf 103916399665309)) (node (lf 61029942616135) (lf 8117261024846317568014) (lf 61029942616135) (lf 61029942616135)) (lf 9482770504547611443392)) (node (node (lf 55528894308389) (lf 9150620974244193681436) (lf 55528894308389) (lf 55528894308389)) (node (lf 128107132035271) (lf 1062947927477813256) (lf 128107132035271) (lf 128107132035271)) (node (lf 1135039063399416036) (lf 120958896275516) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 878297595318222876)) (node (node (lf 33538124898341) (lf 8265105207707556298792) (lf 33538124898341) (lf 33538124898341)) (node (lf 14698569875) (lf 127555362160682) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 9445732885811436437596) (lf 8389566565) (lf 8389566565)) (lf 1026927929504596020))) (node (node (node (lf 1155085) (lf 6862891440528599253016) (lf 1155085) (lf 1155085)) (node (lf 12416622761) (lf 1135023666007867438) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918370892693662) (lf 8559928838321111941132) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 115457138711704186634747966)) (node (node (lf 8043492070650799079562) (lf 9297933718055750565916) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9298023808194401697948) (lf 1144031966519083094) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 66527500755045) (lf 936826793187688462) (lf 66527500755045) (lf 66527500755045)) (lf 3522871)) (node (node (lf 125906229502117) (lf 9150611968144450551838) (lf 125906229502117) (lf 125906229502117)) (node (lf 1794255) (lf 1044933529236733964) (lf 1794255) (lf 1794255)) (node (lf 132507191861423) (lf 129756331606096) (lf 132507191861423) (lf 132507191861423)) (lf 783713205909569566)) (node (node (lf 129754989961380) (lf 900815594528817196) (lf 129754989961380) (lf 129754989961380)) (node (lf 1108007568553853078) (lf 1062963873282097232) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 974935) (lf 1008911878976176192)))) (node (node (node (node (lf 1204363) (lf 138551888470140) (lf 1204363) (lf 1204363)) (node (lf 4295344172) (lf 9371810775139363586092) (lf 4295344172) (lf 4295344172)) (node (lf 16846119067) (lf 8707493781512778776584) (lf 16846119067) (lf 16846119067)) (lf 16980599019)) (node (node (lf 9597722761) (lf 900822190256504856) (lf 9597722761) (lf 9597722761)) (node (lf 1126003273486450842) (lf 1135017069340753972) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 140752589668560) (lf 846753699786473484) (lf 140752589668560) (lf 140752589668560)) (lf 70927023611969)) (node (node (lf 120956816408716) (lf 7896071240443822080028) (lf 120956816408716) (lf 120956816408716)) (node (lf 17114325179) (lf 9150612004428334268512) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803241) (lf 129752707727386) (lf 136905372803241) (lf 136905372803241)) (lf 3473785)) (node (node (lf 1384489) (lf 7084360464600666636328) (lf 1384489) (lf 1384489)) (node (lf 14027448519) (lf 1112497969947000858) (lf 14027448519) (lf 14027448519)) (node (lf 141303419347153) (lf 8707800041680603316260) (lf 141303419347153) (lf 141303419347153)) (lf 1144021519011135528))) (node (node (node (lf 10134560903) (lf 1144031966183538774) (lf 10134560903) (lf 10134560903)) (node (lf 1098979476296319140) (lf 9298167914032467279916) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 139103053717661) (lf 114358336749576) (lf 139103053717661) (lf 139103053717661)) (lf 114852675792889672658288700)) (node (node (lf 3489857554) (lf 8412724187497681911832) (lf 3489857554) (lf 3489857554)) (node (lf 35738221912093) (lf 9150593969139103825978) (lf 35738221912093) (lf 35738221912093)) (node (lf 130307497681061) (lf 8560226075896518934540) (lf 130307497681061) (lf 130307497681061)) (lf 141304224751809)) (node (node (lf 999903581552459926) (lf 9371909845535072895004) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1859779) (lf 12013600776) (lf 1859779) (lf 1859779)) (node (lf 68726792429613) (lf 140748495257636) (lf 68726792429613) (lf 68726792429613)) (lf 878307490654584856)) (node (node (lf 32438747504683) (lf 9298023796645367906344) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448521) (lf 846775147242684452) (lf 14027448521) (lf 14027448521)) (node (lf 2023603) (lf 8781587036667273412678) (lf 2023603) (lf 2023603)) (lf 109962840858670))) (node (node (node (lf 11342651529) (lf 1135033563021803622) (lf 11342651529) (lf 11342651529)) (node (lf 2023575) (lf 8265006131814288850990) (lf 2023575) (lf 2023575)) (node (lf 123710025162911) (lf 8560226073697495678984) (lf 123710025162911) (lf 123710025162911)) (lf 139104664527069)) (node (node (lf 204809) (lf 8486258964412544385052) (lf 204809) (lf 204809)) (node (lf 106115557138605) (lf 9298194946625347829824) (lf 106115557138605) (lf 106115557138605)) (node (lf 131407277777123) (lf 108861181181966) (lf 131407277777123) (lf 131407277777123)) (lf 3440927)) (node (node (lf 95119098552483) (lf 9372080982320913285148) (lf 95119098552483) (lf 95119098552483)) (node (lf 127557309112518) (lf 1112467182681440268) (lf 127557309112518) (lf 127557309112518)) (node (lf 1135039063399366828) (lf 130854501072956) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 116561320050716)) (node (node (lf 4094009381) (lf 9150593959243499175976) (lf 4094009381) (lf 4094009381)) (node (lf 134155184283858) (lf 1071960077420576828) (lf 134155184283858) (lf 134155184283858)) (lf 16712114405) (lf 1144021519816441908))) (node (node (node (lf 24191134965770) (lf 7895909108658213191704) (lf 24191134965770) (lf 24191134965770)) (node (lf 12953526425) (lf 9371954891426951331886) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051153) (lf 6936669403027247153164) (lf 53332690051153) (lf 53332690051153)) (lf 141304358887647)) (node (node (lf 1286173) (lf 6862999529118679597084) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 1144037464077221984) (lf 1564735) (lf 1564735)) (node (lf 65977744916520) (lf 8707754993589701623822) (lf 65977744916520) (lf 65977744916520)) (lf 3522875)) (node (node (lf 8412490009117514285188) (lf 7084324435803647606824) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1925315) (lf 1153019920293822476) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 127558113624156) (lf 140203773452463) (lf 140203773452463)) (lf 109964250300446)) (node (node (lf 1433647) (lf 1080959579623637036) (lf 1433647) (lf 1433647)) (node (lf 8120885273) (lf 1112519965414375528) (lf 8120885273) (lf 8120885273)) (lf 2023639) (lf 131954281373760))))) (node (node (node (node (node (lf 286739) (lf 1135014321366990912) (lf 286739) (lf 286739)) (node (lf 131404458745999) (lf 9297969755648862617644) (lf 131404458745999) (lf 131404458745999)) (node (lf 6376104027) (lf 1153051258992459884) (lf 6376104027) (lf 6376104027)) (lf 141303956185273)) (node (node (lf 774704907278172292) (lf 6641584554839210524696) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 9150449853405299277976) (lf 7084387492795500675124) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 6510321745) (lf 103363488743436) (lf 6510321745) (lf 6510321745)) (lf 9445881521099734106334)) (node (node (lf 51129237069837) (lf 9150395794262824747036) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228341791) (lf 131956832010342) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803303) (lf 8560226076996030562318) (lf 136905372803303) (lf 136905372803303)) (lf 3375461)) (node (node (lf 3154452519) (lf 9150359772062875484200) (lf 3154452519) (lf 3154452519)) (node (lf 1695823) (lf 98415820488718) (lf 1695823) (lf 1695823)) (node (lf 9372026984762365821102) (lf 130856782774366) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 878296496611885096))) (node (node (node (lf 1597603) (lf 126458065870950) (lf 1597603) (lf 1597603)) (node (lf 1532083) (lf 131954818514988) (lf 1532083) (lf 1532083)) (node (lf 52782799994908) (lf 6936615357632695353352) (lf 52782799994908) (lf 52782799994908)) (lf 17114816699)) (node (node (lf 114358739894408) (lf 9297996766251510611992) (lf 114358739894408) (lf 114358739894408)) (node (lf 35738222026781) (lf 9150611980239078457396) (lf 35738222026781) (lf 35738222026781)) (node (lf 15772475619) (lf 7305757406889440149516) (lf 15772475619) (lf 15772475619)) (lf 141304359002361)) (node (node (lf 1302559) (lf 963880281889751068) (lf 1302559) (lf 1302559)) (node (lf 8657575997) (lf 9298276029010826690656) (lf 8657575997) (lf 8657575997)) (node (lf 1925227) (lf 8560181047596826542106) (lf 1925227) (lf 1925227)) (lf 3359103)) (node (node (lf 89464347826474012186542088) (lf 9297969753449839362088) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 16040714439) (lf 2023466) (lf 16040714439) (lf 16040714439)) (node (lf 1153054011597586640) (lf 999913472794427434) (lf 1153054011597586640) (lf 1153054011597586640)) (lf 878307491996762156))) (node (node (node (lf 13355835527) (lf 1117015862219309152) (lf 13355835527) (lf 13355835527)) (node (lf 1515687) (lf 9372062976718496792620) (lf 1515687) (lf 1515687)) (node (lf 1135030266232471708) (lf 130851011411976) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 141304224768221)) (node (node (lf 2080563207) (lf 8264852999531353325596) (lf 2080563207) (lf 2080563207)) (node (lf 68723570810909) (lf 1117002671636545600) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611234) (lf 9445723834631716569100) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 141303956250817)) (node (node (lf 11208532131) (lf 9298167905236374257692) (lf 11208532131) (lf 11208532131)) (node (lf 127008023109831) (lf 1112497968739041288) (lf 127008023109831) (lf 127008023109831)) (node (lf 132507057873069) (lf 14898937898) (lf 132507057873069) (lf 132507057873069)) (lf 1026927927625547800)) (node (node (lf 3910970977696533012490) (lf 131954818482216) (lf 3910970977696533012490) (lf 3910970977696533012490)) (node (lf 16175079633) (lf 1153019921904435236) (lf 16175079633) (lf 16175079633)) (node (lf 1859763) (lf 8781650087062056714310) (lf 1859763) (lf 1859763)) (lf 1116999921649516590))) (node (node (node (lf 106507) (lf 139654084452478) (lf 106507) (lf 106507)) (node (lf 8120639541) (lf 1026930677881012270) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612319) (lf 78074720927756) (lf 140202699612319) (lf 140202699612319)) (lf 9445872513900345131196)) (node (node (lf 12349284488) (lf 6862963500321660567580) (lf 12349284488) (lf 12349284488)) (node (lf 139101174472861) (lf 9372062987713613070400) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143297191) (lf 129751902421006) (lf 131407143297191) (lf 131407143297191)) (lf 3522857)) (node (node (lf 125906229436579) (lf 8264952079822667284510) (lf 125906229436579) (lf 125906229436579)) (node (lf 127557309112456) (lf 135799081615372) (lf 127557309112456) (lf 127557309112456)) (node (lf 132507192090855) (lf 127556637229126) (lf 132507192090855) (lf 132507192090855)) (lf 131954482839580)) (node (node (lf 7315234829) (lf 9371972902526925963304) (lf 7315234829) (lf 7315234829)) (node (lf 6376054855) (lf 1062958375723958342) (lf 6376054855) (lf 6376054855)) (lf 16980549813) (lf 131954483085370)))) (node (node (node (node (lf 1204357) (lf 117661167542358) (lf 1204357) (lf 1204357)) (node (lf 130854635823246) (lf 9150422824656682041388) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832853203) (lf 630578717441228808) (lf 14832853203) (lf 14832853203)) (lf 1121531563521933496)) (node (node (lf 351306061715726346) (lf 900814493674995736) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 94905178124558541550665754) (lf 9150422829054728552500) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123710025212113) (lf 122055186694156) (lf 123710025212113) (lf 123710025212113)) (lf 9408965512754617893054)) (node (node (lf 6241624093) (lf 8264979100320919928860) (lf 6241624093) (lf 6241624093)) (node (lf 8523341855) (lf 1144050658216755320) (lf 8523341855) (lf 8523341855)) (node (lf 136905372803301) (lf 10335109146) (lf 136905372803301) (lf 136905372803301)) (lf 3408231)) (node (node (lf 11745435815) (lf 8264925063722461151272) (lf 11745435815) (lf 11745435815)) (node (lf 5436465167) (lf 936847138313863182) (lf 5436465167) (lf 5436465167)) (node (lf 141303419363565) (lf 130857722298476) (lf 141303419363565) (lf 141303419363565)) (lf 116561320149032))) (node (node (node (lf 11074117765) (lf 138552693776508) (lf 11074117765) (lf 11074117765)) (node (lf 4094074917) (lf 1008922876307046444) (lf 4094074917) (lf 4094074917)) (node (lf 139103322218715) (lf 8707502788712033533960) (lf 139103322218715) (lf 139103322218715)) (lf 2072701)) (node (node (lf 221203) (lf 131954818351128) (lf 221203) (lf 221203)) (node (lf 68723570860085) (lf 9150449853951027707962) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876069) (lf 7674737324360576057356) (lf 1876069) (lf 1876069)) (lf 141304358969585)) (node (node (lf 87421577519247) (lf 1117002669220626460) (lf 87421577519247) (lf 87421577519247)) (node (lf 1153027620231151800) (lf 1117024664285020260) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16040960235) (lf 108862657576996) (lf 16040960235) (lf 16040960235)) (lf 702645114081869848)) (node (node (lf 128105521160357) (lf 9297996775047603634216) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040714383) (lf 13960110160) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 8117459208518689669180) (lf 2023669) (lf 2023669)) (lf 1008900883859898412))) (node (node (node (lf 21991843241990) (lf 1144037459983581280) (lf 21991843241990) (lf 21991843241990)) (node (lf 1466535) (lf 900818893197967406) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 936823494652805128) (lf 53332690001951) (lf 53332690001951)) (lf 139105067049149)) (node (node (lf 10268893319) (lf 6420223628153316507676) (lf 10268893319) (lf 10268893319)) (node (lf 106115557187757) (lf 8486511185782886891584) (lf 106115557187757) (lf 106115557187757)) (node (lf 1099008066820260004) (lf 8707908114877520871436) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 9482770506747171700928)) (node (node (lf 1351717) (lf 9150611967044938924060) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 1112510063367127048) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507057823917) (lf 17180917802) (lf 132507057823917) (lf 132507057823917)) (lf 1135014318682636312)) (node (node (lf 4094009387) (lf 1008922876038610984) (lf 4094009387) (lf 4094009387)) (node (lf 14295916691) (lf 114361222430762) (lf 14295916691) (lf 14295916691)) (node (lf 8389599349) (lf 9445723872015111913552) (lf 8389599349) (lf 8389599349)) (lf 109964250480692))) (node (node (node (lf 1155211) (lf 1144050657881211000) (lf 1155211) (lf 1155211)) (node (lf 8120639529) (lf 1135017068938100782) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 7674485122781442850828) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445872510601273245884)) (node (node (lf 3320675157441081655306) (lf 8412490002516081475612) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 139100905906333) (lf 1008923977697722454) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870068535266164902) (lf 7674584203072756809742) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359031)) (node (node (lf 125906229469349) (lf 1144024267119116318) (lf 125906229469349) (lf 125906229469349)) (node (lf 876635) (lf 1112497969007476748) (lf 876635) (lf 876635)) (node (lf 132507192058031) (lf 120960238452816) (lf 132507192058031) (lf 132507192058031)) (lf 1144021518205829148)) (node (node (lf 130303739076749) (lf 9372062974519473537064) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108007568553951430) (lf 999913478498795600) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 991351) (lf 109964250579008)))) (node (node (node (node (lf 1204359) (lf 16107765899) (lf 1204359) (lf 1204359)) (node (lf 4362461225) (lf 1080969475228434476) (lf 4362461225) (lf 4362461225)) (node (lf 16846151899) (lf 8117197971152999383048) (lf 16846151899) (lf 16846151899)) (lf 8389615675)) (node (node (lf 11745353871) (lf 954858788715085848) (lf 11745353871) (lf 11745353871)) (node (lf 855787295844221082) (lf 9150449850652492824628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1153045214564942032) (lf 140746884644876) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 70927023841345)) (node (node (lf 121508719730843) (lf 9297996768450533867548) (lf 121508719730843) (lf 121508719730843)) (node (lf 17114341567) (lf 1117015867118256224) (lf 17114341567) (lf 17114341567)) (node (lf 136904835899561) (lf 120956614574106) (lf 136904835899561) (lf 136904835899561)) (lf 3375481)) (node (node (lf 15503581351) (lf 9297942731852075089960) (lf 15503581351) (lf 15503581351)) (node (lf 7449862223) (lf 1071955127135223822) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363537) (lf 936838887815594020) (lf 141303419363537) (lf 141303419363537)) (lf 131954482937896))) (node (node (node (lf 4764803079) (lf 131955758227542) (lf 4764803079) (lf 4764803079)) (node (lf 846777897163571364) (lf 8486511174787770613804) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139103322218709) (lf 9127149576) (lf 139103322218709) (lf 139103322218709)) (lf 68726792364093)) (node (node (lf 945853788618670227) (lf 1008922874964869144) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 35738221977645) (lf 1144024268998164538) (lf 35738221977645) (lf 35738221977645)) (node (lf 7315693605) (lf 9445624755439914237964) (lf 7315693605) (lf 7315693605)) (lf 141304358772929)) (node (node (lf 122608365592719) (lf 1135023664799907868) (lf 122608365592719) (lf 122608365592719)) (node (lf 140750441906360) (lf 806221308240166920) (lf 140750441906360) (lf 140750441906360)) (node (lf 16846282987) (lf 127554355527716) (lf 16846282987) (lf 16846282987)) (lf 878300893584719896)) (node (node (lf 1044928033423917192) (lf 8412580081105698816040) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 6443114574) (lf 16577822828) (lf 6443114574) (lf 6443114574)) (node (lf 2007219) (lf 8117504250012521594950) (lf 2007219) (lf 2007219)) (lf 1116999921515298860))) (node (node (node (lf 2684551177) (lf 1117018065000661092) (lf 2684551177) (lf 2684551177)) (node (lf 2023615) (lf 9150422825756193669166) (lf 2023615) (lf 2023615)) (node (lf 123710025195735) (lf 8560136001704948105224) (lf 123710025195735) (lf 123710025195735)) (lf 141304224653533)) (node (node (lf 14429642887) (lf 954855490448588828) (lf 14429642887) (lf 14429642887)) (node (lf 139100906021045) (lf 9371954901322555981888) (lf 139100906021045) (lf 139100906021045)) (node (lf 108203214782563847118798918) (lf 90169483231246) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 9482761497348356702400)) (node (node (lf 55528894341157) (lf 1117024659453181980) (lf 55528894341157) (lf 55528894341157)) (node (lf 114912455614601) (lf 1071955126732570632) (lf 114912455614601) (lf 114912455614601)) (node (lf 1080994218402152620) (lf 122058407919676) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 878300893853155356)) (node (node (lf 59926403964965) (lf 8412724196293774934056) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 129754385449002) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 9445777921807710224476) (lf 8389566517) (lf 8389566517)) (lf 131954483036212))) (node (node (node (lf 1879154698) (lf 7084252369413516525592) (lf 1879154698) (lf 1879154698)) (node (lf 12416622745) (lf 8486511175887282241582) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 8707502790911056789516) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 115457138711704186634616894)) (node (node (lf 8043618172539944263818) (lf 9371720694350722990108) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9298023808194401632412) (lf 131956429357152) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 57731273498665) (lf 1062927584633110542) (lf 57731273498665) (lf 57731273498665)) (lf 3359035)) (node (node (lf 125906229436549) (lf 9150620975343705309214) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925327) (lf 1112516660705427468) (lf 1925327) (lf 1925327)) (node (lf 131407411994799) (lf 130855843250256) (lf 131407411994799) (lf 131407411994799)) (lf 878297595452440606)) (node (node (lf 129753983254668) (lf 954858790057263148) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798001593970114710) (lf 1153057308252569680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2040055) (lf 1008913531800387648)))) (node (node (node (node (lf 1335435) (lf 139651400097918) (lf 1335435) (lf 1335435)) (node (lf 4295327784) (lf 963880282963492908) (lf 4295327784) (lf 4295327784)) (node (lf 9224371956933029675162) (lf 9445363544462503018504) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 16980599003)) (node (node (lf 14026924173) (lf 7896044216647034552344) (lf 14026924173) (lf 14026924173)) (node (lf 1126004372998078618) (lf 1144024268595511348) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589652176) (lf 891789696731267084) (lf 140752589652176) (lf 140752589652176)) (lf 70926889590881)) (node (node (lf 120958896808090) (lf 8265006121918684200988) (lf 120958896808090) (lf 120958896808090)) (node (lf 12819226783) (lf 9150621011627589025888) (lf 12819226783) (lf 12819226783)) (node (lf 132506789159081) (lf 130852219371546) (lf 132506789159081) (lf 132506789159081)) (lf 3539321)) (node (node (lf 2751766537) (lf 900818892795314216) (lf 2751766537) (lf 2751766537)) (node (lf 14966989007) (lf 936847139119169562) (lf 14966989007) (lf 14966989007)) (node (lf 141303419314385) (lf 891816085010481194) (lf 141303419314385) (lf 141303419314385)) (lf 878297596391964716))) (node (node (node (lf 11208302727) (lf 1026943873429831776) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675319574692) (lf 9371954890327439704108) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1135030266232520916) (lf 120955406614536) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 114852675792889672121417788)) (node (node (lf 3489890328) (lf 8486511163792654336024) (lf 3489890328) (lf 3489890328)) (node (lf 68723839311917) (lf 9298167921729048674362) (lf 68723839311917) (lf 68723839311917)) (node (lf 134706081112293) (lf 9445669791436188024844) (lf 134706081112293) (lf 134706081112293)) (lf 141304224686305)) (node (node (lf 999903581552459918) (lf 8412724189696705167388) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1630279) (lf 806234502379896840) (lf 1630279) (lf 1630279)) (node (lf 59930498072620) (lf 12616957994) (lf 59930498072620) (lf 59930498072620)) (lf 109964250251288)) (node (node (lf 32438613270563) (lf 9371810772940340330536) (lf 32438613270563) (lf 32438613270563)) (node (lf 16174948559) (lf 891811143516471332) (lf 16174948559) (lf 16174948559)) (node (lf 2056419) (lf 9445669823322025230406) (lf 2056419) (lf 2056419)) (lf 109964250431534))) (node (node (node (lf 13490135177) (lf 1144040762276560998) (lf 13490135177) (lf 13490135177)) (node (lf 9076653869361316282518) (lf 8486367060699206123566) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202833862863) (lf 9445669789237164769288) (lf 140202833862863) (lf 140202833862863)) (lf 139104664527037)) (node (node (lf 10268885128) (lf 1080956280014962716) (lf 10268885128) (lf 10268885128)) (node (lf 106115557138589) (lf 9371981922920320254016) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108608643271) (lf 114358739402766) (lf 128108608643271) (lf 128108608643271)) (lf 3490079)) (node (node (lf 99517145063587) (lf 8264898036627138740254) (lf 99517145063587) (lf 99517145063587)) (node (lf 114362699792520) (lf 1112473779751305228) (lf 114362699792520) (lf 114362699792520)) (node (lf 1957999) (lf 140750105870396) (lf 1957999) (lf 1957999)) (lf 963856091493089308)) (node (node (lf 3020201997) (lf 9298167911833444024360) (lf 3020201997) (lf 3020201997)) (node (lf 16376307922) (lf 936857586157355078) (lf 16376307922) (lf 16376307922)) (lf 16712114389) (lf 878307492936286266))) (node (node (node (lf 10537246853) (lf 8264843990133075312664) (lf 10537246853) (lf 10537246853)) (node (lf 16711688377) (lf 9150620984139798331438) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329693) (lf 8117261023746805940236) (lf 70925010329693) (lf 70925010329693)) (lf 141304358887615)) (node (node (lf 1946378253) (lf 7084360458003596869660) (lf 1946378253) (lf 1946378253)) (node (lf 4362592315) (lf 1035953272043389028) (lf 4362592315) (lf 4362592315)) (node (lf 132506789404901) (lf 8781541969884674048014) (lf 132506789404901) (lf 132506789404901)) (lf 3408193)) (node (node (lf 8412526037914533249156) (lf 900814494748737576) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1925339) (lf 1153057303689166860) (lf 1925339) (lf 1925339)) (node (lf 140203773255855) (lf 129757136912476) (lf 140203773255855) (lf 140203773255855)) (lf 1026927928028200990)) (node (node (lf 3154468879) (lf 6862999537914772619308) (lf 3154468879) (lf 3154468879)) (node (lf 8120967193) (lf 1153049059969204328) (lf 8120967193) (lf 8120967193)) (lf 2039929) (lf 131954483134528))))) (node (node (node (node (node (lf 18692905713670) (lf 1144019867797536832) (lf 18692905713670) (lf 18692905713670)) (node (lf 104465350049934) (lf 7084387488397454164012) (lf 104465350049934) (lf 104465350049934)) (node (lf 6241869851) (lf 1153052358504087662) (lf 6241869851) (lf 6241869851)) (lf 1153058410315284712)) (node (node (lf 1171471) (lf 6862945483724127797272) (lf 1171471) (lf 1171471)) (node (lf 1531963) (lf 900822192135553076) (lf 1531963) (lf 1531963)) (node (lf 8657838173) (lf 108861046964236) (lf 8657838173) (lf 8657838173)) (lf 9445881521099734106302)) (node (node (lf 51131384569883) (lf 9297969746852769595420) (lf 51131384569883) (lf 51131384569883)) (node (lf 8523341883) (lf 1117019164847833190) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404873) (lf 8781587005880947834894) (lf 132506789404873) (lf 132506789404873)) (lf 3391845)) (node (node (lf 6912548903) (lf 6641611585233067819048) (lf 6912548903) (lf 6912548903)) (node (lf 5436465223) (lf 846775145766289422) (lf 5436465223) (lf 5436465223)) (node (lf 9372026984762097385646) (lf 140752387571806) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 878300894658461736))) (node (node (node (lf 7158066364012550996100) (lf 16107864203) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466531) (lf 1117002670294368300) (lf 1466531) (lf 1466531)) (node (lf 558499136593936412) (lf 7674485120582419595272) (lf 558499136593936412) (lf 558499136593936412)) (lf 16846250171)) (node (node (lf 13959807116) (lf 116561655562264) (lf 13959807116) (lf 13959807116)) (node (lf 68723839311931) (lf 9298185932829023305780) (lf 68723839311931) (lf 68723839311931)) (node (lf 15504007331) (lf 8117414146134136815628) (lf 15504007331) (lf 15504007331)) (lf 141304359002353)) (node (node (lf 52228882915343) (lf 1008916278163537948) (lf 52228882915343) (lf 52228882915343)) (node (lf 11806492703664705601592) (lf 9372063005305799114848) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7449976939) (lf 9445624763136495632410) (lf 7449976939) (lf 7449976939)) (lf 3383707)) (node (node (lf 92919941079177) (lf 7084387486198430908456) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893165199) (lf 12617932860) (lf 13893165199) (lf 13893165199)) (node (lf 1007733) (lf 999920069864292394) (lf 1007733) (lf 1007733)) (lf 109962706640940))) (node (node (node (lf 13355901063) (lf 1117015865977405536) (lf 13355901063) (lf 13355901063)) (node (lf 1515671) (lf 9372080991117006307372) (lf 1515671) (lf 1515671)) (node (lf 1826911) (lf 140746616209416) (lf 1826911) (lf 1826911)) (lf 141304224768189)) (node (node (lf 5838725143) (lf 9150296715071022415900) (lf 5838725143) (lf 5838725143)) (node (lf 68723570745373) (lf 1135017070146060352) (lf 68723570745373) (lf 68723570745373)) (node (lf 9003074085041039229092) (lf 8560289126291302236172) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 141303956119745)) (node (node (lf 15235063971) (lf 9371954881531346681884) (lf 15235063971) (lf 15235063971)) (node (lf 127008023044231) (lf 936847137911209992) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104127639781) (lf 15570108458) (lf 139104127639781) (lf 139104127639781)) (lf 1035935126880305176)) (node (node (lf 3910970976596954202122) (lf 1117002670025932840) (lf 3910970976596954202122) (lf 3910970976596954202122)) (node (lf 1080987069898670280) (lf 103366105989162) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1728691) (lf 9445732873716808532038) (lf 1728691) (lf 1728691)) (lf 1135014320159031342))) (node (node (node (lf 122891) (lf 1135043454868357240) (lf 122891) (lf 122891)) (node (lf 4362543145) (lf 1035937877135769646) (lf 4362543145) (lf 4362543145)) (node (lf 140202699579551) (lf 6051171644292049518604) (lf 140202699579551) (lf 140202699579551)) (lf 9445872513900345000124)) (node (node (lf 32437673631771) (lf 7084324429206577840156) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996946589) (lf 9372081002112122585152) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870068535266394310) (lf 130851414065166) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3375413)) (node (node (lf 99517413531813) (lf 9150395795362336374814) (lf 99517413531813) (lf 99517413531813)) (node (lf 745551) (lf 846775145632071692) (lf 745551) (lf 745551)) (node (lf 140203907735787) (lf 129755660517446) (lf 140203907735787) (lf 140203907735787)) (lf 1116978478823964700)) (node (node (lf 59927477723149) (lf 1080990365681238056) (lf 59927477723149) (lf 59927477723149)) (node (lf 122609976631495) (lf 1071965574978715718) (lf 122609976631495) (lf 122609976631495)) (lf 16443547861) (lf 1116999922454822970)))) (node (node (node (node (lf 1335429) (lf 123158725681248) (lf 1335429) (lf 1335429)) (node (lf 1071961176664227982) (lf 9297996777246626889772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16846135515) (lf 6936606350433440595976) (lf 16846135515) (lf 16846135515)) (lf 1153058410315186360)) (node (node (lf 2877899257575230226438) (lf 954857689203441688) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 105016045559963) (lf 9297996781644673400884) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490653) (lf 127552744914956) (lf 141302345490653) (lf 141302345490653)) (lf 2105473)) (node (node (lf 51131384569869) (lf 8486340029205837201436) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575611) (lf 1144052857240010876) (lf 12953575611) (lf 12953575611)) (node (lf 132506789388489) (lf 103364428267546) (lf 132506789388489) (lf 132506789388489)) (lf 3457383)) (node (node (lf 15503532199) (lf 8412499016312405999656) (lf 15503532199) (lf 15503532199)) (node (lf 6375989319) (lf 1112503466699915278) (lf 6375989319) (lf 6375989319)) (node (lf 132507192107217) (lf 140753327095916) (lf 132507192107217) (lf 132507192107217)) (lf 1008898684836642856))) (node (node (node (lf 90169349832837) (lf 139652205404286) (lf 90169349832837) (lf 90169349832837)) (node (lf 93091568025198314593337380) (lf 131955623821356) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 123709890977949) (lf 84671522357256) (lf 123709890977949) (lf 123709890977949)) (lf 70926889492573)) (node (node (lf 10403111059) (lf 1117002668952191000) (lf 10403111059) (lf 10403111059)) (node (lf 33539064438813) (lf 9298023806540972556346) (lf 33539064438813) (lf 33539064438813)) (node (lf 7315726437) (lf 8117459182130410602508) (lf 7315726437) (lf 7315726437)) (lf 141304358969537)) (node (node (lf 105014032031887) (lf 1135017067730141212) (lf 105014032031887) (lf 105014032031887)) (node (lf 1153027620231151800) (lf 1117024664419237990) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726115) (lf 114360215797796) (lf 15906726115) (lf 15906726115)) (lf 878287699444989976)) (node (node (lf 128104447385737) (lf 9371783751342576058408) (lf 128104447385737) (lf 128104447385737)) (node (lf 1712209) (lf 16577593424) (lf 1712209) (lf 1712209)) (node (lf 2056437) (lf 8560181066288524214332) (lf 2056437) (lf 2056437)) (lf 1008913530458210348))) (node (node (node (lf 1610686470) (lf 1144037463741677664) (lf 1610686470) (lf 1610686470)) (node (lf 1466519) (lf 9150395804158429397038) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 990866690986557448) (lf 69825498701855) (lf 69825498701855)) (lf 141304224719085)) (node (node (lf 14429659287) (lf 6862945485923151052828) (lf 14429659287) (lf 14429659287)) (node (lf 106115557187741) (lf 1080987068756918336) (lf 106115557187741) (lf 106115557187741)) (node (lf 1099008067021611172) (lf 9445777877827245113356) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 9482770506747171569856)) (node (node (lf 29140078370853) (lf 9298185919634883772444) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486466154191170060422) (lf 1044933528968298504) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091565) (lf 108864268189756) (lf 139104396091565) (lf 139104396091565)) (lf 1144021517937393688)) (node (node (lf 3020251149) (lf 131955623788584) (lf 3020251149) (lf 3020251149)) (node (lf 14698602707) (lf 135803645329450) (lf 14698602707) (lf 14698602707)) (node (lf 8121131109) (lf 8781650092559614853200) (lf 8121131109) (lf 8121131109)) (lf 116561320247348))) (node (node (node (lf 1171595) (lf 1144052856904466556) (lf 1171595) (lf 1171595)) (node (lf 8120639513) (lf 1144024268192858158) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 8117206980551277395980) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 2089087)) (node (node (lf 120407194837147) (lf 1080958479038251036) (lf 120407194837147) (lf 120407194837147)) (node (lf 7084401006900703232156) (lf 131955758268502) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9076870067985174806694) (lf 8117306060842591354894) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424567)) (node (node (lf 125905424130181) (lf 8412724190796216795166) (lf 125905424130181) (lf 125905424130181)) (node (lf 58280156708874) (lf 936847138179645452) (lf 58280156708874) (lf 58280156708874)) (node (lf 140203907735759) (lf 122059750096976) (lf 140203907735759) (lf 140203907735759)) (lf 878294296917508126)) (node (node (lf 130304812884109) (lf 9372080988917983051816) (lf 130304812884109) (lf 130304812884109)) (node (lf 1108007568553951382) (lf 1044949474772582480) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1040503) (lf 116561320345664)))) (node (node (node (node (lf 1335431) (lf 16107765955) (lf 1335431) (lf 1335431)) (node (lf 4362444841) (lf 9150449846254446313516) (lf 4362444841) (lf 4362444841)) (node (lf 14967070875) (lf 8190984947447971807240) (lf 14967070875) (lf 14967070875)) (lf 8523833403)) (node (node (lf 13892837519) (lf 6862999526919656341528) (lf 13892837519) (lf 13892837519)) (node (lf 1126004373065261234) (lf 9298023803242437673012) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 123709958095056) (lf 7674584201973245181964) (lf 123709958095056) (lf 123709958095056)) (lf 70927023808609)) (node (node (lf 121508719730829) (lf 900825489059872796) (lf 121508719730829) (lf 121508719730829)) (node (lf 12819325103) (lf 136355549708408) (lf 12819325103) (lf 12819325103)) (node (lf 128108474212521) (lf 122056126218266) (lf 128108474212521) (lf 128108474212521)) (lf 3408249)) (node (node (lf 15503515783) (lf 9371729708147047514152) (lf 15503515783) (lf 15503515783)) (node (lf 6375989263) (lf 1153019920428040206) (lf 6375989263) (lf 6375989263)) (node (lf 141303419347177) (lf 1062939679261016100) (lf 141303419347177) (lf 141303419347177)) (lf 1116999921246863400))) (node (node (node (lf 4764852231) (lf 1117010368419266646) (lf 4764852231) (lf 4764852231)) (node (lf 9002857885867424759972) (lf 1080987067414741036) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709890928797) (lf 103363220307976) (lf 123709890928797) (lf 123709890928797)) (lf 114852675792889672658419804)) (node (node (lf 3557007385) (lf 131955623657496) (lf 3557007385) (lf 3557007385)) (node (lf 35738221977629) (lf 8265105217603160948794) (lf 35738221977629) (lf 35738221977629)) (node (lf 107598678076773038304280612) (lf 8117504218126684389388) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 141304224751857)) (node (node (lf 855771350710796430) (lf 8265105201110486532124) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630403) (lf 806222407751811080) (lf 1630403) (lf 1630403)) (node (lf 1126030764565946594) (lf 129753378816036) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 837753102903230488)) (node (node (lf 1044936279962468488) (lf 1080969474959999016) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6443114574) (lf 17181335680) (lf 6443114574) (lf 6443114574)) (node (lf 2056439) (lf 8191291226307494019142) (lf 2056439) (lf 2056439)) (lf 1144021519279570988))) (node (node (node (lf 10268778631) (lf 1135032463510175844) (lf 10268778631) (lf 10268778631)) (node (lf 1368215) (lf 9297996778346138517550) (lf 1368215) (lf 1368215)) (node (lf 140202833862875) (lf 8117504215927661133832) (lf 140202833862875) (lf 140202833862875)) (lf 141304224653501)) (node (node (lf 7895918115861830975622) (lf 8264898035527627112476) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 103916399599773) (lf 1080989267780206656) (lf 103916399599773) (lf 103916399599773)) (node (lf 108203214782563847118798886) (lf 9529802766) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3547567)) (node (node (lf 450384154677518370) (lf 9298275991627431346204) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 128106595147913) (lf 1153019920025387016) (lf 128106595147913) (lf 128106595147913)) (node (lf 1135039063399415980) (lf 127555966140476) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 878307490923020316)) (node (node (lf 33538124898317) (lf 8486511172588747358248) (lf 33538124898317) (lf 33538124898317)) (node (lf 134155184283858) (lf 130853897093162) (lf 134155184283858) (lf 134155184283858)) (lf 7852564533) (lf 1116999922052169780))) (node (node (node (lf 2952896522) (lf 900805697581842456) (lf 2952896522) (lf 2952896522)) (node (lf 16711622837) (lf 9150593962542034059310) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 9445372553860781031436) (lf 1843297) (lf 1843297)) (lf 115457101795695841518534718)) (node (node (lf 8043618171440365453450) (lf 6862972507520915324956) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298010295745849426076) (lf 1117015866312949856) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500754985) (lf 8117414147233648443406) (lf 66527500754985) (lf 66527500754985)) (lf 3440955)) (node (node (lf 6641602578041397330052) (lf 6420241649148895789096) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1695883) (lf 1062947927746248716) (lf 1695883) (lf 1695883)) (node (lf 140203773485231) (lf 140751448047696) (lf 140203773485231) (lf 140203773485231)) (lf 878300893987373086)) (node (node (lf 129754989961356) (lf 8264925065921484406828) (lf 129754989961356) (lf 129754989961356)) (node (lf 8120967255) (lf 1062977067421630568) (lf 8120967255) (lf 8120967255)) (lf 2089207) (lf 1026927930309902400)))) (node (node (node (node (lf 1597579) (lf 117661972848726) (lf 1597579) (lf 1597579)) (node (lf 434227) (lf 1008916279237279788) (lf 434227) (lf 434227)) (node (lf 1810525) (lf 78074452492296) (lf 1810525) (lf 1810525)) (lf 16980598971)) (node (node (lf 14026924169) (lf 8264979098121896673304) (lf 14026924169) (lf 14026924169)) (node (lf 1548349) (lf 8486511179185817124916) (lf 1548349) (lf 1548349)) (node (lf 6913040483) (lf 936825693676060684) (lf 6913040483) (lf 6913040483)) (lf 70926889590849)) (node (node (lf 990895282651873420) (lf 1080969474154692636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 17114325167) (lf 1117024664016584800) (lf 17114325167) (lf 17114325167)) (node (lf 136904835670185) (lf 140747824168986) (lf 136904835670185) (lf 136904835670185)) (lf 3375485)) (node (node (lf 7046766629) (lf 8264952085320225423400) (lf 7046766629) (lf 7046766629)) (node (lf 16040730831) (lf 12013830180) (lf 16040730831) (lf 16040730831)) (node (lf 1153054011731837160) (lf 1062952873400696874) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 878300894926897196))) (node (node (node (lf 13355786375) (lf 1035951072684589152) (lf 13355786375) (lf 13355786375)) (node (lf 93696104730989123072213014) (lf 1117024660526923820) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1008927827197329564) (lf 122054918258696) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 114852565098911132447113276)) (node (node (lf 1237015) (lf 1080987066072563736) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 9298185936127558189114) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307766132901) (lf 8191345237617185357836) (lf 130307766132901) (lf 130307766132901)) (lf 141304224686273)) (node (node (lf 999903581552427150) (lf 8486511165991677591580) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 47284235067398) (lf 98415417835528) (lf 47284235067398) (lf 47284235067398)) (node (lf 68177036656684) (lf 13288128554) (lf 68177036656684) (lf 68177036656684)) (lf 116561320017944)) (node (node (lf 58827831877675) (lf 1008916278968844328) (lf 58827831877675) (lf 58827831877675)) (node (lf 132506252353737) (lf 936847139790258212) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056403) (lf 8560280150977884684358) (lf 2056403) (lf 2056403)) (lf 1008913530592428078))) (node (node (node (lf 13490266249) (lf 136355549110392) (lf 13490266249) (lf 13490266249)) (node (lf 1515577) (lf 9298023799943902789678) (lf 1515577) (lf 1515577)) (node (lf 140202833862815) (lf 8560280116893024223240) (lf 140202833862815) (lf 140202833862815)) (lf 139104664395965)) (node (node (lf 12349284502) (lf 9150341751067296202780) (lf 12349284502) (lf 12349284502)) (node (lf 139101174472885) (lf 1117024661869101120) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407277777095) (lf 120955809267726) (lf 131407277777095) (lf 131407277777095)) (lf 3375401)) (node (node (lf 125905424130211) (lf 9150341752166807830558) (lf 125905424130211) (lf 125905424130211)) (node (lf 1044949476249747592) (lf 12013633548) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826438291503) (lf 114362497499206) (lf 69826438291503) (lf 69826438291503)) (lf 963877533110681628)) (node (node (lf 7315234853) (lf 9371954888128416448552) (lf 7315234853) (lf 7315234853)) (node (lf 134155184283858) (lf 1112503470458011718) (lf 134155184283858) (lf 134155184283858)) (lf 16712114357) (lf 963877535123947578))) (node (node (node (lf 11610988677) (lf 1080949682676662296) (lf 11610988677) (lf 11610988677)) (node (lf 12416524441) (lf 9298194936729743179822) (lf 12416524441) (lf 12416524441)) (node (lf 6510338129) (lf 9445426597056309575692) (lf 6510338129) (lf 6510338129)) (lf 141304358756543)) (node (node (lf 4093878299) (lf 900818891990007836) (lf 4093878299) (lf 4093878299)) (node (lf 4362592303) (lf 131956697792612) (lf 4362592303) (lf 4362592303)) (node (lf 136904835916005) (lf 9445624756539425865742) (lf 136904835916005) (lf 136904835916005)) (lf 3522881)) (node (node (lf 8412526040113556504708) (lf 8264916056523206393896) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1794187) (lf 12013649934) (lf 1794187) (lf 1794187)) (node (lf 9372026984762366017742) (lf 130856648556636) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 131954482855966)) (node (node (lf 7449468971) (lf 7084360466799689891884) (lf 7449468971) (lf 7449468971)) (node (lf 6443155480) (lf 1153057309863182440) (lf 6443155480) (lf 6443155480)) (lf 8658034793) (lf 1116998270033264704))))))
set_option maxRecDepth 524288 in
private def p24459 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35dc0f18dbb8c6214fa5c7c431070e35cc5c78d0386d239e267ec387071e35ba67dc08112212e3e316843107220e4c1c78387070a33ec5c78d031a0e102c7524cfb886218b41c8838f070e35bc1c289391ae92e2e00c838292733a040998eae8863353c73d8cfb19fa10c46b1839719b51126129832a886310c404e8b8a8863359c5c58e7b0c6210c42498d6a886339ec3188cfd171618b46b18c871ad62eac1ca8d690b2a36ec208840d1a22040c7518431128211241f689389d4704642224dbb888203ec7514cfd971639ec6dd8d67091a18b4205843d0c6233f2729c67b08d617ec7294cfd881612341c28d6b19b62eac1cc8cfd1ad13af62c983c69d7711ac2fd8eb981a60fc26ddcb8b013a36ea75bc18d04113ad60d18ea981b601526ddcd671cf618b45c5848d081611046dd8ea89d473a8c6434ea99cf618c45c5848d0c5a102c754843c9d4f19fc7534eb3844a0a5a753c3c900de3a9a754c385091a102c23683c908e239dc0378d6b1d0219fc753c3f104ae010410480989d470dac03a4e898b3a0f1a5c5cb8b1abd33f6740867b1d452e2e73d8b8b19f7359c31a8d6097170e246b1838b071a39ec316838508163a2467d8b8b19fa18c47534e89871639ec3168e8902663aa41c28d691d5e35aa758ceab07053abe205848f0cf610f4756c46b1ca317ec7284eab8a6a14cc2e44e899cf63a24754c6311acd3a261c28e891d0235aa742c06f1d093a9e67f848f1d4b3a0433d843d1d47394c2354dbb826204626dbcdc51b760e546db4dc587160e246e24ea18ae23a7e0fb8a149c6b102c7408e3508e13a7601183829d371a0c2384e998cf6161274bc5951d2b07dc4774e938c3e0a5a4d6c33b0b9126964d682a113493a4613d832a9d1f11f42134e8d8c4a0a5a745c04b075e02aa744c38b1ad13a1e2fd83f09d0b0264741c03901553a06205867b091e11c273fc489077139f624583b89cf70da46b38d4f1cf3078c29f4e778bf617dc23a4e758bf617dc2354db383c207946d94e73849a17142744653890a35fa323c6470ca61722738c2070b1139be45883fd1619079e31a81e70a7d39b61148227004d39ae2428d789ba719ec3654dcb9b9637466e8847f090a374a6e8cdcb1b9a11e46e84dcb8902122c2438dca8037006c006808483170cdc6f1825d069a0d3c0c583770746009c1e883ee88e7061c6eb446f88e60dcc2374e6986ea0df423648678ade159c1c1484581a20fba376c5f706361bb2344c5f70d111ffe1118275047104f63ff813d10ce2112305c5f50c15384e2fa8e128c1f17d413e85190c1d399e2fa860e9c7f081c0ca857e8e4b38fc3924def8bea37ba732c06d00de390a731c51b1cb1398618a86b306650a36110828c9cbf01c40378e5d848e090c09b47278e4e1c9272dc06d00de029a3ffc13d0ffd39662fa82810c11395e12983329cab17747104e138a3e384a729c0d31ca30f241f846f58e4e1bd2727c07100de01b46468c79024e3192284c5091c9b063c2754e4b89721722714c5f5050238a2724c5f50a2a182271cc5f51c51385e110830501ce17b413780c11c2d21ae2fa82810bb2146c3044841863e160a3fdc84110be1a8c3fd4807900e21aa70bc129047e385c36d48079c72201a723c5f70c321a12722c06f00da028a721c3c5014d390611182df04e2179411c4e3f8e4e1c52371c7130dc538f61228206909b0894312829c900f201c351884c9c771784333423d844608f271cc6970d321fca71bc571041538d630c86649093088c138823890071ba438b413d827a212434f87f2827b1a743518802827304e4129813c9c67040463c4e318bc2152c26285bd0cc51bfe2f286668daf1b5c37f470f8e261c3a717c5f50bb638ac12286089c5b17d42ef82770c1138ae25084ea8dd31c8c37446ed8c4a1a2236cc6d90dda08fa385c7270e1513b60ca856d09d938a62ec86089c4f17a411d4e25844a17dc31285c8846f088c11b423b844608ea711c6150517088414548678d42219a106c6190d0d082e1058251041906660a281989c430f241ee466d882203ca11ac223046919a633685af0cd1387e468899b0556269a70ec2250c3e0a6a706c5f50bb6382a14ac2250529133e2f1866a899317d470643358bf2064425384e881cb13242d884ce81bb039412380dc86630cd412183309c3726f44d98697137138662f384c49c2f1c64377434d866e0d3270ac5f51c270a04307486b90d6211434d87fe87c317ec2b38383079e118431183ef04a61a221ecc3d90b660f82708c5af0b7e0f5a707c27f019e038a0dcc18f09d906d60da82450371382e140860c9173382c45c42838506183a706c2830c19382e45a88b387ee22ca704c5db0c0d381e069846706420fbc2df86889c0b077403b41c380d6070a701c4af0a79380629683829bff104c2e44dfd8b1e37ee29685549bf308040454df7882e0e0a03bc06500ed37d60ce8df3806a01426f8c52b03fe070a6f7c5d90c15022e033808a9bdb067c25981569bd709ec1994de98a5214f26f3c23f0dce1c9c3764de5806e022a6f1c5f9031e09726f0c31b0c4a0a626efc3ad013137660af816f004d018613f80cf07e2376407083a3007e01841a64ddd84f6038a6edc5f70af62cbe0ca84ee93d32cbc27a89e883f302040fc4dd9819e0fba6ebc49f09ad05a60ad8169004d) (q (ReplayFast.packedGroup 6 0x3a9626983409d430f946f84e9f89be160a74dc1e500ed3a5e1d2834a9d2b00cc0454e93874e011404c4e8180ba0d2a739c52903fa0712726c62506363aca724c2011bc9158e29382010ac538d626f834c9be300dc19f43e18ade0f82030c3c900c1375e1c383b286d7078c1b541e7875a079a6e2c3a91d3511ce2f88472916717ac1ee472387fa22ca0e0c06b0381071e03581c68e4317c46eb44d98be2136226ac5f109a9135e2f884d6838b01ac0e2471980d637c2300c5ed0c0119d62f786748cef17bc33b46738bde19ca076c06901d908be2798b0881d701a4075408d80ce0232047c21f045d0226033808e80eb019c044406580ca01d203dc06500f51c4e1128e92886310c41c38dc48e030ea474046fb8e021bea372c7010dc91bbe38c86ee8e131c4c38447078e461c82378c7230e0d08fe378823e8ddf1bbc11f4de58726019c6f2460f8d8a183a717c5f91c9914262fc8508908b0f44422420d8bee0832140c2811c9113b62fc84ec9c5713fc7174e0d8bf238aa336c0710cd9381e2fb8e06850717d41414e098bea3822705c5f51c1506e62fc81b881eb01c407a40f180e203c207bc07101ed03e603880f886a30cdc1a84349866e0d226efc06f1bbd026603780988d0b17dc342429d844a0a7214dc22505351a362fb868c8d0f17dc34340f380e203ca1eac33907a9021603680848c1b17d430646098bea1822303c5f50c0d1a2e2fb868a816b08a405a4239844608e2275c5f909d52cbe2fc8b2e89df17e427744e78bf2139a274c5f909d10d3e19b834e86970cdc1a544ab867612aa0a5c22702950fb62fd83ec87eb17ec1fa43ef8bf60fba1f9c5fb07e516ee2dd8e7290d71adc4354dcf8a2a38326dbc3a507051bce20786f29b670dcc21f403d8ce2158a01dc03b007a0972655c5270ac5060606d804e82f306b412e400f8302003c0bc4939825a0972379c40d0b910136001804c886336dc1c783911b9d0fc664481031a25047e11f87010de502be13c832a80f3047c218839319b2047c218838f1aaa0e145c7807901f601bc08f84310722027449c8d5b020a105c09880f31cee005401180b3015e0fc46ef83830aee11d2082cc851aa604146874939971e02741c2807901f6047c21883910816123421f84410bc632ac49c8e3486d707941b54cab995636cc03b40558346015203ccb8f013a01e20b5c16b03693a3619c83829b3f07940e78d9e80f3047c03c8d5886d7074464d4079823e32141b581e500f1334e08680ff19a537861128de09cf71fd440486971001394e1b384289a07102c21f49ef8c461a224f5c9eb13ba1a5c4f74a0b813a32320f3c67d040a161208fc11f08620e4c1c78ce1171e0274218811f03cd0a66112831905310a5e1448a0a83cf0e3c6c18c8d03c601da08fcb8f08620e441c98385023e079c2468d03052e0274746429781f636ec73d8071082e04c473b80f301ea005411480b3015e377c1f8820508ea1a0414b41e783ce340c7298e8d821a337a73dccdf021e3192729c0fb1ca602746dd4e53882e04c403780f301ea11c474d82291d1936ee6dd810f020e31e26ddcc8b02063452681cea71afe043c64941e781f6102c220843f0bc6079c71a8e530cca16dc2df86811a0524e609989390cca1a04756479d8f0a1e9410a879c927319ec75641e799ce042404e8c92823f047c0f384310726339466f81e31271340e75c846a92730da438142c99d0e11ba0f3c11f171e340c218839306d233940f18dbb091a102c1c283691d0219ec23580d31ca210f4316853e823f2e3c04e84310726079c67282c903ce340c5c78d7d1922078449c8131023e3a5c19886691b1e0c943198922927332440f08d7d070a3a5419886691b1e0c943198ec285933a7c5c7848d03ce340c2188393070a339464881350262078468d89391b1e0c9473d862d1d420b2249ccd1b176624e42ca8645053207dc5058ea18512352274fcb8f091a102c0f38d0308620e4c1c28e8108e20cc46728c911b1e07841928e9e9cf7102c73d4e9f80de3a8404c801910ce3a7a0f3c1e31a062e3c218839306d23a940f38ec50262047c74b8eaf0a7d079e1b48c6503ce337a762c1e3070a3b1474ac4910cf616542388417023e3a52762c1e3066219a47578077192a0c94761c1f714313abe31886351b013a960f18d03171e10c41c9838506d23abc7528ec3183e14fc5c0848d081618b4318843d19d219ec2ca83c70d961b441ac85dd04fa1832761c04b01453a960f1836902623a9429f4ec18bf60ce41f84ea5891a102c7524ebf8512320a757c48d0816078c1c9838506d23a042388eaf1b7736ec6744eaf80de0cc40f18077192a0c940fb87a510ce2852752c62d1cf5340e21883911a0636340f183690e0635fa681c43107220e4c6738431171e340c04e83910726339c246840b072204c46c681e31cf618b47524e7b82321102681c4310722363473d84311a060e4431a8d7e9d4f02746734e7b88620e441c98ce708620e446c681e31cf63a961b4853e9cf70e145c7848d081611b4316843d0c6211c421883911b22102c73b8ea69cf3068c6f94b8f88620e1c6a88431070e2e3c6b94cfd802e05ea5c7c1e3171e10c41c383691ada1c0e31a853e8dbb1c0c36e4b8f886233f45c7491b87f6246a67eccfd091e39e25c7c431171e39e61c383691ae6) (ReplayFast.packedGroup 6 0x40e62ec8606a06f0c7c34550358d2a19d630986748ee70c5c14e436d862e16120e2c01d00163c0c70a817c81db049c3b94005838a07041b6800501d940ce31d87070e2d40c613985e902da08ea71ac3531c6940be2ef82770c1940b613b85df046d022e1c9808aa05717ac42450298cc2155a813c6a51bdd13262ee84c8a04b063c0d9502385c20cc2810c02b046206ac0bb501f822e404280ec11301091c660a18718a037012c055465f8cbe1722809c40b073a404a80cc41308d5405e0228026a02b08c40d68176a02712342385011805a07a4042500f80e602aa806c52b0ac1402e34d8ac499fb002467e5009802e0cd41a6500787360d54802c03f0699400e25084e6a00309cc11a4fff808a38d27fec1a7028a05da7fdc4c3097617227fcc47b1f4d3fde1b2839b06c13fd61108305023d3fce0c3849f09b13fc61d6804509c60d3274ec07108360a4c74e4075872601d27f7c4c309761bca7f6c1cf00ed3e862968f7313de0e0a784c4bf03da3b82045c0371e12022a6f8c17b001e051c11985c880eb00dc6f8807507c63e827f5c37d0a86110a583c621160d3fa625f855a9fcf170c2d883de9fcb12442cd83c69fc7195c2ad4fe18816123c21e4f21808e3c827efc13101f1281e1448a06876f122c1db4fdd80ba03727edc40b074611aa7ecc90d123a0a844804fd7810207da7eac10900c936de19b8db69fa701141d3834a9da30e947684fd1819e3a1a7e7c2530486038a74ece9d01ed3f3602580dc9f9700247914fc981ee3c7c0794fc7804205f27e2c3931be13f0e1c683b09f8310d42f186629f7f117c190868a9f7b0f140538331093a3eee08b80849f730fbc3914d9385760b041578a8493fb27f44ff88e30542239a4ffc9fd054a0aac4ff4969824e0a244b44a0f89be160c103804507de0d424fec8e513fa0adc5034a059b26286450282a1141d364e6c98a07055a27fa6c9c2a7057227f2692c1e303a2077c6c940cd99f2049c69240c9819a03240134fb7871a022a7dacb8300662cf27d9cf7b166d3ec62c68f789f5f12e43794c11806600dc6084fad81a2009a7d5c37d06e62bc62fc85f70b1122be2f5823a915322a457688ab07ee22ba576c3fb07f22bda454caed11520ff45784ab3858a0aac5594fa988fe3e9e1c483b69e9316342a94b158ba23d224a8c4f712a12c4e2fc85f70afd2c4601980509173011c1a6472391721c8c58983f916291c8e39183fb16213e962808e0c9f47271457f84f916110ed61cf8595078d0d9e1b383b49f4304942364f9f863a0822075c40701d53a560198e95042201427cec529038d0cfe01a833e9f3712141d84f99830e13d40d24f9782ee05ec2868e2c9c17147c7054f9584ae13aa7c9c41701e9186e30d861d07053e4604a813e86170c2c3394f8f89e61c827c6c009002e05fa7c5c357007e38d27c4c2dd065d3e1e353831f0ae208327c2c69506060c9a7c1c56b0d153e061808326960f219c3434b018b5a16e41ee4afd85d61ffa4e3c5e50ffd270e57e89c7138613cc4e04afd960213e427b8afc96032c1c27a8b009eff380c7bec36907653dee1c683b29ef314b42ab4f778c321a227bac599078d3a3e2028e8e9ee7102c7b8c3a907053dbe1c583b29edb0c843464f6b86ea39a423583210d0d3da629685528dc71b8c3754f1b9e3603ca7b3c40b1eb53d961be85549ec7104407b4ed987523b627b0c5c30a6d3d7e06d80b8887b195421e4f5d8286055a7adc3ab08d93d662478440838707f46fc800303853ac619b8eb09eaf09d406f4f55882e04fa739c1d11ce53d4e0ab800300a13d4604c81fb03893cde0e88f369e9f12842e44f4d823e1c72758c3a51d613d2e100808c838714a40e881c29e3303dc78c80f29bf30e646fc4f4984ca18027a2cf4501713d1e220843f0bc6186c2e44f458002013a7a1c6251e830c6c3434f3f8e0e18e2752c0371d493cf60c884a702953cee25a8f398a4e14f279bc5291c053cd61ca836e9e670c5c75942038406081412e413382663cc609a825c9e5f0f447434f2d870603dc3138eb29e57102c21e4f2982ca009a793c52b03853c96020804304b93a961c88ea4927304bc49c4f23802e05f278ac3371e293c86024825c9e3f0c647594f1d8a5a37de0388df69e37110c07b8f1986321c4a71ac3a51c693c5e0f6802d01093c562968db69e07177c7814f13872e049c0464f118a6214bc2e44f0f8aae0e0c3168f0d880610a2785c17702f6130c11c4f09868207ec26885829e0f0f9419f4f058de6172429883829d3f14b41d2858b1d3d3bce1cb8ef29e0709dc3054f01804205ea77fc27704713bf60e480769df710642e44ef98aa63a3632d86490de63a342e44ef7862e1c4a77ac10b00c93bce09380749de3193c2e44eef8caa154a029c19d01b6014a776c6d50da618643464eeb863618943464e4b897a392a774c4a109d13b9e0fe8de49dcb1a943334ee387920fba762c3991d893b86296858b0aa93b7e0d180509dbb17ac3ff40d787d6035a766c4051d993b6e2f186669db319ec23540eb815a04040754ed787ba110a76ac5e707bd3b4e0a181c29da3137c1a44ecf880e0dba766c479084937de1d48df69d9700fc0134ec98c5e14fa763c1fd01153b160198df89d870df42bf4eb9828a009a37dc6fb0e553abe085807a9d5b101c753c0ad01d9))) (q (ReplayFast.packedGroup 6 0x1c0a5dac5710af614825d0c5270ac122d62038101084921e6743847484070f8c23a40bb8bf617dc23740798966072c7ae404d86220822001c20300f242cc61d804d1ae62e846b780031ada125c23c80dd07b2036c45a40039ae6407c6a881e3203e354406d8d4103023d1400180011f3a0aac05d4651864a35da026cc3b1ae6036c3288d2f096a077c0ce804d02ad194606d80dd075634ac6898131082e2ed46a881e30ca235b41ec810d111e020443c4651a1560a1c6a08651009d34ae05680b901fe04046a8901f1ad92ed60888d4101ea03cc29481d1050e00547a84ba19a5e12d48578d40968b14041a84701896a077c0ce8f528ca70f94406465180063e72302c3150d1501e61018079216514fe3388b0a880300d40c043698c4e0a6a14bc34b06a2137c1b2419989ca0d4203ccbb51efa01e40cc8eab1a61066603c8bb503323df47b78d3883333df45cf8ba100de375c6968337077239f47d484771a7634cc33d8701081604d47b98fdb026214d429983e71a1634a414e8f4703a23cdc08b8d351a5607cc2c8829680f32ed432880791ede0ee4200865308020ee40cc84851a8506661d9838907721004022802d00de0cdc7368e6b026a11dc1b49093074e074479b853f0c5a2d1426f835107d605e40cc8e7d090a36042c8867b0c0a1b2a5a2c4851af510061dc847707660e241b48f6f203e10046c28d5b0816078c29f862d21aa1102200d01f077211dc1d9838906d20114016806f066e39b48498eb10802351c69e8d4503c639f429f8d4d1b063dfa200d01f1d620ee423b8f7d168a3cd402283a71cfa432426f835107c610026c1c5911b0510060c080db00023d1420080bb058a200a864cd571a3203fc77b4f7f8c5a43542224eb19e6e3dfc6c6c1e31a7901e66eb83b3077201e480f84851ac12ed65da8eab1af92ed6328806f21a63dbc5da8d8c9b0701141d384df06a20f24037840b026a19ec1f58eb10b0205e426086030bd643225dac33717662ed41d983b9071211dc6c1840b1ee614cc73e8d8f1db20f9c7a390d581f63bda869cdd71acd43460a384aa9e6b044c20884410c5a2d1629481d10a7d28be0358f348ca319448498dd71689194662186511efa30ca328c6511ba6310c61a852903a228ba755c485077128be61e8e03188214fc7648635188e30dc2c881e907b228ba328c6511ba73dbc6224651a03e30d46218529186e078c7018c41075a2cec03783b307720e2403c8477187e0cdc02284df1ee60d441f3848b1d56311c30186510b22374a7acc40b1eb1433e293853ea19b1a0431550b3840602aa38dc70f0e351c1638587049e6319ac3664203813642cc64441998406377c0cc8f30a167026c85950cb87f620d2864c17d004a0e0c2ba85690a41431e25a84af1a69431615c8802a187088c113817c846b059c13982e70469428e26990a2a183088c11385b50b8a13140be50bf84ae091406f50bd86b6018a85dc1ab034e097285cc2170426263285ac0cb04b942ce6eb90b3190d3df625a81df1efa14f2859c09b21663242851c52b214542ce85990b4a16f00840bb50b59ede324a859cc831f163cdc6474135826a42c61028e92a1270e9c849470383c61c0a857c1d11bd142b600a8113012219b20d4c205026a377a0bcc1a902f1138608984110885066627081989e4f07fc0e88f26a157044c854c41101e9429e04d8c88a14b12d40ef853ca14707fc2b050a186260caa84fc06f007200ac736509d81fa042c68a4f2982ea3ca2780c00d1e01426e111822702fd42660988ddf212f005407c509586fa155a849c5f90bf601141a84feb8ab63fac2ac5091821604246a943b787160eda847c10900f5423662384891879422e1c583871ad1361e23d84891b0d42260858d7aa10f17e41a84f2782863c9a842cd4d09063512841c391067d3cd6202852b1e694206111822505ed41fe114822501ed41f62cb8552a0f7179c1ee4efb88363bea83cc37d0ab141de3308442a0eb179411c507386ca0d32838c011004a05da837c3ab013141b6118800ea0d70dd42ac50698b5e16f4265506786a20d82832c11b05dd418e2fd80d304b9364e32b8f76807b0e5401e4b3189a619c459849ff9b2627fa830c0fd1d4d01862fd80609007099440141c59c120712750c3931d413e261388f889f230c747c840d7808e035a7fec02b1ff940d618190349fe713d47f94fe5873a3f92756c1011d5911ce27a8472a0bf0eac09a831f013140ae16e902a915f09d44574afd8bca2bf282ec0cf1ca121162fd88448503176c14041c78a56071a82dc239001d416619b8382a0af10446db4841908215fa1d8c47707613e6e1c68f9aa0ab166c2ab4f3b83be3cea829c39b069541461d18382a09f10b41c1504d870626b619c89ac9d7b0e7c75e504b83da1562824c5dd0c0d0e3e202838f06dd410e2c18581064214d422f86889e0f00d47834ef781b63d1237dc19d1621185e019818085b30b6477b458787460ea4273428b860e185c14586fb0ce516062c383750b01200e821880316293ae619b80491d713c1e1c78f069b77033c06f457d8aee15f41c1463b8c2a18ea082cdbb0209411e2e784f91c7f09b4300437787020ddc0378e3f0415411628d8e14a087174404742378bca08da820c6bb04fa37ba81fc439093940f666b8cd90512334281dc1d51921) (q (ReplayFast.packedGroup 6 0x43b4788864f097a156a876c5550aae12f425c90ec95a716bc29b4aa395460a8456951798b8616f420e50c7a18e45ec6c450dd804a052c2e185bd09524372595c45f0275279e19b917893c32cac4f084f313cd2cae27c84f7165545ee25784b31a6d45e61cd8382868f2114013834701aa0fca8bbc1531a69413612882430361150e32485430cb641328bac5850afe06542755173891a0e741e351718bc6388205cc0ad01fe02e2320c2051bbd18f61e683cb01ed08de13982368b4f18f42d386409a3f35341448d1ea2df0c4c09f42c18d4a391a157c2af05520b0c1608914855f0abc47d82c7151d0abe15882af120d2a1616182b1150945b61d083c6a2d70a8c15e82b5151d45a60ce81a31a69367e0f08d9ea2971a648a5505780e2415a2b1c3990ac5459e0e58718a26712ec8995165813a000a89bc27d226d3e460658f90a2a7034c8a94f2f81a23cba5d6c05317592fce0298bf2941f0e945074f2d80e23cb20c5cf21031537c68618df09e8f0df47a351638c420e0a8b0c56b08d5457e33c857e868300dc33d83a90afe13441a043958a4e0e542b0510d89724432899c14709c644ca8aec0870151456e0f68554a2b32104103515789be3c548aac57f108227ba7a5c3531d793b8e1cc8f4a86930d2445c8ee2a2a7116c7714d5b83ca356a8a8c4d30a4e0e442b0514f8ae20c7c34340cd819a370a8a6c69315a1452e348869715a5452612785c707dd442e09380ea8aeb15d40ca910aa28f048c7c95051866e41428a2c1ef1f75450e09884709e9f104c20a837d075219ec2c68fb10aaa15fc3278f4ea28307bc89fc6571f6144f624883b4a2770204470513982224042837c03920dd129e0c884a709d544de362850d0c11431634f90c48dc7023c37181a49ccf14143038e670b62091427449ff8a1a38224fec5c70b6a0f5a484c9fd13fe242447d82a311f9242615a82a9121144d648082a905822432899c52f0955426612b9098a11342246474f2380563c8c031445d88ba115c1c151318caa3ec2897c3d101a202d2896c5dd0c1544ae02283a7069944a61268241224644a425f81b6971701bc1d68b8b1bbd44a6113822303da3c5c03e817e80f3067c03c5123844e088c01681ed02ed448607f88ce916f036c45b511f839e2f4a80bc06f044e08a419b9016a22f14b47b9507f83fa2f52741c1dd039e2ee270fc1d116c92f1e5bb81cf17a92d9e5b381ff04022e125cfce831bbd2e661128223124623f25b3cb9503fa2f5a5a1cb43039e07845e34b43849a092c120824f16ca07345b3405380a62d7c5d181cf00a6024603b8b5e80a7014c04d911680a72cec1d780a900a60204036807f012244740f78ba3173244840298081173e06740e48241049a06c4125832b174e089411182891c3e233c15b89988123089411480f120fe02441bc8e6c80a70ebc0549121223e2e7c03682270452448c0138031008a014c6eb8b42a247090412691210362092c127822322462cf459f8143039637b43c287a9169e440c892c50f0f65448e8919125224e2ee40e68bbaa24f076c0e58bc6a24b16d42e38fbb07be2e7c0ce878ca2471e140ce8b9ea23f0ebc054911f2242092c1208225044601f4891832b174e2e7c0ed89fca247092c120822504460bbc17b8657066544861d7824d0482089c111802d015244840bf8177036e12fc88f512183da000a88fc3af000544761d7911b800602a27aac1111ea944665aa819d1785387e112822312f6020470f51179ef62dfa88ac06d22293d760a18f5ca22b00a47654f558496093c112822901e23d5483f4ecb844e08a419b8ecaa223044c888492392460ab4484511383de0212888c41120fd443e0408122a21b12f47824f618b7e3d82885c4a509d13ebe1908e92866b12f47d741b98372400c19a817aa21304c404c4f5b882e04c47ad50fb891e0f62222d0fb0889425e84b8098838f074c0e35107882e04c407941c78512071a882c5e50479252e4a588dd02a6240a881c79f02a61ec20e3c143038d3d76116815883ab07547ae4b6596ca2d8c12e45498c92196c2a4904c98073004601825ca20310cc2ac4fdb8a621a1a493c3dd1f7124963308fda8cbf249449683f7124d1936326865ea1ff24744a28695128d43f62d88536a1e743cc6a850fb8822046287ccb09160a13dc4e250f7882e11aa87acf5501ed414e01f835520a53c7e78f866c914f036c453410f821e019282cc499143d3fde7fb905906c143ce6ae84831aa943c608786331d1d340e2468d02a1df0d5c1a550ed8c861722875c6610ab143a618a8584a1cf0c6407950e58446089c0bb50e3886e0f62101c1250405438607b80b30b9137be6f7860b0bba110a6c1c2231b05437e35c8f029e631a4440141d983b2335a2d6c5ad0b6e17dc79850dd883a0e0a867c631219d2d461cb836e969f2d445a7825ca1b73c841f58350a1b304246a850d782123572562c6911589434e1a18722a19317d42fb86d2a1673bec07c50ab8e263934368407b821e01ea84cc24501c122ae45683c511553f6e208811508813a262498e889f3b424c5f04f2b891a3caa002c2890009360620b90988007000c74d8d8100053dfe2938e029ea324e47494f358676051c0134eb189f2252a6cbc5e10999360e138825c9b033fb46a44d5b83ba073c6cb4d2b81b6040405c47038a4e) (ReplayFast.packedGroup 6 0x2d544ea8f3889fb00cc6fc89e48517086c0e184f103ea14e410c824d0496083c2e285b5051613148d1428b83ea0a2c27e84b117863ed46fc44fd83ea14e427885b50b8a131c59e8b67131d0a2e7bf8b94843708640fa8bad0b7613f42cc821b172a2e4c13691a3134109b603b8b5884372eb40fa824d0b8a13bc2dd859909a2086c88a826d180241fc1cc900d17a909b60fa826d13c9086e5d681f50b761664268821b16aa2d4c136c20107322e8210dc1f5175a086476289e50b761674603824b0b32093c12682411806170434384fd0a0a08948d19119178612d455389ab03aa0f1414541c3975a07d4126824b0482093c0e1821b0b3a09b210dcbad0786070c10d426d97f22e447628b4e843714f45d6824b03ea09341078b6716763b1410d8323049617040fa868704da301a29ec24b04820ccc5cb81f5175a092c2e08687049a083c5b3826d878a29620e1c1c304da2eb480381f5136a2eb42cc853d13422e4a29ecbad0b32401c29e8bbd17923c9c5f2453d83ea2d9c6f2426d83ea2fe469a916717a5070e5d6804b043207d4015898521ca15340e18bb1029a0934125820f0b8216d4120822504461674286832d0cca09b429e89891496294c52e8a5f04c617544dc453d844a088c29e82670aca294452b8a8314fe0a842e8899a8acb099c11282230aca29f452a8a4f030e0a9c2ea86e28acb0894111869f218a35741538a488a7b261c4c990c5132909b613682150aca2f6c1008b8684db092c2e08687044a088c29e8ae515322b9c5588add137a09b42e689b9855a266e0c386e28a7b14f44cd8adb15c60f142af914b180d266e0c282250446069454a8aad04c6175415686e2834b17340d286910dca1c7471f453d844a088c4cd89a7137226ec1568f30838708644c2802b21ca153425681e903ea070c5ca8b93170a14ac29e41c383ea070c5eb8f3917a9070e0fa807716f2070c5bb49e994ce27cc535854d09e629924f2c07716f108660fa8b67033608624f1c6910d2629da4dacb9517ce3b9c5eb49a580be06da4d0cf3b1705261601590c2930309041954565844a088c4d2822504460a9c15c899883eb15944c281f523420934120898117e646945fb8595036e278c0d18be513422f045f9809d0df62e4a4d0cc05049a092c1208227044600b40bb901717aa07a41038b9303fa0cb46ac8325131126068d089a11302014c5f74981934226148d081f5048209340db8981005a43024c0c241049a06dc59e85b50b8a131c4da806d06be12bc19b898100fe39b480b80311dbe3ecc5a349b5895e27024d0c241049a26148d081b703ea15742e285b50496089411185950c1227941e283c3066627a459e84c7138615ac25789b5134226ac1508f37051527a6120824b066609340db85c10b6a089c111802d02ee02040f48665176e089411189e9174e18c45cc8aaf05562a5a4f4c325174d27968d08bb093c7093419e82410b6a18240db85c5049a13ac2da83c3098a270a4c2cbad014207d64c281f500ee2dbc7bd8b58930b163c8d0898500ee2dda4c2c985215e2e8a4eac24d0496090412784af169d26162578bb083eb07d42b2c58f175907d60018bb3234217142da824d049609042ca8609098a159404f81b721822cf40fa8981130a0f14257897f06662ff4351897a8acb027c00880090b6a46842e284c50482165430483ad00de09340db89d5078627a44e18fd30aca15b41c18ddf08c645224ead1a100ee2dca145c9e313aa279434b828a954f17042da824b04820894111829f0c620cb43328ad9154e0a8455f51a580a62d1c2c78b52967b45a4126824b0482093c5a7819f1679468e01690c2a343164c5d6519f971a07f45e6519d8612030436c519b88c227ba6d4c1cf1b51466619c844107bd465e31589aca32b03f4686519386220cca8c8c3bf0935463e18a8688a13b0c5435783329c6742747198c8aa31b188c6ff4c61805631824e8c003014d27361d1835e91ab27444e6842111a940ee1bf8379004d39ae81d8c80935f26bc0dd899698c3069c8c649e18052021202bc0a700ae02624a4c10101fa33121c0c3810ab1236e1bd85588ceb31842458c56889f41ac83c8470861b113c186867491b323644f0894c91b3252446c84f311b5252627b84f91291069613681850349328634e869312b12bfe6ac81cd194127a627884eb138524a64f48928927b250c49e84f911ad08be1178afe88ff11fc7354147828e17224adc69712b5066602483a5033146360a2817aa3170de421f505b8bbe416c81643f187e235428c4cc8f1a32040c6ab51879aae34640838d7a83af34646a38c8f1aae0a240eb88e4a1eb3ae4274495192aa254446e4d8388de230c6aa4b058bee0c546c1493b927604da117c22f1609377602e8ddc965b1a444ef49e991a613e449649e192a613d446f48e191c213e44ab493ba1ea03c249bc9e113d22cb2464c30f1d65230e46188c9126e114c4a348c9889e113449d48c3918a230c22588c8a30b0d0c7434f9f831a3e7a734c571041115de1be84751cd215dc18f84910d0d3b6629a838286830e4c7e2834107c60df476c51838c0e38242ec855294b32964531869b14dd08de0b38236a30310d41ec517f8c421a128bec487084945ee2c783c69e23165c7884e0180de0eb470050ed88720b943344f3f8ba22c5479f87169e23)))) (q (q (ReplayFast.packedGroup 6 0x310c01980ad00d6001c0de8eac83bb073c0f281dd1a9126f61f3835093730e7420983828f770f3c7fd41dd9372073c0ee8d29137a12fc6a389d51a8201943dd8eb518691eee25f8d4b0976130c5d28ba313ca027c66b820b040237943dd8a691a7e152c2a083c513ce29b453186f30842350a4f2cd471a960d5469f8ea5013e335a4dec1cf13aa35040f08d3d039214b42c79029137927567b78dd71a9634fc19b83b31ef60e2466b8d4500de445c4de49b983c2073c0e489b9137b3bd46a14959937a256434d8942937b1a643518946937334f4330855b1372249423b83b9078a35024dcd19500c91c660198fb6870f343414b81cf03a2072c63c8d1b1a163c5c07d83871dee30ba1c3c3871a260a5c0e58d0b039e31e40e4802d039a343c7dd8d1501363e6c6684387852e073c63c81cb1a16074468d80a1013a30bc66883871a323c247628d1c870f0a5c0e78c79014230bc04e838d19a10d1e0368029068d0a5e03b8c79070e344c4f4807718f20e1c68989b9052e34641c6c0331dbd0e2e02484e506990e1e4f283b307120e2c1c3838d1a2e34746888cd10e323aac68a4719866e01b41d7911700050a5e38c8c2f052e1004688471993ca0a5c688809b13790a5e14b87190142279238ccd13052e3e2c7b78d1c852f0a5c38c8d1300063dec66847198e3227544f4c09d19a127566178033030230ba38cc2971a363a6c63c42978e3202ac14b8d0b1e12347438c8f6f1a251c6614b8d0b06a61c6468e89e503da02746688201041627ca38cc3531e123ffc051429793aa346c38c8d1d0b1614b414b8d13073e27a46888e9f06a6137c1a68fff1082012410349e98e32347414b8d13073e275468d852d0b1627a404f808b19a127a66fa8c2e852f0a5c7028c78852f275468d806d075e1c6468e8dd71a223e2c78a8c2f052e1bec66842978e3234741d289d51a36162c29684df0afe188c7c58c2f033a210402282971a1a0f3c8cd8461028610740ab84ad1ddd1c6638c8d0c93cb01dc63c434989be0d224eac9d50e0230ba4eac9d51e7634724eacf8b1a2227546eb8d1293ab3e2c688809f137b33447738d0c8193032406f49bb83422c424dcc0a1185d26d61b28fd2935f192c2e441d983b233924d0c52d092e12744cdc3a90b1a3a624cbc06716a1265610f83011bce261a4c9c6a51eed264613e86088d8f09f4363912c931f0c544f7498da22e3f6c22e405780ae02aa4c4c31d2169261e2ea82b9011d09de13b905a8acb0bac37f453d886e126227ec5df1dfd131e2ef82770475035606a8fac89630e6c1aa83c6851710dc1eb4227886a0f5a0fac2250452105c7ef41b3815a34aa048c1b30122089c02981f503962f4c2cc8bcc83eb089c02981f5036634d42cc8bbe844f07d4048822703be09b60e88bb8844f07d404884b1178107d6048828b03ea44a402982270b322dbc0e78bcc844f06cc048911f16e507d6048822700e607d2113c28b04da02440e4824d04960904113824f044613f428884c702fd13f604881c9049a092c1208227049e088c0bb84c7805a387c5bb426d812207241268241036e09b2145c091039200ac87281af03660244029911f17de02845b941b3812213c40d9828b00a6073c5e6858f0b762f5c2639007013e2f247528b84898f02440e4828b03663a0c0398b4309e209341208223036e003c2a5806501f64202145c1b300e602440fac1e5178d06ce278824d0496090412781b303ea0a2c5b284c700a62f32263c0910392093412080a1036e09b45dc428b85160744048428b81220724126824117e62f045bb826d014206da0fac1b303ea0a2c5dc8b63014244a2145c4f1036607d42c785bb05162de42639007013e2dac7528b58898f13c40d981f50b1e0a2c5bc81ff16c2166c5bd82410b6a182412585c10d0e02440e4824d0412089411181b7166a003c0d1854b135e264c3488994851713c412085b50b361824125858f049a082405081b722522f0c5e28b3d03fe17fc4c941f580a602440e485b5049a092c2e38b6f179a2efc0e6802d224644a46a88fbb0136017c1ef8207233e29820d9c09100a607d40d981cb179907d6893809083670904145859b049602440e4822504460ccc178854b09e20a2c2c785bb048209340a681b30b6a166c30481f48517024414584b183962f52145c1df012109b62e285b504461314007421b808a0e9c839421989ea45da0e1ce1b13d61a5434f86a1164d02460488bad013a070a107c691101107d61e189c28387093412581f5041e2eb42da8241049e086c0e184f116ce086413684fd180509b65d6821b038609b4803828b09623a9403b8b6a89632eb4050826c843307d410c821b038609b45b38f7f049a092c10784b1130a12b48578bd6896314e427885c50b6a131c5e1819f0962263a145cbad043609b480381c30432093412581f5041e2e245b381f5172a134c4c889f9033e2e0c4c2854d22a22e4a136c21b038613c410c824d049607d41078bad0b8216d4120826d05162e4c59b859b03461a1c3048b9716ce265c4f48993077e1a5c4c6428b84da086c0e184f1049a092c0fa820f175a16d4120824f0a7a00cc6fc8c030b3618245b3828a8a7b09b410d81c309e2093412581f5041e2eb42da824116aa2d4c10084fd8b361824145c3c313d109b610d81c309e207d4145826d09fa) (q (ReplayFast.packedGroup 6 0x224c4508887030a13dc308889f119a1a742d48b150e36135a308c56708b909be46382cd062a1acc4c4861104ca09bc44b4611918e0b3418a86b30c220f1473286e50e72127424d898d0d021682372c3fb093a126c22c86810fbe26342d046118c42188c30885bd118e0b8c17082cd053e0c5435989890fc20ccc12282790dca23144668913121d23361fe88cd11411f863f083fd0e6d244e30888c705c60b84166829f062a1acc4c488c5119a0ff443948cd87fa221c44b88a509ee174434e842120661802462c8c705c20b3418a86b313122312463c6b306612316544890d016e227a43ec0b7122521ee43d83f710f922660c38189119922060c38e1690e325c44eb8a75148624fa3a3c1bd10b220fc1fe87468e1b16842cf83c30a451b962b58f8320a213ba062c1870be211cc3888ff501820314063889908e61c44372815303023e62155c4730e1a1ba4155888112ce0ff44b242ab8bae054c04782ab118a231c1fe88709487061470b498984e20b6c19648e388b2463a46dc3bf0a1e0d6a45ace5d214106562bf81950b091f0625384eb0676009a3d8c52d0b1615fa257c2ad11c5076625781d88eaf14b41d68b13135a1bcc7004753831a262237ccb1f16421a7c56746338b163de21b7c52706dd18c62cc839b06a60f1a2efcb2716521a7c56a44ff8b7e16bc3148ed689a7195c2cb855a8983091c121813e895f12bc50c8691142d12be34c8695148507665238a1b0d3e29120d7c40d06fe0dcc886415988323fea07ec27104f205f203dccd701fa33540e5807a82af0dec0f78a4b0aad01ee07e8cd5028613042578cdd035e01ec0ac81570a56339c2c788530f66154443182b903b233620abc1af01fa33540a1815700f6085476944c199ae33940d790ae895f0cdc6eb8cda835f03f466a807b17022dfc25684b50966339467181af0b2e33a41928cd91496236c0ecc1ef098106be07e8cd5096a3394256807b06f62e045bf85531496076207ec0fd035e12bc260cefd18c912be0e484ad03da335c6f48ce4835f03f403d81af18ca0b1e0ee8076835f06bc1638ce5098244943d442c7866e336c19d84c51c3217a4838819b058e017c40541af802202140d78ce9064a336480f86f919bd06be1bd8b8116fe08ac7d8905519ce3dbc66e40fd80f612bc03d80fd18ca134c67281af03d213fc60f8337014233745c783b289ff0cdc2008cda89a712bc67284c183a2335a257c0fd18ca0dec5c08b7f2096134c0ecc22b09fe336207ec1dd03b213045bf8b8109a6336407e837b004a0044257832502fa33a42f2907c81fb0dec19d833917022dfc2e480fd09a63364260832519d208ac83e44c196fe2e042698cd9098213fe1928ce889a7292c0f588da8983338c19b8cdb06f60cec5c08b7f0456154c2c68cd719ce139c10581ff09a61f0207ecce5035e01cc07e81f6895f0cdc2608cda835f0cdc66d802500221ec40bd84af033606bc67140fd99ae03f427f8f3719c503f61bd837906e20b9c16882e902ce3a74315838701fa1d4410a87651c6e1d4a2a4c0fd070d13fe19b8cdb004a00440be84c1833606be0d782c79be6307a0ecc1d900ed0ac62f387ee80f701ec67287ed0ffa0ac43fb850f19c63cdc66b42b180f633943fe833719b612bc67182b10b26083e6eb8cdc83730dec19d833906e21304280915f0b9101ee03d87a5037233640e68cd6837301ec3d281dd18ca004419c8b8116fe292c8a288db1daa1fba03dc1b900f60ac20dcc3790672007c1b88b8116fe15243f785e307ad01ee10781b900f5083e0e481eb19aa335c0a18ded19c6162c3fe407b98ca07241bc801f06e22e045bf8cd903e2083c2a4807b19bd08ae321864f1359083e66c837b100a083c2c6855302e61f2c16280648373083c1bd833b06720dc45c08b7f0372335411581c919ae050c6f68ce30b2e154c25e85c9056219e436684ff0afd0ac666b8ce7041607fc3dc422b99b2076c3d241b9866e336c008833917022dfc0f68f111f62338c0dc8ce709a61fe2107c8b50562083c66c8ce9064a0cc415687dd045618c4672802500220b1c66a8e4d10121a443fe88010a9a05f470987ec858f08b466c420f99d2336445a863119ca18cc66f82b1064a0cc410787dd05661d5c2ef8b7f17021f2c163837b06f2008c0f8903d02e6059c07c85530fee1e2427e88010d3a13e43fa8ce30b163efa2efc11320790b1e1bd83790c5620244d686910bbe2002107ccd919d20c9419887cb0562072445a863119ca083c8478c64841f07b48168e4d041d0ac666c8ce9064a0cc445a863319be1e940ee82c705860ac463287570f961f7408984fd1bc2083e1078800916b33a466c8331064a201237cc0fb02220e1c45a8ce722821be46744a4b8c9619744d648b5866e336c1c8840700d20dbc2958cd68df3101c1bd88b5085212243168cdd0b1e155a36ed04d015d109e1288243036d0c162ab862d084d0a360c4855f0e4104a6182828d02521b7437c49f98a5a163c8c1436786ce108a4cbc405132d27a62448d5293cb0d947f849d5879e118420e41bd873a0e0a056cd5b1cd6320a035c0331ab207346a4403383ba32440e48d49039634dc0168033070e0444042403383ba3244019916519c900ce6a481dd1922072c69b80331ae6407c7cd8d7c806735240ee8c91039634dc80f8d7d0142) (ReplayFast.packedGroup 6 0xe0c20c81210baf041449545ab829a43e42d5857d083204846f081050b8f24b4484880311fd16ae2c183ad0149169e30c800909b20c8432080a48ad30044005839f22f60e0c35489ef0acf0944275884089d3002c00483a506960f3c78a44d99eee004400585f70d0e46347b844698a9605bc2a385512052068c1ec89ce88c3012c2e38241049a44a40db845716e6068c4c18b4320520f7c4e7445780ee073c5a190291dea2f42210cb6f1fda2f321dec5fb0c3a1eea193c2510cfa13a217ec6190bb21a9433242fb88763b6a16cc2791cc109d68488275021a322a16ac88f07fa28c2168c1d119050aee3e3869f0f8909d68488c84846b105c1d59142826f09f422b860b0bba2baa065c095040d01865648061153a04dc13a8a2901960a7c15d8b0f057e0a9c4988ab50ffe08d42d789cb042a3ccc53742bb95fa08dc49889cb054a0b62065c2751452018454e813701960ba476e8aea819709d45148b0d00c22a7406587170e0e2b2457d86a3161e1b3c2e68d5d05a20b9c55a8931084218ea13ac137161a018454e80cb0e3a1b5c38b87070e2a1bd45648afb0d4609ac15d8275161e1b3c2e68d5d05aa24c41698ab505fa185471181d10c710b5621085a7042e14ec4e59031160509d615d827504463e04193896d05fe0bf410b8a6f156a272c3a982d517510aee15e82bb161e2bf449841379cde2bea065cafb08d22b2457d86a30196272c26c82171451032e1fb80cb15e501860308aea8197016c7074061961a2b2457d83fd11621a8c06583f715e62c5423085d104d6018437486fd026d0186278881d011e05340cf89cb04fe4094030413795921184351826b1f020c9c4b682fb05fe29bc04a8e3d0779032e5868ac915f60ff445884610d4609ac38e86d71f020c9c4b682fb05fe29bc065881d012a3e4409b8b0b041615a46fb4461856e0ae44988461161d133e21d84ce88c32bac1fb843b0bc6118226cd04715d62c0c0b988ae846f0ba411b448582ce4002234c3fd116111861ed83c915e5115e3628b0a877b0ff41fb88b11b762bca16dc27105b60caa16cc215156a0b6453742978bb644da137c267093e061c0a985d7011e1b9c375870b0e1211cc26c84b7042a0e4465541bd8816110209fcf2106a104a62a48c7c81cb039c09440c59e4a0262018c26f027e0c543598deb118e0b8c17089890bee0244199827904fa06f403681ef03d203942d0856b006211dc0628867093612742238681088626b42f383b91a5e181414b82ab896a35ca14bc8510fa61c6c3c940c588ae263a018c6b3118e06f40f781c9062a2624170813f04de07a403f80e50b4a16842b785670ae215ac2ae806d066609f413c825f048e37ac14f83bd0a1e11842348379131e105c7b98447052e02a404c80310302031433a8485090e317214bc4f10096031415585ab052e1cc44b942ab87fa0fdc43d82971105031637282ab0e6e03144e9888b07f6276a39bcb1b11760fec58c42ab92de0aac4ae429781ce0a5a398c95f055625d2372cb1d10e222f2234c56f062a1acc199827d048e37ac2368867231e0ce42d7892688c3159c8cd88671b6e3b021dec6b30b42159c2b8806d062a0ccc13c8deb077a466c4338b8b0032018c05443bd8d660c54199827d1bd622a2072c06d062a1acc199827d048e37ac1e183c5077a11a407286870b7e188c31086e508d9039618a86b31bd60ccc123827904fa01b41e183c508d2039423088a881cb164c2b3856b088e0f141e1886701ca1d1c4e18d350c0a1cc43bb87870e6a22043eb47318e361e5c39883fd0f211c6e0c381530efa1d1470b88548c0b1d443aa81530ec511a6359898f231e18142df86211b6e0fd445441bd862a1acc199827904de37ac23483c30e3606f44c7918f0c0a18842b88867171600640088063014506f618a86b31bd609bc199824704f209f423483c30e3606f423083c5115106f60de837b160d06f61e283bd08da06f419c86e48e37004c00580631c891b964f38e8688d30c543598333048a09bc05580a708d21814104906e88d315c45cf426f918e0b8416686b3062a0ccc1238e5f04de11a449d916f00461194433446984de15c418a86b30666397c1238deb118e0b8c17082cd08d21a24232845f08ce360443384410dca1d7c39783f90ec11b9671981ef22c916ae4a988df129a226448284d78bae054c37144698ade159c3408e9d027509be18a86b3066609f46f588c705c60b8430286871f7e11a423284670b5e4664391413f89ae09bc18a86b30666091c6f588c705c20b342d586210dca04fc09d80971d391b9618a86b304de135c6f588c7059a117c34084690fc60ff439c45ab8d12117c23385ab0c23227c1fb889c8b570fec1fe8ab689af231c18a86b3066609f44c482cd151a37ac45182e110f911a63108623062a1acc1998e5f0c0a11a41c1426f918e0b8416683150d66262413784d70b5221f454645a984fa398226bc6b3118e0b3418a8deb04de228c307889a84df0c543598deb04de1a1c2b5914f0d12231c17182e1059a0a7c4c4833304be09e426b85a911c6399430883fb0fbd16a62f685a91332258c47d8a8f14922a2c54480c10b9a061418484f7119a1a742d58f4d0c0116a62f6821f016e245448788c1121a233c47b889909ee1a748ce87151629135e2b5855d112e1ce443988a50e6e))) (q (ReplayFast.packedGroup 6 0xf2c0908e1d037d0d1689a88ea85833bd4032854b0bc215442a384bf009e0bbc05d86430cae00b4006810917b210b47fd40eb8176195c02784bf01d60b047ea8db085833bd4075c0bb0c86195c027802d0022002c25f85470c5a2dcc6608b7519523fec0868429080a331c4dc84608177013c01684bf0c5a02ec0758b7319822dd46678587198e0d3c23040eb8176013c01684bf069902ee2a585e10aa2151c25f82fb009e0bbc05d84610022002c1dd8065070603ac085804f00562d340ac854881d7178402780110016118417d83bb0c3611a433340bb88c21364027802d0022002c25f85470aa217842a582ef05820e741a7838301762dc420b812501d62d72160c5e1009e0b0430e8667089a0b041b980110016151c2a8854b0b4e3c3a160c56908c20bec02782c1005600b4008800b097e151c2a5862d0706115c4f383b5200616ac2d383448b5732fc6618b31195d0d1674783448b4f15a4015802d0c5a04342c38c1708d235522c3c40508fa108a2b4c461009e00b4316856916f62df4662834f199611e6202847908450d3e008800b0a8e0d3a2b4c04f00ee3bd46d441598c3a056226cc2fb005612fc1b283c105f5118617d802b097e0d92216c0fb020a106478c43e5824609d449543b1873e0e160ca8e0d0afd0d3e4dc839d0c363fea1a6d08900c90d166588cc91d4a31c219fc6bb13210bee027854b05f50c9e2098ffa860b10547fd42fb87b22ba2027c54b02de0c14193804f21f217e425d85e1005a12fc1d8833f08421bcc005854700220e0c2c385a705f50cfe1e3839b073e400a17dc54b02de0c14193804f21f217e41d8802b005a002c25d84bf0a8e178421086f305f636dc1a742fb869a13aa027c2fb060a00ac016854b009e45cc052404f809e17e41d88305005a004400584bb0a8e17842a5833f07060f1c21086f2867f0cfc027832707620c1401584bf068a0e941a7cee9069b4264454433f809e0bec160802b005a12ec25f85470a9613ac8018195073e0292027c32707620bec18286490caa1984160802d0022002c25f85470aa2152c1a6804f07060f1c2bf840d084213647fd404f870a00ac016834f00ca435c23083e5009e3a5467c404f867e00d4576804e869f30646638f0719650d361d882fb060a192432a802b005a002425f834d069e0dcc1cd85fb08423fec1e4843f01f610b40328c73198e333c2408fc2885b341430b8c5a87cb30640f08c54867f0e1419f43b18caa12fc2a3854b2306152c25f84bb02de195418280110016151c82783b107ca15a421a842d0c9243e42fc802d001a12ec25f85a707aa10847fd45a7868a3e541f943e58b0e382487c43b188720c14330802d097e152c1f2800d076115a621c80110016151c82783050caa19840b7802d001a12fc2a5839b073e400c70490f907620f968c4892a876310e421686611e310bee18280110016151c2a582fb22da0e8482742fb8caa12fc70483050c921984015816f005a17842a585a7070a0eb41d583a72006108487c83b11c4210d417d865f0b5632cc66383e50ad116ae0848d568b4f195425f8e09060a19240b7802d0022002c25d85470bc2152c1c184210eae1bcc2fc90f909b1108602984208af307846ae43b1897e00ac1b98385005a003426c8ffb07aa0f8c1d8856999660cfc60c43b1870a019407d90d9076236ca26ccbf117fe0edc5fd43058a9617842a88547097e002c016802b060a002425d8ff706e60ef437985f920cd118651f8a410d2e28da1dac3a1074e0d7a193c655097e151c2a59182860b195433082250482092c182846116860cb45a08b57167e2ce41928a06860b10447fb42c1897e151c2a885e10a960b04182865505dd0c1612586190022002c344820d222e0bbe015802d08c22cd459f83b516950b0616086190bee05d4015816f005a004400584bb097e151c2a885e10a963fec26c832708ae100c1de841907960c144c786f30dda199c177802d02351136015802d097e30542348cc0860b18b432b86550d5604846f081bf921235540828065194e31ec64d8e53060a01a47568ecf01d606fc2268a2a88af0e0c6db839f06bd0c9e30c85f7005a00342d38e471eda1a3477586570caa1aac859832702420414484895108ae32a226cc5f7231a26e44e6838288af195432b86190bee00b40068f6d1dd642cc0828064858318642fb817502de00b400684bb097e15442f0854b09b215a432b86550d521aac35282c11dda3db4775824b064e42cc87c8121121213a21dac1cf1d5d0b062b486a9005a151c2a8854b076a115c26c86190bee05d40b784bb097e151c2a885e10a960b022b4c4d90c3217dc0ba816f097612fc2a385510bc2152c344824b05830b047fd44d98c3200b4008800b0976151c2a885e10a9611742b483a90d0619ec8bd84d908af014c22b8b6e8ad3151c008800b0c3217dc015816f005a002425d84bf0bc2152c2bc85a721f215a4106824b20be3fec4dc80a48b4f1a9471c8243041915e62fb8011001616ec2c3918d070515a633f86ab0caa195c2a380110016117401684bf0a9613a48558175005a1544091890889d336c477a8ca8858318642fb802d001a053427482c11c8e3db43468eeb0d1e195c32a86ab21660c9c090810521f2171a274c02b005a004400584e90ad2169c34786570caa1aac35285ab0af2) (q (ReplayFast.packedGroup 6 0x60e2168323023e192408f842d0e6e0c8c30e833711b5047e02b842d03060884441881b0a26047a0c1c0570306218a0c2c3390fbd060e02b81830a32206a0c1c05710de060c42d8e2d1036384c3ec8857004a00443cc817d0431060e28284e68257146482440bf89ea061c15084d680af10b435080bf00ae04ac0c187531106453c2d78e630309060e05f805703062264414412b817e015c216812b057e060c18085c710a22072180cfbf10160dc408f88510a16410a15fc42d0d420afa0c2c301030904ae05f8057085a1a8409582bf8ea6220c822831b030b061441e822184420afa18dc42d11060c0628c880e830b12b43c88025002238b4273817d0fa2086441f412b817e015c0c290450255060e19c85dd03061dac1eb412b817e0614095805710a21e2c17fc2110f790afe140850d0dc9061602b842d0b8e1f0c3bf871b106a17cc063818510a60a0410a8794830b205c70987951e06099c0c287d502a62652095c0bf00ae21443ac80bf00ae214400c8371013204ac3d442218a9a21ea0c1c339086e1f8203dc33b066e204c284878a80af10b434f832300320dc43b4861d0e8e0afc02b87e70c4a453c04c807a82570f1404080a680f70c8c3a3831b0c4a1cdc30e8e4d053a04447214057857e10b4191869f00f61cc4216812b0e6e0c8c3a3861d06760cdc02b8ddb063e060c3da820b1d6e0f1404080030b4602ac2a6805d0a45060e2168747064618743f182170ce9015e39b83230c3a0dc402b412b8e6e1d1c191861d06e215c402bc2bb078a1cec040805680f70884191842d0d3e1cdc3a3812b057e1e04180861d04d2030403d86ef030615ac2b8865f03120aea0c1c183085a0cec19b84ef0cbe06240c382bb0e3a19d2095c42d0c3a0cec19b85f10be6197c41b856b09de1164128868a80f710b434f82bf0f02030415383010e8e0c8c30e86db0dee388c03d8571206e082c223812a80f70c8c00c8371057602640fe807a857f10b43a387370646187434f845f10560f1429e427f842a19d208fc33707820d6a05fc0bf1e0610b434f811f1056098619c85eb07bd047e07d83790672220205fc2bf01f610b434f832306f20cec19c8337112e107c22188870c3a1d1c3eb821f04c2175405b873120ba20dc1ee85f30b5e179c8a7885505760bfc10a86750a1209fc32f8189017e1b6408f86e70e3e1c4438484b5096618fc39086150aba3d043f340bf817e037a44bc42d0d42225c1ec882910422266428880a912f1a7c1ec882a91271f3c05b873e911f1d4c40488050d261fd2438c8710ff9222e1208dee910f0de419c87df0885220e43186a11085213e4278e7a84e70ce41ee423b84e608ea3d2c379004603dc3d280f28e8f1d1c34f869910dd2206459844290fb178c19c83d690f70cec2ed850d098921ce42186a310c1213e439884f0d32211a439c6a30d3621b2438c8650d36210a428c3370a321fe61df835a8e370ce419b871a8fc70c7c2b88eb68bd317a426647e18bba0f5a28ac33b098a133428a90708ed710b41bc83390ed6110c34f87690fbf17741ee47d390c2219434888628f8f1a5c4304469804a00442f084688f7f0c4487447bb8f5e1e4410887be8f731e04073c0e7070d1e9622f86ec89cf0cec19b84e68a771ecc429853b10c51e262f183dc8efb091419947778eee1df4427869110951df634b869d10dd1dde434886d0d26211a3b1c24b06651d8619d83370ada2cba0a8d103029e05443e9475584e208ea3a9c75310de1a6c42547538d421a5442747378e6e21a4351884a8ea3009400884bf02f904ae043812a844f178c113474790da1a54434473b84261ed239cc79504f21ff239bc69f0d42211a398c74b0d3e1cea38ec31f1d6d139e2b584e68e3711641f6467f8cfe218238bc5f70c3226b2384c261130d1bf61bd83710deb0b6413c91930b111bae19b805f06bd1ba640c881b0d22207215dc2bb0f7119d633a87988dcb0cec01280111f2e176c265468d902213cc40c467f89ee1e5233ec5db0aa5197e32f885a8ceb1e2434f87968cbf216434f87f88c931fb440c869f103518ee43288610d321ff231cc79502a61f5230ec86310c21a7c3fe460b9086218c34e88608b8f219434a88628b77073c6d045ab839a328a216c2c70859169e1e083c5102d15a613c91928a9320642a3c3f71019145e39e83fd103108a61bc822888d317940be442d992a10b42348d7689b3085c40b85170f2911a60508c47066e10046b544618bd608f222bc7cb055a1f72226c44d0f4a0aa43e5444d85460a843cf442d866e375c6b543d58bf2095412c85f71ce10ef619b835a877720143ec82a10fd10ed6410882b06720cdc1fe83f70e7e3f4440f434f875601bc20a8ed882e305840b88026869b091c72b42fb807e43ba177c92305420ae448a40e1849e090407042c180e2104478a4229804603cc16b80f8837f0f641ea417581763f220acc4bf191d03ae1408f96817708a40598ffa809f00b402780bb0cae048c05d81590d760b040758657009e05bc016854b02ea17e45b88b69021a25420bac0bb02b21aec2a585e10aa2151c25f804f05f60bbc005801108c20eec1c183bd0782190c7fd83cb1fba1c8a0acc54b0bc215442a384bf009e0bec177800b002211841dd8383077a100c1e080bb0c86195c0ba802d0c5a43247fd834f02b2) (ReplayFast.packedGroup 6 0x40d43b0844710260fb43298ff2826f04dc40d80190b9a1a3c36486b10fda207410a82170c260c0c3de87a90ec21534409817309ee1f3471f82b91e7e431438a90a50e4e149c339428b8672179c1454137878a024435e85e10a96117c2168717103a1a643f6813713a2404419845238a96143c26245158bb2143638b85058482409a277c2230bca1722273c2b50f4113361249074898318642ec8ee488e70afc43e82d888bf0cec2a584cc88b721cc3fe445783c601aa1fcc5e30bb20ed21efc5cf09e618021dfc5f50bee213a1ddc59d0b3219a21c5c1050eb50cfe124825506550cbe3e388428637176438b42278672089a186c5e30e2d0c2619c843b07bd05ce0b98308847f08fc1dd430b8f3e200c3da4309867617a211fc23f08ad08261048834860f21543a283fb10650c0610081ff19e50bfe1238257036d0b6639f881f07f22082167c6c50d660b3615f8265859a099441883fd106d0b363a1874b07ee1d0215fc37906720dc419b83ed05773a1c069847085630ce419b80d307e909961fd83f9108d097e2af830a80af015c00c8804811f0064047886e847f0ae415387c884530df47b540e5849e039210fc5db0a29086619c89b8831317dc8c64157857a2a120a8c6c90431053e349830c826f1b0487641258bb20cfa073c3a507150066316801881cb091c86d40c78d923ef2061c5f50b59006621680c700321ddc30580c3062a39841228e6901ce0b64072869d0f75039e061842d018e00643bb80310c1500660ab8019026e0cdc1df80bf80ba0d7200cc0c3011e05443a7833100320afc16787db016e1db200cc08f018602fc0a88157026e0efc10f812506f2008c3f580f901ce1db400c83112326053c1228003040d006600c83710311087e198812520460b34114876d01ce1faa0a8c157018600c400c80bf024a0dc4061815702a2062604c818881cb03943e2418980223ef205fc13702ae0efc06180bf047e1e9416c833102a2408c08a8189043d08fe05f813702ae0efc06380c3011e21b43a7878306260ccc12f823f0981097e098849a817f031c061808f017e21b43a7878306260d3409d823f88b60fec41d414f811e030c19982790f3609141248331018e21b40ab8091026e0dec1bc802500220ce419b8f890fb6408c16787b702ee18ac0a785591c963e9469a84f710b902fe0ab80c3017e0c5416c834d02a2408c595821f8ede1dc41088774817f030c0ab80bf1cc20cc4138803105ed055e09b833702ae0f041ae415782ae1d2402e813682af055c04788650e36432a104c3fb0e91055e0ab821f0f85055e061808f10ca0c542fb813706620ccc120820900960f0405580a902ae4592104c0c70186023c4328315066609c43eb85d5066e0cec6ed885900ae09e439c818704f61d2c33f825f06620a7c371814f0411087e06380c3011e219418a833304e21f5c13d874b00ae1ce410882098f66408c0ddc0b70ed104de40b80c7018610b409b82d90dd104de06181370f1600c40a882ff0f51062622f849882a3398412283151cd104de06386e9085904ae0a887930f0e05543c240c7818609f404780c7213a2192063c0c3011e16a430781368187015c061842d00ae1874400869d0fea031c8c88648824f049c1c340c780ae10b4400869d0fea04ac3e58265043e023c404845908be1fc43bc80c70fba0ab40dd40c7818e015c40085ed085a1874047880906760ce43128e251e86453c2ae856b0576197c1848189047e1c3c7c782b10fed06ee02b842d10021a743fa81bb21c61fba0ddc28700ae10b4400869d0fea04ac30e82f3078a054e1dc8d508257015c13f87ee81871ff43f7812b0fd90306449875a817f0c54426408f80ae10b433780bf0fa6054c3488801018210b4348808f061e1f5c1988333059e09ec0618768811f10b434887d706f2008c3f38331011e0b843b480f703760ccc18987b8837709ec061c0b70e95023e21686910fce0d343eb82ad060e175410f86130bde0ce419b87b503761f14188876123262164122825f04f209ec04782090f2e1d2c373855d030e1c9c33b86d9088e030c1fa8836837710b434887b50fce0cec19b81bb01ca142437e88590abe352a072c7b504221e5a047c25f04f2023c0a78796818302fc02b842d02a61a4440080c105ba0cc2060c271057e10b434887e70ed20ccc1a683131eae1e043a580c101c90afe138830f05960cba072c61306720cdc15980e5088e114c1f6883682a720b4337842d017e1f4c0488057100a054c2f582bf04e20cca15fc37b06f20954187919684ff0ce44594153817e10b433787d302a609fc28e86e884ff10b405f866f0fa609fc3bb4153817e10b433787d30eee054c13fc6e9066e1fe20a9c799017e21a43ec85d104ca10b433787d30eee0cdc278827f10ae054c3748507077e216c1ae849f00963e6436f86e10e161bc423984b70aba14e42d0427f817e10b433787d30a1e1ba210cc2510ef902fe05f8185105102fe05f81838c1e047e0c2880a817f19bc02b842d111e1ff442887ec80af10b419180570cde1a5444787470b8e214440d405780ae21bc216811f0e6e0c8c324861d077e0cdc05f857105760d6c28e827e817f015c437842d023e1cdc191886904d6060c42b86490c3a0efc19c83371e861fa41ae835b105a012c283851d1166197c33a80bf0fb1))))) (q (q (q (ReplayFast.packedGroup 6 0x10b4042807b07860a32042c42d004600c603d83c3023d008e3168379004a004400f837100f600c401181b9010a10b44278871077e21ac28c8221044a024471683d702fa04ac0b985a50a86292c6cc83671aa10216011803100f60f7c02e80850caa11ca042c07b0062008c06181b904d20f7c02f80bf002217640f990c3018e191404241f38676144c26240bf804600c40dc80c304d2089403d83df00be087c05f81f3205a07e4095822b845607e40b94225844a187c063422b9aa2000c7bd8cea843f06e401180c3219200c413480bf00f60cec012801106720bb417586570c8e087c0bf824b049a2fcc001911b040e017c3ce812b04d9030e03d833706ba01ec011805d0d6e030a0dcc0bf05ca0cc419f81b90636089e4c0822a837302fc17283310d76008c018807b22360174166411fa08221c205fc023067202fc3c4918a818700c416640bf80f60cdc05f8023006211ca060c3fb0ebd021602e84728047008c18180c121be021417485e50472092412f861f01861914111822b0486091c018811f22ca09ba08fc37900460c0c06090df010a0ba42f282270472092412f861f01ee030c322838a8187030486f808505d241d421680c100f6437c04282370bca00c41bd8371048a090c138863b07ae06e42a78507000639c4386408580f600c406080c305c6008c00882271c8202142f283790c7610b408f82390492097c30f864501ee0e2a08fc0c100f6089c720803106160b8c31d842d0bca088c19d83390cae191c2fc811f098a13643d542e3844e390435e885105c610b2185c0c1044e39043f743098a3a1baa0dcc33b0a45030e06085e5061240fc36087ef207e1b0435e80c108720bac03d83370616030c1ad835d00be000c0128223002210fc0bd81b9041613643ce443f85d64412185c223099a08aa060c0c1060710e443e849d0d7a20a2060c07b065a460406042e3905e20ac34c87ee84df24ec1818496823f0cdc1ad835d00be1482063c5f50bb226b2018c0310d52031c30c8fc1023e20a20b9c44d0fba139c3e4403180f600c402f80c7223500c628a817304de10b401885f70c32097c0639071023e004422d87b305ca0214056426f853e00c42fb861904be031c83881f302560ef4278833b06721a3c3528647061609b45f9417382e6178c06382fd076905ce01883370676047c06382fd077a17dc30c825f20e207cc2908ddb0e2e19945f986ab02e507ce19d8d96823f0ef403d80910a320c341da85f70d4e024419d8339023e193424e411f80621a9c06380110cd210e408f4031818e0ef427885f70c32097c03d802500220b8c28e85070a1e05f40f980310cde17dc30c825f01220c3414f88250f9e1fbc411826f0f190fe61768fd685c710fc06383f90c32133c17186a50d520ed221fc3f905c61a94354843f08bf178c1da443f8d52031c30c8379067219ac21ac3dd087d0fe617186a50d5217dc03d833b06720cdc323865906ba01744fe873f10560ff441042e3818e18641bc82e30bb20bf438b866305da222a171c42d018e17dc30c825f00f60fe402e805f086a0b8c176845b0eca3f0444944358c32199423481f2818f01ec19b80c700be0d72063c07b066e031c186824f04823944196902713fa10d413243f980f60f7e19b835c865b0cdc05f40c780f60cdc05f83df065a031c2a88053179a072c3d5432d87be17dc30c825f06f60cec00f837102560cb40298e8d07f1114e31c8852865b17dc30c825f07be04ac2a7837b0676007c1b884531df219543308241049610b46a8832d045a0c943e544538bee186412f812b07f30fe4449860487f30bb488743df8bee0ef430c825f0ea20fe41ef89ac86cf12241b343f980a62efa1efc5d90c9e196c24e83b4877b0ef403d43d78a9e1692197c11122250c6e12a824b04550c0e1bc833906e20cdc43c42e7848a0944195425b86760ce4127825b0c8d0ac61208762851b0cbc432426988b61b4c216426384c6135a133c33300ad097e19d833909dd05ce692879c829f02044e8413785ce3f5a063c5e10e2d01ee40b8091018e01ec09b814f0d5a0c6c02b414f80f6053c40741378fda203c40e8137029f206428b880f066e202c82e8546826f1a6c21686b7103604dc14f82b909fa1f3209bc69b085a1adc40d81370e561b5c4058f8504ce09a43c5873d0a36132209bd035029e111c225877b05622032063c07b018e04dc40b809107f21c5a09bc0c700f6203c40e88170d7e10b434b90411031047e04289d0818f206c00c80c70d66205a063c81b003201ec40782bf0a921b1440b407b902e031c3c5807b0606206408f868f0d921af435887ed1036207430981730a220a3412f81370f79047e063878b06062064048842d0032206c08f87ed0d32207438b85e310150c0e3619044851b006434785cd06760ce439487071016179c1eb8e19083e14e431b41378606184c00c868f06720cdc81a81370ce505ce181861304d6006434785fd06720cdc408868d07be1c543858727051a40d433987bd026f111c2ae83ed1f3e2034229877a823f1af419d83370a120f14198849d0dfa19842d040c7878a004408f8819026e05cc40d86bd085a117c3f68331093a0b8c3308003018d117e34c8215103a3e1c3de4173823e20644088339066e006434786c90d62411c3f6881d0e2a085438587270f7a) (q (ReplayFast.packedGroup 6 0x38c04d8dd7187106c67fc8c3e832f18a414d41919866063e8b38c34831b165c777418787a63fea0c2c1d31eb9060e33d838482e704cc062415583a23632035c1d100d5053e0f88f64826f0c9410e4107864a26da071c40100960ebc05581071ace038c3808d2c825712644df41078256038c0258107036a053a083c0110256162c1d7804b06ba14b403680e31a5a06745d580531ef6041c4e28cdb1ac241341d68e01222e06bc2078eef1df21a2409b41518b6610720a7cd6501c634b40ce804b075e12cc1dc835f138a27042c6854b09f635ac34e89c8826f136c3d841078022162c036852d01c634b40ce8f7b19b60eb409b81c903de3d4c69f8d4f095a154c30d83b30712358c78e83870536041c1448cfa826f004470083ad00da2eac0298ee10c66186c7fc8e4b0826358a095c0e31a5a35a48b38d3e81c73a2c008806d1756012c02983af01c607b4054812b1c020ecc1c48d63222e3d3c6b08e7f1ad504ae84583b281c70ebc00180c79ef6336a060c3af201d00f629581ff007902fe5498aa50d322aa2047c5eb047502160c785031c1901ee1e783d11e2a43d202bce85014d00c60088191032e009a012c6a50419008e00889ef22c61a2200fcfa31c1a43e200cca35146613d44bf40118022006402f807a8033038c00880310046006402b833700f61b5402f851f06c1004601280110046006402b801f0c0609ca012c0311051007e01880230032015c06386cc8023007c018802500220ce41de808f205e05f43ef803106f6007c0118553218e007c4114031810a00c428c807a810b02141de4031866e01ec1e1835b06720cdc01880bf01820fb403d81730e7e20ac1fd881e818300c41da40bf80620ed422380310046006402b84f10d62007c011801900ae1a3c41687ef104620ac41785d304d61804392903480630f6403d833707860cb4011801900ae165c2c88309003e0ce405f86cf08ee10dc24783ed08620c1c06082730022000c00f80250bd605f401882870772366c6ca8e7319d903061d982aa80630064011803105e6054a05fc3c30046006402b85970612007c1bc802500220ce4358844107ba17ac0be89d1029e045c089812b1bc208aa00fc01f017e143c03d40bf803e030405f80c78046006402b807b0daa21840b9871b0411030600f80230032015c05f86cc811f008c00c805700f60f0436a40318032008c11f401f80f60ef401880230032015c1bd83790672007c19b83c107863fdc36a805d0bb618341238e8705b100c619c907a803300c409b801900f60f0c047832d059d00c6011808f00620de4060844107b103061bd8023006205542f38553011e030409b801900f60544365831501f601940c1853b002200940c1817f030a0ca40c38c99015a04ac3da87af00be06c41fe9099018d061e0088fbb07b1061619b8e9101863944132418385c23f5a0aac273006105460c28030826f008c09b88690306218a09bc023011e212c19c833702a220e47e8813682a3023c01183f7109504de1fe874c81830de4815844104c1023e018827f004601ec19b83c106b60d74025805f02a21f5401180310d8e01ec19b83c106b60d74025805f02a2023c060817302aa04dc3a5415580321a3c19b83c106b613c41ae805f0672200c1ee85e708a5030601180310d8e01ec19b83c106b60d74025805f02a2023c0b9829f058a0b0c0618e51018201ec1e0802306f61da43da828b0102154c4e840c187b210dc060872e811f0cdc0b986c7067221a43a683fb10721c6c1f690fb011d054627886c902a2141c287834d06620064047885b10ae2c1414f8799030e098c3ec413786720f741ec85eb086e06ec3eb403182aa00c4011882d026e00620b9c3c10659055601180310d5e09f418a8266826f1ad41da411f831a160a018c023011e00c4364882881c701ec1e083de806300c403d40c3848e1122018cfdd057e0b62011c023006201ec1e0845f0185031e39a873302aa1d12061c023006201ec1e083c306720cdc06182690e2e093c74380c706b2038413240c786720cdc1278e8706f60de400f80e28187030c011803100f60f041bd8379003e1aac15f80c701c73fdc02e8264818f008c018807b06b20f0406186ab057e09946ee8fcf04b63a42061c023006201ec1e083c3085a116c14680c305621c5a061c023006201ec1e0845e806341042ec850d004600c4042c3c300f500c6018842d0046169c4384031806217642fa802306760ce41b886b90d6e196432383c70482030c306403180621ae41b886b7010a0bf41bc82bf08d6031c0718d5510862194225883481c708943b287fd054a1f92063c5d9004600c435c83710d6e0f1c70580c706f2021417e82bf08d607cc11280e3026e09da071c0850c5a0094008817d07f204ac0b98d5508f23662063c5d9010a008c01886b906e21adc1e381f3044a17d40088645018e097c120860d0a3e430c07183f9025605cc5dd40e38bb200c435c8379067210d205fc51300f500c6011808505fa10b401885a70045021601185a7010a186405f8505018d02fe05f842d010a008c03d83c308b60ac41868828817f195404286a510fa0ed2042c0850c86193c05f80c7048218340428643017e031c01183710b360f1c32a80c386b2090412780e308e502fe01180850b3609a432b831b044e0cfc13440858046) (ReplayFast.packedGroup 6 0xb1478b8f09006a07b46eb81dd19ba0cf61368fef05e50b161628378838319e4365405180a210b2074c0e9038108f61668e4b1dc101466eb81dd00a210441368cdc829f08f42f5865b088501466eb8d2f067a375c21b82c503ba053c225866103de18cc0da819f06be01444be444b870e375c21b80a91aa23504136840301fd053e6eb8c6d18262dbc0a78e79197510de0ee82c51bae10dc6eb8c6d192e2dbc0a78360887f16fc31e80b31e3d10c60f7902887fb00dc77942c580e6029c7028431085a01cc6eb826d058a1044697826107fa0fc4032443584da103c161858d0976130c3ab43fd84da103c20680730a5a19840f583372262155c7fd830907f910c67028dd7080210b421a8dd7080210c221acc49168e2d242968c4d04da100c2068411081e3fec618833720c20a246a84431984e3b9c626442d9bae35b477a8431085909fe166827e886310d48ae8435006a10fc22584531dce10c2229c58b0a5a0ea4045444d8c5a10a2225cdd704d600a41978d51021a3b346eb8d6e887f10d46eb843e889311f465e443f806e0e4c7638c9e886f026c66e4435886a10dc6eb8c3b1bea34ba21bcdd7214e337221ac0351bae3c2463684350802304a21acdd7214d10c66eb8d2322163692216cdd71ad900d601a81dd806e0e4c6eb8ec71a8100d629c803503ba14e403b8034884707ac198412d825a04bc6308939217641b21fec2490bea2f3c5fa8fab23260fe60e781d887ef15c4232906e87af41a41eb43ed83b2085c571914d15c90f8616e83111ffa081a1efc41d21ba0f4c01343d7a2f210742d984ca878f09a401143bd8d523dda0c4d1590b0500d601a818919c90d3e1a789ee841f154c0a8c23702a2199a0c4c03519c60cf41de8035041e02841e381ed03110f1e66b807919a90e0e2c6806d03da0e0c50983a909310efe2c6854d20b10ef66328035806a0ef404e8c90877b375c6b943b58ca235420cfd169033e316a1d8c0791a810d861b08cba871705f42538936870728645088e31046e1bfc02f800e82b3017c5084035806a02740ac419fa2d2067c624433f804e0a8e1e980b482b30a8c19f4035806a05641bc437ba2d22372158c26b0d1204bc320801501e105660ac809f191e39e46068079181505662c7852d067a0ac40f5827502b2154c3168c8b1e1a09b20acc09f02b239e460442b18b1e37f426184bb0562048c13a88ee86f3375c64443718cf612442384367839a076c6ca4327848209340db90e486130eb4037857100460c8402b422584da09dc19340518396350201ac2251bae0c2401a916900a10c26184836706e2028461081cb18450dc66398c6700f231a21b3cd0519da01e4679430986ce027404f830918150d9e1b3809b1892072c62643679976325c1b0c079193d08961128035009607246eb833d06c20d9c1b88ce5031301b41cf858f1bfa44a429683b1098612ec1a7820303120d1c4f743719dbe31ca1b3cedf1a090d8601a82a3013a0d8476f8ccc86c3072404e8dfd1cf20562158c3ad0b1e37f4296834f00de080c1d88f790cae364c10c826b0312389411182b120c90d3e1288e0d10810d1e2968f170b1a3ec43219141162615547fd841902390a8e01a8dd71dbe35c2112cdd7067a0a8c11283471a0231bc0508c28868f0d1c04e809f18290d1e62b809b196d0a8e1518347069e028461181cd18490d3e63481cd18d50d1e67981cd1aa10a8e0e483ad068e027457f858f1bfa14b41c28f790986393430c86670d5609d4091809f1222247c1518c0e868f35440e68c4d0136327a112c1c91bae0cf41a38cdd073e0d3c03680a1202230b407d858f0a5a08921a7c39f16b22d6c63a858f1bfa14b41c28f79098612ec30c862d0cae172463b858718e208641ec8826868f072419e833f013e027459a83ad1836163c6fe852d070a3de413684c3097618b432b840303123074211847d182d0cfe6eb90a718750cee1d6915504d90ce64ac891c866f07ac875432d84da029a194c52d0b1a15fa18dc58d09390c2e0f5830a85871634161430d801a3f1a170c53105c100c601887c0861716347f1430983963032183c6430d990c0e296899a85e714b4880826c828f14b416683a90ab2080c175865d0826051c0bf40ff81fe0a2475341838752060a174c58d06610b8e627807918950b361d482cc85c3105410142d987564422167c21114b50b3620a85350405053e1d6852d0b1609b4589814e858b01bc0b8c2670005053e0a7833502e10b0e2968eee857f0ebc05442ab80da0a9620583ab04050a6e330811703790a36103858085170ea411b827e850f15a41998313173d09fe1d48b131bfe080a0b8c6610aa5031e0638dd7058e321a008c01102e109de008834e84e7004482740d580220352064c011019109be008834684db0044700426b80223c72134c01108b9099e008911684cb0044886426380223ca2130c011213d097e0088f0484b700442be423f80223e8211dc0111cd908de008861a845700447b9422780223cb2112c0111e1d08860088df6843f0044433420d80220f82104c0111bb1080e008838282d300440b440278022009a0fcc67b092d07ce2328022835f000c0d741f183d63fa20d7cf7b18c9053e008858b1c0206bc0a741d3822602cc78d41bb8cf6080a0dcc3251425038e2448fc2818f038c6eb80c681c7))) (q (ReplayFast.packedGroup 6 0x3b84083919b078e12f40cc84131da20f6c07085130e4505261d880b500da3c540a48329008a064a0a4c58b074a14b426f884100da3c5420b841902920686127824d141d02d60108d2f0042350403c8d708043031c1d8806d0042099c029852d074a3c5420680b50b16041c5898265058502d605a83b100da00841338fa91a6502d61b083b1004202d4036826718820ecc03c838918a102d61d88021016a14b40f790eb095a4504036826703420ee403c9084834306741d98f530712072c6d540b5876201b40108267016a06842598f5307660e240ed8d54816b02d41d8806d1e2a14b40109057032e0d840da819d0662355c6a383871b160a2419289a6816b008489881c9058612b42394021816a008469841b18cba1562010c3b10042450405a81b08043008406341898c523aca010c0530762062413581fb0042064a0fdc1fb016a083c7bd8cee841f02d40fd83b10312014c1718e7f1ef633c20fdc0b50312014c1078d31036339fc69d4149804205240c9402180da3c5402280210651062605a8d31016a0ee423d8d32816b02d406340e38cba172205ac361076202d40719141211a0ee2071c053016a038c1d881ef03120666296806d0752080c209858b162608f20c4c3b1016a45047558199031226ec22f83b8833339f46ea418986c20ec405a80e30a5a01b41d4820308260b340f78053008a424c10d84e30b9219742ab856d1d26118c0fd40e381c63ea46bc40e38762038c05a4107874a14b42c584df22a9038e8a08198816b031c1b083b1031209ac05a8193020e014c0d880e305c7163418140e381c639fc03c8c5281c730ac0718c62816b0d841d8818900da3c5413580450652104c16680530a5a086c79e820f06ca3f4c23183eb1d2615b415b807f0169083e2c6820e832701b478a83a50a5a3a7c2c58192829301b478a841908360e94296858b09be2c4c8aa8e4b0292154a158ce4d06da3aca0a4c64f02923bea0d8c2e318bd06260838361031100860368f150832106c84983a50a5a3a7c2c584df1c9608147b285530f623acc0408021056106260d88c3c804301b478a80810b1a14b42a8864f004102d605a903a809301240c44303874a14b4589806d1e2a104c16683030cf615fc0ca84e3040e1724188864f0cfa1b3212bc4651365041e1b08107015107ee1b28e968327137c1948193031105ae09a9093074a13942b68172820f0d841d8806d1e2a041c022832903f60dec0fd858d06c20ec40368f15020e011419481b5074a14b41eb815104ae12640b54257876214b4083806d1e2a011419483d7074a07ec2c681510ab20d840da91690662126412b437b843615b474984631369095e0e4854f010211cc259913b11ae23443508d8a83f70d841d8806d1e2a041c022832900a614b40fd8277041e0adc12b81c922d2461c2598f5283f701b478a804506520f5c0fd807f1ec90ca61d284df0f620d4431189d4856f155471d909484af06d41bd420f876201b478a83a506c214b433d832909c609fc32785530bb61b2c22a89b483f701140368f15074a14b41eb83df041d06666c383b882d703ec1988559039211cc259819d1af607ec23088d4820f0ec4083858d00da3c5420b83b90766361c1c48d78820f0ec402983a50a5a2c4c0368f150832106c08384ad1c960adc0b583b100da3c541d2852d1626014c0838efb094201b478a8417074a14b420c818904ae0fbc0cc416b876201b478a841b074a14b458980530832041c72584ad02d60ade2f08557039211ca0b5c3b106c201b478a841b074a14b458980530832041c72589e51df5041e1d8805302d60e942968b1300da3c5420b83610aa6041c0a48efb0c9e178c8ab81b522d2273a083c52d0762154c07d806d1e2a105c1d2805306c2008432785e5091e126419881b5020e06844db89d913460adc8794107866206740fd8dd5020e36c20fdcd871aae267c15b89b282d70e942968b13076201b478a84190836100c029836102d6155484a84ad1c96178477d84a10b0607ec4f2844d08e61c640ed8cf682d70ec4036805306c211e4234816b06f702041bd447988f20ec41d2852d162601b478a841700a60d842a981491df6193c2f29157036a02044a54149874a138c2558149031111e61d8806d1e2a105c1d2805306c214b404084790aa2008432785e50916123e74f84df040a27bc3d8448b836a252a010c3a51626106c3338efb03ce138c25587130b06008404a80f088f30ec403680810a5a014c1b0855308d205ac1bd4473a2d23d4a234c3a50a5a162c58984bd0972119e77d8f1488cb277434a89de866b120c1dc423f8a5a162c5898203047e0cd4161445f89163422229c46706a10ec61b080aa82570d8c09543618762026c22f8d2f08a63e2c22f8e0506c1114e229845f8762026c22f82c71901117e1d8809b1c0a0ec4037845f04ce3aac645445f9f52323222ec07919050ec622e84431f1635c41d88d2e88bb029c0368f7b08b6099c7d48ce088b73dec7558cde88a700d46af444b80520cba221c035086f031c6af43df8b1a14b46db83a507ae154c32183df083a0f3c0cc442d8bb61832212ce0d0b01101623e8405084900ee01d80b1004d0de60f5906c858b08dc37f423b8c961072028c41104d900d602882c503ba375c5d7803483bb00b403691232252016411d403580a2) (q (ReplayFast.packedGroup 6 0x5dc0cc90ab128202d40d0847f1aa107ee01584c32266058c0c9817e83f316341d2803f063a008408280a700de09b411280e7032e0ca20f9c0212266130c1d2803f063a02440b4854d0b1a029c082806f04da08940738197093224240fd41d78daa07e43664193874a00fc18e80711d9605a20bfc06f008a0cfc1364149829209c20b5c00d216d047e2138279023d05a6038846682a323d4478869711d5039e01f83a50ad608341a840838a9e0b14007405d81ce020a008c021002205a4055805b00ba153c4e3800e80bb00440a8816901560174141849d074a40142b5805b024609d41988929076a362a0b4c011015601741f241518022008489983a50a5a163458981510c9e190c3ff80ab005600fc02d805d218605f48028e970b92007403d41518a5a3d22083c58d004244cc055802b01950046091801081e3282450082a1142503460298b6f1dea2faa008c52d020e03442a78021002202ac01581ab20ea05fc00e8db700be0e94802858d012203c40a8816b014d03c606883a50042004405581ab007e017c802856d063a069c0488f51014d0346008810701e238a405580a7007e017c74b83a5200a00840d59075034e14b4037826108c6378c831833104ea1c4c1f580d106ce372c7bb8169068a07ea0aec91f12220a8448140f18022041c0109133015600ac02f85d701970e940388ecb02b9004608383a5004200442c6854f001e1bfc11b800b003a05ea008c107002240e40088021020e02ac015803f00c60f641d2852d01961bfc30c857f0686127439140cb804202ac0158107130a032c00883a50a5a0c340be801d028a36dc0a883a516260cc4053828508c604cc06b825c80230084055803f0056041c4c280cb020a03c427e820f074a14b4589864f2266190c2e48e1d014e01bc0eb852d00220f4c6db40f1804202ac4c283a50a5a2c4c083864f2266190c2e4802b01963874082817d003a05146db827f079e03c426081250d7218342c28243040e02546c188c31fb211fc6b740f187b2125c39140cba2660e94038815d058a01c41d2852d061a3c6475c8237056203c415781f3019616120aec52d1626193c3218efb05624382083c123020d0426560821314c5041e7b4858d0156008415684fd020e0574198810882bb00fc015848502ba017c1c08e97029744bc0134109820a163401f80210056018c1ec810908aa064c153814b12310a9e19288e683270f1c22f88ed11e213e4465410987b204142c6852d03921154084832512310426082845f11b215b41a1831b054e064c08481971b6d0a9e43a891b124104261538108863723844a74109919e085447b41079ed2163419882ad09fa3da42c683a501560424242805f200a15b42b5810703b20c6c5638ac507b50c6e10983db0d3229aa083c1071ab9042615684fd1ed21634055803f004200ac1d2806302120c6c1ef827500ae15c41da43df87be09d41da4109874a35741e3845f021223642b58343093a24f487b8dca88ab3544177ce7d1ab90ace22a8ab3150e0acc54d42ad81563da4053846504ea1634198826d093a065c1778d511aba27a487f83f70559119613a858d04d612741ec8dcb1265118e1d282af21610ab64a28901121a0ab4231436d9c9a0db414a44639aa23e9c6aa41998a5a125c4d0867b012a0662230cccf1dea37521dac3b521fd117e03b8cce88ab24bc48582ad11fd0bbe17788fb120e0a9c47e445394f2278c53d444993d62cb44ed43df807e0f7a0d2c8d7128a250c4a3893d034a23e21efc3a50ad6381c1a843db94de084c56443d7874a0f9c20983510ad611d21e3cd5d0af216aa1dacca112b6255a1d8c41521990dee1d2856b23360d421b3c0d709290d861d2856b08a50ca624e83311b9607ec19c8d1f12190c8e2ef914b164a1a54568431d8bf6421a0fdc1fb1aa10c3e1d2909307a90c1e54a82a915590c0e1838ef10d990ae615c8aa315790ae618182b9055a2aaa181ca89054e2a42171c195040e1612166c6d50cf23bc215ec3770b09047e17f811f036d0abe190831d0b09047e6f1811e84e332f477a8dcc847f32dc2248cb8847b0abc47984af11c9086e5918b1f0d322b3a107c8dd1d6225520fdcd551aba120c19c41a18a5a007413f4199874a15fc1a1847483271d9c3ae83fb0e59055e1b2834a820f041c084c109021a33120a5c2bd126902d605a8a0502ae2a5c1548aae829301946658ff91989041e49788e9057a245a05ac32322d62812041d0631e423a5a010c021006a357c1d8806d0a5a0e9478a80b504ce1034041858b09be1ec442081a1047d020e1d880b500da3c54207852d20ae020c0f781170cc243ac070c0e1053a0384121830f1c4e0be2070c2f705ea09c4713408386c202a40108d5106c20ec405a819f036a14b482b806d1e2a065c0418d951a420d9c144897901024482041c0b5004235441b0819f036a020c8988367076a0cc44bd4083876201b478a852d016a415c0cb80211aa20d840cf81b5010616d42e28bef173a2f3426584b3051226aa041c3b100da3c5429680b520ae065c0108d5106c2067c0da80e1076202d4296905700420d840cf81b506ca011403680e71fe23f4c469814b225e020c01340e186ca424c1d2806d0a5a3fc44d48e8d0566272205ac3b100da3c541d283610a5a02d42c584df0f6221040a481ef2282) (ReplayFast.packedGroup 6 0xfc18e837904ba02fc18584990e4601ec010801103d6003c05f830b1b961264005802b21360e9401f831d226614b406983e9012237c4325904b20f2015c2b880cb0c56118416982931c6624f205fc021002207ac03d830b017d037e296864b05220ec2058c129047e073c6d2847d1b4501ee005807b00420e9401f831d0a5a02c409d80f1017636da03dc021001600440f5913f074a14b403d80df0356057c2b48333062a0c4c2c490b1014e069c0d5803f04de26941a540df804200440f5913f098601ec4c8800b00560e9429680e704a6090c18a83110b1200fc1ec80df00c60d0c06440e7804200440f5800b0056439489f84c300f6264424c83a5007e0c741a68333204209ec00e8f1501ce3fec1e783cb0e45039e2df8e111f7101ee010801103d6002c03d816d02be039c0b28e5b020d0596325829105e1039e010815f074a14b4073864b0a96364c15e810681cf00840f5815f02da0bc472d8176817701b405340b1a22a0984053407b804200440f5913f0932372c03d854b02ad01ee010801103d6002c89f9133098600ac0c98e090162094c0bf8dcb093200fc0ba807b01760bc203dc3a5004200440f5913f1e2a002c7bc80e704a6382401590e5007e0c74899852d062e0a442c48ffb00f60f2c064c49901be1c8a058c0212266130c015819302fe07ac87283a5007e0c7429680c90c96152c6c98ffb032a161412e80b1053a05941bb826320c90596296809b05c503260109133098600ac0c9817f03d644fc6e58499007e05bc0ba8165017603541ec80c90e4505fe01f802b03d60e94121902104620074142816f1e2a192c20e83cf1d0105de78a8629020d05d63d687f3042e1e3a0b7c1eb02ee0bc400e829d0c523c520b4c3eb016206fa0abcacf146e085c4ec40918a5a2c4c2ad80138cba26ba005c0210022055c185849d0016008400881eb226614b40ab85550ab2024432e864b00260c3c2e44013874a0f9c209846d1b6e11ac009836082af002c055802103ba02a409dd093044903c6209830481d709e41bc40d182360bd205fce2d1c2a003a005c021002207ac89f849501a2002c010801103d644fc29680ab00da3c5c01680a91e2a03ec172834d131e412c7bc817f052e057c05f8dd102ea05a46b881a313d61a4c34e89ec817f02fc1dc8d76817f1124023c3b902d2068c6b8400b804200440f5913f092a0344010801103d614b400585550ab2024432580470a5a36dc136806d0149002e00880d1001602fc075864b01e21072075c0d1001602fc1bf8021002207ac0548045027616fc1e9826301d60bc209dc011004207ac068800b017e02a4022837f074a107431482f104c644bc0ab40eb82120a7205fc021002207ac89f80d10a5a36dc03680be81a3008400881eb226614b403891391e2a0c3c20c841b01a23bec7fd81b08017008400881eb227e14b407585550ab2024432e864b0276002c78a8047883a16e41e783651d2e00247c6804719fa08c4213818a8017002c00e880702f6109c7bb40eb804200440f5913f074a14b4075864b009e152c1938b13030e3fec78a80f1879e26d405440eb804200440f5913f1ef203ac78a84c3015203c40cc80cb02de057c17f817e833338b430482f1048618a414e4187838a1fea075c00b003a03ac09e41759b0e120c6bc4149829225020b4cc59080a315a0a4c9550d46247a09dce2d1cb2003a094c4890906369c0e78cbe82130c6485840cb83b20c8c0e183ed042e452c34e8ae6817f05244a481291dea31fa008c02100223c5c05f826b023902fe0088021017e445478b806d1e2a00b40f69133074a14b41a3811d066212640c9841b09860adc825808300be40146e5856d019503be2b88108817f008405f84c300223c5c89981dd0152424c07740f18ae23ebc4f740ef82d2047205fc01100da3c5401081ed1e2e0e94296904b0aaa08dc2c680830cce1bfc2138e150b963e34389837b017d032e0848a1e817f14b42aa858d066200840a680350a721574054811d01de088474984990ada032c0c380f102ea04ec05f82b51595061e0c38dd10d461a5c50d8a9905522ac20c3c18702760c941834187942e28341508a0282eb03c40ba8187093e13cc25b870509a9061e55c82a9153d05d655d82a9154104ee0e68d4c819735446aa8ff91aa5004606582e90021041e1d2803f063a00ac7658027030e3c52008c0cb0a5a0e943df8e91004200442618849015600fc015913302460cc4061832b014e07ec12081ab04fa05dc03183d9020e0a540d0849702763a4c0ba86ab21a615fa0bac12304ea08f4365857b12a213a2083c021014e0e9401f831d098644cc0838efb02ea06640e040bb84c60a8c78a40b3816602ec33c8302819702ac0108011019600ac27e8223098644cc09181d7032607e20ebc021014e048c13a80ab0022032c01584c30472091c0b284fd041a029c09181d7020e05fa065c0ab004200ac00884c32266032c2c68193024227fc0f940cb84ea048c49580a7024609d4055801101963824106c52d08c6008413083a5007e0c7401584c32266064c136822506da27bc19440cb81560084053826100de048c13a802b0022130c899852d041a15440658e1d0516242424b8d5108fe2502106c0ab0022017c29680a708c60084130812304ea00ac261913303ae183412381fb212a)))) (q (q (ReplayFast.packedGroup 6 0xea400580350a5a01b41018bab01e1032e053852d00da09fa02ec0210a5a01740108011019601bc133800b006a08945ef8f9d1cfe2fa2065c0210a5a032c82580a48197008400883a90a5a0294036820307aa03c2048cca51dea36b2008c52d002216340488552817707248878275041e035a048c021019600ac05d80110b1a002c29684bb0986058c048806f075a00e421a826d004e2c4c073838481db094418a83110849024601080910175039e3118efb07a61072065c0cb017503967d180d780ee32ca065c02103da02aa05fc24707e606fa05dcfb1002100ee01581ab02be00ec85d404780462892008c00b006a35ac01a800b0022008402381ed203e0cc405f90f301760c9469f81cd019502fe0088021008e07b4296904b203e130c25d833109363de405d80be808f00d400580d70392034c008852d0042029c073855303d60cc40728309008e11dc1ad80c881cf09b420784bb098615343ab40478016004401080a7008e09b4206840f0bea3fec07140e5806a002c069805104da065c02b832509362b3c15c83091c5a0c8a071ce2d06b638541418f2281af00440058021006a14b42ac84bb0986029c13686f316da3fb45e540cb94321a7450b40bf827a0c8c2fb86f3043d02ee2968e090ab10046023800b004200d4296801100da3c5c0f6904b013612647bc8dcb1ad6032c14b833107c202fc22980bb0892084451d8a3d0d2228e205dc05f0175032e00880211b9614b48258499001638241ad8af915821a7c57b40118042035c0f5833101ae011c0538dcb002200d400581c9004207ac06980cb0932353c1928acf01c60c2419140e39c5a038c37682b881c70c94071819b026d038e716802b02fa129c24a8257159a13d456540df97be2f847fc8be281af004429685588047035c01140d1996a16ec0694023994a073c6ce4011804212ec005852d01a200442a680a700de0eb42b38022802303443768021098612ec023802b001600d42968011014e0eb401c84991b9635ac18485670df20ccc6f581ab2179035e0e681e119390346005835b001600d470484991b9602ec6b5407b87a201ea023c04700160d7c06880aa81a701dc65a40d18016008401a901f1e2e07b419880a904da0cf421785f50bee03245f440cf9b7212246df40cb996636fc6e190f11b5d015e03b8ca4808f0084296805d001600d41af8057016a126402380a91b9609b44c780ba808f0084055849903da3de478b80fb00da00d400580b500ae0d7c064856f0046109c6e580470255032603080bb2296402a05fc98f043d02ee57d8af90d222bda05acdbd1b823fe46e34057801600841af84c313220a0402b84991b960efc4df82171581015e010852d00ae07b42ab4057801638ac296833b01490046716899100ae0bc4008407b81aa0fd202bce2d132202d2008cd511b5a3fe46aa400b8042002c784801108420e9426f87b10c32162c2968841162612fc899805701ca19ec0bc85211e0617647e589bd0b91015e2c583a50a5a137c42087b1162612fc74f91331eee0ef44c986ab176a0b340d6817907d204fa008c00b0b1614b401084bf0aa5002e00580111cb6099a008c021002200ac00582c100ae093c125824d00a609847658bed173a2e348cf8141040e03b202bc0570016008403d8435226202460f680a680f70e94008803f063a008400591330a5a01ec19840579cb602441d28011007e0c74010800b058244cc2968e8d1b6e103c20686f31ff60b0c8258559032e126c02b81c90176126c15c8077191a120464a40bba1e6054a048c3a5002200fc18e8021001644cc296807b866e407c26186f3065900761a6842704f2378c37a40118042004489480aa8023002c0109133074a14b4008801d1cb63a3200ec021001614b400e805da09602aa02bc5eb1d45007601080112266130c379809080271efc171401184aa0e9429682592126081c578400b804244cc1d2852d002207ac005802b007e0c7403d830b2136004c24e801d01d60ccc18a83130f7e037c22783d701c50076010830b093a00ac0f5909b074a00fc18e9133003a1a0c06f80570b920f9c80c405783d608cc32e82f10632113a00ec0210616127400e81ab005607ac84d8c61074a00fc18e913304ba0fac07280570cba192c2e4841302d1015e83c91610ab50076010802b03d6426c63083a5007e0c741bc8f0102f6007402583a5007e0c7405381350266097406b83eb1d01012e0f5909b028e3c5a009c52d0042004403d8013017e03ac1858dcb0932002c02583a5232602ec02e831300ad02fe78b82e5209502ee075830b03d60534296800f1e0238b472082cb05ba412c83c855b01ee398471981a48027004403d800b019602fc01f83a500be401474b8013079e024678a826d0175004e010802b03d6426c1d2803f063a44cc048856d0026008401581eb21360e9401f831d0a5a412c0538057025a042406840bf80420044065807b0486094c05f830b0016033c1ec80c8819f00840f5802b02f60074129852d07de0f3c6db40cb802201ec00580cb00bb008401581eb21360e9401f831d217606ac899852d00be401474b805d07d202442b6805700da44e4825823b1e29032e010801103d6002c03d8c61074a00fc18e802b21360de412e80cb019e3a02065c021001601ec008802b03d6426c1ec8c61074a) (q (ReplayFast.packedGroup 6 0x8d40908105121623fc1508916805b00b46568ef51b6900b60168077195d00b67fc8ef51961007601a800b0076004400c86570caa1634010852d030600740368f17005a021401880df008e02a402c80390411011e78b806d0b1a14b41d685830072024c104403989761634059811c8063373c016c021001600642c680350076004402785510cae00b4018835b003d00c601a800b0076004400c858d0caa14b40c180f0805b002c29680190b1a00d401d80110d4a0e141b980210c8617d47fd81830aa2193c32b865509fa05ac05f860c803b002c1ad8035001600ec00880190b1a195c2a88046803300d4005803b0022008400c801d1e2e0b94198401d806a002c01d8011003a19841988018803f007c122802c803b006401a800b0076004401080a700de00e401880e3004200d4005803b0022029c0378039006200641d681250a5a0d7c02e804b003a014201cc021006a002c01d80110032029c1d6806f0072016c0288279050d016e1d6852d0f7e0322028c54f001e0b7c041404b823e3e8a01cc54b00c500c629684bb0986152c13f402d828a3c2a00cc021006200b402d81ed003201b41338035001600ec00883a905c23c5c2b2800f04d6012c04d80610071012e00c80310a5a0ea40368267004200b402d8f1704d60f5401cc04b023900c600c8035001600ec00880310cc2099c011835b0f4e153c40a403180320ea402d8035001600ec00880210a5a02ac01580a700de00e402881a91aca00c4058827704da104c0d381ab0076017c5d5807b02e6172427690d08163069c0d5803903520144037802b075214b458990bb026605cc02f822f094e38bc2bd80d50b6216f423a866703d63d92018c3a90162153c041800f1e0209ac17580311c662362058c9370716129c0bd81eb058901ee2a785b10cba14240118a21144e13cc5114061849209640db405d9b72372406783b880a338e471485d906f209dc33340198042014402d852d22b600b40f68f1700da00d4005803b00220064714805d0cc2407417984330872387409c80a9043e017c0308dc719fe36846ae89691a4d018607590f31a7e0734066405d806a002c01d8011003238a424c80b500c20d7c2138f771b960172030c02100a2372c00c805f006a002c01d80110a5a016c8ad80b5093207b471480eb01de287a028c035001600ec00880191c52016c296807b0cc2018403783ad00a209b413980d1086602c42a78149018e0fc2058c035001600ec0088661004601bc29683ad04e6039a030c07b006a002c01d80110cc2006403081c90a9e015c05281c90162034a030c035001601ec01d80110cc2006403080a481cf14b42aa8021006a002c01d80110cc2015c0dc80cd064a17dc2b7856b0f464344746407b806a002c01d8011003238a4010807b039207ac2a780d301ee126407340f781a6015c05280b1864a017c561407b8932029c0588019006a002c01d801101a2372c03d8035001600ec0088e2901d7017c02e40e79b9601ec10d40b1806a002c01d801101a2006471484271eee12541af80e701620172030c02301a6015c192815880bb2bdc560869900c10066010805b006a002c01d801100ba153c00780eb00da3c5c1758019075a0bcc0414019806a0084005803b0022016c02e854f001e38b4075802d1e0233f403680311e2e0bac29680a90206407421984390272087c101857301ee00648798d6b019b0c9450b86971435006600c80cd12c103de07b90f3039a34fa081c02100b600d4005803b002201742a7800f01d63c5c316806d05d612646e580830ae603dc1c1897f042a27da07bd0b9059e26ca078cdb91b863fe46df40eb8042016c01a800b0076004402e854f001e38b467e8f010a5a029c03783ad04da0c24055802b1e6a03ac011808301a6015c02882f304e63a340a88b6d02062e6a075c00f1c5a179401d833705d635ac24c8dcb067238cc06f8efa81cf0d7c50f8a270d462842065ccb31dea36fa03dcf7706420c7c5cf405d8a5a008402d915b00ba016c0058021006a37ec0e481eb01a6015c06b832515ae2b7c27c89b680bb00d4005803b2072004202dc52d006a002c01d80110a96008425d84c300b609fc03780ca80b700d4005803b0022152c010804f00c6039c0758e2902be029c0368f1700b2017c02d820900ba01ec21c88a881d7002c01a803b0022152c03180210aa203c407580a71e2e10e46b5815721e634fc19281cd142903c62a585510cc203ae24c8dcb02ad039e0058035007600442a580a900c714b41d6826d069e0e1202ec4991b962bd201dc05317b900460058021006a14b400883a9007601742c6867b0f7e0e140ca857f20960b0c185855b094e13ac0e485bd1d6602bc16d817d024600ac1b182b300ad017601d80210a5a018c010805d007600440738039044a06a4124833281c700e40d480c9866203ac19940638846156201dc0110752002c296803b0b1a19ec1c2855280770044078806f04ce017401080630076002c01a826d07ee12741ad8d6b01c60322078c0210a5a00ec82580a680c714b42a9803b80160d6c02e80110016008401a80e700761534112809b0bea17dc5f48bcb07f22db201dc01101ce017401c81a900de099c010802b0752002c01a852d16260e143408d6b1ff600ec03190bf1c12127400f80cf0df1039e00880a70042) (ReplayFast.packedGroup 6 0x7441ec8a7113ea380c0f48c41186e0eec31a8a72819b107c2ae80870416039410080bb058e320c1ec80e7190e29841ac80cd191d039e1aa8a6081cb3b14071c2c7181102ee05d80bc81bf0f041e28ae881af0d647ba407d873a01f2069c41908363fec7b24069845a01a2068c0d1115a0f0445f40d1878622aa067c10d1ebd03361c890a2819737f400540c98b1e002a05dcfed015101861cf800a807721fc1e18876805312340de401d803a00a40578cdf01423b1461e40299916007603080cb01a200741a9839b1d12028406e8029183e33a406d88ad0b32339479d8cd5203e02ec66c4029803a0d4c1cd8e890142033c014901f019216647ba81ed1e2e12fc01d40298402157403680470052014c2cc86fb0aba311c61f86710199033e744848d1eea014c80f80c981923b1462140c99d8a311c61b80bb88ae433a029cec501a500a67628c32803b033c2ae807b0402035c01480530166007405a914501823c4c1c3811308223c5c0a780a5041608b452640538052035c03d820100da15741d1805305f6401429283e709ba02ec052901f0152082c06081cd13e629840f68ad31c4102ee03d8201175a02ec036855d214a02d412f820b14c217ac8a280c91499035e1ab80ce81a3032c06b8cdb01a202842008c1e81af03440508ec51c9230e206acc391d4230fa069cc331e76310a068c07b1c9210da067c07b1d8a029a066c20b1501032e63280bd019603346488599019e0e6c74480d0819f392464340cd98ca033406780a281a3325405e855d22e6205464680470a7d033e2938399017a401c26882010ac103366438e4918c9032e63280bd06b20d4c6048c110301032611680c0803b0e6400e404b8096067a063c04b060103060258d50817f012c6ba40bd8096322205dc04b175d02d60258d728167012c6b740b1809635da057c04b1ad902ae0258d708153012c6a040a7809630ea052c04b1a5d024e0258d0680f7012c66e406180c201ec64580a1187a35ec1c68cde80f70184049807b19c63b14620407b812601ec0528eb5183d02961c680a5040215740c78c33203e07b461b820b186a07344fd83c313e502961c68c431efe078c79d8c37203e30ca049c0a100f7319403d8617181101ee6328c8f0aba08047528c87200e0d540488c91041629a42cd8c951cce01ea048cc8f1e6e320a03dc5ff14d501860258d6d009632240258d7119ba01841c68c3a80c3012c6b88cdd1d4a10dc100806d0aba00a40308d2f203e354404881ed203a0e1c7898d6f00a6082c6a0836900f502460258d7308ae3dfa030c04b22ce3502029c3a30816080a025c2c71ede01841d780530096002c04d8c9280c33dbc1d7804b1ef60182042cc8f08ba3202025c04b075e000c7bd8ce48097012c1d7807313a1020e2088082809702147d483af009502161d7800308b60ebc04280910006024c80f8f7b1efa3352049c3af00063dec036822b0a4a014c06381551f16380c6714091875e06ba042c3af1ede000c7bd8ce68107044c220407d882e080a03dc1cd051227c2031c4df074a3b4445c83ee80b30ea403d4053a23a0ebc0058dd3018e0afc7b783af0016018c0418053075e02ac14d84770771014e042805321aa3c5a029c0531ede0ebc0058d3905de06740ed821d064a3642029c3af00a6020c04280591ede002c031c3b30712361202cc655008a0e9c037800b1eb2018c089859706ca01f402c40638caa424c1558f591fc214bc040855b00c6179c2654085875e002c7b780c11925020e1d7800b1ede3aac6bf407b8cf616442bf406981b602f2028cb0900a222b2031c3a7008a01bc13283e7168a3f4a011ceb30c4e008a030c00b19cd017e0fb803480bb0c943388ac880b70dac6cf8afe800f019c01b80e9000d01661a590090295015e7508436803b00742b184511dc501461fd8aee809f1b3424d404b80063dec670403d807a35bc01e800b076e361200dc1130822278400d80a90cda04bc04b8226807b0cd40058d75007a3502023d17f0d0a188c101403b8872156a01cc40901fd00d616a8a2c8063086c01886a30d362cca018c21b15c21a5c56f402d95862c2434c8b0a8047062414a80710405002e0058442804310340e9401f80d23b3a008c9f900210076033836e80330dd42bb4011804200642c68023006200d4005835b003200ec008801d024a195c32a858d004214b42a8804f030603b4057801f01e1008e00c8035001600ec008801d0d56195c2c680210a5a0eb40f383850afe129c011802b01fa0caa011c00b003200d401d8011003a1aac296858d075a00841c2915b024a19541af804b019500760108039006a002c01d80190b1a14b41d680110cae007401686430562456c011865506b628940b38091024609d40ae402d803a00b40238021003216342968035001600ec008865722b6008c32a80d7005624dc25380bb02f5011e01a800b0076004400c86570a5a00842c6801d22b6008c016835f01c900e601080190b1a0074018c52d22b6029a016c01d006a002c01d80110032195c2c680210a5a1a94016802b00620eb42bf84a709fa05f2018c021003a00b40158035001600ec00880190d4a1634327902f0c1a05f41228243094e0a32016c035001600ec00880190d4a1ae429680210b1a00748ad86570caa02940f380230e26015c27e835f005a))) (q (q (ReplayFast.packedGroup 6 0x106c03880c91626024c029807b016a043400f8068800f004c00e806100da14b4064803904560b8408e82b10122033c00389108073004c1c38091011600e40464013803a14b406481ef08623de431680d7003a03240f78f790cba032c030806d0a5a080c58982211eaa3bec250801281af035c029401d803a02aa049c01d0142002c049406980d2021200ec01d01de02140748067003a157410580df01b202340ce81cb12ee06d42cc89fa803b3c5c07680f1003a0472078d01f01da03a402981b3070d03b678b80d901d2044c1ec80ed01df07fc04640ed8aba082c06e80db1129035e1c3840701ae0e1a074c0d90169007620f801c81bf02348b381ed010901ce039801d1e76021489c8703012101ce1c3801d01b206cc05a401d80e6007206cc0a100cd035e080842881ab412481c8f2a81a701bc1524007800e40f2067c00719a5031e0038c648187001c67240b5800e307a059c00719d102ae0038ce68127001c0494091800e3362046c00719ad022e0038ce08113001c66d4087800e338a042c00719a902060038cf480f7001c5bf4079881641da03ac00300cd0006003800080cf001c03d4059865e008a02bc00700160002029c00719bd01361018229007e11aa024c5bf082a00fc15d846a807f10543108202806f170c29b8218805b02946fa8436800301ec05780bf00023bd405e809b014e06cc1c3913901d100ae173804c800300ac05e809b0182029c0c08001019d00ae08780c0803f3fec8ad401380160e7c064852d0afe21046c9400780a6001c0618053000e02fc16380a11925004650e888d07f6289a003c01f002201b41cf8013005600b42968203080600dc01f8007186a1bec69440078022004c016801f00da0e7c2968203080600dc01f80c9010e001c37d808b1a6a012469640078022004c015802d003e01b41cf852d0406100c01b803f0192021c6208c330396050c0fe804918723a8461f826b070e0164003917d188d01261cf84df009238d201bc02b00ae30f46bd8f090df634c2016c011005600b430b8c34805b0044015802d0c2e310a016c02d0022004c015801f006e185c2948c4100d6164c7648c47227a12441a98341187100de30b8529132e30fa016c0110056015c01b402b8142007a009c01f002201b41cf8057002600ac2968203080600b41c6803f186a01e4619403f819207b478b8f7901f61132016c38d187900ae009802b1e6e0e34621402b871a30d2009c01f0142004604380a300ce004400980571dea35ec7c58080802703242968087191e028c00f839f1f16022c6434011858e00441c68c08802313c402b8c8b003e019c064852d073e021c0098c871d42323413580d70022325424385ff163e2c5c42f8fe704d245d2009c4f1010a320c064801f073e14b4589808706aa414c258802b1fca11640088c95002600b2015c4b108ee414c1f18355007e00ac0fe8b5f191a21141cb8f13011a0e1c72783ff13ce009c06c80d302b605840b18f2280cf021c051805700ce01d40778f8b1dea02066a18ee71ac101d677a80571a863cdc6be40679906324479b8c8f1f163b9c64340378c2e30f200fc0a922ba002c05a852900ea3e2c21b81fd00d6015c0578037001602d4033838f01660ea41c9801f070e105c76480891f8a06ec0584075801602d407680aa80af014c02b80bf0122028406140578c2e024402b840b0752020424680d5018e3d2c03a8c3881ab01b4115852504ce02846218c35188201ac7014081812201b402b822b0a4a099c05380b5015201ac70180ab1f163b9c21b40578c2e020402b80f1188203547a580cd01bd03c6050809080af029c05980ab1f16015a040c38d012203c405080fd0a5a032404084311e2e03da07ec0a118863cdc61a40f7986630d461b84b3030903c600580b501db3cdc05440c38c2e3112048c05301220b1c6494091810e0244051407180e21044101409181860e1c05d80f1058e024406480c3010e323c076826701ae004464a85ff10bd03b604880c9018602ec1c3808702723234093896b06aa03b2048c0c301760e1c04880f1818e3e2c16380ed991a0ff46434091858e024464840c3817603b40638f8b058e030a076c0bb08220e7c03882030a4a14b416380ec81df3a6c6c440ed9922323c1688e028187321c7508c8c80b3002c064852d22823f94248867b00b2030c28586d2810314b4005839f00da080c064843301023de206bc00b073e124406b800b1fca124433d80ed0cae193c29680c9014619ec248839f096245d406185c30da618341238e5d059103b6005839f0a5a03242bf85530da21b2c280827d0859035e06b80a281870e7c19880c3116a165433d8491227a11bc23883cf230a3b0a075c3cd079618f4873822681cf340c8b8802881cb12342058ebb2025031e24680c6819b0e7c1a98348818f0d6475e4053810e014c163801c80a7033407280a10aba021c10580cd01ca014c20f8399018e0f64054852b01d207b44fa81cd0182112c07340e98152459c05240e5819a014c20f8ec507321574043820101ca07b41058c350a560f644fa81cd186e44e4073c01f070d0396762819080a7014c06680a10aba021c10580cd083e031c05a80a903a203941ec89f503d21c0c06040e5815202d479380a480a71574043820b019a107c76280a7188630d402982010a4e) (ReplayFast.packedGroup 6 0xb1c00480490046105c01380032036003c010804101f2404c2468fcd002a001c0188687001a00ec00c80050876009402540058032001400d8f2a8033123401e86550b3600ac00c400fa036003c011901b004e39348094023817a003c024901b091a011c0118fcd0232036c0de80e7005a00d401482990c22228a01ac40b091a010c17e8005081612340218621006a1954114404b80b6017a024c0110179011e6428ebf070d008601391468013000c00481150041002e0058074808b007c7444043804611aa003c023000d01060138f92800300e4000401b809e3d841ee401180360042017c353005d00fe20f800e807b124c21e8655088900160698004800f001c01f403b85b2001201bc007008d00d61368004806744ac0024031a0be0012017cfff000900b6003823680533d9c002402782620012011c3ab0009007e1d08004803b123400740199caa1b52007c005013a003a00bc1a3191d003e002800f013e004406d80dd023638cc01d40139926320c8b38c80801f0b1c01c8008801b001420b804b02620eac7ad8475003212447a190968013001400183d9013e037400888a707823d6c1f18011114e324c84180db1e8a015464383532111000e0018009001a001c0028417001e44ac1e0825b0469003e00280451c6a0122006c007000a00241028003013e09ac20b81310756012c12d8019046a3cbc88380f90046044416b801d0782037400880db1119002600281310756026400a9107000602740098123000a0eac6c08131013200548838003013a09ac16b8009003a00140018f5b078a0f045124009800a04c40fa83ab082e39dc6c0828f018a000c04c8015220e0b5c0258533013a010c00b80091d2609ac006823507820f142c084eb202a02b4512400d800e001409883ab013201047498e870b6639440fa84171cee360414780c5002a441c16b8003013a005c004809f001a09ac22c821f001e405405680dd0022036c448400f8c0e003c00ec03303ca0b42009c007000a105c0fa813107561234809822b1eb6371412d85331b02004c00f4003800a09ac001400f81ba00d2005c00b0072320c74d8d488017002c01c8005003a034c02783dd1e56340c0078118803b001c2df8036801f0014003802101a612341d582370cb20bac17682e50a6e08a400e84a3094a12a4897809f008a44ac013802d01aa00bc2cf800f084e1a1c0188d8f1e6e362a010c005000e12341d5840b0052039c32c804c8017001c00280210016099c163803d091a006c008809d1922320c79b8c8f1e9601462008c86807b001c0b8800480170b1c002800b0006282c0024039813a0012005c0051416002a010c005015e0b1c04e8c8a8037027c002400780de001600d8007000a008400880dd07b222da010c067014200e2003c067000e01442ca80b30022037406d848701a1001e01e80670042165400380c30156019403980c68043008400380b3090e10aa010c0c30c5e02ca00dc00500a5001e033810b003500160038021000a01da010c007018e030c003800500ae019c03980ab00b2023429480910116380c04380a10022036c78380b901120e1c1a980cd0042018a02cc067203e021405084b5002206740ea808c800b001406380c308ae077c048901f010900160f28004800f001c02c405780ae016616380c680af019c246840b073a01b400382030186149403980ab011a01ac05080111c06021c7a584010111014605180ab00e6001c061404f8b5e43f2025c06f0742080a024c06f00fa15d416c403d800e00e677a80c6803b0e74205801d009900b61ce840b009a0d4c00ec049006e007200fc40b073a39d468183c91e8d007674380e504a61a1a00dc0a1018d00661d0806f06fa006401f8474802704540114011814e02d404e80e2801b0e8420b813106e100160e78080800302a40068387001602fc00081cd0002004478b80fb03fe0012008c00d0016000405f8387014a071c054400d80ae000414f801b0022003432a803d01610036000829f0036004408984e1087e41ec0064011800e42b42088113075604c416c807f01ea0c5c02c400d800e138404d808301ba000414f801b02263c5c208814f222242b40058b01093600341d3807101d614c4297854507ba177400890a91eda0c0c00986dd0226001c04d80dd00020a7c78b8411029e0294053822d01b62212009c0a5033a029a008ce4d11920c0a006c29f06ba0acc27f8eb3062e0c64826809900d20dd40c6804a8003001c0068011000202740604001800e0274325853103de155c0648000802300342de85af0b8216fc2db800700da097c1d080c10136407c00383a1074e00b4053400d800e01b400f8013018207bc7dd901f022e19840068009003a004403c910700c100761b9837520d600740704011803e004c06081ef1f76002400680070136198408b901f001600e403884e1124a3d8c336852f01ba3bac04a9153002215042f384cb009e1b1c0288b4506b901a64698889016e2672027c661022e407c0f782f9098e013a008c0dd018219842ad806905f2131c047849b09a6012c1b2898b1362084c00840698d92126a01cc0c10cc200e47f5806180c20bdc17a85eb0ea901863b9829d0632026201cc0c10cc2038200fc01300ad0076101809701e5004e04e80078026024400e852d000e018403682030832)) (q (ReplayFast.packedGroup 2 0x1601c800180ea000405d4003a03601440028c83000632340178353192600cc0ff84d1000e0e546484007805e0d4c2cc8c931906000c6468a2f1916001c009866103e1001e6428c93191a007c0228037192a0cc402e4003803a000c1638005802e3aa2001c003058e10046438631007e111c0058c8a8007) (ReplayFast.packedGroup 0 0x82c7000a000a000c0110001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24459 : (runProg 6 (evenMask 217) (s24459,get4 s24459 0) p24459).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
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
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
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
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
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
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h8 h10 h16 h24 h34 h36 h38 h44 h56 h72 h74 h80 h85 h98 h102 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u129 := (R Z3317 u193 193)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u146 := (R Z3495 u202 202)
  have u149 := (R Z3517 u193 193)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u168 := (R Z3690 u196 196)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have good : Claims4 f s24459 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4544,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1158 24),Z5436,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z6702,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,Z3074⟩,⟨⟨(R u72 Z287 72),Z4924,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u91 Z1429 91),(R Z5583 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2441 44),(R (R Z6932 u16 16) u80 80),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3251⟩,⟨⟨(R u10 Z678 10),Z5120,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u27 Z1559 27),(R Z5776 u36 36),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2676,Z7146,Z2676,Z2676⟩,Z3620⟩,⟨⟨Z935,Z5321,Z935,Z935⟩,⟨(R u101 Z1903 101),(R (R Z6112 u16 16) u80 80),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2854,(R (R Z7478 u16 16) u80 80),Z2854,Z2854⟩,Z4244⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4596 u42 42),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5467 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2345,Z6734,Z2345,Z2345⟩,(R u121 Z3142 121)⟩,⟨⟨(R u72 Z392 72),Z4997,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1501,Z5635,Z1501,Z1501⟩,⟨(R u121 Z2516 121),(R Z6968 u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3280⟩,⟨⟨(R Z722 u74 74),Z5145,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨(R u91 Z1598 91),(R Z5848 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2695,Z7312,Z2695,Z2695⟩,Z3874⟩,⟨⟨Z1005,Z5346,Z1005,Z1005⟩,⟨(R u101 Z1988 101),(R (R Z6296 u16 16) u80 80),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2909 u88 88),(R Z7604 u85 85),(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z4324⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4658 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z1378 91),(R Z5505 u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2379 u102 102),(R (R Z6789 u16 16) u80 80),(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3184⟩,⟨⟨(R u27 Z518 27),Z5061,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1517,(R Z5710 u36 36),Z1517,Z1517⟩,⟨Z2582,Z7023,Z2582,Z2582⟩,Z3306⟩,⟨⟨Z776,(R Z5174 u56 56),Z776,Z776⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z5986,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨Z2780,(R (R (R Z7415 u16 16) u80 80) u85 85),Z2780,Z2780⟩,Z4092⟩,⟨⟨(R Z1063 u149 149),(R Z5376 u36 36),(R Z1063 u149 149),(R Z1063 u149 149)⟩,⟨(R u72 Z2055 72),Z6390,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2941 121),Z7786,(R u121 Z2941 121),(R u121 Z2941 121)⟩,Z4404⟩⟩,⟨⟨⟨Z187,(R Z4712 u56 56),Z187,Z187⟩,⟨(R u27 Z1395 27),(R (R Z5542 u36 36) u42 42),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2420,Z6873,Z2420,Z2420⟩,Z3204⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5086,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨Z1540,(R Z5749 u56 56),Z1540,Z1540⟩,⟨Z2627,(R (R Z7077 u16 16) u80 80),Z2627,Z2627⟩,Z3509⟩,⟨⟨Z914,Z5215,Z914,Z914⟩,⟨(R (R Z1868 u98 98) u108 108),Z6046,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R (R Z2829 u56 56) u183 183),(R (R Z7455 u16 16) u80 80),(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩,Z4164⟩,⟨⟨(R u24 Z1109 24),(R Z5404 u56 56),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),Z6580,(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,(R u121 Z2977 121),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4552,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1196 u85 85) u88 88),Z5447,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u37 Z2291 37),(R (R Z6716 u16 16) u80 80),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3100⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R Z4942 u36 36),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1455,Z5591,Z1455,Z1455⟩,⟨Z2449,(R (R Z6938 u16 16) u80 80),Z2449,Z2449⟩,Z3260⟩,⟨⟨(R u10 Z688 10),Z5127,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨(R u27 Z1570 27),(R (R Z5783 u36 36) u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2680,Z7162,Z2680,Z2680⟩,Z3780⟩,⟨⟨(R u27 Z954 27),Z5329,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1960 37),Z6134,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2858,(R (R Z7483 u16 16) u80 80),Z2858,Z2858⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4608 u42 42) u56 56),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5472 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z6742,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),(R Z5013 u36 36),(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1505,Z5642,Z1505,Z1505⟩,⟨(R u121 Z2532 121),Z6988,(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3293⟩,⟨⟨(R Z747 u16 16),(R Z5151 u36 36),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1645,Z5852,Z1645,Z1645⟩,⟨(R u37 Z2710 37),(R (R (R Z7398 u16 16) u80 80) u85 85),(R u37 Z2710 37),(R u37 Z2710 37)⟩,Z3882⟩,⟨⟨Z1019,(R Z5353 u36 36),Z1019,Z1019⟩,⟨(R u101 Z1998 101),(R (R Z6308 u16 16) u80 80),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2923 57),(R Z7622 u85 85),(R u57 Z2923 57),(R u57 Z2923 57)⟩,(R Z4332 u36 36)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z1382 91),Z5509,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2387,Z6798,Z2387,Z2387⟩,Z3192⟩,⟨⟨(R u91 Z541 91),Z5072,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1524 u158 158),(R Z5716 u36 36),(R Z1524 u158 158),(R Z1524 u158 158)⟩,⟨(R Z2590 u98 98),Z7029,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3310⟩,⟨⟨(R u65 Z872 65),Z5178,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1812,Z6000,Z1812,Z1812⟩,⟨Z2788,(R (R (R Z7420 u16 16) u80 80) u85 85),Z2788,Z2788⟩,(R Z4108 u56 56)⟩,⟨⟨Z1095,(R Z5380 u36 36),Z1095,Z1095⟩,⟨(R u121 Z2093 121),(R Z6414 u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2945 121),Z7793,(R u121 Z2945 121),(R u121 Z2945 121)⟩,Z4424⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4724,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u27 Z1400 27),(R (R Z5547 u36 36) u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2428,(R Z6888 u85 85),Z2428,Z2428⟩,Z3208⟩,⟨⟨Z624,(R Z5092 u36 36),Z624,Z624⟩,⟨Z1544,(R (R (R Z5757 u36 36) u42 42) u56 56),Z1544,Z1544⟩,⟨Z2642,(R (R Z7081 u16 16) u80 80),Z2642,Z2642⟩,Z3564⟩,⟨⟨Z921,(R Z5248 u36 36),Z921,Z921⟩,⟨(R u37 Z1880 37),Z6060,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2836,(R (R Z7459 u16 16) u80 80),Z2836,Z2836⟩,Z4180⟩,⟨⟨Z1138,(R Z5412 u56 56),Z1138,Z1138⟩,⟨Z2211,Z6600,Z2211,Z2211⟩,(R u121 Z2981 121),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4568 u36 36),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 Z1202 24),(R Z5454 u36 36),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u101 Z2311 101),Z6722,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3105⟩,⟨⟨(R u72 Z331 72),(R Z4962 u56 56),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1477,Z5601,Z1477,Z1477⟩,⟨Z2469,(R (R Z6943 u16 16) u80 80),Z2469,Z2469⟩,Z3265⟩,⟨⟨Z705,(R Z5134 u56 56),Z705,Z705⟩,⟨(R u91 Z1584 91),(R Z5789 u42 42),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2686,(R (R Z7298 u16 16) u80 80),Z2686,Z2686⟩,Z3792⟩,⟨⟨(R u91 Z977 91),Z5335,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1970 37),Z6154,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2890,(R (R Z7488 u16 16) u80 80),Z2890,Z2890⟩,Z4288⟩⟩,⟨⟨⟨Z88,Z4624,Z88,Z88⟩,⟨Z1344,(R Z5478 u42 42),Z1344,Z1344⟩,⟨Z2362,Z6771,Z2362,Z2362⟩,Z3173⟩,⟨⟨(R u65 Z447 65),(R Z5020 u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1509,Z5662,Z1509,Z1509⟩,⟨Z2554,Z7004,Z2554,Z2554⟩,Z3298⟩,⟨⟨Z765,(R Z5156 u36 36),Z765,Z765⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z5865 u56 56),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u101 Z2734 101),(R (R Z7405 u16 16) u80 80),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z4060⟩,⟨⟨(R Z1036 u88 88),(R Z5363 u36 36),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R Z6334 u16 16) u80 80),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u168 168)⟩,⟨(R u121 Z2932 121),Z7719,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z4348⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),Z4676,(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1387 91),Z5519,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R Z6813 u85 85),Z2398,Z2398⟩,Z3196⟩,⟨⟨(R u91 Z554 91),Z5077,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1531,Z5735,Z1531,Z1531⟩,⟨Z2594,(R (R Z7053 u16 16) u80 80),Z2594,Z2594⟩,Z3314⟩,⟨⟨Z896,(R Z5183 u56 56),Z896,Z896⟩,⟨Z1817,Z6016,Z1817,Z1817⟩,⟨Z2797,(R (R Z7436 u16 16) u80 80),Z2797,Z2797⟩,Z4128⟩,⟨⟨(R u24 Z1099 24),(R Z5388 u42 42),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u121 Z2106 121),(R Z6426 u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2950 57),Z7811,(R u57 Z2950 57),(R u57 Z2950 57)⟩,Z4444⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4904,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u91 Z1421 91),(R (R Z5555 u42 42) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,Z6896,Z2432,Z2432⟩,Z3219⟩,⟨⟨Z665,Z5099,Z665,Z665⟩,⟨Z1548,(R Z5765 u36 36),Z1548,Z1548⟩,⟨Z2647,Z7094,Z2647,Z2647⟩,Z3577⟩,⟨⟨Z926,Z5293,Z926,Z926⟩,⟨(R u101 Z1894 101),Z6080,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,(R (R Z7464 u16 16) u80 80),Z2841,Z2841⟩,Z4196⟩,⟨⟨(R (R Z1142 u85 85) u88 88),Z5419,(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2220 u108 108),Z6616,(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4580 u36 36),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),Z5462,(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1224 u8 8) 24) u56 56) u152 152)⟩,⟨(R u101 Z2320 101),Z6727,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 Z3132 121)⟩,⟨⟨Z352,Z4983,Z352,Z352⟩,⟨Z1496,Z5607,Z1496,Z1496⟩,⟨(R Z2485 u80 80),Z6956,(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3271⟩,⟨⟨(R (R Z718 u74 74) u80 80),(R Z5139 u42 42),(R (R Z718 u74 74) u80 80),(R (R Z718 u74 74) u80 80)⟩,⟨(R u91 Z1591 91),Z5817,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2690,(R (R Z7303 u16 16) u80 80),Z2690,Z2690⟩,Z3861⟩,⟨⟨Z985,Z5340,Z985,Z985⟩,⟨(R u37 Z1974 37),(R (R Z6234 u16 16) u80 80),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2897,Z7516,Z2897,Z2897⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1356 u74 74),Z5491,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2371,(R (R Z6784 u16 16) u80 80),Z2371,Z2371⟩,Z3180⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z5026 u42 42),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨Z1513,Z5688,Z1513,Z1513⟩,⟨Z2568,Z7011,Z2568,Z2568⟩,Z3302⟩,⟨⟨(R Z772 u80 80),(R Z5168 u56 56),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5966,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2753,(R (R Z7409 u16 16) u80 80),Z2753,Z2753⟩,Z4076⟩,⟨⟨(R Z1041 u88 88),Z5370,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R Z6350 u85 85),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u121 Z2937 121),Z7772,(R u121 Z2937 121),(R u121 Z2937 121)⟩,Z4380⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4700,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u91 Z1391 91),(R Z5532 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2414,Z6858,Z2414,Z2414⟩,Z3200⟩,⟨⟨Z565,Z5082,Z565,Z565⟩,⟨Z1535,Z5741,Z1535,Z1535⟩,⟨Z2618,(R (R Z7071 u16 16) u80 80),Z2618,Z2618⟩,Z3341⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5191,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨Z1863,Z6030,Z1863,Z1863⟩,⟨(R Z2804 u102 102),(R (R Z7441 u16 16) u80 80),(R Z2804 u102 102),(R Z2804 u102 102)⟩,(R Z4152 u36 36)⟩,⟨⟨Z1105,(R Z5399 u56 56),Z1105,Z1105⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),Z6512,(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,(R u121 Z2973 121),Z4464⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u38 38) u134 134),(R Z4912 u42 42),(R (R (R Z271 u8 8) u38 38) u134 134),(R (R (R Z271 u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1425 91),Z5570,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2436 44),(R (R Z6917 u16 16) u80 80),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3239⟩,⟨⟨Z670,Z5108,Z670,Z670⟩,⟨Z1552,(R Z5772 u36 36),Z1552,Z1552⟩,⟨Z2662,Z7141,Z2662,Z2662⟩,Z3595⟩,⟨⟨Z931,Z5315,Z931,Z931⟩,⟨(R u101 Z1898 101),Z6094,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2849,(R (R Z7474 u16 16) u80 80),Z2849,Z2849⟩,Z4212⟩,⟨⟨(R Z1147 u88 88),Z5426,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u44 Z2230 44),Z6694,(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 (R u91 Z3040 91) 121),Z4536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4546,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1193,Z5440,Z1193,Z1193⟩,⟨Z2276,Z6704,Z2276,Z2276⟩,Z3089⟩,⟨⟨Z290,Z4929,Z290,Z290⟩,⟨(R u91 Z1430 91),Z5584,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2443,(R (R (R Z6933 u16 16) u80 80) u85 85),Z2443,Z2443⟩,Z3257⟩,⟨⟨Z679,(R Z5123 u56 56),Z679,Z679⟩,⟨(R u27 Z1560 27),(R Z5778 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2677,Z7147,Z2677,Z2677⟩,Z3763⟩,⟨⟨Z936,(R Z5323 u56 56),Z936,Z936⟩,⟨(R (R u101 Z1904 101) u102 102),Z6114,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2855,(R (R Z7480 u16 16) u80 80),Z2855,Z2855⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4600 u42 42),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5468 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),(R Z6735 u85 85),(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,(R u121 Z3143 121)⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z4999,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1502,Z5636,Z1502,Z1502⟩,⟨(R u121 Z2519 121),(R Z6970 u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3283⟩,⟨⟨(R (R Z723 u74 74) u80 80),Z5146,(R (R Z723 u74 74) u80 80),(R (R Z723 u74 74) u80 80)⟩,⟨Z1606,(R Z5849 u56 56),Z1606,Z1606⟩,⟨Z2697,(R Z7324 u85 85),Z2697,Z2697⟩,Z3875⟩,⟨⟨(R u24 Z1008 24),(R Z5348 u56 56),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1995 101),(R (R (R Z6298 u16 16) u80 80) u85 85),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2910 u88 88),(R Z7606 u85 85),(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z4326⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4660 u56 56),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z1379 91),Z5506,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2380 u102 102),(R (R Z6790 u16 16) u80 80),(R Z2380 u102 102),(R Z2380 u102 102)⟩,Z3186⟩,⟨⟨(R u27 Z522 27),Z5065,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1518,(R (R Z5713 u36 36) u56 56),Z1518,Z1518⟩,⟨Z2585,Z7025,Z2585,Z2585⟩,Z3307⟩,⟨⟨(R u1 Z836 1),Z5175,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨Z2781,(R (R (R Z7417 u16 16) u80 80) u85 85),Z2781,Z2781⟩,Z4096⟩,⟨⟨(R Z1065 u149 149),(R Z5377 u36 36),(R Z1065 u149 149),(R Z1065 u149 149)⟩,⟨(R u72 Z2056 72),Z6394,(R u72 Z2056 72),(R u72 Z2056 72)⟩,⟨(R u121 Z2942 121),Z7787,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4408 u56 56)⟩⟩,⟨⟨⟨Z191,(R Z4716 u56 56),Z191,Z191⟩,⟨(R u27 Z1396 27),(R Z5544 u36 36),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2421,Z6880,Z2421,Z2421⟩,Z3205⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5089,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1541,Z5750,Z1541,Z1541⟩,⟨Z2632,(R (R Z7078 u16 16) u80 80),Z2632,Z2632⟩,Z3512⟩,⟨⟨Z916,Z5235,Z916,Z916⟩,⟨(R Z1869 u108 108),(R Z6050 u85 85),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R (R Z2830 u56 56) u183 183),(R (R Z7456 u16 16) u80 80),(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩,Z4168⟩,⟨⟨(R u24 Z1110 24),Z5405,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2170,Z6584,Z2170,Z2170⟩,(R u121 Z2978 121),Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4556 u36 36) u42 42),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1197 u85 85) u88 88),(R Z5450 u56 56),(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R u101 Z2304 101),Z6717,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3101 u108 108)⟩,⟨⟨(R (R Z323 u8 8) u135 135),Z4945,(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨Z1469,Z5593,Z1469,Z1469⟩,⟨(R u44 Z2452 44),(R (R Z6940 u16 16) u80 80),(R u44 Z2452 44),(R u44 Z2452 44)⟩,Z3262⟩,⟨⟨(R u10 Z689 10),(R Z5128 u36 36),(R u10 Z689 10),(R u10 Z689 10)⟩,⟨(R u27 Z1571 27),(R (R Z5785 u36 36) u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2681,(R (R Z7293 u16 16) u80 80),Z2681,Z2681⟩,Z3784⟩,⟨⟨(R u91 Z964 91),(R Z5330 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1961 37),Z6136,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2886,(R (R Z7485 u16 16) u80 80),Z2886,Z2886⟩,(R Z4276 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4612 u42 42),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1307,(R Z5473 u42 42),Z1307,Z1307⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z6744,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,Z3155⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),(R Z5014 u36 36),(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1506,Z5656,Z1506,Z1506⟩,⟨Z2537,Z6990,Z2537,Z2537⟩,Z3294⟩,⟨⟨(R Z749 u16 16),(R (R Z5153 u36 36) u56 56),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z5853 u56 56),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u37 Z2716 37),(R (R Z7400 u16 16) u80 80),(R u37 Z2716 37),(R u37 Z2716 37)⟩,Z3886⟩,⟨⟨Z1029,Z5357,Z1029,Z1029⟩,⟨(R u101 Z1999 101),(R (R Z6316 u16 16) u80 80),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2925 57),(R Z7623 u85 85),(R u57 Z2925 57),(R u57 Z2925 57)⟩,(R Z4336 u42 42)⟩⟩,⟨⟨⟨Z141,Z4668,Z141,Z141⟩,⟨(R u91 Z1383 91),Z5510,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z6800,Z2388,Z2388⟩,Z3193⟩,⟨⟨(R u91 Z544 91),Z5073,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1527,Z5732,Z1527,Z1527⟩,⟨(R Z2591 u98 98),Z7030,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3311⟩,⟨⟨(R Z878 u85 85),(R Z5179 u56 56),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1813,Z6006,Z1813,Z1813⟩,⟨Z2790,(R (R (R Z7421 u16 16) u80 80) u85 85),Z2790,Z2790⟩,Z4112⟩,⟨⟨(R u24 Z1096 24),(R Z5381 u36 36),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u121 Z2096 121),(R Z6416 u85 85),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2946,Z7803,Z2946,Z2946⟩,Z4428⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),Z4726,(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,⟨(R u27 Z1401 27),(R Z5548 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2429,Z6890,Z2429,Z2429⟩,Z3209⟩,⟨⟨(R Z640 u141 141),Z5095,(R Z640 u141 141),(R Z640 u141 141)⟩,⟨Z1545,(R (R Z5760 u36 36) u42 42),Z1545,Z1545⟩,⟨Z2644,Z7084,Z2644,Z2644⟩,Z3568⟩,⟨⟨Z922,(R (R Z5273 u36 36) u56 56),Z922,Z922⟩,⟨(R u37 Z1881 37),Z6066,(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2837,(R (R Z7460 u16 16) u80 80),Z2837,Z2837⟩,Z4184⟩,⟨⟨Z1139,Z5415,Z1139,Z1139⟩,⟨Z2214,Z6606,Z2214,Z2214⟩,(R u121 Z2982 121),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4572 u36 36),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u24 Z1203 24),Z5457,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u101 Z2313 101),Z6723,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u72 Z332 72),Z4967,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1483,Z5602,Z1483,Z1483⟩,⟨Z2475,(R (R Z6944 u16 16) u80 80),Z2475,Z2475⟩,Z3267⟩,⟨⟨Z706,Z5135,Z706,Z706⟩,⟨(R u91 Z1585 91),(R Z5793 u42 42),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2687,(R (R Z7299 u16 16) u80 80),Z2687,Z2687⟩,Z3830⟩,⟨⟨(R u91 Z979 91),Z5337,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1971 37),Z6158,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2891,(R Z7490 u85 85),Z2891,Z2891⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4628,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1351,Z5488,Z1351,Z1351⟩,⟨Z2365,(R (R Z6779 u16 16) u80 80),Z2365,Z2365⟩,Z3174⟩,⟨⟨(R u65 Z450 65),(R Z5021 u42 42),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1510,(R Z5670 u36 36),Z1510,Z1510⟩,⟨(R u34 Z2557 34),Z7005,(R u34 Z2557 34),(R u34 Z2557 34)⟩,Z3299⟩,⟨⟨Z768,(R Z5158 u42 42),Z768,Z768⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z5870 u56 56),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u101 Z2738 101),(R (R Z7406 u16 16) u80 80),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z4064⟩,⟨⟨(R Z1037 u88 88),Z5366,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R Z6338 u16 16) u80 80),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168),(R (R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56) u168 168)⟩,⟨(R u121 Z2933 121),Z7730,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4356 u56 56)⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R Z4680 u56 56),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨(R u91 Z1388 91),Z5521,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R Z6817 u85 85),Z2401,Z2401⟩,Z3197⟩,⟨⟨(R u91 Z557 91),(R Z5078 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1532,Z5736,Z1532,Z1532⟩,⟨Z2600,Z7062,Z2600,Z2600⟩,Z3315⟩,⟨⟨Z898,Z5184,Z898,Z898⟩,⟨Z1850,Z6018,Z1850,Z1850⟩,⟨(R Z2800 u102 102),(R (R Z7438 u16 16) u80 80),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z4136⟩,⟨⟨Z1100,Z5390,Z1100,Z1100⟩,⟨(R u121 Z2109 121),(R Z6434 u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2951 57),Z7836,(R u57 Z2951 57),(R u57 Z2951 57)⟩,Z4448⟩⟩,⟨⟨⟨Z247,Z4909,Z247,Z247⟩,⟨(R u91 Z1422 91),(R Z5557 u42 42),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2433,Z6897,Z2433,Z2433⟩,Z3233⟩,⟨⟨Z666,Z5100,Z666,Z666⟩,⟨Z1549,(R Z5767 u36 36),Z1549,Z1549⟩,⟨Z2649,(R Z7099 u85 85),Z2649,Z2649⟩,Z3579⟩,⟨⟨Z927,Z5300,Z927,Z927⟩,⟨(R u101 Z1895 101),Z6086,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2842,(R (R Z7465 u16 16) u80 80),Z2842,Z2842⟩,Z4198⟩,⟨⟨(R (R Z1143 u85 85) u88 88),(R Z5421 u36 36),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2221 u108 108),Z6618,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4526⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4584 u36 36),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),Z5463,(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1225 u8 8) 24) u56 56) u152 152)⟩,⟨(R u101 Z2322 101),Z6728,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u72 Z380 72),(R Z4992 u36 36),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1498 u85 85),(R Z5615 u36 36),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R (R Z2486 u80 80) u108 108),(R Z6960 u85 85),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3274⟩,⟨⟨(R (R Z719 u74 74) u80 80),Z5140,(R (R Z719 u74 74) u80 80),(R (R Z719 u74 74) u80 80)⟩,⟨(R u91 Z1592 91),Z5840,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2691,(R (R Z7304 u16 16) u80 80),Z2691,Z2691⟩,Z3862⟩,⟨⟨Z989,Z5341,Z989,Z989⟩,⟨(R u101 Z1985 101),Z6260,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨Z2899,Z7543,Z2899,Z2899⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4648,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1357 u74 74),Z5492,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2374,(R (R Z6785 u16 16) u80 80),Z2374,Z2374⟩,Z3181⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),Z5036,(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨Z1514,Z5690,Z1514,Z1514⟩,⟨Z2574,Z7012,Z2574,Z2574⟩,Z3303⟩,⟨⟨(R Z773 u80 80),Z5171,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z5970 u16 16) u80 80),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2771,(R (R Z7410 u16 16) u80 80),Z2771,Z2771⟩,Z4080⟩,⟨⟨Z1044,Z5371,Z1044,Z1044⟩,⟨(R u72 Z2044 72),Z6358,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u121 Z2938 121),Z7774,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4382 u36 36)⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4704,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u91 Z1392 91),Z5535,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2415,Z6859,Z2415,Z2415⟩,Z3201⟩,⟨⟨(R u44 (R u10 Z580 10) 44),Z5083,(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨Z1537,Z5745,Z1537,Z1537⟩,⟨Z2621,(R (R Z7073 u16 16) u80 80),Z2621,Z2621⟩,Z3463⟩,⟨⟨Z910,Z5192,Z910,Z910⟩,⟨(R (R Z1865 u98 98) u108 108),Z6032,(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨(R Z2805 u102 102),(R (R Z7442 u16 16) u80 80),(R Z2805 u102 102),(R Z2805 u102 102)⟩,(R Z4156 u42 42)⟩,⟨⟨(R u24 Z1106 24),Z5400,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R (R Z2166 u74 74) u108 108),Z6526,(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,(R u121 Z2974 121),Z4468⟩⟩,⟨⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),Z4913,(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R u91 Z1426 91),Z5571,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2437,Z6921,Z2437,Z2437⟩,Z3245⟩,⟨⟨Z671,Z5115,Z671,Z671⟩,⟨Z1553,(R Z5773 u36 36),Z1553,Z1553⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z7142,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,Z3596⟩,⟨⟨Z932,Z5316,Z932,Z932⟩,⟨(R u101 Z1899 101),Z6098,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R (R Z7475 u16 16) u80 80),Z2850,Z2850⟩,(R Z4216 u36 36)⟩,⟨⟨Z1148,(R Z5427 u56 56),Z1148,Z1148⟩,⟨(R u44 Z2233 44),Z6696,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 (R u91 Z3041 91) 121),(R Z4538 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4548,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1194,Z5441,Z1194,Z1194⟩,⟨(R u37 Z2278 37),Z6706,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3096⟩,⟨⟨(R Z298 u102 102),Z4939,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1446,Z5587,Z1446,Z1446⟩,⟨(R u44 Z2446 44),(R (R Z6935 u16 16) u80 80),(R u44 Z2446 44),(R u44 Z2446 44)⟩,Z3258⟩,⟨⟨Z680,Z5124,Z680,Z680⟩,⟨(R u27 Z1565 27),(R (R Z5779 u36 36) u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2678,Z7148,Z2678,Z2678⟩,Z3775⟩,⟨⟨(R u27 Z941 27),Z5324,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1958,(R Z6118 u85 85),Z1958,Z1958⟩,⟨Z2856,(R (R Z7481 u16 16) u80 80),Z2856,Z2856⟩,Z4256⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4604 u42 42),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z5469 u36 36) u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z6737,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z5000,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1503,Z5640,Z1503,Z1503⟩,⟨(R u121 Z2525 121),Z6983,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3291⟩,⟨⟨Z724,(R Z5149 u36 36),Z724,Z724⟩,⟨(R u24 Z1621 24),Z5850,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2700,Z7366,Z2700,Z2700⟩,Z3880⟩,⟨⟨Z1013,Z5350,Z1013,Z1013⟩,⟨(R u101 Z1996 101),(R (R (R Z6300 u16 16) u80 80) u85 85),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R Z2911 u88 88),(R Z7607 u85 85),(R Z2911 u88 88),(R Z2911 u88 88)⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4662,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z1380 91),Z5507,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2381 u102 102),(R (R Z6791 u16 16) u80 80),(R Z2381 u102 102),(R Z2381 u102 102)⟩,Z3187⟩,⟨⟨(R u27 Z529 27),Z5066,(R u27 Z529 27),(R u27 Z529 27)⟩,⟨Z1519,(R Z5714 u36 36),Z1519,Z1519⟩,⟨(R Z2588 u98 98),Z7026,(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3308⟩,⟨⟨(R u65 Z859 65),Z5176,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1808,Z5996,Z1808,Z1808⟩,⟨Z2783,(R (R (R Z7418 u16 16) u80 80) u85 85),Z2783,Z2783⟩,Z4100⟩,⟨⟨(R Z1066 u149 149),(R (R Z5378 u36 36) u56 56),(R Z1066 u149 149),(R Z1066 u149 149)⟩,⟨(R u72 Z2057 72),Z6398,(R u72 Z2057 72),(R u72 Z2057 72)⟩,⟨(R u121 Z2943 121),Z7789,(R u121 Z2943 121),(R u121 Z2943 121)⟩,Z4412⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4720 u56 56),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u27 Z1398 27),(R Z5545 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2424,(R (R Z6886 u16 16) u80 80),Z2424,Z2424⟩,Z3206⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z5090,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z1542,Z5751,Z1542,Z1542⟩,⟨Z2639,(R (R Z7079 u16 16) u80 80),Z2639,Z2639⟩,Z3515⟩,⟨⟨Z918,Z5240,Z918,Z918⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6052 u85 85),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨Z2833,(R (R Z7457 u16 16) u80 80),Z2833,Z2833⟩,(R Z4176 u56 56)⟩,⟨⟨(R u24 Z1111 24),Z5407,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u44 Z2175 44),Z6590,(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u121 Z2979 121),(R Z4500 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4560 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5451,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R u101 Z2307 101),(R Z6718 u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3102 u108 108)⟩,⟨⟨(R (R Z324 u8 8) u135 135),(R Z4956 u36 36),(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨Z1470,Z5595,Z1470,Z1470⟩,⟨Z2463,(R (R Z6941 u16 16) u80 80),Z2463,Z2463⟩,Z3263⟩,⟨⟨(R u10 Z690 10),Z5131,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u27 Z1572 27),(R Z5787 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2684,(R (R (R Z7294 u16 16) u80 80) u85 85),Z2684,Z2684⟩,Z3786⟩,⟨⟨(R u91 Z967 91),Z5333,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1962 37),Z6138,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2887,(R (R Z7486 u16 16) u80 80),Z2887,Z2887⟩,(R Z4280 u42 42)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4616 u42 42),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u10 Z1324 10),(R Z5474 u42 42),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2358,Z6745,Z2358,Z2358⟩,Z3158⟩,⟨⟨(R u10 (R u1 Z411 1) 10),(R (R Z5017 u36 36) u56 56),(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1507,Z5660,Z1507,Z1507⟩,⟨Z2541,Z7001,Z2541,Z2541⟩,Z3295⟩,⟨⟨Z761,(R Z5154 u36 36),Z761,Z761⟩,⟨(R Z1654 u88 88),(R Z5857 u56 56),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u101 Z2729 101),(R (R Z7402 u16 16) u80 80),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z4050⟩,⟨⟨Z1030,Z5361,Z1030,Z1030⟩,⟨(R u101 Z2000 101),(R (R Z6318 u16 16) u80 80),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),Z7699,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z4342⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),Z4670,(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨(R u91 Z1384 91),(R Z5511 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R Z6810 u85 85),Z2389,Z2389⟩,Z3194⟩,⟨⟨(R u91 Z546 91),Z5074,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1528,Z5733,Z1528,Z1528⟩,⟨(R Z2592 u98 98),Z7031,(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3312⟩,⟨⟨Z883,Z5180,Z883,Z883⟩,⟨Z1814,Z6008,Z1814,Z1814⟩,⟨Z2792,(R (R (R Z7422 u16 16) u80 80) u85 85),Z2792,Z2792⟩,Z4116⟩,⟨⟨(R u24 Z1097 24),(R Z5383 u42 42),(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨(R u121 Z2100 121),(R Z6418 u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2947 57),Z7807,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4432 u36 36)⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4728,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u27 Z1403 27),(R Z5549 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,Z6893,Z2430,Z2430⟩,Z3210⟩,⟨⟨(R Z643 u141 141),Z5096,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨Z1546,(R Z5761 u36 36),Z1546,Z1546⟩,⟨Z2645,Z7087,Z2645,Z2645⟩,Z3572⟩,⟨⟨Z924,(R Z5276 u36 36),Z924,Z924⟩,⟨(R u37 Z1885 37),Z6068,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2839,(R (R Z7462 u16 16) u80 80),Z2839,Z2839⟩,Z4188⟩,⟨⟨Z1140,Z5416,Z1140,Z1140⟩,⟨(R Z2217 u108 108),Z6610,(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 (R u27 Z3003 27) 57),(R Z4516 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4574 u36 36) u56 56),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1206 24),(R Z5460 u56 56),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u101 Z2316 101),Z6725,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u72 Z334 72),(R Z4970 u42 42),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R Z1494 u85 85),Z5605,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2482 u108 108),(R (R Z6945 u16 16) u80 80),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3268⟩,⟨⟨Z707,Z5136,Z707,Z707⟩,⟨(R u91 Z1586 91),(R Z5799 u42 42),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2688,(R (R Z7301 u16 16) u80 80),Z2688,Z2688⟩,Z3858⟩,⟨⟨(R u91 Z980 91),Z5338,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1972 37),Z6162,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2893,(R Z7493 u85 85),Z2893,Z2893⟩,(R Z4300 u56 56)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4636 u56 56),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1354 u74 74),Z5489,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2367,(R (R (R Z6780 u16 16) u80 80) u85 85),Z2367,Z2367⟩,Z3178⟩,⟨⟨(R Z455 u74 74),(R Z5022 u42 42),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1511,(R Z5671 u36 36),Z1511,Z1511⟩,⟨(R u34 Z2560 34),Z7008,(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3300⟩,⟨⟨Z770,(R Z5163 u42 42),Z770,Z770⟩,⟨(R (R Z1658 u80 80) u88 88),Z5954,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u101 Z2740 101),(R (R Z7407 u16 16) u80 80),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z4072⟩,⟨⟨(R Z1038 u88 88),Z5367,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R Z6340 u16 16) u80 80),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168),(R (R (R (R Z2035 u8 8) u38 38) u56 56) u168 168)⟩,⟨(R u121 Z2934 121),Z7770,(R u121 Z2934 121),(R u121 Z2934 121)⟩,Z4360⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),Z4684,(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1389 91),Z5529,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2409,Z6835,Z2409,Z2409⟩,Z3198⟩,⟨⟨(R u91 Z558 91),(R Z5079 u42 42),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1533,Z5737,Z1533,Z1533⟩,⟨Z2615,(R (R Z7068 u16 16) u80 80),Z2615,Z2615⟩,Z3316⟩,⟨⟨Z901,(R Z5187 u56 56),Z901,Z901⟩,⟨Z1851,Z6022,Z1851,Z1851⟩,⟨(R Z2802 u102 102),(R (R Z7439 u16 16) u80 80),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z4140⟩,⟨⟨Z1102,Z5397,Z1102,Z1102⟩,⟨Z2112,(R Z6438 u85 85),Z2112,Z2112⟩,⟨(R u57 Z2953 57),Z7839,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4456 u56 56)⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),Z4910,(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1423 91),Z5567,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,Z6898,Z2434,Z2434⟩,Z3234⟩,⟨⟨Z668,Z5101,Z668,Z668⟩,⟨Z1550,(R (R Z5770 u36 36) u56 56),Z1550,Z1550⟩,⟨Z2651,(R Z7104 u85 85),Z2651,Z2651⟩,Z3589⟩,⟨⟨Z929,Z5304,Z929,Z929⟩,⟨(R u101 Z1896 101),Z6088,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2845,(R (R Z7466 u16 16) u80 80),Z2845,Z2845⟩,Z4200⟩,⟨⟨(R (R Z1144 u85 85) u88 88),(R Z5422 u42 42),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨Z2222,Z6628,Z2222,Z2222⟩,(R u121 (R u91 Z3029 91) 121),Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4588 u36 36),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),(R Z5465 u36 36),(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152),(R (R (R u24 (R Z1227 u8 8) 24) u56 56) u152 152)⟩,⟨Z2325,Z6730,Z2325,Z2325⟩,(R u121 Z3137 121)⟩,⟨⟨(R u72 Z383 72),Z4994,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1499 u85 85),(R Z5616 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6962 u85 85),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3276⟩,⟨⟨(R (R Z720 u74 74) u80 80),Z5141,(R (R Z720 u74 74) u80 80),(R (R Z720 u74 74) u80 80)⟩,⟨(R u91 Z1596 91),Z5844,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2692,(R (R Z7305 u16 16) u80 80),Z2692,Z2692⟩,Z3864⟩,⟨⟨(R u24 Z1001 24),(R Z5342 u36 36),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1986 101),Z6262,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨Z2902,(R Z7579 u85 85),Z2902,Z2902⟩,Z4316⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1358 u74 74),Z5493,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2376 u102 102),(R (R Z6787 u16 16) u80 80),(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3182⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z5037,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1515,Z5691,Z1515,Z1515⟩,⟨Z2578,Z7015,Z2578,Z2578⟩,Z3304⟩,⟨⟨(R Z774 u80 80),Z5172,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z7412 u16 16) u80 80) u85 85),(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩,(R Z4084 u36 36)⟩,⟨⟨Z1047,Z5372,Z1047,Z1047⟩,⟨(R u72 Z2047 72),Z6366,(R u72 Z2047 72),(R u72 Z2047 72)⟩,⟨(R u121 Z2939 121),Z7775,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4384 u36 36)⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4708,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u91 Z1393 91),Z5537,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2416,Z6862,Z2416,Z2416⟩,Z3202⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z5084 u56 56),(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨Z1538,Z5746,Z1538,Z1538⟩,⟨Z2623,(R (R Z7074 u16 16) u80 80),Z2623,Z2623⟩,Z3465⟩,⟨⟨Z911,Z5201,Z911,Z911⟩,⟨(R (R Z1866 u98 98) u108 108),Z6040,(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2806,(R (R Z7443 u16 16) u80 80),Z2806,Z2806⟩,Z4158⟩,⟨⟨(R u24 Z1107 24),Z5401,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),Z6570,(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,(R u121 Z2975 121),Z4472⟩⟩,⟨⟨⟨(R u72 Z284 72),Z4914,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u91 Z1427 91),Z5578,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2438,Z6926,Z2438,Z2438⟩,Z3246⟩,⟨⟨(R u10 Z676 10),Z5116,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u27 Z1554 27),(R Z5774 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2674,Z7143,Z2674,Z2674⟩,Z3615⟩,⟨⟨Z933,(R Z5317 u36 36),Z933,Z933⟩,⟨(R u101 Z1901 101),Z6100,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2852,(R (R Z7476 u16 16) u80 80),Z2852,Z2852⟩,Z4232⟩,⟨⟨(R u24 Z1151 24),Z5431,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨(R u44 Z2242 44),Z6698,(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3052,(R Z4540 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),Z4550,(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129),(R (R (R (R u1 Z18 1) u2 2) u33 33) u129 129)⟩,⟨(R (R Z1195 u85 85) u88 88),Z5443,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u37 Z2285 37),Z6710,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R Z3099 u108 108)⟩,⟨⟨Z300,Z4940,Z300,Z300⟩,⟨Z1447,(R Z5588 u36 36),Z1447,Z1447⟩,⟨(R u44 Z2447 44),(R (R Z6937 u16 16) u80 80),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3259⟩,⟨⟨Z681,Z5125,Z681,Z681⟩,⟨(R u27 Z1566 27),(R Z5780 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2679,Z7150,Z2679,Z2679⟩,Z3776⟩,⟨⟨(R u27 Z945 27),Z5327,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1959 37),Z6126,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2857,(R (R Z7482 u16 16) u80 80),Z2857,Z2857⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4606 u42 42) u56 56),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5470 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2353 u38 38) u174 174),Z6740,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,(R u121 Z3149 121)⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),(R (R Z5012 u36 36) u42 42),(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨Z1504,Z5641,Z1504,Z1504⟩,⟨(R u121 Z2529 121),Z6986,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3292⟩,⟨⟨Z739,(R Z5150 u36 36),Z739,Z739⟩,⟨(R Z1629 u16 16),Z5851,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R u37 Z2703 37),Z7369,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3881⟩,⟨⟨Z1018,Z5352,Z1018,Z1018⟩,⟨(R u101 Z1997 101),(R (R Z6306 u16 16) u80 80),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2915 57),(R Z7618 u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩,(R Z4330 u36 36)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4664,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z1381 91),Z5508,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2382,(R (R Z6792 u16 16) u80 80),Z2382,Z2382⟩,Z3188⟩,⟨⟨(R u27 Z531 27),Z5070,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1520,(R Z5715 u36 36),Z1520,Z1520⟩,⟨Z2589,Z7027,Z2589,Z2589⟩,Z3309⟩,⟨⟨(R u65 Z866 65),Z5177,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1811,Z5998,Z1811,Z1811⟩,⟨Z2784,(R (R (R Z7419 u16 16) u80 80) u85 85),Z2784,Z2784⟩,Z4104⟩,⟨⟨(R Z1067 u149 149),(R Z5379 u36 36),(R Z1067 u149 149),(R Z1067 u149 149)⟩,⟨(R Z2058 u102 102),(R Z6406 u85 85),(R Z2058 u102 102),(R Z2058 u102 102)⟩,⟨(R u121 Z2944 121),Z7790,(R u121 Z2944 121),(R u121 Z2944 121)⟩,Z4416⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4722,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u27 Z1399 27),(R Z5546 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2427,Z6887,Z2427,Z2427⟩,Z3207⟩,⟨⟨Z621,Z5091,Z621,Z621⟩,⟨Z1543,Z5752,Z1543,Z1543⟩,⟨Z2641,(R (R Z7080 u16 16) u80 80),Z2641,Z2641⟩,Z3563⟩,⟨⟨Z920,Z5244,Z920,Z920⟩,⟨(R u37 Z1879 37),Z6058,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2834,(R (R Z7458 u16 16) u80 80),Z2834,Z2834⟩,Z4178⟩,⟨⟨Z1115,(R Z5408 u56 56),Z1115,Z1115⟩,⟨Z2207,Z6594,Z2207,Z2207⟩,(R u121 Z2980 121),Z4504⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4564 u36 36),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1199 u88 88),Z5452,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u101 Z2310 101),Z6720,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R Z3103 u108 108)⟩,⟨⟨(R Z326 u135 135),(R Z4957 u42 42),(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1476,Z5596,Z1476,Z1476⟩,⟨Z2464,(R (R Z6942 u16 16) u80 80),Z2464,Z2464⟩,Z3264⟩,⟨⟨Z691,Z5133,Z691,Z691⟩,⟨(R u91 Z1580 91),(R Z5788 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2685,(R (R Z7296 u16 16) u80 80),Z2685,Z2685⟩,Z3789⟩,⟨⟨(R u91 Z971 91),Z5334,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1969 37),Z6140,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2888,(R (R Z7487 u16 16) u80 80),Z2888,Z2888⟩,Z4286⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R Z4620 u42 42),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1329,(R (R Z5477 u42 42) u56 56),Z1329,Z1329⟩,⟨Z2359,(R (R Z6764 u16 16) u80 80),Z2359,Z2359⟩,Z3172⟩,⟨⟨(R u65 Z443 65),(R Z5018 u36 36),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1508,Z5661,Z1508,Z1508⟩,⟨(R u34 Z2553 34),Z7003,(R u34 Z2553 34),(R u34 Z2553 34)⟩,Z3297⟩,⟨⟨Z764,(R Z5155 u36 36),Z764,Z764⟩,⟨(R Z1655 u80 80),(R Z5863 u56 56),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u101 Z2732 101),(R (R Z7403 u16 16) u80 80),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z4052⟩,⟨⟨Z1031,Z5362,Z1031,Z1031⟩,⟨Z2011,(R (R Z6320 u16 16) u80 80),Z2011,Z2011⟩,⟨(R u121 Z2931 121),Z7701,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z4344⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),Z4672,(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨(R u91 Z1385 91),Z5518,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R Z6812 u85 85),Z2392,Z2392⟩,Z3195⟩,⟨⟨(R u91 Z548 91),Z5076,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1529,(R Z5734 u56 56),Z1529,Z1529⟩,⟨(R Z2593 u98 98),Z7033,(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3313⟩,⟨⟨Z894,Z5181,Z894,Z894⟩,⟨Z1815,Z6014,Z1815,Z1815⟩,⟨Z2794,(R (R Z7435 u16 16) u80 80),Z2794,Z2794⟩,Z4120⟩,⟨⟨(R u24 Z1098 24),(R (R Z5386 u42 42) u56 56),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u121 Z2102 121),(R Z6420 u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2948 57),Z7810,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4436 u42 42)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4732,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u27 Z1404 27),(R Z5550 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,Z6895,Z2431,Z2431⟩,Z3211⟩,⟨⟨Z648,(R Z5098 u56 56),Z648,Z648⟩,⟨Z1547,(R (R Z5764 u36 36) u56 56),Z1547,Z1547⟩,⟨Z2646,Z7089,Z2646,Z2646⟩,Z3575⟩,⟨⟨Z925,Z5292,Z925,Z925⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),Z6070,(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨Z2840,(R (R Z7463 u16 16) u80 80),Z2840,Z2840⟩,Z4192⟩,⟨⟨Z1141,Z5417,Z1141,Z1141⟩,⟨(R Z2219 u108 108),Z6614,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 (R u27 Z3012 27) 57),(R Z4520 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4576 u36 36) u56 56),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1212 24),Z5461,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u101 Z2317 101),Z6726,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u72 Z335 72),Z4979,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R Z1495 u85 85),Z5606,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6951,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3270⟩,⟨⟨Z717,(R Z5138 u36 36),Z717,Z717⟩,⟨(R u91 Z1590 91),(R (R Z5811 u42 42) u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2689,(R (R Z7302 u16 16) u80 80),Z2689,Z2689⟩,Z3859⟩,⟨⟨(R u91 Z982 91),Z5339,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1973 37),Z6166,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2896,(R Z7498 u85 85),Z2896,Z2896⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4640,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1355,(R Z5490 u56 56),Z1355,Z1355⟩,⟨Z2368,(R (R Z6782 u16 16) u80 80),Z2368,Z2368⟩,Z3179⟩,⟨⟨(R u10 Z471 10),(R (R Z5025 u42 42) u56 56),(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1512,Z5680,Z1512,Z1512⟩,⟨Z2563,Z7010,Z2563,Z2563⟩,Z3301⟩,⟨⟨(R Z771 u80 80),Z5165,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5958,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R Z2748 u85 85),(R (R Z7408 u16 16) u80 80),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z4074⟩,⟨⟨(R Z1040 u88 88),(R Z5369 u56 56),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R Z6346 u16 16) u80 80),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168),(R (R (R (R Z2036 u8 8) u36 36) u56 56) u168 168)⟩,⟨(R u121 Z2935 121),Z7771,(R u121 Z2935 121),(R u121 Z2935 121)⟩,Z4368⟩⟩,⟨⟨⟨(R u72 Z172 72),Z4688,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u91 Z1390 91),Z5530,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2411,Z6857,Z2411,Z2411⟩,Z3199⟩,⟨⟨Z560,Z5081,Z560,Z560⟩,⟨Z1534,(R Z5739 u56 56),Z1534,Z1534⟩,⟨Z2616,(R (R (R Z7069 u16 16) u80 80) u85 85),Z2616,Z2616⟩,Z3339⟩,⟨⟨(R (R Z906 u2 2) u146 146),Z5190,(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1854,Z6026,Z1854,Z1854⟩,⟨(R Z2803 u102 102),(R (R Z7440 u16 16) u80 80),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z4148⟩,⟨⟨Z1103,Z5398,Z1103,Z1103⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z6442 u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u57 Z2955 57),Z4460⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R Z4911 u36 36),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R u91 Z1424 91),Z5569,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,Z6900,Z2435,Z2435⟩,Z3237⟩,⟨⟨Z669,Z5103,Z669,Z669⟩,⟨Z1551,(R Z5771 u36 36),Z1551,Z1551⟩,⟨Z2656,Z7122,Z2656,Z2656⟩,Z3593⟩,⟨⟨Z930,Z5313,Z930,Z930⟩,⟨(R u101 Z1897 101),Z6090,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2847,(R (R Z7467 u16 16) u80 80),Z2847,Z2847⟩,Z4204⟩,⟨⟨(R (R Z1145 u85 85) u88 88),Z5424,(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u44 Z2229 44),Z6690,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 (R u91 Z3038 91) 121),Z4532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4592 u42 42),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5466 u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2329,(R (R Z6733 u16 16) u80 80),Z2329,Z2329⟩,(R u121 Z3138 121)⟩,⟨⟨(R u72 Z386 72),Z4995,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1500,Z5633,Z1500,Z1500⟩,⟨(R u57 Z2490 57),(R Z6963 u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3277⟩,⟨⟨(R Z721 u80 80),(R Z5144 u56 56),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u91 Z1597 91),(R Z5847 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2693,(R (R Z7306 u16 16) u80 80),Z2693,Z2693⟩,Z3873⟩,⟨⟨(R u24 Z1002 24),Z5345,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1987 101),(R (R Z6294 u16 16) u80 80),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2907 u88 88),(R Z7585 u85 85),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4656,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u27 Z1377 27),(R Z5503 u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2377 u102 102),(R (R Z6788 u16 16) u80 80),(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3183⟩,⟨⟨Z512,(R Z5038 u56 56),Z512,Z512⟩,⟨Z1516,Z5696,Z1516,Z1516⟩,⟨Z2580,Z7022,Z2580,Z2580⟩,Z3305⟩,⟨⟨(R Z775 u80 80),Z5173,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),(R Z5978 u85 85),(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z7414 u16 16) u80 80) u85 85),(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩,(R Z4088 u42 42)⟩,⟨⟨Z1051,(R Z5375 u36 36),Z1051,Z1051⟩,⟨Z2054,Z6370,Z2054,Z2054⟩,⟨(R u121 Z2940 121),Z7783,(R u121 Z2940 121),(R u121 Z2940 121)⟩,Z4396⟩⟩,⟨⟨⟨(R u72 Z186 72),(R Z4710 u56 56),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1394,Z5540,Z1394,Z1394⟩,⟨Z2418,Z6870,Z2418,Z2418⟩,Z3203⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z5085,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z1539,(R Z5747 u56 56),Z1539,Z1539⟩,⟨Z2626,(R (R Z7076 u16 16) u80 80),Z2626,Z2626⟩,Z3508⟩,⟨⟨Z913,Z5205,Z913,Z913⟩,⟨(R Z1867 u98 98),(R (R Z6042 u16 16) u80 80),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2824,(R (R Z7453 u16 16) u80 80),Z2824,Z2824⟩,Z4160⟩,⟨⟨(R u24 Z1108 24),Z5402,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R Z2168 u74 74) u98 98),Z6572,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,(R u121 Z2976 121),Z4484⟩⟩,⟨⟨⟨(R u72 Z285 72),(R Z4917 u56 56),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u91 Z1428 91),Z5579,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2440 44),Z6931,(R u44 Z2440 44),(R u44 Z2440 44)⟩,Z3247⟩,⟨⟨(R u10 Z677 10),(R Z5117 u36 36),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1558 27),(R (R Z5775 u36 36) u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2675,Z7144,Z2675,Z2675⟩,Z3619⟩,⟨⟨Z934,Z5320,Z934,Z934⟩,⟨(R u101 Z1902 101),(R (R Z6110 u16 16) u80 80),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2853,(R (R Z7477 u16 16) u80 80),Z2853,Z2853⟩,(R Z4240 u56 56)⟩,⟨⟨(R u24 Z1152 24),Z5432,(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z6700,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,(R u44 Z3069 44),Z4542⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24459 ok24459)
