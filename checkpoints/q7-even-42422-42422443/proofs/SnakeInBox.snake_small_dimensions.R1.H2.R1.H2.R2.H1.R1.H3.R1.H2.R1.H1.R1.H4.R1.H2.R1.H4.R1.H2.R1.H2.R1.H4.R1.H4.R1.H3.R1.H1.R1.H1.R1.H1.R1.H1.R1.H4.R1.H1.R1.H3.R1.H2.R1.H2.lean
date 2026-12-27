import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s34826 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408231) (lf 57349) (lf 57349)) (node (lf 128104984289447) (lf 1112485874513608718) (lf 128104984289447) (lf 128104984289447)) (node (lf 647235) (lf 8117450172732132589576) (lf 647235) (lf 647235)) (node (lf 8657936433) (lf 891800692518862880) (lf 8657936433) (lf 8657936433))) (node (node (lf 7379454317793297612932) (lf 783713205909569566) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11879694504) (lf 10737836064) (lf 11879694504) (lf 11879694504)) (node (lf 122609976631495) (lf 8781442890692871716878) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 8707863098672456384560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 84122774184073) (lf 13423198254) (lf 84122774184073) (lf 84122774184073)) (node (lf 4228358203) (lf 1071964475467087940) (lf 4228358203) (lf 4228358203)) (node (lf 1008928926708973726) (lf 6936768486617095995412) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 9445881518900173848766) (lf 990900775847329862) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 7010483411371519295630) (lf 1135012667535654956) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 96718788228421268288241712) (lf 1153049056546455603) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136904835670185) (lf 8707655920994969059354) (lf 136904835670185) (lf 136904835670185)) (node (lf 3490073) (lf 9445777921807710224476) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 7181017123) (lf 846775146168942612) (lf 7181017123) (lf 7181017123)) (node (lf 129757137707204) (lf 129751499767816) (lf 129757137707204) (lf 129757137707204)) (node (lf 2056437) (lf 8191345248612301635616) (lf 2056437) (lf 2056437))) (node (node (lf 783713206178758790) (lf 1144021520219095098) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 103916265447573) (lf 882803945067020336) (lf 103916265447573) (lf 103916265447573)) (node (lf 6376087579) (lf 9445615749340171108366) (lf 6376087579) (lf 6376087579)) (node (lf 9372081034554964132026) (lf 8707755018878469062716) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10404369013426501148690) (lf 139650460008506) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 4362575931) (lf 127555362160720) (lf 4362575931) (lf 4362575931)) (node (lf 12987084341976316379168) (lf 8117450179329202356244) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 8658067521) (lf 8707863110767084290118) (lf 8658067521) (lf 8658067521))) (node (node (lf 123705863954585) (lf 9298276011418640646208) (lf 123705863954585) (lf 123705863954585)) (node (lf 141300197695649) (lf 8781289765007005958152) (lf 141300197695649) (lf 141300197695649)) (node (lf 15906726115) (lf 8781532969282489057306) (lf 15906726115) (lf 15906726115)) (lf 3359031))) (node (node (node (lf 13221568645) (lf 3408255) (lf 13221568645) (lf 13221568645)) (node (lf 3288719375) (lf 1112518860265586708) (lf 3288719375) (lf 3288719375)) (node (lf 6107619411) (lf 5682263785514463297550) (lf 6107619411) (lf 6107619411)) (node (lf 8389599349) (lf 8117414165925346115632) (lf 8389599349) (lf 8389599349))) (node (node (lf 99516071190675) (lf 95668115193886) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515687) (lf 882808893070671932) (lf 1515687) (lf 1515687)) (node (lf 6510321755) (lf 130851414065166) (lf 6510321755) (lf 6510321755)) (node (lf 141304224719085) (lf 108864805060676) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6241394709) (lf 123159664394326) (lf 6241394709) (lf 6241394709)) (node (lf 106115557187765) (lf 15570231400) (lf 106115557187765) (lf 106115557187765)) (node (lf 59930162520133) (lf 1153002877057892372) (lf 59930162520133) (lf 59930162520133)) (node (lf 1157564759124410560) (lf 1044956066809086032) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 98967322116228) (lf 135805256138803) (lf 98967322116228) (lf 98967322116228)) (node (lf 1613893) (lf 7231817306008113594376) (lf 1613893) (lf 1613893)) (node (lf 138554371817676) (lf 140747824168986) (lf 138554371817676) (lf 138554371817676)) (lf 3211591))) (node (node (node (lf 11208351879) (lf 13087801408) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176731410598) (lf 990876586591281178) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 134705007206597) (lf 6936696425724523053070) (lf 134705007206597) (lf 134705007206597)) (node (lf 1040503) (lf 990888681219424304) (lf 1040503) (lf 1040503))) (node (node (lf 10268893319) (lf 136350717116456) (lf 10268893319) (lf 10268893319)) (node (lf 8120705081) (lf 1062952873400696883) (lf 8120705081) (lf 8120705081)) (node (lf 1135030266232471756) (lf 693635711844433940) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 70927023726687) (lf 130855037943876) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 86441664369572614550798358) (lf 7822176178857304195102) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4228243487) (lf 1062970465587003443) (lf 4228243487) (lf 4228243487)) (node (lf 9076843046387410583718) (lf 9445804903823055896596) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227913) (lf 140752253354076) (lf 3227913) (lf 3227913))) (node (node (lf 11745419399) (lf 98415418146824) (lf 11745419399) (lf 11745419399)) (node (lf 127007083520135) (lf 7231916385199915925512) (lf 127007083520135) (lf 127007083520135)) (node (lf 139654017630382) (lf 8560081971703559094304) (lf 139654017630382) (lf 139654017630382)) (lf 3359063)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (node (lf 15637815465) (lf 78070694699022) (lf 15637815465) (lf 15637815465)) (node (lf 1794253) (lf 8191246156226359771144) (lf 1794253) (lf 1794253)) (node (lf 7047094321) (lf 990879885126402080) (lf 7047094321) (lf 7047094321))) (node (node (lf 1269899) (lf 1116979578335592478) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 990879885126164512) (lf 1466419) (lf 1466419)) (node (lf 1108007568553951430) (lf 8117414147233648443406) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8523849851) (lf 9445777897618454413360) (lf 8523849851) (lf 8523849851))) (node (node (lf 101715094446217) (lf 102266661453876) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 108863664291910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 8117360107336654782484) (lf 1843297) (lf 1843297)) (node (lf 8658083965) (lf 1071965570347958342) (lf 8658083965) (lf 8658083965))) (node (node (lf 8191210140627843072142) (lf 136352864600108) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691421857) (lf 5460875831733246869512) (lf 106115691421857) (lf 106115691421857)) (node (lf 1117020816129196200) (lf 103364428267546) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375401) (lf 8707908159957497610334) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 1342130966965354530) (lf 1112497969544347668) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 5436465167) (lf 8560280116893024223240) (lf 5436465167) (lf 5436465167)) (node (lf 2056439) (lf 9445723845626832846880) (lf 2056439) (lf 2056439))) (node (node (lf 10403094675) (lf 1144019867797536832) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 1112497971423395888) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967087323) (lf 8560181040999756775438) (lf 14967087323) (lf 14967087323)) (node (lf 70926889361469) (lf 122058407919676) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 981886983751221386) (lf 136352327729216) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570860085) (lf 130853897093200) (lf 68723570860085) (lf 68723570860085)) (node (lf 141302345474209) (lf 8781532965983954173972) (lf 141302345474209) (lf 141302345474209)) (node (lf 8657838145) (lf 8781695123058330501190) (lf 8657838145) (lf 8657838145))) (node (node (lf 123156108132504) (lf 126457259802724) (lf 123156108132504) (lf 123156108132504)) (node (lf 9445602264933595545760) (lf 6493920521460625080328) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1126030764565946594) (lf 8707755000186771390490) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3391803))) (node (node (node (lf 1105927) (lf 13087473688) (lf 1105927) (lf 1105927)) (node (lf 4228243471) (lf 720660606197432346) (lf 4228243471) (lf 4228243471)) (node (lf 14698602707) (lf 7305577264003856629774) (lf 14698602707) (lf 14698602707)) (node (lf 8389566565) (lf 882802289357127728) (lf 8389566565) (lf 8389566565))) (node (node (lf 810731505810817156) (lf 123155906297886) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1466535) (lf 12616958003) (lf 1466535) (lf 1466535)) (node (lf 8389402717) (lf 8781641049076476379150) (lf 8389402717) (lf 8389402717)) (node (lf 141304224653501) (lf 8781541999571487998020) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 499733) (lf 136354475212896) (lf 499733) (lf 499733)) (node (lf 105565801365684) (lf 15838666860) (lf 105565801365684) (lf 105565801365684)) (node (lf 1892455) (lf 129752305074196) (lf 1892455) (lf 1892455)) (node (lf 1157563659344150720) (lf 1071978764487606352) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 12080922756) (lf 806222407751811080) (lf 12080922756) (lf 12080922756)) (node (lf 112713432342661) (lf 8117261021547782684680) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449960551) (lf 9445723842328297963546) (lf 7449960551) (lf 7449960551)) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 14362894422) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1071961176664227982) (lf 1044933530176258074) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1098999269653364932) (lf 8117288046444081840142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2089207) (lf 120958090969136) (lf 2089207) (lf 2089207))) (node (node (lf 10671546503) (lf 12482723884) (lf 10671546503) (lf 10671546503)) (node (lf 12953526453) (lf 1071960077420576828) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701911) (lf 8707556838504631844884) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304358985967) (lf 8707854102468317904964) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 122606352326811) (lf 1035937876733116456) (lf 122606352326811) (lf 122606352326811)) (node (lf 12953575583) (lf 1071977669606621276) (lf 12953575583) (lf 12953575583)) (node (lf 7047274597) (lf 87971265249306) (lf 7047274597) (lf 7047274597)) (node (lf 3244301) (lf 140752387571806) (lf 3244301) (lf 3244301))) (node (node (lf 1384489) (lf 16577003528) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 8191147077034557440008) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449976913) (lf 103364830920736) (lf 7449976913) (lf 7449976913)) (lf 3539287)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 101716705222793) (lf 990869989521514510) (lf 101716705222793) (lf 101716705222793)) (node (lf 1925315) (lf 990866690986868744) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 1071944679627030560) (lf 958547) (lf 958547))) (node (node (lf 1215997190170861574) (lf 1116999921246863400) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 417811) (lf 1062937480237834272) (lf 417811) (lf 417811)) (node (lf 9076798001593970114710) (lf 7305793436785970806798) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 8117450201319434911804) (lf 16980599019) (lf 16980599019))) (node (node (lf 828750302635278484) (lf 105565599039546) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 138001528610971) (lf 1112519963132674118) (lf 138001528610971) (lf 138001528610971)) (node (lf 70925010329681) (lf 7231970434992514236436) (lf 70925010329681) (lf 70925010329681)) (node (lf 70927023808609) (lf 127556637229126) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 4362346527) (lf 9297996781644673400884) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 6936615357632695353352) (lf 141300197744801) (lf 141300197744801)) (node (lf 7315742819) (lf 8781496940485470027802) (lf 7315742819) (lf 7315742819)) (node (lf 3162411) (lf 9445804944504986124382) (lf 3162411) (lf 3162411)))) (node (node (node (lf 73733) (lf 3375485) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 135799618797588) (lf 7315267629) (lf 7315267629)) (node (lf 7449862223) (lf 8560289124092278980616) (lf 7449862223) (lf 7449862223)) (node (lf 2056419) (lf 8707908125872637149216) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 1144050654123114616) (lf 14161240211) (lf 14161240211)) (node (lf 516153) (lf 16577331248) (lf 516153) (lf 516153)) (node (lf 14967070931) (lf 990869989521752078) (lf 14967070931) (lf 14967070931)) (node (lf 114852675792889672658419772) (lf 140750105870396) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 4093911067) (lf 15034024032) (lf 4093911067) (lf 4093911067)) (node (lf 4362575925) (lf 140746079264848) (lf 4362575925) (lf 4362575925)) (node (lf 140752589668512) (lf 8117459186528457113620) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358969569) (lf 9445804931310846591046) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 123158188531864) (lf 1117019159478976612) (lf 123158188531864) (lf 123158188531864)) (node (lf 565315) (lf 8117233999950018412552) (lf 565315) (lf 565315)) (node (lf 8389501029) (lf 1062934181703188506) (lf 8389501029) (lf 8389501029)) (lf 3440961))) (node (node (node (lf 4764852231) (lf 1138732) (lf 4764852231) (lf 4764852231)) (node (lf 97318524477583) (lf 1112492472388780058) (lf 97318524477583) (lf 97318524477583)) (node (lf 51132995625029) (lf 8707529813608332689422) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980582645) (lf 8707746005082144538672) (lf 16980582645) (lf 16980582645))) (node (node (lf 954862087049461892) (lf 139648580960286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2023615) (lf 990895278289027123) (lf 2023615) (lf 2023615)) (node (lf 139103053766869) (lf 8781695092272004923406) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 999906875724660804) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 18144022454287) (lf 16643981412) (lf 18144022454287) (lf 18144022454287)) (node (lf 138551150198964) (lf 16577839214) (lf 138551150198964) (lf 138551150198964)) (node (lf 128108608643271) (lf 8560280123490093989908) (lf 128108608643271) (lf 128108608643271)) (node (lf 3252619) (lf 1153049056546455632) (lf 3252619) (lf 3252619))) (node (node (lf 6912548903) (lf 693629112828510216) (lf 6912548903) (lf 6912548903)) (node (lf 954873085387358340) (lf 6936696422425988169736) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8523735087) (lf 8781713113267584204826) (lf 8523735087) (lf 8523735087)) (lf 3211601))) (node (node (node (lf 1188972293469052934) (lf 15436636262) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 3288719401) (lf 1153006175592538138) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 6936768483318561112078) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 113643749955258445950943288) (lf 130853695766576) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 13745439023113) (lf 14362001452) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953526441) (lf 13154803780) (lf 12953526441) (lf 12953526441)) (node (lf 69825364418591) (lf 7231844334202947633172) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304358887615) (lf 8707863109667572662340) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 122606352326799) (lf 9150620980841263448104) (lf 122606352326799) (lf 122606352326799)) (node (lf 17114325179) (lf 1044957171353976926) (lf 17114325179) (lf 17114325179)) (node (lf 7047274537) (lf 8781370839695903424538) (lf 7047274537) (lf 7047274537)) (node (lf 3211535) (lf 130857722298476) (lf 3211535) (lf 3211535))) (node (node (lf 10920940896786848227366) (lf 1044933528968298504) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 128106595147913) (lf 7305757404690416893960) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944113) (lf 8781496943784004911136) (lf 7449944113) (lf 7449944113)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3506547) (lf 1138823) (lf 1138823)) (node (lf 8560118009301034123400) (lf 1112516660839645198) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1053962173263921290) (lf 1152996279988125704) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 811091) (lf 127554087092256) (lf 811091) (lf 811091))) (node (node (lf 783713206178758790) (lf 136348770959404) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1466515) (lf 1071944680231256096) (lf 1466515) (lf 1466515)) (node (lf 8255152219) (lf 8191237152325639897102) (lf 8255152219) (lf 8255152219)) (node (lf 17114816731) (lf 108864268189756) (lf 17114816731) (lf 17114816731))) (node (node (lf 2080595987) (lf 12483067962) (lf 2080595987) (lf 2080595987)) (node (lf 1126004372998078618) (lf 974928) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 53332555735073) (lf 8560136008302017871892) (lf 53332555735073) (lf 53332555735073)) (node (lf 8658067577) (lf 8560280150977884684358) (lf 8658067577) (lf 8658067577))) (node (node (lf 4362346521) (lf 1008916280579457088) (lf 4362346521) (lf 4362346521)) (node (lf 141300197728433) (lf 8117206978352254140424) (lf 141300197728433) (lf 141300197728433)) (node (lf 909419) (lf 8117450182627737239578) (lf 909419) (lf 909419)) (node (lf 3326251) (lf 9445804952201567518828) (lf 3326251) (lf 3326251)))) (node (node (node (lf 565253) (lf 3473789) (lf 565253) (lf 565253)) (node (lf 59927477755949) (lf 1044933529773604884) (lf 59927477755949) (lf 59927477755949)) (node (lf 184724396580942) (lf 8781695088973470040072) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 9445795903220870905888) (lf 1859763) (lf 1859763))) (node (node (lf 46730922074131) (lf 13423018008) (lf 46730922074131) (lf 46730922074131)) (node (lf 974871) (lf 1112516663121346608) (lf 974871) (lf 974871)) (node (lf 16846119067) (lf 120955809267726) (lf 16846119067) (lf 16846119067)) (node (lf 141304224768189) (lf 8781641074365243818044) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 499739) (lf 16913072252) (lf 499739) (lf 499739)) (node (lf 4094074925) (lf 16577691740) (lf 4094074925) (lf 4094074925)) (node (lf 6778806307) (lf 999880487445594132) (lf 6778806307) (lf 6778806307)) (node (lf 141304224751809) (lf 15838576720) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1368227) (lf 135802974158899) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 8781316786604770230280) (lf 1614019) (lf 1614019)) (node (lf 13429788191944845590572) (lf 122056126218266) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3195205))) (node (node (node (lf 10134560903) (lf 13087703092) (lf 10134560903) (lf 10134560903)) (node (lf 131403519221903) (lf 98416626106394) (lf 131403519221903) (lf 131403519221903)) (node (lf 12544308438262509879316) (lf 84671925010446) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16980549813) (lf 8560181059691454447664) (lf 16980549813) (lf 16980549813))) (node (node (lf 5838675991) (lf 105564391079976) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361316282518) (lf 1044938474622779443) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1008927827197329612) (lf 5903651739295679725588) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 9445872513899808129212) (lf 1153029265336959044) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 52229017165839) (lf 139654620758136) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362592303) (lf 1044956066809086003) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526599) (lf 8707863083279293595668) (lf 131407143526599) (lf 131407143526599)) (node (lf 3547567) (lf 122060555403356) (lf 3547567) (lf 3547567))) (node (node (lf 11342766215) (lf 846775145363636232) (lf 11342766215) (lf 11342766215)) (node (lf 12027664488512300269574) (lf 8117288043145546956808) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 140203773452463) (lf 792721500716531744) (lf 140203773452463) (lf 140203773452463)) (lf 3375445))) (node (node (node (lf 110512261243017) (lf 16913031292) (lf 110512261243017) (lf 110512261243017)) (node (lf 4362477609) (lf 846764694902824992) (lf 4362477609) (lf 4362477609)) (node (lf 52232641372183) (lf 8117360104038119899150) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905641238713) (lf 8707854091473201627184) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 31338296188937) (lf 16643981356) (lf 31338296188937) (lf 31338296188937)) (node (lf 16711622825) (lf 999906881429028932) (lf 16711622825) (lf 16711622825)) (node (lf 140202833862815) (lf 8560009907512451268628) (lf 140202833862815) (lf 140202833862815)) (node (lf 140203773386943) (lf 9445777908613570691140) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 105014032031887) (lf 864793387331960876) (lf 105014032031887) (lf 105014032031887)) (node (lf 1581121) (lf 1153057309192093790) (lf 1581121) (lf 1581121)) (node (lf 8121032745) (lf 96767358402586) (lf 8121032745) (lf 8121032745)) (node (lf 3391763) (lf 8707863122861712195676) (lf 3391763) (lf 3391763))) (node (node (lf 11879653543) (lf 1071955126732570632) (lf 11879653543) (lf 11879653543)) (node (lf 1044945627757707400) (lf 8707709954294892953608) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8657936489) (lf 8560172043696106668064) (lf 8657936489) (lf 8657936489)) (lf 3391845))))) (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (node (lf 128104447402121) (lf 882803942785318926) (lf 128104447402121) (lf 128104447402121)) (node (lf 876623) (lf 8560172030501967134728) (lf 876623) (lf 876623)) (node (lf 7315529777) (lf 108862389141536) (lf 7315529777) (lf 7315529777))) (node (node (lf 900812294652502150) (lf 837756401438113822) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12886352046) (lf 12013797408) (lf 12886352046) (lf 12886352046)) (node (lf 122609976631447) (lf 7231970431693979353102) (lf 122609976631447) (lf 122609976631447)) (node (lf 1121531563521933496) (lf 8781650074967428808752) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88520954929289) (lf 123156980039726) (lf 88520954929289) (lf 88520954929289)) (node (lf 4094124059) (lf 1153029268759904324) (lf 4094124059) (lf 4094124059)) (node (lf 1144037465621479582) (lf 7231916391796985692180) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9408965512754617893054) (lf 999907975236288582) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 8191075032088930599054) (lf 123158724870188) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 96718788228421268288176160) (lf 1153049059969204328) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 136355080093896) (lf 8781442897289941483546) (lf 136355080093896) (lf 136355080093896)) (node (lf 3522841) (lf 8781713149551467921500) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 1342104577880981538) (lf 882786895388893204) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 5436465223) (lf 130851011411976) (lf 5436465223) (lf 5436465223)) (node (lf 2007267) (lf 8560280130087163756576) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 1008911878976176192) (lf 1204243) (lf 1204243)) (node (lf 12416622741) (lf 1112496871911751728) (lf 12416622741) (lf 12416622741)) (node (lf 6107586587) (lf 108861181181966) (lf 6107586587) (lf 6107586587)) (node (lf 2072701) (lf 8781541995173441486908) (lf 2072701) (lf 2072701))) (node (node (lf 837756402512576650) (lf 13423345728) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 68723839311931) (lf 135805256138832) (lf 68723839311931) (lf 68723839311931)) (node (lf 141302345490653) (lf 8191237155624174780436) (lf 141302345490653) (lf 141302345490653)) (node (lf 8658034785) (lf 8781650087062056714310) (lf 8658034785) (lf 8658034785))) (node (node (lf 123708011454623) (lf 9372062987713613070400) (lf 123708011454623) (lf 123708011454623)) (node (lf 141300197630113) (lf 9445372551661757775880) (lf 141300197630113) (lf 141300197630113)) (node (lf 16846266603) (lf 9445615755937240875034) (lf 16846266603) (lf 16846266603)) (lf 3408183))) (node (node (node (lf 1220741) (lf 3441023) (lf 1220741) (lf 1220741)) (node (lf 7449485359) (lf 1071938082557026324) (lf 7449485359) (lf 7449485359)) (node (lf 14430150867) (lf 6493920524759159963662) (lf 14430150867) (lf 14430150867)) (node (lf 8121131109) (lf 8191201142220318539824) (lf 8121131109) (lf 8121131109))) (node (node (lf 117110136283283) (lf 102265185058846) (lf 117110136283283) (lf 117110136283283)) (node (lf 1515671) (lf 882808889044140092) (lf 1515671) (lf 1515671)) (node (lf 6241869909) (lf 140747018862606) (lf 6241869909) (lf 6241869909)) (node (lf 141304224719069) (lf 8117459212916736180292) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 499745) (lf 139652339056726) (lf 499745) (lf 499745)) (node (lf 139101174472891) (lf 16577790056) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930430971973) (lf 120956211920916) (lf 59930430971973) (lf 59930430971973)) (node (lf 9482770506747171569856) (lf 1062970465587003472) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 12080971938) (lf 135805658841139) (lf 12080971938) (lf 12080971938)) (node (lf 1459212463387459588) (lf 7305604282303086018568) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 138554371817676) (lf 8191345245313766752282) (lf 138554371817676) (lf 138554371817676)) (lf 3227975))) (node (node (node (lf 13355835527) (lf 1638539) (lf 13355835527) (lf 13355835527)) (node (lf 1071953480082833550) (lf 1112510064575086618) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 121510330671253) (lf 7231844330904412749838) (lf 121510330671253) (lf 121510330671253)) (node (lf 974951) (lf 1044931877553176624) (lf 974951) (lf 974951))) (node (node (lf 14429659287) (lf 138549740404776) (lf 14429659287) (lf 14429659287)) (node (lf 3825541145) (lf 1062952874139287612) (lf 3825541145) (lf 3825541145)) (node (lf 1826911) (lf 84672327663636) (lf 1826911) (lf 1826911)) (node (lf 115457138711704186634747966) (lf 140750642741316) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 88521357615255) (lf 9150539910550412492830) (lf 88521357615255) (lf 88521357615255)) (node (lf 8523341871) (lf 1062970466325332060) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266164902) (lf 6493974574551758274586) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326217) (lf 127558247841886) (lf 3326217) (lf 3326217))) (node (node (lf 15503581351) (lf 135798813491208) (lf 15503581351) (lf 15503581351)) (node (lf 1035945575462789314) (lf 792708306576998408) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144045712696983726) (lf 8781442900588476366880) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3309935) (lf 548899) (lf 548899)) (node (lf 12416524425) (lf 9529876494) (lf 12416524425) (lf 12416524425)) (node (lf 1925325) (lf 8707754990291166740488) (lf 1925325) (lf 1925325)) (node (lf 8657707057) (lf 999887084515360800) (lf 8657707057) (lf 8657707057))) (node (node (lf 368645) (lf 1134993976845107230) (lf 368645) (lf 368645)) (node (lf 434227) (lf 1112510064977739808) (lf 434227) (lf 434227)) (node (lf 1108007568553951382) (lf 8560136005003482988558) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615675) (lf 8781713125362212110384) (lf 8389615675) (lf 8389615675))) (node (node (lf 101715631349897) (lf 105565196386356) (lf 101715631349897) (lf 101715631349897)) (node (lf 105016045559963) (lf 108859637760070) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051153) (lf 8560081965106489327636) (lf 53332690051153) (lf 53332690051153)) (node (lf 70927023841377) (lf 1153030364848586822) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 8191210140077751713934) (lf 139651399532588) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 141300197744829) (lf 5682236760618164142088) (lf 141300197744829) (lf 141300197744829)) (node (lf 136355079848104) (lf 8117414153830718210074) (lf 136355079848104) (lf 136355079848104)) (node (lf 3408169) (lf 8781695136252470034526) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1597603) (lf 3539321) (lf 1597603) (lf 1597603)) (node (lf 1342130966965370914) (lf 81369229582356) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 6375989319) (lf 8707854069482969071624) (lf 6375989319) (lf 6375989319)) (node (lf 2023651) (lf 8560289137286418513952) (lf 2023651) (lf 2023651))) (node (node (lf 14161191059) (lf 1117015862219309152) (lf 14161191059) (lf 14161191059)) (node (lf 16443154581) (lf 11811577904) (lf 16443154581) (lf 16443154581)) (node (lf 14832853203) (lf 8781541969884674048014) (lf 14832853203) (lf 14832853203)) (node (lf 68727329366109) (lf 127555966140476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8043618172539877081226) (lf 138551351017536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4094124077) (lf 135805658841168) (lf 4094124077) (lf 4094124077)) (node (lf 140752589668572) (lf 9445615752638705991700) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304359002361) (lf 9445777909713082318918) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1008911880453079192) (lf 136352864600164) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595480224) (lf 6936642379230459625480) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1941613) (lf 10335420442) (lf 1941613) (lf 1941613)) (lf 3522875))) (node (node (node (lf 1006706695) (lf 10604339230) (lf 1006706695) (lf 1006706695)) (node (lf 7449468943) (lf 792718200235491354) (lf 7449468943) (lf 7449468943)) (node (lf 14430134419) (lf 81373390077966) (lf 14430134419) (lf 14430134419)) (node (lf 8389566549) (lf 107763951239216) (lf 8389566549) (lf 8389566549))) (node (node (lf 954846693886673028) (lf 10604019742) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1466519) (lf 12617932860) (lf 1466519) (lf 1466519)) (node (lf 8389369941) (lf 9445723835731228196878) (lf 8389369941) (lf 8389369941)) (node (lf 141304224522429) (lf 9445624786226239815748) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 761877) (lf 138553498501216) (lf 761877) (lf 761877)) (node (lf 1135012671898730676) (lf 16577822828) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 61029942616135) (lf 130851816718356) (lf 61029942616135) (lf 61029942616135)) (node (lf 3162371) (lf 1153043558988234832) (lf 3162371) (lf 3162371))) (node (node (lf 12080971908) (lf 1112467182413004808) (lf 12080971908) (lf 12080971908)) (node (lf 954875284611965122) (lf 8191047997842755108872) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 7449960495) (lf 8707863086577828479002) (lf 7449960495) (lf 7449960495)) (lf 3244363))) (node (node (node (lf 1122313) (lf 15033524320) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 1112516661644951578) (lf 1450033) (lf 1450033)) (node (lf 990909030104334484) (lf 8707583856803861233678) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023655) (lf 122057602613296) (lf 2023655) (lf 2023655))) (node (node (lf 14429708439) (lf 12885426220) (lf 14429708439) (lf 14429708439)) (node (lf 12416622761) (lf 891820490371940420) (lf 12416622761) (lf 12416622761)) (node (lf 53332690001951) (lf 9445426601454356086804) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304358985951) (lf 8781641078763290329156) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 88521357582479) (lf 1117002670025932840) (lf 88521357582479) (lf 88521357582479)) (node (lf 17114341567) (lf 1112519964609069148) (lf 17114341567) (lf 17114341567)) (node (lf 66527500755045) (lf 8117288053041151606810) (lf 66527500755045) (lf 66527500755045)) (node (lf 3293453) (lf 129757942218856) (lf 3293453) (lf 3293453))) (node (node (lf 26940786663433) (lf 990866690986631176) (lf 26940786663433) (lf 26940786663433)) (node (lf 1035945575395639430) (lf 8707655911099364409352) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976881) (lf 8117414157129253093408) (lf 7449976881) (lf 7449976881)) (lf 3359067)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 128105521225897) (lf 990890333842407438) (lf 128105521225897) (lf 128105521225897)) (node (lf 1925339) (lf 1044909887320621064) (lf 1925339) (lf 1925339)) (node (lf 958515) (lf 1153009474127659040) (lf 958515) (lf 958515))) (node (node (lf 1216014782356905990) (lf 105562444922924) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 1482931) (lf 1062937480976498720) (lf 1482931) (lf 1482931)) (node (lf 1794139) (lf 882783597659455502) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 8560172059089269456956) (lf 16980599003) (lf 16980599003))) (node (node (lf 828746454143238280) (lf 13423296570) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295844221082) (lf 1153030368271532102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332689952801) (lf 7305757411287486660628) (lf 53332689952801) (lf 53332689952801)) (node (lf 70927023808577) (lf 129755660517446) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6509830175) (lf 1008916280176803898) (lf 6509830175) (lf 6509830175)) (node (lf 106115557171377) (lf 7231763262812585050120) (lf 106115557171377) (lf 106115557171377)) (node (lf 893035) (lf 7305793443383040573466) (lf 893035) (lf 893035)) (node (lf 3195179) (lf 8781713156148537688168) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 499757) (lf 9932529684) (lf 499757) (lf 499757)) (node (lf 6375989263) (lf 8707863076682223829000) (lf 6375989263) (lf 6375989263)) (node (lf 2056403) (lf 8781695102167609573408) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 1144052853146370172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466983) (lf 990888681219186736) (lf 466983) (lf 466983)) (node (lf 16846151899) (lf 1044913185855504398) (lf 16846151899) (lf 16846151899)) (node (lf 114852675792889672658288700) (lf 8191345264005464424508) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 221205) (lf 1638500) (lf 221205) (lf 221205)) (node (lf 68723839311925) (lf 140754065293392) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589652128) (lf 8707754996888236507156) (lf 140752589652128) (lf 140752589652128)) (node (lf 141304358969537) (lf 14764703824) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1335331) (lf 135798813253640) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 8191020976244990836744) (lf 581699) (lf 581699)) (node (lf 7315693613) (lf 1071941381092147226) (lf 7315693613) (lf 7315693613)) (lf 3522881))) (node (node (node (lf 4764917767) (lf 1597484) (lf 4764917767) (lf 4764917767)) (node (lf 131403519221927) (lf 882803943590625306) (lf 131403519221927) (lf 131403519221927)) (node (lf 46734814781461) (lf 9445399576558056931342) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712114389) (lf 8781532981377116962864) (lf 16712114389) (lf 16712114389))) (node (node (lf 954862087250813060) (lf 11274649640) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1368215) (lf 990895284127760444) (lf 1368215) (lf 1368215)) (node (lf 123709890928845) (lf 9445777878926756741134) (lf 123709890928845) (lf 123709890928845)) (node (lf 139104127525053) (lf 1044942872669454404) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 52229017165851) (lf 16912449636) (lf 52229017165851) (lf 52229017165851)) (node (lf 138551351550132) (lf 17180917811) (lf 138551351550132) (lf 138551351550132)) (node (lf 131407277777095) (lf 8707854076080038838292) (lf 131407277777095) (lf 131407277777095)) (node (lf 3318163) (lf 1071986461069115472) (lf 3318163) (lf 3318163))) (node (node (lf 6912598055) (lf 720650710592782344) (lf 6912598055) (lf 6912598055)) (node (lf 954875284410613892) (lf 7231844327605877866504) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 69826438291503) (lf 9445804907121590779930) (lf 69826438291503) (lf 69826438291503)) (lf 3244369))) (node (node (node (lf 1188972293469052932) (lf 16644137080) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 4362477615) (lf 1153019921233346586) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 7231916388498450808846) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259515448) (lf 140749300564016) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 18143619768329) (lf 15033172012) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953526425) (lf 16577495108) (lf 12953526425) (lf 12953526425)) (node (lf 105785658228184424664121374) (lf 720657309608706068) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304358756543) (lf 8781650085962545086532) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 122608365609119) (lf 837768490630152236) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819226783) (lf 1044957167327445086) (lf 12819226783) (lf 12819226783)) (node (lf 8121032805) (lf 6936768489915630878746) (lf 8121032805) (lf 8121032805)) (node (lf 3244303) (lf 140753327095916) (lf 3244303) (lf 3244303))) (node (node (lf 10920940892388331929608) (lf 1112516660436992008) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 128106595131529) (lf 103363220307976) (lf 128106595131529) (lf 128106595131529)) (node (lf 8657952849) (lf 882793493264105504) (lf 8657952849) (lf 8657952849)) (lf 3440993)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 3154485283) (lf 720657307662549012) (lf 3154485283) (lf 3154485283)) (node (lf 14832738501) (lf 120955406614536) (lf 14832738501) (lf 14832738501)) (node (lf 811059) (lf 129753110380576) (lf 811059) (lf 811059))) (node (node (lf 86871016292486) (lf 864793392365174842) (lf 86871016292486) (lf 86871016292486)) (node (lf 11363716799950966136882) (lf 1153009474127421472) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 6241869851) (lf 8560172033800502018062) (lf 6241869851) (lf 6241869851)) (node (lf 17114816699) (lf 8117459208518689669180) (lf 17114816699) (lf 17114816699))) (node (node (lf 3959676955) (lf 126456320278586) (lf 3959676955) (lf 3959676955)) (node (lf 1548349) (lf 2023504) (lf 1548349) (lf 1548349)) (node (lf 70925010313249) (lf 8707709960891962720276) (lf 70925010313249) (lf 70925010313249)) (node (lf 70926889590881) (lf 8707854103567829532742) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 6509830169) (lf 1008911876358930496) (lf 6509830169) (lf 6509830169)) (node (lf 141300197728417) (lf 8190993954647226564616) (lf 141300197728417) (lf 141300197728417)) (node (lf 876643) (lf 8191237158922709663770) (lf 876643) (lf 876643)) (lf 3457327))) (node (node (node (lf 4630683653) (lf 3539325) (lf 4630683653) (lf 4630683653)) (node (lf 7315267629) (lf 1112516661242298388) (lf 7315267629) (lf 7315267629)) (node (lf 1728595) (lf 9445777875628221857800) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 9445804910420125663264) (lf 1728691) (lf 1728691))) (node (node (lf 5704425491) (lf 123155503644696) (lf 5704425491) (lf 5704425491)) (node (lf 93696104730989123072213014) (lf 1112518862144634928) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9224371956933029675162) (lf 122055320911886) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 8560289152679581302844) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 761883) (lf 17047289982) (lf 761883) (lf 761883)) (node (lf 68723570810925) (lf 14898937907) (lf 68723570810925) (lf 68723570810925)) (node (lf 15772475619) (lf 1044916484390387732) (lf 15772475619) (lf 15772475619)) (node (lf 141304224555201) (lf 15972810832) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1859747) (lf 16576544819) (lf 1859747) (lf 1859747)) (node (lf 1630403) (lf 9445399573259522048008) (lf 1630403) (lf 1630403)) (node (lf 138554371817676) (lf 127553684439066) (lf 138554371817676) (lf 138554371817676)) (lf 3227973))) (node (node (node (lf 11208302727) (lf 12483387450) (lf 11208302727) (lf 11208302727)) (node (lf 131403384938639) (lf 10335182874) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510330785989) (lf 8559982882616152113166) (lf 121510330785989) (lf 121510330785989)) (node (lf 16443416757) (lf 8707755012281399296048) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838725143) (lf 13423149096) (lf 5838725143) (lf 5838725143)) (node (lf 4362543157) (lf 1044938479656304700) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520916) (lf 6936669407425293664276) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 9335178535360133824700) (lf 120959433146436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 52228882915343) (lf 139654889193596) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523358271) (lf 1044956071842349148) (lf 8523358271) (lf 8523358271)) (node (lf 131407143297191) (lf 8707908119275567382548) (lf 131407143297191) (lf 131407143297191)) (node (lf 3383707) (lf 127558113624156) (lf 3383707) (lf 3383707))) (node (node (lf 15503532199) (lf 1112496869227397128) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106338197510) (lf 8191075019440519381000) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 139654017663206) (lf 96767761055776) (lf 139654017663206) (lf 139654017663206)) (lf 3391829))) (node (node (node (lf 756688309476966532) (lf 17046790270) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 106114751783081) (lf 1112492472791433248) (lf 106114751783081) (lf 106114751783081)) (node (lf 12618104422856248672278) (lf 8191147080333092323342) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185273) (lf 8781641067768174051376) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10330428900450345598996) (lf 16912449580) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622809) (lf 1112511166905303108) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099679) (lf 8707583860102396117012) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445881521099734106334) (lf 8781713136357328388164) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 122606218076303) (lf 1135009369000722476) (lf 122606218076303) (lf 122606218076303)) (node (lf 35738221944865) (lf 1071984266676387944) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835915977) (lf 8117360110635189665818) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375385) (lf 9445732885811436437596) (lf 3375385) (lf 3375385))) (node (node (lf 11342766217) (lf 1112519958971924488) (lf 11342766217) (lf 11342766217)) (node (lf 1044945627757707400) (lf 8781496930589865377800) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7315726417) (lf 8707745996286051516448) (lf 7315726417) (lf 7315726417)) (lf 3457381))))) (node (node (node (node (node (lf 548869) (lf 3457383) (lf 548869) (lf 548869)) (node (lf 12416589993) (lf 891790796242968590) (lf 12416589993) (lf 12416589993)) (node (lf 1486246157188972610) (lf 891787498379329544) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8657903697) (lf 9445624766435030515744) (lf 8657903697) (lf 8657903697))) (node (node (lf 900812294652502148) (lf 864777999202385950) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105564995961000) (lf 10738393120) (lf 105564995961000) (lf 105564995961000)) (node (lf 118211661586583) (lf 7305757407988951777294) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 8707908134668730171440) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 88520954912905) (lf 136351119769646) (lf 88520954912905) (lf 88520954912905)) (node (lf 8254890043) (lf 1153057307447263300) (lf 8254890043) (lf 8254890043)) (node (lf 1144037465621446814) (lf 792714903646765076) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 2105473) (lf 1044943972181082182) (lf 2105473) (lf 2105473))) (node (node (lf 8191210140627843104918) (lf 13422592044) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 96718788228421268019740704) (lf 1153057309863182440) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136355080093864) (lf 7231970438291049119770) (lf 136355080093864) (lf 136355080093864)) (node (lf 3195163) (lf 9445795936206219739228) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 1342130966160048162) (lf 882786898811584532) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6376005711) (lf 140746616209416) (lf 6376005711) (lf 6376005711)) (node (lf 2007251) (lf 8707854082677108604960) (lf 2007251) (lf 2007251))) (node (node (lf 82814444134824463330082835) (lf 1116998270033264704) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12685058197) (lf 891809487940640816) (lf 12685058197) (lf 12685058197)) (node (lf 8255135771) (lf 8117459183229922230286) (lf 8255135771) (lf 8255135771)) (node (lf 68727732019293) (lf 12617121852) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 981871590588432522) (lf 117660629778496) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 33539064504365) (lf 129754385449040) (lf 33539064504365) (lf 33539064504365)) (node (lf 123710025212065) (lf 8560172037099036901396) (lf 123710025212065) (lf 123710025212065)) (node (lf 8658034753) (lf 9445732873716808532038) (lf 8658034753) (lf 8658034753))) (node (node (lf 123708011454617) (lf 123158724903008) (lf 123708011454617) (lf 123708011454617)) (node (lf 7121298999747529801888) (lf 5682263782215928414216) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16040943843) (lf 891797393983979546) (lf 16040943843) (lf 16040943843)) (lf 3424567))) (node (node (node (lf 13221666949) (lf 3473791) (lf 13221666949) (lf 13221666949)) (node (lf 61026184060943) (lf 1071955127537877012) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698586323) (lf 6936642382528994508814) (lf 14698586323) (lf 14698586323)) (node (lf 8121131093) (lf 8707709976285125509168) (lf 8121131093) (lf 8121131093))) (node (node (lf 99516071190661) (lf 116558836432926) (lf 99516071190661) (lf 99516071190661)) (node (lf 2023609) (lf 1112496872717058108) (lf 2023609) (lf 2023609)) (node (lf 68725987057749) (lf 8560280120191559106574) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224719037) (lf 8191246189211708604484) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 761889) (lf 15033204832) (lf 761889) (lf 761889)) (node (lf 139100906021045) (lf 15838576691) (lf 139100906021045) (lf 139100906021045)) (node (lf 64328745918533) (lf 122055723565076) (lf 64328745918533) (lf 64328745918533)) (node (lf 1157564759124213952) (lf 1071977664975962192) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 11275616388) (lf 140754065293363) (lf 11275616388) (lf 11275616388)) (node (lf 1459221259480481796) (lf 693629114774667272) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16913375436) (lf 8707854079378573721626) (lf 16913375436) (lf 16913375436)) (lf 3342663))) (node (node (node (lf 13355901063) (lf 1638595) (lf 13355901063) (lf 13355901063)) (node (lf 1071961176731410574) (lf 1112511164086730778) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 134705007206549) (lf 7305631307199385174030) (lf 134705007206549) (lf 134705007206549)) (node (lf 974935) (lf 1062946276331094064) (lf 974935) (lf 974935))) (node (node (lf 10671546515) (lf 11677319212) (lf 10671546515) (lf 10671546515)) (node (lf 8120639529) (lf 1112518862949941308) (lf 8120639529) (lf 8120639529)) (node (lf 53332690034775) (lf 8117261028144852451348) (lf 53332690034775) (lf 53332690034775)) (node (lf 115457138711704186634616894) (lf 8191345268403510935620) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 88521357615247) (lf 7822257249148155150376) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953575611) (lf 1112518865097424988) (lf 12953575611) (lf 12953575611)) (node (lf 9076870067985174806694) (lf 6936696432321592819738) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178765) (lf 129757271130206) (lf 3178765) (lf 3178765))) (node (node (lf 15503515783) (lf 9127223304) (lf 15503515783) (lf 15503515783)) (node (lf 963880284776317062) (lf 96766150443016) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7449976937) (lf 7231970441589584003104) (lf 7449976937) (lf 7449976937)) (lf 3424599)))) (node (node (node (node (lf 9518817198302440767492) (lf 3441009) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15637881001) (lf 9530433550) (lf 15637881001) (lf 15637881001)) (node (lf 1679499) (lf 9445624753240890982408) (lf 1679499) (lf 1679499)) (node (lf 13577380159482921549872) (lf 1044923081460154400) (lf 13577380159482921549872) (lf 13577380159482921549872))) (node (node (lf 17985536004) (lf 1144001176099864606) (lf 17985536004) (lf 17985536004)) (node (lf 483379) (lf 999887084515123232) (lf 483379) (lf 483379)) (node (lf 1108003719927611542) (lf 8707709957593427836942) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523833403) (lf 7305793462074738245692) (lf 8523833403) (lf 8523833403))) (node (node (lf 6789122479188201341064) (lf 13423247412) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 138001528627387) (lf 16577511494) (lf 138001528627387) (lf 138001528627387)) (node (lf 70925010329693) (lf 8707655917696434176020) (lf 70925010329693) (lf 70925010329693)) (node (lf 70927023841345) (lf 120959567364166) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 1318945) (lf 1008916279371497518) (lf 1318945) (lf 1318945)) (node (lf 106115691323553) (lf 5903597689503081414664) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925227) (lf 8560136011600552755226) (lf 1925227) (lf 1925227)) (node (lf 3457321) (lf 9445777922907221852254) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4094042157) (lf 98416223453204) (lf 4094042157) (lf 4094042157)) (node (lf 7449731143) (lf 8781641045777941495816) (lf 7449731143) (lf 7449731143)) (node (lf 2023635) (lf 8781650066171335786528) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 136352529055844) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 12013928496) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 9445624756539425865742) (lf 16846135515) (lf 16846135515)) (node (lf 68726792364093) (lf 129754989428796) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 2214813717) (lf 139650862661696) (lf 2214813717) (lf 2214813717)) (node (lf 8389107771) (lf 140746078945331) (lf 8389107771) (lf 8389107771)) (node (lf 123709958095008) (lf 891794095449096212) (lf 123709958095008) (lf 123709958095008)) (node (lf 141304359002337) (lf 8781713137456840015942) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 123158188531870) (lf 1135043458961997944) (lf 123158188531870) (lf 123158188531870)) (node (lf 9445602264933327044768) (lf 666607517010395144) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7315742821) (lf 990876586591518746) (lf 7315742821) (lf 7315742821)) (lf 3350935))) (node (node (node (lf 4764803079) (lf 13087522846) (lf 4764803079) (lf 4764803079)) (node (lf 61026049777679) (lf 1112485875318915098) (lf 61026049777679) (lf 61026049777679)) (node (lf 8043744303020015894674) (lf 8117234003248553295886) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 8117450194722365145136) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087250813074) (lf 136350046027806) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1564839) (lf 12617441340) (lf 1564839) (lf 1564839)) (node (lf 12839492374438441861204) (lf 8781650056275731136526) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 139104664527069) (lf 13153992772) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 761917) (lf 139653010145376) (lf 761917) (lf 761917)) (node (lf 1135012671898730676) (lf 15972810803) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 108203214782563847118798886) (lf 140747421515796) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195139) (lf 1062977062656868432) (lf 3195139) (lf 3195139))) (node (node (lf 1368103) (lf 806225706286743560) (lf 1368103) (lf 1368103)) (node (lf 7822338331541218279556) (lf 8559982879317617229832) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8523735143) (lf 8707908122574102265882) (lf 8523735143) (lf 8523735143)) (lf 3342667))) (node (node (node (lf 1188963496369373188) (lf 15033983072) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 26941189365801) (lf 1071941381091909658) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364884) (lf 8781370833098833657870) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2023639) (lf 127555160834096) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 1638444) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 1112497972765573188) (lf 12416622745) (lf 12416622745)) (node (lf 69825498701855) (lf 6493974571253223391252) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304358985919) (lf 9445723865418042146884) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 122606352326807) (lf 1035920280117870632) (lf 122606352326807) (lf 122606352326807)) (node (lf 12819325103) (lf 1153042459476590643) (lf 12819325103) (lf 12819325103)) (node (lf 57731273498665) (lf 8560009910810986151962) (lf 57731273498665) (lf 57731273498665)) (node (lf 3326221) (lf 130857453863016) (lf 3326221) (lf 3326221))) (node (node (lf 31339370061833) (lf 990890333439754248) (lf 31339370061833) (lf 31339370061833)) (node (lf 128106595147973) (lf 8781442887394336833544) (lf 128106595147973) (lf 128106595147973)) (node (lf 8657952873) (lf 8560136014899087638560) (lf 8657952873) (lf 8657952873)) (lf 3195229)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 128104984289417) (lf 1044913185855266830) (lf 128104984289417) (lf 128104984289417)) (node (lf 1794187) (lf 1062924286098538504) (lf 1794187) (lf 1794187)) (node (lf 974931) (lf 120957017227296) (lf 974931) (lf 974931))) (node (node (lf 1216014783430647814) (lf 13422911532) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 1532083) (lf 1071944679626792992) (lf 1532083) (lf 1532083)) (node (lf 6376104027) (lf 107761669537806) (lf 6376104027) (lf 6376104027)) (node (lf 16980598971) (lf 8707746011679214305340) (lf 16980598971) (lf 16980598971))) (node (node (lf 828750302635278472) (lf 116560715481146) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1126004373065261234) (lf 655411) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 70925010329633) (lf 103364025614356) (lf 70925010329633) (lf 70925010329633)) (node (lf 8658083937) (lf 130855172161606) (lf 8658083937) (lf 8658083937))) (node (node (lf 53328528793625) (lf 954865382295502906) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115557171361) (lf 639585919246123016) (lf 106115557171361) (lf 106115557171361)) (node (lf 7449960547) (lf 882790194729222170) (lf 7449960547) (lf 7449960547)) (node (lf 3244331) (lf 9445795942803289505896) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 4630585349) (lf 4630585349)) (node (lf 892973) (lf 12013699092) (lf 892973) (lf 892973)) (node (lf 7449731087) (lf 9445732839631948070920) (lf 7449731087) (lf 7449731087)) (node (lf 2056371) (lf 9445777888822361391136) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 10200907800) (lf 1220629) (lf 1220629)) (node (lf 417831) (lf 990888683031461936) (lf 417831) (lf 417831)) (node (lf 14967070875) (lf 1071934784022380558) (lf 14967070875) (lf 14967070875)) (node (lf 141304224768237) (lf 8560280145480326545468) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 4093861909) (lf 15436677222) (lf 4093861909) (lf 4093861909)) (node (lf 4362575917) (lf 14764703795) (lf 4362575917) (lf 4362575917)) (node (lf 6913040483) (lf 9932767252) (lf 6913040483) (lf 6913040483)) (node (lf 141304358772929) (lf 14898937936) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 319523) (lf 98416223772692) (lf 319523) (lf 319523)) (node (lf 680003) (lf 8559955857719852957704) (lf 680003) (lf 680003)) (node (lf 8389500973) (lf 1153006175592775706) (lf 8389500973) (lf 8389500973)) (lf 3547567))) (node (node (node (lf 4765048839) (lf 11678081070) (lf 4765048839) (lf 4765048839)) (node (lf 105015240155279) (lf 1112496870435356698) (lf 105015240155279) (lf 105015240155279)) (node (lf 64327672045637) (lf 6493947546356924235790) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 108863462883376) (lf 16712114357) (lf 16712114357))) (node (node (lf 1237015) (lf 95668786282536) (lf 1237015) (lf 1237015)) (node (lf 2023591) (lf 990895280101228604) (lf 2023591) (lf 2023591)) (node (lf 139103322218709) (lf 9445795893325266255886) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445872513900345131196) (lf 1062957271447371844) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 18144022421519) (lf 136354877866086) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 17181335680) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 8781641052375011262484) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326211) (lf 1153051255569743952) (lf 3326211) (lf 3326211))) (node (node (lf 11342766243) (lf 792708304630841352) (lf 11342766243) (lf 11342766243)) (node (lf 1630279) (lf 7305631303900850290696) (lf 1630279) (lf 1630279)) (node (lf 110621361574202983892762670) (lf 6936768493214165762080) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3260753))) (node (node (node (lf 110511187370117) (lf 16644595832) (lf 110511187370117) (lf 110511187370117)) (node (lf 3288703017) (lf 792721498770374688) (lf 3288703017) (lf 3288703017)) (node (lf 1761367) (lf 7305703364793423233038) (lf 1761367) (lf 1761367)) (node (lf 13872496543863466164280) (lf 8191345257408394657840) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18143619751945) (lf 819244) (lf 18143619751945) (lf 18143619751945)) (node (lf 16711688377) (lf 990899682174271556) (lf 16711688377) (lf 16711688377)) (node (lf 140202833862871) (lf 87970862596116) (lf 140202833862871) (lf 140202833862871)) (node (lf 140204578824415) (lf 8707908145663846449220) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 87421577519247) (lf 864790088797028396) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325167) (lf 1112519964743286878) (lf 17114325167) (lf 17114325167)) (node (lf 7047258153) (lf 7231916395095520575514) (lf 7047258153) (lf 7047258153)) (node (lf 3326223) (lf 140753461313646) (lf 3326223) (lf 3326223))) (node (node (lf 89464347826477860678582280) (lf 1062947927477813256) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 127556839325892) (lf 8117414143935113560072) (lf 127556839325892) (lf 127556839325892)) (node (lf 8657952817) (lf 107762877497376) (lf 8657952817) (lf 8657952817)) (lf 3490145)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 3959808045) (lf 792714901700608020) (lf 3959808045) (lf 3959808045)) (node (lf 15906480325) (lf 122054918258696) (lf 15906480325) (lf 15906480325)) (node (lf 111830139851395718072385586) (lf 130852622024736) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 95667109314694) (lf 1116994971498381370) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025198314593337364) (lf 1153057305031344160) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6376087635) (lf 8707745986390446866446) (lf 6376087635) (lf 6376087635)) (node (lf 16846250171) (lf 8191246184813662093372) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107160603) (lf 136351925076026) (lf 6107160603) (lf 6107160603)) (node (lf 35738222026805) (lf 120952453726259) (lf 35738222026805) (lf 35738222026805)) (node (lf 70925010214945) (lf 8781496937186935144468) (lf 70925010214945) (lf 70925010214945)) (node (lf 70926889590849) (lf 8781641079862801956934) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 53330676293657) (lf 9150593972437638709312) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 8559928836122088685576) (lf 106115288670369) (lf 106115288670369)) (node (lf 1007723) (lf 8560172040397571784730) (lf 1007723) (lf 1007723)) (lf 3391797))) (node (node (node (lf 10000343173) (lf 3359103) (lf 10000343173) (lf 10000343173)) (node (lf 7315365933) (lf 1062930883168067604) (lf 7315365933) (lf 7315365933)) (node (lf 5839167571) (lf 8781713103371979554824) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 7305757426680649449520) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5704458261) (lf 92369580261406) (lf 5704458261) (lf 5704458261)) (node (lf 1515699) (lf 1112519961656279088) (lf 1515699) (lf 1515699)) (node (lf 1810525) (lf 127552879132686) (lf 1810525) (lf 1810525)) (node (lf 139105067180221) (lf 8707908141265799938108) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 6241624091) (lf 123159530176596) (lf 6241624091) (lf 6241624091)) (node (lf 8389107765) (lf 15570108467) (lf 8389107765) (lf 8389107765)) (node (lf 15504007331) (lf 1062930883168305172) (lf 15504007331) (lf 15504007331)) (node (lf 141303956119745) (lf 17180917840) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 12148088995) (lf 2023475) (lf 12148088995) (lf 12148088995)) (node (lf 1728707) (lf 6493947543058389352456) (lf 1728707) (lf 1728707)) (node (lf 16913375466) (lf 129752707727386) (lf 16913375466) (lf 16913375466)) (lf 3342661))) (node (node (node (lf 13355786375) (lf 13087752250) (lf 13355786375) (lf 13355786375)) (node (lf 131404458745999) (lf 12013748250) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510330785941) (lf 8707556835206096961550) (lf 121510330785941) (lf 121510330785941)) (node (lf 1135043461982617780) (lf 8781541988576371720240) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 10268893331) (lf 11275108392) (lf 10268893331) (lf 10268893331)) (node (lf 8120639541) (lf 1044938475629772860) (lf 8120639541) (lf 8120639541)) (node (lf 1135030266232520908) (lf 7231817312605183361044) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 9445872510601273245884) (lf 127556503011396) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 52228882882575) (lf 900815593186639896) (lf 52228882882575) (lf 52228882882575)) (node (lf 4228341791) (lf 1044956067815817308) (lf 4228341791) (lf 4228341791)) (node (lf 9076870068535266394310) (lf 8781713109969049321492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178761) (lf 129757136912476) (lf 3178761) (lf 3178761))) (node (node (lf 11745419427) (lf 891787497708085256) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504384708614) (lf 8707583853505326350344) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407344877742) (lf 8117360113933724549152) (lf 131407344877742) (lf 131407344877742)) (lf 3473749))) (node (node (node (lf 900803497552822404) (lf 17047249022) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105564995961000) (lf 87966299349024) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104419007622332438) (lf 8560081961807954444302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153058410315284712) (lf 9445723854422925869104) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10330428900450345598984) (lf 17046683692) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9150449853405299277976) (lf 1044942877702815812) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 140202699579551) (lf 8781370836397368541204) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445881521099734106302) (lf 9445804930211334963268) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 122606218043535) (lf 109964048203820) (lf 122606218043535) (lf 122606218043535)) (node (lf 70922862567457) (lf 1071984262649856104) (lf 70922862567457) (lf 70922862567457)) (node (lf 136904835915945) (lf 8191147086930162090010) (lf 136904835915945) (lf 136904835915945)) (node (lf 3408153) (lf 8707908158857985982556) (lf 3408153) (lf 3408153))) (node (node (lf 15637749927) (lf 1153057303420731400) (lf 15637749927) (lf 15637749927)) (node (lf 127556839325832) (lf 882780299124572168) (lf 127556839325832) (lf 127556839325832)) (node (lf 7315726385) (lf 8781532972581023940640) (lf 7315726385) (lf 7315726385)) (lf 3539301))))) (node (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 11879653513) (lf 891790799531458574) (lf 11879653513) (lf 11879653513)) (node (lf 1679555) (lf 108860778528776) (lf 1679555) (lf 1679555)) (node (lf 8657903665) (lf 10738073632) (lf 8657903665) (lf 8657903665))) (node (node (lf 1171595) (lf 1008893187278503966) (lf 1171595) (lf 1171595)) (node (lf 12886352040) (lf 16577200160) (lf 12886352040) (lf 12886352040)) (node (lf 122609976533143) (lf 103363622961166) (lf 122609976533143) (lf 122609976533143)) (node (lf 2056315) (lf 8781695110963702595632) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 138550143057966) (lf 101715631349909) (lf 101715631349909)) (node (lf 8254906427) (lf 108857020432435) (lf 8254906427) (lf 8254906427)) (node (lf 1144036915530088606) (lf 96766955749396) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 70927023841401) (lf 1062958370958999622) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8191210140627843104910) (lf 126457259802668) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691421873) (lf 1153057310265835630) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108541313192) (lf 7305757414586021543962) (lf 128108541313192) (lf 128108541313192)) (node (lf 3440927) (lf 9445804943405474496604) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 1342130966965370924) (lf 1112496870032703508) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449747535) (lf 8191345235418162102280) (lf 7449747535) (lf 7449747535)) (node (lf 2007219) (lf 8781641058972081029152) (lf 2007219) (lf 2007219))) (node (node (lf 10134659219) (lf 1135012668542779456) (lf 10134659219) (lf 10134659219)) (node (lf 16443220149) (lf 891809491229130800) (lf 16443220149) (lf 16443220149)) (node (lf 104576584825608357357961242) (lf 8191246159524894654478) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889492541) (lf 120958896275516) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 981886983952621706) (lf 123158187999296) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4094124085) (lf 135805524607056) (lf 4094124085) (lf 4094124085)) (node (lf 141302345490593) (lf 8707745989688981749780) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926620958785) (lf 8707908146763358076998) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 105563922088088) (lf 1117015866312949856) (lf 105563922088088) (lf 105563922088088)) (node (lf 9445602264933595545776) (lf 5903624711100845686792) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16846282987) (lf 108861986488346) (lf 16846282987) (lf 16846282987)) (lf 3359035))) (node (node (node (lf 1613957) (lf 10201686040) (lf 1613957) (lf 1613957)) (node (lf 3154436111) (lf 1153002877057654804) (lf 3154436111) (lf 3154436111)) (node (lf 14295916691) (lf 7231790287708884205582) (lf 14295916691) (lf 14295916691)) (node (lf 8121131061) (lf 7305793455477668479024) (lf 8121131061) (lf 8121131061))) (node (node (lf 117110136316053) (lf 117658348077086) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564851) (lf 103359462211635) (lf 1564851) (lf 1564851)) (node (lf 6510321749) (lf 8707854072781503954958) (lf 6510321749) (lf 6510321749)) (node (lf 141304224653533) (lf 8560181070686570725444) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6241624097) (lf 126458870415456) (lf 6241624097) (lf 6241624097)) (node (lf 139101174472885) (lf 15839158380) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418583777378) (lf 127553281785876) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 1157564758855778496) (lf 1153042459476590672) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 98967322116228) (lf 140749501890679) (lf 98967322116228) (lf 98967322116228)) (node (lf 117111747322053) (lf 84671522357256) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 8781641055673546145818) (lf 1957999) (lf 1957999)) (lf 3162443))) (node (node (node (lf 13356032135) (lf 14228676692) (lf 13356032135) (lf 13356032135)) (node (lf 8781505959783715618958) (lf 1044919782925033498) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 134704470204565) (lf 87970459942926) (lf 134704470204565) (lf 134704470204565)) (node (lf 2040055) (lf 1071953475720052784) (lf 2040055) (lf 2040055))) (node (node (lf 14429642899) (lf 12080021548) (lf 14429642899) (lf 14429642899)) (node (lf 8120639513) (lf 1071960072789655603) (lf 8120639513) (lf 8120639513)) (node (lf 53332690034719) (lf 8559982885914686996500) (lf 53332690034719) (lf 53332690034719)) (node (lf 115457138711701987074490430) (lf 8560280149878373056580) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 105014166282395) (lf 109962437885992) (lf 105014166282395) (lf 105014166282395)) (node (lf 12953575599) (lf 1071977664975962163) (lf 12953575599) (lf 12953575599)) (node (lf 1908841) (lf 720660608143589402) (lf 1908841) (lf 1908841)) (node (lf 3195149) (lf 130856782774366) (lf 3195149) (lf 3195149))) (node (node (lf 8486285992611741450374) (lf 12013600776) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 8117360100739585015816) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8657952877) (lf 7305757417884556427296) (lf 8657952877) (lf 8657952877)) (lf 3473751)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 15637749897) (lf 16577052686) (lf 15637749897) (lf 15637749897)) (node (lf 1794243) (lf 9127460872) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 1062937480238071840) (lf 1007733) (lf 1007733))) (node (node (lf 1171471) (lf 107213658816552) (lf 1171471) (lf 1171471)) (node (lf 417827) (lf 1044923081459916832) (lf 417827) (lf 417827)) (node (lf 1108007568553853078) (lf 8781496933888400261134) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114833147) (lf 107764756545596) (lf 17114833147) (lf 17114833147))) (node (node (lf 720660063086346376) (lf 123157382692916) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 138001394393243) (lf 990900775847247923) (lf 138001394393243) (lf 138001394393243)) (node (lf 53332690051105) (lf 8781442893991406600212) (lf 53332690051105) (lf 53332690051105)) (node (lf 8658083961) (lf 122059079008326) (lf 8658083961) (lf 8658083961))) (node (node (lf 2214846489) (lf 7084387492795500675124) (lf 2214846489) (lf 2214846489)) (node (lf 141300197744817) (lf 6493893499862860808200) (lf 141300197744817) (lf 141300197744817)) (node (lf 7449976939) (lf 8707709964190497603610) (lf 7449976939) (lf 7449976939)) (node (lf 3506473) (lf 8781713150650979549278) (lf 3506473) (lf 3506473)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 401453) (lf 81371847065620) (lf 401453) (lf 401453)) (node (lf 5302181903) (lf 9445723832432693313544) (lf 5302181903) (lf 5302181903)) (node (lf 2023603) (lf 9445732852826087604256) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 1135043454868357240) (lf 14161207443) (lf 14161207443)) (node (lf 466995) (lf 11812134960) (lf 466995) (lf 466995)) (node (lf 14832853147) (lf 9530114062) (lf 14832853147) (lf 14832853147)) (node (lf 114852675792889672658419804) (lf 130854501072956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 14228717652) (lf 270363) (lf 270363)) (node (lf 35738221977645) (lf 140749501890640) (lf 35738221977645) (lf 35738221977645)) (node (lf 1153045214564941984) (lf 108861583835156) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304359002305) (lf 9445795924111591833670) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1008911880453079192) (lf 9372063005305799114848) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602263833815416992) (lf 81372987424776) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7315742765) (lf 1044919782925271066) (lf 7315742765) (lf 7315742765)) (lf 3375425))) (node (node (node (lf 1543626759) (lf 13087604776) (lf 1543626759) (lf 1543626759)) (node (lf 91277957943850287122137102) (lf 846761396367941658) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1744981) (lf 8559955861018387841038) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 8560172052492199690288) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230218758660702340) (lf 138549069316126) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 16577429564) (lf 1564823) (lf 1564823)) (node (lf 139103322218715) (lf 8707908115977032499214) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527037) (lf 990899676335702084) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1302559) (lf 15435874404) (lf 1302559) (lf 1302559)) (node (lf 138551351550138) (lf 15972884590) (lf 138551351550138) (lf 138551351550138)) (node (lf 131407277777123) (lf 8191345242015231868948) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227907) (lf 1071984262045827152) (lf 3227907) (lf 3227907))) (node (node (lf 3154452519) (lf 1112470480947937288) (lf 3154452519) (lf 3154452519)) (node (lf 918844288368394372) (lf 8707556831907562078216) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927727) (lf 9445777885523826507802) (lf 7449927727) (lf 7449927727)) (lf 3178833))) (node (node (node (lf 1188972292462395396) (lf 1597540) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3288719405) (lf 1071955127940530202) (lf 3288719405) (lf 3288719405)) (node (lf 1098995421161226388) (lf 9445453619753585475598) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 13872528070710259515496) (lf 129754184122416) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1253401) (lf 14227767340) (lf 1253401) (lf 1253401)) (node (lf 16711622837) (lf 107764152664132) (lf 16711622837) (lf 16711622837)) (node (lf 52232909938719) (lf 6936696429023057936404) (lf 52232909938719) (lf 52232909938719)) (node (lf 141304358887647) (lf 8560289157077627813956) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 105014166282383) (lf 1116985074618499112) (lf 105014166282383) (lf 105014166282383)) (node (lf 12819325087) (lf 1044957166320730163) (lf 12819325087) (lf 12819325087)) (node (lf 8121032807) (lf 8707583863400931000346) (lf 8121032807) (lf 8121032807)) (node (lf 3162383) (lf 140753058660456) (lf 3162383) (lf 3162383))) (node (node (lf 57727649128457) (lf 1112510063367127048) (lf 57727649128457) (lf 57727649128457)) (node (lf 110514274869385) (lf 7231970428395444469768) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449944145) (lf 8707709967489032486944) (lf 7449944145) (lf 7449944145)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3473779) (lf 1597573) (lf 1597573)) (node (lf 128105521160329) (lf 1044933529370951694) (lf 128105521160329) (lf 128105521160329)) (node (lf 1925259) (lf 1071931485487497224) (lf 1925259) (lf 1925259)) (node (lf 1007715) (lf 122056528871456) (lf 1007715) (lf 1007715))) (node (node (lf 1216014783430770703) (lf 123154631229484) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1466531) (lf 1071955128343183392) (lf 1466531) (lf 1466531)) (node (lf 6241869907) (lf 8117450176030667472910) (lf 6241869907) (lf 6241869907)) (node (lf 17114816747) (lf 8781532987974186729532) (lf 17114816747) (lf 17114816747))) (node (node (lf 828750302635262088) (lf 123157785346106) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1126003273486450842) (lf 1466448) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 70925010313297) (lf 8117414150532183326740) (lf 70925010313297) (lf 70925010313297)) (node (lf 8658083905) (lf 140750776959046) (lf 8658083905) (lf 8658083905))) (node (node (lf 53330676293663) (lf 9150539925943575281722) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115557105825) (lf 78074452492296) (lf 106115557105825) (lf 106115557105825)) (node (lf 8255299691) (lf 107762474844186) (lf 8255299691) (lf 8255299691)) (node (lf 3309867) (lf 9445804950002544263272) (lf 3309867) (lf 3309867)))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 4094042157) (lf 990873288056397844) (lf 4094042157) (lf 4094042157)) (node (lf 6510223439) (lf 8707908112678497615880) (lf 6510223439) (lf 6510223439)) (node (lf 1859795) (lf 8781713116566119088160) (lf 1859795) (lf 1859795))) (node (node (lf 1677893651) (lf 105563317338136) (lf 1677893651) (lf 1677893651)) (node (lf 516135) (lf 1112510066051481648) (lf 516135) (lf 516135)) (node (lf 14698569883) (lf 1152999578523009038) (lf 14698569883) (lf 14698569883)) (node (lf 141304224768221) (lf 8707854098070271393852) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6241345557) (lf 16644636792) (lf 6241345557) (lf 6241345557)) (node (lf 68723839311917) (lf 14765416540) (lf 68723839311917) (lf 68723839311917)) (node (lf 7181475939) (lf 990873288056635412) (lf 7181475939) (lf 7181475939)) (node (lf 141304224751841) (lf 15570108496) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 811043) (lf 135802302988339) (lf 811043) (lf 811043)) (node (lf 811075) (lf 8707529810309797806088) (lf 811075) (lf 811075)) (node (lf 68726792429613) (lf 120956614574106) (lf 68726792429613) (lf 68726792429613)) (lf 3178821))) (node (node (node (lf 9597689991) (lf 13087653934) (lf 9597689991) (lf 9597689991)) (node (lf 131404458762415) (lf 84667764465690) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132995510293) (lf 7231817309306648477710) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549845) (lf 8117459201921619902512) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 102265856147496) (lf 2080579607) (lf 2080579607)) (node (lf 2023575) (lf 1112510066856788028) (lf 2023575) (lf 2023575)) (node (lf 9298167940976811344076) (lf 9445804900524521013262) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 9445872513900345000124) (lf 1071964470836330564) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 34636831121423) (lf 138555109113976) (lf 34636831121423) (lf 34636831121423)) (node (lf 4362592315) (lf 17180917879) (lf 4362592315) (lf 4362592315)) (node (lf 128108608413863) (lf 9445723839029763080212) (lf 128108608413863) (lf 128108608413863)) (node (lf 3514795) (lf 1153052355081388112) (lf 3514795) (lf 3514795))) (node (node (lf 11745435815) (lf 1112485874110955528) (lf 11745435815) (lf 11745435815)) (node (lf 12027736550504854511682) (lf 87970057289736) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407411994799) (lf 7231916398394055458848) (lf 131407411994799) (lf 131407411994799)) (lf 3342673))) (node (node (node (lf 110512261111941) (lf 16912572540) (lf 110512261111941) (lf 110512261111941)) (node (lf 4362477613) (lf 1112485875721568288) (lf 4362477613) (lf 4362477613)) (node (lf 52232641470535) (lf 96766553096206) (lf 52232641470535) (lf 52232641470535)) (node (lf 141303956283625) (lf 8560280138883256778800) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31337759285257) (lf 15435874348) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416524441) (lf 1112510067393658948) (lf 12416524441) (lf 12416524441)) (node (lf 123710025162911) (lf 8117288049742616723476) (lf 123710025162911) (lf 123710025162911)) (node (lf 140204578824383) (lf 8781695121958818873412) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 122606218076311) (lf 1135006070465789996) (lf 122606218076311) (lf 122606218076311)) (node (lf 17114325151) (lf 1153043562411065438) (lf 17114325151) (lf 17114325151)) (node (lf 66527500738601) (lf 792718202181648410) (lf 66527500738601) (lf 66527500738601)) (node (lf 3358995) (lf 8560289170271767347292) (lf 3358995) (lf 3358995))) (node (node (lf 10920940896786848227336) (lf 1112518859460280328) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 110514207752328) (lf 8560136001704948105224) (lf 110514207752328) (lf 110514207752328)) (node (lf 7449747505) (lf 8117450185926272122912) (lf 7449747505) (lf 7449747505)) (lf 3514795)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 7181033517) (lf 846758097833058324) (lf 7181033517) (lf 7181033517)) (node (lf 15906611405) (lf 127552476479496) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 140748226822176) (lf 2023669) (lf 2023669))) (node (node (lf 95668115988618) (lf 1135009370007896122) (lf 95668115988618) (lf 95668115988618)) (node (lf 12685090997) (lf 1112492473865175088) (lf 12685090997) (lf 12685090997)) (node (lf 8255168603) (lf 8781532962685419290638) (lf 8255168603) (lf 8255168603)) (node (lf 16846119099) (lf 8560181066288524214332) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107389979) (lf 138550948364346) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026797) (lf 120958292295760) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450695200) (lf 107762072190996) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067553) (lf 9445723866517553774662) (lf 8658067553) (lf 8658067553))) (node (node (lf 106113677910169) (lf 9371954901322555981888) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 8707502788712033533960) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960235) (lf 8707745992987516633114) (lf 16040960235) (lf 16040960235)) (lf 3522869))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 1433647) (lf 1062930883906732052) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 9445804897225986129928) (lf 6107603027) (lf 6107603027)) (node (lf 2007157) (lf 103365904662576) (lf 2007157) (lf 2007157))) (node (node (lf 46732801155093) (lf 10603560990) (lf 46732801155093) (lf 46732801155093)) (node (lf 1564857) (lf 882808885621522483) (lf 1564857) (lf 1564857)) (node (lf 53332555817045) (lf 129751902421006) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067049149) (lf 8781695117560772362300) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 270357) (lf 138552693194836) (lf 270357) (lf 270357)) (node (lf 8389107757) (lf 15570722920) (lf 8389107757) (lf 8389107757)) (node (lf 1053968771877191842) (lf 1071938082557263892) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 1157564759124410592) (lf 999920069864292432) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 12148088965) (lf 135804450734131) (lf 12148088965) (lf 12148088965)) (node (lf 1859779) (lf 6936669400828223897608) (lf 1859779) (lf 1859779)) (node (lf 15906717900) (lf 130852219371546) (lf 15906717900) (lf 15906717900)) (lf 3162439))) (node (node (node (lf 10134610055) (lf 12886040640) (lf 10134610055) (lf 10134610055)) (node (lf 855780697969049742) (lf 16577151002) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 117112149942421) (lf 6493974567954688507918) (lf 117112149942421) (lf 117112149942421)) (node (lf 991351) (lf 11811815472) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 126455112319016) (lf 10671562903) (lf 10671562903)) (node (lf 4362543129) (lf 1112516663926652988) (lf 4362543129) (lf 4362543129)) (node (lf 1135028616763703500) (lf 7305604288900155785236) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 2089087) (lf 129755526299716) (lf 2089087) (lf 2089087))) (node (node (lf 52231030431759) (lf 1144024266716463128) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341883) (lf 1112516666074136668) (lf 8523341883) (lf 8523341883)) (node (lf 9076870068535266394278) (lf 9445795896623801139220) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211529) (lf 130856648556636) (lf 3211529) (lf 3211529))) (node (node (lf 15503515811) (lf 74772159815688) (lf 15503515811) (lf 15503515811)) (node (lf 127008023060679) (lf 8781370829800298774536) (lf 127008023060679) (lf 127008023060679)) (node (lf 139654017663150) (lf 8191147090228696973344) (lf 139654017663150) (lf 139654017663150)) (lf 3490133))) (node (node (node (lf 900812293645844612) (lf 86870747086878) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 105564995961000) (lf 135800424103968) (lf 105564995961000) (lf 105564995961000)) (node (lf 12618104422856248573974) (lf 8707655914397899292686) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9445854497302812360888) (lf 8560289146082511536176) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 88520954929301) (lf 102266258800686) (lf 88520954929301) (lf 88520954929301)) (node (lf 1531963) (lf 1112518863486812228) (lf 1531963) (lf 1531963)) (node (lf 1144037465621479638) (lf 9445453623052120358932) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9445881521099733975230) (lf 13288210502) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 122608365592719) (lf 1008911876090232876) (lf 122608365592719) (lf 122608365592719)) (node (lf 70922862469153) (lf 1112519965414375528) (lf 70922862469153) (lf 70922862469153)) (node (lf 128108608430249) (lf 8560081968405024210970) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473689) (lf 8781695135152958406748) (lf 3473689) (lf 3473689))) (node (node (lf 97318121824393) (lf 806225706689396750) (lf 97318121824393) (lf 97318121824393)) (node (lf 127556839309448) (lf 107761266884616) (lf 127556839309448) (lf 127556839309448)) (node (lf 8657936465) (lf 9445615759235775758368) (lf 8657936465) (lf 8657936465)) (lf 3359079))))))
set_option maxRecDepth 524288 in
private def p34826 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2214445871d1111390e6b981331a0d390629284dc9bab1a0482047cd8f9a10126b9c0891af134063dc87d08e3f022438f8d7898e300e454fc08d0872220e3b687ad0fad1c7e0a8871f0272375238fc40d082a1c7c26f84dd0266054c0088021010e14942948e73027231c454f8e431a02056c232902b109621cc0d0868105de032238fc13b027239021aac36b074d065e333868082a7054c04483551ce621dc38f81a3032e212c1ca83891106216c14a879f063221ec31486210e0e1a0443948838112046c6bc471f90ee0d54739871f10d51a163338684910302343b4806f0ec320743b0487f84c622021aac15307360c4c43b885b032e21ac43b8415081a1374264832d1c81065e189885b0112068c425832d023635ca0c8c25f03c6176a0a9cddb02a305440cb818d10fe0d540c88197031a1cbc42f815290ff21fc0c8c19110ee05440cb818d0e760d561aa884a90bf1054281885f09fd2156816883c832f411c0c69029032e105c2ef888310a93f2e3338fcaa0530224043904c832f06340cb9029208d415e17d8fca9107021c63b824b1ce1217e044808706d203ac0c04197832e217a0a9c18d0112021c0c1815283230644351887f882a103426e887e832306440a8c089010e31dc0a88d7883230644425487f8112211e09781451af50c26146811b061121061468308832306440c684170112021c814887b10be0da40c082d304be21542ef85d11ce11c36044808705860afc0c043558112021c82b4191831a0d54739870d032240a443d41918322212a3d9c7a90e0a1e7c398888311121a2c19182e10c820e043d987b510761ac42da887e8f530d5c1ad88830f3e22321aac70503220634425902906aa0664423435590f61a243308089031a021c0c184e301be06041aa836f10b61b941468323108220d43d4812f061131ee41f883c83230de40c841539096022404381531afa054463d41538112021c0a9815918a941663b887b9905e1ee282bc369075a0b0c0c046858b021a1282ac0eb20a7110c24650518eda1eb43de504f802200840d88347019141361b9825f05a60602825c7c3103a1dca7f7c7b30f6a20ea0cbc18d0112009401180110032021c0cb818309fa0ddc0c08fef10d6067442341979096065c43547a7907e1e9a824c37304bd411e0c8884aa08b04ec66e504381120d14804504190be21cc389887aa07f076c2b0503b86ce40ea81ec1870539406e33382f9203540ee0eb827b04bd40e630586010bea3d4a81bc66720351e7632f82dd0f3922961ba85dc914722943928723114540d606384d8a067197c3228fad0cea1f8681687e09f8707c415d8fc30f111e960b082bb0f4a1e1a66dc14d1a311e7e1b88cda8eb31d643cf429d85160a72818c6690d1e1bea0c8c19110bd1f6e41a87daa05f0a4c1a382e90cb20ab2816c83f103d40ae43b871d10bd40a6044808709f2060a66dc089052a1a6c18c48278f62208e41288228627022414a83128f1b1e344088826912f0a4c17482ac912704bc66d4727868e224c39388968f3b19d414d81878f3a20820c1c183059e061a813ccdb0276345a812c6590dad408e32c868f0dad408611a8cfa86270d9418948058fce204440248138cce1954177867e8eb71d6c409861c8f3b20d43ce501f8d361bfa3d0c75b0f420aea3ffc83f0ffd407607d82bb1f861dea80dc6510cfd203e408880e99b3051466c50198c6a0b6280bc68f0c7922ae12982d8914b229439488aa8f0304ec0978cf68eaf1d5c3c048b1852a19a434d863c915f22bc458870d114940563ff883f0f11404e41f87e084cb1a3c37e426384c60b34132501181c6044a807c1b903cd4036221846ea01712bc09246dd852a0c5431482d88db31b7431086d8a0130a5434a8316a00f19b407184430915401614a8312a007199c8014fe98cce3fa21d7c66b03be14f42af41178c4218cc236410f822e0b0c08743ab875e0afc1d5500385f2194c341500188c613627ffc73506d61bfa7fec2f704313fee179819f02293fe61cf838f05b11eee40e87ba9fef0bc410c82cd074d11fe332847e8f4b20943d243e787760f9a422c6670d0b0be4342447385e20bdc0d7446b88d61894239479b8c4218cc234424f8cc20d8c373824f108a20443cd4ff581c604527f9c1db0ac53fc617c86829fdf037c06e8501082a00b27f6c0c708dd3fae17d86849fd30bec3414fe7810e02727f2c0eb09fa0ddc24586330dfd3f8e043809b013a01fc03e80eb06e60bdc7d44fe18762150c01a83c49fbf0ba41d4479780a210bc04947538ea61e5a7eec59f08313f6e1e287518ea21eea7ecc4b10c793f5e7d782248f2720bc3c94fd580a23f4e12280949f5f3ebc3c94fd1896a10627e7c04d00dd3f362cc824304493f2e32886809f93085403f4fc788f618743f1883510291d463a8876901191efe41687be9f8b007400a807e9f8720fc3d04fc186ce09a27dfc20700fd1e463c8882d0ec93ef602880949f77083c03f4fb9807202327d5c3770d1e3eaa7dbc40304493ed63b28fb3905a1dba7d8c10305b13ebe41787708feb1fdc3fa4fad887a11ea7d5c66909f21cb437f4fa98cd6076c16c4fa78c9e16cc7cf4fa58cd217647d1c1e30ac925c62b4857512e13e860ed855e9f3f15a429a85469f3b038c24542018426080416c4f9b8a6a1532337c65f0cdd) (ReplayFast.packedGroup 6 0xf3e1dc83ce8137021c04d46398cda3e72244c66d091112463368490891719b4245448f8cda123a256c3b9095918be3178638907b0ee441e4809889e13623f7c8090fdd079e2ad81e6a0f30b6408382a3019141b63dc875e895b011c20d846107a504c62568130a08f021c823503984a2403a04cc08702ca402c0d6801b015a0e341ce80991017094416c47f18fe2202a80ac41b1ea70ee41fe83ce910b12a429288849e5f09642ee4f2d840e09f2246c10509193c1e1ce87629d43010c0e24ddf80a20ecc3af87710f8201b40378093012a0f6406c8361039e1a9a595c75f0ee201b4049882581de053c0d4476380b21d8a3b6c38d04ae0a123b1c05b05b1123624680ca8db303bc0d446a7915e01b41718fc2891b006c03d4473a02a07c221bc7ad0ec5021610a80838106003c0424401809a22ba04fc09f1d4a108c3018ea08397083416c41c3839600540e1409d810e018412d809c847305d416c4131895618f204fc09f0262426c04f81311dfd08b6840842b085a3d22098c423084a180c790409f826205c411c8f07084610b481c809f0db2123411688fa813f04c40b882391e0e108c043809f085a40e412e826b0a4a42a211cc087026205c404d805f00c2027c21b8239104a149c796842d16523d4c595889d0bfa3d3c83c8527113a06bc37986eb05b2422423982fb0db6188c7d185848473149c04381710136017c0308049205a12a482d905d0a02377c79686f308ea10b460b8b291ea600c416c889d047217f40468473035e3d3c3b682fb0f5a100221bc13108461a9c796413182623c1c211822d1e5e0dec1359086826310dc836909d026141de84785da842f085c16c506d884642ea21bc43720da416c0bd8d67828604e46b3506da0da10dc85c506d886e3cb482d817b20d910de29184230c0610dc796905b02fe05ec8028da90606245a593c74520ee1d1a3c2c82f0f0904c6098813d028e359a098ce09026236b2200c4010f8a2c9a85dc6031e2542e62168f3a964f2c9c2c250b787ee161a81cd0391ead3cbe70786011c253c1e85b8f070c163cba85bc6010c063c2a796d0b71e0e109c79650b78bd6180c784509d810e12d40bd909c9acb359409781451b1535966f5813b1ac942d63af8767905e1d9a859c3bd083142c61dc8047079d428e01890a286ff0dfc758501f8112407a84ed09d0249370e09c814d1b85411e0b29046a15f1a641c150ad80ae42ae01e807aa0cb1bc412e85de9eab050c0a681391ad52c9e2a483dc8d53004c01381c48d4f05c4412448d8d4e3d0c354848c8d4f1a9c3568f47104b021c04d805f0a4e1bbc832908c891b021c04d805f164e3d5429386ef211a1414258848c9007209440150a9835a06a417983a6a14f05347a150a5888618f2851c1ef1f9d205640a861ca14300740e2509f803a070284ec01b0135426e2158f34a12f00e42a18fda80e7106c84b407180e6000403850978772425c26b509988c2116c8474ffb81be3fea84bc46108b6424282ad05b0dde13fc33690548fe7208c3f947e5904a1f9284ac1d704c10c5614a8314a1270bec16c4e4189523902848d08f0831414e3369052a11f169c2d2863ca11b05c4454508b810e027a844c89d05b219ec3a45087875623aa842c1c721070a8c16c50819e463c242188f029e47109c2128f22a0ff03bc06548a98a4e22a283ec6f90a0541ee37785dea0f31d1428187470d2641de32886daa003106c80050758d2a0c52839c3bf0c7941c6082807ca0df015c7f3506d9c0204c46d2506b8f5a1db2834c6e90bbd1fb641787eca0cf140c832c50520c712c4830c66d0919417e2548502a0b712a4377905aa0bb12a482dc5230a05413604490478152402a816c08700ae026a80fc0a9096a0492721c0310119377e33686690a0d37562048d738cda19a427f4639859218e42af4a778aa61772459c20b010119e633c863c915f00c403748a98dde140a362c04101011ae635c86c50c79229e02e83ef07cd227e20585530bb522761c883a105b1226e14c8297005922367ac85191c2d222e085807c9113154c1f683e6910f145c771488582e2140243fc2170212020241ec0450836118c1e6480782d605bc16c47b383a23e6a3d4c7f1100d1e7e02383d08e3f0bdc08a470d8826140237fc0e709151a063348371203d0e0e33486fe85531a2433087090ba21b8a0a9c15302a21054206801100421c7c6b98e4305520a841a680c90f3e041c17d8dd50e1a1a0426e8e731112212a154c71f0636054c0a8808714ee0aa4382889b110a222c3d483830f5e20fc41e88870f66223433086890dc6171c2e8887e910f29dc44d888b082a103426e902d110d226e1548a771ae6054c0a88415081a222426e81ad1ba922260a880871112317c6ea815b0a46377a444c0870a4e14a409d8c7902b639d2154ca771ae6054c73982a91112046c340879f1136227c38e889c8d0322bc45988a70e0e22a2154ce430e3e004401086670d020aa432980d091671c4c38e88b294ef35cc53b813b1cd140b62648e68a05701b43b7c76f105a1d726eac13b1bb929de721815302a2105420684dd09be119481585250a4613e453b8dd51ce540ae206841509be390c23284dd02a6022404381830a5239cc815818b05a20ddc6ea502b9ce6054c16b868110e540a616182bf031521ce81588729113)) (q (ReplayFast.packedGroup 6 0x12e41b68314a37f096c12e82d8a37b11748b551bb80ae42f28dcc17d236f05fc16c51b588ea0f5a8d9c09b1fce0424080880b86e6202a8d8c03f00ae3efa8d7c0a9025146b620c81290d3a0c528d5c483089946a6240844c8c3b1eac30e51a787b60f74215847aa34b017c03082d8a347107488350bf885a42fa8c6c17904711f7e054918d2175129609481790f59128e25184a50f8f11643ef87c6a31b04a40bc918ca34310f429a84590a8e467e3fc87dc88e7074423987b28fc710f423d84590fb61f8a8cec1090ec5466e8478fd0a3330eec7ee5197807e01f28cac10105b1464e03382d8a32310cc0ac80929173043c45c518f883e1b3423284de9fa302247e8518d8f5a137a8c5c36f0f5946268a5863ca30f08d440b518587de011423180cb01a2037c8c1c2ed02294606025806ca2ff03d4036517d8d8e3f2a8a6c6552299415e20e9056a1f700fc87d517b8866056c04b5179811202a406481bd005945de064865b019545d60b8902ca2e70274403902ca2e314a426e5051a0a20f128b7c77122db1d9c046516b8b46168431e516987b608fc2a485dca2cf010420e820707a6070c0e2865b003a01ec082810b0559459611785991c8641ac3e65163845e390a8b0c1310c7a168c20c515f8b321dda8aec087228f167c8a3515b8b321de28acc3b9083a10628abc55f0c6e122a8aac1e900dd454e20e90b0a2a3167c53b514f8376154429f514d85de065a8a5c0ab0899452675082ac81a70f6c8258fbc819b034c00980cca28f436c89a51459c8642d445751438d7618f28a0c165014144fe25b863ca27b41a412c809d02de05ac4038201073a0a1289dc04d00621d943b487bf0ec21eec89cc3db08020f141e1853503a21534327913790021f242a35135883e16ec859c6cd0d7604c4859863ca267059485d5131841244be02181c5004e032a896c36d0f59428e85190b51c8544ae3b4876100d944a63b28fb32221449e2dd86bb21b618f2892c1ff00f5448e360863ca243107c36385ba903b1dac3b287531f66207288fc41d223b0fbc82b511b8f223f3288cc4570785445e02383d2a22b1d243a3868f0e05444e1b8869b0e051e8e2a387f90f4544461208fbc9f6f3edc7f6510f8e561b5a886c43504963fb2885c09b00be0b62884c4430915437e21a90dea20f167c2df5105883e08242e2828703861b3444b5089807e081c140876d050e094c8448fb182163ec2881c48701d9440632b86d6a1ff1efc3ae50fd883a16fa87dc20f00f543e645486ef21b943de37784fea1eb0394074802ca1e73ecc04950f18c4211bc26f50ef8aa60f8a876c05d005943ae80383e4a1d309048748771012943a63c9859304821de40058224a1cf41b41e250e58f320892871c76300f51e663cc87cca1c3082414350df80963f4a86ec4130bb5436e0dd9074a1b300743b182a3038d435e2ba806ea1ab085414250d384aa0c52868c4950f99433e0dc802ca19b117c31e50cb87460a12864c04507a5431e25a88a8a18b1bbc3a25079808641e2861c04100ba0fbc03f50c1892a1dda85fc54b07b542f601f820700f542ee05481249e0f0e3478350ab820a42aa85cc41b008a118c1e950a984b23f9a84dc3ed1079425e0258092a1133c1c03d50878476390a840c0ff020e0b6283ac54f0a7d41a612c908a9fdb012c04a4fe380c602827edc0a901953eb62c98241044d3e6e2818f238d360dc418a487f804e032241fc52520bd20d62a983e69067018c44441ff83fe084416c482f80c6026a416c04b0eca3ecc04a481d812a001c11246a780621a9a40dc0571fc5206601c8fda902f0ec484b479d8c8e1e7240ac5a720d1204601e887e8f67198c3d9478182661e023fdc65b1fd91fde3318f9a8a9b198c2a643c387620f0a1e2c3b1078911ee332847a8f6b19947d646738cbe19ca338c65f0ce119d632f867488fb199423e46e58cc21b92373c6610dcd1b8e33086e287af0ecc1eb43dd87660f721edc3b307b50a6e145829a87b30ecc1ec47ad852a41d2116c22d08463c8a3d5c7b50f551e0e3da87828eab1eb43aa47998f5a1e623bac7ad0ee91de64178778801b20bc00647df8fee1f7a3fcc8110ff51fae41a88148e9b20d43a647cb906a20ca3e4c8350ff1129e41f84a6814b20fc052474f903a1d3a3e1c81d0f851dde41687768e9720b43a5461d903618723e3c8190c391e8e40b861c894f1fac25344058f9610123bcc7c908091dde3e3840485771e8c15d40a58eee02923a6c779014900363a6800c8eab1d54006474f8e9e00323a5c74b0019060e044808703053ef62178fbca0af01041e7503f8cce415a154c3630551402e335903e8dff112c37f42658cd209923cfc3b90f3d3ffe3348ffe9fe702248054fe58cd23f927f5c6671fd53fc63338ff09f4719ac7f941278112049a091c089024504a604481288257022409543eb87760faa1f1c3bb07c5028604380a08df719a437d4319852a0c6218bc295062d1c0e33487028dfb19a437e412581120492226c3bd08991a0e33386828cff199c33f467d8cce19f21e6c3b907991c06334870081670a6405942ad85260ab22b0c66b0ac13e863358fa28acb19ac2b2455d8cd615727cec66b1f41157e335855e8ac719ac2b143e987760fa21f2c3bb07c914fe1df853e87970ee41e543d387720f4a1e8c3b907a1) (ReplayFast.packedGroup 6 0x3ecc028927f012611d49445245a48a1fda977c04d07b54bb611d808ca5d703ac24552e981621132973c171105d4b9636485bc87270e4c971c205050d4836254852324194b861f690b0a5bf036c3da52dd85ba19ca96dc03125a5464e0329192a5b3037c28052d7829204fc6f752d5809610a43b287691f661d8404a809300de4abc06b8361039e0b8c80e52d3809610a43a6c74d00d94b460138015019d19d63c68674a59f0c5409452cd87761062965c04b0852425c3b792aea593018c1f252c781b61f8a962c2f307514b0e0719060a583003c84f52bf88360f4a95ec043019e4aee01381c6a573144c21c52b7a13e01ea95ac42f24fd4a9e2148438931f056c84b49798c8a19ca19cc33506720cac4c7497592f20c841938974930b012c8f0806e930326142b9898892f708d41198ebc92f325cc198897892ef0a5414992a6863b4ad44c08977063a25ea95ad2b512f20ca44ba52b586460ccc4b952b381be062a06ec0e101ba00b2958c463008a0342957c03500d94ab62148094a55710a4815c04b20560252954c6cb09b54a9e1cd86cb0699150e2a183c4a54b071c31182aca54715641f552a181ca00b294fc04b01214a7620984090b75477632391dc901b208c406529b8f4e20c23a8c0390ea20f0a94cc413252f19ac33485daa52b012c037529380ca0f9a948c04301914a3e7d98fbca51b010c06680cb052647da945c8171e6d25ae4b585750af226aa4b5c96b0ae6259a879d0f30ec94a260a78500a50f01741f252858ed21d9c3dd87d1078610e4227850909b5138602883da89b7136c20484e0a5070dcc1305281872e0a0a93fc05107b149f625a81690a0149ee02083ef103549e67d89124a4ef05e40ba91cca4eb0594816426d8062012c7f68093115e01b41b080d704da073c353527385420322938c22f044549be2c98228a4db01341ec45c583d222ba2dec5bd08161712935c1e30abd3ffe34784f51ffd49a625a812683bb00b444d81dd05b1499e3488693083149961b186e2a4c715ac3fb5261801e00740e4525f84ba05bc845525d8486089a92dc3f100ba20d292cc3b90836106292bc7470e8a19447f848198762206292ac0631fcd1a2634486e2a4a7167c2e052518d1e0e0a927c00f07cd47e60ad84a123f2024a239c7690ece1eec23983c4a49b12a420c5015808e4052908c3b32421492e1bb8702a493183440687e590061f942a6861908f5491e38684ff06ee1bf2922c1b503a608920dbc1b7036a48e2239c04d0ebe1f04036806f07b60b8c2394497809a125424b5119a23242ea91cc1f12472151a921c04d006a1d7c3e8806d033610e2920c171035d48fe20985bea47b12bc26c523b9f3e48e63e4878aa46f104c26c523580be3fe2919c52321ed45fe019917ea19b119c86646d987ee1b6491890b9028a3a9a3a6c74d087148c609f8d14a3c343cc3ae46d98db22fca882c7930ece164c11a8779011a124c00191e10251047e3c987670b2608d43bc808d023e000c11446d99d321b648824de782d242ea36ccea51bce0ff41fb86d91bd1489683f921d8cce161236cc0310ace2b2471f8acd2462362436c87d1244a1d9c643808d02ca08d485d8ead082643f236cc43900621b640468235243a3ac43d2c3a321c11b662848d89159a2b24018804d0ed21e943b08c8700da059436c5231827642e4753510597e6441474c522f82e2026a882c3fd1c7e3a946f39104a45b05c40d6522b8d8e14a4914c4dd244f104c2dd52238c6e16a2882d10524451e9602687650ed23ecc3df87611fda024c1ec806d00de091c12480db09d60b8c3d251059bd23a940268031159e2b2c68a814b1d4e441404687670fa210e42848b2b244d441611a9104a44f02646435225809a1f3c3e98fb30f7e1d847f6809307b2091c12480db0d4d488e6c481331a2948862d185a108c2487e22d863ca20b4414756521d8be63abc90dd1a31d5948661d18286a42b10a490a8438a42f1dd43eb52158f9e3ecc84b52138a3210e2908d0bf0b1e10123a6c4370fad0aee3a682baa41f1bbc2825203a4060f6a906c6c709ad45b63d6812a9bcf10a46f34e3d884600c48b68e3c9d3b1f0c3e94e3d809a1d7c3e083db0ae210026f3c423084a109c6f38ea31c7a321474e920b82e241a2904d06904b2201c903c39d040a09f2902c0370119480e2b68fce9167042445952018a461372848c3bb212147fe1768110a3fb12d40c451fb8b3e177a8fcc7750f99416682c83c4a03f05ec80f51f7814e0b628fac1e9050147ce216915aa3e310dc03751ef901647b60be809aa0ff45ac2df44058f86101224cc035078641fc03644978932125c01a83d900da03648f6507f889e41fa8f6c3c3078a0f641ed84550a6a3f1a8f5c5930ef1415e1f99056a3d3167c37785daa3cf164c1188224a3cb09048f1c5930449478617f8228a3bf04a48c58124903701741f3881b07c93f4e21a8fd2a3bb0b7433851db84963ef28ecc2d304c11a6e26e84d90cae1a4431e43718d360dc437e511986de04a201dc03b2231475e221846ca3ab013401990bf21fe45fa8e9c3ef1079473602b880b03fe47328e8c14f2175473e16c91cd821242b28e5c0eb091d085e1018216a39312848e3c4310eed46ce02b91b323754716054802d03720b640bc82550141202e04d880b1fcd470e17682aca383))) (q (q (ReplayFast.packedGroup 6 0x2aac148828f27494eae01e8de7020a4c6c0b3816320e206229d2c74f0ee63f4a98cc04327492cee071848526312b1e22780d1054a2b224efc9df028a04ec0a58ac716764a2422793aa96771eec3e9938b1466296c5408de716752b1e4ef8145029a04ec0a58a7d1456295c56389e5820a00f405482a50191277e09d814b00720ec4148828f13ca1d2c3ae87b70f9e4a2426392a71456295c4ef80a9008612624f2c04b13c94eae52d8a3315024ea601e81051fb5229645285daa68f00fc9a353a78952149426c5125815204a485d836f007a04149879124a61b010c98653a5854a433c8409290a4e30a34147824124e120264049288a747013495753a188464bba9cfc4af09bd4e76185816702454e6e2cf85dca0e300f48385337820a42f27eac051085e4cdc7ea4fbf807e3efa9ccc5650b0d4e5e17d81969f9301041f98fc8a72b4c3c16c5393807a12329c8c5ad0eed2cae0258b2aa71f035c353538d818200b29c5c4250a1610e29c4c44f0ea14ae621292b8a107433c8415387809646428f8c23b102d41ce1de90729fc307bc8f88fe0a70b012424c53838ca619f29c0c7270eb94dfe11f91f4a6fb0ecc24a842b0eed434e25c908b21a64da29bdc3ed0db142c636c90b0a6f301147a94de7896a379a9bbc41d222d4dd602083ef07994dce3db87bd1f6610dc04a827100dd4dc62149212a6df10cc049536d889e4a228f8d1f10f794dae24a91c6a5bb015c85447e1833e4b1223fc0d925ba1f8423f44d389a60f1c2355345a68a061c8ee53698152048a867c3bb00ce433a9b3c14b02922fd2380c7010d020dac1a746b38d161aca358c6490d1616c4358536581123d567aa8d64a6c713ac96f53618cb6031c8e1535f83a6173c3fb535d866e16dc358485f882a217c0cf8502a6b7190c2bb935985ca19c20c8c417010e0644131535781d6062a9a8c0d901f54d3e41b88230ce54d361b6825ea69319042bc8670a68b191c14d53438e720bd47e54c5d8112021c628813318b945a632392dca257194433e504f8d162102821c36d063141061b685dea0530c4c011801103913ede36584dc8dcb1a343724385a6860e12796c22f1a9b08cc71f485b8caa216a6a2c369075122663b28fb30ed61d4c7db487385de0ab242dc2ef0d051c9e217916886270224189885b1b6e052c3938ce290b70c4c09d8d4502723cb2189c08911320c4c0978727a68a2142189c08906261c9c9a688988e4f04e40a18d688627410444c84630cb6113c3938089010e0c4c0d881a709aa14942948d4d2052065c09c8873054a3ac2189c8990e4e105c20a840d0626410c26e904f10a2216c19582350b7e3ab2821c31320822264231844f03464d646a6431386820c4a6a6c089268a1d446cb4899a082196c3938089208635348178897072e22640a94d4d8112410c04381b1034e135429285292052065c6a6813310e637026a6c8731a9941063938415081a022400880210196137c32c902f2082410e821812f026633d2821cce3027e35a2820c40d082a137c26c80210022032c0448087034e14942948fab2052065c821813320823702821d0411a991c9e82193510e4e03bc044808718b235a40828bc70062012c895934584664d22821d3510e4e04e409d934f20864d3479684150e4e031c20684d9010e068429293451095410e09d813926a21c9c0638415081a4d5c26c84df20860a946f481a126b3216c08d884aa6af03bc70a810518364d560189353809644ae895808ca69f1c9c043934ea6a31c9c044812f02864d229a7c2a5190d4d361528de8a6930a946c4534584660a94643815b1d513cb61528ea69a8b04cc09d8d42913308bc42847278112351467182ed011204fc0a581491ad236dc6c48727034a14a442880891b8208d46de82a70da6065c43947278112105420684dd0cb21b4c3658dbd1b82065c11a8727113135169a281331a6a10a40978139027633d468a8d4326921dac3b287531f664d3468383971a8a024c0258baf012e08fc7964d45829e056c6a2852503594d361178241260a025c003811b04454d2609d8d430272345420b840d2692023411a8d4926971b4c2e05349811621429a3c20703894d160448087189604cc62c5343904e19ca961c3bb077a4b0a435c86d10d600b29a0c72b1f950d5617a873306a94cfe00d809aa67b11d427f533b8ca63fa299cc6f302e6140a99bd04b217d4cd617b82d8a66700fc14f820b03814cc60fe932f8aae403a368c6d10c794cb625884fea657018c016498f8866263a994c63d211e0efc926532782f202a48d6525d8b324972992c6b70c7922ce01f88b2a647017403f532180a242fa98fc25924a9013e0278155012547868f0806ca63b053c07781aa9d2b08cc74a531b815242ec25b8ff3263345dc23480caa413027490453178a96158c49a50a1801e428298ac01d075e0f9a989c42d25dd43fe02e83e69f9f01347e790ff217d4c461cb81b0a61f02b40b18124a61b0a940e0530b87360d4a984c1fb260f06e40e0530584820252981c207050d4c0612592aaa487108c92152ff881248fa97ec04107a14bee17680c70225480e01a87d10f9e1f4c3dc87bf0ec2480c1e252f9885e49fa97bc22f01194bd62c785970f4545a60288fb30f7e45a404a52f3838a070c0dd82a70c794bc601a83c2a51300e41e1527f8f7e) (ReplayFast.packedGroup 6 0x2a402182a501a11e4625c913e8c5700e497b40e9a5fe03a49e287910c5526e60a68ea48f231e4409d814b029a287c8998a4e8c5718ac0a2814d14f11e465688149027228dc8998a608e9f021c993904c8c574efc56840e98b7a4bfc369874f01d22c7409d814b14ae44cc51540e98b7a1b2497f80e90c5604ec0a5879114e2182c52547918d9244cc50e860b148d18ae31585bc8e9f1b4c50886c901d218ac0a28a750c162a6a315c6c90da62acc3058b6c870f059c867907881d311bc0748a0a856b0ffc1f342af82e2422a145c0170056070211cc29f038508ae054812a81d30a244db8239051608ac140828305e20a44144828f00720ec48458fe706d203a4024806105b21d3c15a89b884570954128828b04720a244db82af045600e42de87ad13760e1c143839d0f2a18ac3c843878b7a0a244db825104aa08140f482890f220e1c315880693770a3453c823311d11e56403910a851708e414489b7055e08ac01c85bd23f21b4c364828b03d20a0c1288255040a0e1c4dd8794870f0a244178387013526ee14489bb100d1e564e9879514f926e61448a951386201a3c8c28d04a209542af87ad11d2246448d856904662b6211cc5bd04720a244db818d055e4a84363879105020a0c84582051a891e4611f87911486286a4dbc2590b3e26ce79790a90bbe0a04141908b01d20ddc1788fa8870f017c1c382d884734bfc2de86d3267216f4145823905050e1e4d989c113863f3c4dc428b851a0a2c53642398b7a47e4144838704a209541028238870f09642cf8f2f21520a04141908b01d20bc41c38fa88f2b0c6c5448a090276010c52480a9158e407c9788b67151908e62de86c90da608e230dc66d01d60b6211cc28924ee26ec11c46138cd6487215ac795279226da157d3490ace09ac15782b50c26186c14685ab041216f414082550f5a235c91c8918937726ec4e185f313894d268708209268b16f41a381c2a67349dc0a2813f217628da950c143028a2b4293bc145025e29825c0c74b0eb92b9e20f86d31c81286e752814314f9285602b808703fe01dc9504a11963a051453e4a099512052c50d4909820242b2115c46f12122824484846f04564edc50a841f220e17bc5a64909845628449db92dd00ae0a34145809b1fce0dcc11f87910b7a1b1c13287ad12422424409891d14861c3c5964a438bde17cc5c04791851a0a3c01c8ae7046602343c8822294232774115c46f1416290c508822a9487284423792769423290c5084a67a6fa1f3a521ca4314cd34061e28b679a024e2a533c46f1415290e5218a669423290c2378a1125ba2d9c9d58b58a613037c0884a43842a47e42de422b829604ec146828f0072015c521809b1fce166411f822b0ea61dac0468145046629e40b28a4ea4ef00e45688a1125ba4f0c5b34a8f854a070a533c14b0276015c521809b028a2a3c0b28a670bde295a547ca8f0bde29f28fcc28d05160a1c536c343068e2422521c05701364b7414489c3148649dc5364b3b81ce2cea8c2c43323f145e60219178907b461441e447f8c8e11fa380d0310e0125d6324935c86730ce44ba52718846484a915c41f2455440e16e9344a1b7149c99c50c78e324d227ddc0652205029614880a49f5b08c47d6479d85161e723f0c3690fc12cd62b4935e8dcb00fc98444e1885e13821afc35f0dc928ce29492a893d705a486347b38ada1eca4efc737207d27562d290da8dff19b437f446f9f7611bc01c83b113be2cd420f86d313aa012c9d292531699275693889d493bf28cc7dd846f13be00e41d8934b220e2d3421a93b513d6092c02593c0a76b2774237534b883e2c749a58b5894673eec23789df00720ec4148828f0b7a1b4c4f5804b0e961d743db820903864bc495782a5017a28ca7ddc46f13ba3eea9d8c41f0b814eae2f78b1c9f77277c58e8fbb13be2d64237934b8b7a1b243028b6ca2930a34147859904513eee9d8846f166a277636985bc8e3b2564496871d12b526fe20f934a937b0e5c143446fa4e226fc23793bb13ba107c56489bd0072292c04484af046646649da4b0f807e3eea4eed271154927468a481c288df26fc56489bd13be00e41d88291051e29845598237011a1d943a58143009201440258a89161e27ac23783f116b2182458e446f8782023c9d5846e937f26fc9dd8ac9277a107c4de803907620a441478233011a1dac3b287530e962a04025858d13a24f1c4ee53c98b322a029e3c089095e4b324dfc9bf278b107c56493c5220e2d329e2c03927870a3414782330b3202343c88228a7830a44147874f0ee602529ddcac900720ec4148828f00a24eea4dfcac913be26fc01c8289046602343b58753150216645a69089277f050c54453bd93be00e41d88291051e27ac02593bb8e961d94119808ca7634ec49dbc41f042a00fc0e19107038a06e40dd85bd0d8e4eec00e93b6a7770fc42b293b9a29a16129dbd3b301014ed60468b4d0ed616643a98a81851a0a3c11982288313037c0c449bd82722b22237ca3308de04fc540446f9466277c23789bc966b277c9388ab294b712bc26e49bda4e22aaa237c3c1166a296c0a484af261e107c14489bd15921b4c1cb84dd09be0d3c1a9865b061611bc0ff8447010606847f953b3a07e162a938c03924e21e4497b53b193be2cd29d7c36704cd4eb61078082a74b)) (q (ReplayFast.packedGroup 6 0x1f4478992892716018c2278f5d27fe28cc37f8ead284a04e46de53f9a85627ac7ae93f1827636f299ec057138245ca8dbc603045e515c01c808d0ea21da43dd83c50c9e4cf20bfc04320b605f40bf81cb038a00748db533d811a1d9c3e885f70eca1efc2b38e1b16963dc495c8f650c164cf49fc842327ad4cf62548f711696182c7b993f90dde148c211933d27e1515e30193bea8ab1b2c2985453827204bc6f744a38936128a8e4cd39239233829fec0a727f9506e1b2834386861eb23dac7bf25de49b421e80d901f61dec3be87ff20261f6c2a687b528361162a26d44d1a7551462578dc6a877010ca1d88ae817302e4036544f9a7604cc6d74a438856290aa26c13f1c19512e8c68fe2a8930efc0dd802c819f0a4c0674801827e04bc69c817b19c1165e2cb849f0eed1fae42a86e280ab17ec2f4803907622064046875118e215142a085ad0eca1ddc3df843f093e13943f583d907ae200402a854ca88f052c68652f5884611ca2cac59525e9511617482d8a88710947c75441825e04cc67d528380c60f9c92a81e3250550fe00391e2a0fb02ac23446f58a4a12a483e46798aa6275429284a9090e120428186f50cf150f60b880a0a87707a40e254398bb21612a1bc89d036150d615180cca867418428354318c065022a17c66d0cd214120b7c3e7105e155c0b7816b285b085c7d88082a85705c482d467985b2072c33c85848f67013401a806f24da0f6c9d180d90f6550a6257930ea84f1cbc132542582ca3fcaa11c10527b950869b082ad0cb2136aa0fc08707764954417816f100e07740f186ff07d54f7602b89c1007e4f7403d83bb1d6620bc0fd8cd9100d270601f810b138150761b383a6a837163c9b55419888618e4064541786160b62a0ac5eb1e75504e11f91e2a82303d469a540fa2fe34d224bc3b10f7e125c3bb540d854a4c34a05c02725213f1e22a84511f8d47be02191ef27694fb6036806f01de07a495e51efa7da0452841c043210546de8f791b6a81317a473853298d6e1b0c99454078a3239a2a02c7b5100a4912a01c59326f9500634e8316a7ff0f941f5855307fd44e62ad83ea94c3013421180350fa21f3c3e98a610f721efc3b09138a7fb02a40c247b38f6a20143d94ff58dfe034406582ed1fe94fee0dd853ea7f32d1c7898f6b1ee6018c9d585530dde0fac2ed84870902072c84786770b0948062549200a7ef1bd435053f581a24fce01381c8817302e43a553f187b20f5c02a91378a6a44dc2a653ef9d3a4ae29f6c2a50786113c9da80d105ee4aea9f5c11100f54fa636d8740a7cf34d401d8f32a7cb496c9f1c5fd1e6d4f2e08493caa36f46fc0509349236d476616791d8a7c31bbc2918746a7bf1e4c8f153dd80fa43ec1fa53db815a00b29ecc293052e071a9ebd2131eb94f562fb8f70a7a745849e753d1807a040405380caa36b15248da53cf841607ec16c446588ca18f29e6c0df05b14f2e1519290a793040405380eca78f46348264187830e45a29e2c5fb0bd23a1a744c5fb0bfe3a229e1c5fb1cd94f062fb86091f254efe3048f6aa77b144c446436d86da09829ddc1b3038d4ed615280cca75705fc9d2c25d1fc5420e043904d015203440ba817921054cfe0bd933f02554d7e06f80ad1fe54d7612e817f0141072e0fe81caa69702b409553498aaa403a99cc0a925214c9e2578126845712d411552a1854a044234dc69b08314a0e417928324a949de0d981c48e9f12bc3a75239895e46ba6b5c143029233ca66cc08700ae00fc44d47818f02336409f814b1ad533663c08cd919c948760e1902f050d480e1498297039147e610291ef8546070a8aac04922aa4282449c143027e224a8f6c94f0ade25428e3c143029a38228b0c05f23d944fe334866d02e2141a885c2a5217d43c61dd83f910c942fe1cb8352a15b01844054fcf80c620bc0b5880a9d6719ac336806307d5371e0b281269acb359409c814d1b8d35966c8813b1d712b46104861303860a4c5684cf7828604fc6b28eb3203e345a677ccf7029a052c6774cf79bd6052467b4f7b9be205347134f2f888611a2717c13902922e926a2c165208e12bc7f98127003602c460483150f5a43c2604c25502de02825e5c49b092a2f2a5b6c5ef0be63e025b3c50b0a2e30d2568cad104a209543ca8b1d873a084c1434ad19fce422c140805f02de080251acb3708ae28d2563c10521592a6e211842518112a3612c82af24be167c2ef89b7050618d41d18382951338ec2888e2c942b142c28b8e2e9037388c0a58cf880ef01dc92a825504a220bc1dd8057010e00f448490ad113604248e6861b0c5f19ac1f54077a4aa095441792dd00ae0854108881b00ee0f9c1f2862f01d63ea240dc211042a495412a8251105e0eec96e8057010e226c40d861b07d619ac1d78a1494fb015c01e8a7987ea01fa53ac41f22c129c620f85bb0826135a536c42d24d929862118a57809a480a527c2591497167c83d4a4984662fda252c0a9094a42ea523c425148712843bb4a3781de07a40384a2b892a16648e34a1f809a42fa50ec42708463c7250dc05723dd284614c82950251282e07280df2521282602181c3039207a4013929101a203bc227807120da4bc24e9c5130a3a3dea4e2c09b02ea202a237c17b013503a623780e91415270e0b2933f1fe52706105807a9377) (q (ReplayFast.packedGroup 6 0x497c94b85df227a18d41c1547b8aa643bc94985db114a122c3198382a8f308fc40e54779ede309492d8f16a8eb161c2c586130aaa065c31382d8a8e7053c93454718bca179c7a848ab841200fc99141af846a205c45581af1ede17fc79b546f83d226f2a36c397260527c64f989f105b151ae8c9848707d551a65968eb0a8cf052475a4cdb99b635428f0c04b23c1519633485e0899b125426653b9868a04a295ec027002a0342892c75f0ee209b25abc509254d2d4e02588af08523fb404981cf06c2035c5a98b570d4d22ae11a88aa965b05240a68d5691572cb40d788ab224a49fc79e85e91ee936d609c8db4a4ff17fc9dc5125841226f43b692bd24fe17fc7528b1b162e052409c8d351b5602a42579125261e016c83c543da29a071a93fc209007e4c8c01c83b11e7a2d5c5a98f17011a10a42c980550eca31c43bb8f690a12124c93f52bda57a17fc752814d1e654af6758814d1ec102160828084a01f41e40b3904c915708d44554b2d835e461c65748ab91da06bc01c83c107ee50f480792bd165a03bc9a98c1913c6278445585e7182d4af610489bd1d4a052469a4387895e4c3c1c34b2d87820fdc104826b165a4af42a993b98bce3cea95ec20916631d4422792bc965b159c01c8c19165a2cc4721824d0ea23d5c2278553257b4ee495e500fa87a32ba1c3c043011212bc85d80a9070d22ae07f810704121db42a988ab2102464c807543d87820fdc10481af0bd217fca1e9463a29a070aa1ec5850aa63dd28c3c5ff19853efe02e8fbe96fb17a47b64b738cce19a43a34b6f91363ec25aecb59010506bea1e81ae96b301741fa4b4d846a390a126c43500961d943b48fb30ec2024c04a824d00d9150e5ac81b0835f1e945a68543230e08d40d7814b0072304c69d8e4300961da43a88761089e4fb415289b891571db445541af874600e46098f411c86012c29487650ed23ecc3b081ae96b3037c0d64b4d846a1e942a18b59007217ec135808d0ed21d843b28fb3085217a45a68c3916fa518a5acc23504d62d641d88039011a1d9440c87670fa24ce421484390ed21d847d985fb287e091c1248c1f0096024c036814f09ce035c82d8b6f16e61a9a5acc039011a1d9c3e887690ec21d947d984290bf60ec421c875110324ce425f8c2916b22d74a31c04b271f3fb4049806d048e09249c745438f4a00e42a187bd20d619e2a30cb99029a2e422a1c0390a8632f289dc6cb0e8920d62a98835252644ec100545f886a5176125881d903a0232a2dc1391b5551663c8812aa18310cc860543f885250ee046876b0eca1d4c7d9943aa87b0e8c981543ba87e0252a11c5e91845507e1fb8c072827161c2a484e0a6470fc499150e39f62438a9c8c5e917414ce62149390a5eb19640e15059807210a47f685b320b120d62a988350b124a4c033867b05b244ee12b86f10bc106be03680ef00de07a40d78285029e08fc94f4aaf829e06aa126c0d706c209343534aab80724bd2239c42b08e520262f48cc08f671ee44044679846a0232251c1e103b9127e5dc8457185905fe1529338813f027c7378235013e05fc683849f1cbe00e41e083b1029639a42518be50bf6206404687510bd239b43b287691ce21efc3b086791cd6109423985ad1caa291c03193ff1af21bfca1246799ce22ac455684e3110a19e472a84230f65128e04f817f1a0e127c5588aad1cbe4cf4a04449f827e376a0bfc09f1cbe00e41d8817f103202343b287670fa2127c735938b1cd216b48238a471af1127e01c809f1cbe0f040bf942317ca02343b587530eca20642a085450ea202d45578aab076205c46f38d790946127c2c991e30eee08fc2118fe31ca91ed692d940882ff027c01c8e5f1bb602343b487bb0a8639b43b587530bd239c40bf8e5500c6496c5f28fe7093e504a0bfc09f1cbe00e404687670fa24ae473585e91ce21da43dd85431cda2ac455692710bfe39a40bf8e72893f00e404687690ec250ea04fd13b1e7208eca0f849f22760f04a2c8b1b162e303c72188170ed23cdc3dd809f1a6a4f9c3da806327fe19e437f9425275704cc6d5467980c605c49d5867928791ed6607823b1c861da469a87610ea200e477f804d017a01b204fc23b181e390c3b58753102e3cdc3a8844f162e2c6c0c683c1010e010c04f83bb00c64ffc3da86ff005a06cca098fe68f6b018c9d58487287a46fc0e582a3020e4af204fc0b50476390c3b487610ea2113c40c85410a8a1d9440b803907623bfc200804d03da07ac03693ed013e1ed29c2c01b270919e612d8678813f0a9404f5459a2765052a1dc007036650eaa0fd13b1e72127c89d8b1716364cf4a0a53f980ae270401f917507763acc66c941ea3df496c79d449fa276127c79d85eb1e71127e89d80391c0e3ce49768769047620643a8844f0c0216b424f8c0f0f764fe469a91ef28af050c75251ef80860a948f780a701a14fe605a80f5021e22d224fd13b1e7a3ce411d8751103215042a288171e6e00e49768765162a2c641d8925b1dfe4fe479a937d08561ddc24f849d0eb61f6409f8458a7f344ec79c823b102e3cdc9fc942b828a3cca9fccb171636416c0bf817b1a6a04b46d551b780ae2c3a89dd457236e44ec2fb86031ee144ee301860b0b8e159c01c83c1168e2d2c7b9933d18424fe47b2842525ee1da43b3913b0f76) (ReplayFast.packedGroup 6 0x234a1182591126028402487650f7e0f0460383db0a9242da449ca05284608d401c808d0ece1f442ff92b913ce09641838613140e30740bd8892940f0e4c13f91b9073230d2502ca8f140a108c54d8bf102f604e45e14a05846a206401c808d0ece1f4495c80b50eca1efc3b587530a8a1d442f485670762484c2d68777087e11643ec87ff180e49141eb83db00a61f8a3adc0d502aa018c85494228c6b035402a8bd681ab159c1358039046a17a40468aab01aa18d43ad89c9827e34ba416c1c304fe0e648a6475b846a055401c85e904d6159c0468aab01aa18d4104875b04b2010c9ec8613060e00e404685ff0ed21eec3b083c107ee162c4169385014120b601c808d0ece1f4495c8f171e1e19ec8dc475b8072023413585670bd22aac78a463581aa00e411a808d04d6159c2f48aab00aa380a183c0612691035611a815507823acc03180d504120c1c9978fe30c6a154c9ff85e10b0a03ac1bb84fd1fca19ec245863b05b118d62f4863502863aba31ac209151e114e09f8d4a860f00e404680631d660eec3b487610ed61d4c3a8844f0bd2021c11f825104b209548f18007036604fc6a5804327da226c01682a323ed03560aa80631d6608d42b380550782082406a932f1fc60c142a993ff0bc21614075837709fa3f940c2848b0cf618ec8c643058bd2015470e40d5807202343b487610ed61d4c40c85410a8a1d442f4805504d608fc128825904aa2a5454c859323c6089c00381b505fe01bc95782e303e21e2406a8df1060a04e43ad8d7108a6114467e92391c4d035654c8a97152a09ac1c98a8f05b233f406a84530d4e0c1c3ad4403827e3472127c39904fd05561278c0f049e055465782350072012c72187690ec247d4037424f82aa00e41e08635049e08d404687650f7e0824142941f0bd208242ff8c250806308a127c0550c6a0554135803907822e3410482350bd202345d087670fa20a142ff92b917462e6c201824e8c6b159c1358039076218d4214804b105a08d440c93531c861d442ff8c7111020b8c3b2906b0b5a073c0f88fb30f9a1e3c04984bf0fea139c0ca851e831f10a43e787d31f661d8484b818f230118d60aa80550ace09ac01c83c1046a17a4046876715561f4431a8c651956082495c85ff194e32b4127c6ef07ee236c480893b039e093a31ac5e90412461c1428cc10807154c2f087330b09055e1cc828282ab00e411f84030c6a05545ca8c05085e014404a87710ece19e20aac23f0ace01541358caf009608d472187650ed23ecc3b08fbd253e38045858b0702aa055c35381b5113118d611f80391642100c11f80550ace09ac01c882d046a17a4046876b0ed22aac3a9876118ca281c50282090b26478c1138007036a04fc0368c4901e62a3c35383011909100e31a8c0f0c6a08fc2b38039195e012c11a93531c861dac3b287690ea63ecc3b08fed253e100c06b823f04d6478c113828f036a0d7447bcb190d4d18d631a88f7139200e411f8b129393015401c8b8d139627241048b2f0bd202345d0876704ae094c2a987d10b0a19ec95c82d928d62e6a597c23d21c20e645c848f7847e159c1358039046a17a440c808d0ed61da43a98761165e154c8f18007036a01b444082e303e21e243ff87f711ed2cbe2f4882d19812c4e11a943e905b00e42149059105a023231acb13181e082411f8055007208d465793531c8603bc3b28fb31fda10d479d8553166218d2589c23f00722c4c590c235287e2e5a589c209047e2c4c2a994630b092c4e2b3826b007208d42f4808d0eca1da47d987610bfe335c5a992aa8c6b504470341af840e00fc53c40558c6a06bc02a83c128e918d60d780550c6a41ba4e3c3a321a918d602a8215035e015c60492dd22ea094487d86350746271c88a81a1205929ce30f86290cd24fa24e3c03f0cce1e969ec8fb08c6b015410a81af137a015c87d8b2104a2302475881390f4a3ec431a8b328f4b0a6414a8cd914e6103c0b2812a8c6b015c60492dd1f6217a45c34055835e1e9412c948300aa06bc3d2825920d2497c04e8b2105060e7493f85fb165e2ccc3ca4055835e1e9412c80550412432a02ac1af0f4a08d412c82af24aa497c59086350b4e0e0c2f0866b227a0a245898b2f16ee271c21180549b6b013444047a5846a1e94523c3c107fe23b23d2c1af04d62c8411a8db50ace1e9401c83b1187e3d5c2c9808d15561d9479892e7105e3e440b28a471ba549fe1d1839d17062e144034db59b6a49fc9f3948387460a0a6dad27f041251f486581af16423ac46da8165211536b60a681391b5949fe93f94818bd251c62f28f36a7cf17a4a38527f84120f049f39481137a17a4752927f28b6520c335866707ee1622a41c1af1d4a095412889c30f2a053458f5481841206bc59089bd29023ac42f4814d13863d1a9f3c209035e095459092e71d6620bc0b289bd29020e8c9f38fcf0bd23a9409c8a58a7cf163c1d8867b0bd23a9488a852903420bf415193e70f6e05248e454819d6236d62f48db4a4ff19ec903c3f70b152c862ff927f035e520412c809d24be17e45918b21240e1e52a40c5ff24fe179c2fc8f4ea8ff20bc0b593f8a8eb46c49eed3dd07ea040c9fc527f8e0a06bc1e0820924fe096483492dd24be4954142816b073a0fdca3a547d872e09f2389c98b0e26262231ac259055e))))) (q (q (q (ReplayFast.packedGroup 6 0x3a9457281c5037216f497a861327b209ac56a8043038a06ec015802325fe1aa40e180e927b23a9401c8b31100a2aaa56ad081071a0a1a402c42907621edc3dd87b91f661f4c8928fed254e201456a4b3389821dda598c61314ea48ac22e844d229a162c2c283df0db12b96214804304124f64113803915ca2b8c5fc8ae1224a1ee455581c50d5203bc07f81b9255641e411f838d04fd29f63db87bd1f6610dc53e4b2196260a945904b2f80722a3c0f492949643282460f4b13854a2c2e10481c2955f08244de4a9980962a068c08429254e024c0778509155d29f694a937f1fd9205e025929508524dfc04a48058982087c3bb475b8c5a11a227fcfb31fd908f6025806f086e261411e811d04421f32182c75d080108f6025898500de04645c04227847a29f406a8055044e4b741828ea502862a02182c0d5060a089e53e822728ae089c11a80d5040e00fc9ec814309fd18d615193ba89ff00e404687670fa217fc95c87650f7e3ecc2f487511032205c11e8a7d07622b7c6458ebf1d763ac4a1f92a726724dc411f85090b5a124c75a81951d3d105e01e807f233a020a113c235047a089a0cac6ef09fe177c2408417081606522a2d3d905020a1c1b38ff9258908f62a28a7d00aa08f454b80d5060b4b7453e86350286035402a8b12847b035453e8055060a3a943ad8e07047a2a623adccaf060b2c84182814301aa08d402a925b0b8e159c01c808d10321d443b287671f661efc3e88c67254e380c2d6c4e1256a1e5c7de81d30fee20149b14305846a151406a821500aa00e4182808d103217a43b387d1257220242d68039011a1d943df8fb30ed61d4c3a885671ece1d6c78a83f100ba2c2c2c582fb07ca121c0884b21846a03542b38a7d00aa00e404688190ea217a43b587650ea63ecc3df8de9164216b43ad8c868c6b17a475745458c6a151453e945696170fc402e9196960f0dac2ef46358c6a151611a80d5007e085453e8039161602342f487670fa24f6495c854525ba46ec084861314363d9a2a2c0b5028600e404687670fa21d943df8fb3103215142f4875107622c8421184390b5a1ddc5838c8696433abc92d8e989617035402a8b0b16274b742f48e1c961703541828235103200e404687670fa21d943df8fb30a8a1d4492d80b500aa0ec463392a72672380c583c4bf0f2e4ad427392c695570f0c54dc44f225d2a5e6b58ea4905b094c41640cf8532033a53ec05501aa29f41038a8f23760e4c984902c950338342f28e1094fb08d453e928b01aa081c11a8a971502070c01c808d0ece1f4440b8a7d257217fc9b885e910b63d6c7b18f6f1eda0e649f04a9794fa08d41134a7d81aa08d453e8a81152e2a6601c808d0eca1efc7d9876b0ea61d4440c85670b261d6c51891ef1dfd2a5e06a803f040e08d440c81c5036600e404687650f7e3ecc3b587530ea201ac2ff85e90b5a159c3ad91e3047e093ca3b8f74952b1bbc1cc913a950332bc11a80d5040e00fc0e281b3007202343b587530bfe478c11f824f198529f606a803f040e07140d9823500aa00e4046876b0ea6478c11f8e0701aa081c12780550bfe387a523c66b0cce1622518c03928bd28be1cc8286940f01dc53e4a058732438247bc23f012d20b612b82d89003282c08a47f1827e050c5d5430180be0da418047c78786113c353478b9f7a173c270475b885e014427092b523b6013c8c894048d4f010c15293f48cc3051409f8bb08bab050c0a28bf48b2f04a4058863c8603184c18045419f96065c32984de893b010c9ec801d00be4212239d04d2472462c9cf4301838e08b61499444844f205c02a8e18836b018c0fc855b2071035606a8235148d065699484dc82ab02343b387d10eca3ecc2149353212e065495340f38d523fca06ac0d5181e03540aa875b046a20b4079813f04d6159c01c808d100208240da87690ec21eec11384731e69089e7f18d2d0142010c9c240f382aa1d6c11a80d51002159c104882d036a3f8c09f8751076200e404687650b1e171c1168777087e1da43dd87610ed61d4c40c85410a8a4524079936b0b2e089c51787c6844f2a3ca2b40f380723c0c0268a0501e601b20dac039011a20642a2875104d60ec412c813f036a3d24239882f1e1106d62c7823f011a1da43b0876b0ea61fc43b2826b2292478c1138007036a22bc03680f901e607c43c587db060234e4218936b0eee127422c430184b208fc1358a8f1d4a0c0441786a7045a198433185d4905b055406a875b046a2004845803902aa1d6c11a808d01aa20043b58753047e09644168ea511ee164c09c82271b660bfc115813f1a7d23de06a875b046a20b4752823f007202343b487610ed61d4c2b3826b0b1e23da416c23f041200e404687690ec21dac3a98a8f23c6001ca074801841200e404685671002281ca2b82090ace09ac547824f027e34e46a085e708e634fc6968553105a1612503c039011a1da43b0876b0ea609ac1d8823f140e3a942c988f79502478c1138007036a0c0403680f311ed281e12c8251011a1d9454783930386164c149813f1a7e28c48c691c8900308244009456940b1efc9898663140920062718a8f100128163df858f085a29b424b87e288e700e423948938f7e1d923adc0d50c6b015470340d5841203543ad86350846301a31ac15501aa1d6c31a82350072) (ReplayFast.packedGroup 6 0x1d443b487bb078a193c3b0876507624d4c025929505c638440db80b89c2328f451f92d48a83013c2a08b769b67052475b4daf9a3605346a94ccd976e052c6154541844e15046668d3d1ad705247524ccd844e33345fc8149176d3336214822700720ec40258cab02922b845718ccd078602f405d9181205634fe3af821b001933363dc91249957089c642c2331a35316605c80f7036d150611385411e712a0602587b70f7a1eec7d984370fa62a022a0c227184210a41cb822700720ae45a48b45224a08243dc827f078608fc05e92aa8573089c6a4423d817a0f0a027c23d009e31642a082b9190a32ac5a98e18995732144ee8cab28ae3832655c751089e10a4638850914e21b1c70c851d1edd32366dd813d1eb532169c48bf1840e4e4a15cc54118b2013c11e80e9016a089c1358f370572307a2a0c541009e316411e8c85191a32ac5f88ccd1a73471c7524ccd807202343b387d1180a3c349b88e0297e332ac646821525ca16f401c808d0eca3ecc3df8bf11dfe3ef4270823f0a9209fc9a1858497e330145f88e029957085401e9322991b08543098215007a041403d8049264600e404687510eca113c7d980cf1e0e435411f8fbd012a10a477f4c85809e4edc2a04bf1807202343b387d1254e147478b4bc38b7a16fc8838287050216849a18fa10b0929de0a68bf2913304e45e3477da07e4d0c0d84615857e09a22a0c04f18b208f405a85410c2a2264607877d113303a4113803904d602343b387d10572306c9b88bd6857300e40aa82b88c2b013c62c823d0c2a1df460747db85c6012c7f68093039e2f0a3bec03926a61d4472187650ed21d843dd83c5252a0b8c0f487bf044e1df41e083f728263bfa3bec64f1c861d947d9826b221a3cec2cf8a77047e06dc44c4615831a15040278c5901d208f405a822704d60ae43be842918e218545f883a308121f6c1414bf1a5fe1dfc0548bf096cf2d9c6138511185d1dfe3bf880f978e04f45f947db807202343b28fb3085208fc04b814f21762f1c09c8bf28eff2f2409c8bf48efb10a463892e50c2b309428b8c1a85731d4401c808d0ed21eec1e2864f0ec21d947d9842918e20ec49a99295179a3fb417182b90c2a03ec3bf877d101e1f6c22c8517097e18342e587768a833164027823d0a82321405a8c35191a359c7524c8d81d210a463887510a12113c53886c7085231c46468bd70a3a3092646c039179a05545424541847a013c62c8c8500720f0461a8c8d1d4a32ac3b287691f661eec1e1844f04121502655ce43178b04e45e245418c2615042c2858b07ee15442a983df1956333420a84132269333620f918f09be1aec8c44cab93c244345944c8d809e08f462c841f08521d44638844f0a124bfc26c4c85883e1b4c94e938909bd319601e93d101a20a6416c4c618b7a1b3c83f4c5b828a05346304c59809e316462d8cb9028a319a62cc23d009e316c6578039011a32e43b387d1271632ec6f3813b18b130d620f9239209a0dbc61a4c5b98b62774643814318cd316e915841f195e330c2f9910719812fc6092812902ce2fc261ac9dd17e30c543d685a30b751506915841f2262041c81f92270a812b7620984de8147109c666404f847a089c0518b771ed6089c01c808d0ea21d9c02787d115ba089c5f88f131e72301601c808d0ed21eec1e287670fa21d943df8fb30ea22cc49534bf187e2021470d404f842a089c22793931c363ce401c808d0ed21eec1e2864f0ece1f443b287bf1f6612f405a822708524a9c95c804f0a1214743f192b51e260854309803d07e201742c58587010220442a88557168e3d947b9810105b21bcc7fc8bf0946316645184bf18cee0f943a284812649028e11e8b771742010c1138039076209ac9a98e43009603bc3b287690ea21d843dd844f252a0f14171864f036e1d2c05180ca979b390c01c815525a92f0e06b836120392e861138c20847b08cc11e4b878aca16125c0c12f1b892dde1138cbe96b3089c7b5448d8962141a1d4ce25027635ba11ec23d091a0ea444f8eaa96a705147ad43a9844e0ea47568145276e3a9a590c34501a12b7679c842927ad1c7e1f883e4891b1c7c11e83c1091a2b745908dec96631e2c2d64b21840e2b96082803d01062d6403d4adda8da3862246c21507523a942148de9007a00e4082828100f608fc02480950ee21ee41e1844f09192b561138eac95571dc47d987b90f9e0f0c26392a68e3f08f438f8c8b113f081c547471f990e0ea610a8a8e847b08f41d4871f1d4a2fdc5558c8a8e3f0ea411e8ad5113e1c7a56cc1e9151d1c7e0c6812f028a2a3c6d78f4102fe4d7c38f489f95b204bc0a28aab179a30a4152889e95b3089c5558c3695ab0ea411e8227199e0a94097814518b6331444fc17f209a1b4c7fd8352875308f40c6822707822c4c752804304122b5456c85bd21c20a048fc81c506ce0ea40dc82690e721cbc883858b113e0fda56ccaab17f12b56104818d191a16f4870828123f20d9c1d486c7028a3222555c4290072063c21c8a7d832620160cd91e0847b089c01c83b116423a944028ebd17ee37b456f8adb19162b6456e8429224a1ee497f8a7d03d208f44c291d11b1929f60218aab038a06e456a480596423a9401c8209100a31845e88429050229f411f83c32556113c0779130900b321c5f982090086)) (q (ReplayFast.packedGroup 6 0x21c02b889b2376081c10885ef1436015c7e48f6284233fec89891490766138c95c87cf027e16645158a430bde021c02b889b1f92081c8dd8d5b19ce35449bb841d04224d840e15149840e00fc9ec913123660f548d8807707ea44ee7f28edea26317a47fd506f81524412813d377018e070a484c2071211286e50d82ed03853fee703808700ae3fec44d91b3203104268dd81090202021c02b889b077200fc8e25019827e34d27fdc0771d993c9e17f9450938b01dc579421180ae2d742988a2f04222712781c07725ba3b8244dc3b90082226a75ed16114360afc8e64ebb8bde381a484c25104aa24226d9cf2724f63bd26b5c0e3091d316e2f48b1a97f300fc9ec4bf19fca46c41fa925504a2095462d8bf09703015c12a80a106d20a125bbc1331b151e960a28b8080ef2fe43d28ac700ee0f045bb91b08f4b2fe48d883c127ba2fe46d983971ad6089c10a827d04a22d2c02b8c09237600fc3d24e2f8be63dca6d9c2271ad638bc51e4daf9b5e052c6d94e2f97f2270c1138d6b1b7a04e47564d6b97f246c41e08d6b00ee2ddc5634d8f82ca069a6b5cbf923620f047f293dc96df01d45b74ce5874614a40d84ccda04e04e40a68ce497f3089c837825104aa2fe48dd803f040e3334080810927b22d2c16c4ccd999a2fe41138d3f827e352267bc6e1129933365fc8c84921324248e74c69825e04fc6744c5b9fca081c01f93d9199a46ea5f8c20718b63f9401f91bb04a22fc25fcc207007e0f048378c5b237646c47f293d904aa09441e083f518d22fe2666c3f518d33acc41780df07260b6262dc03f27b246ec12a8251140e2424084861305b12fe61e08bf187ea3acc41780df0a892d66254841f0a462d625e6c14519ed2dde10a83f496bb1b4c52d4b598d8e1372368c4f709151afe35f86d093a714644e9451b8a363cfa597c13f15c7051469b4ae18c52406254cc2a506911fc63f88ffb174d2a5662d8c690286322251fc45d0156032a4fac41f09b123de7178bbf02662eaa441c7710ee61ee43b08541a1ae0f1215ccc1102962eb20dbc3af13a106562a08b77057206dc0278227110628f402781b716ee15041138a3111ee00fc10393d9007202343b487bb078a1d9c3e887650f7e3ecc70d8f711e7210a4953860525722d2c2b485091ee63d9427084a920b6065478948f7807202343b487bb078a159c1e0803f040e15d42b488db11be0fd41f089c1217a040c9ec85670aea15a42b988df11c219ac42d8feb038e0e8c1d7882d0509220e01c808d0ece1f44113888311ee3ce421493d71c3523de2b381050782081c5ae93369107089c01c808d0ea2113c5f88882832b053c47b8194910700e4597880108522a52400d4531b1e050c6b7454196ee0ae40db804f044e00e404687690ec21eec1e28541199a013c0db82b916ee150411380b5007202343b487bb078a220c0a1814d16b230ac5b18b6125a9150601c8227011a1da43dd83c5110620040a48540910702343b48761147e2fe2400c039044e02343b487bb078a02d4400888313e92a5691c904d23164a124fac08d0ed21d8451f8f029107089c09c8039011a1da43dd83c50ec21d943df85750ad24a5427089f713ea2f3c1c38c0a90032b845718bf9179a3a9215cc1b7009e2ddc15c8801040e2a3c1138ebb19f6220c0a28d529107089c01c8cfb1a7a02344418a94900351b415ccb771532200415c4a99836e2a645bb4ccd947e333254cc227007202343b487670fa21d843b28fb3072e308454c8f388a8315045db4d1ba3fa04a251ecd4902963d720dbc1b7147a0ae254ac227254e17bc95c86050a1235746ac8a951abd32ae96b8cfb0286346a642c2271c3528f651e822728da384251ec1b7009e2ddc51e82b89503070c35493b8947f012c86b4a3d974228f451f8d6b195528fe1138c850072052451f8a8107462aae3028eb0947f0ec469f83c2947b3af41cb818d044e00e41d8842915020f0c69f8a3d147e44c46a98aab098e4a9c96d87d30fb61d8494a4d3f809634fa898c039072e2a041e1844f1466089c3028d5ea25f0b040895125840a07e416c50d582ce0c2c9934def846637ba853d0a70286053471250a79bde051475b4f0397ba050c5fc4b2f9d4a050c707480190020a94021822700723c0c597875f0f720f0c22793f49e072f740a28c2a90030a9411380390f8e2a3c3de81e9040a10dc94a8bdd025e2f3c826880102fd2d668538ea4836f06dc7814a098d5212620dbc89f054a089c5048c20809f2d640db804f1a8e052c7ad4ebf9d7e17cc7584b59809e06dc5ac8d470292277475550858292322a5acc1b716b1416636385bc836f06dc0278fe4a05b108c21c501d83ba078416c4a718d8e14a45384ffb8fe205245e84d3f817a02ec8c08d3f25553f96104921d0b793d2613f861585821852783c1c30d524bfc9dc4a6184663ac224bc4230872108c01c87d10f9e1f4c3dc876114c20f141e184970c9e11442ca4f03844e38420dbc04f036e0ae275dc22718b106de0db8b77044e3aec79c8227180a22ac7894ebd844e3ce275dc215044e26f4708c2331d5906de02781b70573089c15c8c59827e386a2a0ca3d1a7a28fc5e641b7809e15045bb822700720ec4135808d0ea21d943b487610f760f1432781b7182a34f49a9804b18b24a520dbc18d044e09ac6108039011a) (q (ReplayFast.packedGroup 6 0x2cde1038bf895072cdc54150b7883a0fb41e550b5883e466259bcb37025e297259bcdb3028a2cda81cc25927353e8e14b8299077643b2781c4b5267d226e02b889a9d6f15ec1f54def822a03226d9c4af142134ee20f907f0d9a16f269cc2090b7a070c2c586cd10e503562f480d499e7018c75981f9040a33ca187c0a9061e04a2679d1b90135339e031846e81ab51c406a8b1328ad30463a487450cf61bcc16c4c03889e26ea5e2cbc524b12fde1f69026917322e40594bc5891618cc91140d58bd203525c0d10909bd157e29d855e81ab0354a384b6f891603ac41740d580ee303c06a8d34917318cc2d440d580763bfc06a83ed01ea01dc45c4a6d962e18f2287cf470a1e3d2a4c3c5fb183d03562f48ecd00ee03523eec5ef1c6100ee03b84a517ae129401d83d500ee1f744c38a6d0bde17a456c8e3094db129401d83d500ee29b456c8e0e94db179470649878fba129401d80b5130e22045898235008a2f146f74987894a381a3eec4a50fba2dbc2f78e18910300c4026842d0766220404687650ed21d9c3df87610fa24e84536806d0872172406c82e30eee03ec22084e510171dec809847a8fbb129401d83d50b8e01dc6f9803100861f7470683f91672152c50f89870f8208cc3dc87c71d491f7601d87dd162634e23eec4a51be6089c707803b07aa171c03b8ce6894b1f74252803b07aa01dc4058b810bd217bc56c8c36970301dc85c8b80978b10741e9845f08ce43f410493d918252e0658985d49017129440547dd96de1f7425280771b6601dc3ee84a5028a30425b7c03b0412010c1ea85c700ee07140dd8bc48fbb01dc5b787dd094a2e0401d84a500ee300c6798bf70da60a941a983990bde17cc61d4bf78bde2fda679c31b0bde2922618c7b90f8d2e062168b8118e2147428985ef180630ec5ac8c3096df01dc2e383d5007612943ee8b6f19cf107c02182090b7e16840e28bc58372159485b4b6f80ee2dba3eec4a5007601dc3ee8bfc96733e8c54bc3af03891f7603b8227182a27747528c35178912960a2803b094a01141ea807704d61f7420e90b907a60f3c59b8b3908be050c63086d88fbb1f740a28a970bd23d72609c61322d52a5e25290b9007512963ee84a5152e2cbe2f78edc952f00ec58987dd094a2a5c0a28b2f02863a42597c03b00ee107c1ea85c704d6010c10485bf02862cba5e1c12f1b312a5e2f48ede8fbb129401d80770fba0f540a18ea516262a5c56cc41d26f12a5e7698a1f0f8a10dc3ec487f88be119c83f47dd894a00eca2b87dd10fe05147a1487f806219e43b287bf143e2c4c79b47dd80621f7433c90b91da91f763b487610fb300c41528043009a100403681e901de21fc98644a5894a00ec29ac04d0a6a1ef421b8ad9115d14d601a87c6894f17cc7c244a5894e166401d842d076601dc29a814501aa2a5c92182330ef23adc24985bd094a3d5229acd39094f00eca2b85ef097a166401a80b5085a0ecc03b80d524861ee43bc92f1078a04bc327843f08b21f643ee87f90a8e185c29a84a727de4e82597c1c50db216847814aeb84122f0a54bc035011a1d9c921445385da508215cd02f04fd00ee575807719ce00ec2298bfd044e305415c905900ee304c2f68c1888a701dc60984530bca3052229c07717e100ee6738aeb00ee34ec06a944d08a6287c3e087b9007616f43698a9680772cbc679803b1c1134ee0268ce715d601dc81c9131216a34ec50f87c5086e503a898c3d5202a37ca81ccaeb20722b8e5718cf2a073339c5759039216b475479b503982963822673caeb19ce202a813c0471ff7106c1e74f0383724e62673cce7006201345758f031fca34f411a808d0ed21d84a074f03827e339e5758e0698b700c403690b524092bae5758c5b19cd3af62f78bb49d7717bc60f4db3828a17bc6144ce780ee03542f78ce719f304fc6a34ce78bde38c467c814b0be6388c82c8e3498b72bac03b80d518b604fc7f28d4898b733d403b80d51c3617cc0a585bd1c2a1b1c70f4b5d8fa21f4c3dc876125e202f49d14aeb96ba2baa601c5e90bde30da5f8c3d514352e062f78c0296df17a46104b5d827e17bc6a3813f1fca17a46a44aeb95d617a470d4aeb8bde0f5403b8fe51bf2286e1fe91529213107c5ae480b80ee303a229ce0f027e34f216bc04d085a4842084c2e503e101de96e810916a201dc16b8109040e46ec96e8453204e3dc2229c80b02124b742298e1c80ef042403b92dd160246cc08492dd00ee202c16b8bf11df5202e084807725ba286c580880a85af0b5c02b8fc91212042496e89c4948717ec71949c58bf63db2484c10925ba3cea16bcf03021304244e289091696081c16b8057266e042431686290c3e0b449bb916708da1aa41cb86d3284a28ae18c834e85af46ec103890902120b1416b8111204e2d2c4e2cc5b021124264e281098212242450dd1bb02064fe402b933713823024103803f23624b7404383b91f922dbc81c825103721574a3e92a49213042403b8af1101746ec08180571382202a084d1b11212015c1f78fc902123fec503c5ef1e2124260848ffb0bd224242f78207140e00fc9ec807717e236ca484d1b100ee0fc489d8aeb2365042602b91491f92042475d8e18842345ac4df4109810e015c8a4889b040e46ec1088ebd0202042448480a117020612108cffb2292) (ReplayFast.packedGroup 6 0x8fc0c984371c7e37a4200826d03d2432c758456d8ec215b413a8400a517013421183d908ea4e842a487730fa63ef43cb8439047e053c2e7850909d63abc754870d0bb94a1623a84230eca1d9c7d987d116aa1e5c21c8eaf029e14242758ea90e1a1c9a2b6c761080200c43e193a100d62b34564856d0ece15c46ef456d97e61f0c9d087bb011e0f5471f80310802390c11a8ead0ada3a3c858c41d216115b61e2856d009d49fe02083ef00ba020268bc145027e345a93dc2331c893afe20f8ebe894b0634252430783fa0c1a929c6032781491630193c49d13180c7445235831a4ef250ac51914293f3e7598fcea3e70ecc8f951198152446290ec04727b1484644d927a8deb05cc37a520d80b24f228fec6531e5d431e17290c6964b02fc5924ddf885e377a8d6c089235943a69ec92f2943f08c487444058b32101450f45418ec21eec2a051f78d2e10628fac0a9223226ba362c041041e0f440e193610d8940060b2882e9fb712bc0228463209a40040d08fda8b5b3ecc3df85aca3df014437780d38bbe176c11f854901a5437637790dd21ed478602587c5086e1dd403782712559475e04e925f0f29391611a822f1c8945ce6f38d849117015c4459172a3ab1d943b487bf0f7613842b483c4a3a30fbc02e820f0d8a43ae87592fca39f01745874a5383761564529426d88521814136483587da20d28e2c227013d46c6854809d24691d36211874ca333229412f51718bb62294857515f8c6e188c236512f806208d49a940ad846a5172032c065015a0f940758ff2a20b4a4c88450df835206b41798112a1b3379c75450c5a0964ad284fc7bf25694266009801b00fd26861b992b28c4f1d6c31393ce8e3b08d476f47098e3a1c3c38b87091341115e7258e6908ae341a31dc2cb0c76122a82ac04b00de3efe3ed91808f47175c0f1855e861f12e418745378a6e1e8a57acaf5273d3afe3639170817300cc05c4b8384b2432a5bdc23b048250ea5b8c44307c91bf657e86fc96d312d404492cc96b7488492c4b558ee21f043c5424d8eca3ecc86f824c968f05ec2814b219fd21d0a581c52721892c0684c8a1295fb107c9064af980ae028229ec1df0a7a158257ac0a9164248e2574c46327252b6e01e9337040e4362569c077009d294632991d6935f11ac05493cb0eb6189c01f89af018e040416c93cf260d26be23580a90f3645dc0bf8469088a4b3a3adc61f0eb5189e31d862708d1268e09d8a50933f04e40a48c40933b267c4d1899d0e2e26ba4d1c7150e52268a4cfc7250e461c3c4cf4a7180860a940e440e181be038404d4a6f94de3d842858f3c94df14342888f3294d33da479a85171eb1294e2d0853e948b0b4c8974a39a7be1dc251bc60b1d6128d68838eae94433ac43028ebe942f12a482a4a138772106c9264a039fce0dcc04d481b9036051409f8d5093e300fc84f808093db011c0e24763807e071417593cf0ec64f6a4f3c41f100b1b1c929444b806210a40c78805254d039e22580e701652766025936e91b3236413988d4812f102c204836b06ca1a82017ca83017e015401780968f330fbc7df4097817e17a42fd8b0113f22dea017ca83017e015401780bf0bfe17ec58189f9170500be54180bf00aa00bc50189f90bf6285a017ca83017e01544f38097005e1f444fc8a531b6628d457a938b15f100be05f87670cf200bc4f84097817e2a0c02a89e70852047c3b887d1254e14243cc8093012e04e4025823f0276271c4f6897713b11e6631d82cb029e056c3cc86ef21f214142a990608f3327e457c40058852047c3b88593046a19e40018001000a024c08d811d0f3249ba4fcc04713e308249ec49e793ce1f4405f829913e227e44ffc767085219e4002910493f302fc2fd8a6893e310a405f811f8ece19e4002811e93cf2a0c05f80550bf62bf44f38b5b27162dc451a813b14d1279e541829305324ac44bb8a3902922b6a4e6c2611fcd26d603183e692e71e6411440bfa29202fc57842958c4e18ec149829908d20342144c0031f99033e2148fec817f279c01c8a37017e052c0678295011a2a0c0c68289052e0a4c59b81c9008627344da92d513fd0a5614b82930392010c1198a20819f2d1c4f380bf029628dc5418297052607245468043144229141198039084e0ec4046875118e21d9425f915e817f279c1498b0b168e279c51b80bf15b62b4c20f91070bde2ba205fca71168e279c1198a3713e200e45418627057a0a5c04687690ec202fc5ad85ef16d2274454681e9252a284a05fca371b6602fc09c8a68817f00e404685ef0ed236cc20f87610ea2113c31382bd052e0a5414989d1220e033c0f48a4514de01c418180bf12e527c616482c7057a0b2c4f889ed083e17bc88389f894e32cdc4f34a37a3622a0a51ac4b5052a0a648cc49e7a38a279c556860b168e2a0c1178e430ea21da42278761019e28d45388b54819f010c8e78a37019d473e14b82930086071a8e6c22f14614726043829705320eec99551c5807e480a8ddc59f083e49328d9c077013d46c614a8293072e0d2246fc56f0af2237a8cec41d07da0f3a8ccc1690255226e043889aa317167c4df5189883a16ea8c3c04b260945260239202a27709cc475432992162444194892a82ab00c40aa513184961664119881ca1db08cc5184bf9883e441a115c14f0455)))) (q (q (ReplayFast.packedGroup 6 0x1a44fa86d5117e18cc33a8639120304241f0c1391b71042627584ed128501a6176936109b619644b89237229a0a4c20a8131267e14fc03483e10aa208644b5890111b624bc49b82710211206e71f908b1d52321c6c4815b04822302385c2ed002a0e94116861f055a18840cf9369159e04e452f42618fc20054310936105da0d9c4d883a5045a06940cf861f055a4da413089a3246e176a251c09b04bd0fee1b381e1045907fe5378a688303019c89c410d862600b200ac0150c420bb41498905021a0604156870b158a206c30f838d224a298a0c0c10d0c424da491c819f030104364828313021a005456a81a5071a2b5c06280c1020a0fec0ff8adf027229aa0ffc2ed045a07fc251828095af114c4614ac585da114c0d2811094c71aa409149a394c6268c56b4a63829a04e453149058412241253dcac5029a2bda4b8c407081e1362482c2ed0526184c5a185850caa27448a681b91ff1230e9bf8ccd02962dda0c0c2ed0222188417682930182241453d818104590436189810c917f22fc19588c28ceb23cc19589168c5323e4195891c8213073c08482e50c8a19d22c4c03b17a90e3e1818992815b10d42c780ac843b245c10e88f283034da40cf90ad03010cfe2058adc827b04f448f832b11f504f619f832d11d104361c7861f0caa0aac14982ed0b12043400a881b071a449409e9099022504f69b08621002a0e3c30f8655055604342c4881b033e0e34116936f0f3e048c027813c821b005431082ed0b12114c0d2810d00ee081c84c81811fe62b521c7c2ed071e0ab41d1914d034a067c1c680c5002a18849b0862912e24bfc4fa49718b120ab49b48ae1037207e40e2462985da0e3c15683a3229a1624310819f26d20e3406280150c5225c413d8d6d15c308b45af813b14d525c61c783a305da0ab48a68589071a00546f6909f0cd608b44b88ae10822177a6f6c2930cd237b284fc5890bc22b861498ae11bdb44941404ae1970a2dfc2f98b228c530bb41c782ad074606941c680c526c20a4c26d86d50c522b846c6d1251adb06e40e2438f85da0e3c08a45898412162239ec94d128213c4464438f85da0ab41c78621247200549b08ad505da1cf410385898b122d0e4d882808e7b065c9a1873d09b52b5656a8d8d028635b256ac139025e37b2545cd9d02723a4a46fc6670cd21cfa1c7c38f0c424b14176890505590e3e176838f040e04521c7c015071e291c5a1438f85da0a4c1c782ad082e460a09ecd9d1dce04f474940158ace216c00a418186d20602350c44d0d4218f23f0c66906d608b2385c2ed055a187c14987e1033e3fe40dc8ad4802b1c2c00a82808e171c2c00a89b111bd1c2e00a870b12de26c61b3866b03c608b2385c621123a1c2c47c418193620602482c369071a22469b48f548e1708744824015840e460c00a82ed05260e347d491ec802b18849b082ed0526005410381f9112206941c6819f07463ea484f8ae1285e0e0c545861f0ae6159c1ff870b26ee1b52448c015040e460a2a2c5731121005699c8545002a010c56a4545838a06e499c9385258a0b442a2538585263fe4335896ea6ff0524666536383724d1a385c957123a25244ac832d0e163ac299cc96f071a19ac11681e30501346e01181c4935704141ff47078e0e3ac24d4ca8b135615bc4d44a8b8ad224d24d8cd1b024525c60ef8a8a912322442ba88ac92df237c4b8896f13612a2e0f2933e92d3132c264893c92cf17a47bf46dd8dba259c2b889a892cf259c36ec5690aea25a2310c2ed06ca0c54310829326720e9431491250dba274253dca7b15ae050c5454a7b828a053453d5339833e4d8c1b293392176401299cc40f26714dc699f840f217636da9b7c06104a20282136cc871d3209b45f9536b818203149b0933f10d6219c2638ea6a6c70bb41b282ad0c420c529afc93f098e252a9a4d3491ca617a472453498c0617ac76b52df903e20a480987f525be2324263851ea0670b948194ad585da4d1c08646dd83721b72522cad51d1d07fe176829305b207fc52281d903aa4cfe062938c9f7f1da43b087651f6600c47df418f8062063a8c2c59923094ce620484b8a66b4ff441e532fa0b214c28b7c03922de4642995c5c925dd4ca64529250a0a300d48288e4281a7014421780d281c3015c04e807d00fe280c0709334a64b3a3c1f98bf2a62701041f983d0a60f01543018e3e810b37a45f98d15010a38fa979c4290f6e1eec7d987bf0fa64b763cb92b509d610e23edcfb30ec21f6c4574aab884647bc55552d7846a38f2041c3f501054b5632185730ce10d8e2e8870f06c619c442a86e6a59f1a5c37d426783ae099a3aac28f05221d527eec0871fb94b1e0ca841f0f654ac637983730a0548de20592368c6316fc8b586c10b790fee1dd83b907f512ee31b86310975188e31b862308d125be2b8896e92db15bc2b9896ca01715f480552af8b8e3e8225cd005062a02a425c91ac9fc300d47f052a5a23246b2949c04523394a2e026874c9427423c5095285a5f247862098726a01b195c8064fef888e111409446b18e420c8c1c08fef0d61477694d8840a13f0a4c17582d8a07b191c81e91dc93230e0441391dc866f0c7c19b832f132115b695c9217232109b61368765250a427a136c03108462b345648e430ada1dcc3e9928b1f7a1e5c21c87c523c2) (ReplayFast.packedGroup 6 0x69403482b111d9045603488ed002a0d1c45f811500d204340628015068e24c449c828d033e0ac611a810d018a0054712813f054a354a146c34106360a342db82b126d249a46a98f79027e38947a18397073614441178e7c85630a94116428d92a22464465871b0c821a2c158929b0d6508b66a981331b89045603486550cce0054176829310b6065c1cd838b022204541168203082d0426335861312de2d7a03ac09f1ca101a600a82ed00d2005416a8389033e06941468341068e01e403a86a91ada048c3f0810904590b5600a82ed25410a3600a82ed07364a820f0c2a50029077625784ab016504361768015021a0694950410d802a0d1c26d92fb007e043408dc1fb1ad9043600a834706820a4c3f0810d033e0e247d8839b264e0426a178108821b00541a381dd09b5031614982ed002a0d1c1a080c50fc2043408d92a083bb0bb4063811083b300fc850807e82374a740d2819f07123ec41cd812702a60422086c0c50fc200541a3929d0682460c0d2819f07120e6c0938153045a0426333866d021229945bc811b021907565e18df6839b04ec0998d568237073408d891f0e36245a0e6c8c90e36233a086c91d02362332062c10d018a35b20a9c81b244e140a062c2ed018a00fc089410d83f600541768069854a044a00ac01505da01a416683a5034a067c0a981cd021a07ec089410da6c2136c0ea81d9018a030445f810d004a4dc409c936a839b01a40a981d503b20bb400a82cd074e18849b0902f0e5e07ec0fe81bf01820b341d2819f26d206940ee815d877243c20a9c2ed002a01a416683a5033e06941d3862126c20a4c0a9902f0e5e06e406280c126d2057471f81cd051a04240f092c300ce0772146c1391af9073671f881b274e1b5409c883a82bb0b341d2819f26d206e41d387390e5e1c140d2818d05aa05740e681dd23260784833936907c23aa20f0c4e31ad604220eec86b005a217c43d8415109613b433a41cd90ae09c4427415d859a0b540f0819103ba4b0c4338875109e21a408492df067d054e176801500d20b341d2819f034a18849b084db02ba19541aa82ad26d207340a98309117e0a32184c1b9059a0b540f081910c710a36146832d1b16046c460827111790a3646b827111fd054e176801500d20b341d281b9034a4d8426d82d50c4238fc0a9832d0c720fec0f285e1117e248447f85d11cf50736176801500d20b341d28621033e06949b084db123e07349af828c839b0bb4034815d0caa0ab40dc81cd11c50a3641d811b119d073606080c500d20b5443c8877005a09c41fd890682bb0bb400a8069059a0e940d2936109b618843d5815d123e188448e862111ae0bb400a8069059a0e940d28621122e00541768069059a0e9c1d2818d0996192c382833f103e208441487ff0f961fd42908e6905da005403482cd074e1c140e686210af2180c13885f70d5e23fc30b89b10a9a246a0aec7ab05da005403482cd074a0e9c382819f02ba132c325832d0d161acc41b883110461e9c158828d002a0bb403482cd074a067c46642b186ba0c22146c33f12f20ac4420811b11790576176801500d20b341d281a512960bb400a8069059a0e940cf88cf0f560a341ae88e30c4200541768069059a0e940cf81a526c2136c0ae936911890576310801505da01a416683a5033e06949b084db031a0e9c0e682ad0c7e2b5c26387050246006c04d895312ae15dc9ad865f0fe60b9440f87a102ba1cf241dcd7b26d21c1a3d5d361127e0bb400a8069059a0e940d2936109b624f4176801500d20b341d38705074a067c3109361099221544b1899706ba046c196868b1082362c3d5936910760ab431f86b290ab1324176801500d20b341d38705074a067c31093610c82215417288d10aee24049a786b292034d844ca48d18e0a1324320935910421f2c48a86b3865a1aca42ac96112ca0d7408d832d0d16477435947f38cde1c2e3f9851e8c4b1744932435f883a4322130c71104c10cfe172897884c319bc42a835e80d31c2c1b4862105da01a40d2826126d20442130d361002a1f841308069034a0eac39d8f55067e177c9d888d080d31c2c1b482610fc20054310936100d20eac31293691eaa136c91b86c70bbe234640088d1027224042f581431ac524060a18d7091a338fc2f58d91025e37c220ac40d082a1362463d2351c291a860dd863c8c730aac06080c505264cfca24840f08224b0c350462580d247fa229c6031d4901a638583690fc218849b082ed00d20ab481784530c4a22fc56b92690c72042475481491a9d22fe4b4935e8e7b31340a48c888e0f38fc0a48d088dab053471f40698c4200543f082610e160b441b4839100d245349b493610e7a217c28292c310361c1c36a88bf118a499c81248c5923e4d7c08d8db6917f132445f832d123a1c6c7b048bf89923ac46c5871b02362472383d14d122e25244a68503096640944a5832d0e0d206e20485028e7b4da433a81090c72189431986d70e7a245c49e88c91296046c265832d1b151cf636a84ed1242256c08d832d1b111b5646288cd11a2131c3888f6082131cf408488d109d2231a33acdc31d5101a69b493610526136c32c905f00d206ec09889f50daa18cc31c881b0e7a19d4754481b90363ac475485111d49206e48088be80d34d8482f84db2116196408293691036)) (q (ReplayFast.packedGroup 6 0x390426e92b309560dbc3fd834c923f14a40d684db19ca01dc20d84611c82268495989c706ee2c8248dc1331236370248ec3970109246e0a48133119e24642ff8dbc922b245448cc9dd1b11245602a8dbc920b18246e64901920a24040998914922f106c88e49158c0636f2483d383257d24060a481331202233a482c1331af124066bc8d89231617dc6df43e787ce4eaa34dc1310d350f8e336866b07c5238e02a8eac8a7f4bb47da8fd287cf233c0a480a511c604fc0998d690a7e14a41f38dc08a7f297452f841b0a7e36f42ff85e90c0637046df8d790d960e643a284dd0d321bc4515453f8da6136c910918887cf17fc4ee8dbc8797106c1e58461082604c42a8853f003a0f9a471c8e3027e04cc6b489010da6107c91485291af2182c6e0490191c604cc6de86031af123fe13792aa91c704cc47148fba63a024a471c9dd11c6365a477c2590505238e1138dbc91af011c25689d5257e2346098845b211e4962467c133029636da466cd430276338a464c0450836118c57a4815847e2052460c2dd2079226e35a86c120e521ee32c82ac8fef0b3415f821889f713ec97545d383a6174c3fb47d5a84a059400d80a08e9b1ef421b87b71f66205a2c7c035009a01bc2b893a088f31f549c544778f6e478443d40859d4a029423c8eab08ee3a3c99280851135080e10a876d040510562c78429046a092c40e8003000210548f144779d4a02945f9807708ed150688687730062012c2a0447788f2013a042c1451bd23a940528bf308ee02143a68c8700ae052c68a88ab820a43ea3a6c567014a2fcc4608e990e9a22ac71f474d814a2fcc2b388c11d32496c2fb8eae810b11dc75280a517e63a3c82b80851d5911de752874d1d5502166f48ea5260e02949928477014a02d43018084918323045698e3e918309ac7968c04917f01741f880808e9b1d3423cc4791bd202945f98acf159642242f78eae88f3051423c8ea68fc312bc05491de889702a44ff40a5814a3aac2258e8f0bde3abc2fd921a88f318142fd85ef1d623ab44f38eae84db488489040a588963a3c052806b08f209b4135937b204d09b6035826d014a38fc5678acb0c0617dc756915d1d5d11e6052844b17ee3a3a052c44b1d1e029421484270846321c7578e9900c6222475584790e9b182471f4479814a109c7578429190e10947548ea7241605146f440a5814a3a9a23bc14b1a2902960528ea9028a37a40a58d151bce2302052c1451bd200c45668ac90a164e2c0a58a9f0fa21f3c3e98fb30f7e1d8409d87e11b12321c8008e99076601343a6926d08024df4171847708f203ec3bd80a504420032225c44b190e23344648de9119e3a9c45f813b0296018c6c48d152282059489991c126d1233e2258c87119a16f43638eb1083e17cc51a48cda38a3ab2464d2310896321c0a28ea71192407c0978d889193107c0c68ea9025e4ae46c487d1095e4cbc3d9444b806a112c4648e3f118a4bc405e92ab04de4d4a464c8c91d4e112c09f8de902663624257808900d6023c13683c1148a013c85a8ebf0ace2882465c5091655112e2258d89025e112c6c48acd159200d41968d1511923a9c0258429011e232c3b987d3131e02543f092a71d521d7c284826f09524b1c71f48cb806a1d843dd9181252a4bc407781e91535112e68a88c91d4e01ac047826d159e2b2c826814f08960e1c6f448c9806a2b34564813b028a052c6c48de91a2a379c754938b0f9e1f4c7d987610fc123160258429006a4dca45fc8bf118304ec6c448bf80d609b474c8acd159222fc71f809f0c1216ac0a58145092e34546f4850b21b122fe035826d0296051468a8de9117b44cc0b290d29137409c753487b8f6e1eec97c87d30a1240b2439c0ab10e521de24083ea90e7010c152845d01a1217e209918f237906165018184909700d4425485580963f82425d0e725292106033855b07cd20ee2fb9137274120de32b844508d920c602592950ede3f4a06ec0dd022120a61f990268fe701349c0806e8fc310a482a4289845e0a2497b47cb87fe4b223d5c6bd0c791e9e1fe89308603096418382092152422c142800f003a0c023d2c72b24a119fe17a867e8c9b010c359433386e64f3214dc64d06660a6a3d0c653272d03f606c80fc8e7b1cbc1a383a68d67195443946af868e1ce41d345c1a59e40c42e042038406016c02c942c840701f403f82031f611a2e1d18b028cbf132c2db8af08997132c31f464b8ae624da265c4cb155918fe05f8b168c732cdc55645b7955a16dc4fc8b3e8c43059483446178dde2c9a2dbcb170bf602fa1aec04b06b90ad603182b48a4302fc584442d8a4a05c482f4405876610b420244cb80aa2a0a20bc0311b6910567d792ac87c31d7c3b392f6875325b4470438ba366226c577435d9f664ab219fc889001e0fb420583ce865b012c214808d02aa3efc8a2430997ce052c5d44115861208d408a4309828a052c81042d5846a51046348d6e821b0dac1c140698d323f6200ac06925f6005403480c70cb604341768293023604441c48fb1056318b4236411b807e046a0f0c1e11a4204fc6fb41e1828a052c67841159aa604fc71240c58f4a0ea2034c015068e01a416a8115034a031415881e1028a052c676823b19f50b5647d84cb11dd0ac60d2810d002a0e64299428d86d20d9c57c4069822a) (q (ReplayFast.packedGroup 6 0x131415943858822101c2dd8b25042e05741c2836709e10ace32485c70d0a10440158017003e00a42ed88710e661cd42b48f9f10ea21ac89b87c90566208433944f183ae104400f84a3212a4a5c3a14385870a083c50f4385803e104420385bb164a085c1c286670e86026c0eb815d04be256c13143858822101c2dd8b2510f21a1410b81d702ba007c3a0866906ea1d0c25143598ad215bc45642a989e219d210bc411042e177c139887910fa215c43882a91086200c2d84217842e0dac57886f3070a1cc443c835910c10e163348217058e0efc1de836b15e21bb431e86f110f20e1442b421790f21a1410b87330d0a1c1442b88750c8213e413988710ade19bc40f87ff0b632cd443744f988220efc1dd84f58bba076c262c561064715fc4324273877e0eec52f421790f21a140ae84110056005c00f802910c2215c1398323042e0d6456487310bba21c443585cf1cce144c741435990ae09cc1ac86850e0a10441df83bb10ea190417084c50bba076c2b085670afe19c440685b0898b0b84889885d0d6221ba10bc15d077221841398aa10d0a085c432432382ba0ee442b886104e62a8443c86850cd20efc1de83230dde1bac31e83850a4e376a1c2c86104e61a140ae840f080e00ac00b801f00521d244358ac90ca621c426b88670b9e131473d432390ae218413983590d0a007c0ae8411081e101c0158017005213d41c2874910d62b242ee88712226173c42e8e671d060c8c2858e3f095639ea1c2c6850e0a1cc443a864105c20e1227ac15d1bb5085e33483b9003e00a41dd83f507ee183410b807909f213d4076460d87720eec3a4858107e90b4e16182d30431122620783bd0776122483080eb0a0507de1de83bb01d612420cec02b002e007c014886110d60674424415d83ee057410a8a1e8b63159c3428705077e0eec43785830b6215942e3860c82bb057410381f68d13081c0ae41f784d6213c43c81f703eb21d48638579103e31ec34481f500d6287a344c6850e0a0efc1dd82b7039e07443c6885710e221f47d085c70d1107de13581f703e7287c2b3884f002e007c035807f0af621bc43886490b6248ec0f9478d877e0eec0e781d110ae3e9443841f585ca07d43c690c696ef277469c4b218826491a165c2cb16411cf60c68bcc88f3168c23c46af86d61cf2177c2ef0d5d0426333810880d319a40344b4780720f12183c2fb2021096e12d830680cf019c998467f810a38fa27dc6510cfd112622484fa96870daca134aa189962a82342c6a30d092cfe0188dde8ec70a4c3b1424d80620932593cb731821127621791ee80c3018424e4b21858651aa584c5ab23891b161f986c4942f148c50b40d5831a03521c3cdb3070d29ce3338a7295bb2cdc84440999b660262564c3bf0776402a342cac5159221943428adc960f056c6b44af190c22bc443c4af58eae03ea578c72115892bbe1a68d1102723372570c3b9077a11a256fc02b002e0722515ca2b07721c744294add8056005ca1e4ad7868e3f7a567c41112cb0d9c583488f846a3a522a2c545111d07de1dc8017003e0eec53c90f083e707dc15981f284872594125824318e5256e20883bf0776256a16dc6690d1e41ca14dc2db05352b360188e430ece377a565c71710f92b2643a871910f12b165628a2b1ee52b161dc8ee3044e39cc11d885294d708bc5354a9b885e0892368c2f10da129ae8948fb894d3052c714478b9f661efc3c54a6580a245ba531c0312055297e0ed856494bb21c42e6887c828305047a3488f911e15e44564a558e4e1f3a522c03907861d443db826f251d28d632781eb0f7e20ea515c411080e16fa50fc3b907760fdc43249ff807208dc879808c8e3f017438f49f988d611324e3c16924d126c6066907d0191268e16082ad0dc926860b1934a932f18244cac6051ce525e646790451a4125c646184b723bd20ae6778143105525b63028eec8cff1ce433f49699d26052469249659ca6090464f49639d6208dc739496198fa013c64d48d391a609c4472495b859a158445249538ac2158c29d894b8df2177a4a1c433092a287a49fc3ed21dd209e1d887cc8e870bdc3a142e785c24b5441382e68db71a5436d493d845e3422497c2bf05820af416282c324f1247e17681c09057345c677477b896a2d1a38dce6f197e01dc61046738c821c6c33946d186ce09ec1d6464781d61b42308c57322050b9e1ac8380853b0b9c38880d926a21dec3c19013105611ec3088672830f191c3888187053900868c983ea8023008400880c8919b0d34466491da34a028248dc0ff0029078e33581e305b124662ed81e30bbd245629e8561077e00b23f7c59f0bb513ce3b7929488f31ad42dd4225847609045bd8593000600041128faf260901262858495084a096423c84f3029e028402483db1d3a4e2a23cc7ef08f124062cf841f252e41cc0988fdc8ff71b24152930a8e87075c19946a19f9e0ff21f3c6bd0d9e4ddc22f86a114e10d361f38133069a2f1a255c5291f6d0d369d58901027e04cc6b488cf029224546cb890102660d340a488cf123212ac41481331b7a17fc2fd8dce89571b2c042434d829204cc09f8d69119e2404135865f122a01dc48e891b0a5233940d6891f1b0a29542558409069a436c08d8fb0869b06b403b89a12566271c1b78377069a216c3a144ab89b6) (ReplayFast.packedGroup 6 0xe049d043bd806201343e887d30ece1d8403782751c850ee60268df71bba18ac1178e3d07790d5e70185ab06ae159c6ed804d077218ac11783bda0a21d948a28a350ea10eee0f5883a877317dc6fe43818a920d8e44691e91c3d0d669bc8cfc86af0d5c30485ef1bc50d5e71985f71bc10d0e2cf808722690cf635a91228663012c21487cf0fa63ecc3b0938e865f10745759378864f00ec701432380ee16245ef42ef8b3e2c2c12c82090bbe09fc3478b130e5e4092173c1c5038606ec32d863c8523005c054804500590a3e14782910e950b965ff807719290b7e0528bf285bb16848ac862285b736ac15bc1331a690aa620f84730da64e7a0f2c72505cd077e00b81df03ca00b214ec01706ea407214dc2cd10821c0a145c017215e47dc1c142738ae21382133c39b0e9109869d088931c8507d601887f283e70cf4460419d884640b474e83da82bb3d7473486031e6500ae0eb85dc805300a47be8e790be23e0a014c0291cee179473d40298bd617f47bf40259c3603d46a4401f858a0b441d34017802e2b14012815d10c2007c39288750ca20b6c15e9340803f005c56280251596218200bc017004a057420883bf077a1c1439b872d0052007c2a485db04c20b840f982930cb206741ac887d14ba0d6c0fa838104ce18f434a802a84cf2af48708b7e83eb1ebc63d87b1104600a41ad826105c2007c38286710c1e173437141f3802e0574396887d005207cc42c802906b60984170801f0e0a15bc0fa899084c3005c0ae873710e9007e00b815d0e6e007c43a41878cb218f200fc01f030e21c20fac32f10a5061e0c380290e0a21644378853065e18420cec1f30051061e00b815d0e5a00a43358659077e0ef4149863d0d2a07d434387050776061c40f8c7b10fa189437192af10ad061e0ae866b0cb20efc1de82930c7a1adc01482e10e0a0ee433886450f36219a00fc01702ba1cb42b3826110e1005e0128861030e057420784070772136432b801f158a1b2c35b86c7033a2164198801715823ab422984ca833b05740c386b70d861b2c01283bf077a0a4c31e82c510f6099c0ce81b1150d099e20784072069085e3478651221d061e0128187050e082434441f782d2230a0c3c02510c2009400f8ac516e605741df83b9077a07cc55086b911362b7c32c86db030d07d61ad83571141007e00f886c83e709dc42941879c7e00ae429831f10b900a60128860803f00943948860802f00ac0148017003e21ac0ae840f077e0ef416d863d10fa35cc0f98ea8804b085c0fb815d0056005c00f802910ce061c0c681f5004a4d8481782e90d5e212405a887d04ce0bbc1d388750e7621ac0f9829d091221a2133c21702ba009417486af10fa40bc0fa81f710ce4d840c3840f077a0eec1678369223250cc0d4884d092213541548868804b07d40ae81f710ce195c10b8407002e10441df802b004a007c014885915c21354435827304ce0b441638365216621741938e4510a509ce0158029002e007c0ae81f710ce195c0c38ae109aa21ac25e8859031a1c14397887d03e61c2c139426783ea05740fb88670cae085c56283a7057a0bd416d88750e2221f20fac15d002e00ac1a381c8830f05740fb88670cae085c1df83b9077a07d4541818704ce0eb4168863d0d7e1e6a133c34705e20a2a0c3c15d03ee219c32b8017042e07d454182db10fa0d1c42c831b077200ac1de801f00521cec39c86cb10d621d423882dd016a061a0fac3bf077a0eac14d82670c7a0af40fa4267858a0b441d24217802e07dc0ae8411081e0efc01583bd003e00a413582670e5e1cec1d183990cbe219c435887d0cae07cc14d863d0cd64a5c6b982168537103c01486950d6e04a47aa426784d6057451584cb0536195c16d8266853707dc433427382ba2b148b4873910e909861df83bb053615720fbc1f702ba0efc0158017077a007c0148261158a09cc334868f05be21ac15b87230c7a194443a42df82ba09cc7d5884d1ffe21a406d836b04c24944271868f0cd207dc0f483bf077a0adc31e86510a8a40cc43a42b794561314265427384c2099e562815d10fa1c3c9a1887484c307dc0ae802b002e007c014872f0e761ce443e886b10ea15e4172864503e60d8c130885710ba0d9c1a1421794ba2dd20f9c1f305bd07de0ae802b002e007c014884f03ee2d0c139887d10e2297410b87050e761ce443588750c8a15bc337881f0ffe31ec437827310e205745a1887d003e174c9318857056e09ec1b382670dce07cc04d421782ba2b1438788752036160443241f7909e10440fb829b0646176a0fbcacf03ee0bc40ae8411077e007c1dd872f24a20eb4917903b09e907de20883bf077609ec27a41f5858e0e920f9c4e309d207dc434415d83ea085c42d84ed02ba07cc43c41f583ea13b60ae884f098b09d442941f582ba213c0fa8878870b1efc97742df89da213214dc411002e009400f80290776246448a85da842f0a2c0aec15d10f216d4429415d90f21a1410b8411080e0efc1dd85bb164a0e140ae829b15923e943a042b38cce19a43a0429b8d0a1c141df83bd10922184437887105be19247cf87fd0f921fe43ac882110720a6c96a885910ea1954333863d10a61a1c4ba415d8822101c2dd821703ae05741dc82b3275e027c7288efb0bee3b52159c21710f2075c1df83bb10de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36e3cb8fbd09c24ad41b081d301b605843f287868f63428453c47afa432357a3c6c7710f822cc23c5c4911ce51e1664f8ca1077e32623b1c60b187d11de23b92f317d11d663048e4c8e9f182473447398c1239e239ad43525191cce2d5809f0c0631da398cb8f013e2f82388ca6727151c2e25984188e0717a46a546ed8bee39ca2cec37723f511c62ce84708dd7167c39346e797de45fc68846e394aa49c21fdc01d00b20fec0e046df8966169c20c46db813e3ba235cc5e91ebd1ac62fb8e688d3701dc61646898bee2f92343c09f197d14de29b8d028d0b4aa47564673813e333a338c51d1ee90dfe01d809e86fb0dfc739837d1c7d19be64a9057197919a628e85131f210f160268423006a40b40ce928b0fa21f3c07a87b90f7e4bc41e283d90c9e4682332c7d10f9e1e4c7d9926f0f2e0bfca39450384be17821ebc6630cca0f5a24ec6ef093a104c87b850308ea053c936904b0f2d195694c8d728b03173c2c046498f161d721bfc37b06fd170e2fb8f5e8b034a5c7ec84188a6f182c6954471878a0f0c32784510a6d112e61685f717cd0e0685086c48093012470142ef8082081c1c0404985de012470c844b234617ec70d444b9c3217bc70e438188364ddc22d92210b861aec17342ef87020bbc024847107e60854523905700ee409c97e858b0ca6386c2258e15029633d2225c9d51506117c31e8c670846112c3b885ff1f7a205470f43e78846023454f87650a124a12191c21500820712177c04907ce0e0417783230b02319c20a8e1c87cf0e041778323171a2f7c1f3841517b90f9e1c0832f00910ee61f385c28703376c1c084710092415c1dc4017802e1a6a322c01721e9190600b901c8c57005c99f4625802e3f7225cc0170971184600b87628c1f005c8dd460d802e33622f2c0170e9d174e00b8a748b9f005c93345cd802e49322dac017235916c600b919a8b37005c7e84589802e45e220cc017083100b600b802c8b03415c70d40dd802e01041f9820f0a8a4eb497e8fc500324b0406382ed01b915161f98b0e809301242a282271be915160248df5046a17ec2d5809f180a180c62f444b823e112c6b44363a61a0fd47e240538d661612024c2ef06c601242c08dfa809337d402989dd06c6014c0248ad3113e18149728a6919fd0c0e50a8e28809300e417785450b3e26fc5ec814b174e01245c683030f8d01262cf89bf17b2052c5d3903904b215242ef86df00922f6c80f84f9827635a21b1ce1b00a627741b18df48703182470c43638702108c70a8ddb045e18ac3058c710eca387c284850b0f7e1b2494e8e1706c646d487b40539bea0bbc02984f90b032f742a7d1b3032913e627c854f17f2167c569807700722a548ea8fb9046601446f58aab1d52142c979819d0ad22d1a2b7c7c10abb1ee45a3454f89f22b4c2a785ef1be2052467e454f802e13e4569854f083e17bc3028df11c7604e43638d69253a02a4952454f8bde3dea27cc5450b3e13e420f85be8a8b0bbc191840717bd13e61778bd1029a2f62029ce1b0702014c6ed859f150608bc304860b180a44846378e35153a4572029cddb0c561d9c3e887650f7e41ac11787510072108c54f860b01d20ecc70a938b097e2a141b187cd0a9216742cd83db07ae014c7e344f58bee376a278c5bd0d5213b697f91de89d7081c03b90e10502046c7e044cb8be6416473944c98a661402004c24100110c0e23b92f317b504863638e7280130c0c250815b22f61dc43c2879300120482262d111242e4e2a248c59f093900260048222862f1a7c18b43818702376a244c5ef1bc111c61778bd688a74ca43f7440fa71638aa1dec6b723be116c013908f20ea18f21acc66b28c90d5e2cf9039252e153c1a1432789d649b2177c32705de17ec70c42ef864e0bbc035901505de0d5c03582ef064e103c2f783590779103e50d8e3086b338dc0a5841d06b10ef671185ef1c4d0d5e8d18e1a864f0bbc1ab826b1c06159c19391a3077a386c11a8031009a0ecc1308e430cc61d943b3828f167e319a1dec30106ad0c9e1ab82ef1c0601ac1938e1d065e17a42b3826b15262a446358acd046617cc7568a051c710cbe1978fe4864f0d5c1938e1c85df380c211806b05de0fe41de8df91c7a17bc6fe8235046637ec6f2859f137e37dc0f0813b0fb235a43ae876102fe26ec3df87d326764e8421c86050ade13246ff86c913590ef617783571c0601341de8227032a38c41938e3d0c0a103c71c825904663ab412781e9115e1d7c3ae87b90f7e2d1c2b493a0877b0bbc1ab8e03077a00ec203c5ef009d0ef60188407083e441c71986050779101e026840708a6152481c804f0ae215a4457906d168d114e02693a1033a1f043e287b9086e2d1c1e190d7098e388a203ce331c4e18140a58f7b1c7633f41cc86c9054a0d4a177cdf505de101a208d1b91239101e642835685df159c1ab8e0305de10441ab841f220e27740358df1027235a461a840685df159c1778e1d082300ec02742ef8ace013c15ccb0b0b7a082417782590571103e5218e36880f0fdc5bb435786ae376a1dfc4a924650d5e3018e1b1bb60d5c20f91070c1617dc1ded0591c750d5e1ab8ddb0773180c70d43579bb60d5c8d183818bee38721abcddb1c0616ac1dc83571c06108c1de938b087237d41c087650c550e063058e030f7e) (ReplayFast.packedGroup 6 0x3bc425fc145029604ec0248d271bce367a238caff017e4cf408c40bb801a392c1ea828d001a02ec02480bf08e23b6c26284bf0cdf05340a5813b1d5245cc68844bf841e16f454792ff150225e2238c20f07aa11c464f8eeb028a0124563814b0ce511c6107856707aa184c05d8049267a19ba05dc1451db500361ea800d017639e44388119828a012205dca6b0d0e003601c828d041e159c01f83b308e2014435481c5036629ac0068fb30f7e1d2c7de879709c208fc0a781190a924bfc092939b1b050036602805100720ecc3db87cf25122d1c81684c70f1a003411980bb1c7e2a3c49e4471851a083c1ea8471097e39ec640893b0092052c5638d0e897f108c1ea84bf009208bc4378c70897f05142e14471851a083c05f83d50c2611c425f8e3f0e72012499e8c768e73108c119940718e112fe107861307aa16f454792ff1502211c024933d18f2052c6214471851a083c30980e90ace02fc21183b307aa1ce43bd8049267a00e47968cb9141a31c47dc8751097e1da483587cd0f7611c23bdc739084606340a2860b19723d847538f2d18e2142446386ef0ef604e46db4739841e184c9728a8f0e72052c3058f608e730f5439c8049267a182c6294739828a182c6ab428d851a3b7414688728ce734a4513933d188d0a3614686730e7226565358e6e8e7327742de86c70e721e2e602874f92c6182c6a647398b7a1b1c53589948ce70a3433980bf07aa277439c874f157231f47438e3f267a050c024474f8b7a1b1c05f83d50f161d3c024860b19a62e1499e478b8c163e5a3a7c18d13ba2a4456a47398b7a1b1c4cb428d851a1d3c14683d50e7201243c58ee71c9e182c77c814b1a4a1fec555c14d1d251e2e3048e4d0296340c3028ac11ce50a361ea873900920a343c58a6b10e339e409d814b029a36044f28d0c8f171e2c4388e770276052c0a68d7f1a1627964f28e3e90e3301452282370c1609bc7de8fb30f9e40b426385bd1d6a1b247c0478b94d600e430291d51ce63ee411992e51c7d1d669798b468e730a3439c893b14d6182477b474f9ca2182477a4739851a1ce43a781451dcd1d3e0a287588e7305143a787391ef91d3e0a2874f180a08bc73b474f80a215b40a286090c0a1e2c73a428d817e0f543a7804915560a3477b86091ca50a36211828d1d0e21c4562c22f18e10a36146860919010a3601f83d500ae29e44e081fb051a2dac403809a851b07ec02b89c122ea108c0a586091a1e2af474188070a162be4638909506da08cc1468a991c7d2aae05f8aab0ce701d4304867295572b142cf8aab12c23314305814b19a6313c3fd814d19152b162cf8aab0c12181463c8e730296310c560c7fb0da92aae94b933c8e9f1d3c5a946738ce63bd2439c6091c951d3e0a2874e88cb21cc4dd830f08c916c6254841b011216c458092e888e7118c464847295434c3415292bc953b021c20d8047107501ce25483bf0a461b2c336807295271b4c152835106a60d9418c4a918b3e107c52ec089095e1062273c4e7254e1f3c7d987bf0f2e13bc95a44e789ce139452e4a878b3e4a5c56e4a85895a011c95f93fb243d29d6043883a8b034a743608580899b142c26643239f9200741914a6988b64dda4aac2ef2029253ea3691668753152c1d4894f0aee2552533c4a916b5297e226887b122b004c95d470b8b461c2a0efc1df12292976862879694ab108c3b887c10fa24b72527c07724163072449c893197128d65558ea89457308c50fc077198126b65fd8077191d26462f78e7092eb30bc5278c268d371a6c664495b8a162a7a49dc1451cf5233e254808724164584442842d0832418434b9222877b14a420d84af247a137425583bc864f3ecc3df83270f2d232e387893a9183356c4ee8d18915b270c1a640f98062013421187650ed21d9c3df87610fa24bbc936806d115e4ae421c80d901f2074428e81f124921e244329013088211ea450c7bf051e4bbc3318b3e8b97130421c44a5806201441d98e4304c21d943b38663051e2cfa0b0c08d0ece1f443b287bf0846058466292ef094a2a7c95c85491efe14747bb82590bc21bbc7c045c988460ecc5aa84c10ef2172c2e48fbd20964bba44dc5ff04b244f47b085e10dde231a449c07718351c6e035871a90f317cc7c542158bfe3dba101c26b0cbe08540208a470405026643e8b05013221e243ec5f30a223bca43ccd2b0266368a43ac25906b244f2432c3b310c920661df905b147e05b483043bb9f721da43b087650f7e1d4440c864f0c060eec200487199a23dfc8ba850b1f1521be660917510db3d7c2858f6690d3233c684486789ca1dda432c7770f7e4caa430c6b50e810a263b387930511217660d860b184a180c610859f23121b2453b48598caa2bea42bc3d5028a012401880510846213c42984390a122cac3b3813b1c86205413a830490a71f443e987670ec2390c13a88ae909f4e2c28587cf153e3ecc1378094909b232c02448498846089241dc83b1ff5210e3058cc29077200c1fe46db8db6331a41cc6031c95208e05b800c90433dcc4f58f64903f1dc43e080da902b3ecc3df80da901b354c6af938b13d63562401c4ad13aa23441e947fd8bd232023f9c4a91ae62c0203ac07518fd1b7e3048f7c8c2f1b7c30b47e58bf6367a3e4c5fb1cdd1e1e2fd85ef1d15058666280771851)) (q (ReplayFast.packedGroup 6 0x1fc006822700d617fc172807f040e00341138ee3046a164c127823f0ef516d61c0807f064616d403f86c50292021236ac4151dc11b16006807f044e347a2dac38100fe081c362807f040e0f5436a800d00fe089c2da477b884620747de80031fad1b161f981d8870301fc10383d507021b143bd87cd0f1a01245748eab029a3d6a3c6c145028642e475a477b8d8a227c03f46c5801a16ac1ea877b10861f34423804912f61e343629204908f04fc0a18d1890871dec03f80770f9a4214627477b80fe003421183d50ef61f3411a85931086012440c823f103a00dc6a348438f9a33e240cc20728f91dee03f8077040e0f543e68c4f027e1b564de80488d8b1d947d98fbd047e01fc103800d219608521c0c00d00fe089c146c5fb1db901fe03f828d0d8a1b52146c28d0daa159c1c0800d046a3014725428d8daa01fc14686c587e64bf4107877b0d8a4b0406393ac8ef7083c3bd47cd8bf600323d8c14d1d1d1e4e15292908dbf315c6f38c9880ff01fc1c0879310521b7c0a58e688f270e0403f800d07aa1b7c0a5834d029204fc71f80490f26106c25784ab1d111e4e2fd8e768f1b00342fd8d468c3b187482746df8702341a36ac3812786003203fc6d51c9601fc424800c8dab01fc00685fb046a301203fc00d07aa01fc1c08aad1a0631cc551813f00924cf49a445b5827e347a1c0c60300190a3600686031c9601fe399800d851a01fc2da8207001a2c4c1c0407f851a0034414807f1479003603f800d0d6317bc7b5428d80fe0a342dac07f001a12462fb8e6e86c717bc156cf7d0296356a041cc510296331a03fc2ad00fe0d8c24883d5276e081c85c8083009200340a185ef15a63a4a248d0b907aa1b7a1b1c07f001a171c275807f040e0ab400683d506c6070c15291670092050c0a285ef1d690d8e03f82ad001a1ac41b185ef07532aac7734363840e0f541b1407f80fe0ea4265800c87531e34156800d0752083c54784910bee1b547264491841e2a3c2b383d50bee38fc0a68143009208cc5638c0518f10ea615683d500fe1ec473b81450276053402489e51afd0ab600685c7017e0f541d48491040e1e4c3e685b50386255425682c513ba0ab22dac3d50b8e1e4c103841f007e04fc1a68049095e29e400d8ff302ce27742da47cd87aa00342e384910f260ea405f86b10f9a25542f78a3a8f9b17bc69246b18bde2b4a316c5f324424484739449187520034090c5bd0bee17cc09043a9801a171c05f803f07aa1ac41038793167212440e193770cb6216c850811b08da18b422283a9027e0d340248fef261e459c49794168753081c1d48d4689230f5400685c70d621e4c3e6813f0296012424885ef1dcd1f361ea800d0b8e1ac43c985ef15a63492358c7cd02961ac400647cd801a17dc68347b18bde00323c9c077040e00fc58585bd038a046c97a902f037609fc2b282690b0a0afc35992e5032d1e3682b800d0f1717bc2fb8e6c80ff17dc006c3d5001a01dc03f81950f161e3476f820715d2118c0248aa102863ab23c6c207151e1e323c5c00d00fe081c1ea878b00921e4c0a489bd1d591e4e006807f1a911e2e006807f1a7d1ce60a2813f1aa50a3603b81951dbd01fe103807f007e468c1ea90571672070c42d896f1ed901fe10383d500fe0a349db8739010601240a1812f13ba16f43f08d908e730a349db8207007e0f544ee85bd0d9a29e400e81c1112e4c0a146c07f040e0a3439c8b1309e2359239cc07f051a081c1ea889f0486020c024428d87aa0a3402484910dc73bac0a58d288923081c5698605137a4864a34428d828a04fc6aa407f80fe4edc1ea828c80ff081c1ea8a87009205140a1813f0dc6124403f8b1309e23d5203fc05107aa2a1c024859f00fe2b4c2b6889f146912461ea8a870092051409f86e300a20784569856d1a9e18142488d568dc701dc1038a95151e313236fd3b7040e0d8a041c10501050a3610380e1807e1ec203fc05107aa2a1c024856d00fe3b94773849112d901fe2cf86e2801b00341468e6f01c2003414683d500fe20a436f87391d5a04e40a180491fb636f239cc46310520f5446493b5020a012409789048dbf014421186090f16356a03fc00d051a00fc39c878d054a01fc36f478d9d5a05347ae46df8dbe0f540a2813b009204140bf89048e730384028800d051a108c39c8d530f1700dc9828fb525ed1ce60a58d4880ff0fcc10792c100fd0386006828d1cde0384006828d1ee10386006828d01c21ce23bdc2a525821512070c3f3041e291c05f803f01c232fa39cc00d051a4efa339c30f219a26ea1dcccdb0296519a146c28d234639c21a1d37708ce117c8b5841d07710a3682b91a30445090e0a281431d71088e3048f6c817729c415281052815003605d8edf0176003414680bf1c960d0c028808f041e108c5fc8243045e4c143b887670f26023490280031a52088c54782ff1d2e48e4338c1391b410d0e1a18e531546457463943439dc2083c4ea89e70c260d0c3058ca0817702ec4ca80bb0d0d13160828818817700341468567017e27742de86c70f1616f436686c70d76277421183d5017638fc73984c5190208cc63886710a2201248ba8e82898b27544808c76817716f436380bb08e3182c7ba40bb8b7a1b3436386bb13aa2404421400d801a02ec77d8ee91ca20f542388c9d098a) (q (ReplayFast.packedGroup 6 0xc162fb830483eb023c0fa8195156a39e455985fb180a2cfc198c5b30ab90c160288609118a29144298c05168e40b413a85ad060907d6047842303ea013c139840110961d742b4838484e709cc2ba856e83eb01440fa8331008629ac73d8b550c921ee4200849903d21aa2198c1f50662342473d8149078b17cc71f92e51ce50cc601886090bee29146028d55017a23fa0fac0510b3e0cc402181f50e4e07a43ae87b714110cc61e283310e0d0f162cf8609180a09d40fa43318b3e4b9497f85bd0f1a07d42b381e9180a2a0413a886885cb0ea407f814505ca04ec1e28331093e12743ec875d0ec219247d987bf0fa63bec9c585fb01b5127e1e2833101fe0ea409d82e5084605142e3849d0fb21d743b08fb30f7e1f4c21c938b0a12036c94285fb1de1127624e826b078a0cc407f83a902960b9469382351c7a129224ec0ff07520b9424f8e4a878b03fc1d4814b029a0b941ea8423028a0124028866f15862afc285938b25b61f3c3ed87d286630f1413580ff0752052c17283d50846051402480310c822894511849d0dc617bc5aa83310b9647ca24ec0ff07520b940a584230dd61f3c21c938b0a12145c691849d1a550f1607f83a9029a0f1471f849f8c1217dc42b43c58b5603fc1d482e507aa051402486410a6d0b962118145006201441d9813b0b6a0b947d9828f1f7a0f142fd85e90b661d6440a43c5892e09bc25f43a981fe023c00683a9180200e41e28195009e47543028fb9185e08cc9728bf4878b00345358be6875303fc0068bff011e00340a5814d05ca0ea40ca804f0bde1bac5fd877b17710ea621185b5029a052c006805b0ef629ac71f42e58f6e1f3c94484c7205903fe1e28edb078a325407f82e502960ea41ea8423028a0124018804d078a129c3e9849f0ec22204457806d03d203bc4478397281a363c4bc44a7827610e49c585090cde0e5c91681ad02ca366a24fc0ff07aa0b940a28049029a0ea402683c50fa21f4c3b387611c8622bc0f4849f04b251f444743a9878a325407f83d505ca051402483c5151a05341d485ef0dc6190474b43a981fe0f1417283d5028a0124568814b07521904692449f85ca0f1437187d91d2d0b961e282e501fd0f1607f826b0cbe089c24f854b078a06545b285630b2a3df4104913d1f064864253459596ca17bc9048f828ac7089c01c83d50092429c39c8c3124850f1607f854b093e0f1402786051c7a332c11992e519110f16135865f001a0f541e2804915a22a341fc88ed0ac640b4284859516be3dfc1198b6d1d6a0e8c90c8157035a1d0c0d845958bde18147c38b6b074648640d681b10e860a0a2b1c03908461f445ae8a570f7235443e382331d690f16113813f24861ee4944844f033640b495c851d0e7a1a9c9728d568337108c3e98a570ec20f140cd93a28a97127c07f8227001a0f545cc8c2b0a961f443b387b91f724a24119844f17ea1a9c5d88661069a01240b28ad1151a4dbc1fc8c29262e30b22a5c00d044e30ac816854b15a22a3461485ef1859152e1ea80490076144c28e89751859127e07f8227007209ac1d9849f009a12fc81684970eaa1f5a25fc4230982131c28b850b25121edc3de87bf10ca10dc93692ef08024e8c2c780d903a2492224fc14b01fe089c006814d097e127c5db877b1d5912fe0a6814b001a2e243bd8b90893f03a407f800d02762f1c1ea814500922b440b28a8d213a0fe49b78563126a12fc9c5866308460ecc3e887cf0f724a245a3864f098611443bb849f0a96165224fc14d001a26b43bd849e897f05340a5800d1d521dec5d940ff897e3b6c25f80ff0f6101a603485048db700345ff44bf81fe12fc3018b091c7e053463c44bf897e03fc38e86db0e630534756471d87aa03a438e87311c7e31e40a48143027234240248d7b25fe44ca398c6090f251c76211814d0b6a125c71f8275098e10048369288897f03fc25f46398c061cc225fc00d0846306c0a685b5045e38fa1f0c09f173d03fe07f883901fe16ac04f860318f2052c3bd8c4281ff003431c853701fe3934600803107c21f6207fc0bf001a108c1ea81450276012407f80310c8212fc778871d12b5190621187fb0fb21d843e98887087103fe0218b9313b62f040438165015205fc9ce80ff020e190448e45378a6e3ba472692e50c163bb229bc14b1a4e4b9429b4639801a00e431c877b0db61f1c3de84370fb21b123bdc039001a0f540a2813b00921f1c3de87bb086e1f4c3ec938b178e379c60e4639817e0f5431c86db0ef616f497f86c90f1a159c3c98d0918f22adc09f834d00922a049878dc70616072a3c9c22f07751e363c68e730c0a39da3c6c6090c163e023bdc00d0d8b4b941c04639829618e404f8c508c7300340a584230b6a016c02680e9092e131c28b92890f7a10dc97288af04ea39ca24bc04d084640b40ce8a570cc6125a2dac751098e31c21c0cbe70c1630ba03fcbe70c1230a202dc22f175101669728c2e801b0e04006832300fd00362da807f04d618e4006822707aa1b1402493370036016c02c878d0ef604e4579900f1b2d1e36006807f044e0f5436280490b6a4cdc082801b0f261ec401f9177040e4e4c02c805b04d618e453d877b08d241e409c8445223236623bdc5b507aa1b14024810500fe4cdc00d879301091b16006807f044e1b140a18e8e8d8b) (ReplayFast.packedGroup 6 0x2f9c09d8593178e1c446f38be88117014c0068145025e2f1c4648c1a80db00345d7405b80a60034036805b01163ab40a68149027230ac5db8fdb178d022e1ea800d00a6016c05f8f2d240a022c85c8c1b001a29da045c41d008e23dc5d489cf175602240a68bb1107617dc5dc405b80da02fc029800d07aa016c5cf89f717d617dc1178c3d240a2edc85c8c2b02762f1c8998673081227549bc405b817e014c006805b240a02dc029800d175217dc8d18bb880b7022c02d80b513ba4bdc184405b80b602de8d1834313f617dc4eb406d817e014c006842307aa012409f8121016e01b43e18145025e1f4c5e38439257242742848c27121230ca090c0490fe2047685c85d480db0f54024813f001a02fc0298423016e05140978bc7213a01b4046800107b2048408e8bb6824304bc5e3814523464b94380853111fa242447984e9184d01b65e3806d00b604764648c2a816f272c5cf8343171101b620e806d00b62a3c5389107068607f400e82d1139901b620e937900b5014e05b812100a6180c018804d08460ecc3b287690ece1efc3b087d124da4bbc457806d0bd217ec21c82e303a203640f887890ffe404c2a686190b22219c23d40b782422d34029c19b0242014c06b80b71dbd03fe3ae8221104601b207cc27504de10043b78fbc81af00c4026842307661d943b487671f661efc14787611f7a0f5c97788af04e215c459f40b781fe107c02980bf03360484018842307aa390c04c84390a1229f4024922b25ee02dc0fc80d717f203e42df92370412107c2df84f10c26217c57740f99df217cc77b40d78c0a298205bc0ff083e066c73985f3220e394a04cce430062013421183b30fa21f3c3e98fb30f7e0a3c3b08fbd0f2e0f5c93688af00da073c06b836105c6087c10d87790e96110408e80b70575014e0cd8edf01fe04840cd80310132108c3b287bf24da4bbc02687690ec222bc2b8806d033a036417181d103d215241ea80f9009209cc13581f10f1e1d5c07d80b5060a25840298b0a860b2b444b4427381f203fc0cd809904e631cc2fb860b193e279c650427387aa012409084230ece1f443b287bf24da4bbc2a48475033603fc442843904e621f482c86ed1df909ce20f859f13ce45c431240f98242108c04c87670fa210e428487650f7e4bbc02687690ec222bc2b8926d08ea02fc0cd80ff01f24ae428e85f70f0a3b84043860f10b24574777419d93ba3b7a04cc19b0242390c0ce8273111e066c09080ff08460f541d4843901320e14024922b060a320c65081390a221b7a182c04307aa2a345688b39071d026628480ff083e066c090842307aa2bbc18284af0eba13743df86c724da11d45fc83bb00920dfc284888501310eee09f81431a210ea60cd812108460f543e787d30f7e1d849778549060a0e14024838f0466320a1c7c19b01fe40e45689047151617bc3388e96870b050c05243058242013445781e9033603fc1ea8aef060a0124199837f9906052462343338d525092182c19b0242013400681430dcd09ce0fc819b1dbd07e64ee80fe833b066c72591630241066e0908031009a108c1d9819b0bf6180c0ce8c050b662d1c3db87b9114106760cd82270e65066e090819b011e07e40ca804f033a09cc3af840083f3066c090803108460f540fc87d12486213481641f98242066c0ce83051cdd066e09080ff08460f540fc826b03361d7c3e0924308024e8c2c7926d25de012417181d1009e03640f888ad06fd066e0cd87671f7238440cec1210f722d1c944864f0ece3ee4018804d01fe12f421183b3083e4bfc2df87b30b1a14243bc928b033a10fc05e8fa7233e11620fcc19b02420ccc3b38fb903f2048419987671f7203fc2de86c70e9d0cce211875f0f82490c20093a30b1e49b497780d905c607441998e3f03e205241bfcaf50f1d0cce3e0875f0b1e100413a83ba83f33ab411b8074833704841ea838503361ef43dc843724861004a37804883370e3c090803101fe27740ca80bf0f8e0e4c0cd902d0a120dfc1cb89bd115a4c440d6828303f22904199437f87aa01241bf813f1ab9066e09080ff063612f421183d516ba295c0cd88c1155e01221c7c0ff13ba065409083d504b20e3c3de87b9086e490c200804903d251f21c7c0ff13ba065412c812100620c6c05f92890f8e113c1c7902d0a1248dc4d9438f8242065405f80ff097a108c1ea8b5d14ae066c52088c1227a01221c2c0ff13ba0484026809f00ea18241dd860b04ea214c66a8401205a1b2c3af850909b61ee49b642e584120a02090c6db001a048404782e5032a0e141c785f70bd22faa1c7cc3d0c062fb21c2c121011e0b940ca800d070a30145358beb0b6611dc5a343858242023c1728195001a17ec5358bea85cb048404780ff001a27742de841f05ca013c2f7910717f6052409c8bb90fc22f1a172c121001a29ac5f24121801a0484172800d17410b9631c83e0824303fc00685bd0d8e04845fc82e5009e308c01d85f315a230ea172cbf90b7a1b1c00685ef0c0a30fa090c0ff001a0b941c2812117d90e162de86c7001a17dc3b142e581fe16f436385ab017e107c4ee800d07aa0b944eb8b8f1c7e39cc043862522ba183c25784cf07f22fa45de90090a220e3a172c5bd0d8e16ac05f800d0c12182c61d81f5974627f48ae40ff81fe0ea41728edb03ea)))) (q (q (ReplayFast.packedGroup 6 0x354c6288a4100ff106c53a402f8c12014c00683d5005d01660028053001a108c1d983d5028a012402c807f01ae390c04c814b0276053421c938b0b9203e428b84c1010617ec2d7808a810716dc04180db22a64ddc20e845f0db22d4463040db9f1e379c6e840839aba34749728d6080ff001421180310766020c029800d07aa053406d807f0326066c58990b11d59066e0c9805301b6053409d80bf07aa05140248e3f1cde0d0c97f8a01226629320c9c05927aa014c06d814d017e01642fb8b5106863aba03fc0db029a04ec02c83d5028a0124029800d15b23ab49298cbf00fe0e5c8858a9905761a54182831881b7053409d814b00b20f540a2804900a6003406d8193033635746288ce90b3242743888d5883370824135915315a243f42de86d91882104c5404193829601641ea8053001a286c08fcd5d023b17bc6ad40db829a052c02c80db1a1e0f1468640db829601642fb8d4a816f14ac0d5408b8ef2207a02cc3b3084600140188059010708d42c98679153e2ccc3b2405987aa001421181450092014c02c80d7013204ec21c938b0a2e468c05b405987aa0514024805300b2468c0a68ead072e23bc65f405980b202fc1ea8005028a012402680530106275409d814d00b63ab404588530c164e2c05bc8211b79022e55d86731b01020e02c83d5028a0124029800d15b204ec65f93bf00ff2b641828d8080b3052c02c405ba346014a02cc05900a60f540028145009212f4026813b2346343467488530c16203202cc3d5028a012425e80532346020c0a5813b20d20594674402f94363daa002c00507aa0034029807f04e600bc002c005001a508a017c05b016e0164047807f005e014c00683d523b61dcc3e1808a816f108c05b843900b2001402d808f00fe00bc0068c2d033630f205bc05900b6023c03f802f00a600341ea87cf0f7e022e270854900da022c615406da2a64ddc20e83fd08be119c104922480b30014006806d029630ac61693670be60162002c053016e036c08f8423023a014c06d80b70fa21d9c14790b900b61f3c3df92b508ea1f443b3805301b612b405b807f011e00bc00684230766273c00291eb174a139c2d88bb281b702dc2e3805b001a108c1d981f5087217ec0fc828f00da001410d87710f8229543cb819301b5086e002906f178d07e621181f5023b10e4284805b001a1d943b39285023907d605b805b001a108c1d987d10f9e1d9c7d98797029e0a3c0fa8767000a47ac24990bb178d07d63e88767016e016c0068bb1027608d42c98679174a1c440018665176502de02991a3016d022e09d81f501122f3a03fc00d011600340fc805300fe106c256800d07aa02fc10d89d717d64054534859f224d086e029800d0c1602dc4f389dd1d6242e40a48bba816f0034610407f80fe0034045c689001a308a03fc00d03f2171c0068423017e02dc21c808b00fe27546108053001a4ddc20e819b13de0e0423c90cc8337014c00683d50a2e086a03fc0bf00a600341ea807f0a2e086c5f58609186d022e006808b1e5a016c0368037240a0f9c3b3811d94aa3072045c0b7001a047404540b78f9e3ecc02d800d0336441c05b419b80a6003420e80b7a2222faa02dc0b70336016c2f48a2a851f00dc33c40b7801a2e5c02980b70336016c13585b7001a0f5404385fb033a27cc54e419d883609ac2db80470412184c401411f846a481485c806c816f066c02d85e9023e02dc515411f801a2e5a05bc0b70846016c1ea889324264e2c5278048816f066c006811f016e4e42090c089033902de08f819b00b602dc2f4869a816f047c3e887670336016c00684230766052c090828f046a0234001877f016e01b2182d13308124de2147c3d5009200ec0a189ac8243052c0cd805b001a04841478b13140a2ee42f38bba851f016c1cb814b0336108c1d9828f22162a6434a82bb20de0c6215dc25505050a3e0068ebd177104861ea8118823f1f440cd800d08460f540908b990296164c08f8b89028a1c445c580491bce2e6a090c05b0fa21d9c0cd800d08460ecc1ea82bb051e2fd411a8679028648140018049024201b215dc08700b61f440cd8053001a108c15d876713de08d408f9205179206745d842bb80b61f440cd828f801a108c1d983d50232482c8348165179647aa0cdc05b00a600341ea819b04e73084110c4ad04d616dc80a8a690412304c87e419b80b6014c006819b173e30ac04381f582962edc4fb813b179e1cc40cec0a904d616dc02382a50ce64984a24419b80a600341ea832f17e1016e00681f900a6011c00680bf00b6106c0cd805b001a02fc5f2805307aa003480a841b0bee182c611880503e9016e006805300b62f9c42e844a80b702fc0068c21001a2f94029842300b61d9c3e884390a2e067400683d50bee086c10fd367175d086e20e937726f2117c23389e9184a308c4ea84790c790676006819d03f3180c5f241cf883620ea0cec05b0ece1f440298047001a02fc08e808b083627740cdcb9f13ee2fac04385f70c1230f44018c36823b108c21c8053001a145c61090fd0b7a167c3648e730bee30fa045c6c51855016e029800d08460ecc1ea805b011608d40469205000601b408e8049217204863bf9461016f44cc05481650926048c17f859312e5022e02d8235240a01b404583d5001a014c02490b90c06) (ReplayFast.packedGroup 6 0x1da43b08401238e07a45478ea480c306340418161000a303c05a84bd00c2159c2d585c701f50586041800502c2064c4f189e117fa0d0c4dc4193800a32bc018912925ed058625e8061010600142cf8087252e05844f08bfd13aa04520b0c03101064bdc3b48761097a01842cf9297010e27540b091a3009a0f541fb85c50b0d058607f9153022a15fc90e40fb809a00e411792f70ea2105c82887650ed2114422a81eb03da44dc3df876107b60f749d1842b01b2202c07d410981ee035c0848005029a3a941078a8e82bb05147dc8df2823f37cc8c88ed0822b10748c493770b9e4332084c00501063cca07fc0051d9903e68ac9189106e4dda07bc06101af0014799408b827605146b44061a346035c045806100a2167c00280f717fa00c49c088af230207a4077940d137103de00289b900721f1c37587b680c3022c03080d7150e03dc00281451be503de00289b90b3e1c9c3db814502764a246018d688117018406b808f000a022c06dc04f1da5022e04580d707aa0fe4028800502962eb4375875d115e07a40e1885b12d5022e0308a870115030e79191fa811700140a58ae280c301840028e4901b62f8c01a808b029a030c75240db800a018404589b9000a05146ec810502fe04ec6bb408b80c2022a06bd1a3000a26e40418061013200141ea889f01ae40e464985351729035e29e8a7081871f6421b87bd0f8d02660028e5e81070014041408b800a052c6824061800a3ccc00289b900c200148a48b1b0686020e0a58d3480c301840028a6b1d9901868d180051e6e00146578083045e00140304083800a3ccc30683d507ea167c94b803f111600140a28e0680db14ac4984061a146303a02dc4bb08310166347872d0dad014e3969250805f46642ee40298376010c04380612892071c31580c30e69003646e857311c100160028083001a014c85c802900b200bc35c403b8bf6259a017c02f00a6001401486030b6e0164018842300760824084823504c22a7c65c8549113500ee017802900b20014018804d07aa00ec71e914502c207a42ff80491f022e0c662403b846a00a2017c00d00a642e402d400d800a00a4018803b00da00340148053011617a41ea8005027e0124017841b0b5600c421183b3046a164c33c8a9f0eca33043df8777119e49b42728f6680db0034a188028801b014c017806d001a026401485ff008e4afc002803108460ecc1ea82350b2619e454f876519861efc3bb8a1724da139465d400d8052014c0178603001a0f542db8c7715622a72045c02f00a601b4014808b18961c0c04cc0870339022e01486031a0d020e01480d7169901b6014806d010617ec5be4083800a0134014813f0c06016401884230766171c2fd85ff046a390c8a28261153e316c3b281d101ee1efc0f8926d0f121e3c3ff87f50a9a147c2c8886680db001401482351c7a351a017c005005200c401d802f07aa016c0368049041200a402c85ff0bd232e47af8b831ec101b602c813f1a85016e014860300b239a2017c005005200c4017803b81ae19e2017c02f00520164002804d0076016c66283b91aa20e5c1a68d8f046a03bc62d405b800a4b5c014403b8c064b5c73b402f805216ac02c800507aa012409f8d51022a38f2014c05907aa003402980bf000a00a406b802f2172390c07c8f5d26ee107422f846720fe19ac0368ab6805f0f5421180050052035c0188099087229f402485091c8603e405f8053005e00ec20d808300b605241a68ead21aa12bc52d930f1502082455d81ca8107014c01d841b008e00341ea8f5280b700bc6a4403b805e0f5421180050052035c0188099087229f40248e4301f201640268053008e0ecc5b18b611aa639e46d783970076159c1048b3f04fa071411f81b310464aaa01dc0050052035c02c802f045a390c21180991aa60f54018843914fa012402683b3055a0d8c3028f831f0a27ac7bc8a5509ce0c9c07f8778805f0f5421180050052035c0188099087229f40248e4301f202fc029800d26ee43f42cf802f044248ac9108e730be62af2017c05326ee001401480d7084602642de865721fa168c2cf84390a1211b4221844712e24b9459081fe8053014c01490b9007600a402c8053001a0f5485c8ad900b6022c02990b900b2170a014c0bf00a6011c1ea802901b600bc09f8049023e020c104861302920d3475690d5095e0e4c9878d6d05b1020e06d80831cdd047e06d803b80b23d72017c0db0052020c0178d5d1a1a314401d85f304121eba06dc0530052020c01780bf001a0f549bb80db04422ac43168e7081b7014c02c800d01170f541978e68805300bc02983d50116047c09f80490052106c0a4834d1d5a12bc25580db1f2617cc7ca40db8bde18147cc407f8f0e3a12014c0bf00b23df403f80288117014c0068bf0810700bc05f93d500a601649bb85f70c162d447af826d1ee900be05f805900a600341ea802f0106016c045813f009231740a4834d1d5a05741cb8393041209fc3098259105a50a46634083805e02fc02c8053001a0f548d18083027e012462e834d02ba036c65f82590fa905760238e791576073a041c0bf008e0f5404140db817e0164156807f8b2a331a017c02f00a609ac002803123464bdc02980bf00b200140268047001a0f543b48761115e07a4309815d00fe32fa045c0470107)) (q (ReplayFast.packedGroup 6 0x4e9406487f705460aac2cf85bd00b203bc48d89ab1fd206b44b58509151600e4646877f1d4a4b4c64540598352069c39d80590599029e00882930b3e4a5c15180c3022a079c05380c9232642aa080cdad1d49029e151829323260aac02181bd279e04049e885bf081a029c32283a8822b167c94b8a53083a4ddc08a85bb08be0f9c0c885de83cf004415182930b3e4a5c0f380a705b20ffc42041e78186004414982a30192167c0158ea105260a8c0f9859f252e079c01181b9071e097c2de91fb1f561abc0d841f38b3e4a5c0f980a705b246fc2ad85dc83e7021c02190cf100e0e3a015c2d300560862064c0110b3e4a5c529829306fe3d52008c59f0186032415f8417052a10ac06480c303e60b1c008829500ba3a94211833700f20f941ea80a91acd0f5602180d107aa16f219bcea50b12359a14ac7f70385032606180c922920042064c59f252e032419b8043052a079c9f992908193447c06481fb04163194313805d00860f82064c04327b2071c01381b901924f2c8ca433787ba070a0f9c59f018616ac05f8011066e0afc20b841303e610ae08281a706770e44a0e836b23f50b36a0e85de83e70afc1668043016a086496081c7257a0ffc19d896b07ca0f5449c890d126e1c640f94413866e0afc16682cf018616ac05f80110086104c21185bd0392009c95e80c907aa01e494343bb882e1be41dd44238b3e105c02181c7257a1e6c1a18890882f0ddc1b985de8827010c10c81c7004e37ba19bc5ab017e167c94b80430392009c0dc80c9066e42047aa40118b3e4a5c0218a53083a4ddc88e81150b76117c011801107ce071c48c8ffc80573ea40154401829a04e46e443fb946e38fa1f3c657202d0f860538b3b0202282c07643dd8086030c7aa9365015203248678ffc83cf26ac0f343c58f2204921d4cf2f01d90cee8fe832683cf210484040c3867616f4883840d0752167c94b91a3018619641e281e7112e4b8c43d43db8dde149c3a341e784d6197c02191f903ce433c1c7816d20f1030e06185bd07522a1c8d188c324c2010c0e492bd07fe195c0ae433b81860cec46143d78c7a121419343d58cae3cba19dc5bd23460ca419d83c584ae47ec37890228677468c8fc8043220e10341d48a870b3e4a5c135865f03ce0e3c867833a8653010c9f983288777176c1ef850683cf010c00d8027014e44940e082a305b220b40f343a981863d521c7c043219e0b648c98b3b07ca48341ff432980864a4493081c301a2081c8038326863b0c74194415d9e5e0f92061c26b0cbe05741c080c307520e3a1d9c04f1df10ea615f8362871f167c94b85bd25fe40bc1c7828681870574135865f0026167c94b85bd25fe070c1c7825702ce030a1c7d1250f5a2682009c01327e50e06054833789da16f20aec82b0b3e4a5c135865f14a605741bf833686f3095c1c74337840e070a18ec379066e0c72192c0a9008647d4068415d8112010c05490cf010a09ac32f91a3070a0c94151815d06770ffc1c0432587fe23b4486833b064a24e43d68912871f47ec1b5827e870b095c8fd836b05050e062cf92970702095c2ce43818c36464c1f2437f81520aac3c891df0b790d8e43d85bc8607274c1814361809610cc94a876f01290d7634f83148337066c9c54357828e395a1a1cf2320820c52197c1730df21412193c3ff07c90c26446850b118d0c161bb9250851f26140a7828e857715642ed42b99c8645143b2827106b90ab601a8882851f4bfc85d42738852012c018884e84db012c8288575228909867bb88331dc9056e0ad850b242908b672390571cb106160c2809a843701dc72a41f990363c8c93441f58a3a144c79240099922391c7468d9300123b120f8c14d1cc107b609d8d7e83d736940998d2c83a3182c78b41cf811a1d9c3e8938b1e1d06be2128429194d0676103803f07f606ba0cdc7d10fda13320c9c59f0bba47ec29e86f10c8a3ea20b0c34d133e311207cc11501f105762de92ff22d903de20f85bb147e450a06bcc55188604d471f40d3807e04149d4931b02ce26ba028c3570571013602680050b3e01444df80f701ae01342cf8051137e03dc10485bd16160d1c13f92e5229a50e40694051809a0014028819d01af468c2cf85670b7e035c20f82b880a301440b0815d033905862cf80051d4a468c1ea819b01ee0fd420f85cd046622520aec005009a468c2cf85bf083e03ec6f981451d9d01460028ea5009a468c2cf81cf0326014454880f680a300142b385bf083e05840ae87651f6601420e7c19b033b2fe407b419b809a468c1ea859f0b7e16f4104841f150e0fdc06982170b15064e0028d668187030c095415d846605720b0ce091d9e3cfc1198a64823f001407d813b1b2903ee2b3808f009d0146028808f000a03ea084c04f1d9d03fe2b380d681f7013c08f40d7809e324a05cc159160d02661a6813919c1020e5358098809b01345fc8108809b001472f8005009a303a030c2bf24a1013603080d7000a020c0268f37000a428c11b85bd0da63a92026c04d000a0ecc2cf85ab0b8e159c4df8ea5046e3ee420b90510ea21d943b481eb0c9e1efc3b0913727460f7497780d9087a10ac8d387e30fce02e43fc85390a8d020e03080d707aa03fc80a80050b3e462435d86cd14d2275458d8a6c80c3001460780610106001425e803125ee) (q (ReplayFast.packedGroup 6 0xc4c32281a8851700ac00880bb1199059e00892e50a56059a0e6c2a70d9e19720b3ca53002200ac02e81f3022a059c05d92e503fe07320b3c03f2406022414582a7037a1e4430881278616059c093428b807e480c0e483530692009c367830b078a058c9e741cd80224b940e6828b052f249c39289488517045400892e5108904562cf85bf00221aa411c802b007e480c08d805d03e6102414584090056447c0088a8f007e11ac97281c310260a9c354805d03e62a1c9018a530b3e0a5c2de86bd0c7a229422683df12d604540e6860b289d0a5e015805d007e07cc08d92031f6201ea10cc96507590436155810d0532146c705410b84160a7c1ca810b05f9050624392d881870b247394015820600543728fb08057167c2df82bd14a600441638297018600ac0a081818b3e4a5c2de86cf0f550506240818104322a3c0a042bd80220a7c93082c7058a0a5c20e80c314a616f436786bd05790bde45a88f911e211fc47342eb924a24a4485847f116d0b4e16987210e4a255a169c9290e3224aa015c59f005616fa0bbc2f1047100ae16382eb00220a5c0618dd50812294c2cf85bd0d9e1af431e84810302140420b82d300560b6454781770f010b4e0618dd500220b1c14b85bd0d9e294c35e863d0902107416942ed902621140e142eb80220b1c14b80c31baa10742048a530b7a1b3c35e863d09020604280832f02da0b64169c29f24c20c9a164c8f304de240a0d5c1ab0e521c8c49441ab921e25240d5879c858f0044061826b0cbe0e142cf92972346294c2de83930d9e1af48c982bd8c7a120419340c38186441a155c3030a1e384a14bc297057a0b24163821926190a6628a850d1c11043628e8a150a223882061c0110b3e16f435e86c901860d1c08681c31232177c178827b0431030e00885bd0d9e1b2433e84090b3e030c9288681082e0dd414c87f70d52061c006812b02290a6600885bd0d92030c1c2925083571c942b9899a818716f400886c90a56030a0a0c4090d52428422684d307c9030e14c80110b7a1b3c364867d018606ac02c8e730282249c13b88f2835700442de859f01860a6416386c908120aac81b81ab059b2a044ce81cc855700442cf8299123208e47fe81b08533167c2de85df12324a5c00886bd0d9e1074529826b0726095c32f919307ae0b62145d39d272907360e6834d19d507de1b793a483af25144878949128e15ac3ce41ab8fee0b4c10c8fa903ae178a0c3c18711a5068646c827511a5067e42d874083231c8c38a8958830f09d413788d4818716f400882a5083a1b3c5388329004e030a0a0c3031c2605046a0415d86123a92092c03f1361030e02180d107fe4a444208ffd038200740ae40b7890a03b2053c0a7066a0cac48840a791d20c8447540138fee0bc401540118026017400880a706c600fc10582ed00f5029e009803f0022072401385bd25fe477c461405983221c9438b89588027004446181250b3e030c00882c70fee00ac17580a700b2102400991de80b304942cf80c300220b1c3fb802b05ee0b040538059030e166c14585df105602dc12f40a78b3e04940618011058e1fdc01582eb05f201647fb80a7063a3c8c3848b2c830f02244614125824a004402c8feb001a0ee2092c12500220cdc2de4135923241242ef41258022016441581a7036207dc295405980b200442de803f14a60aac461405980b2030c2cf81251ffa0bdc3fb82c900550496061801100b220ac2cf8125033e0e4441785bd0e5e0302092c01100b2049436091c3038504962d5801100b220ac2cf9297253a16ec581841d026a061c09283ff00361bfc1f241878e92150c1668307030104960d08125118501662cf9297018616f43608187007e017403d820b03f60c440d580590532412439791fa85331b042cf80590362412439691fa830f16f42cf80c30622061c14c872f0742246410c4299830e0c442de859f03621cb448c82988677192c49942998186086415e801114a60a644614187862216f4008818703620cde81781c2830f0c442de859f0e5a1cec48c85df034e030c0c39048862300444154135942204d2166c7450e921bc484942c78b5602fc516814b163d02de06187f70f5a3fdc6e38165096a02da155c0891f460a662cf92970d821ad43c883430b2d061e2cf801114a64a5c15587ad118605946e38123096e1a4c14c818712290aae20b93a4826b02fc52c8a2d026a3a9214ac63309150a4e25993f683f30b7c75241f38cda18ba0f6c1f90b35079e43091230e8106ae8e4933c832324a4387892c8197105c94b945906220d0a006c00d0af215d44a840c98c364d5c27e8918813b02743ca40c19232097c2ef40a787f63a9204bc48b0f9502063a486e9224500462cf929714a6004414982ab014e105c04080a90156030431e86f70bbe0d9c0d38f5481030044149859f252e025c02e911f014e105c9d282a30556010c0618a53078a032442d8f55020a0204065844f08d211141dd86750676040421284170356142429584390de21d043e887cf0bbe1a8c3dc8fb3047e066c9448c9722f6366208ac1ed1ced03260de802d081a16fa04bc0a70b3e105c00882a305560a4c94b80c314a603240c881150156030431e81a700b2025c2dd41918b3e10749bb85bb26c2016208aca5300220a4c2cf9297014e105c15583c50186) (ReplayFast.packedGroup 6 0x3c5a092c0af2355046e18c934d129504568a68fcb041a070a06fd2e50b3e26fc06c804d0022037c08a852b037904567858f1f195a303473982731e49037e00985bd25ca04542be80de822b167c22940dfa5fe4b942cf89bf0b7a070c3548a8f068a04a408a80df0f010456182813481bf069c4ef81ac81b34384009407d809e3b2a03cc01304120de42de87ad009a00442b3859f0b7e107c03c86a925fe04a40a6816280f3013c7614013a34601340088f11002216f400984fb07ea0cea009d1a3009a004400985bd0d9201e4796807d07ea2604788407d80fa16f400986c11fe101f606c807d009a0044788803f03b5036600885bd00261b242cf86670e5601f401f80d920ca24642ed853d0ac2071c01486b281b301f401f80110b7a004c39580790d82216c34181c705820afc29e850280fb0134008807907fa036203cc0110b7a004c36086c90b3e01e4397839f0bb647ec29e827b13a101e62d5804d002214842de80130d6a1b24363859f220e10341a1929700f2419412c8287040a247408a819280f3004c2cf9107081a468c02680110b7a1b0436480790dde176c29e934707f201a403e8ff1067501e6009804d002216f436486c701be081c9a3853d0fde085c4b780791d3d037e026801123460fe403480df067504560df80430672045206fc59f009a00442de80130d921ad41a186c70e6e23b4489892312620c7c7548ea50a163a6a03ec1c30d5242844b5864d03be1b7203cc14d1e31004e8d185ab009a0044290807d00f226dc00980b78b3e259494b933d02a5004e00885ab009a14842de807900fa26dc27d859f07f20494009896a80f301f400885bd00f2037c01f80b70235060e01181c681bf013400880790b5614842de807d09f6167c1fc89371266037c00988da81bf15dc788407980fa00442de859f12ca4a5c0d4803f040e2a1c03c8ad70bba14f40e040b783f60bc42cf81af068e25941d3407da3462fe40cc85ab009a004429085bd03ae037c01f8183225601f405b81db00ae4d742cf929727a5076e4b7853d0389060e00883f50022075c02685bd0306167c81b901b057e08e410b80c081bf075c026801101be16f20c1c1831245037e1fc892301be406c0c1c9370676060a0ebc04d0022075c03b8207268e070c29e881312de01a20ebc1990b3e4a5c2d5804d002214840d4825920720a1c0ed8953040a10420d4c01107f2013403481a90b7a406c19d41a98386204c4b54199809a00442de81992036167c0d4937703ae134426a8f17114649620ebc1a9009a00442de9377089e1a8c0e9cf0d1dfe066c78741a997f206a20e6c22f1ce506a60cc804d002216f40d4852b203601f40dec1ff052d06be2cf81c90a7a00ba0d4c0110b7a066480d859f04d6081c1fc81a9151a0964297810d131a177c4c189a7134a266434081e5063e264a0d4c0110332081c1fc804d0b7a406c034852b03fe269c2b989a4833b49441bb8375211506668d18287009a00442de80df00fa01ec00680b680f700fc409903725820bec03d411b807e167c2df86a92142103408d81df005d060e3928f2a82cf4b044e041639b0e04ec74d4153875605dc1d6414180923802092cf2b016f02dc72c41159d36052c68940fd835e31c204ec965252e0e8404e40df87f20366499892311b615d413c8e58817704e40a48cde816f181c3058f0481030534761407d9e163cac3048e7280f3468c008819c80d3013c763402180723402008c5ab002216f431f85530fde1a3c2cf88a5252e294c01082cb0dde072c2c2914d0ca24b0443b863c8043167c2a988a50fde4a5c8a88a5324a2014c3d2872f2872020410681cb090a0082015c965018100465fc859f002200ac88f803f00ba07cc97280bb00fa0bb4034817700f2081c10c40798b3e070c54786a9205e0d04235929d052646a48744069a5ca14cc01f920300ba07cc52980690df2058c03c863d09024cb203cc2a70d9e0d2c1b7815280d34b9429980690416081c271803f2406046c02e81f3223e0c6c529804d05b2121c1f280790b7a1b3c35e863d096202bc8d4846b054a06ac73982eb04ee0bda034c03f24060174529823903862a3c153807b02224c242438069028101f605d801125ca00ac297810d00fa05dc9a282070da20eb44818365043901f600892e501760434297802b007e480c02e81f300d60c6c529804d022a01f4493894905c202dc03c88bb01be25042de80d90d9e1af431e843b08fa1fa43c1819901f9037e1ef86ff10d606f40eb40b780224b9405d810d0a5e24c203ec07d057e0b3c05d802b00ba00fc0088a8f27d501f608a801125ca02ec086852f005600fc901811b00ba07cc88f8a530b56171c06f8207279e01f41f280790b7a1b3c35e863d015e02dc0c18645037a4bfc226812508d501f602e803f01c603ac03e83df0946251c4a489451206074c2b58643226d037e00880bb005600fc901811b00ba07cc529823903862a3c35482d9054e01ec06f83c50f01045600892e505d902ee015803f0022480c08d92e500ba07cc88f8a530176045423582ed021607340b38fb105b205b47dd80af0301059e37c817302c618f4240848c82c7167c35e830d05250456008802b007e480c08d92e500ba07cc529811502ce0e247d893cf0a5606a40e4828b004e058c98783c50d9e4a720d4c03f037a))))) (q (q (q (ReplayFast.packedGroup 6 0x36c1ff833a82ef0024094415b8b7a0024818817700b103861ff89a880a34c0c13f81910c2a27441ff931500a1008600485bd206200849bb801321fa1a442d09101072e4c0c0a080e11eae3d4465b8f4b183200c40c8824b03d20d82070c0090b7a40c40109377002643f43489101072e050422786a301c22db42f7819b1f1903867c8819b1f0d00860c0800902b6008400ac207002a03820d1c1c312de19640db415ba6060024010c0ed076617bc7c88cd71f0e3bf461f8021007210940a5815b0aea35841478dd281db3d5c7a88cb701da3b62010cf911f0e008477e41818b7a060400484fb033b40c405b419184fe49ac4b741818b7a0024818814102ef406c7a4903682bb3b4c2f68ed6828314ac4ce41298c0a17cc0278ef6824b17cc738411b995a3cc45188eca81bf182c2fa8f0901be3b5a07cc5f71f22335c7c38273187d03b62a08c18802b0e3402e90bd03e60052030c061132e3dba06fca6b196902de295802a814300147ab8f511faa32da04ec5ed0c0e399a034c60b132e17cc74340619eae32dc5188ed880a301a400280da809b0d7480280890831004e9c1937680230414a0640098b56167c0088013009a27542908009252e457402980af00a24b9403085bd0f5a3c0c7aa40618dde021c2cf852702e2423440d858080a3014c0098009002216ac02685210b3e4a5c8ae806100a214cc7aa817b03d90146004805322ea004c00885ab009a148402880611e5a167c05789d5010e4a5c8ae80f90b7a04541fb858b131208341d3897d0e4a3c5a030c59f0026002402980af002216ac0268521252e457412d89d5220e0604030809d08120282057c25d129502860be84830991027616c81cb0471018600991070812275400885ab009a148400481810b7a014c2cf8087252e457407c825b22ea05c41fb81150b16160c10680610df217642084061a3f6141c12e848303c5014e0098009002216ac02685210b3e0144029896500c24b9404e83a505e20ba40e1409d8b3e018400885ab009a1484004809d00a50186009859f0012014c4b289d5002216ac0268521010e4a5c8ae80f900a202dc03083a705e20bd490340798136068c0154061802216ac02685210026014c00480510b3e259494b817723ae0eb2029c013001200442d5804d0a42167c94b915d0b7a1a8c03092e513aa014c02b820f00f2085ca1c80a123961b0435a863d25fe1aa4226844f03a5014e00885ab009a14842de80610026167c004929713aa4b94832808722ba03e4028807900a63cb4057814111e623ac0ae837b06ad02be10b825b13aa02bc10681cb100e017c05083f71f4a160a057c217214250e47f34079802600442d5804d0a420024028806125ca3cb42cf85bd0d6a0d0c38285c700f223e447588fd11d223d417092d506b61a343f540798026002403080110b560134290805125ca046a030c5bd0026002400885ab009a14842cf929722ba01440308129021a0504297819d00f23cb41be897e80f3083c8838a8f024a1024166406180c216f4004801313aa167c00885ab009a1484043929722ba03e4028819d07ee07fc295899d039a260a030c125002500268d18008805706444a6870f12910026009859f034e00244b2804d002201842d5852100561bbc0578355074e0bc417482f30b164b0403c40af8dde167c94b896513aa441c2de81770302102406f83ad038649840e58483015e05b428081a501d9069e03080090b7a167c0d3872f0055069e2de800900c2167c0d3802a8353232c49b41a786d649420ccceb3289501fe922807e832f36cc2324193966e0bba0b1c6691511054e1218f7a826b0fcc10141298c1a4cf207ec4b1235103de044829081bf0ba435740d980620cb2065ceb3210502061f683ca80f343ec1fb4061802600242de8b0b068e01e2004d1a30026036401f820f0102002468d860e80130134008801301b202049db859f13ce083c30989d50b56148403085850aaa00240449146801316ac290841f0b761b3435d863d026226fc796803f00121d4422780f70706032c06f40f7859e0afc247914b14bd037e02c8f0b1c0a07d407e40cb883e16ec36685ab0a423ec407b81eb03a23952030c0130b3e107c2dd89e7276e04a4030917c8103004c06c820f0c2627542d5804d002214842cf80df026a4b9404086ef14962464060934d02a60f6c3a081e70d82032c7aa41539496004c972861313aa16ac02680110a42167c33b81630526054c065863c82c71cdc35a8fd92561054e9728b031ea90206026801101be04d497280811e5a3c3401c81cf1dfd02060408e8c819702c40654135809a004400980d9041e04d40a98f1702c6016434792f50dad058e0268011026a0b4c78b40fd9e1603f476541538026036410785bd151e4bfc54088cc826b037c00980d9041e00fc2cf914d2582071c0dc802f0af62c3a094c651041e45340cb903f05820afc4f8825f0af61782092c1150b79037e98180d9824a004c0fe80df01b23cb42cf802f0afe23b2092c12500260044903412581b2037c08dc0130b7a441c20f82170fde15ec79688ec81bf004c06c804d002227542d585210b3e0c6c2de89bf25ca1af497f929703020fdc06f81150b1607f409282a5023614cc0d58f1682372a646f3811a824b004c00883f70b1616ac026852108d604940e586f900b2) (ReplayFast.packedGroup 6 0x5ae6978f0d1b4e232474c4167867e51ea0a3c603005d0506294839b023628cc99d81b0805f3ce401793e2823f14a45b980c281a31bfca0c80d0823714a43658266805f046c06f83ed023e17ac0178140823f20cca0a411b828e046c2f58b17095a42e408f411b8236303c84387651dfe059c06f41138a520e6c365854303621d2417d811282cf500c799415d844a32c20a3ce07203242e4a154141821232d208dc0df07e646dc08d411f9e7a2c6c16d83bd1e75046e65781098866089207fc41b12ee12ac1cd8b73010103e61f68553220a24fa017c55310820cfc01740ed87da20cc9648eb30c761e7c221848b05860b3c0b580e1a3b2247206fce6b1eca180c79a40db908200ba061c6cb095a011c20d839b095628cc29481310e9206ec42d9003038d028613585b7095a1074534907e813b02045ad90b6803f00247b6401380263cd400980090be63d9a009c013003e02744ee9456813b007c009809d1d4a051c799409d8026007c050809d0bea051473040a1803e004c04e85ed027e051469b8b131e81027600481451e89007e00f80131c0d01ee7598b1080a34b3c37d86990831004e30580128043217c20c40138026008400f80510be61094288800900f627740048143083e04bc6c885e5080501ee63885bd0da601661198df08027144400f8705001217cc02c8c811bc6004c00281591cba48545f6807987e2473a02cc0510c0a013a028c5f30042007c0048dfd13ba050c74b40218be6007c0048e710012054c3028009004205147bf813f16263552010ce33162633f40a58e26803f007c79a860b003e014400485f300422b44741401f80b217d4028807b00f2027400f8ea50142030c82381491a09030e09c8d768143014403d8ea500b21b843828ad1046601dc20f800907f217044c5409d803e3a94800945a803f002400f8e5e80f301ec03c8ea500b201440f88ea515a2027203cc0510cbe01ec02c807915a2397a03cc5ed164601e204ec5ed029a3d0203ecb1d1f9d01e6382800900f2004a03dc5f300b300ac305800900b23cea03cd28104aa09441c9879480b3014403e80a1001201ec04e84250a22014403b800900b22b443028c3880b300e420f870508721f4c3b085bd0b822b44366867d22aa01e402c40a1801201ec2128511014102de616814d17f502860028c711aca40041198ea280fb002403e801f1ce102760048e7080fb014432f800900fa39c428880090c0a03a403b85ab07262b447e78c391efe125c794407d801201ee7298ad10c0a3bda028c07b0bea1c14028407b80f61c140048b29001901ee38280698b5602fc006406180123302028c65f001900ae0048f3a8043181443c401f8e0a1b4c4df8397217e4b3c8a68708802b012c12592ac802701a404e80131cc5003600a801f0b7a008436989631ce6003401f80090056083c82b8051000a046c1f893b3117d00ae00a801f0b7a008436989631ce600340048061223e028478b4021803e005400482631ce607fc29582c8803f003401f8015001216f4818807b0042041405b86d3147e34ec00f8058804316f4006807b007e002405b841f0da61b34010820f0b0a4c8c03e40218b7a02dc006807b002a00248188009005613549bb8020816f16f4006807b0012067203dc07b041e3f2c8a6816680f7406c03d407d934616fc2d08564804301a40ae809d1e9e32cc8e68e62802717d47a7400d802a16f4004826300261b4c06190b901da004c06190b9008616f436686d30d76005400482632062003403e80b70042007c8b5863d229e037a05bc0e100b101f685c86cd00fa036a006c0130186010c2de86d3002a0034010801f1a7500362de8015002600340049031016d003636986cd001240c406d84fb1fee003473640db8cfa0162061c5bd00261b3436986bb002a002413190310186036c023915326ee116c26a877d005639cc07c902f003e488431e8a85037615fc0e340f9834206c42a1820d0225036e2de80130da60054004826301b603b6739896300a223942fb824119ad03860d0820d1f95036e06185bd00261b4c0049031016e506c08a81f90c521c3c47e832b1241030e2de8013002a002413190310da6030c7398963030e23947fb913a81871b34369867d00b240bc7fb81c280fb13ec1ff81a88027004c00a800904c601f42de40b7822a016203ec009206214ac0ff81150056030a028ced91eae473465b4013802a002413185bd20620144009852b005639cc0ff82c880a3005400485bd206244ac05b8e7301f203b2010ca3f0156117448d80d0802b16f400a82091616184c0108d3b21c240bc021891b147d008600a82090c2616f497a80090042011c20e937725c235b483f845f022a457c5c340218b7a005410492ff1616002406d827f00a21854010912d10f63ac48d78400804300242de801501b6014410486a90c264bd497f85670d7a2c4c540802100fa04542c2858b0aa20f7c4fc863c8043001401040db84124bd41cb839d071a27440dc82690501014600a80090b7a40c408a81408043159c07f811f021100562de80090042107c36986cd02ee036c33e85bf0b4201441ce8015076603840d14051883e16fc2d086cd0cfa05dc369800926060ecc02880e19f3a03820bbc6d326ee116c85c91671a7640540adc2c503e621ec93040db8b7a056c27d801502ee)) (q (ReplayFast.packedGroup 6 0x17ec2ff8cbd106a330a0f3c87f26ed07960048f1283c738740048e1a83bf33040ebc009197d066e0cd87b083a33f3c1ce92e2839f17bc2f48ef48337197c0e98145039e066c0e881df1bf90746631842917a600c40048dfb0b2608d42fd881d03a237e20cdd10b072e1a8c54c819b16262cbc0eb419b800a12f46f389bb03c63b14227819a83af2c4c0eb41e3808602244dd80a902fe0c2c867875b2101075e0eb800903c604ec6ce41e382761f920ebc13b1b41073e0e781d703bf2c4c0edc5ef1bf1075e885839715321a540eb8aaf000a17bc76341d7a002410c92a41cf800a073c6fe800904b237ec2ff8dff073209f410485fb1bf1073e0d2910b072e073c54c92090d2a410c92a8ec883a7052c68f41d1847e0b920e7d00102ca41a476441cd8b2608d41728429006251e20d1c5bd04123c1a092c2a5137604944d786230f220c2c3678350824b0a9419240a38e0a037a01ec425014500ae0e681a3007a00ac0048124839b397c015c03d0c1600f42fa802b034506be1f981ae83833fac8a68845256d06be107879f0b1645343d089f0834706bc73781a30bfe00f20d7c1a30c1600f20d1ce5f1e72180401e4181800a328a080c0051d8102660028ca480a7001472d85fb1cb100f60298101007a00248ba8cc31ce605447ba403d830200f408085ab017e002402981bd013206820c0c053020200f42d580bf03020264004819c813301740f98527013106762fb8222830300f4080816f801217dc034415d882a39c20a3c5c7028d04060808e6f020206bc01e41478bf60702080c03d033a180c01ec03d1cbd02661f8871f020243fa01ec053007a45d404c8cae8203121c24085510201026600480988203155c44e833d164d00f672f8f3d00a645d4657803d0133054479d403d9e72057402993e522ea00f41cd8b030d96051a01ecea513d60264080803d0989057679c805327ca27ac0ae813b1b6105760ae8a9b1dfd05768ba8cae828f3d0c7308f01196210bc0ae40c1a11e0302089c0051e1901a60028f1480a7037c034911f0226014c72a80050225014e82b8053223e182400285f71e51044e72f806901be415c0a3406981be01a40d181131ce648ac02b8e69029622ac68341138226037c03481a3030200142d580bf02de416478b416f80ae0fc4759816e8303014c0c08196834701a408980df00a60684a3f80050c123c42034c113034601a2051c4290145068e06f85ab017e041682c800c80d3044c03481cd1cd206f40a58d07007a04140d141cd80d2044c06f80530343264473640d38bee3b82034c11301be014c03480d3032f17dc0c5cd4b02963d7a069c0d30ff605662fb8d648227397c0ac811324ea36ac15b818180ae22aa0acc0df028f051c2f88f368227037c0898e5e82a3091421a8599045e0a2440e87710341051e0298f3a822732bc0298f3b239a3b3206fc0df005e39ba07fd0d70b71037e07f80df0302051c01781cd037a044c6ed811b2786426c0a0c13f1a0d046e0a28e688227044c212811b028205440c58159013e018c759813f1a0604bc02181971ae9062e212843882b31f443b3813f169a2ea40978189178d05066eb843918e20cc43e8411b8226046c0eb81d318f22f9c0ac9214823710946eb81d11bb9044e2898dda81ff073c0e68147005e197c73981db0226027c72586cb073614a415980ff0185044e08d8a330ca61b2c1cd85290e8a0acc0c58141022606b42a190d5061e48e433d845d249644248c992a31161076e0e78147005e39a432f81db0296341a0edcab1027635e404480a9273a4c620ebc09f1c95074e725850b084a074601c8c710b6634020e7c181005e06f20e6c181005e06ba0d5c5fb03550706736925b1ce1051e01781470381071e6ed8be501ea341a0e0c1bb1cbe392c0de8bf7278506fe33583e8837b001472a41bb9c7e05347344147805e037c04f81471cbe17ec73682351f721d9c3e881b703764ae462f41bb846a3ee43b28fb31bb64e1c5f241b7800a01e472a4147828e00bc73980df030210940d782351f721d9c01c8529013e2f945958c76835f17ec0028e5503571ed47364181805e397a0a3c0df005e051c11a8fb90ece1f449c58e68828f07c471f402f805e051c0c08ede835303d468f418b8a521b2c1cd81ad0a861d141bb818a834b3acc5764189895e06220c0c6030301065e0549449032d06060178ecd028f069434381a9028e06040d280df03562f742898425158906ae025856d1c35051e06f8147030206940d48f73013e001429481af03563ab4365839b11be1d140d881ad02260ddc1c392b2835710946108035035506be29484251816012c4629289089e28cc756823713fe20949aa41ab809608dc04691450eca09c427f41a98352083c0c081a5007e00149918f12835306040d293be834f064492d8f70834b180c0c04189831241320c0c1811e71062688c818902fd068e10788be8303027c657810901bd051e01781471dbe051c0c08f5c834300047e941818302051c0d0809f01be32fc1398c20834306040a3819d8322182403c8f6a83033ce40a3c603005e3b34799809f195e037c1d88433092a164c118824121ca001c4a1402f8302051c0178191800a3c4a0c3c5131c35036e2a980da8303060401781470bee0fb402383d101f23dc20c0c02f028e4efa0bbc61f0561) (q (ReplayFast.packedGroup 6 0x287401880051e3a329420a8599049617bc78d881d1e32011c104841d046616f42df8d6d1d361b2408a85a1170d005600a805b0cbe024c07a8cb9083632fc25690b914d2283c108916b16d2058207ac05b002a024c32f815b095203d47b8937720522d445ad40f580622fdc0f890b90bde4c046a380f51c3107c625485251ae60284358415b8126197c7af842902b617bc7ad41878bde3df20adc04703e246740c340939012197c0ad825b082a024c11a85fb02aa38ca049c4a90836012c21483ed07c608d472187651f66033c049823f029e17fc8148f750832148c82e86f304021c3212dc415138a12a4292841b009610a42d583ed046a390c3b28fb30126053c82f902908321a5c2d483cf0aa2493a11cc169264d005602d801504720604122c005082a3c5211cc11303cf08840c8401580b6197c00a880903ce10542fd8bf71ed9079e65c815b882a3d7a00ac01503ce056a0dfc66d037d079e4ee81e703ff38bc7b841e793ba106c36583990566086484d8081095605de62c8d4882b73d740bb803d03ce056c21c41e78a120c240ff83970d921d2442d90be82b7079c1224015802a106c0ad92e104333dac2f78f7083cf1f4c3b087cf1f6600c440b415ba17202840ad85bc802b00f400a8187830e3ab200ac41d25c200f412281e7061210e43e7818f1f66005471341e7883a08e428481ff07462dcc9bb85bd21fa079c360821922d5091666485ef1989090e3b487610eca3ecc02588fb230108e6018841d007a10e43e9876126ee16f487e800d22aa1b042d085a303e618f40f38219888e25c20e3d1130e021b241a741879f06331c01891308263137c0f98130817302e44ec40ed9b7a04cc6a440a7830e3d9202dc05b17ca016c0de80a700b6392a053c05b014e03b441980090f9239b20bfd38b02fd03b60d080ed0432036c1f692c9252642dc08781c7088620bc32388ba81db0684031922f01d908760048e6e843314646ed40a780b6029c101420b8aa60cfc2ed86ef01bd080e0a28dda814f029c0e6c13b1af105fe0ae8e8081b7502473740a7814e00240bf8203039a0cfc1f680da840700244f581fd9ce617fc73741cd9d0217ec73f417f801205fc271815d18fd05fe271815d0062142c212814b25b62a7c68680ef02fe49ea0aec5ff01bd029e0538c7702ba39ba053c41d25c2068202dc05b014e066e0028c06814f066c02d80a6833f03545eb4185883a3acc0f34123824604de0048c20824717ec0b38c1e814f197c05381231846059c4c38c208247002461140f78d92067c1a940b382962eba054c0b31739029e05385e901523082059ca4928b902a62f7841d02964b845da40a78bd230849498eba80b7066c0e6820303fa197c053865f03fa080c05480b300b612f4075c06308de1e02059c5e903fa080c054865f00b63acc04380b3019b051470d40b3897a4bfc10540a98bd2197c0fe820300b612f429683090b8e02a408788bb004a12f432f805b02ee0862054c063140620bc043804527fa00b4059818501d602a2059c17501ed016e9738fcf058612f42e3900124aa018c604805b016617a406640b380c6021c96483eb07da49ac1d787a30c6e12ec20c80b3079200b2066c4bd0b8e4b9c7e7900100c6302492a805b0586122c22193771b7a04dc6a4405b85820b0c0318eb3010e0a848408123019a4b241f583c707da016a091d0810245016e93587a300b5048e02286ff091600b422f82a325a1029e2f480a681ef018c80f80f7024602a696483eb07da0eba053c0a9014d084e0978dbc841b0fb496480eb136a155c75990b7041a110c10991b9091508662f782179a8e04fc70c420d87da42dc528858a814f029c25e882a809b0c5434e804c8153029c25e80a91ea9082e20e870b06be0b748664123808a3fd422f848a8153011405385c7097a02a48ce90a68153407c054806301ee01141d7931507d63fd41e3845f09160b3c0ba84b90245029e8008063181240147e7839d014e0b7a100c3ed090e08042c382850aae3fe2101c5e9040607f4106820b0bde32f2106c20b07da454c65f420b8062109c2cc824b103a08cc16f42038bd2080c35885ef0be64b947b7420383fa197c25e81f082ef0fb420e90b7233a4a4c0bb800f16e231820fec5e903c6064420e8aea83f3105465141e3800a281a0e6c1cd03fa078c0fc41fd839a4c7c0e681e3023107b600281e483c7197c0f180691f9e400425e83931ac9078e32f81df90ea42a402f925f263e09640ef81e317060d6489241e38bf600142ff8f2a83bf00148348165263e002409d8da8839b066c0ef81cd03c6271425e865f00d207b40f8d2e10816453c10483ed148e1e7c5898b0b2142045c1f2865b2149078e7b881e30c0a3dd497281ed829a3aba0f1c047000a3c548ce8f6c82cf07b40b341cd801200140f181cd03fa3dac0f88f1283fb00240fd800903fa00c42148f651696142c09d814b153e36f46a4823302423ab20fec00913d64fc20fdc6051ee507362fd81cd029a00c409d84290b2608d440e823f06b23aac6dd81210296351a0b3c3ed07c6059a0f6c3ed127e154c1f18487067e2294100858683bf066c0f681de83eb32f46518a0f02cf0fb441a816683c707d40a281e283eb07d40fcc1451c3907d608c81450bf638640f8c3ed0aa608242c341ed8cbe33040c081eb941e) (ReplayFast.packedGroup 6 0x540408f5f1982013c2b383c1028a012c13682ad019e08fc09480851c76055c02c4085809e052c13681951a9608cc30280a50ff63dd2040c4070029016e261915a8053053c07792ca8033089c00ac01517ca0054725805b002a006401481bd001239bc32f84ad010200240ae40819d66018c20d80870b9a495450985d710ed016e014801500b6197c0028aa91cba17a472d862d26ed016e32f8015003200a402d8eb300c612b4023808721724ddc53492210ba64964a2481dd05860b3c07280e080b72fdc03f4019802a00a400c805a80e717ec63e4019801239bc0de865f2786106c444893f07da003c00c866d079a2c0407c405b802a31dc00a8029000a016c0d084ad0cbe159c5fb8aa715522a9472e8e5b14d208441268f2d1c85016e002924517ee3952014c01500b639a200ac029002a2ffa038d2e7012500a600a8029033501960028c0a8053005432f81230cbe016c00a8c1b00ca00a40388b96805330840148b97033e308a014c073172e4b9c014407381362e5a032c01500b6306c0328c23085242e45fb8073006e023c61085ef13ba1664054407397ee3af2032c015082a308a022ca39012900b60048f5c802f0c5ca0092cc802b00b40028ec1002a4c7c00b402d802a005c02d865f013a00b402280490226019400289c8808b0124002812f1b4d00b632f805b002a005c04e802d001209647f180731d660114040813f010a01946a4408582863ab4090873881033acc03180870012389420d84af00ca496465585a5095a2344098945509b101160628801069a01146348cfa808b3acc031804508c64cd441e8ff503ee0da405592a30d7e0d3a039ceb3010e00247ae841b1602445a016c015002e197c02d809d00e600b4419808100ca17ec10b4081906617ec70c812f1b7500b62fd830900620984212802c80e702042fd808704b23f8c0bd88330bfe36ec7b7813900e60212040c8330101027698f887507fa42a4007931f1ff6044a00bc017002a002476f809d002e325411a81551be9027600b8c9500b6005400b8edb00123b7c11a84290062390c2ff8ee30a52027200bc01500b6005c0618049000a050c09f812f02d503b600280e78bf63c42061c05b002a005c0028ca3002a016c00b800500123c4c11a84291c8600140188a9f0bfe142478b809d8746090a00bc0090cbe005c0f58cbe802f197c0b38017013a00240618f6b1c3605540c7813f0c0a4a9c6a48f730a12118c11986848187197c0b385fb1c32013611a8154802f197c0b38009013a005c65f800902ce3dac02682331d5a029c0fd404d80122d2c5a48b45095a10a47b5841b1c8603643b28605016a3ecc7b980ed212e030c0a7804c814f0e5c08f40178cbe059c04e80170bf6197c0b3800503ea012c214803116822cf42c98235225e20748a280d90492091c17180f11f85005e2fd8167002e085204ec0091eba02062fd8f5a80cb118c20d84af11921f7a026c4af01124c9c7f9804d01620b448484017895a011c25485251ae6059c1d183bf0dde4f84240925710b6060c509401580b6197c00a80171db6029c0808ee1010200140d283ff136a4b2404e841f01ce04543698df501ea12bc0328b80822b0ffc20f89b5010e076c07a84af0bca106408781a90b461e8c2af829b02b503d60978d9681cf107c04384a9090210643d1916b1fc61b3427b84dc813b0274040c0050102024e1ff8092814f3b8476d80a701ce004c82c8ee281cf107c2f98ee30d8e4802053cad1013b3b7c06a8df481034b9c04089c31d1a04e46c940939f9e26d496482c30582455a040c3970a4a48b2012c5290746018c9738fcf181219ec88a4017802a016c0128ee1192a020400b89dd1db5020604281431be9009600a8ee1004a016c00a8edb07fe197c0e7808115ce0412040c1cf020a073c20f852501022bbc9d38e41201a49f2040c525095227d4254841f1ae6217c4318418804b197c02d80151dc23b6c0128081020a2b9c1048b0b0b7a40bc7a4887a810348ac006841f09524e9c8c7845d0412304c2df4025992a005e20a8ede802b016c00a801702260094110804900d2001406a8f12804b08840028f1503c642e41048333069a00142f48d32802f005402d865f0126005c040809d004a01c675980a0804b00c401480e700c6021c0538439153e1f4c3b090b9004a01c402381e905aa03cc0ba8115152e0faa073c4272885027604082190836021c25492591d6648842d084a91d66018c0439255105e1e8c1f5848109ee174c36684d681033acc04383ed010202744da92c924b2154407380f482b7257c2e8895c81cf021c759808124b20fb44da85510aae4b2404e841b090e16a42e781ff0a463fe459340178126197c2d58bf70062005c01485e914863d9c2128513005b08d454f40178b56018c04384a924b2011c417817d02f642e400b83eb075e14ec45c802c802f05ec256804708363acc0318087090213dc0739449002d00a60238eb300c6021c7e78c0924aa20bc16182c1040a04541f583af0f4649ac01692590052077208ac449178903d62d4863316dd026e1f689b50aa2021c759808124b24b249738fcf05860a542d440939d66197c35c81d10126026c02381850f0220ac417839302f205d46c6918c8137061c7c140939eba018c949820d0135005602d80150126060412281e68127)))) (q (q (ReplayFast.packedGroup 6 0x3d9c4368237084a31c200cc017001200646f38196803300240ac4013803a006400b8015002627745d04013802e004c0148c1a8027005c0cd801d0032005c00a8013004a002401e4025804a00f68008194804b27748008025072e071c027856707820ffc07b8b6700d900966f380b31835004e32f8015002e006400e8025007a0654573922b002500f61e092e7263e0202012c019002a00f498f8024807b006400b80150cbe02145e38407027630b200ec67f002e00740a18bd6805b159c0274029828a2f5a012c0090329007600c80150cbe00740128029005a270c0ca402d8782107c6a284af1d7e0032009c3c100263092014c025003a006400b801500522efc75488e3084a12840048bfb0b32209c3ba802d1722092c8bd402d801241645688a208053005c44c4025803a12a4292867f004a05a47cd8238804b005400c8055003a006400b8015004a04e45e740258012009429282330952107c1e0804f16b213742b3912b07fe2602012c41f010e4b9c442842d055e45841ba870b20a61bf200ec01d0032005401281950032400400b801500aa0192012c015002e006400e8025002e203a012c0551855007600c8017002a00743bf88bd043d0076004804f0bde02da00ccbe5002f007400c81fd0032007438280df0032005400e8017089e39bc11a8750802f005c01684a90a4635cc37783bf0032005400e809f004a001401480530902197c26d86c30d6e016a014c4a90a4635cc37783bf0cbe136c36180671cb631d40268048804b1c1400c801d01be005400e8019013e005c32f8029089e00941df8443095214a46b986ef20b61bd401e86c3018100f622189eb0dde2c0c39f83a10ca6423c0644025a5e2027c1e08059004900a600c8017146638fc294865f00521b0c35b802d077e1bbc4f58655007a01c400280ba80cf12042a99076807b416c0b685290caa1bbc37a93a7081624648409436805b006400e80da805314a426d40258ffa01d2010c41f095e00849cf401d8032002473880190996005e00c8017040639a200bc0191cd2007400c8015006a0f040a68e3f002e05fc3e887b902760f0c6bc844f1376115a00bc019002a007400b8e730782004a00ec0191cd2052c6838de70399005e00b8019037639a40a587fb1a0d005e00c80a3037a005400c809f0a4e005c1cd8c77035a00a40d84017802a006404f8017003a511c73c401d8bd20f04738845713d64bc402c80d6802f00646f380171cf204ec6c040179bce005400c82350782027c71f85e91ce21bbc29384210cbe21442fd80171cda154c32a861721ba17842ed903b0902423c97a813c803300f401680150cbe0064012801d20b20f04009818d083e14c403387d1247e1eca033d2b91ed100960048025009200145688f1520b200142f785f31e55009600e8009004a416405280671c66181471d4067801200740129059014a17cc70f40258782004c82c807d1c3d0076012801d00ce00142de813f0da6050c6894067883e021c002870b203e2a4c09781431b0d0096254841f001200740248885085a1494157916120a6135c12a8afd04c900760048eb3083e021c25484190e1633cc2de90591a761aa424080fd09aa2c8200cc03d005a005401a865f003200740028025044e3c8495c87d10f7204fc0a18d330f8e3ab2012c65f002a00b401e8019003a089c0128067025e4ae43e8813f02863ab40458ce9072604746ae8259036a0662045c0351861019e01e802d002a197c033813f1ab1019e7c483c100ce09647f1812f1b96032c0ba845d012d019e2f78f8e804b3acc0a18ead004a31a4104839301e646341288066804b050c5898eac803b00741138190803b089c00e83c10116386a00ec01d1c36270c98f80251b7a04cc6af85f31ab9007600e8e1a81174c7c049401d808608240318fcf020e0e7415180d105fa3adc9644019802a001400c82271e25006600e803d0032022c031846f18d1022e00c801d007a407c109401d807a00b400a865f190a12a40b88525227e0abc917916126de0954007801d224a0b641ce891f248100f601680150cbe022c0ca804f001200f404a809b080e31b42de81430da6323a04dc009006a012c15690970e9a053c1e19059013615b405c904d0bde058c67e80bd25b5026e00485ef013902560828194811700b400a804f032a2d642b383c107fe0bb419d40718902016e31e908f0575016621480350f761ee43e98b57165500b600a865f00b200241138195005a077c00480cc805b089c016405980b2006400a80350cbe02540a5809b00b601c46a58119011605140a98e2d271630c43e8408b99ce022a038c05b000a01c478a40a58782024a04ec6051f21016e04e8035084e051405280a90156016c3e840ab8bde103a02dc3b10f72016a054c1450092339c27c40a5813a01c40f1405b80b60f0a038c071013b2b4404581a30185026e04d809480e30f04038409b828a386c0028f1320024fc204acf5d1ebe044c04a80350136027405480a50fa21ee409f80ab01861f1c97285f31aad030e1c0882a81573d543e38780815317bc71140a58bde4ae47bb409d813602541e082b5075e33cc0e2804301d5026e104809b034613c204dc09b25ca17cc7b0409b9b6e04e47534095800a02540e88f1c812b00140428ad10bde3c62042c3c125ce0206568809280b3) (ReplayFast.packedGroup 6 0x2401740118bee0084009801100ee046c00e40218bee0044009801900520fc400e85f300ae06fc097801500ee021c2d580bf1af239cc3638021028100a62fb80050026086c008401f8026006410786770b150076009801100ee00ac27a4011803a00440168018803b17dc00e40198032007c00c8029002a002400980770c1239c2017ca1f002500a600c8025801a018400a40198bee006400a8009034100760068c768033004c03b8407002601dc008c019001b0054009800d000a004400480791e29003600a80090022088c0088015001200340a28f5f003a004400a80090c0a0092006c029002a00240088013001a00ac6f1400d802601740088015001200340178015002200240c5402fa66e3872006c011002a002470e8015011e16ac05f9059009a0032014c01500120044034401d803e00460a88013003a00440db401d8f16004604780290ace013c00e8013002a00a49db80108053014c0144011831a00542d580bf0022004c0a2814303aa078457b81251d2100a60088b2e803b00a40248013005e01e400e402f805e014e0478406805f00446fa8029811e004c01584070052005400880130056081c00484eb005e074a014c015002600ac1039219011e16ac05f800d002a004c0158207243200242758b6d011e00a4026c0130056017485e810303e6004c85e8015040e00fc2d580bf138207149b1802700463ec41c6817304fa0a7441f401f803e0052020c053002900d60028035002900f6026801480530044009802b000a101c7604015807a00a42fb8015034e004a01ec015277e00a600a8e6f0052153c0094029802a004476f4015802600f403c8029000a004c8d98015194500f601e802923e2004c8d98015197900f60148013236600541138c768053180c00880150026006403b8e4a802b10a41128013002a06ac1138013002a0044014925b0da900560de8227002900be0088ae5002500a6008828c8033004464a4015800a3b04008c019001200440178040802300a4009801100562a0c00c8009002a0fbc02e884107ca06fc243803d26ba0b644598176807b0064014803d03ad01060098019005200f4004871a802b0054014c01300524844301801300520064008925b00e600f600c8009002600f4020925b277e0064008803d0439010600a803d8c0600f40098011028e006201ec005085200441128e548053004400286031ca900460098799002100560f680188023001400c81e500262cdc03b801900b60044014801502ce2c4c002814b189100560098b37002200a425e82070bf601dc0028ca9002a49fa014c05b0026081c00885fb166e01dc00c8029007a496c93f8041198900f600985fb002201dc04c8829000a32a2014c077026a286401d8cc48023004c3cc805b002600a40028429166e006408c8135002100a602d8013166e00640148207007a49fc0208014807b004c1038005085217ec02d8593046a016478c8b13035e34c4127803728f100a600987990079005600a8028808301741f783e501c6229c2ac81bf0836474c2569375022223440119332802301041038819145e004411f825704a6070408590e31452164c11a80371039016e00987990bf60014009801900b63a7c09a80dc80b7053408980598026001441480e6807b004c00c813501d900ee103882900822064053825704a6241c08590e2806714a40324019807a01a400283c1006600ec02c8013006600ec00c8b0d032500ce02d803d0065019620d84af14b648f467291df26c2245202dc03d1e2600f4009807703f100f600989170033001400c803c80670f0402c4019800a00640198013078201dc02cc5f70bd2016472d4033803200cc089403d80323c52019c03d002600ac019805b22ce004a02dc013007a51b40154059802617dc2f7822c807b006408c4033803201a400c8191000a00640fc401d8bee122200cc033003a00ec7b88033003a0064248803ba23e004a00cc013223e00f400c8033003a3e0c01d8186807b004c019801d007a051488f8e36807b004c88f8145003200cc00e87dd007747440094019803200ce00983ef00ba00ac7e490712186229c7ce915f25f9007600e80130066474401d4033802600742f491d1028a290a014c05d07de43aa00ec01300ba180c2d580190a8a01fa00cc01307de01745418207232e00561f7805d07ca12040df804125fa0b9c0e180c7022d004e00980150c0600640c8801900b200f200cc01d0032308200bc1ef002d006600e80190026005465f8429230e1dc43b391628033007400c80630052222400993bf002900a6009801500320074135928307da494a00ec019083a0024009801525c2067200cc0131dbe002400980d30029005e01988308027005c3018012802f006400b81368033005c00e8c22802f005c00c804b00520ae200cc0170c060062017c26b0c1600ba00cc01900b6005a00ec5e900320074610405b84d61a1a00cc0090032308c02cc5f70025014e0048f5e809b002470e4019802e00640b7403d800a00d60048f148033005c00e80190c160024012d0591ee9006600b80190bee0092014c035085209bc13a84f31fd900960748009045e3d7c0a58b4f01b2330200cc01d002e006411780090ea2113c353818a803b17dc00b4019803a0064031846f1ea9006600c801d802e17dc004801705be)) (q (ReplayFast.packedGroup 6 0x2840324017802e00ac01380108057054400c402781f6016a00bc02300a6092c00c8017003f000403240198046014a00bc00900a6005c0a58013001610d400c805b002201e405040178012002c016801700a5006601b8fed14c61dc43dc823c80170084015800b003e253c02d400b803e00642e3800b00ca016c010832329010066032801900a5007e010802b040e01e402a806504d6197c1e080b51fca02e40ec83f500ba42f49a3802703723ec41c6827d06e63fcc1a6400b8056007c0264007803a014c003800b0072019401d80d5001900ee03d8079007601fc02a805b2172015c099807d095e0594038403b80aa016c85c814900ad00e6005803913ba00340a1807e8073002c003805315a200b491585ed0081002e00580b30019002e003801300ee0084029800b00ca053403f80390076009416b802d02962c4c02b403ba00200d609d807c8017004c0038077004201ec0298ad1005a002c119807f0072101401a80248073125424d8061213a01f201ac3931f9d002e0038ad1002601dc03d814d00fe0e5c005915307261a82005c3ff029625f402b8a990ff6010417683710e25001e00880530bd6021c03d807900a6019401a800b26ee299c0098007028a0032003c01100560084018822f05124bdc3af876b0ea63f3400381b300de07a44f6400b806a0194008807b00f2014c005800d26ee051400992210bea4484020400b80c200d4032801100f601e4029802b00424ddc0058013217248844df8057029201fa005c22f006210c424a916525ee002c88d4035806a00ec0298011045e003402d803925ee1dac3a9925d05fe3c0c097807c8077004401a800d00b6014c03080b3007a00ec01f8039041e08bc97b876b0ea649dc7e6403d8022016c02980210862003401c83b1045e4bdc8b2876b09421d4c03e925d05fe48e4054403580b6019400880530056008401a8061007a10c401c83b1045e4bdc8b2876b09421d4c03e8f2724b900f602d83b100a6019401a8061086200ac0108011002612548b2403580a600d4008403b8be200b201ac05b007208bc97b876b0ea6497417f8035138e01f201ac13900fe4b94019c5f50081008e0418019804616ac0538018804708d40118033008a0084009804b0062390c3b587690ece1ea43b0803b00c200d4016809b0bf21a8c3458040806b00f401a801904d616dc2b380b6807708d472187690ec21dac3a987a90eca00c4025803d006a164c00c826b0b6e4df40128167005a026c04a86a50d5602ea011c033003209ac2db8045008e008411a85931c861dac3b287530076018429292bf0fe6008c18981c880771efc7d98021009601e400c84ad083610cc4ec898f029e01f49938089095e3fcc17f80b10452424400580250eee13bc1ec4033808a006401980190026026401685ab0bf201040a5809700ad00ce04c802d00f2081c13585b7007601fc2fc8041006604e403e40bb9f66430409d89d900160edc1da815f0c3a08a2053c0111536009430080410416029a05bc167167e0092022c00d008a02ce0a28012808b003400c812f00fa0114054c13f00ad026e2c980fe8033016c00c80828123386c0a28f5c8107002403240198106006402a80110056008442a802d0aa600e497687651f66090404d929f029e43e405b40198072006400680a900224bb43b587650ea63ecc11d822504823eb48f2843305fe001c0978061012208ac03e40a98b5602a204dc26b0b56026a04ec7750139020e02d80250106016c00480a88007000c06f409d8762434200cc00900b6019402b809d016602b400c80b98296004a00cc06b00320d3205bc601008102ce02b80b302120182059c0ad00aa0042056c13f001902ae135809a813b016c04e80a9002229ac01240a9811e0652053c5fd0059000e04d8002813b0274010925b00ca00b4052c5fd00210276047819500b5026e30080de813304d40154097874609ac32f8207145e1db45398ada812b00c435680fe812712bc044841910be0aa2022c41b08e500be20585a70b4a43341e940038bf200ba000c435049602b411a800300020112002c13f0009022e23088d080e3049c987912501e5007e00f85eb00e100160028ae2810b00141c54081800a504203fc0051d4901f60028daa80f7001458b4079800a2c6a03ac00514fd01ce0028f4c80e3001460a406d800a383a034c0051a79019e0028e6480cb001479c4061800a3cd202dc0051d9901660028d4080af001469a4053800a3cea026c005182d01260028e128083001479e403d800a2c5201ac005163100be0028e62805b001479b4029800a3832012c0051dfd00860028c0e803f00145f1401d800a32ba00cc52509524c3c0b490de802b4c843e2877523b5004e0028f328023001472f400d9c0e00160128145000a00440204005802200540048005003a01ec0098057004a00642d580bf00420fc44da8557001a20449e3812f1b7d003600e8013003200841f892c9003e1bfc0128011136a155c006826b002a107c0048d4b025a36fc30584af1eea1b1c01481751701007e00a80090022008400f84710019007e00a85ab017e00740088009000a01ec00c801307e226d42a880872592120400f85d280533f8c1b6812a804b0034009826b0056004401e4021802200d200ec0110049003600a8011001239c4008800d002a) (q (ReplayFast.packedGroup 5 0x82007c08100130024012800b0036016c00780290001003e008802d0bfa008a002c0050019000e0018073001e00ca004c001002200ec006800500620074046876b0ea6002400d805b21460024021802300f601e40168601008200bc01b801720f6004c11f8027039618d48f3401d8012007201dc019007300040118011001202aa00ac01b00b5003e0078014803b003c00e4003801e000a01bc00f014500ce00780de802702bc009402ba052235a014c8330025009e8df80128037004c007809e80230044007c027001e04bc006400f8002004c013826b0cbe42a400d800f027204cc03f807900ae475c0839272804f01f400980010c42000401b80290066009c015403380260024135865f00ee01d46428a9d00b500ae0008009005600cc09f803d00b100ce0198cf8805300040048033005600e4014803b19f204fc01ec5f900d100ee09f80588053012401485f900d900e60098037006600ac03b901f0a5e04343d3403780264c7c0004027a172009a019c0010602004a015c01304d6197c000825906b246c4141402780b6089c011c0830001007e84e80128033004c000920b003248bc02f806302e222a48318527241d006602080830c020042003c06b021d00160108013010e001c00c8001001246cc042805b0046001403c801e800b06340024023869a015a00fc08b0836169452e401d845e009a00cc0010042001c00980092366016c23180b2800f004c0038001001246cc02d4007800e4c4c0164007a6ee01940098077014900060008006802f458400940158c0e17e4033401380020072005c0010012001a000c0230002008400580570032023c00a807d0276004c85c805b0a82013a00ac001003e002c02b8de7001a01e403d8017028a004c20f809280030064015805b00020054032402b8046002c02b820721da2a3c03f4027846a019a011c01902a2004200fc0210032007c00c8023004e171c02d841d2172018403d807906be00d422f80890c620104537852b00a233da011c01902a200640158033004600dc734403382a239aa015c023003200ac01980390a8243b47b181a31d5100e67ac813b1b7100ce01183b1009600640198037230a36da01ac035002500ce0158023003200cc01bc4350b32027488640338a8243b47ad81a31d4d00ae015805500c900ae00c802300020242011c01902a2008a013c00b00ad008e0058057011e008c33f8027001a04bc0c4807c804f004402a89dd00c9008e8768018802b415c016802300a6447c00a80248017002c056401780ca008c0008052801702e400c800b009600dc00b80110a7e01949158032802f01e400b80190002) (ReplayFast.packedGroup 2 0x8039003e00d2000c001000a00240038003002222d2001c00f001900060058015000200640058bf700050006002800100f601e40158017204d001600980050032002c0014013801600540099026802300441188022802f01ac1fe401387e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34826 : (runProg 6 (evenMask 217) (s34826,get4 s34826 0) p34826).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1049 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5887 := (m.poolC false [9] [24, 58] 1 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [24, 58] 0 1 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5938 := (m.poolC false [51] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [24, 58] 0 1 (by decide))
  have Z5951 := (m.poolC false [63] [24, 58] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [24] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [58] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 43] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6467 := (m.poolC false [23, 43] [58] 0 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 43] [58] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 51] [58] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 46] [24] 0 0 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6659 := (m.poolC false [45, 51] [58] 0 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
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
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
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
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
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
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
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
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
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
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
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
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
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
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h14 h21 h36 h38 h44 h56 h72 h82 h85 h86 h103 h104 h108 h114
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u70 := (R u6 Z247 6)
  have u78 := (R u14 Z671 14)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s34826 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3786,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1022,Z6124,Z1022,Z1022⟩,⟨(R u37 Z1878 37),Z6842,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R u56 Z2874 56),(R Z7453 u104 104),(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z191,Z4198,Z191,Z191⟩,⟨(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R Z6321 u44 44) u108 108),(R (R (R Z1250 u72 72) u86 86) u120 120),(R (R (R Z1250 u72 72) u86 86) u120 120)⟩,⟨Z2207,Z7116,Z2207,Z2207⟩,⟨(R Z3101 u108 108),Z7679,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z593,(R (R (R Z4816 u8 8) u36 36) u72 72),Z593,Z593⟩,⟨(R u21 Z1449 21),Z6562,(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R Z2430 u103 103),Z7227,(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3262,(R Z7770 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z771,(R Z5462 u86 86),Z771,Z771⟩,⟨Z1628,Z6697,Z1628,Z1628⟩,⟨Z2693,Z7340,Z2693,Z2693⟩,⟨Z3437,Z7839,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u21 Z1049 21),Z6190,(R u21 Z1049 21),(R u21 Z1049 21)⟩,⟨(R (R Z1957 u70 70) u104 104),(R (R Z6866 u44 44) u108 108),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u121 Z2931 121),Z7474,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4512,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1345,Z6454,Z1345,Z1345⟩,⟨(R u37 Z2291 37),Z7136,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3155,Z7702,Z3155,Z3155⟩⟩,⟨⟨(R Z644 u5 5),(R (R Z4848 u8 8) u72 72),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u14 Z1503 14),(R Z6614 u104 104),(R u14 Z1503 14),(R u14 Z1503 14)⟩,⟨(R Z2461 u44 44),Z7251,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨(R u56 Z3279 56),Z7788,(R u56 Z3279 56),(R u56 Z3279 56)⟩⟩,⟨⟨Z810,Z5750,Z810,Z810⟩,⟨Z1651,Z6746,Z1651,Z1651⟩,⟨(R u101 Z2732 101),Z7360,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3882,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1151 21),Z6224,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u57 Z2076 57),Z7037,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2947 57),Z7637,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z488,(R (R Z4770 u8 8) u72 72),Z488,Z488⟩,⟨(R u91 Z1380 91),Z6494,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u14 Z2333 14),(R (R Z7156 u44 44) u108 108),(R u14 Z2333 14),(R u14 Z2333 14)⟩,⟨Z3195,(R (R Z7734 u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u14 Z684 14),(R (R Z4876 u8 8) u72 72),(R u14 Z684 14),(R u14 Z684 14)⟩,⟨Z1527,(R (R Z6639 u44 44) u108 108),Z1527,Z1527⟩,⟨Z2547,(R Z7271 u104 104),Z2547,Z2547⟩,⟨(R Z3312 u120 120),(R Z7804 u104 104),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨(R (R u82 Z930 82) u86 86),Z5938,(R (R u82 Z930 82) u86 86),(R (R u82 Z930 82) u86 86)⟩,⟨Z1712,Z6769,Z1712,Z1712⟩,⟨(R (R Z2803 u86 86) u120 120),(R (R Z7382 u44 44) u108 108),(R (R Z2803 u86 86) u120 120),(R (R Z2803 u86 86) u120 120)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4008 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1196 u85 85),Z6269,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨Z2160,Z7071,Z2160,Z2160⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7661 u104 104),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4796 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1401 27),Z6521,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R Z2381 u78 78),(R Z7180 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3219,(R (R Z7752 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨Z747,Z5199,Z747,Z747⟩,⟨(R u27 Z1570 27),Z6661,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2644,Z7292,Z2644,Z2644⟩,⟨Z3353,(R (R Z7822 u44 44) u108 108),Z3353,Z3353⟩⟩,⟨⟨(R u91 Z979 91),(R Z5998 u104 104),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1801,Z6819,Z1801,Z1801⟩,⟨(R (R Z2857 u103 103) u120 120),Z7430,(R (R Z2857 u103 103) u120 120),(R (R Z2857 u103 103) u120 120)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z1028 82),(R Z6137 u104 104),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R u101 Z1891 101),Z6851,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 Z2878 56),(R Z7462 u104 104),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4242,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1254,Z6325,Z1254,Z1254⟩,⟨(R Z2217 u108 108),Z7122,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z3106 57),Z7684,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z605,(R (R Z4826 u8 8) u72 72),Z605,Z605⟩,⟨Z1470,(R Z6570 u104 104),Z1470,Z1470⟩,⟨Z2435,Z7232,Z2435,Z2435⟩,⟨(R u56 Z3266 56),(R Z7774 u104 104),(R u56 Z3266 56),(R u56 Z3266 56)⟩⟩,⟨⟨Z775,(R (R Z5470 u36 36) u86 86),Z775,Z775⟩,⟨Z1635,Z6731,Z1635,Z1635⟩,⟨(R Z2698 u120 120),(R (R Z7346 u44 44) u108 108),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3508,Z7843,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z6200,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u37 Z1962 37),Z6870,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2935 121),Z7478,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4550,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1352,Z6460,Z1352,Z1352⟩,⟨(R u101 Z2304 101),Z7141,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3174,(R (R Z7713 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨(R Z669 u78 78),(R (R Z4856 u8 8) u72 72),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1507,(R Z6622 u104 104),Z1507,Z1507⟩,⟨Z2477,Z7255,Z2477,Z2477⟩,⟨(R u56 Z3284 56),Z7792,(R u56 Z3284 56),(R u56 Z3284 56)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R Z5774 u36 36) u114 114),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1655,Z6752,Z1655,Z1655⟩,⟨(R Z2748 u85 85),Z7367,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3591⟩⟩,⟨⟨⟨Z88,(R (R Z3976 u8 8) u72 72),Z88,Z88⟩,⟨(R u21 Z1162 21),Z6233,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u121 Z2102 121),Z7044,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2951 57),(R Z7644 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4777 u8 8) u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u91 Z1384 91),(R (R Z6505 u44 44) u108 108),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u14 Z2345 14),Z7161,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3199,Z7739,Z3199,Z3199⟩⟩,⟨⟨(R u14 (R u6 Z688 6) 14),(R (R Z4886 u8 8) u72 72),(R u14 (R u6 Z688 6) 14),(R u14 (R u6 Z688 6) 14)⟩,⟨(R (R Z1547 u78 78) u86 86),(R (R Z6643 u44 44) u108 108),(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨Z2594,(R (R Z7275 u44 44) u108 108),Z2594,Z2594⟩,⟨(R Z3316 u120 120),(R Z7810 u104 104),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R (R (R u82 Z934 82) u86 86) u114 114),Z5958,(R (R (R u82 Z934 82) u86 86) u114 114),(R (R (R u82 Z934 82) u86 86) u114 114)⟩,⟨Z1751,Z6773,Z1751,Z1751⟩,⟨(R u56 Z2807 56),Z7387,(R u56 Z2807 56),(R u56 Z2807 56)⟩,Z3663⟩⟩,⟨⟨⟨Z139,(R (R Z4020 u8 8) u72 72),Z139,Z139⟩,⟨(R Z1200 u85 85),Z6278,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R Z2164 u108 108),Z7076,(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7667 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),(R (R (R Z4801 u8 8) u72 72) u86 86),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1421 91),Z6526,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2388,Z7185,Z2388,Z2388⟩,⟨Z3239,Z7756,Z3239,Z3239⟩⟩,⟨⟨Z754,(R Z5377 u36 36),Z754,Z754⟩,⟨(R u91 Z1585 91),Z6666,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u56 Z2648 56),(R (R Z7300 u44 44) u108 108),(R u56 Z2648 56),(R u56 Z2648 56)⟩,⟨Z3375,(R (R Z7826 u44 44) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z989,(R (R Z6004 u44 44) u108 108),Z989,Z989⟩,⟨Z1815,Z6824,Z1815,Z1815⟩,⟨(R u56 Z2862 56),(R (R Z7437 u44 44) u108 108),(R u56 Z2862 56),(R u56 Z2862 56)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1032,Z6145,Z1032,Z1032⟩,⟨(R u101 Z1899 101),(R Z6857 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),(R Z7466 u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4304,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6337,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2222,Z7128,Z2222,Z2222⟩,⟨(R u121 Z3136 121),Z7691,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4838 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1489,Z6596,Z1489,Z1489⟩,⟨Z2443,Z7238,Z2443,Z2443⟩,⟨Z3270,(R (R Z7778 u44 44) u108 108),Z3270,Z3270⟩⟩,⟨⟨(R u14 Z780 14),Z5596,(R u14 Z780 14),(R u14 Z780 14)⟩,⟨Z1642,Z6737,Z1642,Z1642⟩,⟨(R u37 Z2706 37),Z7351,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3517,Z7848,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3873,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u21 Z1099 21),(R Z6204 u104 104),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1972 37),Z6874,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2939 121),Z7483,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4726,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1363 27),(R (R Z6468 u44 44) u108 108),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2313 101),(R Z7146 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3180,(R (R Z7717 u44 44) u108 108),Z3180,Z3180⟩⟩,⟨⟨(R u14 Z674 14),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u14 Z674 14),(R u14 Z674 14)⟩,⟨(R u14 Z1512 14),(R Z6627 u104 104),(R u14 Z1512 14),(R u14 Z1512 14)⟩,⟨(R (R Z2486 u104 104) u108 108),Z7259,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3296,Z7796,Z3296,Z3296⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z5854 u114 114),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6758,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u56 Z2764 56),(R Z7374 u104 104),(R u56 Z2764 56),(R u56 Z2764 56)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z3990 u8 8) u72 72) u86 86),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1180,Z6252,Z1180,Z1180⟩,⟨Z2122,Z7050,Z2122,Z2122⟩,⟨(R u121 Z2973 121),Z7649,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4783 u8 8) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u91 Z1389 91),Z6509,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2361,Z7168,Z2361,Z2361⟩,⟨Z3203,(R Z7743 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z726,(R (R (R Z4891 u8 8) u72 72) u114 114),Z726,Z726⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R Z6648 u44 44) u108 108),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2623,Z7279,Z2623,Z2623⟩,⟨Z3322,(R Z7814 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R u27 Z945 27),Z5965,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R Z1762 u114 114),Z6782,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u56 Z2815 56),Z7395,(R u56 Z2815 56),(R u56 Z2815 56)⟩,Z3690⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R (R Z4032 u8 8) u72 72),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u56 Z1208 56),Z6289,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2168,Z7107,Z2168,Z2168⟩,⟨Z3074,(R (R Z7671 u44 44) u108 108),Z3074,Z3074⟩⟩,⟨⟨Z567,(R (R (R Z4805 u8 8) u72 72) u86 86),Z567,Z567⟩,⟨(R u91 Z1425 91),(R (R Z6542 u44 44) u108 108),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2401,Z7192,Z2401,Z2401⟩,⟨Z3246,Z7760,Z3246,Z3246⟩⟩,⟨⟨Z759,Z5409,Z759,Z759⟩,⟨(R u91 Z1592 91),Z6674,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u56 Z2654 56),Z7305,(R u56 Z2654 56),(R u56 Z2654 56)⟩,⟨Z3384,(R (R Z7830 u44 44) u108 108),Z3384,Z3384⟩⟩,⟨⟨(R Z1011 u18 18),Z6014,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1854,Z6830,Z1854,Z1854⟩,⟨(R u56 Z2866 56),Z7442,(R u56 Z2866 56),(R u56 Z2866 56)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3840,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1040,Z6156,Z1040,Z1040⟩,⟨(R (R u101 Z1904 101) u103 103),(R Z6862 u104 104),(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u57 Z2926 57),(R (R Z7470 u44 44) u108 108),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z347 u72 72),(R Z4358 u86 86),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6343,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u37 Z2284 37),Z7132,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z3143 121),(R (R Z7698 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u14 Z619 14),(R (R (R Z4843 u8 8) u72 72) u114 114),(R u14 Z619 14),(R u14 Z619 14)⟩,⟨(R Z1499 u85 85),(R (R (R Z6603 u44 44) u104 104) u108 108),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2450,Z7244,Z2450,Z2450⟩,⟨(R u56 Z3275 56),Z7783,(R u56 Z3275 56),(R u56 Z3275 56)⟩⟩,⟨⟨(R u14 Z789 14),(R Z5710 u36 36),(R u14 Z789 14),(R u14 Z789 14)⟩,⟨Z1647,Z6742,Z1647,Z1647⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7356,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3525,Z7852,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3877,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1110,Z6218,Z1110,Z1110⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6879,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2943 121),Z7487,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z463,(R (R (R Z4741 u8 8) u36 36) u72 72),Z463,Z463⟩,⟨(R u27 Z1376 27),Z6480,(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨(R u101 Z2322 101),(R (R Z7152 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3188,Z7721,Z3188,Z3188⟩⟩,⟨⟨(R u14 (R u6 Z679 6) 14),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u14 (R u6 Z679 6) 14),(R u14 (R u6 Z679 6) 14)⟩,⟨(R u14 Z1517 14),(R (R Z6632 u44 44) u108 108),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u57 Z2497 57),(R Z7267 u104 104),(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3303,(R (R (R Z7800 u44 44) u104 104) u108 108),Z3303,Z3303⟩⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z5918,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6762,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2778 u38 38),(R (R Z7378 u44 44) u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4000 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1184,(R Z6262 u104 104),Z1184,Z1184⟩,⟨(R Z2140 u44 44),(R (R Z7061 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2979 121),Z7656,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4788 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1393 91),Z6517,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2377 u78 78),Z7173,(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3208,(R Z7747 u104 104),Z3208,Z3208⟩⟩,⟨⟨Z733,(R (R Z4902 u8 8) u72 72),Z733,Z733⟩,⟨(R u27 Z1558 27),Z6657,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2632,Z7284,Z2632,Z2632⟩,⟨Z3339,(R (R Z7818 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u91 Z970 91),Z5986,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1787 u36 36),Z6787,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2850,(R Z7426 u104 104),Z2850,Z2850⟩,Z3707⟩⟩,⟨⟨⟨Z187,(R (R Z4044 u8 8) u72 72),Z187,Z187⟩,⟨(R u56 Z1219 56),Z6305,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2188,Z7112,Z2188,Z2188⟩,⟨Z3093,Z7675,Z3093,Z3093⟩⟩,⟨⟨Z582,(R (R (R Z4810 u8 8) u72 72) u86 86),Z582,Z582⟩,⟨(R u91 Z1429 91),Z6550,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2418,Z7198,Z2418,Z2418⟩,⟨Z3257,Z7765,Z3257,Z3257⟩⟩,⟨⟨Z764,(R Z5443 u86 86),Z764,Z764⟩,⟨Z1606,Z6688,Z1606,Z1606⟩,⟨(R u56 Z2665 56),(R (R Z7336 u44 44) u108 108),(R u56 Z2665 56),(R u56 Z2665 56)⟩,⟨Z3403,Z7834,Z3403,Z3403⟩⟩,⟨⟨(R u82 Z1016 82),Z6022,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R Z1867 u104 104),Z6836,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u56 Z2870 56),Z7449,(R u56 Z2870 56),(R u56 Z2870 56)⟩,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1025,Z6130,Z1025,Z1025⟩,⟨(R u37 Z1880 37),Z6844,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 Z2875 56),(R (R Z7454 u44 44) u108 108),(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨(R Z192 u72 72),Z4206,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R Z6322 u44 44) u108 108),(R (R (R Z1251 u72 72) u86 86) u120 120),(R (R (R Z1251 u72 72) u86 86) u120 120)⟩,⟨Z2209,Z7118,Z2209,Z2209⟩,⟨(R Z3102 u108 108),Z7680,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z596,(R (R Z4819 u8 8) u72 72),Z596,Z596⟩,⟨(R u21 Z1455 21),Z6566,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R Z2432 u103 103),Z7228,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3263,(R Z7771 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z772,(R (R Z5466 u36 36) u86 86),Z772,Z772⟩,⟨Z1630,Z6698,Z1630,Z1630⟩,⟨(R (R Z2694 u114 114) u120 120),Z7341,(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩,⟨Z3439,Z7840,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z6193,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1959 37),(R (R Z6867 u44 44) u108 108),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2932 121),Z7475,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z406,Z4526,Z406,Z406⟩,⟨(R u82 Z1347 82),Z6456,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u37 Z2294 37),(R (R Z7138 u44 44) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3158,Z7703,Z3158,Z3158⟩⟩,⟨⟨(R Z665 u78 78),(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1504,(R Z6616 u104 104),Z1504,Z1504⟩,⟨Z2464,Z7252,Z2464,Z2464⟩,⟨(R u56 Z3281 56),Z7789,(R u56 Z3281 56),(R u56 Z3281 56)⟩⟩,⟨⟨Z813,Z5751,Z813,Z813⟩,⟨Z1652,Z6747,Z1652,Z1652⟩,⟨(R u101 Z2734 101),Z7361,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3574⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3883,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1152 21),Z6225,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u121 Z2093 121),Z7041,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2948 57),Z7638,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z495,(R (R Z4772 u8 8) u72 72),Z495,Z495⟩,⟨(R u91 Z1381 91),Z6495,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u14 Z2336 14),(R (R Z7157 u44 44) u108 108),(R u14 Z2336 14),(R u14 Z2336 14)⟩,⟨Z3196,Z7735,Z3196,Z3196⟩⟩,⟨⟨(R u14 (R u6 Z685 6) 14),(R (R Z4882 u8 8) u72 72),(R u14 (R u6 Z685 6) 14),(R u14 (R u6 Z685 6) 14)⟩,⟨Z1530,(R (R Z6640 u44 44) u108 108),Z1530,Z1530⟩,⟨Z2553,(R (R Z7272 u44 44) u108 108),Z2553,Z2553⟩,⟨Z3313,(R Z7805 u104 104),Z3313,Z3313⟩⟩,⟨⟨(R (R (R u82 Z931 82) u86 86) u114 114),Z5946,(R (R (R u82 Z931 82) u86 86) u114 114),(R (R (R u82 Z931 82) u86 86) u114 114)⟩,⟨(R (R Z1734 u36 36) u38 38),Z6770,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R (R Z2804 u86 86) u114 114),Z7383,(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4010 u8 8) u36 36) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1197 u85 85),Z6272,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2161,Z7072,Z2161,Z2161⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7663 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4797 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1402 27),Z6523,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2382,(R (R Z7181 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3233,(R (R Z7753 u44 44) u108 108),Z3233,Z3233⟩⟩,⟨⟨Z751,Z5282,Z751,Z751⟩,⟨(R u27 Z1571 27),Z6663,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2645,Z7295,Z2645,Z2645⟩,⟨Z3359,(R (R Z7823 u44 44) u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u91 Z980 91),(R Z6000 u104 104),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1812 u103 103),(R Z6821 u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2858 u103 103),Z7432,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3824,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z1029 82),(R (R Z6141 u44 44) u108 108),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u101 Z1892 101),Z6853,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 Z2879 56),(R Z7463 u104 104),(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u14 (R u6 Z264 6) 14),Z4246,(R u14 (R u6 Z264 6) 14),(R u14 (R u6 Z264 6) 14)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6328,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2219 u108 108),Z7124,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3112 57),Z7685,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z608,(R (R Z4827 u8 8) u72 72),Z608,Z608⟩,⟨Z1476,(R Z6571 u104 104),Z1476,Z1476⟩,⟨Z2437,Z7234,Z2437,Z2437⟩,⟨Z3267,(R Z7775 u104 104),Z3267,Z3267⟩⟩,⟨⟨Z776,(R (R Z5472 u36 36) u86 86),Z776,Z776⟩,⟨Z1636,Z6732,Z1636,Z1636⟩,⟨(R (R Z2699 u114 114) u120 120),Z7347,(R (R Z2699 u114 114) u120 120),(R (R Z2699 u114 114) u120 120)⟩,⟨Z3509,Z7844,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3864,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R Z6201 u104 104),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 Z1969 37),Z6871,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2936 121),Z7479,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4662,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u82 Z1353 82),(R (R Z6465 u44 44) u108 108),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u101 Z2307 101),Z7143,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3175,(R (R Z7714 u44 44) u108 108),Z3175,Z3175⟩⟩,⟨⟨Z670,(R (R Z4857 u8 8) u72 72),Z670,Z670⟩,⟨(R u14 Z1508 14),(R Z6624 u104 104),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R (R Z2482 u104 104) u108 108),Z7256,(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3291,Z7793,Z3291,Z3291⟩⟩,⟨⟨(R Z826 u78 78),(R (R Z5776 u36 36) u114 114),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1656,Z6753,Z1656,Z1656⟩,⟨Z2753,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2753,Z2753⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3982 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 Z1164 21),Z6245,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u121 Z2106 121),(R (R Z7046 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2952 57),(R (R Z7645 u44 44) u108 108),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4778 u8 8) u72 72) u114 114),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u91 Z1385 91),(R (R Z6506 u44 44) u108 108),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u14 Z2348 14),Z7162,(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3200,Z7740,Z3200,Z3200⟩⟩,⟨⟨(R u14 (R u6 Z689 6) 14),(R (R Z4887 u8 8) u72 72),(R u14 (R u6 Z689 6) 14),(R u14 (R u6 Z689 6) 14)⟩,⟨(R Z1548 u86 86),(R (R Z6644 u44 44) u108 108),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2600,(R (R Z7276 u44 44) u108 108),Z2600,Z2600⟩,⟨Z3317,(R Z7811 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R (R u82 Z935 82) u86 86) u114 114),Z5960,(R (R (R u82 Z935 82) u86 86) u114 114),(R (R (R u82 Z935 82) u86 86) u114 114)⟩,⟨(R Z1759 u114 114),Z6774,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u56 Z2810 56),Z7389,(R u56 Z2810 56),(R u56 Z2810 56)⟩,Z3665⟩⟩,⟨⟨⟨Z141,(R (R Z4022 u8 8) u72 72),Z141,Z141⟩,⟨Z1201,Z6280,Z1201,Z1201⟩,⟨(R Z2165 u108 108),Z7079,(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7668 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R (R Z4802 u8 8) u72 72) u86 86),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1422 91),Z6534,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2389,Z7187,Z2389,Z2389⟩,⟨Z3240,Z7757,Z3240,Z3240⟩⟩,⟨⟨Z755,(R Z5379 u36 36),Z755,Z755⟩,⟨(R u91 Z1586 91),Z6668,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2649,Z7301,Z2649,Z2649⟩,⟨Z3378,(R (R Z7827 u44 44) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z995,Z6005,Z995,Z995⟩,⟨(R Z1817 u103 103),Z6826,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2863 56),Z7438,(R u56 Z2863 56),(R u56 Z2863 56)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1033,Z6146,Z1033,Z1033⟩,⟨(R u101 Z1901 101),(R Z6859 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2918 57),(R Z7467 u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z4326 u86 86),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6339,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2276,(R Z7129 u104 104),Z2276,Z2276⟩,⟨(R u121 Z3137 121),Z7693,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R Z615 u108 108),(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R Z1494 u85 85),Z6598,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2444,Z7239,Z2444,Z2444⟩,⟨Z3271,(R (R Z7779 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨(R u14 Z781 14),(R Z5665 u36 36),(R u14 Z781 14),(R u14 Z781 14)⟩,⟨Z1643,Z6738,Z1643,Z1643⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7353,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3519,Z7849,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u21 (R u6 Z1103 6) 21),(R (R Z6205 u44 44) u108 108),(R u21 (R u6 Z1103 6) 21),(R u21 (R u6 Z1103 6) 21)⟩,⟨(R u37 Z1973 37),Z6875,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2940 121),Z7484,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z455,Z4730,Z455,Z455⟩,⟨(R u27 Z1364 27),Z6469,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u101 Z2316 101),(R Z7148 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3181,Z7718,Z3181,Z3181⟩⟩,⟨⟨(R u14 (R u6 Z676 6) 14),(R (R (R (R Z4862 u8 8) u36 36) u72 72) u114 114),(R u14 (R u6 Z676 6) 14),(R u14 (R u6 Z676 6) 14)⟩,⟨Z1513,(R Z6628 u104 104),Z1513,Z1513⟩,⟨(R (R Z2487 u104 104) u108 108),Z7262,(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨Z3297,(R (R (R Z7797 u44 44) u104 104) u108 108),Z3297,Z3297⟩⟩,⟨⟨Z830,Z5874,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6759,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u56 Z2766 56),(R Z7375 u104 104),(R u56 Z2766 56),(R u56 Z2766 56)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z3992 u8 8) u72 72) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1181,Z6254,Z1181,Z1181⟩,⟨Z2126,Z7052,Z2126,Z2126⟩,⟨(R u121 Z2975 121),Z7650,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4784 u8 8) u72 72) u86 86),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u91 Z1390 91),Z6510,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2366,Z7169,Z2366,Z2366⟩,⟨Z3204,(R Z7744 u104 104),Z3204,Z3204⟩⟩,⟨⟨Z728,(R (R (R Z4892 u8 8) u72 72) u114 114),Z728,Z728⟩,⟨(R (R Z1552 u78 78) u86 86),(R (R Z6649 u44 44) u108 108),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨Z2626,Z7280,Z2626,Z2626⟩,⟨Z3326,(R Z7815 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u27 Z954 27),Z5969,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1763 u114 114),Z6783,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2824,Z7397,Z2824,Z2824⟩,Z3691⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R (R Z4038 u8 8) u72 72),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u56 Z1210 56),Z6290,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2169 u108 108),Z7108,(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R Z3075 u44 44),(R (R Z7672 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨Z570,(R (R (R Z4806 u8 8) u72 72) u86 86),Z570,Z570⟩,⟨(R u91 Z1426 91),(R (R Z6544 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2406,(R Z7194 u104 104),Z2406,Z2406⟩,⟨Z3247,Z7761,Z3247,Z3247⟩⟩,⟨⟨Z760,(R Z5431 u86 86),Z760,Z760⟩,⟨(R u91 Z1596 91),Z6675,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u56 Z2658 56),Z7332,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3385,(R (R Z7831 u44 44) u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z1012 u18 18),Z6016,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z1860,(R (R Z6832 u44 44) u108 108),Z1860,Z1860⟩,⟨(R u56 Z2867 56),(R Z7445 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1043 21),Z6173,(R u21 Z1043 21),(R u21 Z1043 21)⟩,⟨(R u101 Z1936 101),(R (R Z6863 u44 44) u108 108),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u57 Z2927 57),(R (R Z7471 u44 44) u108 108),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4470,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R Z1329 u18 18),Z6345,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u37 Z2285 37),Z7133,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z3144 121),Z7699,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u14 Z621 14),(R (R Z4844 u8 8) u72 72),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨Z1500,(R (R (R Z6604 u44 44) u104 104) u108 108),Z1500,Z1500⟩,⟨Z2451,Z7245,Z2451,Z2451⟩,⟨Z3276,Z7784,Z3276,Z3276⟩⟩,⟨⟨(R u14 Z790 14),(R Z5732 u114 114),(R u14 Z790 14),(R u14 Z790 14)⟩,⟨Z1648,Z6743,Z1648,Z1648⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7357,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u6 Z1111 6),Z6220,(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z2064,Z6880,Z2064,Z2064⟩,⟨(R u121 Z2944 121),Z7488,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u14 Z466 14),(R (R Z4744 u8 8) u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R u27 Z1377 27),Z6484,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2325,(R (R Z7153 u44 44) u108 108),Z2325,Z2325⟩,⟨Z3192,Z7723,Z3192,Z3192⟩⟩,⟨⟨(R u14 (R u6 Z680 6) 14),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u14 (R u6 Z680 6) 14),(R u14 (R u6 Z680 6) 14)⟩,⟨Z1518,(R (R Z6633 u44 44) u108 108),Z1518,Z1518⟩,⟨(R u121 Z2525 121),(R Z7268 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3306,(R (R (R Z7801 u44 44) u104 104) u108 108),Z3306,Z3306⟩⟩,⟨⟨(R u82 (R u65 Z866 65) 82),(R Z5922 u104 104),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6763,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R (R Z2800 u114 114) u120 120),(R (R Z7379 u44 44) u108 108),(R (R Z2800 u114 114) u120 120),(R (R Z2800 u114 114) u120 120)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4002 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1193,(R (R Z6265 u44 44) u108 108),Z1193,Z1193⟩,⟨Z2148,Z7064,Z2148,Z2148⟩,⟨(R u121 Z2982 121),Z7657,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1395 27),Z6518,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2378 u78 78),Z7177,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3209,(R (R Z7748 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z739,(R (R Z4903 u8 8) u72 72),Z739,Z739⟩,⟨(R u27 Z1560 27),Z6658,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2639,Z7287,Z2639,Z2639⟩,⟨Z3341,(R (R Z7819 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z971 91),Z5992,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1788 u36 36),Z6788,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2853 u103 103) u120 120),(R (R Z7427 u44 44) u108 108),(R (R Z2853 u103 103) u120 120),(R (R Z2853 u103 103) u120 120)⟩,Z3708⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4046 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1232,Z6308,Z1232,Z1232⟩,⟨(R Z2193 u44 44),Z7113,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨Z3096,Z7676,Z3096,Z3096⟩⟩,⟨⟨(R Z588 u44 44),(R (R (R Z4811 u8 8) u72 72) u86 86),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1430 91),Z6552,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2421,Z7199,Z2421,Z2421⟩,⟨Z3258,Z7766,Z3258,Z3258⟩⟩,⟨⟨Z765,(R Z5452 u86 86),Z765,Z765⟩,⟨Z1620,Z6694,Z1620,Z1620⟩,⟨Z2681,Z7337,Z2681,Z2681⟩,⟨Z3432,Z7836,Z3432,Z3432⟩⟩,⟨⟨(R u82 Z1018 82),Z6024,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R Z1868 u108 108),Z6837,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 Z2871 56),Z7450,(R u56 Z2871 56),(R u56 Z2871 56)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3789,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z1026 82),Z6133,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6848 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2876 56),Z7460,(R u56 Z2876 56),(R u56 Z2876 56)⟩⟩,⟨⟨(R Z193 u72 72),Z4210,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6323 u44 44) u108 108),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2211,Z7119,Z2211,Z2211⟩,⟨(R Z3103 u108 108),Z7682,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z602,(R (R Z4823 u8 8) u72 72),Z602,Z602⟩,⟨(R u21 Z1456 21),Z6568,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R Z2433 u103 103),(R Z7230 u104 104),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3264,(R Z7772 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z773,(R (R (R Z5467 u36 36) u86 86) u114 114),Z773,Z773⟩,⟨Z1631,Z6700,Z1631,Z1631⟩,⟨(R (R Z2695 u114 114) u120 120),Z7343,(R (R Z2695 u114 114) u120 120),(R (R Z2695 u114 114) u120 120)⟩,⟨Z3443,Z7841,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z6195,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1960 37),(R (R Z6868 u44 44) u108 108),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2933 121),Z7476,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z429,Z4542,Z429,Z429⟩,⟨(R u82 Z1350 82),Z6457,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u37 Z2296 37),Z7139,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3166,(R (R (R Z7705 u44 44) u104 104) u108 108),Z3166,Z3166⟩⟩,⟨⟨(R Z666 u78 78),(R (R Z4851 u8 8) u72 72),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨Z1505,(R Z6618 u104 104),Z1505,Z1505⟩,⟨Z2465,Z7253,Z2465,Z2465⟩,⟨(R u56 Z3282 56),Z7790,(R u56 Z3282 56),(R u56 Z3282 56)⟩⟩,⟨⟨Z822,(R (R Z5768 u36 36) u114 114),Z822,Z822⟩,⟨Z1653,Z6748,Z1653,Z1653⟩,⟨(R u101 Z2738 101),(R Z7362 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3884,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1158,Z6226,Z1158,Z1158⟩,⟨(R u121 Z2096 121),Z7042,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2949 57),Z7640,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z499,(R (R Z4775 u8 8) u72 72),Z499,Z499⟩,⟨(R u91 Z1382 91),Z6496,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2341,Z7159,Z2341,Z2341⟩,⟨Z3197,Z7736,Z3197,Z3197⟩⟩,⟨⟨(R u14 (R u6 Z686 6) 14),(R (R (R Z4883 u8 8) u72 72) u114 114),(R u14 (R u6 Z686 6) 14),(R u14 (R u6 Z686 6) 14)⟩,⟨Z1533,(R (R Z6641 u44 44) u108 108),Z1533,Z1533⟩,⟨Z2558,(R (R Z7273 u44 44) u108 108),Z2558,Z2558⟩,⟨(R Z3314 u120 120),(R Z7806 u104 104),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R (R (R u82 Z932 82) u86 86) u114 114),Z5950,(R (R (R u82 Z932 82) u86 86) u114 114),(R (R (R u82 Z932 82) u86 86) u114 114)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6771 u104 104),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R (R Z2805 u86 86) u114 114) u120 120),Z7385,(R (R (R Z2805 u86 86) u114 114) u120 120),(R (R (R Z2805 u86 86) u114 114) u120 120)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4012 u8 8) u36 36) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1198 u85 85),Z6276,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2162,Z7073,Z2162,Z2162⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7664 u104 104),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4799 u8 8) u72 72) u86 86),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1403 27),Z6524,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2383,Z7182,Z2383,Z2383⟩,⟨Z3234,Z7754,Z3234,Z3234⟩⟩,⟨⟨Z752,Z5354,Z752,Z752⟩,⟨(R u91 Z1580 91),Z6664,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2646,Z7296,Z2646,Z2646⟩,⟨Z3372,(R (R Z7824 u44 44) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u91 Z982 91),(R (R Z6001 u44 44) u108 108),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R Z1813 u103 103),(R (R Z6822 u44 44) u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2860 56),Z7434,(R u56 Z2860 56),(R u56 Z2860 56)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3828,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1030 82),(R (R Z6143 u44 44) u108 108),(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u101 Z1893 101),Z6855,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u56 Z2881 56),(R Z7464 u104 104),(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),Z4250,(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z270 u5 5) 6) u8 8) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6329,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2220 u108 108),Z7125,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3118 57),Z7688,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z612,(R (R (R Z4828 u8 8) u36 36) u72 72),Z612,Z612⟩,⟨Z1477,(R (R Z6576 u44 44) u108 108),Z1477,Z1477⟩,⟨Z2438,Z7235,Z2438,Z2438⟩,⟨Z3268,(R (R Z7776 u44 44) u108 108),Z3268,Z3268⟩⟩,⟨⟨Z777,(R Z5544 u36 36),Z777,Z777⟩,⟨Z1640,Z6733,Z1640,Z1640⟩,⟨Z2700,Z7349,Z2700,Z2700⟩,⟨Z3512,Z7845,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u21 Z1097 21),(R Z6202 u104 104),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R u37 Z1970 37),Z6872,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2937 121),Z7481,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4684 u114 114),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1356,(R (R Z6466 u44 44) u108 108),Z1356,Z1356⟩,⟨(R u101 Z2310 101),Z7144,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3178,(R (R Z7715 u44 44) u108 108),Z3178,Z3178⟩⟩,⟨⟨(R u14 Z672 14),(R (R Z4858 u8 8) u72 72),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u14 Z1510 14),(R Z6625 u104 104),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R (R Z2483 u104 104) u108 108),(R Z7257 u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3293,Z7794,Z3293,Z3293⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z5786 u36 36),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1657,(R Z6756 u104 104),Z1657,Z1657⟩,⟨(R u56 Z2754 56),(R Z7371 u104 104),(R u56 Z2754 56),(R u56 Z2754 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3984 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1167,Z6248,Z1167,Z1167⟩,⟨Z2112,Z7047,Z2112,Z2112⟩,⟨(R u57 Z2953 57),Z7646,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4781 u8 8) u72 72),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u91 Z1387 91),(R (R Z6507 u44 44) u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R Z2350 u38 38),Z7165,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3201,(R (R (R Z7741 u44 44) u104 104) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u14 (R u6 Z691 6) 14),(R (R Z4888 u8 8) u72 72),(R u14 (R u6 Z691 6) 14),(R u14 (R u6 Z691 6) 14)⟩,⟨(R Z1549 u78 78),(R (R Z6645 u44 44) u108 108),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2616,(R (R Z7277 u44 44) u108 108),Z2616,Z2616⟩,⟨Z3319,(R Z7812 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z936,Z5962,Z936,Z936⟩,⟨Z1760,Z6775,Z1760,Z1760⟩,⟨(R u56 Z2811 56),Z7392,(R u56 Z2811 56),(R u56 Z2811 56)⟩,Z3670⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R (R Z4024 u8 8) u72 72),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1202,Z6285,Z1202,Z1202⟩,⟨(R Z2166 u108 108),Z7080,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7669 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z560,(R (R (R (R Z4803 u8 8) u36 36) u72 72) u86 86),Z560,Z560⟩,⟨(R u91 Z1423 91),Z6536,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2392,Z7190,Z2392,Z2392⟩,⟨Z3241,Z7758,Z3241,Z3241⟩⟩,⟨⟨Z757,(R Z5403 u114 114),Z757,Z757⟩,⟨(R u91 Z1590 91),Z6669,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2651,Z7303,Z2651,Z2651⟩,⟨Z3380,(R (R Z7828 u44 44) u108 108),Z3380,Z3380⟩⟩,⟨⟨Z1006,Z6006,Z1006,Z1006⟩,⟨Z1847,Z6827,Z1847,Z1847⟩,⟨(R u56 Z2864 56),Z7440,(R u56 Z2864 56),(R u56 Z2864 56)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1034,Z6153,Z1034,Z1034⟩,⟨(R u101 Z1902 101),(R Z6860 u104 104),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2921 57),(R (R Z7468 u44 44) u108 108),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R (R Z4330 u36 36) u86 86),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6341,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2278 37),(R (R Z7130 u44 44) u108 108),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3138 121),Z7694,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4840 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R Z1495 u85 85),(R (R (R Z6601 u44 44) u104 104) u108 108),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2445,(R (R Z7241 u44 44) u108 108),Z2445,Z2445⟩,⟨(R u56 Z3272 56),(R (R Z7780 u44 44) u108 108),(R u56 Z3272 56),(R u56 Z3272 56)⟩⟩,⟨⟨Z784,(R Z5674 u114 114),Z784,Z784⟩,⟨Z1644,(R Z6740 u104 104),Z1644,Z1644⟩,⟨(R u37 Z2712 37),(R Z7354 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3521,Z7850,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u21 (R u6 Z1105 6) 21),(R (R Z6206 u44 44) u108 108),(R u21 (R u6 Z1105 6) 21),(R u21 (R u6 Z1105 6) 21)⟩,⟨(R u37 Z1974 37),Z6877,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2941 121),Z7485,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z459,(R (R (R Z4736 u8 8) u72 72) u86 86),Z459,Z459⟩,⟨(R u27 Z1368 27),Z6471,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u101 Z2317 101),(R Z7150 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3186,Z7719,Z3186,Z3186⟩⟩,⟨⟨(R u14 Z677 14),(R (R (R Z4863 u8 8) u36 36) u72 72),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u14 Z1514 14),(R (R Z6629 u44 44) u108 108),(R u14 Z1514 14),(R u14 Z1514 14)⟩,⟨(R u57 Z2490 57),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3300,(R (R (R Z7798 u44 44) u104 104) u108 108),Z3300,Z3300⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z5887,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6760,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u56 Z2768 56),(R Z7376 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z3994 u8 8) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1182,Z6256,Z1182,Z1182⟩,⟨Z2134,Z7056,Z2134,Z2134⟩,⟨(R u121 Z2976 121),(R (R Z7653 u44 44) u108 108),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z512,(R (R Z4785 u8 8) u72 72),Z512,Z512⟩,⟨(R u91 Z1391 91),Z6511,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2367,Z7171,Z2367,Z2367⟩,⟨Z3206,(R Z7745 u104 104),Z3206,Z3206⟩⟩,⟨⟨Z729,(R (R Z4895 u8 8) u72 72),Z729,Z729⟩,⟨Z1553,(R (R Z6650 u44 44) u108 108),Z1553,Z1553⟩,⟨Z2627,Z7281,Z2627,Z2627⟩,⟨Z3327,(R Z7816 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u91 Z964 91),Z5981,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1765,Z6784,Z1765,Z1765⟩,⟨Z2832,Z7423,Z2832,Z2832⟩,Z3692⟩⟩,⟨⟨⟨Z182,(R (R Z4040 u8 8) u72 72),Z182,Z182⟩,⟨(R u56 Z1214 56),Z6301,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2170,Z7109,Z2170,Z2170⟩,⟨(R Z3076 u44 44),Z7673,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z576,(R (R (R (R Z4807 u8 8) u72 72) u86 86) u114 114),Z576,Z576⟩,⟨(R u91 Z1427 91),Z6546,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2414,(R (R Z7195 u44 44) u108 108),Z2414,Z2414⟩,⟨Z3251,Z7763,Z3251,Z3251⟩⟩,⟨⟨Z761,(R Z5432 u86 86),Z761,Z761⟩,⟨(R u91 Z1597 91),Z6684,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u56 Z2660 56),Z7333,(R u56 Z2660 56),(R u56 Z2660 56)⟩,⟨Z3390,(R (R Z7832 u44 44) u108 108),Z3390,Z3390⟩⟩,⟨⟨Z1014,Z6018,Z1014,Z1014⟩,⟨(R (R Z1865 u104 104) u108 108),Z6833,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u56 Z2868 56),(R (R Z7446 u44 44) u108 108),(R u56 Z2868 56),(R u56 Z2868 56)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1044 21),Z6185,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1937 101),(R (R Z6864 u44 44) u108 108),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u57 Z2929 57),(R (R Z7472 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4502,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1330,Z6348,Z1330,Z1330⟩,⟨(R u37 Z2287 37),Z7134,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u121 Z3149 121),Z7700,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u14 Z622 14),(R (R Z4846 u8 8) u72 72),(R u14 Z622 14),(R u14 Z622 14)⟩,⟨Z1501,(R Z6605 u104 104),Z1501,Z1501⟩,⟨Z2455,Z7246,Z2455,Z2455⟩,⟨Z3277,Z7785,Z3277,Z3277⟩⟩,⟨⟨Z796,Z5735,Z796,Z796⟩,⟨Z1649,Z6744,Z1649,Z1649⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7358,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3880,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u6 Z1115 6),Z6221,(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨(R u57 Z2067 57),Z6881,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z7634,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u14 Z472 14),(R (R Z4768 u8 8) u72 72),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u91 Z1378 91),Z6488,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2329,(R (R Z7154 u44 44) u108 108),Z2329,Z2329⟩,⟨Z3193,Z7727,Z3193,Z3193⟩⟩,⟨⟨(R u14 Z681 14),(R (R Z4869 u8 8) u72 72),(R u14 Z681 14),(R u14 Z681 14)⟩,⟨(R u14 Z1519 14),(R (R Z6637 u44 44) u108 108),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R u121 Z2529 121),(R Z7269 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3309,(R (R (R Z7802 u44 44) u104 104) u108 108),Z3309,Z3309⟩⟩,⟨⟨(R u82 Z911 82),(R (R Z5926 u44 44) u108 108),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6767,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R Z7380 u44 44) u108 108),(R (R (R Z2801 u86 86) u114 114) u120 120),(R (R (R Z2801 u86 86) u114 114) u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4004 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1194,(R (R Z6266 u44 44) u108 108),Z1194,Z1194⟩,⟨Z2150,Z7065,Z2150,Z2150⟩,⟨(R Z2998 u114 114),Z7658,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4793 u8 8) u72 72) u114 114),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z6519,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2379 u78 78),Z7178,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3210,(R (R Z7750 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨Z742,(R Z4969 u36 36),Z742,Z742⟩,⟨(R u27 Z1565 27),Z6659,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2641,Z7290,Z2641,Z2641⟩,⟨Z3351,(R (R Z7820 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u91 Z973 91),Z5993,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1789 u36 36),Z6790,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2855 u103 103) u120 120),Z7428,(R (R Z2855 u103 103) u120 120),(R (R Z2855 u103 103) u120 120)⟩,Z3712⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4048 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R (R Z1248 u72 72) u86 86),(R Z6317 u104 104),(R (R Z1248 u72 72) u86 86),(R (R Z1248 u72 72) u86 86)⟩,⟨(R Z2194 u44 44),Z7114,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R Z3099 u108 108),Z7677,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R Z590 u44 44),(R (R (R Z4812 u8 8) u72 72) u86 86),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1446,Z6554,Z1446,Z1446⟩,⟨Z2427,Z7200,Z2427,Z2427⟩,⟨Z3259,Z7768,Z3259,Z3259⟩⟩,⟨⟨Z768,(R (R Z5454 u36 36) u86 86),Z768,Z768⟩,⟨Z1622,Z6695,Z1622,Z1622⟩,⟨Z2682,Z7338,Z2682,Z2682⟩,⟨Z3433,Z7837,Z3433,Z3433⟩⟩,⟨⟨(R u82 Z1019 82),Z6028,(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6840 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u56 Z2872 56),Z7451,(R u56 Z2872 56),(R u56 Z2872 56)⟩,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1027 82),Z6135,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1890 101),(R (R Z6849 u44 44) u108 108),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2877 56),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u56 Z2877 56),(R u56 Z2877 56)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4226,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R Z6324 u44 44) u108 108),(R (R (R Z1253 u72 72) u86 86) u120 120),(R (R (R Z1253 u72 72) u86 86) u120 120)⟩,⟨Z2214,(R (R Z7121 u44 44) u108 108),Z2214,Z2214⟩,⟨Z3105,Z7683,Z3105,Z3105⟩⟩,⟨⟨Z603,(R (R Z4824 u8 8) u72 72),Z603,Z603⟩,⟨(R u21 Z1462 21),(R Z6569 u104 104),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨(R Z2434 u103 103),(R (R Z7231 u44 44) u108 108),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3265,(R Z7773 u104 104),Z3265,Z3265⟩⟩,⟨⟨Z774,(R (R Z5468 u36 36) u86 86),Z774,Z774⟩,⟨Z1634,Z6712,Z1634,Z1634⟩,⟨(R (R Z2696 u114 114) u120 120),Z7344,(R (R Z2696 u114 114) u120 120),(R (R Z2696 u114 114) u120 120)⟩,⟨Z3463,Z7842,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R Z1066 u5 5) 21),Z6196,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1961 37),Z6869,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2934 121),Z7477,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u82 Z1351 82),Z6459,(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨Z2299,Z7140,Z2299,Z2299⟩,⟨Z3173,(R (R Z7712 u44 44) u108 108),Z3173,Z3173⟩⟩,⟨⟨(R Z668 u78 78),(R (R Z4852 u8 8) u72 72),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R u14 Z1506 14),(R Z6620 u104 104),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2471,Z7254,Z2471,Z2471⟩,⟨Z3283,Z7791,Z3283,Z3283⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z5771 u36 36),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1654,Z6749,Z1654,Z1654⟩,⟨(R u101 Z2740 101),(R (R Z7363 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3589⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z3974 u8 8) u72 72),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 Z1160 21),Z6229,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u121 Z2100 121),Z7043,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2950 57),Z7643,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z501,(R (R Z4776 u8 8) u72 72),Z501,Z501⟩,⟨(R u91 Z1383 91),(R Z6501 u104 104),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u14 Z2342 14),Z7160,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3198,Z7737,Z3198,Z3198⟩⟩,⟨⟨(R u14 Z687 14),(R (R Z4884 u8 8) u72 72),(R u14 Z687 14),(R u14 Z687 14)⟩,⟨Z1539,(R (R Z6642 u44 44) u108 108),Z1539,Z1539⟩,⟨(R Z2563 u18 18),(R (R Z7274 u44 44) u108 108),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R Z3315 u120 120),(R Z7807 u104 104),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R (R u82 Z933 82) u114 114),Z5951,(R (R u82 Z933 82) u114 114),(R (R u82 Z933 82) u114 114)⟩,⟨Z1749,(R (R Z6772 u44 44) u108 108),Z1749,Z1749⟩,⟨Z2806,Z7386,Z2806,Z2806⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4016 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1199,Z6277,Z1199,Z1199⟩,⟨Z2163,(R (R Z7075 u44 44) u108 108),Z2163,Z2163⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7665 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z554 91),(R (R (R Z4800 u8 8) u72 72) u86 86),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1404 27),Z6525,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2386,Z7184,Z2386,Z2386⟩,⟨Z3236,Z7755,Z3236,Z3236⟩⟩,⟨⟨Z753,(R (R Z5376 u36 36) u114 114),Z753,Z753⟩,⟨(R u91 Z1584 91),Z6665,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2647,(R Z7299 u104 104),Z2647,Z2647⟩,⟨Z3373,(R (R Z7825 u44 44) u108 108),Z3373,Z3373⟩⟩,⟨⟨Z985,(R (R Z6002 u44 44) u108 108),Z985,Z985⟩,⟨(R Z1814 u103 103),Z6823,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u56 Z2861 56),Z7435,(R u56 Z2861 56),(R u56 Z2861 56)⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z1031 82),(R (R Z6144 u44 44) u108 108),(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u101 Z1898 101),(R (R (R Z6856 u44 44) u104 104) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),(R Z7465 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z300,(R Z4292 u114 114),Z300,Z300⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6333,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2221 u108 108),Z7126,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3132 121),(R (R Z7690 u44 44) u108 108),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4831 u8 8) u72 72),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1483,Z6577,Z1483,Z1483⟩,⟨Z2439,Z7236,Z2439,Z2439⟩,⟨(R u56 Z3269 56),(R (R Z7777 u44 44) u108 108),(R u56 Z3269 56),(R u56 Z3269 56)⟩⟩,⟨⟨(R u14 Z778 14),Z5587,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨Z1641,Z6736,Z1641,Z1641⟩,⟨(R u37 Z2703 37),Z7350,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3514,Z7846,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u21 (R u6 Z1098 6) 21),(R Z6203 u104 104),(R u21 (R u6 Z1098 6) 21),(R u21 (R u6 Z1098 6) 21)⟩,⟨(R u37 Z1971 37),Z6873,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2938 121),Z7482,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4722,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1362 27),(R (R Z6467 u44 44) u108 108),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u101 Z2311 101),(R (R (R Z7145 u44 44) u104 104) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3179,(R (R Z7716 u44 44) u108 108),Z3179,Z3179⟩⟩,⟨⟨(R u14 (R u6 Z673 6) 14),(R (R (R Z4859 u8 8) u36 36) u72 72),(R u14 (R u6 Z673 6) 14),(R u14 (R u6 Z673 6) 14)⟩,⟨Z1511,(R Z6626 u104 104),Z1511,Z1511⟩,⟨(R Z2485 u104 104),(R (R Z7258 u44 44) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3294,Z7795,Z3294,Z3294⟩⟩,⟨⟨(R Z828 u72 72),Z5851,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1658,(R (R Z6757 u44 44) u108 108),Z1658,Z1658⟩,⟨(R u56 Z2757 56),(R Z7373 u104 104),(R u56 Z2757 56),(R u56 Z2757 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z3988 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1173,Z6249,Z1173,Z1173⟩,⟨Z2117,Z7049,Z2117,Z2117⟩,⟨(R u57 Z2954 57),Z7648,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z509,(R (R Z4782 u8 8) u72 72),Z509,Z509⟩,⟨(R u91 Z1388 91),(R (R Z6508 u44 44) u108 108),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2358,Z7167,Z2358,Z2358⟩,⟨Z3202,(R Z7742 u104 104),Z3202,Z3202⟩⟩,⟨⟨Z724,(R (R (R Z4889 u8 8) u72 72) u114 114),Z724,Z724⟩,⟨(R (R Z1550 u78 78) u86 86),(R (R Z6647 u44 44) u108 108),(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨Z2621,Z7278,Z2621,Z2621⟩,⟨Z3321,(R Z7813 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u27 Z941 27),Z5964,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R Z1761 u114 114),Z6776,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u56 Z2813 56),Z7394,(R u56 Z2813 56),(R u56 Z2813 56)⟩,Z3689⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R (R (R Z4028 u8 8) u72 72) u114 114),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u56 Z1205 56),Z6286,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2167 u108 108),Z7081,(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R Z3073 u44 44),(R (R Z7670 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z565,(R (R (R Z4804 u8 8) u72 72) u86 86),Z565,Z565⟩,⟨(R u91 Z1424 91),(R Z6538 u104 104),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2395,Z7191,Z2395,Z2395⟩,⟨Z3245,Z7759,Z3245,Z3245⟩⟩,⟨⟨Z758,(R Z5405 u114 114),Z758,Z758⟩,⟨(R u91 Z1591 91),Z6673,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u56 Z2652 56),Z7304,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3382,(R (R Z7829 u44 44) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z1008,Z6008,Z1008,Z1008⟩,⟨Z1848,Z6829,Z1848,Z1848⟩,⟨(R u56 Z2865 56),Z7441,(R u56 Z2865 56),(R u56 Z2865 56)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3839,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1035,Z6154,Z1035,Z1035⟩,⟨(R u101 Z1903 101),(R Z6861 u104 104),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2923 57),(R (R Z7469 u44 44) u108 108),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z4342 u86 86),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6342,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2281 37),Z7131,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z3142 121),Z7695,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4842 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R Z1498 u85 85),(R (R (R Z6602 u44 44) u104 104) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2449,Z7242,Z2449,Z2449⟩,⟨(R u56 Z3273 56),(R (R Z7781 u44 44) u108 108),(R u56 Z3273 56),(R u56 Z3273 56)⟩⟩,⟨⟨Z787,Z5677,Z787,Z787⟩,⟨Z1646,(R (R Z6741 u44 44) u108 108),Z1646,Z1646⟩,⟨(R u37 Z2714 37),(R (R Z7355 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3524,Z7851,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3876,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u6 Z1109 6),Z6209,(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨(R u56 Z2019 56),Z6878,(R u56 Z2019 56),(R u56 Z2019 56)⟩,⟨(R u121 Z2942 121),Z7486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u14 Z460 14),(R (R Z4740 u8 8) u72 72),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨(R u27 Z1371 27),Z6472,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u101 Z2320 101),(R Z7151 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3187,Z7720,Z3187,Z3187⟩⟩,⟨⟨(R u14 Z678 14),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u14 Z678 14),(R u14 Z678 14)⟩,⟨Z1515,(R (R Z6630 u44 44) u108 108),Z1515,Z1515⟩,⟨(R u57 Z2493 57),(R Z7266 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3302,(R (R (R Z7799 u44 44) u104 104) u108 108),Z3302,Z3302⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z5910,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6761,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2771,(R (R Z7377 u44 44) u108 108),Z2771,Z2771⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z3996 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1183,(R Z6261 u104 104),Z1183,Z1183⟩,⟨Z2135,Z7058,Z2135,Z2135⟩,⟨(R u121 Z2978 121),Z7654,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4787 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1392 91),Z6512,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2376,Z7172,Z2376,Z2376⟩,⟨Z3207,(R Z7746 u104 104),Z3207,Z3207⟩⟩,⟨⟨Z732,(R (R Z4901 u8 8) u72 72),Z732,Z732⟩,⟨(R u27 Z1554 27),(R (R Z6651 u44 44) u108 108),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2630,Z7282,Z2630,Z2630⟩,⟨Z3337,(R Z7817 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z967 91),Z5984,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1786 u36 36),(R (R Z6786 u44 44) u108 108),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2845,Z7424,Z2845,Z2845⟩,Z3696⟩⟩,⟨⟨⟨Z183,(R (R Z4042 u8 8) u72 72),Z183,Z183⟩,⟨(R u56 Z1216 56),Z6304,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2181,(R (R Z7111 u44 44) u108 108),Z2181,Z2181⟩,⟨Z3089,Z7674,Z3089,Z3089⟩⟩,⟨⟨Z579,(R (R (R Z4808 u8 8) u72 72) u86 86),Z579,Z579⟩,⟨(R u91 Z1428 91),Z6548,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2415,Z7196,Z2415,Z2415⟩,⟨Z3252,Z7764,Z3252,Z3252⟩⟩,⟨⟨Z763,(R Z5441 u86 86),Z763,Z763⟩,⟨(R u91 Z1598 91),Z6686,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2662,(R Z7335 u104 104),Z2662,Z2662⟩,⟨Z3401,Z7833,Z3401,Z3401⟩⟩,⟨⟨(R Z1015 u18 18),Z6020,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6835,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u56 Z2869 56),Z7447,(R u56 Z2869 56),(R u56 Z2869 56)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 Z1046 21),Z6189,(R u21 Z1046 21),(R u21 Z1046 21)⟩,⟨(R u101 Z1939 101),(R (R Z6865 u44 44) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),(R (R Z7473 u44 44) u108 108),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4506,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u82 Z1344 82),Z6452,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u37 Z2290 37),Z7135,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 Z3150 121),Z7701,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u14 Z628 14),(R (R Z4847 u8 8) u72 72),(R u14 Z628 14),(R u14 Z628 14)⟩,⟨Z1502,(R Z6606 u104 104),Z1502,Z1502⟩,⟨(R Z2458 u44 44),(R (R Z7250 u44 44) u108 108),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨(R u56 Z3278 56),Z7786,(R u56 Z3278 56),(R u56 Z3278 56)⟩⟩,⟨⟨Z809,Z5737,Z809,Z809⟩,⟨Z1650,Z6745,Z1650,Z1650⟩,⟨(R u101 Z2729 101),Z7359,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3570⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3881,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1148,Z6223,Z1148,Z1148⟩,⟨(R u57 Z2070 57),Z6883,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2946,(R (R Z7636 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z475,(R (R (R Z4769 u8 8) u72 72) u86 86),Z475,Z475⟩,⟨(R u91 Z1379 91),Z6493,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2330,(R (R Z7155 u44 44) u108 108),Z2330,Z2330⟩,⟨Z3194,Z7728,Z3194,Z3194⟩⟩,⟨⟨(R u14 (R u6 Z682 6) 14),(R (R Z4874 u8 8) u72 72),(R u14 (R u6 Z682 6) 14),(R u14 (R u6 Z682 6) 14)⟩,⟨(R u14 Z1520 14),(R (R Z6638 u44 44) u108 108),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R Z2537 u114 114),(R Z7270 u104 104),(R Z2537 u114 114),(R Z2537 u114 114)⟩,⟨(R Z3311 u120 120),(R Z7803 u104 104),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨(R u82 Z923 82),Z5930,(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6768,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R (R Z2802 u86 86) u114 114) u120 120),(R (R Z7381 u44 44) u108 108),(R (R (R Z2802 u86 86) u114 114) u120 120),(R (R (R Z2802 u86 86) u114 114) u120 120)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4006 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1195 u85 85),(R (R Z6268 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2152,Z7070,Z2152,Z2152⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R (R Z7660 u44 44) u104 104) u108 108),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4794 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1400 27),Z6520,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2380 u78 78),Z7179,(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3211,(R (R Z7751 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨Z744,(R Z5020 u36 36),Z744,Z744⟩,⟨(R u27 Z1566 27),Z6660,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2642,Z7291,Z2642,Z2642⟩,⟨Z3352,(R (R Z7821 u44 44) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z977 91),(R Z5997 u104 104),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1799,Z6791,Z1799,Z1799⟩,⟨(R (R Z2856 u103 103) u120 120),Z7429,(R (R Z2856 u103 103) u120 120),(R (R Z2856 u103 103) u120 120)⟩,Z3713⟩⟩,⟨⟨⟨(R Z190 u72 72),(R Z4194 u86 86),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R (R Z1249 u86 86) u120 120),(R Z6320 u104 104),(R (R Z1249 u86 86) u120 120),(R (R Z1249 u86 86) u120 120)⟩,⟨(R Z2195 u44 44),Z7115,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z3100,Z7678,Z3100,Z3100⟩⟩,⟨⟨Z592,(R (R Z4814 u8 8) u72 72),Z592,Z592⟩,⟨Z1447,Z6560,Z1447,Z1447⟩,⟨(R Z2429 u103 103),Z7201,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3260,(R (R (R Z7769 u44 44) u104 104) u108 108),Z3260,Z3260⟩⟩,⟨⟨Z770,(R Z5457 u86 86),Z770,Z770⟩,⟨Z1626,Z6696,Z1626,Z1626⟩,⟨Z2683,Z7339,Z2683,Z2683⟩,⟨Z3436,Z7838,Z3436,Z3436⟩⟩,⟨⟨Z1021,Z6102,Z1021,Z1021⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z6841 u44 44) u108 108),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u56 Z2873 56),Z7452,(R u56 Z2873 56),(R u56 Z2873 56)⟩,Z3784⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34826 ok34826)
