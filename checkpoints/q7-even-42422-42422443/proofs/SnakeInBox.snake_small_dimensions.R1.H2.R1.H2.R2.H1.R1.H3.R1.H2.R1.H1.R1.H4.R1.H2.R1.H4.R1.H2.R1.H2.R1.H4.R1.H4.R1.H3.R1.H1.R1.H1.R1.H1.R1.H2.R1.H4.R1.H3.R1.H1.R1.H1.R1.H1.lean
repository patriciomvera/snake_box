import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s35455 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506497) (lf 130852890460196) (lf 57349)) (node (lf 2751766537) (lf 1135033563021803622) (lf 2751766537) (lf 2751766537)) (node (lf 6376005711) (lf 806234502648332300) (lf 6376005711) (lf 6376005711)) (node (lf 1135037413930598604) (lf 8707556834106585333772) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 92919001325701) (lf 3359091) (lf 122059079008326) (lf 92919001325701)) (node (lf 93091568025198314593337380) (lf 116561655005212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108007568553853078) (lf 891816092325429308) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 974951) (lf 738675003700232206) (lf 974951) (lf 974951))) (node (node (lf 10671546515) (lf 1597468) (lf 10671546515) (lf 10671546515)) (node (lf 138001528610971) (lf 12483657786) (lf 138001528610971) (lf 138001528610971)) (node (lf 140202699612375) (lf 630578719186059272) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131196) (lf 1062977062656868366) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1302681) (lf 878304193998700596) (lf 1302681) (lf 1302681)) (node (lf 141300197728441) (lf 139650862661696) (lf 141300197728441) (lf 141300197728441)) (node (lf 61029808365639) (lf 1152996279988027400) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178765) (lf 90170288537626) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204359) (lf 3178833) (lf 114361826410556) (lf 1204359)) (node (lf 1044928033423917192) (lf 10200776728) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1712209) (lf 98416222961678) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983726) (lf 936825693676273676) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1215997190170861574) (lf 3391869) (lf 9445804931310846591046) (lf 1215997190170861574)) (node (lf 466967) (lf 16912449564) (lf 466967) (lf 466967)) (node (lf 14967070931) (lf 130853897093188) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 990882084149297166) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 84122774184073) (lf 1008913529518686238) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570810909) (lf 1144037462198173792) (lf 68723570810909) (lf 68723570810909)) (node (lf 1585337444088905808) (lf 1062924286097997832) (lf 1585337444088905808) (lf 1585337444088905808)) (node (lf 140203773386943) (lf 90169885884436) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15235080355) (lf 13087752250) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 123159664394326) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 127552476479496) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408153) (lf 108861986488346) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2483134469) (lf 3342685) (lf 990906273405468740) (lf 2483134469)) (node (lf 129754989961356) (lf 810740295393411100) (lf 129754989961356) (lf 129754989961356)) (node (lf 14295916691) (lf 1112492471986126868) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 8117504218126684389388) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 783709907374686232) (lf 9445795929609149972560) (lf 14161207443)) (node (lf 9076653869361316282518) (lf 9298167906335885885470) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12839492374438441861204) (lf 990906275217506384) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846250171) (lf 129749620391950) (lf 16846250171) (lf 16846250171))) (node (node (lf 10404369013426501148690) (lf 95669055479854) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 864795044787683500) (lf 900822192135553076) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 15504007331) (lf 6936669400828223897608) (lf 15504007331) (lf 15504007331)) (node (lf 70926620958785) (lf 1044916484390289428) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 95119098552453) (lf 1144021520621748288) (lf 95119098552453) (lf 95119098552453)) (node (lf 114362699792520) (lf 1466487) (lf 114362699792520) (lf 114362699792520)) (node (lf 136904835670185) (lf 9445795890026731372552) (lf 136904835670185) (lf 136904835670185)) (node (lf 3457321) (lf 140747824168986) (lf 3457321) (lf 3457321)))) (node (node (node (lf 4764852231) (lf 3457383) (lf 1044957166320730180) (lf 4764852231)) (node (lf 4362461225) (lf 864790088797028380) (lf 4362461225) (lf 4362461225)) (node (lf 1098999269653364884) (lf 135800021352474) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852564565) (lf 8707863078881247084556) (lf 7852564565) (lf 7852564565))) (node (node (lf 117110136316053) (lf 11543863324) (lf 140753461313646) (lf 117110136316053)) (node (lf 12953526441) (lf 9371954888128416448552) (lf 12953526441) (lf 12953526441)) (node (lf 69825498701911) (lf 15838576691) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768221) (lf 1071971067906097166) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 10478164998020038606868) (lf 1409091) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953575583) (lf 9298167921729048674362) (lf 12953575583) (lf 12953575583)) (node (lf 107598678058756990325784612) (lf 8191093033839028895752) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 1157564758855778496) (lf 122055723565076) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 3154452519) (lf 1008923977362178134) (lf 3154452519) (lf 3154452519)) (node (lf 1925327) (lf 16577003528) (lf 1925327) (lf 1925327)) (node (lf 15906726115) (lf 666609715228344332) (lf 15906726115) (lf 15906726115)) (node (lf 3522869) (lf 1153011673150816292) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 155655) (lf 3195205) (lf 8781713118765142343716) (lf 155655)) (node (lf 3825541129) (lf 16913031292) (lf 3825541129) (lf 3825541129)) (node (lf 7449731143) (lf 891811141905858572) (lf 7449731143) (lf 7449731143)) (node (lf 9298226494919463764140) (lf 7305649320498383061004) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 110512261243017) (lf 3506547) (lf 140750776959046) (lf 110512261243017)) (node (lf 103916265447573) (lf 14227767324) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869907) (lf 135802974158916) (lf 6241869907) (lf 6241869907)) (node (lf 2023655) (lf 936833390257324046) (lf 2023655) (lf 2023655))) (node (node (lf 14429642887) (lf 139651063988252) (lf 14429642887) (lf 14429642887)) (node (lf 1126003273486450842) (lf 12886310976) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8265145767599913156766) (lf 8559919828922833928200) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 9445872510601273245884) (lf 7305604288900155785236) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15101075615) (lf 1026927929504596020) (lf 15101075615) (lf 15101075615)) (node (lf 1597507) (lf 1117015866312949856) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 8560181037701221892104) (lf 131407277777123) (lf 131407277777123)) (node (lf 3293453) (lf 103364428267546) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335435) (lf 3293521) (lf 129754989428796) (lf 1335435)) (node (lf 7181131811) (lf 900818891721572376) (lf 7181131811) (lf 7181131811)) (node (lf 184724396580942) (lf 108863664209934) (lf 184724396580942) (lf 184724396580942)) (node (lf 9372022478413690945710) (lf 1044912086343778316) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 9961593105864873598982) (lf 3383707) (lf 129756331606096) (lf 9961593105864873598982)) (node (lf 1564857) (lf 1144052852273938460) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 13288128563) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 103358656905230) (lf 2056315) (lf 2056315))) (node (node (lf 101715094446217) (lf 1134993976845107230) (lf 101715094446217) (lf 101715094446217)) (node (lf 11658900734477227950108) (lf 17047060606) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 141302345490641) (lf 6051198663690790535176) (lf 141302345490641) (lf 141302345490641)) (node (lf 9445881518900173848766) (lf 9445471637450629873684) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 10773132748219717271556) (lf 1144021520219095098) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 127008023060679) (lf 136354475212896) (lf 127008023060679) (lf 127008023060679)) (node (lf 66527500754985) (lf 8191345235418162102280) (lf 66527500754985) (lf 66527500754985)) (node (lf 3162395) (lf 9445624763136495632410) (lf 3162395) (lf 3162395)))) (node (node (node (lf 4630814725) (lf 3342687) (lf 1153035862406725700) (lf 4630814725)) (node (lf 385039) (lf 11274616860) (lf 385039) (lf 385039)) (node (lf 8043744303020015894674) (lf 1112497969544347668) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 9445669791436188024844) (lf 1859795) (lf 1859795))) (node (node (lf 29138736029715) (lf 864774700667502616) (lf 129757136912476) (lf 29138736029715)) (node (lf 3825639449) (lf 6862972514117985091624) (lf 3825639449) (lf 3825639449)) (node (lf 12839492374438441811996) (lf 1044949474772582480) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 70926889607277) (lf 13288128526) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 981886983751221386) (lf 107214867365946) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1135011022429913260) (lf 8265006135112823734324) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 59930162520101) (lf 8117261021547782684680) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304359002361) (lf 108861583835156) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 99517413499013) (lf 1638539) (lf 99517413499013) (lf 99517413499013)) (node (lf 745551) (lf 666607519627640840) (lf 745551) (lf 745551)) (node (lf 1117020815994978472) (lf 846753699786244108) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3309867) (lf 9445723842328297963546) (lf 3309867) (lf 3309867)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 1071984262045827140) (lf 13355901063)) (node (lf 20401618984) (lf 1116991671687872540) (lf 20401618984) (lf 20401618984)) (node (lf 1761367) (lf 98417297096740) (lf 1761367) (lf 1761367)) (node (lf 16712114405) (lf 693635708220506126) (lf 16712114405) (lf 16712114405))) (node (node (lf 7822230218758660702340) (lf 107214463729692) (lf 9445777921807710224476) (lf 7822230218758660702340)) (node (lf 16711622825) (lf 138549740404776) (lf 16711622825) (lf 16711622825)) (node (lf 69825364451359) (lf 15972810803) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067049149) (lf 15570108430) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 34636696870927) (lf 138550008963196) (lf 34636696870927) (lf 34636696870927)) (node (lf 17114325179) (lf 1117002671636545600) (lf 17114325179) (lf 17114325179)) (node (lf 130307497681061) (lf 846751501300236296) (lf 130307497681061) (lf 130307497681061)) (node (lf 3195139) (lf 140747421515796) (lf 3195139) (lf 3195139))) (node (node (lf 6912598055) (lf 1144031966183538774) (lf 6912598055) (lf 6912598055)) (node (lf 1925339) (lf 1112510063367127048) (lf 1925339) (lf 1925339)) (node (lf 1126030764565946594) (lf 8117234002149041668108) (lf 1126030764565946594) (lf 1126030764565946594)) (node (lf 3473719) (lf 8191246171619522560036) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 548899) (lf 3342661) (lf 990895278289092668) (lf 548899)) (node (lf 128104447402149) (lf 1135043458626453624) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 9395658764) (lf 7449731087) (lf 7449731087)) (node (lf 69826438291503) (lf 8781388846397831544844) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1155085) (lf 3408249) (lf 9445723866517553774662) (lf 1155085)) (node (lf 134702859460773) (lf 1026943867054456860) (lf 134702859460773) (lf 134702859460773)) (node (lf 8255168603) (lf 1466436) (lf 8255168603) (lf 8255168603)) (node (lf 113643749955258445950943288) (lf 1062934181702746126) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 31337759285257) (lf 878300893987373086) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222026781) (lf 116561655726164) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371950412022486253726) (lf 846751500762988552) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 8559982885914686996500) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1843393) (lf 1135014320561684532) (lf 1843393) (lf 1843393)) (node (lf 1728707) (lf 15436677222) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 114358336749576) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244303) (lf 936833390257668122) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597603) (lf 3359063) (lf 936857579513495620) (lf 1597603)) (node (lf 163834346553378) (lf 8265006119719660945432) (lf 163834346553378) (lf 163834346553378)) (node (lf 15101206735) (lf 417806) (lf 15101206735) (lf 15101206735)) (node (lf 111830139851395718072385586) (lf 108861046964236) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 13959790728) (lf 105562444947520) (lf 8560280156475442823248) (lf 13959790728)) (node (lf 1564851) (lf 1008900885134966814) (lf 1564851) (lf 1564851)) (node (lf 68725987057755) (lf 1112511167039520838) (lf 68725987057755) (lf 68725987057755)) (node (lf 8523833403) (lf 1044938474622779406) (lf 8523833403) (lf 8523833403))) (node (node (lf 17044376608787) (lf 107213927809064) (lf 17044376608787) (lf 17044376608787)) (node (lf 139101174472891) (lf 105564793733166) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101305041) (lf 81372987424776) (lf 15101305041) (lf 15101305041)) (node (lf 70927023841377) (lf 8117414150532183326740) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10773348927599102173188) (lf 1008913531800387648) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 8486466157489772093634) (lf 9372063005305799114848) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 128108608659657) (lf 9445723832432693313544) (lf 128108608659657) (lf 128108608659657)) (node (lf 3490077) (lf 8707800036183045177370) (lf 3490077) (lf 3490077)))) (node (node (node (lf 10000375941) (lf 3514795) (lf 15838576708) (lf 10000375941)) (node (lf 7449468943) (lf 105564659515420) (lf 7449468943) (lf 7449468943)) (node (lf 64327672045637) (lf 990890334245060628) (lf 64327672045637) (lf 64327672045637)) (node (lf 2007157) (lf 129751768203276) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 1008913529116033048) (lf 129757271130206) (lf 46731190542357)) (node (lf 8120705081) (lf 102265856147496) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 14765416540) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 70926889492541) (lf 1062958370958917646) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 51129237069845) (lf 116559776407636) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 9298167918430513791028) (lf 8523358271) (lf 8523358271)) (node (lf 59930430971941) (lf 8781343808202534502408) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304358969537) (lf 9445624759837960749076) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 6641602578041397330052) (lf 1008922877850550356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1486246157188972610) (lf 806234502379896840) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8255283307) (lf 9395355660) (lf 8255283307) (lf 8255283307)) (node (lf 3244337) (lf 8117414159328276348964) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9740061028098481635332) (lf 3309933) (lf 114362497499206) (lf 9740061028098481635332)) (node (lf 417827) (lf 1008908577555300380) (lf 417827) (lf 417827)) (node (lf 12618104419007622332438) (lf 936847139790258212) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16980549845) (lf 891794094777597966) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 13422911516) (lf 2080579607) (lf 2080579607)) (node (lf 4094124059) (lf 837768498280611892) (lf 4094124059) (lf 4094124059)) (node (lf 105785658228184424664121374) (lf 17180917811) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224653533) (lf 999920069864292366) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10551960982613777399830) (lf 837765197531136046) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 8486511185782886891584) (lf 1581121) (lf 1581121)) (node (lf 134706081079461) (lf 8781496930589865377800) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326211) (lf 8781641052375011262484) (lf 3326211) (lf 3326211))) (node (node (lf 15503515811) (lf 1117015865977405536) (lf 15503515811) (lf 15503515811)) (node (lf 14832771277) (lf 1062924286098300936) (lf 14832771277) (lf 14832771277)) (node (lf 1639378441399517284) (lf 6936669403027247153164) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522875) (lf 8117504231320823922724) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 108864268189756) (lf 1204357)) (node (lf 128104447385737) (lf 1144052856904466556) (lf 128104447385737) (lf 128104447385737)) (node (lf 14966972615) (lf 1112510063635562508) (lf 14966972615) (lf 14966972615)) (node (lf 13503584176538181550126) (lf 103363488743436) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 147336437276676) (lf 3506553) (lf 9445732873716808532038) (lf 147336437276676)) (node (lf 9002857885867424759956) (lf 1144037459110920220) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967087323) (lf 135804450734148) (lf 14967087323) (lf 14967087323)) (node (lf 141303956283625) (lf 90164517175310) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10330428896601853558792) (lf 109964250300446) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723570860061) (lf 1008923975818674262) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010329681) (lf 9126920200) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887615) (lf 6936714443421567451156) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 319523) (lf 954870335869190202) (lf 319523) (lf 319523)) (node (lf 1459221259480481796) (lf 123159530176596) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9076870068535266394310) (lf 8781587002582412951560) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490067) (lf 1062934181703090202) (lf 3490067) (lf 3490067)))) (node (node (node (lf 1409359877) (lf 3490135) (lf 1044943972181000260) (lf 1409359877)) (node (lf 130304812884109) (lf 109961766223900) (lf 130304812884109) (lf 130304812884109)) (node (lf 5839167571) (lf 127555362160654) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 8707754992490189996044) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 756688309610414104) (lf 8560289163674697580624) (lf 10134659219)) (node (lf 1564823) (lf 8265006123018195828766) (lf 1564823) (lf 1564823)) (node (lf 68725987057749) (lf 13959618640) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980598971) (lf 557070) (lf 16980598971) (lf 16980598971))) (node (node (lf 10404224882845128286226) (lf 878307491728326696) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 106115557138605) (lf 9298167915131978907694) (lf 106115557138605) (lf 106115557138605)) (node (lf 6913040483) (lf 8707529810309797806088) (lf 6913040483) (lf 6913040483)) (node (lf 70927023611969) (lf 936830091722784788) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413499043) (lf 1116999922857476160) (lf 99517413499043) (lf 99517413499043)) (node (lf 128107132035271) (lf 136354877866086) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108608430249) (lf 9445732839631948070920) (lf 128108608430249) (lf 128108608430249)) (node (lf 3195173) (lf 122056126218266) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3457381) (lf 1044956066809086020) (lf 1006706695)) (node (lf 12752117926) (lf 138550008840220) (lf 12752117926) (lf 12752117926)) (node (lf 121510330785941) (lf 1044916485397217300) (lf 121510330785941) (lf 121510330785941)) (node (lf 8121131061) (lf 8560280119092047478796) (lf 8121131061) (lf 8121131061))) (node (node (lf 83418980732527781374738436) (lf 1135014318682636312) (lf 130857453863016) (lf 83418980732527781374738436)) (node (lf 12953526453) (lf 13423149096) (lf 12953526453) (lf 12953526453)) (node (lf 1135028616763703500) (lf 15570108467) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 68726792364093) (lf 990906273405468686) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 33537050976269) (lf 123156846174304) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341871) (lf 105565599039546) (lf 8523341871) (lf 8523341871)) (node (lf 59930162274341) (lf 7305649318299359805448) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303956119745) (lf 8560226080294565445652) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 8412526040113556504708) (lf 1117009268907638868) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1925325) (lf 135798813392904) (lf 1925325) (lf 1925325)) (node (lf 909419) (lf 1071933684510212108) (lf 909419) (lf 909419)) (node (lf 3375413) (lf 990882084149559332) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1188972293469052932) (lf 3285391) (lf 8707800060372300988486) (lf 1188972293469052932)) (node (lf 1466531) (lf 12885426204) (lf 1466531) (lf 1466531)) (node (lf 122609976533143) (lf 1071955128611618852) (lf 122609976533143) (lf 122609976533143)) (node (lf 16443416757) (lf 999880487445102606) (lf 16443416757) (lf 16443416757))) (node (node (lf 5838725143) (lf 117660831105052) (lf 5838725143) (lf 5838725143)) (node (lf 94905178124558541550665754) (lf 12081004596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202833862871) (lf 1044956071842349148) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527037) (lf 1153042459476590606) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966579355) (lf 11678081070) (lf 14966579355) (lf 14966579355)) (node (lf 11806492703664705601592) (lf 9371954901322555981888) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008066820260004) (lf 990866690986770440) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3178761) (lf 9445777882225291624468) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 1144037463741677664) (lf 1384489) (lf 1384489)) (node (lf 15906480269) (lf 98415686041612) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590605) (lf 84671790792716) (lf 139104127590605) (lf 139104127590605)) (node (lf 3309885) (lf 9445669804630327558180) (lf 3309885) (lf 3309885)))))) (node (node (node (node (node (lf 155653) (lf 3522881) (lf 140748495257636) (lf 155653)) (node (lf 7046766629) (lf 16644137080) (lf 7046766629) (lf 7046766629)) (node (lf 7449747535) (lf 1112492471449255948) (lf 7449747535) (lf 7449747535)) (node (lf 1135037413930598572) (lf 9445426597056309575692) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 11342651529) (lf 3391859) (lf 127556637229126) (lf 11342651529)) (node (lf 93091568025198314593337364) (lf 1638428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798001593970114710) (lf 12617932860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 846761396367736846) (lf 974935) (lf 974935))) (node (node (lf 14429642899) (lf 136348770959388) (lf 14429642899) (lf 14429642899)) (node (lf 855787295844221082) (lf 1135009372222488634) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202699612319) (lf 76974940848136) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513900345000124) (lf 1153049056546455566) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15100797081) (lf 878307492533633076) (lf 15100797081) (lf 15100797081)) (node (lf 17248559293) (lf 14228717652) (lf 17248559293) (lf 17248559293)) (node (lf 61029808136231) (lf 108860778528776) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195149) (lf 8707601877799440515098) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1335431) (lf 3211601) (lf 120958896275516) (lf 1335431)) (node (lf 1044936279962468488) (lf 11543969816) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 184724396580942) (lf 98417296834574) (lf 184724396580942) (lf 184724396580942)) (node (lf 1076488969238724782) (lf 9395798028) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1216014782356905990) (lf 3416479) (lf 120960238452816) (lf 1216014782356905990)) (node (lf 516119) (lf 17046683676) (lf 516119) (lf 516119)) (node (lf 16846151899) (lf 135805658841156) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 999889283538255886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10268893321) (lf 13087522846) (lf 10268893321) (lf 10268893321)) (node (lf 11658630518499585720348) (lf 15302230116) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123710025212113) (lf 1071931485486956552) (lf 123710025212113) (lf 123710025212113)) (node (lf 9445881521099734106334) (lf 8117306064141126238228) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1351717) (lf 1116999922454822970) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 9150621006130030886998) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1908841) (lf 129751499767816) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 8560181047596826542106) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630618117) (lf 3162463) (lf 999913472794427460) (lf 4630618117)) (node (lf 1062952877763625100) (lf 837761893560287260) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14698602707) (lf 98416223354900) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 8191291194421656813580) (lf 2056419) (lf 2056419))) (node (node (lf 14161240211) (lf 878300893584719896) (lf 9445804936808404729936) (lf 14161240211)) (node (lf 1515577) (lf 9371954882630858309662) (lf 1515577) (lf 1515577)) (node (lf 12839366271999406669852) (lf 999913472794427443) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 16846119099) (lf 130849266237454) (lf 16846119099) (lf 16846119099))) (node (node (lf 837756402512576650) (lf 107214062059566) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9298023808194401697964) (lf 8264979113515059462196) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 8634112179769926238370) (lf 693629113969360904) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 14167680482238421467200) (lf 1062930883168206868) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 125905692598437) (lf 116561655914580) (lf 125905692598437) (lf 125905692598437)) (node (lf 1044949476249747592) (lf 806221308240166920) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1117020816129425608) (lf 9445804897225986129928) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3522857) (lf 8191345245313766752282) (lf 3522857) (lf 3522857)))) (node (node (node (lf 10134560903) (lf 3506535) (lf 1062971565098647620) (lf 10134560903)) (node (lf 167130062766120) (lf 109963242799132) (lf 167130062766120) (lf 167130062766120)) (node (lf 134154714497172) (lf 936847139119169562) (lf 134154714497172) (lf 134154714497172)) (node (lf 7852564533) (lf 8781650055176219508748) (lf 7852564533) (lf 7852564533))) (node (node (lf 810731505810817156) (lf 13087637532) (lf 8560289170271767347292) (lf 810731505810817156)) (node (lf 12953526425) (lf 125355600674856) (lf 12953526425) (lf 12953526425)) (node (lf 53332690001951) (lf 15839158380) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768189) (lf 1153035862406725646) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10478164998020038606860) (lf 1597612) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114341567) (lf 136351925076026) (lf 17114341567) (lf 17114341567)) (node (lf 107598678076773038304034852) (lf 8707601867903835865096) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 1157563659344150720) (lf 127553281785876) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 2751782919) (lf 1026938375871692886) (lf 2751782919) (lf 2751782919)) (node (lf 1695883) (lf 990866690986631176) (lf 1695883) (lf 1695883)) (node (lf 16846266603) (lf 7305577262904345001996) (lf 16846266603) (lf 16846266603)) (node (lf 3359031) (lf 7674737337554715590692) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286727) (lf 3227973) (lf 9445804912619148918820) (lf 286727)) (node (lf 7046766601) (lf 17046790270) (lf 7046766601) (lf 7046766601)) (node (lf 5302181903) (lf 1112497969007476748) (lf 5302181903) (lf 5302181903)) (node (lf 1135037413527748780) (lf 7674584201973245181964) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7379454317793297612932) (lf 3539315) (lf 8191345269503022563398) (lf 7379454317793297612932)) (node (lf 101716973625493) (lf 1008923970718318620) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255152219) (lf 114361222430788) (lf 8255152219) (lf 8255152219)) (node (lf 2023639) (lf 10334978062) (lf 2023639) (lf 2023639))) (node (node (lf 7895918115861830975622) (lf 94568604327966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1126004372998078618) (lf 1116998272247857216) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9371954918371161194654) (lf 666607512983814152) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 7674539170375017906196) (lf 2089087) (lf 2089087))) (node (node (lf 1581209) (lf 12080734260) (lf 1581209) (lf 1581209)) (node (lf 565315) (lf 1135030264822464608) (lf 565315) (lf 565315)) (node (lf 128108608643271) (lf 8707754990291166740488) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326221) (lf 8117414153830718210074) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597579) (lf 3342673) (lf 130854501072956) (lf 1597579)) (node (lf 163831125229602) (lf 8264952076524132401176) (lf 163831125229602) (lf 163831125229602)) (node (lf 22549364817) (lf 135802974158862) (lf 22549364817) (lf 22549364817)) (node (lf 958563) (lf 1071933684510654476) (lf 958563) (lf 958563))) (node (node (lf 1155209) (lf 3441023) (lf 130855843250256) (lf 1155209)) (node (lf 1515687) (lf 6862945487022662680606) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 13289021510) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 891816085010481166) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416393353) (lf 1135014319085289502) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696718364) (lf 1135043457082949752) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15101321425) (lf 666607516205088776) (lf 15101321425) (lf 15101321425)) (node (lf 9408965512754617893054) (lf 846758098370002964) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348921001831055364) (lf 954870336271843392) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 127007083520135) (lf 138553498501216) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500738601) (lf 8560280116893024223240) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195163) (lf 114359544709146) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3375457) (lf 14764703812) (lf 9463472261)) (node (lf 909359) (lf 95669054717980) (lf 909359) (lf 909359)) (node (lf 1744981) (lf 936847138716516372) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 120955675049996) (lf 1859763) (lf 1859763))) (node (node (lf 46730922074131) (lf 878307490654584856) (lf 130856648556636) (lf 46730922074131)) (node (lf 8120639541) (lf 7084360464600666636328) (lf 8120639541) (lf 8120639541)) (node (lf 139103322218715) (lf 1062963873282097232) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 990900775847247886) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 8043618172539877081226) (lf 105564660129856) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1135012671898681516) (lf 105565196386356) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 55531981545509) (lf 8191047997842755108872) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304359002337) (lf 8117459186528457113620) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 125906229502117) (lf 1638595) (lf 125906229502117) (lf 125906229502117)) (node (lf 876623) (lf 1112470480947937288) (lf 876623) (lf 876623)) (node (lf 1925227) (lf 76970377461772) (lf 1925227) (lf 1925227)) (node (lf 3326251) (lf 8781713113267584204826) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 1153049056546455620) (lf 13356032135)) (node (lf 1466419) (lf 1135006070465789980) (lf 1466419) (lf 1466419)) (node (lf 52232641470535) (lf 891811143516471332) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712114389) (lf 738671705165299726) (lf 16712114389) (lf 16712114389))) (node (node (lf 954862087049461892) (lf 102263909990428) (lf 8781713150650979549278) (lf 954862087049461892)) (node (lf 16711622809) (lf 109962841129006) (lf 16711622809) (lf 16711622809)) (node (lf 69825364418591) (lf 15973376110) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224719085) (lf 15838576654) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 52228882915343) (lf 138551552737404) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819226783) (lf 8265096213702441074752) (lf 12819226783) (lf 12819226783)) (node (lf 134706081112293) (lf 103363220307976) (lf 134706081112293) (lf 134706081112293)) (node (lf 3227907) (lf 8191345242015231868948) (lf 3227907) (lf 3227907))) (node (node (lf 11745435815) (lf 15033524320) (lf 11745435815) (lf 11745435815)) (node (lf 1794187) (lf 1112511162878771208) (lf 1794187) (lf 1794187)) (node (lf 1941613) (lf 8559955859918876213260) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 8781541981979301953572) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 9518817198302440767492) (lf 3162439) (lf 1044938474622844988) (lf 9518817198302440767492)) (node (lf 128104447402121) (lf 1144050654123114616) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027448519) (lf 12013633548) (lf 14027448519) (lf 14027448519)) (node (lf 13503584176538450182222) (lf 9445471633052583362572) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 147336437276676) (lf 3424633) (lf 8560289158177139441734) (lf 147336437276676)) (node (lf 134702859460757) (lf 15033171996) (lf 134702859460757) (lf 134702859460757)) (node (lf 6376087579) (lf 974916) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 1071941381091704846) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10330428896601853558792) (lf 837756401438113822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 123158725492832) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 74771354206216) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 8707556838504631844884) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123158188507288) (lf 1144021519816441908) (lf 123158188507288) (lf 123158188507288)) (node (lf 1859779) (lf 16644636792) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 8117504215927661133832) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260687) (lf 10335322138) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7158066364012550996100) (lf 3408215) (lf 13288128580) (lf 7158066364012550996100)) (node (lf 103915460010125) (lf 105563317338136) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101206733) (lf 1466382) (lf 15101206733) (lf 15101206733)) (node (lf 2023669) (lf 8117459182130410602508) (lf 2023669) (lf 2023669))) (node (node (lf 1812111379) (lf 83572212072472) (lf 8707854109065387671632) (lf 1812111379)) (node (lf 1466535) (lf 1144008873956327454) (lf 1466535) (lf 1466535)) (node (lf 68725718605909) (lf 1112516664597741638) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114833147) (lf 1071960072789655566) (lf 17114833147) (lf 17114833147))) (node (node (lf 32437673631771) (lf 810740296400142376) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916399665325) (lf 13423198254) (lf 103916399665325) (lf 103916399665325)) (node (lf 17248821469) (lf 8117233999950018412552) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841345) (lf 8560136008302017871892) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 95119098552483) (lf 12886040640) (lf 95119098552483) (lf 95119098552483)) (node (lf 7896134315035445444742) (lf 9372081019704308629600) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608659625) (lf 8560289124092278980616) (lf 128108608659625) (lf 128108608659625)) (node (lf 3440927) (lf 8781587012478017601562) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074117765) (lf 3539297) (lf 15972810820) (lf 11074117765)) (node (lf 4228243471) (lf 13423181852) (lf 4228243471) (lf 4228243471)) (node (lf 51132995510293) (lf 1112510064172433428) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389599349) (lf 130851279847436) (lf 8389599349) (lf 8389599349))) (node (node (lf 46732801155093) (lf 10201686040) (lf 130856782774366) (lf 46732801155093)) (node (lf 3825541145) (lf 8265006128515753967656) (lf 3825541145) (lf 3825541145)) (node (lf 1008927827197329612) (lf 14764925020) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 70926889361469) (lf 1071965570347876366) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 33537051025421) (lf 116561320181844) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 136351522422836) (lf 4228341791) (lf 4228341791)) (node (lf 57731139018789) (lf 9445426594857286320136) (lf 57731139018789) (lf 57731139018789)) (node (lf 141304224751841) (lf 114359142055956) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8412526040113757855906) (lf 1026937276360065108) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1695949) (lf 846775145363636232) (lf 1695949) (lf 1695949)) (node (lf 893035) (lf 990868890009583628) (lf 893035) (lf 893035)) (node (lf 3260721) (lf 891802890871013412) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1188963496369373188) (lf 3342701) (lf 8117504250012521594950) (lf 1188963496369373188)) (node (lf 417811) (lf 1135009369000722460) (lf 417811) (lf 417811)) (node (lf 122609976631495) (lf 936838890433151012) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980549813) (lf 936830091722391566) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910023) (lf 13423370268) (lf 1677910023) (lf 1677910023)) (node (lf 4228341787) (lf 864790096044884020) (lf 4228341787) (lf 4228341787)) (node (lf 123710025195735) (lf 17181335680) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653501) (lf 1044956066809085966) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 10551960982613777367054) (lf 954870335063883822) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4362592317) (lf 123158187999296) (lf 4362592317) (lf 4362592317)) (node (lf 1099008067021611234) (lf 891787497708224520) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3514795) (lf 9445723839029763080212) (lf 3514795) (lf 3514795))) (node (node (lf 11745419399) (lf 1135030260728823904) (lf 11745419399) (lf 11745419399)) (node (lf 15906513101) (lf 1062924286836965384) (lf 15906513101) (lf 15906513101)) (node (lf 200119438647396) (lf 693631312992616460) (lf 200119438647396) (lf 200119438647396)) (node (lf 3178813) (lf 8191291207615796346916) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 8117459208518689669180) (lf 1335429)) (node (lf 128105521160329) (lf 864774695634042904) (lf 128105521160329) (lf 128105521160329)) (node (lf 16040714439) (lf 1044933529236733964) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452495) (lf 8117414146134136815628) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 918828891447050372) (lf 3539321) (lf 9445777909713082318918) (lf 918828891447050372)) (node (lf 9002839869819446395028) (lf 15301640220) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853203) (lf 122057803939908) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 891802890870751246) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1261038683667218440) (lf 954870333990141982) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 35738221977629) (lf 1144031964640034902) (lf 35738221977629) (lf 35738221977629)) (node (lf 70925010313297) (lf 990866690986328072) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304358756543) (lf 738671707312914452) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 811043) (lf 1008908580441292858) (lf 811043) (lf 811043)) (node (lf 11953940565910645915652) (lf 9150593983432754987092) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9076870068535266394278) (lf 9445669789237164769288) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227925) (lf 1071941381092048922) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2483101701) (lf 3539287) (lf 1071965570347876420) (lf 2483101701)) (node (lf 103365704188044) (lf 963857187447488540) (lf 103365704188044) (lf 103365704188044)) (node (lf 6107603027) (lf 130853897093134) (lf 6107603027) (lf 6107603027)) (node (lf 2007219) (lf 8781541968785162420236) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 878294296514854936) (lf 8781650092559614853200) (lf 10403094675)) (node (lf 2023615) (lf 105563719991326) (lf 2023615) (lf 2023615)) (node (lf 53332555767837) (lf 16577593424) (lf 53332555767837) (lf 53332555767837)) (node (lf 17114816747) (lf 120952453627918) (lf 17114816747) (lf 17114816747))) (node (node (lf 10404368998033204142098) (lf 954870334661230632) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472885) (lf 9371954891426951331886) (lf 139101174472885) (lf 139101174472885)) (node (lf 6778806307) (lf 8781316786604770230280) (lf 6778806307) (lf 6778806307)) (node (lf 70926889590881) (lf 9932668948) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125905692565667) (lf 1135012668542779456) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147913) (lf 138555109113976) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835899593) (lf 8707908112678497615880) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227941) (lf 127553684439066) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3539301) (lf 1062970465587003460) (lf 4764803079)) (node (lf 15973343398) (lf 1008901980485435420) (lf 15973343398) (lf 15973343398)) (node (lf 134705007206549) (lf 1112516661242298388) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566565) (lf 8781641047976964751372) (lf 8389566565) (lf 8389566565))) (node (node (lf 83418980840616371454885892) (lf 86870746972188) (lf 140753058660456) (lf 83418980840616371454885892)) (node (lf 12416622761) (lf 1135017068535447592) (lf 12416622761) (lf 12416622761)) (node (lf 1135030266232471756) (lf 15570722920) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 114852675792889672658419772) (lf 999913472794427406) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 51129237020685) (lf 123158389948512) (lf 51129237020685) (lf 51129237020685)) (node (lf 8523341855) (lf 13423296570) (lf 8523341855) (lf 8523341855)) (node (lf 64328208785445) (lf 7674584199774221926408) (lf 64328208785445) (lf 64328208785445)) (node (lf 1157564759124410592) (lf 8781587009179482718228) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 8412526040113757855876) (lf 1135023667417153620) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1679499) (lf 891811141637423112) (lf 1679499) (lf 1679499)) (node (lf 876643) (lf 1152998479010840588) (lf 876643) (lf 876643)) (node (lf 3391797) (lf 999889283538518052) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11342520455) (lf 3309935) (lf 8781587036667273412678) (lf 11342520455)) (node (lf 1466515) (lf 1116998268757737500) (lf 1466515) (lf 1466515)) (node (lf 1108007568553951430) (lf 1153057305299779620) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 9298276040562678857908) (lf 1044916484389896206) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893331) (lf 123154631229468) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559963) (lf 1135006073687605300) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025162911) (lf 1112516666074136668) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664395965) (lf 1044957166320730126) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14966579351) (lf 13087653934) (lf 14966579351) (lf 14966579351)) (node (lf 12953575613) (lf 125357211287616) (lf 12953575613) (lf 12953575613)) (node (lf 1099008067021611172) (lf 999873890375729160) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3211529) (lf 738675005847797786) (lf 3211529) (lf 3211529))) (node (node (lf 2751782949) (lf 15302418532) (lf 2751782949) (lf 2751782949)) (node (lf 1062970472298815628) (lf 806225706555179020) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 139104127590573) (lf 8117261023746805940236) (lf 139104127590573) (lf 139104127590573)) (node (lf 3350935) (lf 120957285662756) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 286725) (lf 3547567) (lf 9445723847825856102436) (lf 286725)) (node (lf 31338833158153) (lf 16644595832) (lf 31338833158153) (lf 31338833158153)) (node (lf 5436465167) (lf 98415686483980) (lf 5436465167) (lf 5436465167)) (node (lf 1067481769849749676) (lf 6936714439023520940044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 13490135177) (lf 3424627) (lf 129755660517446) (lf 13490135177)) (node (lf 93091568007182266614972436) (lf 136352864600092) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1794139) (lf 16577429564) (lf 1794139) (lf 1794139)) (node (lf 2040055) (lf 84666958954510) (lf 2040055) (lf 2040055))) (node (node (lf 10671546503) (lf 136352529055772) (lf 10671546503) (lf 10671546503)) (node (lf 1126004373065261234) (lf 109964049088576) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 140202699579551) (lf 8117197971152999383048) (lf 140202699579551) (lf 140202699579551)) (node (lf 9445872513899808129212) (lf 6936669407425293664276) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1581215) (lf 954870335466537012) (lf 1581215) (lf 1581215)) (node (lf 17248559289) (lf 14362935382) (lf 17248559289) (lf 17248559289)) (node (lf 108203214782563847118798886) (lf 8117459179931387346952) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244301) (lf 846761396904886298) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597575) (lf 3244369) (lf 122058407919676) (lf 1597575)) (node (lf 1044936279962452104) (lf 95667712540696) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 184724396580942) (lf 4563820558) (lf 184724396580942) (lf 184724396580942)) (node (lf 1144045712696787118) (lf 990868890010025996) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1216014783430647814) (lf 3539325) (lf 122059750096976) (lf 1216014783430647814)) (node (lf 93696104730989123072213014) (lf 1135043453861691420) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 936857586157355078) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 1071946878649925646) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10268876937) (lf 1116979578335592478) (lf 10268876937) (lf 10268876937)) (node (lf 11658900736126696767540) (lf 16644407416) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 141302345490653) (lf 1152996279987585032) (lf 141302345490653) (lf 141302345490653)) (node (lf 9445881521099734106302) (lf 8191093040436098662420) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 55528088969251) (lf 1135009370007896122) (lf 55528088969251) (lf 55528088969251)) (node (lf 98531217821735768159698950) (lf 125359358771296) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755045) (lf 130851011411976) (lf 66527500755045) (lf 66527500755045)) (node (lf 3490073) (lf 8707755000186771390490) (lf 3490073) (lf 3490073)))) (node (node (node (lf 2483200005) (lf 3277151) (lf 1044949469739221060) (lf 2483200005)) (node (lf 1433647) (lf 109962437394460) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 135799618699284) (lf 14430134419) (lf 14430134419)) (node (lf 2056403) (lf 8560226075896518934540) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 837753102903230488) (lf 122060555403356) (lf 7748434236364146507923)) (node (lf 4362543157) (lf 810742502201393192) (lf 4362543157) (lf 4362543157)) (node (lf 12839492374438441861148) (lf 999913478498795600) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 9372081034554964132026) (lf 140746078846990) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 981871590588432522) (lf 107214464712756) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1135012671898730676) (lf 102266661453876) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1876069) (lf 7674539163777948139528) (lf 1876069) (lf 1876069)) (node (lf 14167680482238421270592) (lf 1153002877057794068) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 125906229469349) (lf 117661167542358) (lf 125906229469349) (lf 125906229469349)) (node (lf 127556839325832) (lf 98415417606152) (lf 127556839325832) (lf 127556839325832)) (node (lf 1117020816129425576) (lf 666609712007069708) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3162411) (lf 8560280126788628873242) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208302727) (lf 3539303) (lf 1071978764487606340) (lf 11208302727)) (node (lf 20401471528) (lf 1008905279020367900) (lf 20401471528) (lf 20401471528)) (node (lf 1098999269653364884) (lf 10335182874) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 7852433461) (lf 8781695091172493295628) (lf 7852433461) (lf 7852433461))) (node (node (lf 954846693886673028) (lf 95666840125468) (lf 8781650099156684619868) (lf 954846693886673028)) (node (lf 16711688377) (lf 126455112319016) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 15838666860) (lf 69825498701855) (lf 69825498701855)) (node (lf 139105067180253) (lf 14764703758) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1302559) (lf 136350985707640) (lf 1302559) (lf 1302559)) (node (lf 12819325103) (lf 138550948364346) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132963) (lf 8781388844198808289288) (lf 130307766132963) (lf 130307766132963)) (node (lf 3162371) (lf 129752305074196) (lf 3162371) (lf 3162371))) (node (node (lf 6912548903) (lf 14362894422) (lf 6912548903) (lf 6912548903)) (node (lf 1794243) (lf 990890333439754248) (lf 1794243) (lf 1794243)) (node (lf 16040943843) (lf 7674512144379207122956) (lf 16040943843) (lf 16040943843)) (node (lf 3408183) (lf 108862657576996) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548871) (lf 3260741) (lf 891816085010546748) (lf 548871)) (node (lf 89464347826474012186542088) (lf 17047249022) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 7449862223) (lf 936847138179645452) (lf 7449862223) (lf 7449862223)) (node (lf 1957999) (lf 90169349013516) (lf 1957999) (lf 1957999))) (node (node (lf 1155211) (lf 3252619) (lf 8560280150977884684358) (lf 1155211)) (node (lf 134702591025317) (lf 14362001436) (lf 134702591025317) (lf 134702591025317)) (node (lf 6241869851) (lf 135803645329476) (lf 6241869851) (lf 6241869851)) (node (lf 2039929) (lf 990876586591076366) (lf 2039929) (lf 2039929))) (node (node (lf 1253401) (lf 107213927727134) (lf 1253401) (lf 1253401)) (node (lf 1548349) (lf 1135012670757371968) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161129118) (lf 693629111150690312) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023726687) (lf 84672327663636) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1843353) (lf 13087703092) (lf 1843353) (lf 1843353)) (node (lf 581699) (lf 1144037464077221984) (lf 581699) (lf 581699)) (node (lf 131407277777095) (lf 8781541966586139164680) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162383) (lf 8560136011600552755226) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335443) (lf 3391829) (lf 140750105870396) (lf 1335443)) (node (lf 163834346455074) (lf 8264979098121896673304) (lf 163834346455074) (lf 163834346455074)) (node (lf 123709085573321) (lf 114361222430734) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007715) (lf 1152998479011282956) (lf 1007715) (lf 1007715))) (node (node (lf 1712269) (lf 3277185) (lf 140751448047696) (lf 1712269)) (node (lf 1515671) (lf 92369580261406) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 16577511494) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 12616957966) (lf 8389615675) (lf 8389615675))) (node (node (lf 828746454143238280) (lf 1144001176099864606) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 106115557187765) (lf 1144050656337707128) (lf 106115557187765) (lf 106115557187765)) (node (lf 17248821471) (lf 7305577260705321746440) (lf 17248821471) (lf 17248821471)) (node (lf 2105473) (lf 7305757411287486660628) (lf 2105473) (lf 2105473))) (node (node (lf 88255274414891845003001860) (lf 963877535526600768) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 139653010145376) (lf 127008023109831) (lf 127008023109831)) (node (lf 1621353597059760168) (lf 8707854069482969071624) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3277083) (lf 8117504225823265783834) (lf 3277083) (lf 3277083)))) (node (node (node (lf 10000343173) (lf 3440993) (lf 14898937924) (lf 10000343173)) (node (lf 3154436111) (lf 98967589650460) (lf 3154436111) (lf 3154436111)) (node (lf 51132995625029) (lf 1112503467102568468) (lf 51132995625029) (lf 51132995625029)) (node (lf 1728691) (lf 122055186694156) (lf 1728691) (lf 1728691))) (node (node (lf 15944596496389) (lf 954870333587488792) (lf 140752253354076) (lf 15944596496389)) (node (lf 4362543145) (lf 98967321215016) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218709) (lf 1071971072536854608) (lf 139103322218709) (lf 139103322218709)) (node (lf 68727732019261) (lf 999907975236206606) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15944730714125) (lf 107215270019136) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592315) (lf 1135017069340753972) (lf 4362592315) (lf 4362592315)) (node (lf 64328745951333) (lf 8559982879317617229832) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304359002305) (lf 8560181044298291658772) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 125905692565637) (lf 138551888470140) (lf 125905692565637) (lf 125905692565637)) (node (lf 876611) (lf 806229004821676040) (lf 876611) (lf 876611)) (node (lf 7449976939) (lf 891789696731037708) (lf 7449976939) (lf 7449976939)) (node (lf 3178801) (lf 846766894463025188) (lf 3178801) (lf 3178801)))) (node (node (node (lf 891803995751907463) (lf 3244397) (lf 1071986461069115460) (lf 891803995751907463)) (node (lf 434227) (lf 864793387331960860) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 1112497970618089508) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712114357) (lf 846758097832804366) (lf 16712114357) (lf 16712114357))) (node (node (lf 954862087250813060) (lf 107214866432028) (lf 9445795942803289505896) (lf 954862087250813060)) (node (lf 9150449853405299277976) (lf 954858790057574446) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 105785658228184424664186958) (lf 15972884590) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719069) (lf 15972810766) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 52228882882575) (lf 139649520590974) (lf 52228882882575) (lf 52228882882575)) (node (lf 17114325167) (lf 116561118134336) (lf 17114325167) (lf 17114325167)) (node (lf 130307766132901) (lf 8117414143935113560072) (lf 130307766132901) (lf 130307766132901)) (node (lf 3252619) (lf 8560280123490093989908) (lf 3252619) (lf 3252619))) (node (node (lf 15503532199) (lf 15033983072) (lf 15503532199) (lf 15503532199)) (node (lf 1925259) (lf 1044933528968298504) (lf 1925259) (lf 1925259)) (node (lf 200118431989860) (lf 8781316788803793485836) (lf 200118431989860) (lf 200118431989860)) (node (lf 3359035) (lf 9445624768634053771300) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1106053) (lf 3211591) (lf 1071960072789721148) (lf 1106053)) (node (lf 101716168319113) (lf 1144050657881211000) (lf 101716168319113) (lf 101716168319113)) (node (lf 14966989007) (lf 9396215820) (lf 14966989007) (lf 14966989007)) (node (lf 13503516619794991923246) (lf 846753700323491852) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 17985282052) (lf 3449251) (lf 8707863110767084290118) (lf 17985282052)) (node (lf 134702322458773) (lf 1117015860944044060) (lf 134702322458773) (lf 134702322458773)) (node (lf 6107586587) (lf 2023492) (lf 6107586587) (lf 6107586587)) (node (lf 13872496543863466164280) (lf 1153006175592333326) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1261021641035644936) (lf 864777999202385950) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 33539064504349) (lf 1638572) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332690051153) (lf 891787497707782152) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 8781343814799604269076) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 1335331) (lf 864793392365174842) (lf 1335331) (lf 1335331)) (node (lf 1459221260487139394) (lf 16913072252) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 127008828350631) (lf 8191291192222633558024) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293455) (lf 990876586591420442) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1089541) (lf 3424599) (lf 990900775847247940) (lf 1089541)) (node (lf 130304812884133) (lf 13423018008) (lf 130304812884133) (lf 130304812884133)) (node (lf 15101206729) (lf 974862) (lf 15101206729) (lf 15101206729)) (node (lf 2056437) (lf 8191246158425383026700) (lf 2056437) (lf 2056437))) (node (node (lf 1812127763) (lf 107212584484888) (lf 8781641085360360095824) (lf 1812127763)) (node (lf 1466519) (lf 95668115193886) (lf 1466519) (lf 1466519)) (node (lf 51133398294557) (lf 13959299123) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599019) (lf 108856349327374) (lf 16980599019) (lf 16980599019))) (node (node (lf 50029859676187) (lf 878300894658461736) (lf 50029859676187) (lf 50029859676187)) (node (lf 139100906021045) (lf 123156980039726) (lf 139100906021045) (lf 139100906021045)) (node (lf 17248821457) (lf 8191020976244990836744) (lf 17248821457) (lf 17248821457)) (node (lf 70927023808609) (lf 8781496937186935144468) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 99517145063587) (lf 13087801408) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486430125394151096454) (lf 126459138850916) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835915977) (lf 8707863076682223829000) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490079) (lf 9445669799132769419290) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 17180917828) (lf 11074183301)) (node (lf 7449468943) (lf 1409052) (lf 7449468943) (lf 7449468943)) (node (lf 64327135043605) (lf 1044916484390150164) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131109) (lf 140746884644876) (lf 8121131109) (lf 8121131109))) (node (node (lf 46732801187861) (lf 13087473688) (lf 140752387571806) (lf 46732801187861)) (node (lf 8120639529) (lf 105564391079976) (lf 8120639529) (lf 8120639529)) (node (lf 1135030266232520916) (lf 16577691740) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 68727329366109) (lf 1153030364848504846) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237069837) (lf 117659288035414) (lf 51129237069837) (lf 51129237069837)) (node (lf 8523341883) (lf 138550545711156) (lf 8523341883) (lf 8523341883)) (node (lf 64328745918533) (lf 6936714436824497684488) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304224751809) (lf 8117504222524730900500) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8412490009117514285188) (lf 14228217940) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679555) (lf 1112492471180820488) (lf 1679555) (lf 1679555)) (node (lf 7449960547) (lf 999876089398542348) (lf 7449960547) (lf 7449960547)) (node (lf 3309873) (lf 936838887815807012) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1188972292462395396) (lf 3162479) (lf 8191291226307494019142) (lf 1188972292462395396)) (node (lf 1482931) (lf 109964048203804) (lf 1482931) (lf 1482931)) (node (lf 122609976631447) (lf 12013830180) (lf 122609976631447) (lf 122609976631447)) (node (lf 16443547861) (lf 9932275726) (lf 16443547861) (lf 16443547861))) (node (node (lf 5838675991) (lf 116557561364508) (lf 5838675991) (lf 5838675991)) (node (lf 8254906427) (lf 109963243782196) (lf 8254906427) (lf 8254906427)) (node (lf 140202833862875) (lf 17180917879) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224522429) (lf 1062970465587003406) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10671579287) (lf 963865987097739310) (lf 10671579287) (lf 10671579287)) (node (lf 8657575999) (lf 9150593972437638709312) (lf 8657575999) (lf 8657575999)) (node (lf 1062977070778040484) (lf 936823494653018120) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3547567) (lf 8560289130689348747284) (lf 3547567) (lf 3547567))) (node (node (lf 15503581351) (lf 1135030264486920288) (lf 15503581351) (lf 15503581351)) (node (lf 15906611405) (lf 1071955126732570632) (lf 15906611405) (lf 15906611405)) (node (lf 139104127639781) (lf 7305604284502109274124) (lf 139104127639781) (lf 139104127639781)) (node (lf 3195197) (lf 8560226089090658467876) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1597573) (lf 3293515) (lf 8560181066288524214332) (lf 1597573)) (node (lf 828755251310133384) (lf 109961363554328) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16040845519) (lf 1112516660705427468) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 8560136003903971360780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750407) (lf 3187075) (lf 8781713137456840015942) (lf 25840603750407)) (node (lf 9002857884217955877012) (lf 15435874332) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16846135515) (lf 127555362160708) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 936838887815544846) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1261038683667202056) (lf 963877533244899358) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 68723839311925) (lf 15033794656) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922204) (lf 999873890375286792) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 140204578824415) (lf 7305649324896429572116) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 11208532131) (lf 1008913531397734458) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 138552693194836) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 120955406614536) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277077) (lf 1153006175592677402) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3195229) (lf 1153030364848504900) (lf 4630585349)) (node (lf 129754989961380) (lf 1008893184392282140) (lf 129754989961380) (lf 129754989961380)) (node (lf 14430150867) (lf 806229005626982420) (lf 14430150867) (lf 14430150867)) (node (lf 2056439) (lf 9445624755439914237964) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 94568201674776) (lf 9445732879214366670928) (lf 14161191059)) (node (lf 1368215) (lf 123155906297886) (lf 1368215) (lf 1368215)) (node (lf 68725987057693) (lf 990906273405468723) (lf 68725987057693) (lf 68725987057693)) (node (lf 17114816731) (lf 122052099473422) (lf 17114816731) (lf 17114816731))) (node (node (lf 10404369013426501156891) (lf 13087604776) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139101174472877) (lf 138550143057966) (lf 139101174472877) (lf 139101174472877)) (node (lf 7181492323) (lf 9445399573259522048008) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590849) (lf 990873288056537108) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229436579) (lf 1135014321366990912) (lf 125906229436579) (lf 125906229436579)) (node (lf 128107132035209) (lf 139654620758136) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835899561) (lf 9445777875628221857800) (lf 136904835899561) (lf 136904835899561)) (node (lf 3309861) (lf 129752707727386) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1543626759) (lf 3359079) (lf 1071977664975962180) (lf 1543626759)) (node (lf 15973466287) (lf 11677319196) (lf 15973466287) (lf 15973466287)) (node (lf 134155184283858) (lf 1112519959777230868) (lf 134155184283858) (lf 134155184283858)) (node (lf 8389566549) (lf 9445723834631716569100) (lf 8389566549) (lf 8389566549))) (node (node (lf 99516071190675) (lf 107212987154460) (lf 130857722298476) (lf 99516071190675)) (node (lf 12416622745) (lf 116559507521576) (lf 12416622745) (lf 12416622745)) (node (lf 1826911) (lf 15570231400) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658288700) (lf 1044949469739221006) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51131384569877) (lf 125357413204068) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953575611) (lf 1135017069743407162) (lf 12953575611) (lf 12953575611)) (node (lf 107598678076773038304280612) (lf 90169080578056) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 1157564759124410560) (lf 9445669795834234535956) (lf 1157564759124410560) (lf 1157564759124410560))) (node (node (lf 1368103) (lf 1144030866671910996) (lf 1368103) (lf 1368103)) (node (lf 1695939) (lf 936847137911209992) (lf 1695939) (lf 1695939)) (node (lf 1007723) (lf 5682263784414951669772) (lf 1007723) (lf 1007723)) (node (lf 3473717) (lf 1062939679261229092) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13490004103) (lf 3342703) (lf 9445669823322025230406) (lf 13490004103)) (node (lf 1482805) (lf 1135012667535654940) (lf 1482805) (lf 1482805)) (node (lf 1108007568553951382) (lf 103366106054716) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 991351) (lf 1062930883167813646) (lf 991351) (lf 991351))) (node (node (lf 10671562903) (lf 123158389325852) (lf 10671562903) (lf 10671562903)) (node (lf 138001528627387) (lf 864793394579767354) (lf 138001528627387) (lf 138001528627387)) (node (lf 140202833862863) (lf 630578715562180616) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104127525053) (lf 1071978764487606286) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14966841503) (lf 1135002772938129454) (lf 14966841503) (lf 14966841503)) (node (lf 17248559295) (lf 136352327729216) (lf 17248559295) (lf 17248559295)) (node (lf 1892455) (lf 1044909887320522760) (lf 1892455) (lf 1892455)) (node (lf 3227913) (lf 7305649328194964455450) (lf 3227913) (lf 3227913))) (node (node (lf 2751782921) (lf 1117018065000661092) (lf 2751782921) (lf 2751782921)) (node (lf 1695823) (lf 1112470481216372748) (lf 1695823) (lf 1695823)) (node (lf 130307497500845) (lf 8191048000041778364428) (lf 130307497500845) (lf 130307497500845)) (node (lf 3375425) (lf 127554355527716) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 548869) (lf 3178821) (lf 8781650068370359042084) (lf 548869)) (node (lf 57727112224777) (lf 16912572540) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989319) (lf 135799081828364) (lf 6375989319) (lf 6375989319)) (node (lf 1135037413930401964) (lf 738667309266403340) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 13490266249) (lf 3473779) (lf 130855172161606) (lf 13490266249)) (node (lf 103916265447589) (lf 138551887888412) (lf 103916265447589) (lf 103916265447589)) (node (lf 6376104027) (lf 1112510066856788028) (lf 6376104027) (lf 6376104027)) (node (lf 2089207) (lf 891797393312530446) (lf 2089207) (lf 2089207))) (node (node (lf 14429708439) (lf 138551552344092) (lf 14429708439) (lf 14429708439)) (node (lf 9224227824150620029082) (lf 1008911881190768704) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9371954918371161194702) (lf 8190984947447971807240) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9335178535360133824700) (lf 693635711039127572) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1843359) (lf 1008913530995081268) (lf 1843359) (lf 1843359)) (node (lf 1153027620231151800) (lf 15034024032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 108203214755541699262988326) (lf 8191246156226359771144) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3260685) (lf 7305757414586021543962) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1204363) (lf 3260753) (lf 127555966140476) (lf 1204363)) (node (lf 7181033507) (lf 7084360455804573614104) (lf 7181033507) (lf 7181033507)) (node (lf 22549241934) (lf 12013043726) (lf 22549241934) (lf 22549241934)) (node (lf 1144045712428351662) (lf 999876089398984716) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1216014783430770703) (lf 3359103) (lf 127557308317776) (lf 1216014783430770703)) (node (lf 1515699) (lf 1144050653250650140) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 1112503470458011718) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 1153011673150554126) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12416393365) (lf 1116999920575774750) (lf 12416393365) (lf 12416393365)) (node (lf 11658900736126696767516) (lf 16912842876) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15101321437) (lf 5682263782215928414216) (lf 15101321437) (lf 15101321437)) (node (lf 9445881521099733975230) (lf 8707601874500905631764) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894308389) (lf 1135014320964337722) (lf 55528894308389) (lf 55528894308389)) (node (lf 127007486189767) (lf 126458870415456) (lf 127007486189767) (lf 127007486189767)) (node (lf 57731273498665) (lf 140746616209416) (lf 57731273498665) (lf 57731273498665)) (node (lf 3522841) (lf 8781541976481743814682) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3318163) (lf 1071971067906097220) (lf 4630683653)) (node (lf 516143) (lf 1008898681950502940) (lf 516143) (lf 516143)) (node (lf 14698569875) (lf 891811142442729492) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 8781587004781436207116) (lf 2056371) (lf 2056371))) (node (node (lf 1220629) (lf 878304192119652376) (lf 127558113624156) (lf 1220629)) (node (lf 3825639465) (lf 11544100904) (lf 3825639465) (lf 3825639465)) (node (lf 12839492372788973043740) (lf 999913474472263760) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2072701) (lf 936857579513495566) (lf 2072701) (lf 2072701))) (node (node (lf 981886983952621706) (lf 102266125246522) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1135012671898730668) (lf 7822284277342989189172) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 59930162520133) (lf 84671522357256) (lf 59930162520133) (lf 59930162520133)) (node (lf 14167680481138641207360) (lf 7674737328758622568468) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 125905424130181) (lf 123158725681248) (lf 125905424130181) (lf 125905424130181)) (node (lf 127557309112456) (lf 806225706286743560) (lf 127557309112456) (lf 127557309112456)) (node (lf 1049465172316979368) (lf 738667307118739468) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3195179) (lf 8781641055673546145818) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355786375) (lf 3309929) (lf 1062977062656868420) (lf 13355786375)) (node (lf 20401618990) (lf 12080021532) (lf 20401618990) (lf 20401618990)) (node (lf 134155184283796) (lf 10335739930) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980582645) (lf 9445777877827245113356) (lf 16980582645) (lf 16980582645))) (node (node (lf 954862087250813074) (lf 98965375057948) (lf 8707908158857985982556) (lf 954862087250813074)) (node (lf 12416524441) (lf 136350717116456) (lf 12416524441) (lf 12416524441)) (node (lf 69825364451415) (lf 16577822828) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067180221) (lf 14898937870) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 17044242358287) (lf 136352529481848) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325087) (lf 13423345728) (lf 12819325087) (lf 12819325087)) (node (lf 128108474425509) (lf 9445471630853560107016) (lf 128108474425509) (lf 128108474425509)) (node (lf 3187075) (lf 130851816718356) (lf 3187075) (lf 3187075))) (node (node (lf 3154436131) (lf 1135024766928781398) (lf 3154436131) (lf 3154436131)) (node (lf 1925315) (lf 990866692798906376) (lf 1925315) (lf 1925315)) (node (lf 16846282987) (lf 81373255860236) (lf 16846282987) (lf 16846282987)) (node (lf 3424567) (lf 8117459195324550135844) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 286739) (lf 3293509) (lf 12617023548) (lf 286739)) (node (lf 92919941079177) (lf 1135043454868357240) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989263) (lf 1112503466565697548) (lf 6375989263) (lf 6375989263)) (node (lf 61030076833839) (lf 8191093036038052151308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1269899) (lf 3375481) (lf 8781641079862801956934) (lf 1269899)) (node (lf 103915996881045) (lf 1144031961552699420) (lf 103915996881045) (lf 103915996881045)) (node (lf 6376087635) (lf 557107) (lf 6376087635) (lf 6376087635)) (node (lf 13872528070710259515496) (lf 1044919782924828686) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 13745439023113) (lf 783713205909569566) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738222026805) (lf 1144019870012129344) (lf 35738222026805) (lf 35738222026805)) (node (lf 9371954918370892693662) (lf 738665108095483912) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 8117261028144852451348) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15101075609) (lf 1116999922052169780) (lf 15101075609) (lf 15101075609)) (node (lf 1630403) (lf 15302459492) (lf 1630403) (lf 1630403)) (node (lf 131407277777063) (lf 9445624753240890982408) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211535) (lf 891797393312874522) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597587) (lf 3490133) (lf 8560280145480326545468) (lf 1597587)) (node (lf 163834346553390) (lf 7822284261949826400280) (lf 163834346553390) (lf 163834346553390)) (node (lf 14027448521) (lf 135803645329422) (lf 14027448521) (lf 14027448521)) (node (lf 679987) (lf 7674737324360576057356) (lf 679987) (lf 679987))) (node (node (lf 1712265) (lf 3309953) (lf 8191345275000580702288) (lf 1712265)) (node (lf 2023609) (lf 963864888861179934) (lf 2023609) (lf 2023609)) (node (lf 53332555817045) (lf 1112510067527876678) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833435) (lf 990895278289027086) (lf 8523833435) (lf 8523833435))) (node (node (lf 1269787) (lf 1144021518340046878) (lf 1269787) (lf 1269787)) (node (lf 106115557187757) (lf 1144052855360962684) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474257) (lf 7674512142180183867400) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841401) (lf 103364025614356) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10773348927598900822020) (lf 1008911878976176192) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044231) (lf 9298276029010826690656) (lf 127008023044231) (lf 127008023044231)) (node (lf 136904835916005) (lf 8781641045777941495816) (lf 136904835916005) (lf 136904835916005)) (node (lf 3326235) (lf 8560226083593100328986) (lf 3326235) (lf 3326235)))) (node (node (node (lf 11074084997) (lf 3490145) (lf 15570108484) (lf 11074084997)) (node (lf 4228243471) (lf 102266124582940) (lf 4228243471) (lf 4228243471)) (node (lf 46734814781461) (lf 12013699092) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056518695862450) (lf 127552744914956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 29139004497941) (lf 1008889888743620632) (lf 127558247841886) (lf 29139004497941)) (node (lf 4362543129) (lf 900822191330246696) (lf 4362543129) (lf 4362543129)) (node (lf 139103322218701) (lf 14764703795) (lf 139103322218701) (lf 139103322218701)) (node (lf 70926889492573) (lf 1044943972181000206) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537051025429) (lf 13423181963) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592287) (lf 123157382692916) (lf 4362592287) (lf 4362592287)) (node (lf 59930430971973) (lf 8707556831907562078216) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358969569) (lf 8781541973183208931348) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 125906229436549) (lf 963886881576763476) (lf 125906229436549) (lf 125906229436549)) (node (lf 876635) (lf 1112473779482869768) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 936825693675831308) (lf 7315742819) (lf 7315742819)) (node (lf 3211569) (lf 7305757420083579682852) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1122313) (lf 3260781) (lf 1153052355081388100) (lf 1122313)) (node (lf 483379) (lf 109963645501468) (lf 483379) (lf 483379)) (node (lf 12618104422856248672278) (lf 936838887815667748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549861) (lf 81368424022030) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 107215269134364) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 11678351406) (lf 1531963) (lf 1531963)) (node (lf 105784551419033653416149022) (lf 16577839214) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719037) (lf 17180917774) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 52231030431759) (lf 139651064365182) (lf 52231030431759) (lf 52231030431759)) (node (lf 17114325151) (lf 8412724209487914467392) (lf 17114325151) (lf 17114325151)) (node (lf 134705812644005) (lf 8560136001704948105224) (lf 134705812644005) (lf 134705812644005)) (node (lf 3318163) (lf 8707854076080038838292) (lf 3318163) (lf 3318163))) (node (node (lf 11745419427) (lf 1117015862219309152) (lf 11745419427) (lf 11745419427)) (node (lf 8634058124478226382986) (lf 1112516660436992008) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 200119438647402) (lf 9445399575458545303564) (lf 200119438647402) (lf 200119438647402)) (node (lf 3506491) (lf 114360215797796) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3227975) (lf 1153024867290349628) (lf 1138821)) (node (lf 128105521160357) (lf 1144052853146370172) (lf 128105521160357) (lf 128105521160357)) (node (lf 16040730831) (lf 16577036300) (lf 16040730831) (lf 16040730831)) (node (lf 13503584176538449985582) (lf 7305757406889440149516) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 17985404941) (lf 3473785) (lf 8781650087062056714310) (lf 17985404941)) (node (lf 9002857885867424759972) (lf 1135030259721961500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8255135771) (lf 120958292295748) (lf 8255135771) (lf 8255135771)) (node (lf 13872528070710259417144) (lf 846766893925957646) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1261038683667218452) (lf 878307491057238046) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 68723570860085) (lf 963886880033259604) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329693) (lf 936823494652575752) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 9445426601454356086804) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 303139) (lf 878307492936286266) (lf 303139) (lf 303139)) (node (lf 1459212463387459588) (lf 17047289982) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 131407143297191) (lf 8560226073697495678984) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326223) (lf 1044919782925172762) (lf 3326223) (lf 3326223)))) (node (node (node (lf 872488965) (lf 3473751) (lf 999907975236206660) (lf 872488965)) (node (lf 130303739076749) (lf 123155503644696) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322191048) (lf 2023438) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007267) (lf 8560181039900245147660) (lf 2007267) (lf 2007267))) (node (node (lf 82814444134824463330082835) (lf 711652313336627224) (lf 9445723872015111913552) (lf 82814444134824463330082835)) (node (lf 1564839) (lf 900822190659158046) (lf 1564839) (lf 1564839)) (node (lf 68725718605853) (lf 13960110160) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599003) (lf 114354578554894) (lf 16980599003) (lf 16980599003))) (node (node (lf 32437539397651) (lf 878304193193394216) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100906021037) (lf 9150593962542034059310) (lf 139100906021037) (lf 139100906021037)) (node (lf 1153045214564942032) (lf 8559955857719852957704) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023808577) (lf 891794094777991188) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905424130211) (lf 1116998270033264704) (lf 125905424130211) (lf 125905424130211)) (node (lf 8486466157489704943750) (lf 136354743648356) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915945) (lf 8781650052977196253192) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522847) (lf 120956614574106) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1105927) (lf 3391845) (lf 999920069864292420) (lf 1105927)) (node (lf 61027123585039) (lf 136350985551900) (lf 61027123585039) (lf 61027123585039)) (node (lf 12544308438262509879316) (lf 1044933529773604884) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121131093) (lf 8191345237617185357836) (lf 8121131093) (lf 8121131093))) (node (node (lf 83417800140907063963435012) (lf 1116999920173121560) (lf 129757942218856) (lf 83417800140907063963435012)) (node (lf 8120639513) (lf 954873083440300072) (lf 8120639513) (lf 8120639513)) (node (lf 1135030266232520908) (lf 16577708126) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 68727329366077) (lf 13959299086) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569883) (lf 117660831809622) (lf 51131384569883) (lf 51131384569883)) (node (lf 4228243487) (lf 8265006138411358617658) (lf 4228243487) (lf 4228243487)) (node (lf 64328745918501) (lf 738665110243147784) (lf 64328745918501) (lf 64328745918501)) (node (lf 141304224555201) (lf 8191291198819703324692) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8412526037914533249156) (lf 14228676692) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1794253) (lf 98415418048520) (lf 1794253) (lf 1794253)) (node (lf 8255299691) (lf 1044912086343335948) (lf 8255299691) (lf 8255299691)) (node (lf 3326257) (lf 11006410788) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1188972293469052934) (lf 3211631) (lf 8560226107782356140102) (lf 1188972293469052934)) (node (lf 1532083) (lf 954868679756480540) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 1044933530847346724) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443547829) (lf 990873288056143886) (lf 16443547829) (lf 16443547829))) (node (node (lf 5838659603) (lf 116561319460892) (lf 5838659603) (lf 5838659603)) (node (lf 8254873627) (lf 1008905284121002036) (lf 8254873627) (lf 8254873627)) (node (lf 123710025195679) (lf 17181892736) (lf 123710025195679) (lf 123710025195679)) (node (lf 139104664527069) (lf 1071977664975962126) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12819095707) (lf 1008901983371526190) (lf 12819095707) (lf 12819095707)) (node (lf 8657575997) (lf 9298167925027583557696) (lf 8657575997) (lf 8657575997)) (node (lf 1099005867797004452) (lf 9127362568) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3383707) (lf 9445732846229017837588) (lf 3383707) (lf 3383707))) (node (node (lf 15503515783) (lf 1144037459983581280) (lf 15503515783) (lf 15503515783)) (node (lf 14832738445) (lf 1153019920025387016) (lf 14832738445) (lf 14832738445)) (node (lf 139104127639725) (lf 7674539165976971395084) (lf 139104127639725) (lf 139104127639725)) (node (lf 3277117) (lf 8781587017975575740452) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1138823) (lf 3342667) (lf 8781541995173441486908) (lf 1138823)) (node (lf 1044936279962468516) (lf 1008889885857382424) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1071978771065200838) (lf 1153019920293822476) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 1144045712696983758) (lf 891789696731480076) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 43433863667727) (lf 3219847) (lf 9445795924111591833670) (lf 43433863667727)) (node (lf 516153) (lf 16643981340) (lf 516153) (lf 516153)) (node (lf 14832853147) (lf 135805256138820) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 11006148622) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893333) (lf 1008893187278503966) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311901) (lf 1135030262943416416) (lf 68723839311901) (lf 68723839311901)) (node (lf 1585337444088922192) (lf 1044909887320080392) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 140204578824383) (lf 7674584206371291693076) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 15235063971) (lf 12483387450) (lf 15235063971) (lf 15235063971)) (node (lf 12027664488512300269574) (lf 9298276022413756923988) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076870068535266164902) (lf 122054918258696) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375385) (lf 7674737332057157451802) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409392645) (lf 3277149) (lf 13959299140) (lf 1409392645)) (node (lf 129753983254668) (lf 1144001175226662940) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698586323) (lf 846775146168942612) (lf 14698586323) (lf 14698586323)) (node (lf 2023635) (lf 114358605185036) (lf 2023635) (lf 2023635))) (node (node (lf 10403111059) (lf 107213927677976) (lf 9445777915210640457808) (lf 10403111059)) (node (lf 2023591) (lf 9150593953745941037086) (lf 2023591) (lf 2023591)) (node (lf 68725718556701) (lf 990906279244038224) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816699) (lf 127550328700942) (lf 17114816699) (lf 17114816699))) (node (node (lf 10404369013426366930962) (lf 1135014319756378152) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100905971885) (lf 139649654702126) (lf 139100905971885) (lf 139100905971885)) (node (lf 15504023779) (lf 6051225685288554807304) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 999880487445495828) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 99517413531813) (lf 1144019867797536832) (lf 99517413531813) (lf 99517413531813)) (node (lf 127557309112518) (lf 139654889193596) (lf 127557309112518) (lf 127557309112518)) (node (lf 128108474212521) (lf 8781713103371979554824) (lf 128108474212521) (lf 128108474212521)) (node (lf 3375401) (lf 130852219371546) (lf 3375401) (lf 3375401)))) (node (node (node (lf 2617368583) (lf 3408231) (lf 1153042459476590660) (lf 2617368583)) (node (lf 130854635823270) (lf 837768490630152220) (lf 130854635823270) (lf 130854635823270)) (node (lf 120960574963860) (lf 98416626008090) (lf 120960574963860) (lf 120960574963860)) (node (lf 8389566517) (lf 8560289126291302236172) (lf 8389566517) (lf 8389566517))) (node (node (lf 117110136283283) (lf 107213658325020) (lf 140753327095916) (lf 117110136283283)) (node (lf 16711622837) (lf 9298167911833444024360) (lf 16711622837) (lf 16711622837)) (node (lf 53332690034719) (lf 16577790056) (lf 53332690034719) (lf 53332690034719)) (node (lf 141304224768237) (lf 1062963868517138446) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 51131384569869) (lf 1409163) (lf 51131384569869) (lf 51131384569869)) (node (lf 12953575599) (lf 123157785346106) (lf 12953575599) (lf 12953575599)) (node (lf 107598382910851810972958756) (lf 8117306057544056471560) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 1157564759124213952) (lf 120956211920916) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 2751782947) (lf 1008923973604081750) (lf 2751782947) (lf 2751782947)) (node (lf 1794255) (lf 12013600776) (lf 1794255) (lf 1794255)) (node (lf 16040960235) (lf 6936642381429482881036) (lf 16040960235) (lf 16040960235)) (node (lf 3506485) (lf 1071946878650187812) (lf 3506485) (lf 3506485)))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 120959567364166) (lf 92919001325703)) (node (lf 33538661720085) (lf 1144019866924613660) (lf 33538661720085) (lf 33538661720085)) (node (lf 1108003719927611542) (lf 135802303053884) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040503) (lf 1153002877057400846) (lf 1040503) (lf 1040503))) (node (node (lf 14429659287) (lf 1138716) (lf 14429659287) (lf 14429659287)) (node (lf 138001394393243) (lf 109963646435386) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202833862815) (lf 5460866824533992112136) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 1153043558988234766) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 999903581552459926) (lf 837768496066019380) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953559225) (lf 138551351017536) (lf 12953559225) (lf 12953559225)) (node (lf 61029942616135) (lf 1071931485487398920) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326217) (lf 7674584209669826576410) (lf 3326217) (lf 3326217))) (node (node (lf 3825541157) (lf 15436636262) (lf 3825541157) (lf 3825541157)) (node (lf 5436465223) (lf 1112473779751305228) (lf 5436465223) (lf 5436465223)) (node (lf 139104127393965) (lf 8559982881516640485388) (lf 139104127393965) (lf 139104127393965)) (node (lf 3440961) (lf 129753378816036) (lf 3440961) (lf 3440961)))))))
set_option maxRecDepth 524288 in
private def p35455 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f63c1886b079617bc6c58e39247700dc04a5239885648de13492358faa20a2919c3cb243d48c61eb83d3245f1a2c3438506a45b0acc325859a8b5b16b41cc469b8d36193a915c03700e91eb643c87aca4531c5c28652278dc61bbc32752258aa23f5a911c20322bd48861ec83d30b1a187a90fd2150129487636c815f0bde440404b521b86fa0e14160521987aa0f6c90bc27b04f200ca90ad1010bdd484e1058ad8a4231004840520d806e4832907c6c70bdd4836105915c8fab211c3ea51e78086479a905c21b0252022a438c1e521dd143e42388708a17143c1ef850aa3230f841f48508a30b040c23e4a178d0e0da48c847278d0e1c9a507c3370d721c024dfc2e9044526ee5078a1713761cbc4df4a178e6e1cf450b4a07940e280a4f9c0730f1b1e3444e877893df482c4dbc9b713e646144f7520b830e2454494873d1249482629384d6903f207c1e852079012208a902c04324070254900c42523ff1e2c3fd882a8d471a14351516b8d0a45aa8fec0750efb22343be46a78d0a1a9a8dec44b09a1229e8de88a6a3f71e3c8fcc89f10d544a63429128a3ef0bac8945167805600a400b801f07c603fc8b342f984de04cc17c492d84de0be2489c34d06a2244c3f0892c915322a445349b793e626da8fac68505d21a828f9c49302d604ea8f8c0b30275202644f8808a3df04ec8f6d1070f01479e8f38092a2d717048b551eb820e47a621e847ea3cf0e5c8f2c78b0ff62042452c817111a1e42401c803100a22928f1c0d305051fb645487eca3c30dac12c51dba3b625b28efc1551e0d4776047833522ed476e4a5873712c947660f6859ca39b0d7c8e651d78aca193a8ead1a90505463e342918ea3a705ac830518f85d2463a8ccd1990505474634285bd0d41473e342918ea39b07ac12c51cb8c8a1c0a8e4c36d0c4527ae4f58a030e8226ca4efc363070d119e4ef8466941727ac39a8a0aa36319f432b90ff0d2a20c68de883093bf46c44ef51c782be3cca8ddc15d1bf51f861b491ba8eeb1dd43f0428384da0a0a8e2c6870d661c8a8e1c8a3105947068d98118a37f09d419d82d90ce60a628dec8a9111d281e503873d13651f0643f87c0a377023c13b86bf061546e60eb823aa36f035425d81331e1d277e4df874113ed224e3ff88951125247e07a80f113be461c48f51b58cde1c0a8d9c77311310a7613a829ca3631cd439b89aea35f023c181c277060546b613a82d9053146ae19d833f12961d044ac51a98fb622424f9d1a913e61cf44d751a98e761d044dd51a792b21cec4b4518786de461a8d2cf0502aa3cc28d1c6730e0546863ba8802a33f053472b47a3912a1e8a181c35d0605461e0478107230d20de41b886190fe21828cec6850cd2464c15586a0a3371a1433682df0d4146668ca81168f43228c3d048818f3e045a3bbc777110218c28cbd17f0f3d46563ed87a0a32714fc2ce47db91461f6a8c8c6bf0e4d1f8e3bb87e305492176454885c9e473c8c28d8f1ea233045c15291190f3d463e33386a0a31b191c160518b8d66193a8c4c67705351e9608582c08ee71dcc3d251878a0a05fa87cc27721f1284e13b86870d7e193a14bc275052d0a6e13a829a941f283c5098733136d43e635f90f8a30b1cfc507518390ba22a43cf51818ba617ba8bfc8a910610976359872484b7096c15b825ca2fb03fc096479d90f21e728bdc43d08c545e624f81448e1305dc0ba814904ee0c1431e82c08e0b1c2431a8704a2ef09dc35c830895970b441658acaa2eb1a143349168a2e709dc18148678d0a219a8b1c68522c515ee34481f10a82166a2bac5750c6e15ea433c2e90cd61a923b7cb7d17761ccc5de45ad901e16b43b7886690db21b4405c88d101545c615b8386a2df0b9435343b5871e0ed28b6c68522d70ba43534467942627bc39c89b688bf117c31c846685cf18d4322845c844b09ec08090fa81f70b9c13d80fb21f5088611082ab044945a617486a4a2cf03f407d850907d600ca8b2c2eb0d4d458e17586a4a2c319a434f515f8082457604a826522b71e0c44f87cea2b322743e251578716153c01e8398a2ab153c2f651538f0e454643c883ea29f0e2c2ac80490731453621f864ea29700ec10380748f931dbc3e45149824a038a8a3c3990edb1db44055145901e1ef642387bca28712843275141889603947b4513f8dee193a89ec5df0c0944ee052910304591f1e44f87c6a27309440525137814a440e88187c6a26b12941f74767a266102c3bc87670f1a092488a5133809244c6100912f80b601d2896c7810ece1f14895c5d9049608b2894c6670d45449e02482030aa606aa892c2e90439448e23786311066448645188828edb1db43c2809490272274409511f8f72227c3bd511d8ba617b288dc2a50fb2446645487e2a22f1f1444e8780a22b018405251138f1e029287ec36f0d6643f2888c0a5221f0f2c116510d814a442e3c09109913a1e32091c1230581441e44e87a8a20b1eac881c89f0f1d440643888470f111eee44687ba85470a84151837890032004427c851109d43fe21c846ea1fb1a1c27f874b0e4d43ee34481ed058143e61b4830aa1ef0da435f8306a1eb06dc0e3803297731a1c30e81f50b412b9e5dc85a715cd43ce0f6859aa1e303fc23e4ba38d021a0c5d150ef8a7216120e0c1b3038200ca347c67d0d1d) (ReplayFast.packedGroup 6 0x42562c683b4915f016488648ad814a002c11641e783ce077c13248a384ee4a5a384c08f0e1116b61c585ac914318f494a489f8086451a44ec03f23dd22561ff92b4911b0ffc213488b87164942444c04d2415221e20e909c910b107484a48718d0221c243fc68121dd161e34085868b0b1a042c2439787160e5a1cdc38b07350e561c5839487330e2c1cc446f8d0611ba349c68321fd19f633e86928d2f19f434b46918cfa1a4234ac67d0d2911c634184708e2319fc388470f8cfe1c3a1d2c38d07490e8e1c683a287430e341d048518b4a2e4a140c26d05010a161368284873f0e341cf482d84ee49a240cd09707fe20b2402c41d248d1fc640287f08f8720143e147b7900a1eda3d3c8050f4d1fee44a88188f3322543cc47718ff61dc23e5c7fb0f951ebe3fd87ae8f2f1fec3cb43d1913e0f42009c89f00251ee644f87b8816f214405b483990a220e2417c851105d1ec642887b090b321fc42c48839146220a43cc8a31141215e4518856908f211c45747f9908e1fe243ac87911591dae446876a902f223440b47e5913a1f923b2c89d0ec9210e44e8874903b22744214631911618c240dc8890c61206644286308fd3221c31843d190360f423f3c81d07a11f9640c83d0854b1fa415247998fce0a923b4c7e5054902de3cc80b680271da400947718ee2004a3b5c76b00251d963b28012a22b102c88a51d98d0a47da8e8c68923b14616222918484bb1a1c12e519d85d247422d7c5af2339464e3449192a2f3023c8bc4acb85aa2b2a8b2c68522c945863429160a2df1a148b751698d0a45a20a3c08f028d050e04781428293023c0a4414b811e052a1dbc38f076d0ec61c783b08e471a1c391430b84ee0c2a184c27706111cae343872a8e4b1a1c3924145811e0512224c3910891026e046809a8d4b1a1435246a18d0a1a8234fc6850d3d1ca63438728818b09ec062429984ea0a622cec6890b39168634485a08b331a242cc50f38d1243ca2cdc6890b35167e344859e87670e3c1d945438726150a878c68b21e111ee345847a89071a2c241447d8d1611f2240c68b09011906320922c92270d3c48951758b7a45d25d1c67d17454b1622584d2908b21e442251ef829a02cc8f78098a5870b04093828b01c54b06404877aa57f106c1f752ad893a4ab243dc84710f54af6386861680cb018c03252bb8afa171a032c06505814ae620e84990a4e142295bc86d0bd94ace02192b2a56b00dc959477f8ff61dfa959c42710461e0c04952b18db21312957c05b24554486152863122421f920edc2170581074e0ed801b03a54ab624d864ea12f425c2038409217547a68f4861e8437086c16052ab90a61fae15288050fd51eae44f87aaa553013c10c81daa54f1dec3c1c89f0f054a960e18220a5470e441f752a1806e4a2a80bd0110d9e405a87bc27721ed4a7e4d889c10e6a26e241fc83f10f220327e1c49909a537f67e18e5702ae37f27e1c15302be3f0a94ec6bd0e4d4a6e36c85eea2b700dc105809522b609a294cd15b04cd4a5e93484d6928724c44a682611285493e1e583c90db2493a94ac6430bce1674314447f8d1618e423f430784ee0c1a949c64f23d20e4c1f7407980f2102c1ff8ed68faf1fec3eb5291827e003c118528f8ebe1c1c3338760a51b14b438b875ea49f493c2f7528b841644ba441c8830c614a2602880bb01d54a1e1788d44a50b0bc47da52838046075293bc02303a11ed642887b4a4a3010c2a791469da320f4411486b90d6227c4114d158ebe494431240799a2a406203bc079000201da68ad0851a2a49dc7689081081e3b228f5c68b23d53b4668a86c71da2148c1f892818932135a3cdc88d0f3549fe059813e8f531ea444e8806a4fb213441ac89510690c1613b8304a4f70bac16052778db241fa8f4c5e70bca193a768cd1523d249dc2028ed0a4ef41e436c90729da33b4436c8ecaa3d334548f4927724d949e636384d6a4ef1b1c93ac499241147a68f4926da42241d42078ec6a4d7486c160869d0ec548c6189822ea3d334548f490790da241f429383d70d8e0ff4763841120f6427438b81850ebd47a62028ed108061014293923107ae345436383fd0da23b4c76a909d0e2e05ec28391e909a9425e416907b081a41d2416c4030802425a3d0c7a11059345680c926b015a3452935d24520e148f601783eea4530434072509d8a5a48a284ac7210a19363631b86430e0d3456922926b015e48f444f87cf1b1a099c1248d149b1b491493580af1a2a49bc20790950a5610446c683fd06e20ddc188909d24da05f40bc824122e62c02939c7170c4949c646e818511dd49be1208a54a4db1c5c923875f0a1a1d8435b86670e0d34567688dcd247e3452935d0791c5e48cc0219030a4d31ae418252678726193a932c24904cd1fd644f87f4a4c7145c262526185c20e1a926c3cb2499497e8ac8868a4bb04a416051f1879247c2928c24506e2099a84ed2511b1d425684a8e35247e361a6c6d09d1b191fde43c87f68f171fec3c5525b824a039292cc10d00e5495e0a98096a4ab1f3c13347c58f8a22743e6483d913e20f2929c68b08fd494684f923f1c79427684e923f1c75493e437915109894936178822ea4971264286524789321c5c92352498932491e292850ca48b101476452438ce21c02920c08f017645e291fc0372465)) (q (ReplayFast.packedGroup 6 0xc1aa32c657022e46cc33e54638c6618fc231546181e2517e069811691271cf4168867d11260de2a2ec3cb28b720942135459880a109ca0c80a4a8af177c30354558d661c9aa29c3f3086d498e2439262a7e705ac24993f30145514624c944f883a0fbaa26c0410129512e2018426a893506488a5447a81e2232a22c36f0e55510e28d8422a8834b642c2543f8fca21a42f7519187c24644283836f0e4950f60cc81e904595096a1281d4a73f177c9cf83ee8917016c243848a86cf0d9c96344af895e0e5aa1dc3e90c0950e624f84d2a86f0fa426954358a4a4bf2a19c051013550c625292c6a85f5054212542d893e052297ec41d25f950ae97c8778a85305e496354278d0a1712a12c19500254dae252936aa8471dac3c254218de214cc26b83e90c01507e885930ea83b065c009541ba5f22082a0cc7971055505e3f28820a73300ec9cc888d282b1dfc415512fa25e0e82a09c6f109a150460cb81aaa81f205c412540d9052109aa05d101012947fe8ff8094a81312341e85407807e0252897c5a7225d501613280a7280744243e6540180164f4a9ffc59105814ff688493e0a7f7008404553f980b247bc12487c90f2a02829fbc40b25c14fd62ef8624a7e71e5c40f53df8cee4f7a9f8c215041e07049f7c0b905814fb61cc880f10221ef43bf81ab27d7002c03a52e5807a4b929f4c6c70c1145168a281aaa6c310249b053e78efe01d2972d1330ab24b929f2c7eb11354f8e024855907354f86030840b014548a601e8397245201ca245c48b091200f41cf807301ea4f82914c44b24514f861cb8399073e0e84228853922454f7e0e58296a7bb174c1e853db8e2e187a9ecc251014d4f5e124822aa7ab09249e9c5d304594e6e0a4939b028944e62089138a7a30b2c34853cf89ae134c33886b50c9d4f36269844b072d0da635f83690e490d9e1b38148a26f44dc96b5329808e4ca29e5c8790db54f2696b910322294f1e2ac821aa78b041c240421b8b9a17b2109c21304354f0e2e99154a78310343f253bf8892193a9dec2dd053144862369120a77711649b853b9888a494a9dbc0bb02914ed61f781490d820c129d9c77b0f064ad29d8c0bd275f11cc22453ad837a00ca3f8c92d0fe218c2964c3a10746101c23751c388124b22417c82f103520ce21c846f08ae470c41953ab8046075a9d4c5d30462445c04b53a7a206029a9d2c47708914e2e1c7938aa747048416053a180d60b028f8d1f101454e7e1c99342a6434c84051539d8bbe44d60479134a7370d9c4165399840e44ba9cbc05900e54e569b98092a12b106c84a53938492065c888539185e60bdc89040c9832e06a4064876aa71f16342e3538d87f208dc029809aa717177c95f51e5a3ca4b2a9c4c0930f3a1e1a9c3c6f122514e163369354a70305240c39380a70745e40a4938189ae05dc416537f82d622729bec40f02d6029a9bdc0e30cf203929bcc53309ad4dde021855326eb02549b9d1e507314dc62f185e10c9d4dbe07180e50cf20a5a9b6c60707de1b1c24284c6a6d705e40a25369816605348f95367874209142be8622a5af17640cb92d6a6cb176491d878b103d03b607681a8a27f0fd41f784d70bc644fa9b1d2ad0c9e178c1f753618bb20f429afc64908f94d76207922ca6b707e403a53598bbe4a5a99bc40f266d4d5e0cf858b0a854d5616f86a2a6a702f42245351805a07529a7d33b255d22961d088a522294d36960807281db09f4073c0ed0032039a9a5c20124764a9c91553498dca193a9a3c4a70c9d4d1642f88570ab94d0e1fa860125471bdc37292ad2546193a9a0c05503aa00b4072533f86ca20b2950d33b25414cf6899933ba54e48ea99cc15b08a6479a99bc16b01454cd63c09333a2124c62998c45301b14cbe375864ea65b0fd4995c6f10c0122b63c487810f924424456532988a60e5a993d3190f1e1e0c04b53258886140423e53238f020262990d10b01314c7e3b187610d661caa98ec3690d7e1caa8ebc56b23ad4c6e29f859a8fd3157442c87e8a633092488a5317a21e48b298ac7490e054c4e1e983e10c094c4643082a4a61f104496e530d841601d4960d2c1072d048e0958122a61711e408553098f16024a983c55307314bee33887028f531ea497d53058e2e4882981c05101d54c062ac81970be2497c11652ff910e1c5c96d52fd8e2e141a97dc0b302a204ea082c101020a00ca97cd10901454bde3d6879301454bd60698070a5e705dc0a48305105a191431a846309b14bc633a84648f531ea496552ef832e08b2976c58d076144d620e9134a5d7019c01952e987d2221a973c6cf0bdd444e12491130f8e174c12483d1002208b2972d2c107314b8e16e8296a5c3092489b91eea5bf08b43e5881ea5bb016489c52db87d2187a923c19f248d4b66441885ea5af095411643a58c52142c2be846907494b56243881ea5a70674019413d891a04f2968c15b007e0262967c4a5110d4b360b687eaa597114c1cd52c380aa4b0a93fc48d24fd4b262bf83a0a58f02ec0a252b5806e024a94bc41b0b1a188a94ac493113949a602c80a2824f047c09382c0a4a3106c1d952478ace16242a1522d80b20292905c0bb01c947de04a8001014947be2e99147849208ba886c6bf06d20c1287fc251222943be0b591f30012028a84ec02d01c5425e2e682510c2d) (ReplayFast.packedGroup 6 0x9f40869593011e26dc7868fab007e1014acd80930f021e14884879b01ae0024aa3559d8dfa181aacdc2dd011e056c0ac8fb71f12063404783eb07b6135c339833f0dea3f043519595a35625924dbc27d021a564c9c48f53080a26dcaca95998f121e043e491090492565eaa380a7001604cc1155595812a010c79d49b7812e09f4086959327121e048778f610f06208c88487890f923d4c20283eb26320924aa38f4911c2029c916800b02ca34c4895822b1ece0bc4a3688871e5e3da48cd8339067e26dc2898428ab27023c0468e751ba23a2c9c4c03f016605349c480d6ab2305446fc558f871e0e44a86558d8e9244a2ac5c2e50ea2277aac4c1f504bd212638d817d0a1913be42484eeab0f0ddc3698744a8935124446558584ca0b341335583832e44aaaacc40500b2082caac55818df6193aabec499082a55f28adc37722b502d605a80f1027555fe26b84d307de1bec374845924cd55f6291850caaeb4c3c1289574aaf7551ca6fd10929bd53e620794f8aaf30924abbd5472aeb500c132557180a655c2ab9c24904c955c6119809a9147228c0a4432786ee0c9aa37c5d928dd55bea0a842aaab7016caad888caadb17640cb86152ac608b2ab3d56701493b4676884c4a82f505c211542ba85601caab5c0bb258e129c8bc9569a6f611740724b698e722da2941c0152505559e3ca887b0c2d55962049524aac71f2c43e556180ce0ed2aafc53f0b3121264248797014555762028059084e556ea0a8074aab3109ca0a922a864f1b4c193555785e2055c09f5555817e05d40a25553851e0742aa8c3830695553e107819d03a1553605c812101d1552e0aa813aaa93454c04b554784920292a88c5d92a2155162b885690c9d480690092d0aa8714542008428a0cb100c2009064a8770f5ca1d5541878e104c1e2553f8db2173490a553d88064ca49039442aa770794a9cc5390b0d54de19e8704a25f00f44118821104a2024409877d225e0e62a9ac403085148f604784a905fe48f2a47c40b291d54ce1dc843709f24bb22ebc5cd0bae1fa2a98c5df07ea514494e83ee915722ac38854dba98e536aa97c56d07f208dc89e536780c244244099367014954b613e82ef0d8e0d22a95c86b0bd954a601e8396aa4f010c1cb52d98a72153c2e892d910fd523e409910900c2523c0518469293550f6a1e887eaa4b016c1d0520d84924832a91c3972a4320fc260551f8ada180a984c4c510834c24420551d894a11cca8dc0c3089111863388460a8bf1bcc301541389321494a0942a18592517a08ec0f90d25045608e82a102295466165867caa2f00dca1753a180d24e82a8ad0ef0f01544e98790dcaa231c343094afd85e22bf2a87c059080a1e043c291090efa0294051807529ce03c41ab81e105a64462a17c059080a4afea17807294ef00b400d80e8906713ac41944578872115a513c3050291209e4138424943729dc50d80d1144d2d1e9008092944f033c5a34a1b944e286a517c38f257d289e51380d5145d4bb620d92ecaa1b03fc929550b905249963ea9264a47b48f40a45509802a4eaaa83d1a905095416a078426aa0701540749501805a075a9f2c34d27c953fe23494fd8816523a53bca1b14c2034c53b54fb880a1092a7cc16b24d153de0ac8092a9eb1bdc37690dea9e7133433886fea9e313fc1b78728a9df0fdc04d4af195e253bc526830f14a153be5788311062a2bcaa76c059285601d255bc16b05e22ada3d6c0b3007e1eb409f54eb8b1a09643114af1949e2bc418d8afc960753ac5868afb061e2c0aa75d4eb15fa0c5c57954eb86260c7457854e9a40e1092a73c03d00e553960218094a69b101405249f380b227cc052530384ea09ec9814c69a69a00f401d8c68a9c71bd426a54e184062b8aa6fc821084d43be8839109081e43baa6ec7831046109aa6dc54f0731536610182011a6d535e2b292aca72b010c9ca54d5820600caa69c593076d1eb63d687870131534634486870c51533e02c80a0a99b22a442554cb880a029a054c061081602a25aec321062a2d72a64c405084d531e9038426a98b011c1cb54c3884e011ca3f54c194ca29c418b8a96a97f082c1018d62a97b0fa41eb8600a7a319649e84a9d8b522a72a5dc0430eda0e5aa5cc3e907be52de34486870c3d52d601d94b380b201d2a58c069076952be02a80e2a95b02e4071530d807a4c3244fc38b113d01b61f283eb056a01b490b540d84ce01e43ea940ca95702cc0a794a9a6fa47ce88291f2a7df015407380e504ea4fbaa53c0650115529610c80b0a9472b645c785ab172552863c08094a93f105c21b549d8b9a100c3f252f9a5f21e02a4dc1650a1152661c18192a92f056c9689153098552564049328a927121c20083d0a9231e143c1880b10460e5c212844b0a26135226dc0610741135626a83d709b513268a884c8a42b485404c548f80c20e7aa46c4a502f21422a45d27f01b60c5c2635489907e131aa43c2f1103e1f2c11752f3a5e60512a42c7890f2a025400080a2a907174c118548180b60e7aa3fd207072d51f60aa947b8086024a305c5c122d1180e30183d90c1551e615e859ca8ef1e9c4295475894a051aa39c033242e07bc16046b58d6a1adc1f7435986b21c3aa38c01500460762a37c24b045d51b61dd8067212951ae1fb84d2a8d3196434a546786ba))) (q (q (ReplayFast.packedGroup 6 0x242c4b28187235504d647f80d7026a089c0a981552952408c862828f081e3fec02095990129089e09a809d11fe035c233827d011e31947db8fb902b6057c2078f0d1f120e0c14794851f021ef402081970352025463387812212028c053805900ba094c13086d7119104d647f80d708ce0fac0478017004e14b409a8fb702b6057c7868f8926f603941478f81008202543c487c925ae3efc97e8137887a117209ac3e30a5a0fac42484dd0e5a23fc06b846704ea05340a981552952408c66a8ccf19a60e0c144828f03263fec0bd8041032e0b0409881350666089c46488b1135e265428e8137109a1e8c08a805928460252113c1dd053e14744cd88cf05e60b3c11387ff0ffa1e64454891f0d6227da14fc84d10a61e8c8d082a3044e0a7c1a681171189089e1bc82cf03fe092446081eb117104d6047895912960d1c28e87e10616212c4b686a911520d443884131a3ba0cfc4ac88bd1296251c28e82cf069a20041bc409d91fe035c233816512e2054c0aa816b013a04c486290230a5a5262098c3eb07b60f8c299819309ae0e0c3a69249204902769c280d712e205ac47f8153029a0594233809d29523cbc7b482271ec1027e2938192813b035c47f8971013e05ac09a8131026605540a98165223e408c1478ffb0082065c04a87890f021f241158231079a02728b3c19112ed447e2339385201e415482682278a4e469a04fc135026204cc1c58043012a1e243c087c922120274acb83cb045d027604e809f0eca089c3f2497182ca25c44a0d11f270a023c7e080d70492459c8d78a07067e25048ed836d28a946be04788ff08ce005c0138f8902b23c34072844b29763e4a8b3c08f270a3f0416c819112ee0e1c1b18a02a23f4e140478fc101ae119c88f824922ce469e0c9897786720cec4bb51678a2614ac7d584050852208c4108783221247da88fc08f11fe119c1f583e31f12057c7db8527032614344efc2d913bd25c6047816511fe035c23383eb07c6092488f8fb90a5a221c0c9850d04b623ec1c1874d12e23e2418c897ca23f023c06b88ff02ca119c1f583db011a103c88f8f8902be3edc299819309ae1bc43a6824112da13944ac511f811e23fc23383830326144c29a85331f563edc0ad8f0d051e23ac7c04a0b891a552c8f680968d631ac43884a039416280a84ac03700b24ecc03a4c6785a60b3446449b78e5a4e144f549758a8a4e524b4c3b92129152e336854a8ff71cb439f874112d2259433993548fef017402f87988ed709243c091090f121f2498b46d798ce351c08d80af0f3e3eac3f1840500be551a366c2df0531152e16f86a48647096c4db41af88164d9a079c4cd01c9035e13e808f1d161b3474f81970082035c756815305e202643c487bd0f921fe40d4822b04c20c8a06bc08f1d16119c00b802701ae053473a81e301c9035e3668e9f0082065c13e80990f121e043c287bd220e06a40d780d71cea03cc0f1c44b29763ae2079c467002e009c07240d78f36065c61a808f1d1630c413e80b301b6035c225866105a61b5c17982f71d720e2c227854b0ed6220c07981e30ed11b360478e8b0d9a3ab41478e75029a09f4059897501321e143cd80db08961fdc77284531d711fdeacf83eb07b6136236bc08f1d160fac1ed927f1dca238419f84d88d9b30d40478e8b186209f41f1815305e2447c775925727521e04002800f0336441c3fb813f02721b3436c86d70da2124c24a81651dca3bbc77387fb0a4a492442687e10a3a266a88fc08f1d1609f488f86c70fee010c75c511f811e3a2c0a9916707da0f6c88f8608a2cf15149ca8eb8a23f0fb41ed81cb0c0125de8d389648fef054c178809906521fdc3c34975807e010473a828f1d3d23ee19691ae91d7010490148e587d60f6c29884d288cf119c09280e1021a0fac1ed808d031a134c47d88e51ba225d477248e5821a119c09283eb01c20f6c0c684d311f609f4046824912ee340c725805911ca0a3c7068197040200ec0d4911f00e12396047808d1c320bc40ab88eb11ca0d948b94977821a119c09283eb01c20f6c0c684d311f625d446d8d9c92eb055447f48fb811e02347458df91a8e236e01b8059012a1e143be807288cf0b7404788fb08ce3a2c0c080af031a45f4096916705720af47dc824904b225d448784e312ed119e233810d04fa4e2447d82dd11b60ae4ac948db91f60b7446d9592a95305340aa8f5e91b7119c47d82bd04b226dc07e814d02aa3d7c12488db121e05ac7b05389a71239d24dbc24911c9236e291916688cf26dc046808f1bf2379c47d82dd07d60f6c46d81511c9614c426b91bf067e1bd48948e5508ce52a48b39593815e04b2a54c08d011e37e46e88e4d28aa05ac1b7890a91b702340478df91ba223eca54852b030639340b588daa95302340478df91ba223ec16e83eb07c602bc0c0917d11b61424acd49b7811a023c6fc8de705ba52a247dc2dd011e02344db8de71bf223eca54c2991c3218d4178814f061223aa47dc08d011e26dc6fc8de707d60f6c47d81511c9652a40c684d6a95302344db8de7011e37e447d81511c960b7437a8e5522520cfc4b2818d235523ee046808f136e37e46f380b31c7e09f40869593049252a472688fb2b3f0cfc47048fb87d60f6c04688e524ea06040c6825b1c9623ec443851b1ca9566e0b58e4c936f) (ReplayFast.packedGroup 6 0xd22080c27b04ee052207ec10101fa52ba88bd1171861565633a8462ab2702ec02a828f01d54d1e2549346aacf0e5caabd2070855554e1eb83e90c11553e411954290571f2c415554d850e074aaa5c6350c8615daa9dc3b7078954ce34581070581509e3449426a3b7154c8ed552b87ea1bf493a52bd881a4af2a8cc66f0aed54461cc94e3a40e550aa69c28f03a511de08184769227012448954a9882654ca9f9c40f27e51ea602387a89007471440151f7880a47da113c255044d282e0aa8a0a86f31cf41bc5469881a54429bfc49326fd1eb60a687aca8430fd4a10546585ae5192a30c2c928c14fde03093f6a853100ca2152ff883a4bfa36bc2cb0dad508e24695568547458415148498a5a2122a00c04729ed01b6159806ca7cf0124983530b80764c1a034c06926154ce61c59338816f09cc05b52cb808e4b2a9ebc04d2a991ac6027954e89b7102c26d435586aa1ac29d9c5a72a754ea620d94d2a74f14cca715393859651a2967c179259d49fe0a8927e90e3169c43852b7a56e0e629c4c3f72ae113c619d84f0a6cf1d4c8ec52478bca491a8c2c68b23094676334919ca6ab0f84303533fa4ce109a98bc3f52b394bd63b2877900e94b4e1c783eea3db17648f652c5893e28ba933d207073145168a2808aa3db09bc1388230a3cf127c26b5145a3b2172288bc043228a445c04a51e586be097a8eec6390d4528a637e8a28a3b70e648e4d207289511de07f84772ad146be9bd845ca3570134092920aa35309cc1388043284651ea8d3d1c90c3d468624c852709a5461e02a9552a2cf010c8f292d0a28b09bc13893d6a23f4b14a9351118716479a3b8c405071609cc1388059007a109c3b8882a865309bc136815f0db20ca266ac05b29cd319e1ff95249453127c26c49f785f605dc0a149ef84a2457a4efc2eb0d4526de20c83ee935f208488488230f8e09244d2d4012a8d267e26583ee9337112ca5d49958722499a4bfc20b117a455a4bec5cb04a21044385956692ef03545144971817648a24b6c2370c1125961e4842492b354ac446495580762546100955a929719ac34f4947835e1de24a0c38d090e101c3f249298c4618841b785e709fe1c9a492c4a52851209e261840122a2209a48fc2070076557248ac3f72871244e8a28398921f080402c803b1217231403a48fb84025572467d329022d232620780a2918b1de4884877b0f8e4e4a460c249222122f69f388109173121c9e041b1a5ea06c245bc337267d189e20c841d0b31188631383e10c411b5e36b91a927a122c61fc809a912702ec0a1484b871e01ac969484582b605646b648038e52285c1b183468dbb1ab436e480189c604723ffc6550b561ff616a86908ff7041c0bf47a386ca09623c9c65f05050de6168865306261ab41bc88030db51b5e32c828089e30b6414bc673052d13be3aa82e52251119e32c9518879b199c34f432386da1ca2179c3650c490a8e0148017270a45b40eb4253813a0fac1ed808f011a005c0138e531f7e094c0a6815302aa3d9c81590cb01c6414c021818d09ae1b1c37e80d721b9094e1918eec845f16d430f40f381e6265209fc16b121d03ce4bf831d134903be8ac9107045e08ac1e7800f027d027647f808d011e02746fc8dd104fa094c36380ef06e20cec70c82f1064a1fcc884915904924934acb40ef81e6094c046808f013a37e4077830d02ae0bc472589b723ba251c04e808d1caa1bc412040efa3ba0234047809d1bf2119c70c833f117a25644a58947059e1fec099834d1caa0de448586f50ffe1ff472587a31152054425d811712a203bc07a8955230e10f44b6847d09ba1ac2079c2530546094c046808f013a37e42338017004e053c0ab8de701e6392a151c08d013a386419f895e84a7094c046808f013a37e46e884670546395417983cd0a6614b47258e4d02a205ac2778187116d13be046809d1ba2023c6fc82a31caa14b4726816b0a66392c2468513182230540c3840f122a244c16783790ffe1e8c3fb811701ea13ba1e6c08d013a023c6fc8e5505e60e0c70c42f382ae14cc72542a3811a023c04e8df90e5a4e1450388fb12be0ce414fce1905e2267a129c08d011e02746fc83eb07b6135c72581571c32094c72a938512ee26da129c08d013a023c6fc83eb07b6135c72581571c32374423383830ebe064c124816506de1c2c046809d011e37e40a88de702ae38641478e0d091a37441138e530e2e39340bf840f26fa0af43c9884509e212f412c897c844f10449d392d6826b1044ab34131a8324df204ec8ff07d60f6c09a809d0a66135c37a86f107d60f6c26b86c7011e089c0a98fbd02623e4a113d029201e04c602180d7812a1e242879180813b04d404e88ff270a089c0a980d707d60f6c26b8187032224a448a89251226194c44940d791fe089c0a9814d026a1b1c14f8253230223fc09a822702a64e14256809d01ae119c439850f0f16521404a840f0086403c19f833b121625940c391ab02610a7e47f822702a605349c2813508ce005c01386fd205a3cbc07284cd136e277c5014253a70a119c00b80272052437c7b2833f0dd203944b294f32355089e04789411f82061c0c289b6826b027447f808f026a4e1411389411f6e3f040c3818502be27bc7c4833f2b29089e09a9385013a23fc0a98155204643348b389ef067e)) (q (ReplayFast.packedGroup 6 0x5b760a68faa95372a6c52481a714cd25764a281a712b95b6e07f848090d721ac10d56d9809e38328edc04923b547268e4914eaa330e4c1ea83e70c0e546430256d79bce4ca472556d5880610047314f8b829a3e2a8e5c639239546968d2815302be3c3ab69c0f523615b4625d8f5eab031bf48f346e98dd256028c6c63d23195b3e8b38c4aad9b0a3c1a056cb88b202f407255db851e576ab64cb93172216a456c56c787ea134aaedc0552bb55b1633a845d0c9215da118c3cf04615b0e22990c8acaf0fc4b2b8523100e447ab2fc1d326a2597aaedc399072e151422595daad830e642a28602ad7f0ffc21256bd8186118ab5dc42510461e0c91d532380b2201c408880b22121dfc4129322ad732024b5bc0d1072d5ad60aa90eead67144caa0c40524094b8e07592e301c94b4eaa092d307895ac618e8a62acaf10542919656ad5f4c3c869511985a6016491680a303c24462b56c6670e055aae6688da90a3236c2384c70902895aa61e483cb25215a9e02695cb01d609ec16056a18a324812420c04302be2104b5056a588ae03d43d056a38f4e045ab50c6d324c55a7e1e085c8ad3b05140a48177060a20b42f18600985730a4615864ead370fa426c52bb8a8a4aeab4cc0432ca159362ec964caa1f48ec021950ea23303c41ab91188f431e8408b4fc38a463f0ab4bc0bb01c55a562508510ad270eec1d95557aaae0e62991d397080a53ec051810d0a264c8ab48c6fd07ea182231fc63f08b921fe37e8602906f136ca7e93e1222a07a443f883710015a3e9c286a30cd2075ab46c3630c495936021964cad1709d413c81d0ad133fc499c8f1ead0f208ca64568582925a0e061864ead0344a4351866b09b158ae13a962a82730bc4a41800f027159fe3a993849f5b057c0a98facacfb2c245948737164959ee20095a4acf31464211540ba81617ca976c58d25da52c430f91a708fa19143935677881e1f92b3ac6cf2bc559ce86d8da728da4222b38c677277959be8a884c697df4ce48634bed97de2fb4160566da74211e41db566b8a36586ab34c53107e2135a8e3d1c71ed9599e81681591ef150ae02c942aaccb1a1c3105663890e1302b30c5590a9e3ff2addd5bb289559661479658acbf0cd40a4401b805a006c075565d82b2057c7b9538f87724e3ab2dc0bb25855966b029186acaf1264a4756558a8a4dd2b29c6850d0e1d82b28c4052b45502e021940aac9f428c2298f52ac9b1044b25c255115b22b404a5649a68e052a4d2c0950f121e043e49109134951fea3f8426ac8f20b4886875eaa7f057ca9f56458ade19cc0e9532382ca064a077c2f102a603bc99156439012447ab20c3f10a5e527a309c67f0d02184ab1fcd3b08a636baadac28f2b6958f61f8852f086d5876b0e847cac7736444898fee9feb3fd4a368fe2ac730bc407749bf83d626fab1bc4032b45206e20095a286630d74198882c816f02dc40d563582b61b3c90a55d9abb201ca94acf5921724a547d75633880e5662b18c393033e00cab17c5ab1535533633785788e231c44a66851cac3f100cb0f562d8626099a2ebc5d50bad58ae16c82c0ac53010c8ffd1ff11191ea624687a8ac4f1034acc5625817a1172b11c5270932221234dc64f0ade1a6ab10c2f128dd187630e85c4ac3f173430a561d887a0392b0dd329107e5866246845302a2130ab0bc28b01cd58564358422ac271a2c343850aac23092c2ec819725bd583e2bf89feab43154cad0560d8a3610aa41dc83b0f4e233a34dc2c103b61a6c2e2560b8db2055c262518390e2460c46755f580b600f403a94810742335407a95f4ac1321ac2f9486d86be0e1a2f8c39910da17c2b03c6c709a91ede3db8852ac0b00b4a5756038b9a10243f253eb8b9a10241e84913807a453c2ac82011022244c3bf93eaac0311442269122ab730a3c02980e701d60434016807703f256e2affc7d52bb957f61b18728abf7145421194931045483e1fb849f241e1362afcd3dd104556f62e995bc8993132440646c18d820c22afbc597076d57d6349883710e157ce9f581a8abe307e4aad55ef833e150aaf6c4d708961b1ca94886d230157ae2be83b4abd34884ab855e78b1a0eda417c439105e115aaf2c6d92bc717342f755e18e3a1b12aefc1d7005a03aaaeec24b04cd576e075802d03b157660658764a68b14e49a28584abaf07e40ea55bfab7e203aae3c70b0c5104a609495c6abab1234a4e55d390d20014ae8d15927a54c062e99300817f02fc01955cf84ea09e40eb55cd808e536aae5c04d024202e407253e7911a481e90393e6ab93085410782c0ab8f0a2ca5755c5824202e4085545d8ba64bba95bd14f00921564405945d256d4ffe43593c2872b112c1ca4889877622249ff83b4ab5f1764ad755c3805a0742ae0c28f01cd56fe287911cab7b1b442f7543f8b9a50faad8c5d32b6156eea4e8820ab7308cc8c341db8422076aadbc0bf029556c6ad8925f25dd56d605d94aeab67127c0a355b18ab217b2ad7c24b0c294b161fb92c4ab5b127c9db53ad839e4eb29a8c01926a156ae13a827903b156a61eb83e90c0d334628a851b1b71313e6688453189d569e1ff84011b0d569602195a3a3fe109aad0c1971225567e34483b6a6c70fd49b1535587a64d52acec4092901566e200959989261f929e0c4870bb24f02acbc27504ee) (q (ReplayFast.packedGroup 6 0xfd49cf539184de4e429e7c3e9279d5cb635d83eeae570e5c1cc972988a24d12b93c7130c3d5c96886850aae471264a354837a212204c41b572182ca45e2b8fc40500b2506c212571d89c64092b8dc0610e2e1074452c6250c3e09142be88a4a5b71c5c97e841d25b522260338888ac070e34b01571980020014460571782aa3e22903d207084d5c5602485532aad5c4e01d820100e944062b29100907f0e6441f84c4ae23067c2c98c3aa96b0804a5a52bf87fe4afab87c2370c095c368d38258ae0f16349c597058c3e469c94e570384a2488a1f0c3e10c014f661dc949ea72f10449ec52c1a5824e5aa6dc40529b60004a2c570185520962b78d38501c559ae208870d212d18ce319863b2b9157c63b795f1177f1cdc5df55f18e5e2dfa5dfc73d177d5766397873516ed565e866905508a63da2a23c2b50c9a11f2a09c2e110d9500e026956a84c709241319546a75701d49bcd119272d0bfe25482fea6471bc49bc530380725762948c2ef28dd269612489a4936f1294047838f136d49ce11c94eea3ff442489c51eb82f245e28a4c239224f1bcca2b510f82aa4ad2516c3f5282515060f885410b39058614181610f621f7a515c2e50cd21d643514a278592034c142463f88be02ec094808f0c6618ec173804f00ca18fc0708121058257240ce81d7006619d44ca463f88be02ec173937b2b6a117421f8a268c6718cc31f463b8c9a18ec22e4a1f943e28b418a8a2a98f3015414781d898ef386c6ef81511be131ae63590cd0a2a42b2635c5170a32428a634d0d5214a146c8624c3b8bc2150a61cc05b07fe44bc2134c2989324bf48f5880489fb013c9d5808a89eb13f427a83ee9847013c0ea82db2b92019405f4c2187ea1bc4a2b4c0982aa024a600c44502060312464c05911911f2e33586a28f5f1ebc3e5929097f30104b284bf5a88e319a09dc7ab0275192e100864a86870d0c6484bed8c76193413a827b08ba03aa5edd44b1046568c3e38bd1800a44aa5e2c04d229129069338424923f129413b827b2e05242e20e92728c970164485446d8dfa13521a1d70719c611b4325891f0686192c15982b1054e0ad42b6959717d90d0e15982a704f209d45e28055148207640fc8223046e0d0c5e18043012a1e243ea8265048a092c5fa935923fe2f6a1a1c03d2ab6557461482b3056209649ac8343221d2f16325891f923e31dc5e8803d178a3004ad191ff07fa100c6358c790bbe500a48fc64b00922f145fc95a323fe594404a83cb08061e243e492ef048a247a5fccbc3040257c25e2c64b05660ac4981825908960e5c4058825084e512c20283ff123f30ec61c93591789192e15982a704ea09ec2d182230c962904604891f2606112c5fc805101c600f4a94810d0316203c9918c690f7a308c005912697f356845e8491f9786300448f8bf89813010cb2893771845290613c827500aa075a325c2b3054e168c11184210c9618ec2bb8c21016111b6b838ce308da0acc15385a3044629046108c092cd6568610195a0acd72f44611955984165572610c27904ea014c11b81d0948359ac5ef82b3054e168c1119559041630846048bdf04ea02543c2877d101601dc1cb80d101a62902b35cc091786082caf8d55d17f14b7611a9700a21f09943e787d10faa1f1c3be882900ea109c005910e88db5c1c2368bdf25ba55ec61d52dd8806512c410910925ba30ca94bc48528d5311ea259419261d11b6b838c0919c611b462385df05660ac412c92972b2f30e4abdc40519030164abd4c478bbe0acc15882a7056a5c2c5f64c09807a011c5e3446dae0e338cb86860d04ee09d4af88c0908da08e4acb834906821bcc0c29705178a06945e38be517ee59ac5e64bc597b65bc4aae8c2888db5c1caf882a70566087413a846d18d6311cb788c8104fe2b32236c60d2e0e0ffc21388212212069498c8bc4834b0ffc213882310120e5c1cc8661104a1df441088130716016caad8c672902335416995f510e207942368863268a1dcc0d295d9022d30265e18c0912a23002af8d70719c65c3430681a32be208dc5e18bfb1812556c44681fd1046208440488132a520e646338455268957c613a970f0ada54bc0e98bc32be23022b87c2b3054e09e413a82231836014c0e8570dae1a010c8ff8caaae1b010cb2885df05660ac461c970b84b24a5ab84c5df07ea5142b83cc3301565a64609570584ee09ec0a1570382f2052ab80c27704ea1bf41a456ff832e08043e2d12b04961f1413254eb904620843c1910923ed0d0e12596fe810308d41a1407f810201fc01954918086524404a540385660ac4a754263a806098ab7fc24918755bf602c9546a55308d42b692a8adf72634b7cc30f13415bde20289af11195bd6881945cade700e4105955aade32f6c1008c6aa8930924a2456ef863a0c4c5a256ed879e131a025c08d00964baa9fed3fd0f015bae1fa938aa5d709e413d838f25d529b653e831714d922c611c88b0add3127c08055978dfa08e4acb536381ca0b7407551018ad64d8a10dd44d2202086ab73c20700ed5b96006949c85ff02ec17f8148adc7489c3b1875f0d3a1c6c16056e18d8e487ab00c6770c9d5756aea8820872b15141ca54d78ad6535a84ed09d230d4a9e01b8073254e501aac0c3f52b01470e02d91c281ef03dcb0040b781ee02dab6fc30b068d) (ReplayFast.packedGroup 6 0x103c128870d0c315f061f9913caf7f01644bf459780d6165c1da556d849655b2bded44b268a319a258c4b12bc552860d794a08bab17542c3579f80b252cc3c691389087094443488730a1e5e7c42187d71052425c13387392a695eee2e9929a928f016c4a3807497a32f4404a57b98db24c22bdbc6e70c9d446e136834f223649f24cfc4b90e231cc438844cf899e267a418c74928a9047632b811d106219f2bdac2e50d415ece1b1929cabbf0a3c02a95dea4fb197c18e8280944f19ac4ef42a1944e4654150411b81ea046a400c4e3100249f428e54d58e9a0cec1c346cd8cda1b32084c10929a95ec68b291630cce1d7a08cc0f502315ebe07a843901a611c48cb8118af5b5d348e28606af5700640a257a98c1a1cb438691c5172d5e9e20284031bb15e962a2876c903f133422e44098bb2102440f57a38b9a104440f57a1868632da025cc0d00963292af8c4870a2a4c22947c717251d440e1f895f0954f4b5c881930e915f22bc91d489b8b9a17b4434887322121e2c89c800101291f0e3298aa70e5e1f0c44d87fcaaef09442089576966f1cbc3988b36af3f100c2e688691086184c43987d72212094484b9139014e099cac283512dca13a43fb86af11555e7620185cd0c26442412890972272029c13395850d560d44b7284e90fee22aabcdc04f2b9d217e42f88570ac15e661bb8266a3ff01848ff4bc584ea09ec5e25797834608f2af9c3212be547ee88e91fb2a8d4d36881934ca503148c94057958f9e4bbe3e392ee935f10144d78426af2710144d2579184925172b7ac2492dea4c62b03c7890eda143c22596070be52e7e1248c2c97375e345cf84bf17355e3e3118724af1b2eacbc5c72f17591db6021876d07355e261c883d509ae1192bc3ca9315432a8454f57858d8a2652bc1c3d50c0e15e2bc0c3630e4d5dfe35e9142aefb37cc71281511bc13e2e0278f8aaef71014a154b9f975e12ec5cf5779abe609a2bbbc41907855dd624f849b01893e2e1078f8aaee7100490356db88a63c32ac8d59102aa05446f755919cba05347b948ed9bce564472547118d5613941ad871085f30d4c17c46dd86321b721aac8ed11ee242447e89050cae0d52478c8f111e600ca5c7c4dd2db628ea1aac73506a92a9e16a81e10419229e39d8731154d0d5634788a706a92a4654a8a910b56291a428c851171d5dc61fc8600aedf002c96f576d8a2a5d62bb5c3d307ae1432bb4cdfd204931ae81690250a324082634cc6b18d12aa639a8aa8aecf2a5454b872f153157de035841b2bed2a8639d8aa0a34b37fc70e81571cb13e2e0ce81d498ef0f541f284d295cf2b9c63b91a502b63e2a63bcae718ed5d960a9815f1f89592e20885cd2c955d8e8088e1502b63caab4dc3d92d350476275811cac571a14343875aa37715b42e44de99bd2405c8144de98da61b4482d4ddd9096166a54eca9f153a29225dbc125078d2e4634383632c5521464288b90951f2a3c5024ae795ce2edc6ee81571bd12ede0a791ba95cf05648d24ae38a36408a547c5ab12792a2e5718ae7176d28fe25f84bd13a128f61ae8304947728ec51e8a8b09d62a6251ec4e509c62a3a51dca3d1476138451f57618b9a4872bafc03d081e425499c809326f31e143be8781221200dc9bc489582b62252a07d40f29f9500e0929402aebb17dc382549ba2121f9405184852935595e24c9656a57f1464816483b87fe00f402d96bf257e208c41088251012204c3be8397290201d422680f505a620ec2375373807a4dcc91d48a580c2102c452575b8d3e45843338600aeb310144d78428aeaf403c756840502aa4acabaac25502695d4e202880710164424409882527c253f42718424aea306fc16d574f899a117a9e2d3c5230a11ec221814aae9b1aec391574b8de2135a9e0c38b2781525e2299496ae931c6c1b5850ca86f0f64a1b53cba7962242af9c03b0f9e1f443dc877d2be55cc6ba397311abd5d1e10182011b5502a6054910304555d161c783c4a44b3f341788f7a96ef48948274b5196a20c3c5bb44fb89f64f12ba1c6490c8612aa5dac2e50d492b961c7974295c72ed457185a515c92ed62d585a917695d0e20983ee875f461401983af02121202ba0c2b705520872b9fd54704c61e3c3dc87c703520c3c11554ed82d653b24bfc03d12fd5cf69f094192d7d5cee0bd817d2b915ce605583c0a20b4da488294f890d721aca9a55f18a4650ce20a8436a24719c48bd4a1d81ea448a4bbca1d01a225da50eca1d01a6298a10dc55904352efe220843f02912c861fc823928652beea59877b10124c2a579cafb161a0c845794afb863e0c6c57d42db85b60a5a58dc5b126352c663a491c4956702c42988436886310c429b4ab18cb247549e84aaf955e2c6455884eb16412abe58d8aaf09c22aca58dc4e309ca2c6a3b7d5f10ede2efc5c052f5871a016c97a57378ef601d2b9ac823111944c601d9130ae5f5cbcb99c2012e63082c7fe572f9ade080c6aa55f18e1657c2aecc7372bb14c8e1fa9322ac670e34b1952c5811e4b121bcc34d06f14d861c69360a12f104484b57238a4e5c8ab88c5692e210d9e05d8366944f1994513514987f245229d8c4a12761588e0be9622ab8b018cae253b98cd604da081c1032771332e1a18ccaa81b17aca0643a5883a0e9296cc55525b14ed604793b4a73f))))) (q (q (q (ReplayFast.packedGroup 6 0x2c25e1c6f10ada17d42fc975a96330ddc5844afd8de21bf413b82a705622c64c0d838717a62fdc5e6837715f92c6624f92d28c83073c2b685fb0a8a2c643204a85809e2a1258cc27716321bcc378874d0e4a2bc463e4b1985621acc027801d002e1c9c12e9709150b1c94395d81b17ad1c9602a804f00a6606c5e18bc722ce2f92320c6410d661a1c0e78055009e071c029801d006a005c2b4856d0bea17e42fd866f0a8a551454287250e561214be284a7087e2c64bd992ad142e0d043814d01809e014c2b68e2919f23402682c04f00a615b46828cf91cb12f76027856d1aee33e48274b198de61bc43a690f715e2409458b8f2b1f0a38546b491051d512c5e57393951c3637c46ef883f0f52114c2718b168e570fbc517841707851c96359868700aa014c00c9647238a5114395931d0de61bc43a69649302e2b9c5788a9d20261c9470e4a858d0e5dfcbe3977707dd1c9637886f30d661a1c02a80530032511498e964915ce4e52320c1cf00aa071c02985690ada17ec2a28641150a1bcc378874b0e9a1d24392931f263a605cb648af116311c96542874b009e014c2fc85450bd6527c38d85f90c821acc34381cf038e15a42b685f50bf619bc3924a858c821acc34381cf038e15a42b685f50bf217ec337872705621c9654295448c831acc0278053003a005c2b485f50bf219bc2a285eb09ea190420e87210e2e514c392871b86862f72320c5f50bf2007400b86b30d0e013c0e380530ad215b433786412c8e5b2438d825d05625514be380b0ac8f1d248e782a904b91906343801d002e1904313977f07dd1c6e38d874d0de21bcc2fa85f9003a005c27a805500a615b42a28b192c8e073c2fd8af09633404c8178e1d22ce3cca542c6b30d0e015402980190346607c58c91c5288a1cac98e872d0de61bc43a69649302e2b9cb648a84b03f013c029944f303e02c2c10cae715052a165428af10dae298ac0fc01d002e105ca2983ef0e964a74c0ec2b70b3a469aa27c017002a106c1d98443271533e62fd81c719f11c96a2a801d002e1a1c392977f289d606e03782a705664e34111981b19f2306ac0dc2b300de0a9c1119373193a33e61058ac697bb2f7460693731915315e67c8c5718364ce464e57c58d161adcbe258198af64c6c0eb5817856e1c642cd5577881e121c889515daaee0944000915c968b1acc33387490e0102fe188831b1689018e0478063017d5f2e16b91c12f95605621f845caf97195c34a517b8cea45eabcac0f1069e1f8a8ccc2c9019e197c1909198a9bb174cbca546181ea0a828cac33f2ea1447ea6e80969e1f061451d4dfb80b21014abc47ef840255e23d8c027002e038a0b1cf0f1d1e37ea0b0c133097a5f2c0b087ef1d1e1ec40b148ed91da3a3c88f47b582661ed23c9c8b524e223a448388f70592518406991950f25230e06a80d11185604e0688f5ea7270b9435147b581e21ed28d9d3932366045ac08c0ab0475475632c80cf23aa4e4ac07c2d906720e1ac06c61f03ea18925adcb67172a0c4c5ad580b8a8216741c98032af3b1b3c28d979ca527177c30f513b88b2116c94949a58dbe1802315c249134a158e2e98005000244ea2afc55f0c56158a496c04912592c3e18b8a4c96172c2c58758098262550aaa8c6f3051e08d4aa85805846a180abffc40524055e769199202adbb2ea45d5873d16e53a3ebff814d1d1e351a5d8cbb126453a4e0c6808a9d1f600440d96dc98cb10142018e929037053401f881b300a3194bce888b2f263a3abcec14d103600fcb288e9098cb60247de872d007e0254b1487890f02143c3ea887b18ca3a2c7d0946d1f7e5e74af15809807e3ef404a96290f12143c43d8fc11d163e84202946d24063efcaf18731212d601e28c9534b00b05347c958038802600ab43c38325192ec6a6b9420903705640a697d11f262ec440d4b2f88965e9240dc03f10362cbcb438e82976300fc5d858038a32480ac00c14d2ffe02bc6a357ff829a3a2c0a680591f2652ec06892a6affb0fc455957fb8402457e124915eaff31a2c34483b0afef104c1dc9452a21702548859138976354ac37e8bb11767266c26a4bb18a263ee4200920296f32ec45d9873d16f15f460a6815b1f6d447e7af81551e192cbe40483f50a4e126488f4b2dafa2108a595c0d505052c362fa85f907dd2c2e5958b0d0e5e2c2a595c7370e662caa587cb2f161e1cf459657f5894e5512bf9c2d905c2075abf8c3e707aa08e4bf7d7e70c0d5fb611a8c7895630b2c558456f87ce0e4c1c883dd0ade16c4b93864eafd719c422e57e98dbe1bac4ca57e78dce1be44ca5795af2a09929f6c03d27d95f963398298a91702cc24684532652201c40691070f3a4544a4552438d6a490abf1c2b70552088a41fc6070c0a1b1c2a2883eacab010c37e96550c0124b62a994108f6b0d4c49681710f6a1fbabf0c30b06895f7e2ef83f32eb52596406880b22a220944b284c0a8370004a0d48278a2a121c41353c984aa4f22beec51524015f6e03383bb01155f661249222afaf5054a5957d58f8e560abe9d57b1d59206e40d9024a9231bc4a4857d190425f3e8849546a98f1014a6357cd8e2e4092280c4430a0212aabe5c6ad05f104eea7c816b092602cc09d878eaf9302f402a828f08b203aabe3c41509420fbabe2c4432a89528602194a0af87) (ReplayFast.packedGroup 6 0x54ea218c3ad009e15b41e343ad838e007400b80150ad215b42fa85f9075a1324218852d179a0a9c15991cf2d92189c8c983ef09e60eca5e6c1c7075a1324218852d0ada17d42fc8dff221d10c60e384c917ee0eb41cd8055009e014c00c854508621bcc36f8535179a55145418b8395ce129c9cd44319e660eb4289839b00a600d42b685fb0d8e15142188b8317f6364c7108e411c86114c243952297f7014c3928c04970713243208055009e014c01a856d0bea15146f28de119fe2fec1cc8c55100e378c6f88813238637b2218cf33075a144c1cd8055006a1b1c2188b831b26326c6218f3f192d364e0e384c90c8215a42b685f50bf231546f88599221d2e0e8208f391e7e410a218cf3309920e6c320804f038e00d42b685f50bf217ec2a283990e4a203c403887b102610c4887857d215e2e0c78a8df107fa364ca929072a15f15f4799839b0ad215b42cc8c55215e42dca3490b4a21f5d6cb644df1882e3c52218c545272a05540af91670bf617d42b6839b0e4a0eb43208df1170610c478ad80d2326187a6f8c055009e37c478a8d3d2f5234d278ac4c9038e484a6f8c1c709922fdc1d6805500323cd46f88f149e67014c0278421016137c63739545094e34260c3814489930eb4289839b00aa014c01a856d0d8e15142648d09178641648718399080253a2684c39b00aa014c00c856d0a8a37c2264c3ad00aa014c00e80170ada17d42fc86c70a8a342479984c9183630747228f8daf8e105435a95448993144c2958f59208a056c22984c925953cce1cd856d218d34261d6839b00aa014c01a856d0d8e151468490c698ab005c00a85f50bf22b942098c549a13144c6848f3320c23d0479fc48702b64c22799d1671ec5342672c8deb1c52397c2438c5988a6548496543ad8736015402780530ada17e42a283ad1a12316270dd0b11eb2411485c815b08a6121c57e4c5998b2386c72c8deb1c5239149658437100e375c2098417221238dc87f8e649c37386c21b8413082e3ccc9b990589e674dcc7a090691d7e40e496891ff0f01386e8588f5922ce4112684c3ad073601540298035003215b42a28d091be3393c6f8904f22ce4e540aa936b1e2137c682c8e591eda4e549b597d09a131b1c5e190591cb23db4871840107324e544058159104a40bc21286f30a3243a25e1cbc31bd638a472f8453259614544b24bc39a1241845e18f409a13459c1cc94e31ee931666d58d091afa459c69b4bf78d121a14b644b83802e17d42fc8a2f29722e0a588c6410bea37fc5884bc382b657c25c1c0170bea17e4a278a2f0d6e5512588c41d0c3d2bf6a4492ca956f145c98448958eaa5ed21d6c39b00aa15b42fa85f90bf619bc22f8ab70d0a1a94bad82ad054e1b7caa283ad112a2c444bbd64f207d225600e8017003210dcbe383df0826120422443ad8bea15b42fc8ab70c8213bcbd880550736117c0e7804f00a6007401a86c70a8a22541cc881110161e2c41283ad1ebe073c3208ab709de15b4bd889770736015422f8b82875b0eb45e18b82912b412c79d845f1aee388c0ad88952be240cc82689b717ed2ade02a839b08be071c2b685f92d9215f43448c59156e2e0c57e8f3b1be2412a6ffc689003a005c2b4856d0bea17e431383ef0d6a1284aa24df18bd60d0c0278053003a00d400b80150ad215b42fa85f90d8e35dc711815b112a57c4819904d0c4e0fbc62ad7c507652bf6027839b00aa014c00e80350bea17e42a283991022202c3c5882515fa2f0c7af4bd3894655125e1cde71a62443ca2596db2a863d9c89a8f6095fb114c0278545006a0e64405882510221e2c40388130bd60d0c1cd80530bea17e47258d9d2896319c95a9401219641fcbe89023289e106c91e9544956f117c81f90a31ea60eb62298b82873715a40e38afd17863154b64856d002e17d400e85f90d1219bc2a28053009e2f4c62c8bcd255a0fbc31383fd0dca1bc437e8055006a00641d6844b15062adc6f8839b100e44246ff8e1b2042054c0ac8e731a5e3c2c02c97210145386e6ef902d02b23da26ffd02502b23d826f8cdf11bfe377c81281591e7d37fe81081591e7137c681681591e892ade37881c715fa2f0c62a96c90d1215a4337854500a6013c2fc856d17a631645e692ad002e17d400e83ef0c4e2adc7108e271c5a377e28c8b8698b310dc20984172abd2ade0e38afd17863154b64868917a61b9437e804f00a6007401a8017003215a42b685f50bf219bc2a28bcd255a0fbc269862708960e6c403881318b228bc98d82bd056e0c149cd817f1bf239346e88ab71c3131662be8e3f1a06319c7184c5597862f4c37886fd0c8215b42fd8545209e01540298e4f272a2c94b334be584923b0a5e9c6f10ada17d42fc975b0ada15a40e386f115fa007400b85f5099e2f4c5f28531099a132c37296c9075b1a240278053003215a42b68545075a11245e69544875b0eb4a3c848097cb189c8b096c897a7149c29884cd15fa1bf40e78055009e014c2b685fb17a645dc5f28af1030e063c62a8dd71cbe2adc6ff4c5597ee34dc62c8f591e8239ec62a950e97ef3a3c4bb8a8097cb40947c68eb11c3a35bc8828f3297a7006426586fd27352f362f5871a95fb151433785fb0bf217d42b68017009e2bf400a856925a60f7cbe292ad0d1254ea592cb2516521cd458e4bc7885e)) (q (ReplayFast.packedGroup 6 0x2f1c04c842107ce0f744e189d1078a168c8448bcd13b20b54777979f128e438216ac38f211200f41c882d50d2e223c44c885d109e148428f84dd080e0e5c23d8807139e204c4a084e309c2549448d89dd0a7a07941b785850c1a1ca25e6c031003a45ac9c285bb127626140eb89d3034e400a5e5c0af1b4d2f1e2988099003a00bc0c6843501ca565c4e14099813202b472a4bc39a7a354c6d888a3829e2f0a04cc44b015e0e441c790552112369c02d809908be1174021839710221dfc00e802f24b24dea04cccf319ee0f9c1f283d500560f7429880992afe2bf204cd0550896010c1cb88110f1640b445180989787011ca454b838cde15ca58bc01d072200bc092956895fb0f941c8845f08c619c4b3448a3861a0f94017838f02b2054c0af88a31f8205140b28afd20be4244030840b1623010c97c809495fb00bc1f281531f82052408083d52cd214c435c84d30ce233dc4ca48a387ca0f540178ef91cfe3a54298836711452bee4778997063226f2562c20715f507260dc81c90065044e0788112956f03d416b91c10cf92a16033969294e7094472d4a6d9bee37940a88e408f5329b4187831d14e504b615a82a702591476047849f2dd5045628e947702291d5622f84488e5705e4a3a46418e261b122fac5df082e1892218c0e72c4a038a217c055051e08d484e442d807a54421d6d0ff2832512a13dc27b018655121cdc2ab05321ac20bac1752b6d071e21687a90eaa190439586f3073601540e38053075a1a2460c8bfd1806057454e43ad885a15142fd85f50ada0e6c1d6864117f6005c00e85f9086210bc1f786f300aa014c01a8bcd15ce392c7118de71c32522c6fc47a98a8a17ec2fa856d07360eb43208bfb002e00742fc8431085e0fbcbe28485086a10b436f86f3039e015402980352ca6551462a8bcd087e45dc5788e15162e4092392c0592619190632087250f521cac21686f3075a0e6c0e78055009e071c029801d006a005c2fa85f90bf62f1c542815f01261e143c3877d22a24db4105909500ee2b140698e6e950b5d8c754884584164252320c725085a1bcc1cd8055009e34ac422842d0de6013c6b48bd917ae0eb402980b1178e10d462a86411af51c963d493390a8a4e542a285fb0ada0e6c39287a9085a1bcc02a80530032057c5738c41179a4e6a3d4c42d0dbe1bcc1cd805500a600642a287a918a6314479e954517064e523d4c39b085a1bcc3d4901102b2325c36f8c992a8a013c1d68053003a005c2fa85f901622f1cbe384350c82415a3d4c545272a15142fd856d07361c9421686df0de60154029801902b2321c5c195448e5710b4379839b00aa15b42a287a9150a3db481781590e552a163d4842d0de60e6c02a856d0a8a2a147a091c727292a163d4842d0de60eb402a8053006a15b4363854502b62a1455b9339202641845e19045085e10d464e8641802e17d400e85f907de10b436f86f30c82073c2fd9545094e110c8bb8f0f15e12ade0ad9395193d2a163d4839b00aa014c2b685450862315c8b38c9f18a91ea621686df0de60e6c02a8053003a005c2b685f50bf21b1c2a28c1b1cb230746f58e291c3a5514229815d15fa121c72f97c7086110b61cd805500a600d42b686c7085a1ea460d8e59183a37ac7148e6708a6326c72f8c5508611ea6216839b00aa014c01a80190ada15145428c570f522adc82c8f6d19f60e64be88807179a05140bc910902ca438c4648ef2956f014c02a856d07360eb462b801d006a005c00c85f50bf21b1c2a2815b02aa316c788936b179a2f0c6838e1a8f5315b4216839b150a15149ca90590f5241aa542c42d07360154027801d006a005c2b685f50bf217ec36385451b5635f469b8dbd0732056c229880d193645446d9936d082a10c23d4c56d193a00d43638ebf01261e1ca0f915120d2498c58890608e574e5482c442d8a8a17ec2fa856d075a0e6c3958725085a10c402a804f003a005c2fc842f272a0fbc67c87a902b605545e58bcd1a4d1ea61cd8055009e2fa46998bcd2fa11cae21883ad009e10bc3958cf917b11cae1cd801d002e15b42fa85f90bf615141f7872b150a2f32395c4310bf2005c2fa801d07de1214602842d0e560e6c02a804f006a1b1c2648cf91af22adc6bd472b8736015402781c7003a005c2b685f50bf217ec2a2841507de12943d484c917fe1cac62a4bff8d121a1454e47a9802e17d400e85f9082a0fbc252839b00aa013c01a80150ada17ec2a2872507324e546ff8b1118aa5f144039801076e204c5e58c4923863172216c431085a0e6c02a8053003a005c2b685f50bf217ec2a28bfb19fe105462a83ef2c2630645fe8c07094a05943d48bfe99ff34041cd8cff1a09341e21783ee99ff01540298de7180a013c02980350d8e114c64d8cf91a0d326e24385172a4530160298c051ca9315600e80170bea17e47c64c05806a15149ba905497bb103cb7e4bcd8d6e5fd241fc4012cf1189e7ae85171ead13ce7b985191ed510b61d6804f0ada10b41e344c9afa2189a216c5450bf617e42fa856d07360eb454284c90d120154029801d002e10b41f786b52a8a129c47684f28c4f477c79e44f3873617e400e8017075a10b42fd85f507de1214289803509e6341441f8d0089e715149ca8bdc89930eb4027801d002e00542b685f50bf210c421683ef2f8a) (q (ReplayFast.packedGroup 6 0xdc41aa8be886db3174508874113e90d5604c821f06ee404c16d82e987ce0f541c986070c0208d460c42db85b6325464897e685b7403c1bb8098842300c400e856d03ad075616d82110cce1a140ea83e707aa0e4c00e839100560f740179129270a476415382e911765f9c951893506aa117449b893b01d20c3c0698f2a8423075416d8211043e02641c8895b06da515426e8a0505a21d044f690fd09f2248c4f280f92362207c4eb495b81322f5c0eac1d51369207e338881e85b7075462a809905b624f247dca150e662842108c21112790d5634283e707aa0e4c01583dd0d724a8cb56421192f608440ea809907ce0f741aa88fb17fa1a14bf386250496328247dc6872fce092461345bd86de09721aacc5514762f92108c1d518aa026410882db97d20f9c1ea85bd0c0108761248eba8423026462a81d50422087416d8afd10590b6e108809918aa075410e83d5003a026c04c88fb12f60924754421d87ca00bc11d821d06aa25344b382db0e821cdc4ad896f221a43f44a4814b0c964894754915f1c2908460ea8c5501320864108910d156617d465189b4956752941ea801d1565084662a81d501320f5400e8211156708dc04d42119932086405889b507ce15b41ea86052ea208641f2801d07ba00bc108814b1946188c2dc94531566063464b421187ce084410c83dd1936188c651c377202a35a4aba8ea899370e4c1ee838f0b4216e49fa90fd28a523ee1bb88fa993315b41f383d50c012bf6055974094770f9c1ea83dd0c4616cc30041d598aa24f40ea809907ce0f5430085bd18a50d561f383d50c0d075649e82e118aa07541c3833d12c508761f383d50b7a18120eac21f07ce0f541c9802b07ba0ae415d82b106c60d841ae92a32fce258cba8821d03aa0864277802f07ca052c00e8391071e02c49298c990316038c5738afd14760d5264cc01d005e063c64bc0e319172b9c480421d85620aecbf382e1056e258cc08821c990f0d0c6454c7b8e7626c262ec73d0e7e27c262dc8d70e7a232a62ac21f209d31461c9838f0d121674bf38c05855645c25ffc4f908f5087e04c85a3180a087c1c9838f13fe47442ce82b305560adc5ff8a8f18a226d41c397e718a706445ec421f98aa316c62985a318aa316c601857d13f628144da82e118ba02641f383d507ba181c50481c30e5e552c10f8a0d056e07acbc74c0587ce0f74a5b8c0498bb17ec4b14c039806281262dc5a317fe0b944da4c558b460f9c1ea975b18a9315e2d3893c98ab3144629c5a51409314650283710b4602641c8868d0e6e2fa44fd8a0d0bf61a1c359951919225512624c6870d662652620c2c524f930760698f1a983712e447e457f871e32242bf8ca297cb092c5f24c198cd215da602c38f072616646448c9f2c1e328a601c5a912792ffe1f383d5239e1a84334860097fb2834502873713692fee49e81a713192fa65048a050e7a26d25ecc9ed14121cec5024bd7941a1cdc5024bcb941a1ccc5044bc380b644ba57dc40b0c5527ce1f383d52fdd271638e954491e723f421a88f293874cd4a72496b8816551a4a3c03713e5246633981d691f7265c4778afb062a5d444c148f193060c5c4cb481b929a0c4c4b5464b929a0c3c4a241d587ce0f542b6970e813307541c7809901560f044e541d59036376c04c838f03aa168c32580ab0786272a325c81b01320e3c72494491c79075640d8e5520aa075447883e707ca007401583dd005e02ac32588fb00c224642f58343128e00f4a638399072e15144e1900b18f606bc9cf8779200a48a42298f28938700f4018801d046e575caae49479b86359ca978dbc923302ac0ea8919135e370248cc8fb20aa0754478824f807a55740fe8209007a531c1cb839900c21014446877117ea516441088250d0221c4127910910261df4afa8865259a49a247dc64b03aa23c41c7909b1fda4284a9789af213d192e40d9055009223ec32589c291f7075482a92b7009202ac48c88fb1b8124660ea9055256e0d0c48c9055009202ac478864b1b85246682a804901560f9c1f283d50726007401583dd005e06bc45294b70ef2201cbf8913307320e5c816854508965dc49a186b323465a740758bc283ab23c440d905501320f9c1ee838f20fa392485f90c30156366c01e81d51ff208044a341d5a0aa026440d8e490156366c01e838f20fa54bc86093190f1e1e44404877d073252cc2a281f90132206c724838f20fa0f94018801d005e075411993f7205a0bbc0a4928491e31834128825b12f5206e4788bd701223bbc04c80b120aa0f941ea8393003a0e440178bcb1232271c22589c501ca206c0ac9597020233dc81686e909b1271e205804328fd2716478801d005e450248cc40b256523c6048809901620e441c781252a1a06340c08085215a00bc1f2814507ba1424018801d004a27144e3891911e2138c40d8f7697af0e3c8444bcd8cf2118a5e5c09921592f1e22994c293870e3c71e80ab1b1d22660cb884f84024bd234bc38f077d0b564de8991061e269a04cd055178e02b45e583d5006200741ee838f2112395416a8099270a10dc8b585bb03ae4cf480142d5815a39541c7908917964a8486d4099978e02640568e551796168c50285211132213c4f68cf519e20b52290c6570d1d0b5621085210a3e12ecbaf8eee81332f2c01e838f015e) (ReplayFast.packedGroup 6 0x325a32fc18303aa0f941ea86670d660c7e62486ff054e5a0218dc18303aa0f941ea801d005e0a6c37d8a2709b203ac18f8901003a0a6c01781830df6289c075816103aa26444ed831b01aa197c7a146fb853624040ea801d005e038c48d88d913221bec0678f429237060c14d801d005e038c47d81d5063f0c7c82848fb87ca0f541c884d90cd6118a18fc0990d9e240418f8f3d1936405a37dc9010536007401780e302c223644c880cf0636197e795834505de246a264ca090e7e27b214dd3850307058404c8be911ae2404264818313460c4450a802f07ca052404c89f10cbe43f4493813318be312414d867311f5060e46b8a1517ae060c37d82750ce631225ebc09902c22fa20c1ca15003a00bc0c180eb0ce232446244a1582c2263e4da8bd7013123ee1c897eb18b90a6e4808393003a0e44017829b099a1ba44c780eb13b20354622465f9202075400e802f0e0a0a6c266898f01d6276406a8f2a899324040b081d50132007401784c9142a235c47d86b9194653cc07586fb13b2263c06a831b1932197c7954a15942a4a7a264c16101320e4c1c88a13142e1324679836d137231ec4de4cf3920207541f283d5003a00bc651867101d6134c382833701364dac14244c9899243e2678c28f047d13261f2802f029213240a248fb91f61cf439b8a18979b0f941ea8391050a27065e684d883070754651890102c202640c18705067e33c439b894c830709d43398c49005e00740c189c10e6a26c426680e5031a26c20c1c2750ce6312401783e50292007439b8a15135213340728cf106aa060c4974cf184ea19cc624833f12dd3066338839108b9235e0b089b48df702641c8873718320bee48081d50df61c1417d88d7193724040ea83e5005e31840a4936b142d31861ea82852ae202b4630905b02a23e62630c38f18c240d47ec96f51d7531861c781511f1e3a14b7b8f9085f70754382890107aa0e3c79b8f4305f60a14ab88f1b2dea39ba17dc1d50e0a0f94017814905f60cdc9b5945512dd246e1c78f3727ee39ba37dc90107ca0f5426986fb12363cac18d8311132626042938a1692370f9401788d721fa051487b891106aa260406a899886ab0c441aa49119222035448d46fb87ca0f542698393072200bc37d865f11ae1a1c87e8a130dd2051462f8c07924604cc4d048d793ba03544c9465f87260e44622865e853702644808161137227c426689d903aa0f941c98391005e09d4651814913460c4464d829b11ae034462286e91e550a6e339827507aa0e4c1c882dd277a0a6c374957118c231140a68c06993700740178c9b01c9328e33986b9066a1c0264dc9f107ca00bc0a489a30622326c7c281330306249a64dc33f12cd31764ec801d005e263c07580d518b932664ec81d50e0a02644808161137227c400e802f0dfe19cc4c780eb01aa317419b896698bb0f94017814913463c1c0998187124d27c662e89f0992f035479e4c9593da31763a08a04942b28544fc873713e128563a0873914293156506873913d9314e2e081d697ff0e441c78bfe98a319dc2bc4c2781320f941ea801d072200bc48384d90e7a241410fca27270a19ac10f416183220582331c92311aa28144eb898d01e20b2c181c0d323650586331816103aa02641f2801d005e06140c592c701c64dec13a830313da24044d0892302663e646308f85132a1b4450486b3270a283460ec7351409198e0b081d507ca0f541c886630e0a134c60cc67108c5198e04c8bd902c21b340c2818b0cc52bf61f2866b2f112ace0c580e28cbf310c374416192c60c341f2802f06720cbc19e898d120205244d08a090cbe06140c58191124623544f682c902c12a3e0c884d693e7026400e802f01c603ac0c78a2717b12466018801d0cde2462468c35f2d191ed60c5808a8eeb19c407542a181e20a82264c4ff142d0b6e54789fa850b1324bbe421f81c6118a0eac099043e0b6c14281d5208a1dd464e8c9f2fce0f941ea801d005e06140c888b109ae051471490591f2e146c0aa88fc8eeb087c14282db0eea062c1f2801d005e404c436818505b2038c0a28f411f2e053c48041d585b61dd41af818b043e0a140ea80990f6a301412c47b5993a327c0fc801d004a5f9c4f982e917b208d421a9733011635f23bac21f071e0a1481c82db07ca0f740178ebf030a06440a28f970eea411444688212212523c8e993e08eeb087c0ea82db050a1dd464e83e707aa0e4c1ee838f015e188c6be8c510b3a5ccc303823518091dd6142821f20d2096c75f825112f51cee3ba873b13f21cbc4fa473b8e6a1cec50c47759422285439889f08d2b248447e899d0f6a23422afd5ff10510a1616d83e707aa0a14300856b27260a142af46639412263446a8901124603c48cc455f85b60b0e6298098850b258c16d84ef05b60cf460281d503f217eca13821f0bd60f9c1ea839300560f741c785c5156616849fa835f10da603c15382c305c64a8c4c689fb0722069c331855f10b6215c3ba8891050a031c34a846113ad1a56069869511ad2ace0ea81f90bf6509c16d833d07ce0f541c9801d00560f7401783630d66603c1c38211054e0b8c95192fb01d227ec4c688d513ae069c60e42db85b626d251dd02105e23e421aac1331f090b6e1aa82db06e202641f383d50c02256e5f488bb8b76272a1aac09905b6)))) (q (q (ReplayFast.packedGroup 6 0xddc1ff805b084e51fcaad882910422094104884710261df43a18745290201cc28c96d292e71a1c2f586970d662734108893b2fd20264015839307ce0f741ea92a3005e007407486c7015625cc7908ffb12cb114c994851b12c925ceb448e0a92770d0c63846978d2e272a47dc56d11f524be0c2891c8e1f320c64297e88a43148444788a90e1e283208ec92f140a28344f2892315960472497c93b135609844b94927934a2832490c9c10ec2026248ec91d13f2249c497491d94322484270891c9433139427589e0925728644f384eb125528561f283dd12b6141a190c321120127ce0c8821e939b0e4c1c889cc93e30e0c3b149e987ca27a2348c65305a24f2c3484355936a0d544bd49e98cea5e224efc66f1891262633786731311274662489cf854e56322dcc393071e16e24e6c2750ce6193a4d4c6b30cce4c524b7c4e113c9259e45b89a092af0d441a689a8921b259c4b78953121a255c168811c938332544da49b1803a00bc47b80e515cd269660e89ec903f0e4440f49a38ce231224ced17f0d25265e1c9838f13061662308ca0d0c2227fa4c9c2bf05665fa24c8c3910cf211724c0c1cb1301261e22e89ce8cb30f9c1ea860127be181a197c3e707ca0f541c9839107ba00bc0a4923d065e25b432744678cb2119a478ca09131a0c744da42d591e20b524c1c3e7003a00ac01283dd005e0e3cc06980b0c3d26061c98c5092370e4c1c882752c0123c648d88f092db1a14343875c926328144f288d5131a24c44eb45a5940a27fc2d289fa8b7307b42dc859c92bb0ab415e822292b70f941c883dd071e11ec92981070a1924c60698ab688cf0b2ca8384668cfb05e428642d785ae19f2494c2d7059e26e21acc61106b107860c181e1143102260449744924f138c4f4491b863a0c4c4c04917806200740eb854b05b524461f491908aeb0ad42ba48fb8bc6269243fc23910fd238e3328b2a91af0d8ca6a48c78592478a204c38d0811230e1fc896c8acf159c9ab489585d645f23eec41728a51eee1f88fc28e77014490545978cce2252245c41b0b2d060e363818287930f2424546fb84ea308a356c421281903263dd80c88d57102cb8d469588364bb232fc5cd25b1197601f96348aeb0ab4b364525871646a2264c3d9279d10e62928c2886c30e349f542c3810a0f02140c95d1261060e0c189b503220b0c0f083e507220f741c7843905720ac41b1836106ba0a041bd89f9135224bc286866d0906264c4f483172e3910e64b182c305ca0e1cc0789f315fa0f941ea84d7065e0784506830d030606140c586a30c6a5e0426e8439133a1ab434a4439805e0f940a48793131a26844eb91b712450db657388e2858702641618be88637064447e42fb838615d2163c35d05b20cb41c341e18306026438581e10e760b1c397819113710b1e04c81e10e161cec0c1819113790a061f383e505760d74bc241e1813200c400e821f05f607844eb9385058e2644332916f1456168c14089cc858f026417d81e113ae197410f8031003a45bc51585a313960a068b585b503ae0264504867f0d5626344fd893d13fe09b416381a70a720c6cac789e508721ddc3ec885505021b442ae431b931a112c00e802f01d223540698f2085f7282439889ec843f26d40c1c1831411078600e8391005e087a0c1c099099207840c1831b06da0bec04c8393071e2f2c4eb89fb17fe2ee432e89cb13ca27fc8b586830872315c29c893d270a263413681a718821f643ee877710b21b242ae42fb81320dc41c98391071e467433485af13be2f2c4eb893d11aa27fc5ff8a130cba0b3434081e513ca268407a826f069a0c4c3f187d923c626344ad919a83c3060c18d809903c2197c5e594f113960f7417d85b51251197e264809883c30264264818303c10db61c8866b184e11720f0c31b01322f2c4bd892317fe279434180f903c227ec8ce835584c224f20f0c9cb22d624f49c282cd03c226340d3911a8637026439e8904830702641b8818317d20074017831b144e4e14075431b803a00bcb78418381320dc40c18be885f70e3c21a83be8307060c47d845f05f612fc4eb42fb91f63d7a0c1c183270a026439e837105f60c6c4ec80d118b606341b6431b872219e423242fb87ca0f541c889c0830702641b8818311f62fa20c1c45f0305033e4618985019e23320c1c9d701aa26320b0c099063605845e588d682c30c6c0b0809903060a6e62a89b483ab07547478e15029e37ca0eacf2b1e0e054c6f0418383aa060c333865f05361a14480816107ca0f541c9839126ce13340c39681054e265437486b91e7600bc1f28145143624441aa8981019e231a0eac1830cce197c48081d507ce0f541ee87050dfe48f414280ad05f6144c6308f431e725d6473742fb9202060c333865f02c20a6c1c884650636026437d8181122e0bec4d58a1b09763cf248bcc5513611bee1c881830cce197c23281d50dfe1ae41f383d512020f74382923d05361bec4ce898713a2248406a81331e0d1bee1c881830cce197c23281d50dfe1ae41f383d512020f74382923d0536058417d8997130626ac8db891685f7197c14d80990e720bea32fc29b03060074017865e86370a6c0c1801d005e0c6c32fc0eb144e038a18dc1610cbe0c6c4c189bd030624040ea809907260e4447d8de9068a284c33589ab097e) (ReplayFast.packedGroup 6 0x198a080c09b015a00bc12f86730ce2007414d80e9047e026c4e582810dda1bbc337811d00620e3c0578101078a168c12081d9022622fc494836d13fa274c4f180f5060626221b6c38f0ab242146d1933d1ca10a6e04d825f05020474056829b0dde090214dc09b04be19c433982810dde02b437683e5003a00bc0c0814501d60db212fc09b047e272c21a81011242312404d823f1396047412f83bd0d8e2f7c671803d053615142e985f0853708fc4e5811d19c6026c12f83bd17be244c63a838f1956016c01e801d2b9e07e403a8779221225ac619425f871e0acc00e802b004a00bc12f980b0b4a336a080c09b139610d41f282810e9a0f744ad8507015a06141c18101123a3ee4726902502a62402140c09b047e272c21a83e507220f741c780991382249c3599781050215cc62442818502026c4e584350ce231da140c09b047e272c21a809913820474a9b896284bf0e4c5c1423f89de199c4e8823f0132026c16d829a847f0a043338685023a026c1f383d5072600741c883dd0ea6489c21b82a705620acc141860b0d4a573c2da861f015a097c11f89428503026c27d875307ba04745a283e512b6141c140863b204a27b44b78a0c8c770f94017823d0292240431d8fb702a6192e0568e4a8c77055c0af80ad1bf10a06333811d01360f5427d875307ba10dc14186e1067a0a9c35285c10d0a273411e83e509a6112c05694bb050113ee333938523b20474382809b003a0e4401780e308c60b6c63b4281806200740eb824105020b24702411d8136047416dc4351395047608e86b305b6273c19e42db89f6026408e86b30d0e27344e083632f0218ec4d189df2fce49840c5818505b6198a31dc3e507220f741c78573856a0614929850889f704743598687139a0e4c1c8874d0de21bacbf48a13183213ec2b98c4f2df626aa2b9c01d005e03aa27dc6f30e1d047608e86df0dd613ec19e82a70d4a047436f84fb0d0a273404d83d507ba10dc37983e70b8216ec10886050a4302b411d44fb87ba047437986f107ca24844ad850709f65fa44978cd689f7306404d801d031602b40808bed189e26c2270c0870445047604c8927023a0262141c3930b7615ca11ec2770d720cf208ec4ef0535026e4e5838f2e72026a05fc48d2225026e04d89cb003a0e4401780bf18ee19c4161811d0d0a118c07189cd0dc24e1208ec0bf013631dc4a98671089608f41c7811d124e02643708995195a305c65d89c7186d04761c88bc508c5046e15782bb070d044e7908ffb2672383205fc09b047a02fc080c3e5005e04040a481450d72061419e8920817f272c11e809b016202fc58b88ec817f0214043806f116a237c16988fd121230644ad88f711f2138407a811b232e1a4a04dc23d13960f941c9801d005e0e3c16180bf0ce6207cb3f809b067e465408e872d01ca0a6414e82af0556072c4e682db0d521ae4370814907821d0c05585a1022626c4573860d12ae1484482411d817e272cb3f809b067e207c161801d005e047407297e4823b026405f967f047a0b645fe4119a042481470c409b939608f405f802f0586007440f80e5237e0f5404d867307ca2ff404c811905320abc4e686b90dc205246454119817e00bc4e582c3003a207c07291bf047a04645fe809904ea0e4c1c892270d16061c4864119817e00bc4e582c3003a207c07291bf1299044e01782c3003a207c07291bf0ce609d41c98391071e1d4c4dc8113135a1a2c9299227055a0a62089c8cb01ea23bc39689ab01a2519205fc9cb05860074017838f0322047407180bf0d725d3c47b88e911de22d433296f9058a231c06987df0ee6251403781130232237427d88f8817f00bc00e80e32e9e047435c86a90322033c4d0898d136a02fc4eb8665058a0a0c3ec87ed05f2061c491411d8c760074017864b023a0634071974f1202033c61e8187180d04760c8823d067a263c31d89cb07ce0e4c00e839107ba00bc08e94b7132a489c33886ed01d61c044a2411d93960e4c00e8391005e0e3c08e82bf132a489c33886ed01d60f0431d87018156322a08ec72d067a064411e89cb07260e441c785a1030e14b4299847b078230643a180870cde265415d825f0239192e31d864b0e0202623a1c38f077e0f0404385c48e0309dc1c9839106160c2415d92268c9708f413b833d03222ff231dc3e5005e342219ec6850cce265211ec23d12c50c7e1c994cc8593192c4a4423d847a1d0c4e5838f078202ac120423d847a1d2434b85a30d0e1acc4e689cb07260e441c7830d244e1bd41e080850c76007401780eb189e261446688f713b20b248ea423d8e861acc1f283d5047a199c18f423d81321d0c35989cb12a60214043823d067a270487e87010dfe2464055823e8e031a1c1c983910dd20ac404f9454847b1acc3808919047902fe05f89b48e87272c1c78743010e0f023a1c5eb0e865e844d14953939625161c783c085870e3c161474393960e3c16185eb0d0e1acc4e6801d005e03a43a189df0bf60d0c6258953128a034c45f47438e861a1c35989cd12772fec4fd4743805e1a1c35989cd003a03a434b82110bd6168c38586c707ce0f541c9802b07ba24ecbf497e7254602644b987431fe2408478f845302ba23da3a1c38f0e863c6478e8f2306ee0ffc2128829108e1d123a1c38f008e25947e88fe71abe)) (q (ReplayFast.packedGroup 6 0x28c04c8087139502664e581130146026c04c821f13961d8c054c5c10305028e1998183054a272c1de809b0132087c19686990ebe09bc05483d507ce03a4300896d07ca0e3c8428ce31b46265416a805b0e2a1c4c26890d121ba432420384871dd60e3c84280a3069b4d843c743338132026c10f82a50ebe09bc0548183065a1a641ea83e701d218044b683e5071e332c4ca871505aa134484290c921a23bac85482db8a2a5cf216ac09b0132087c0c1832d0d320e4415283d507ca0b52152c9cb071e0f541f380e90136180405490850a2609bc21a90a92e7a3baa137c2a504de060c04d8099043e0cb434c83d507ca0e444eb82d589ae1172152c09b0132087c196874f04de059405481830d320f541f380e90c020f941c883dd054a11a428890d109d62774299845c854b144c0c1809b0132087c196869907220e3c16a85290a5e11ec4c3426f84de0a9428982db05ab0e3c1ea83e701d2026c30080a9210a42a4775940f2d7d0a96137844b01360f941ea84d10132087c3af80a903060cb434c83e701d218044b68391071e432467189950e2a11ec4f384b913c109be0b280a901360f541f380e90c020f941ee846904de142486884e313d909be137846902ca02a404d8099043e0cb41ea83e701d218041f283dd0e9e144486884eb125612fc484426f889602a404d83d507ce03a430083e509b24322054c09b0132087c3968391071e02a4a86826f13ae272c12f818105022794491880113d909be0c1809b0132087c196869907ca0f541c8845d09ae097c4e540a981360e441c781830132087c19680a924a61a644b682b5132a11ec38a852d0ebd02a604d8a090136258c0c18099043e0cb434c88d506aa155449e85470ab226d44f2826105aa02a413682a503ca27fc2da89ca84db0e4c1c88351069a283450989a081530f94136826f015226344d0816506660d9436692c722e50a9607a8683013226d4169809b043e060c19686990b4625b43968799054a1fac3b4884d10c21f043ed820d188201bc4c689cb04ea16d44a2899513fe108421a86a92a7227b4318846b0a3d02a61c7827104de32a40548c3086ab03a44fd432d871e0e4c04d8099043e1d740c180e90b8a2ee41aa42d7936a0b56130897a85a327ec62b89fe858720844464211884e506ca3f40e983060e44074867508c60b0c06388bb0136282404c821f0e5a0e3c4e587630422281412f8bff0782194c46a89e500de2ada161c1830136026410f88bb0eb903a60c180e91176084604d8099043e272c21a876281d3026c04c821f12da060c1c98391139616fc2dd85b10ec61d7412f8bff01d219dc48d8a130d5208441618a05130217ac0c1809b139616fc2d18099043e1cb41688939126e0c4c34842d18ca626042f581cb0cee026c4e5825f0306168c04c821f0e5a007401787fd112221e436d830d01ca0a72161cba30136026410f872d137a276c46c893f1422279c50089a705a2195c16b80f503ca09bc9f242118136026410f8183139616ec3ae80e907260e4433b8a13068e0e4c04d8099043e060c4e585bb0eba0e440748677142608444b6891b0e2a0e3c38988190ec6097c2898545003a00bc8108425104620241cc804701ca3cba108c0990136206c4a440e98726026c04c821f0306272c2dd875d072203a450986510ec6097c5ff872d071e0f04037893081d300bc04d89cb0132087c0c185bb0ec6097c00e80e905aa0844161834520410b0e16a809b0132272c1a2809b0132087c0c185bb0ec6144c3ae896d0a8a40a4196882310120e641618047187e15bc4358f34865b026c04c821f071e512c21296bf08025f3480f42c38732453c0238f1884230b54017809b1396026410f81830b761d8c12f801d01d2144c3ae85bf12da15141c8838f0bd6084416190210686475c38a87131032109441188090732011c0248f1885ab026404d82d48587026c04c8344847f4f04410418393961a5c1f383e507aa00ac08ec0af25a5041e1f3839306720a3cbc140998136064404c83e507aa0074017810709ae2acc22f410787ca0f5426b8990813306440c1823f0b46041c04d8bd90502026408e89db13b223dc329868f112221e436e8999065a443208ec09b07ca0f54268818b023a0a047af890101a2235204cc1070316026c161809886370c6c47b42c3861a04741f283d509a200bc0c2814521ee0b0c7af831b819e22d406988e88133062c08e818301362f6404c83e507aa13441b883831e62033c3c942c393b623dc18c899884bf10d41614183820e026c3a8818313b627cc0c584d5023a097a181c08507890a6e0f5862285030a044ed8907097627d2140ca3f183623da11fc09b07ca0f5400e802f0322062c26880e5047e0e0c0c189db04bf236448389f501a25b4211fc3e5005e06140a2801d0316039404d83d5032213444e58c8b071e02b405583c2820f064408341e1ad863d92089c4351289041e4e581130586044c04d83e507aa134400e802f071e03941e081e106e20f9401780ab070606140a28ae713620c6c0839270823b007401780e48227026c1f283d509a207841f2801d005e02b40c58383030a03940a28ae71362237447981079212267c483410181a6119a04dc281013608fc4e5843507260e441c7825f0ce219bc339810112b6494c23d950d057a041c38b85a10b4a) (q (ReplayFast.packedGroup 6 0x4d3496b426d8c7212aa12fd60d06ee48da11ed7ed03da461a117c15d08a62a020fbc27104e61d920f8c33f052d07b60f685b32325060e0b5840f02aa4c820b0d7d31ad5047655d8aad04c22ad2089c443088a4e2c6ee40e99ca25d646e840cfa85a0cd48f340a9893e02ec9cd924107ee061c26b40a391264b1c2548a3c813730148f240998b6e47d2044c01d03e207dc0194031803a4a74b968726805f0b3cbca88808057528c8c996c8804b12c4a4e401d803a194406789cb004a17ac14189fb0056026404d8025003a153464e80a28057282400e86511396033c01285eb0506196c4fd4025819e272c04c816107ce0f74012802f0e9208bc4c1402581320e4c1c78089005600bc04d8599004a00c2017c089005e00ae4e580cf07ce0f941ea802b0b760472044c0cf139602641c78c87014602244fd40a3803a033c342865b0cc2282407489d6811316ec1df402f81320f9c1ea860120a1009606780a91395007600e80cf013205844da87590ea227b450a895b141a25bc826401d803a0b3416782c5004a033c4e585c11279009606780250a9624d2012c9cb0112235200ec371019e272c04c8161003a1d24012809b132e260c0518c9d005e3282051c01d0722033c342809902c20e4c913809b047a152cb7d900e813702640b080cf0ea61d24363868513960f9c1c483dd0b6a324450a861f2fd20cf4826905320a21b84206904b090e50fa017c2d10306021c4df4025819e199c11e8685139602640b082830dbe0b542fd89cd0591007600e8275019e1a143368995139602640b0838f004a16d48198c8f192600bc829809b209a1c5412d818281370e441c784dd08f609d406786850cda265435489ff04da27942c1858108d64482012c54b019d007600e80cf13960094334828305d2026a012c9cb071e0d54012809900630b44827401d819e272c04c8031003a16ec2e080a281370dc404c88f1201d00be04c816107ce0f74b934025819e1a144e5809902c20e4c00e802b004a00bc1c785b9132e602c2cc82b30e262654334904f122e026a067c113015e033c0898099043f02b471140cf81320e3c8198113019e02646bb40cf939610d4067809902c20f9402d923b0f02204ca9295650746101c234821f25fa414a089c099207e033c04c838f20663ae41ff950509b5033e089828107ce0f540678606825b512c083d7d51045033e0968281019e02640b083e707aa0e4c1c886010cee072c083891b0d52097c32c82d90eba284c50489b513420c4c157425f819e0f541f382810c02072c083891b0d52272c33b812d04ea02640b0801d005e0c3419c88b1065e1d8c12f82a5059603945e642cb819e02640b083e526462642157c281059602640b0872d140a282434889b4854b0a04165809902c21cb448288ef0d22241a083c3d507ce180433b809902c20abc4b68659020e4622140c0cf04ea15f404c8161022604b437997e9055e327c14b856d065a46542e2411381320b2c82840cf8596026408980cf20a204b619985a313960a9460180872549044e4e58099003a00bc07580e304be414404c816107ca0f541c882fb2e961172067c2cb0afa02640b083e707aa0e4416b80cf188631147a197e9025a18041a8856b1e720a04089846485030e3c04c8f3707fe0f540b08c43188a5fa41f284d91e7a0a042898425104244241c780991e6e4c6473740cf8596026406790508227272c1c88113086a118c33a8742819f0e4409680cf08c60bee1f383d50ce219d430040cf819e0c6a096c09902c2272c12f808505f61b7c375812d0316594c4ca42fb9396097c04c816103161d8a16bc9cb071e0c0c165809920ce32740b08c9f2fd20f9c1ea869706a21802165c3370bd602640b0872d072628144b18981131a0b2c17d8c0327a222443ed82d7063e15e433a89d70642238c48042d78bd60cdc502896313020bec601893d03ca263404c81610e5a4f4444788a910ba15140d186d706421b1c2f988730fae0d644da82d7061e259a1acc57d0132058439683710e9a099c506861106b218b42c24321931a0c8450442fb939616fc17d4355810e0f121a8c9cb086a02641f283d5003a00bc26b80e313d20a048254337866e0ccc2be89cb013205843968963140a27ec32a853906a2158442b88910ffe4f4449e898d0e8606fc290435186aa282419b83330afa02641f283d506da171480983510db2135c82c436d86aa0cdc4808a090afa272c04c816107ca0f540fc808706a21d8c4f684d706e212f48088d792be609a21aac337066617ac2be809902c21cb450289fb12c614e432a83550b8a24f464e83510ffe225c42c8561034624ec2788673189224821aac655013205843969195131a4f4444b88592f2e1582074c09902c20e4433880e908b90cde19985eb06aa02640b086f5061a1cb41f2802f140a258c19f8337131a24040a48ab1018e31821aac57d013205844f88351939610d43a143338afa1692196c3e707aa181216ac09902c21bcc63e8c7f2fd10a962d1809902c20f9c1ea839307220f7460186072a3219bc37981c5054a52dc4c197e90e9a284c1648c7c854b02640b089930b46272c2bf97e9054e1382137c5cd108617b210fc0992099044e1f283d509ae044c63b41838c2225ea089c09902c20e44338846501d31b844ca40a383ae026e49d8fd68133) (ReplayFast.packedGroup 6 0x3e40f48f011a3e03d4306845683d30e3c21080f9073a0f0c1ff838d073e00f4541888d2aba2fd43b8933f28fe12d40f28681089a12eca0b865f040a07a21cfc9af1b750e3ea2480f9271a3ba41abcc392b42343a127d5a11abd0876462913281f302ac1cf80f9043a182c27b824f26662084b5f95430a36367c1ab8da6849f168c07c824f071d13de30580f92a5e08741cf80c709ee2f9c5f18d5f067b4c642bc80490f1e1e442ed85dd067a202440b855b072e20bca7e44f78c1603e4a97821d073e183427b96bf007a168ca639529073220dc3bc91331ff513de1ff8421073a13da305c21d073e093c07c860b1b46168c1c7c60d111a07a60f482ca843b0e7c07c821d0c1e54bc590838f1aae35a498c8249032e1e3c88487c7104208acaa182f11af624946a1438f871e550ca7d851b0c5a243c7ed462d8bbe10741ab81af1fc21de48984613921e3f72307c24f20a108761cf860b1b3a08743bc80f92a5e44c47fd421da212087488a460b849e43221cfc88d0c160ffc210839d07820e7c68c460b911a093c07c88250efa344c76091312a5e3a622dcc41d0a060d84381858927b5093e055824e859f0f5c1e9872102fa144207ac3ff084e2084409948117ea20943be8823101200f466a955b01ea0824167424f935e093a281c41d0b71093e07c8ee51a3218342d1860e848f128c1f740f981f2093c055860b1b4503e612780f90156369207cc24f0c6203e42e683ff289620a443d8613104647e41c683d52bca140c61282471a2604943164631849e0eb42f6c0ab1a35093e2d185ed08ae093c307c9550c1d093e77b824f20b918b674c86119d0a56d47544457818e115ca2588212212208c8fc85cd253643fc756944b1042442487f895508420e7403783c1104a1df4411880904b63a7c11995b9089654a45f28aea88af0ffca25882110265204412877d104620246238ebb007a0e5c1cc8cd52ab6198422b80f504121e82307c2d511190c860ab83208bdb17b486e8c471dd5182e9c685ed1b4a17c66ae82719a32018413845eda71a17a44aa8c471d3d17a6800890f1dd9179e01e83ad2ab6080474f41a5807a06922e0c23529a512ce34380bb2c9244345099593087e4b1a16ac38d07fe208c9ee85d323f244748c086d509662084409882310121f1c633952905a916fe01e955c8b73128c2f383ee8a071f1c8fc83ff071a140c9ee9181000a12cca3f45b7875a39da2d2c5d9281115e62bc93188b33107424c922f07ee023425885e7227650da2c2c5df26550b2601e82c92ab50cd61ff83348b0755bcb8945818dfa08e493980352d8115fe3e396208af30924977878e8aaf0964310454985de2efa244c41f07dd11ee2f483ee848f1f1c8fc81970ba644748c0945d27ba520ca0485490aae1b2c12384890fe10d9e05d836708f515ce20e94b9245d140e12593d289ef0f041cf43a180324fea1cfc8250efa016c01e935b10462084404881307324aec1d04361883a12f416e432d8b1230ea174d5831c190b7620e94b722860fba14bc1070851095e39d928905ba0a5a0b8c5cb065903e62e6806107fe0e34a2583d528b257ec411882104ae0d84884881309124f841cf80f905d205c21d2c165048a0e920e4c4f70a061d8200ec01d0391018e00e80628adf00745864561803a490a267c01d099d041600e810482130074084407f803a01fa1d7c01d075d153600e939c89eb007427a4529803a1bea290c01d2e1113ee00e910089e300749d644e3803a54c2268c01d242d12f600e86b489630074a2844af803a51ca23dc01d276911be00e93f088cf007489f4465803a43d21f7c01d07dd070600e81c08067007401940318a0600c2231c49b093a5514aa94443846a547a21ac24501dd0f9ea1d939a87cb47cc99b43dd8492003a1ead5d528950f26128945882831464bcc92350851003e178849302d64df43c787ab0f8e003c0a043938bb20944b1087c922b21f1c3ca87e70f9a21dc9cb913926fa125c13395850c2e05a43fb837711550e46213882323f25eea1c7d33310410e26a25836d904620843e391092272002c8954359a1de20821abc5df0d550d56369851b1da253ea1a8c54f2c12109a19ec3ff00924cfa16dc16b05b5003e007822a827b4bdc09e43398d860c2219bc4870a2a131219ad5831056109a199c24b0b9a512c356882323f21f1c91895e2865f111caa2432d8d8e5dc2190c5d9091a0bc43d7840883d300ec02d838d104207dc41081e910261a04633431f8d12599209dc14f027508161ff838d1046208441288092212204c3be911518ce0f2430787e483d300ec02d83ff071a208c41088252212204c3be911527c2319ca40807503d20d5c07c82050f321fac3d988650b0a14f41e89493091a05c218dc48d27b90c0e01c801285f7174c1ff838d111a57ec411883b101212bc9ee42e98f6620d423742cb807a0b2a16bc49928690b5629c885f28790b4e1bb826885a3016c1ff838d111a556c99f882303f21514a1242cfa3064cfa166c1fd2f790b2e1ff888d17860ffc446955b267e51fc5fa8821104a1984229853910261df42ae948119aa216c07a82d32d450b261ff888d267e51fc5fa8821104a198429c81e510261df42ae93452b3a335442a80f513390abe20094ec854b5054aa1428382be4ac2140c6d90bde493cb0a427184aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a649948e6a84e702ac13942c9a56e0f92138c77919a908a607a8e74834f00f45624047808e0b24745404784e2011c1ff81a7084e208c8fc882107ee03d41c682290592174c8c0959b0d8e49d473c42c9935e069a138c047034e02ac13880ab07ee0ffc213882323f220841c689af0ba64604acd86c724ea3472138c9af1a19069e0d38fbd034e02ac1ff8421073a4e3413885a3078608849098d43240e34fa138c2c9271a069c1388039059a254474042cd921e0b347bd42c9808e4e340d380ab011a34fc6a683350649069e0d380ab07fe0b6c164805b1872082cabc8ec085b7069c9c682db01660c8461c803925161de4884931911323a62190c1a7271a02aca24831b9a1e4f9c68942db81564e3407a83ff05b6016c61c8f1b0636231473742db9a56481c69441a7834e4e34a248eea8593512469041a7834e02cc05583ff071a0b6ca2483211a1e3a6475285d9084e2084b1382c88643011444c83351a450b6e0d380ab0c1a512416d8d0f034a3a6216dc0b301560e3a0d3c0ab01ea09c40d1938d1a72069c7a14271815603d41ff827106661df4a2d4271815603d419082db04e23c6c1668d2884e3243c1388d3a864334e44878f2685b70d0c02380ab01ea023429093190f2244243be882106360b6cb5f8519064244c416643219a6e0e4469e43038a064a3a114c03900b6174c1ff838d111a0cf44118821104a2fd44ac8493092e12548fc881303ee1df4340853923025204039865b1439011e023822928923aea114c22906b25bcc02380ab08ad08a61d68359008e156c25d8053116202ac1ff82291d523afc190952f1d8508a6059838d00c2551c3c787ab281249fca118229060635a21d6c3ad0ab7512474544bb87fe12341c6833d20a10f964aa8d12875b0d64a2480ab1d3e02cc1c7c045032e213c68c4359a892011c07a8e6e867b57e421343339cd644c4685431b9e3644c469542db9a6a44c479240f786b2550a023c0f7008e0b464d78ee481ef0ffc5e3804701ee03d44d78e6881ef03d473a8047091a0ffc0309112808f011c07b81a305b60b441668ef485a303dc02382db06360b447468c39075a3f14a978fc685a308dc01e805301660b4218dc0f51ede30e47b685b72a5e3dc216dc0470156512468d40478636011a0d3c2cd1cf9011e07b80f507fe4e340238bc71e25011e24681a7008e4ca422980b302a2228c403880d2052441c3ce9151046649fc06d952d098d069e07a80ab1a7103de16d8fb701ee0b6c19981a7067a3a82199cc39034e0ccc164833d816600f402d838d283a5cd2199c0b3007a0b0cba9816b2a520344bbd42db81ee01bc13942c380c20f9207bc0ab01ed069e07a8f5e81ef069c07b8d18834f0b0c07a8d19075a069c16d8d9c858709cc6a440f7875a03dc6d78dad0bbe10740d782c281ef03d407b41a79b6a36dc6d48d35071e586c8a48cd0819f490405d849f07ee01440c0818701c6135c067939a81eb03d41ff833d034e49040b28427104244249f08eb8834f12ec1ff81a7111a2084409948108d2208c8fc89550ab60cf407a83f71d3e55c41ff838d073a3a1475485d30666460436895991d863b1416b8ebc834f156c0d38eea8ab726bc07a833d034e0fdc046855b2ae240a498c878f0f8e09247cc82f1001e58848a3906320da172c258455b89760cf40d3861289ef14642c144bb867a12ec0558d12897726bc0d380ab1b450cf606380f5095a0d5c19e42cd987200f4a6393192a520e643c891090cc21df440b8821059a52ca1abc03d00b60ffc446955b28fe4cfc410882504121984409877d29025a94a73433d81560cf40d380f507ee0d5cab884bb093e02ec9c09240897703d41fb81a707fe0e3425d8d0d1a42174c4468823104247e49ee95992302121468e86c7241112ee07a81a707ee0cf41ab9571075a26bc1248dbf068640a46a7800f1b6a12d6293859886af358c4d78d0e867b01244a880f501564adc0d384ad018e2fc45f9833d1a41069e0d3938d015612d20d3c1a7271a02ac1ab803d2e66556a1abcda128920d5a0d3d38d0156069c25ac4571fae243c75c4457a892344a0d3c1a7271a168c2f585e703490e7e378962b1761069e9c680ab0be2023407a8051271a49cc05480ab064a069ca248d0e864b17ac1a18d0d179e354498c8bb10a4244246a98d4b104220fa0d3c0ab034e512469141a780a203d405585eb068649cc0468521034e34445ea902502d62ec495f973c834f03d404685210bbe012405583ff05e20e7c1bb888d267e208c41485450fea1f54bb882690d8e069c192439f8bd60d0c1cf8beb176236e21cfc5eb06860e441ee8d2487232f845d8427381ea09ca1c7d0251146352a139d4491d723464139877b10124ca473a431b807a556c10082ca84e744cc74f4205a98e4ca207bd31901ee1e3ca4a8d2881ef065c0248061071a4c642bc878f0f2244242ed85dd1012004c40b882126520e5c13994fd2a862f2407b40f9900e4ca207ac0f528923b9207ac20501ea512407c80ab271a2234412877d10460ffc1c68ec11a26082c03b810d071e0c6c308438f87fe0e42102c0f5289203e40558e992732344a07cd44901ea03e475f40f581560e3c07a82051872346c4d78dac840b03e407a838f21ce26bc77940f581ea0e3c1ff9449187234849ff842683d3585c9f740f5871e) (ReplayFast.packedGroup 6 0x4c3ff8e31206601bc009843520fe004c76485a3289a0b243c487812ce61f2488485db21021f6cb5a8fa08fb71bcc65685eb0686065c124822b29960bbc0b28147094e12a48eb94bc886b004c83f80131d9253943c080430b4601bc00985df20320b240af96730fb63e848779081086a242a3edd2cf0fb51ffe00987ff1fc638bc83b937720611ffe00987ff10023f940099377210520062ef8eb520723f4c81a82c90082488c81e82452ffe242c28a90368fff373470f8e371c121ff620292068feb146484047f3a32618823f3c2ad08f91f7e00990708fb31f6404a47dba89a1f663c188232a8642023e6c2490f4b0bc4193411f80aa0a3c08f94ac8f2708d4379834a8dab208c41e84b6864f055c19396390fe51b0e02180ee8d1f0414160465980ca030401940f587ea03d231fc3830a6d176e37996868b1308d4aa64451a2a60cda1cec5ff097a468a17dc3d307be4e6c30040eb8bbe127c07582fb273508c639b8aa2843b1664075413d87ea1804b65934881f70bc411887ac81d70fd424f87930c0102de0278125235655ac0bb863e8027004c9c6845080db055c6fb40458e261d6a009c6d5008a11443d280b7073a004c1fc85df011a10741f784a1296e140c590805100da475cbb885b90ce619c433383c101ce03ac2e185c92e8203ea009c0470daa01142288b210f4a02dc361839d0bbe1a3c009813d05de4c64124878f0f8e08ac0cb8fee827b02ec0288893276e06041ef84a9094e52e403685db26f60aac32785890d21004e0239021027a011c7f98cc3198e004c821413d808e408410e815700c2102c09e445188a219623d7c50323ae44f214ec3f5053a19e437b84d88dab1a3c22887af0daa011c71f80610816011c1c680cf1fde36443cc8f528f8302ac71f47b382ca0bbcad947af8bbe0fd42288659011a12c402390a508a20fd43d28659008e1ebc81086fd0472515a3d7c3dd043b011c10e8f908f5709240078faa8f4b114436a47a18f1a53e23cfc239262d1e6601d8070843b01840238d45043a3dfa228c0471dae011c22847938dee1b94b41939a8ee73a3c0a98f0a8ee300fca7b476793863b5a3acc3df2f6618923a8c54509751d3e11d8c208be30fd437e85f1165e18023a1c44b28711c3e467879f10ba45fc43892c88e0b0aa4a2a4701989a312c32746fb806e1b8699a80948dbb4de49a746db8ada1b5e11a862d005a31e22edc0bb26dd15e60be888480e30804aa388c500e21e4216ec44f08aa220a022c0472146011c81f80452672176a022c0450d85032628182dc808b1a3c36a8659016e1b5c36d952f0af20114030840b008e0e34aa388c50f2235d41008071819201c236dc06108164ca4be788068daf54bc0238f1f1a5e1d9c79c46d581561962365c0d12a4d1b0e02390a2827b0bc40b5813c8cc737dc0b58e428bbb44349fa423d8a8208f22edc0471ea515e60238fee816f011c853868f008e02dc32c8451938640fa05bd38d0d1e011c0558663121e3fba009c04900c2102c1c69547049215e40cb878f0f22176c2ee80130f8e202440b822b072e4ca4a7e82f108a2113405b42d585aa551a356d54b0d591ae60b288928d6b188c0f586908d5b5d0c25586390aed1aae05e80bb09551aa6ba183ee8d2f023c05d80328d235c34311426d897a09b4381468f808e3b5a336d7330cda365a341c1d70a822a2a336d7330406356a331cd752b42356a32dc4531bcd19660238e3e84470a9c15982232d15195e01e88bd0731195615b9193234d194e229930c8ca343ac4928fca804b0094a9a463b846a44f2318c1551a8d18b614794ae834b0fa40d24613afda0a3c09296048c230924a754359824a0d62023c04728923ae2307c1252b69011eb1480468c171bf4c0245f187ea28a22f6c45b2775179e014809d03a116de37e8235051e0d241a5835d0615166611a96908b0b1c74450455b846a517a023d449008d12ee1fa8584896f1454b314497891a582a24ac4492fca115e00c9500848f178c12343ff8bc257ba1f2c08930150eb68128e6d124a3a0a1d2c1230f490e46758952b1df50e3e884911886b30b5c40296cb02f6494a1abd4932a9d0cd6a2687890f92560a199c6df0eb90cb63c187c717a10c9636c96ed2439011e0238dd086431464bff431b8bbe242a164c0410a365ffa139d2e9121506960309109102602941d293e081eb127c9794047815609cc1fb804706424e340d29449093e0ffc210839d01ea096c164818d078228d45418b33019a0344a3f8be48593134c26b844b0d8e0b24a618ec0845322c40c397aa834b09cc02381a5271a51241ff82291dd6109c41191f91d72530c22585d3241d0b26213882323f2460207ac273095a03d473783571a15069605594490592069418d8c391d7106962f5860d1d72069468c42c9a8923bac1648e9e8643512468c89551d3d0bee016832c85ab49943ca42cba3d6149c0bc947502065c92139c2d5059609cc9c690c885ab0b44165c0ab28920b5413981a3271a3b041658d2085ab0ffc16a89af05f65734b798d1285ab09cc0d189af05f60c8412d81a307fe0e3416a8427104647e440495e526523aa45f28233067a460425b8a4a8643183416ac3ff084e208c404932905aa344a17dc0f51a1639bc01e82fa85b7121c28a8ed12a8509ce13994490bda25541398ffa859b)) (q (ReplayFast.packedGroup 6 0x177c046841d07de1284a5b87ae835706ac86388a100762b1477241ab807621ac1fc85df011a03b420e83ef090a153403b914904722c8421a81ab040e55741178ec51cde3a1428d85832c1a05440058823104a20f43dc877d09861314b7386c701a6554c2a281ac845f00ec103955d0aa6555c28d8eee835706ac75f906b00b221820d5c1ab2652202c41294c72c1a3c0a0d5c03b1cf65364aae40ed90d601dc8a4823916420fe421a801301da5aac0d58d851b0e34b4243913d28ae35cc2a286c718b106ae21a886b00ee452407696ab07f202349c580d5035636acb8a8d78835710d4435807701da452404683f92716035424296ab04722c842ef81ab2a86208c414883d10121f541178d7d1a6e4b2c229854527d21302117c203109e55cc68941ab9b665c546bd40ed90d601dc8a4823907f2004c01d80ed0356422c84884010a3244f481a8545148106ae076886b00ee08e41fc8013227a15149088201049e10b41aa8eb481db21ac03b9149011a0fe49c580d5086a03b4ba381ab1d76415c27b905e835700ecaae8ef12ee63bca076c86b00ee452404683f92716035411c8b210bbe03b4b998dfb007608e45908ec51d7e3af4737851b10b610ac0058823104a1ee43be96e7045e1b1caa98545035508be75e889701a219d2076c03b040255740768545066d03b630486c7066e154c77d8e7b08a619d206ac41b0bbe1634b82407781aa220406a80130d5621ac2f5834300ee0fe42ef808d083a0fbc250850300760354009822f296e475cbb885b90dd61b54438840501d921c676a820104bd1b564878eaa845f0354009822e80ef0354009901900ee1aae4878eca8ceb1b54aa140778026484401d807701db0164100819704925cfa03bc03b1d6a3b341009543104620943dc88090efa4ca4a948077032e39c4225810d01d90d5602c9578849f243c766422f921e3ad4ad08ece81ab10d443583f9045e15340f980d50cea0fe42a6808d271612142f58343049e14041aa820304be56846c043559a3e35346de815706a908be21a886b045e07cc11080d5011a0fe49c583390cef19dc355820303e32b1c5688a49062a0c4418c8acd15aa2ba416c81f08cef34448128d412e5e20d20f9c08d07f24e2c20d85df03e508be43585eb068608bc0d0c08d07f24e2c25384a90836177c2c694b72e0a475c0d09770845f035421a8675086a21ac1e3822f2d5614dc5c3422f849e106cbfc848b044202341fc938b0bd60d0c2ef86910b264d1c37594bd2d8a19dc56c928929b2080c1178d7c8d57347c6d983dd1a990c1688682f30609068637581a1268d093e6bc824f1b5519d66888d690ffa35ba285c17d0e42142a334c2f1159d035606a886b011a0fe49c5841b086a177c0f988708acb01ac34845018836177ca5b808d07f24e2c250850306361c5c30f980d0b260964327835f0dd61d7433497708957223c569426d897a09b425586ab0dd610fc97141f3a6b2163428081f30d21140620d858d25260edc35e850089ef016427b454386ee0b5219bd557267e145428d84051dfd035643585eb0686106c2ef94b7011a0fe49c584a7095210d419b80d50a8a475c11085430cde19d444c97330aca22864878eba8acb0f1c56d84bf15ad150e435808d07f24e2c20d85df296e17ac1a180d5268e14fc1fc808d2716129420d85df094e1a4412bc2bd08fa57da06ac86b0bd60d0c19b841b0bbe52dc04683f92716129421a977103424d1c37586710ce6095cb8382210a865ccc56e8acd01aa3cac79e825f1e89150e01d88990aa608042a1955d1de5150e2a1815d2652531c75845439cf60a947ba43378836177ca5b886b011a0fe49c584a7095212942f583430a861814ad4854523ae19bc3638899066d150e435808d0bd60d0c21a85430aca4a9445048a980b201c22a1c86b0836177ca5b808d07f24e2c25285eb068610d4bb881a1268e1bac339970704422a6a0d0c41b0b26150c0d0869091435ccc5244899ae664fb219bc5df296e17ac1a184a7268e475c29f8623048a225c2028059014a1e3c3c8883d0efa452c830833720b1225e75d82db1d791dae1b794548ad7065c3b545658836177ca5b856b0aca17f4448d3472715223e56f873315c1223602c81828f431e84a594883880a343a440c013086a360a43cc3770a3248e2438d73304420f1c56c44e38bbe52dc1fa83ef09c6535c25d438f880a00dc28a9339084a545c410838f2ab921ae21a80b090c3146c2c1485f8f024424b7e42a5854a52d242ec16b0a2a5c7a42dc2a52295216602485530b59215e3858856909f01244274857848a4fd2427d4e3260d210e4218eb4886b02ac21a4327a0423adc51d904920823e441248326908740347c783dd206d20ee85890bf108242e23ffcedd21723ebc0b59294886b1ffc76b87ff086a38fc7f7946d2fb2429a41bd267107d20d6202816b0492501240fc6690d491ffe21a87ff103e51b47748eb926ee3a7a40fc7ff2d32207a417c1552a2a51f2415d5f70581207e3ff843528da413cbec8fd69037057c5a34801889608423ffc43528da388c70687ff2b42375a3ffc405240e393a21ac4350fbd1d3e7cf937f1e8d10d621a80131c621d3c81947db86423ea49bf8f508e9f0fd42ef965500263b24009874f0fb64204290823b12bd1f6e0218321211110d63ef80131fca) (q (ReplayFast.packedGroup 6 0x29ac1bc8a5e81fb02e423b812101fa042a19bce49216e3d748b39048864f0c9c720815d1bc90c9e0af81591ea901b67d6806d1c810c468b38626824f2edc09342dba68e0512166c1370215080e9dc8202855f03dc4138f8508a63c1214ec5f9038e46d425e802903a109fe52c8b0f149d049e245812684db1c5c296876084bf19c409b424f975a2ea439b8b72845f055c7014221949258bc54f42078836187c1d4851084070f1c1d941f3acba37bc0ae8e5c83e32bdc58f831d160d06b67578ea91cda459c6e440cf87ce180a054ca7727ae497203bd53327424942038c0710fbe21ac04685df083601dc067858d2526469c05484e2819f21ac03b808d07f24e2c24e85df258a033c59082390dfa5a440d5c1ab061606ac154835d23120d2a0d5c349068e0b648c440cf80e210d443580770cda08842ef92c5011a14841fc938b2042033c6a28d951a2e05ac19c92871556092456491e106d61fecafb40cf80e210d443580770bbe4b14046852107f24e2c19c80cf0cda3f5474e8ff3034300f406ac24901a9033e810866d04420f1c334890f1d1101de435807703e6106c2ef858d234e02341fc938b094a0684054c2b32e1501de21a80711b2201c443580a9164201dc7f88ffd1e3e3a7402c81aa80ef01c448780771d6d02a603880a91fe2408421a866d044221ac04683f92716033c7bf81571efe408419c82f1148506ae3298fd4819f01c4054886b011a0fe49c584a51fe63a742078059086a19b4abc40a9815201c421a866d019d02a64358071035602a40d68501064e243c03b41ad90d602341fc938b0152014420d822e835717ac64395a1199102a603884350cda02a406740d580b2103ca59878d0149033e067890f1d6d033e01d807729661dec3dc8809019e24b485840cf80764ca45628f58815306ac4354077ab423b72038c86b011a004c2ef80770a4203543cf80a91fd23a6c7e7807107ba3df2038c0a900260354435807700e210d46ac85eb06863a6c63685df0f3e3f4c01e94c7073215140759770815310d406a80131b0601dc43580d50026177c3cf808d0a42093c100890f1d6a02a43a893ec81533aac43c8ed480e30354009886b011a01dc29080711fd2100421a8d592e663a6c054825f1ef902a624f80cf26463c747f680390a325f5c215407181aa21ac04680770a4210d400985df00e208e4a779691006a151405495a7267e35ca054c5df04725a442a294ef006a452404685212422093c99f8eb509ee40f2038c0d510d6023403b8521086a004c03895a71b12481c6b94071886a004c435807701aa0884046852100e202a480e90931f460f74767407180260354435808d00ee14849088435044201c4054c20707862b62038c49f0076088480e8ecf00b208040548f4d053a09fc499807081ab21ac04680770a4217ac1a183f90bbe106c9c5849b035a0354a5b84fb097506b643580770bbe4b140468521086a06b4101823929de5a4401a854504da5ccc0f88401267e3deca768e9884db220c99f8d568407177c21a886b00ee023496281ad0a42080c6b08d3f1aaa0f74687420390d602341fc938b0bbe01dc9628435067206b411085210405097ea6f94f884075ccc0f88401066e109a0f8cfdb0b7e3a8a0d6c43510d601dc04685df258a14840d681f104724524a779691006a151412f82032b42344c6bd88351a85097e6d98dbd106e35f20f8c86b011a0fe49c585df00ee4b1421a81ad067208842908676835b21ac03b808d0bbe106c29081ad061a2c8411c914929de5a4400a854503e2081c12f826d040e00ec48794111d8a1ef4414883e84db243c75e425fae2a2164289857d08da45ec1db41f18076177c962808d0a4208040f88ebf20c20abc7cb41f1aaba4cfc2008390835b10d411081ad040e21ac04683f92716177c03b92c5067256840f8890f1d5106b64358077086a08842ef92c5011a0fe49c58339035a0f1c1008a45159e0c541889778835b243c758407790d6004c03b825f035a3f9c8a48fed16423c74b06882310124ca47e941ad90d6097c8a482390bd60d0c1fc808d271609b40d680d484db21ac12f8b2100ee10d41368d5f1a1e34a42028bc71aad09b603b8ffd10d6097c8a48b21086a22c401a826d2e625574750426d84da202c412960d084e1014753426daab20b3212fc01300ee097c21a8d592af63a6a12fc86b07f209b42a681f310d609b42f5834300ee10d412f8d5f1aaa343c1fc854d1a7e14043e68d6684bf01dc21a825f2e6237ec750425f80ee3ff4435826d2e6617ac1a1850105b6097c75380ed1fc10b6e74b80ed1f9909b621a826d00ee343c6af8d611aaa550c410910910521f5441187c708020924aa38267001608ac188831305b509b643585eb068609b40d0c1a103e50cdeb9988290faa099412481f11d2d09b603b8ffd04da3f6401e95591d4109b603b8ffd04da0cdc01e83552a86208caac880905990d56aac8ea2866f3c6c74c80392ab109b6435808d07f24e2c20d8051035608be356826d297906ae1fc808d2716177c05d84a70952014420d8305112606048d7873a81db00f4aac4077835610d46ce843510d617ac1a18077047203b40d681ab22922c844588035045e35dc2a9933f2aae101428d8d24845f34dc6de8d7d08a6146cab341ab8bd60d0c03b80ed10d608e40d581ad87f2) (ReplayFast.packedGroup 6 0x193c01485ff022501de20d85df296e01c430083db0162013c03392eb010a122c92880ff031a1d7c3b1871924f50076067801d083601c433a80b1042a021c03b84c1070d01de033925108d201c402780dd042a5f94107841b0bbe52dc0fc8a8315ce023c975820300ee121435b84a503260c14289875103e60ddc5ac831516951d468109025080210a441488210faa2074132885709d919d6067801d01ba01c4b8880b1009e021cc1081298836023c975873a819f007406783cd01ba01c400e80b1009e5e6c0188674819f037403880b1009e0074bcd803115ce04a436680ce825301c4058979b0836177c00e86eb009e00c406e81d7033a19d44d486a52e021892067c2211f763d8c86390271146413a018d7110836023c39d8031073a4d440674031811e106c2ef81d308ae17fc9cd884b097a0c140a18435006204a239dc5df296e1bac36f9347060a5a12399c42b20410a865a48ab916d60a8451841f198d207c2393d021204a3864b3d900e8dab29fc53e872f14f51ab62c19021205a2b8c21588230f06025c70c46698a36146472b8ef12d32415a2dcc5b916ba2d0418c8b4c80ef05dc03b44258836212c0a5910d060a18941808258803b007403886030bbe18041eb80b100ce013c06e84250d9a06fc04586ad15ce088433497870322409c1bb8a788d5b1b343558185058e051a355c6ab0326051c29b910d040d1aae0c3817918d25b742eed0cd1caa3da499c9054884b02c40388603009e019c2ef860124320f5c1ed80dd04061aac2ef841b00e202c430083db07ae013c033921904060bcc06e8ae7003a01bc009808b08ae212c22f869107520a6c0c881850a1231a4212429b94ce29e45108a89151a0b14bd742038836019c261804f0bbe55540a484572b9210d410181468293106c0a28149109647842ee401d80e2180c058804f00ce177c300921907ae0f6c06e801d06fa06440c2838505361b340df875b221a051c33acae704423d8c8278bef1c9d0a6e0c2806708360a6c33a86ab8382021c60092508ceb019c027808b08ae212c19c429baaaa051414d8456884b2a5c5328a71062e109200ec0710c06177c30083d70162019c06e928d0cea1b3400e81bf0eba1d8c38c910d030e051c8c28ae72bee0964345ca791492098452e467581ba02c49468071009e019c2ef860124320f5c20d867515ce0bcc2c19021204a109428a902285e744341799172884b40848128401084a208c3c180970232385233ad28d0836019c26195550cea1d7c38c910d2b9219de22b81488ceb555420d8187028e05148c2830508ae57dc180821523190de652c8a4f14ae0de4528466d98d62eaa334cf7920d6399c99c90e88ca731ac5494609950e5ac453a45b9950e29bc18b8a628b071ea452f8a6b062629822a9cb39166e2cea280ca47152e2a5454c8a910f86296a262cc69063907c626281f089f75d9c4538aa91549138e25195e0898b2de4aec8baf0e662dd2261c68b2b3d07c60f8902c88bb26cc187898a887f0ccc997875c885b429c216902721b60ddc5b9442da1b6146c863439196b640848128ddf20590ce6033841b296e1a441d483a4863b0c745a88b60863b0ce418e831716ad0ce65a1831316910b365a98bbb062e2d8a12fc435296e5924101c30106090076300860307b6007209bd80d0253096431240e381c64082090ce451076411207ed6ef16aa0c3c5b240e38722409206ec41b0bbe52dc038971101c609d414a80fd086a02c409080bd01ba193c38f862506be064c2a58333025206fc0438b148253009c20d91a707420ea429b82cf0191048603880e304ea106c2ef94b70162019c07e843505160a5402a971105b604a42a5812501160394225845d087e11dc0909769098201b420084350326144c29b84250e321d7441188210c4a1b1c4049109048a19d409b8ebb26fa3e5209bc3972a4e0004aa38dd2825306d40df803307b6181207ec07101c60a2c14a82750836177ca5b971101fa02e405e82c10c9e57dcc06871d230903f6071827500e2015420d85df296e0a2c05880fd024a4e8405b854b052a039422582e7026e57dc1d292c304b205940bd8185030e4fd439387630d8e0484bb4806d080219d482582111dc9049e8d29765204d048611084c3219e209c863406d80da408207ec28b04ea4e8414a8055036a57240df81212b9618141ed80b9020a0b32071c07100aa10b4071825f00aa106cbf184c481c701c420d85df296e038c07e895d085a408402a97110bd62fb409396970f6252bc073806d004200b405e820322e6076414d83390bfe19c425e864e81fb106c2ef94b700e20154ae781d7024e5812071c0e3041e0854b53863300ce015407e40e380aa573c0eb802d033a038c09493a2898b54240eb801b078e112c10194a309873914a5d9044885b01c402a842d0162097e09294af005a075c043825e89830df4436836327e9097e09280e70f625a5c033841b0bbe469c2f5925127720b9c12f83af060a180439083d70c4a21241af876f205a08bc19c4477883610d43908206886b0dbc1b58624885b01c42f583430836177ca5b8055024e52bc01680b903ae572405843e7845e40b214dd4b724c20e1490d90fb053508be1f3822f1cb90f9e0af81531f910e463b1902d0a325b721aec67123150d563b19787205a0ce63d48a6914c2)))) (q (q (ReplayFast.packedGroup 6 0x1be433d4129a1aa43347e090ad01ee3bba089c071005a00642ad810198d214dc193403195862b043978abe805b01c41128571005a006411a91270bd6073c350820700620dec08097a10836019c26185df03160abcae48a2f02f6009c0344101846a106c03384c3009e177cb45818b055e10bc517845f0322061401393af138a1432018c071046a02acb888571009e044c2a2841b00ce130c00985eb0252040401882770c9a191c1a1804b190e32fcb6691670e0100c6107841b00ce130c2ef82af145e009c01886e72a8a11cc18383a509fe04da018c1c50061040611a91270bbe5a2c1578a2f004e00a48c3845f275e5514373871d13760404470412980e2013c20d806709865c442b88113046a0ce40db81c50bbe181c373812907d615e41858340867308d42ef968b055e179c517420780e2006411a802d224e14dc00c802d00e208d4893832e839f458414e402d80e20894033804f00320f6c1eb85f9243200b40e78571046a5c442ef85db22c20a740c88207060307141a542078836019c261804f031a061c1a583470116081c2788a1308ee13e4060882a853b0854143837f02560bb20e7c225005a01c400c804f00ce48641eb83db0836130c2ed8579053a458438e954508e657dc2848123039e05ecae482c106fe0bb2016c019005a18fc03885710602006411286a50bbe106c01688d1009e019c90c85f907b60e0c634818b0672021c1c84339885e117c1c18309173228dc54980d11ed10c2622f8b992f0e2eac51b84bf30250c06184802c808b5e345d4402d80e208940278067243217e41eb83db0ae2106c261801906021a9419c85370eba554402287130e32117c016819d2a8a4e94160433980e215c418080190d4a17e43b1832f98d20c9e11a8b1c861f177ca5b86030df25eda184c37f00310c1e21a87210a210c0600c85f900e208d4143834a855f12845e942a7a33645b40e941cf850e06f40e7868e853b106c2ef980d2ed64784312429b811a02c213fcba117322d3ca308a36844b01c49c680b0835b2a4c54f874114f1058e1278101152505260a48a6d1d1e189c7aa41498202146c28c8163233e13ca080d59101c7380c7478f16808b1c4c38c9545274200cc0608445105500c611a834a803300649c68070803b2c1457a830f15fd00660188071003a15c45da832700e200740588571006246b42ef841b11a2062c0c280e315ce064400c8c05070e498415388ff008a0a7418b827f2f0e40b2022c5df083623442b897110bfa0964064875927150066038801d064e02c401885df083623440c5819108be15c48d6818501c62b9c2a281a300261cb41c28019041e1384216839111ce240c47a810111650066033804f0bbe022c47f92eb008a1ac400c8338808b06ec2fe85fb008a04a620d80670986013c9758033065e4e2a071c04f0ae25c442ef808f02264bac1eb85fd0722021c0a44031864e02c400e803100e20714033804f2ce2022c2b8829905520ab40e586cd04ea106c26185eb035a13c4071812915ce03143228703060e0de2094c41b00ce130c038804f0ae25c442ef8113268e17e435540e380e206b415482ad2e22106c2f580e315ce03143228447060e15bc1bc40e3818609ec389843e80630c9c20d80b100ce130c038801d0ae21514b8880130bbe00c48b18083010a06340c0848b24a204a4112842d00320a7409182db2b52221417980e2844b013c2b897110836177c2f585fd0bf6044c57382f306a904a61368761288e1c64091403181620c9c00e8129006105260478019084900c6038845f0836019c26185450026177c112842d035a052410a808708ca55849288391088a00c48c28c012a8a12941808146829301c43588067009e01bc20d80130bbe022c00c829d0d2256a41d4814915ce0a6a112c071009e15c4b88841b0bbe17f42fd811315ce0bcc356412981620c9c0338071003a151400982af035a10b4094808722ea1194928826d230906b60478ae711fd04a603886b108be106c03384c3009e15c42a297110bbe022c00c81d10d2200a41d482250bf21b7c1b0812906122b9c57881ac844b106c2ef95a9029211241798224855f0c9c0588071009e00742b885452e22106c2ef85fd0bf6044c9468ae705e6160c0d6d021204a06b41579022885b17ac1a1804b190e5b3c65f43918836019c261804f011649440db81092b910c9e00e80710162019c19385df0836013c0de869705e60e442fc842d236a12f4173802724b510b6038801d0162019c19385df0836130c13a804f037a1a5c17983910dbe551405e809d00650e4614581cb04ea106c26185df28ae56a41ed84f1017a02e4aa284e30d8a461438f882a81c7131407140f388ba03ca193c01d016201c40278571024a10c2089c41b00ce130c04792eb02250c5e886813680330064ae142258c825512101d02d18d619b4bc58ba88227023c44840ff864e408206ec1f32059033e18286bf060260348c6407796b22d2c18b8b7e806310d4112401d80ee037400e8071019e02c402780832b9e00c457391d9031a08840c5842c819f106c2ef94b700ee0074038860107b60f5c058804f00ce0214975848b24a206340c58181024622148788645060a0e4203bc01d01ba01c4b88841b0bbe52dc0c580770dd61b7c9de80b1009e019c04180852b9e075c0e9956124a2) (ReplayFast.packedGroup 6 0x38cc6e680f71be9054e00c83c3162901de36682df017a01942784023844a02ac0098019064e01c411a82a30bbe008c1fa908900ee08940c88a8f23ce0f7c24e849b2f6652dcaa2817f05fa10f427d815305223e7a0bfc3bf22de05fa21ed19b077e45b48b284fc867300a419c43dd9c6a37341ee8df480ef008c1fa85df002601c400c83270c0208d40e58341087a31ac1bb807716fe285c3988b80887b0d048b0876f142e01dc21e44bd9816227c6444327864e008a223cc2b18163224b4c8ca680470894055802285a741cc81a84771c65008e223802305a608920a1c46508ae050a21ed0211c2e3aac308873285a7004c00c8071046a013c1a082b3087a0a8c1698191030a062c25e803106c6603c9308682806313ec018815d0906028c2558dfd1b9a05ac6fa44bda3365ed431a866b147a039c0ae94c085a7004c00c8071046a0d04151837705a6285c18ccb7f14f20c645ac42d3802600640388235068210f415982a306ee0b4c36a8483095638bc6e6950b085512ae0af847720e5120e70f815f2069119622b94ae82bb0a8c23280ff24225694719815d1bc50b4e1bb868d090607e416987d30faa21d441487470da610ac8394483a336013c0eb85410a6e12ac5b885a716dd11de90895a488cb40d479b815d201911767198de302a237d2223c0230c0502065818081201a408470b96991d5510f63348c6b1c5e41d4818884120e50b3671790750e9e3b1a09fd07d212238f481e90990536145424394970c263d42011c0710032004c011813f046a072c2a2804b06820acc50b837700ee0614bd981912b1630140a39787059a464c0368669247216a45d3407786ee01da216c3bf08490e968c983a4884b013ca53808b05b249da09fc019077e04fa1d2c5df07a61a421c8c4470c9d0b1e83e81d59c7a40f4b4c8ed4804700641df801900e2004c8b08023046a070c1a082b30ede3014015402380e2006411291610ae2151402780130046071404181d5032231a4218817f06c107561a5804b15e61822011c0130032151403880f3044a45842b88569009e008c0ea81850322062c16c82c70742529cb24837b14a60a6c03697690a3205fa0eac013003245840ea8b0b0535075603882250032458401181bd002615148c381d506c3424471e903d22ce3d420f8ce37211a40e48b38f4c8047013c0e880230116062c1a581f086ab177c1e98f14868341f471e903d2cf642620a1c14315cd0bf671a85191c5d0ad683b851b21190ace71b908d212640e4420901c83ab14dc0ea42b19c2e52ec80642a3a042385c812967b201907c629b81f0853741f48488e3d213240b40af8401223d09de03885df118602c20eacb9702fe57645b4417f971a2e2c3978b88827f14dc6348b1281e7302c6448ca7195e00b465840e380e2177c05883f9046e181a066c1090905012e8108e1720364094806802d8086544200cc01900e254bca3680b08033004c2f580190a3a00b407186fd019a0d0c0258c8718c62e7c3619020819b177c20d80cd005a019c261801901c61b9437b80712e22193c23984990a42009c9d784cd060e1424afb86f10546048c0bd973b0582061404e82ec81c700641fa9275019b01c4016804f003214742f580cd056a0ac4159834325d633146318c2d173e05fc12c813e819b106c0168067098601c400c83f52e22177c07980cd0dee1b9495192ad0c9e00a4033804f07ea062c0c884d32d9610f48df83b3010e075c2fd81d0819b03cc20d802d00ce130c038801907ea5c4406684bb0ae24ab454740cd803203cc1fa8a8f0bbe0064038849d083600b403384c309365514079851d0b32519cbd99711255a02ac1b8818b0322061426a844b0cf2252c22d8119053613ec0718031019a1dcc3318dce819b0a44bb3842b143e075441494bb2ace1f54066826704923712079c41b005a019c261801901e61bdc03897110dca193c13b82fd0a3a1bc41f58029004e013c2ef82a306820d841aa84cd031a03942248391010e27221c8c067009e106c0eb808b2fca0ea4155869086c30064038802d009e1bc415183410a3a45dc37b83eb004e019c20d85df0bf60d54266818d15e2039422481c50736022c1d4869086ab27ac14d4341804e40b44f584cd031a275446988ff01ca034479740f3803203cc17e83eb264503ce00c83f50bbe03cc3004339813a075a079c0710ae20bf413b80190a3a106c2ef869f0672072c1798a0701e640b219cc019064f0fd4a2b42fd80e200b420d8067098600641fa85df2e224a8c517829d893a126caa28600829f539404b81531f39038e14e80e302a6053c6f7429d85221dcc71f429b9dde3f041ee90d4852314647268ee72d32413208cd021204a31ac3998401104604643c18e1503aa025a13bc0710032177c11a9316840f5fccb11838680d3234409b402d805a01a40388113846e02c2034c0190bbe0fd4302402d80e215c400c9711005a0aec15892ad022500b603885710a8a0064b8885eb00d2081c01692ac840f0064089c29b2dd501a620d85df057e0964a68402da71a1c6a00cc071044a013c00c8235005a56ac2ad841b00ce130cb8886130226117c153829d040e01a420d872102fa09dc32784732d2909de2ef86e705fa138a034c04f046a56ac7c5841b00ce130c09182c102f611e403483b3010e4d42103c291039f)) (q (ReplayFast.packedGroup 6 0x1a0c2ce813f8c86468a044c01300e200642f580e3004600740588545050e03cc09f82e101121b9c1c3413f8bd6004c00c80e300460074143854501e617ec038817f016100ae0c58424803b01c49c6802b0032007429083bf13910076058802b083a17ac009801901c6008c03885df027e083c00e82350d22040e8e886370c861c0a00ec019077e00740388019016204fc107804f00fe00ac03881b50bbe18141ed841d296e004c00c804f0bd6038c03d803302060b3cae48529017223b4541413f80e217ac009801901c6008c00e802b083a02c409f804f005a0b1c03b801f13d60efc7494077846a177c1ce8076827f177c8e7918f055216244d4813681ef5554476402b80e24e3407b85eb0026006407180230dfa00ac1a082a301620ddc0438b6681ef01c40158013003217ac0718023003a14dc058918f027e31a4127876b0106064a03fd3130bbe07642a086908057007403885df0056012e1fc970e805700ac00e801900e2004c058802d046a0d04151804b06ee2dec5be85ab15a9012e83b9093207238dc90896a0805b013c2ef93130c0a4d4494183db1f160f94348402b8bd6004c00c80e3079a008a00ec0190bbe007420e802b03da1ad2015c0710bd6004c00c80e30046071c2fd85df0bf215a42b8801d019200a40e8919b083a3c5438e854d051600ac381852713d60b1a015c0290dfa461c47688fe803b006401581ed00e207142f5801301c6008c11285fb0a8a02ac016804b0dca12f4044807f010e007203fca1706ca188200ec01d054500b600980190bd6038c0118071044a02ac01581b70a8a177c37e86e701e6022432a83e301ee01fc4fb862d005903de2f580e30a8a03ccaa2827b017a00b60f8802c8113177ca2a808907c63c52044c1bd2a8900ae00c83bf0055012e2fd854500962c6414d402d81ee11741428e8f0086555c7a3402b803217ac00980e3004617ec10a802d01120adc015909b16324072044c02d00e200642f5801301c6008c2fd81c7042a08942b88089213640741bb8b6681132fdc01582ab06be0e6a016c0190bd6004c0718023042a089437e80ab005a0adc0159077213640e476782b52a8238da016c013003217ac07180230bf6089405580710bbe071c10a86e70dfa1514a2a8f1507c600b4079802b2d920e9411e808903e209ec0b14215a39e16bc15582a928aa155a0f8c36105fa0414818831120e5041628d85192115038e1a18ca48047177c011841d020a038c38b80688367385c7c381552035038e2ef80e303661802071c1b301c60414011841d0bbe02ac15794b7003e01c42b88569009e00642ef8109077e1ed2084c41d041e07b48e685850c521c8408441b38366038c038801900461074082804f07b6177c4688603301e08d4930807683670f6c03880e3020a008c00c83550bfa1a1c390871d2a8a06f40bfc18b0859054e0cf81d6820b008c20e801900e2177c08287170eba3c54c06861f0a96167431b83bf22c645a427e82768213085432741058026006403885df03e2230c30086030046107407194b707b60fd411a82df0e4244341df804f02a606ccae4810500c60424ae2817e82a710f4a51815285bf177c30083d7083a0064c06861f026e167415c83070c92494a0f8c019077e07c2157c0710ae215a4011841d0032004c2ef83ef0a06128422382ae8517177c04683f9019107c60388023083a177ca5b80191e2a1c74aa2865501c6085405581f0842b085410795c92e76019409184750182042a0f8c0130032038c0388023083a177ca5b82af03e217f41f782c722c2281a0f8c41d0bbe52dc78a871d2a8a0abc32a854528ae0e041ed83f523360b7c155828b005607c216fc04f00ca529c278818d03021114284417f82262b9c5378a87062629d20a9d09b203a42343698b948227385c80d900d26723cb2011c019077e008a03bd50908ae075c1f2819d0d21008e16f80230bbe01c403b81530c020f4c4688235062e004c00c82370546044c0bf81bf0b710b7e00c80230bbe054c30083d3070a0efc16f43c3ac624efa1c2c2a90e3260743ae86370d490b7e009801900e201dc11b82350046177c0a9860105460f4ca5b83db0976044c027831705be08540d981bf2b920194031846f15ce160a16fc04f070a0b7c2dc43858ec6528c28990771c6e40e41bed21124090b7e36682df06bf0494a534287856e0d8c1af87f282a7008c03880770226070c0a98019077e05fe00c801302fe2fdc659417f870a0df4143807082a700641df8013003201c403b8237004608d415181cb0ae2044c027817f02a61d7a0bfc2a30a660634304843102b9054e8868b5a822701c408980778046006403885df0c06515c9aa94b70caa054c0bf807707b60d5438995450ae20e141c08065235a02f4278407782fe01c4011860328ae0f6c2ef9355296e006432a83550e2655140a981bd07f215146108013005a0e0403b8763077e0e96027802b031a0aaca5343818d620e920bfc0710046180ca2b83db0bbe4d54a5b80190caa0d54389954502a606f40bf8381064f0efc143c04f0316529a016d0771c6e4234849802d207106f60278215036e1964ae4417f80e2054c02780230bbe4d54a5b86030032515c1aa87130caa0f6c3c981bd050e0194019827b2dbd03de07b9395206240d481b8f3724225f7207bce351c5e) (q (ReplayFast.packedGroup 6 0x54bc041855b284e491c2f580e30bbe1d741998761087e1b1c375851301ee01fc0548077018605dcb2440a980e20074a9785eb0026006407185df026e0ff41ef8077278a05d4b2d80c30ea901de06794e5240a1e0483a8ec71f3e01b48774065803a01c42b682250432020c2ad9427248e17ac009801901c6177c34e869900ee16d405487190e261d243278601297a0f4c1ed80650c4502a600e86990d3a004c00c80712a5e15b42ad8219284e491c2f580e30bbe4a4c31083d307be0f8c989860111f622dc363864f01ee019415c836b0902042405e93532c92112c042d4bb07ba0ac2032c04f04b2019415e84af090202f408440778106007434c869d00e215b411282190ab6509c92385eb0026006407185c70b1e021438c80770dbe193c054934701864e6a054c013003201c400e952f0ada020c2ad80cf0026006400e80712a5e089410c856d0106156c2f580e3284e1a742e3858f010a1c6403b87530bbe02a41ef8435032604945738b8f210102a60098019003a01c4a978225043215b4041855b0bd6038ca13869d0b8e163c04287190572120403b86c701ee491c34c86df0c9e02a409281098d9a117c22b84488153006415c8481003a01c410c80a881ef40c481a8e1f201a40dc2418451012d021610c804f0246529a03bc5df003a01c42b680830ab6089434e860107a601dca5e869900260064a978219284e491c2f580e3026e1d7c36282b90c9e12040428843031a02a4067c3dd1c2d02a61d0899b08910216061825e8107004c00c8071003a54bc2b682250432509c02792470bd6038c2ef80830b9217142c780cf01ee42240a58109239602141ae86b30e421c0c8d1964503ae17fc01480a90a9a13d457381ac810b472c363841d00260064038801d2a5e15b410c85c50b1e17242ef93f5026e47843d182b9010a494c183850b090a128c28991a3028638c4089c043261241fa084c013003201c400e952f044a08642b680830b92033c84480f70b8a163ca1385df0c020f5c084870b221a1c840898179028d044e042814b022637347198e170f9a37d2089d4bb29ca112c3c4884703d2044c5738aa12b0e41fa0a5d0311d6a387c8068483080a447a084c071003a15b42ef860107ae107411282190b8a163c00980192a5e4fd409b876f23c2221483e8e3d1daa5acc81e40f7834631a429b80f7049e5b7404286b30ed64bec8d1950302260ddc15040f7a0fa38f41be903c819f0074038856d044a0864a97823508861704a1d965f11da2952041c01d00e215b41128219284e013ca9785eb0026006407185df01ee020c4d4910d0c020f4c1eb938508ae075c0ce86910b6a13f4175818d024615e438484c5019d020e038801d044a15b404181038cce08649c286a323b20aac15484fd04b216d431040cf8366194a041c071003200742b685df0c020f4cc0693f5026e47843d180cf055201c400e856d0bbe18041eb801300320894a9780f70432013c9c287cb2d1e31a429b845700360c740a5808281ef15b411a804b0885033e15482b9083a0f5c183847f0d45033615d8259063d0226a8d864e8107385c8108eab201a409402187da80ff20b41829177057205dc1ef80c309024b1c3aa4077862e0bcc15c80ce80974e14894821703a5008e22e81551d1e3c2200ec0130032420c0388013003200742f580e300461bc403b85970eae0efc03f85df009602c4027874d0dd6020c4e48851041e47343448541031601a418d83af24360f7c08480cd1e1e10c407b408380e2013c00980190bbe007402585eb01c6008c03b874d0b2e1bcc3788683066201a48df8185083a224c1108103054501de00e817f04da004c00c85eb01c6008c00e86f30bbe01c403f804b02fe058c044804f0dd61bc436382a300ee04240da874b077e27244288b15030e15041d781bf172e020c5c2843109d6057451c41b5802600642f580e30046007437885df00e201fc02586f30d8e0a8c03b817f0112013c0b196530ec21c64ae483bf1392214458a854123a2186c2ff80630d5105fe0b185eb002600640718023003a1bac8b440cd8bbe06fc0da860526260f6c09b981d086a19240668aae82c705fc00e816304d905fe2f580130032038c0118071003a01fc2ef804b02c61bcc37886c7054601dc1df94a282c701c403f8089009e17ac009801901c6008c00e87490dd6152c35281d705560aa42a08556821341d481b84771c69040e24184ab05a6055c6fa40898bbe01c403f804b016101fe00c83bf002600642f580e3004617ec58a4077a0ee424c81c8e37211a121c021851502be4c2200ec071271a0072016c2e109c100762f580130032038c011802d0dfa007403880770a42005c01482070a4217ac009801901c6008c2fd83bf129d01de2f580130032038c011802d003a0fd437297810bbe01a41ef819109a6112c71894bb206500b600e85eb00260064071802300e20224058804f020601fc081841d009e177c468802d301e01dc01481d68207013c20e85df0ad215c42fd8f15020652dc38e8029236a0cec08481d08207177c2b485710bf20322044c5eb00260064071802300e20074058804f0112058c03fc20f05c201fc11a941324c20d8c081862080ff177c03f9313067623441c34163811201c400980190bd6038c011801d01620d040278597005a08d460282b31516) (ReplayFast.packedGroup 6 0x13c10c808b237604ac8ee90f080334e3400c83f5003a00ac08d8a8f00d30fd41f4829c805700ac022c013008a01a477796991ca901a68378e2d20ca2f6a032c0471c923b8c4e190488057006400e802b07ea004c3b797ad2e9a180439482a927be4c74393802d81fa0c62015c02b22c210f4058402b802600ac0584019a71a01c4016801d003100c672389c31dc100660c8818522de004cafe820300ca13ec03480a301fe011c00c803080e34e3403b802d003a004c03887292e9a1c8c15b82a90c6a1af42cf86a10162004c20f8065140e0fbc2fe807f1516021c428407f80fe0acc023812080e300b403880b1005a458421e407fa042011c1514077805a007405881b50026180c2b885690bd601fc394931d06de0aa40408299024a12cc0c9851300ee011c036837881032c0c0408047204101fe01681b500e31dbc032c0130682011c022d0c31dc63924b269048805b4e3400e8065016201c40118c050026096c033916f2bfa0114930802d057255841d9935f21e501160c8820300de068c6348501008a037405b822e808b06440224071803a019403f8c050162013c009916f2bfa15c40e181cb263631a429b8203031610c418481f300e101fe0588013003a01948b793550c0615a42b88067098657f40c28191180a4c6cab083b7010e461416d806907ce01c654e90da80d313ec03697690a320112032c01d016231a4009802b0a6e5b742ee80b707ce04a2015d161004645b48cd804f00ce075c2bd869f0d4e0edc31c87e680470f4c1f0401d846a56a4032801d0c7a1a14343802b07ea4c5cb4d84d728c6008c2db818f2b6900ae9c682350c0615140798047191a303c4e18c2e803b01949c682350c0615c4009801d07ea4c5cb4d97ad07da4dc44a583bf00460dec05881bd0055008e11a8603077e004caaf834b0ede0714011401d80ca4e3411a86030a8a02c4034837b031601c4ae48063003a01fa031c0b90c590076034837b046a4e3403280b100e25724009825b009e180c0db8063038a15c4bda837b002657f43018349061619149788191003901c6034837f271a0194058837b064d00760099787003a05245cd80470aa63b6412890b480d308d43018301046a4e3403280b10026180c2b8854500d20aa4350807100fe200c3b7407f80fe0d02038c1252cb101a611a938d00ca180c2a280130e5201a43b78071085e0d8403fc047066d01c60c6832e80d308d430185710d3d01969c6823526aa0194bfc84c300ce0f1a032c2350c0615c4ad4810107ea4c5cb4d83ed26e2178c26b844100ca0dfc1bd8189028a4e8418584f1069101961a584f100ce02c2011d6c921b5007622e80231d1e3d2a00cc10520e6145c83a401380ca0074038856d0bbe020c305932d0026588c2908387002e00a4bf94013803a01c4a9794a50bbe01c400e856d01060fd43028065265a18040f4806907c600642f5801301c61bdc372924700fe193c956860b01d654bc054804f010a112c0448387301e0ab4a84845709020f0a054c01d00e215b42ef808307ea0064300806509de0762041c01d0bbe02a420e806511a201c4a978013003217ac071856d00d21c5c38e80bd062e562c1c382ad05c20b6417181d301061b1c97d91cb0bfe540c2a68ae7032206148449253029614242428e3120e241fc28d81128107064404140bd8bbe1074a5b88d1248e15b40d6823508860c3c1eb817503a651c40ed8475018205ec284818f021502a600e80712a5e15b403280bd019e006400986c701ee177c066874d00d217ac071807f0dd6491c36f864f0152030c17d40cd817a019400e80712a5e15b406780190026177c0f48069044a086406680b7237e115c17d41e986c651520ecc3c12375071e36082f2837f0f7cb8241b5a2c20a9a0d9c68706b906b62b6863a82ff5f7c00e4177883215d20bac2d911ad058e2b483fe82bb58ac935413d87ea595209bc2c522350426340865e820759845bb40cf8bbe08d42ad86e726265e0403440bd80ca01c400e856d2a5e004c00c85df0886547c30083d307ae01a4ac5910d017a08642e2858f019a19dc02781b900c62e4205ec0650bbe01c400e856d0c020f4c0348013003217ac071952f08860f5c46894b7221a02f40ed8175019b02a442140bd80e2007400c856d00ca110c2ef860107a601a4ac5969e810b02144214083830a42240a1978680ff0afc066406580e200742b68225009e0864032807f0672148203fc013003201c400e82252a5e01942ef856d0432509c92385eb01c601fc2e2858f043a17ac07183f50c021bdc372864f255a16640278843019e52ec225808301130ae4154848126a61252041c04324da0fd430086f70bd6038c091813d2b460b3203fc071003a15b42ef83f50c0212ec0818705270d019600e8071044a08642ef808300ca107438b813704da0c6c20e8071003a15b4a1392470bd6004c00c80e30d324a343a986df22865d22032c013003201c400e82252a5e15b4041855b0432491c2f580e300ca171403f861b01121b1c07b873b0153033c83f80430fb241c2044c071003a08942b680830ab601fc88687130e32086403285c50b1e509c923952f0bd6004c00c80e30ec652f4289812300ee4f140ba965b0582117c176828d011101de9368077108501fe009801924da0074038856d044a086403285c50b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x20843ea887b108e442440e97c30c2e4e5c98791390d0214f41e7816f02da017c2768089240e161c4318865107201fa044c0892b0e02ac6af408981563552042c251080205048089543104202ac884930f1ad102061fc82392f5a2ca203ec23f2a85010620080230e5a17ac1a1801900260104055807d1d863a94691804904024cfc2a2887f10f23aca03ec0130156100428c8081010a10a4411882510121df42c094b500fa35c2042c0ab080235fc02c87ee8103100428c8d6500b22cb2020c0230e5a17ac1a180190026010403dc0131dd901062009001008201ec815807d8492050203dc4010a3210a44118809107a0e2c59080ab09ee34ec6d7963f25960d5c25b854502e10106200905d2a86208488480ab2dfa35fa011c0411c9a1cb42f583430032008c020801321a601ec19a8ea280f7100c396801304a201eca2688eb0f121f54bcc826718d61cfc37e825b167901eeb268fda80e34a64a7240418e5a17ac1a18019002614642008041052e004c39685eb068600640208e0d08021464214832d10450106200851900e201ec28c8e5300825ffa038ce111fbe550475240238e5a17ac1a180190026008c038807d080602040428dd51de2146c4754085ac9a395c041c10728510206707964d1d4501f68038e6321ca0b2477e407180fa008c39685eb0686006403884010a320a5a03fc04708e218bcac287ea80fb1cb42f583430032008c038838b00fa009c750407d8e5a17ac1a18019004601c403bc4010a320944214882910f601da038c4010a32004c800807100f723ac6ec40718026394c024832080471cb42f583430032004c01190650852208c3c180711c4e51347ed40718046004c39685eb068600640389065085220a443d801317ca01de2ec92bc80e338ac761905d05923f7a031c0132155012e2ec825525ae0116ab186168057146c40d40278bb20d5a00cd38d0032011200eca5515f20c5458040198162004c00c91c5005600740258027010e01fc00c802b0162007401380870026012c8e28070804f00ac00e804b0162013c09296cb018e006437b86fd0dca12b400991c5004e06440c28c050236280c9b895450c9e1194af7819f00ee46ecbed83af00fa58c406f806300f640fc83887671c7d01ee02387f480ef067c5018125018e013c2cf8067075e58c406f8063052238fc76b8065a156593481f406397322e9455e8bad146e2e8433080f11065009e015801d009602c402781252d96006437b86e507ea004c8e28081099a132c07280270742018c2b694272fb64dc42444063802647141df8063268217dc1f783a702c62a2c66f864e80c717ecb3e404b8162013c09296cb00321bdc372868526e2551432795ef01324e14025401d803200ac37e83f50162004c8e28063003a021c03d8071066206440c292612b66280c15c8b2503825dd4062844109a50076015806300321bdc37e83f50162013c00991c5003a15b48dd85c50776107c03285f700ee0ddc0418c05237e054c2d04083810226cc2674065873618142f085a0803b00ac03180190dfa02c40278013238a00741988191030a30148df95b330322c942fd8a8b0232019414887ff1c8901965498b5f062a2d3a00ec02b00c6004c00c91c5010206340098019238a00ac0318081099a00740c386fd04b602c403780650e4e04741bb8b7d15aa28cc5bd8b6d0b5603c406897ca8103093c04087410e722ef2040c24f17021cd45be40658056006437e85fb16321c9a031c0190dfa02c4366804b0432463a025c6850162013c00c801300c615b402581d70bee00a40cf80812685018e37b869e805702c400c801300560cc40c8818503160194449808500c6020c04391c500fd020e6028013010a013c041856d2fb61714232813f0b41020e6348c050026471404184652346190c2cd8a8b024e2a4a031c18b051e10bc031837b0c66039a042c5970db60212032c02b031606140c880190662068c8df80652396022493082b908c231a423e827e811346fc2778c690112050c549408980264714041c5fb164901960098019238a00ac0c8823506fe46fc05892a9239e2c92015c0b1009e004c00c91c501060494032802b010b199c38191290d3e4e1410b856d05ce540a032c2350dce019436b4083802600648e2802b0162013c00c80130cce020c2b68219009608d4bae85ff0d9a1c0c0eb86b700520fbc040c081083d020e1e6801881034764bed407f97262e5c0c88735170d01c65b38b930e6e2e5a032c28f2d9a52bc07396970616110415d9544805b42d428b90ba805731a429b824e8047146c28c9056803b2a7c1188a7880330064a8f8237002600740388064803b004c00c856d00560fd4300974d07d2547c11b8023088602c410c801d00ee2a3c1bb876f07ea18045bf8b810e622dcc0c69385005a119422b80f50d8100ae00c951f002608dc22180810056019403b88192bfa096c0c8818500fe00c41258b3d166a2cfc55a86d30e2101fe023810508522a4c5d5882300fe120a040c0192a3e08dc221801300e20204032c0651c7a3b54850964d2079020603b881904b60ddc040803104962cc2018d07b0062411a040c37704b6011c082842916622dfc4118be500ff1b4c3c194e51c6501de8108047201a385c80f964d1d5501c600c802baa3e08dc2b68023016200761dd8067150a) (ReplayFast.packedGroup 6 0xfcb28400fa07e001e0618eeb0186437c0038119017a00ec061813f0a6603b46658401028a054c007803d0b7e0124a3f81f90a8a112ca13946b286e135424e849b0ace53d4327400fa71240a4124810b001e353a0a9c0471902362a0a2c5331b46100401e85bf084e51fc10088210896442448a94f91f05046609f80b081db02c408c8dc101da43b208cc3f70a6604649c4902908020514213882310421f1c88480ed04925c64007947f0e86353a0a2cc811b7504662008119034236ec9038d62827f030c01d80bd080202acad28e50818700ec00380bd028a054c09f84010716030c692803d0ba60cf4213947f0926208c2258e9523f2483a061c401071614cc68c803d0185054e055814482973a7c9e38eec8293011c95b8fea828b04fc01d80bd080256946e841438146438209fc9af007504ae73295cd1bd904a63fb80a4824f011c90396731caa086c870411b80865e4a01dc03b2151044e10c97da81e71564adf93e2807742b476b8007007602f4079963b271240843d5810b87ee14cc24f891523ce1bb49cd80bb2d7903ce07980bc819b47ec434800b2ba100ee05e80cd0f81001e0039051000e00ec86440df800244e201dc0bd0076001c06f810b02263bac02985152a86208c4048da3007a2174b8f9529285e3ef40b281e1021a55aa089ceeb1b460a947ff410b817a3bac6d18e5119ca33841c740eb81d63d9206fc0ab017a00ec00380df1dd610042138823104220249948e511eca5ad4075c0b71f79037e00380bd0076037c7ff80eb28da046c72840eb909e435a06fc0470a2a10049028e38807742a4003c0eb209600ec05e80df01d6001caa1882323f2121c200976d27ba5eec4b082331d5100ee05e80df01d6001caa18823105247e43dc87c70faa042c0558d131d3200ec10081972f764604134948303523aa4363837105de09f41a2410b81be5db405e40eb81d60b4406f40ff8836579a075c0df017a03a6243838b080257e4aa140dfa07e428c76b80bd0716103c24385d304924b7c005957681070e2c041930e81530ec4a5880a8801b0c3436c8b23164e36345c14007817a001c00680e901be03ac2008047206a35cc28a96ba81d3003400380bd01be03a4075c0471c3d03a62008047206a14542439543240223ac90180ff10463cdc7e98035201a1e0c092828f2d2e025c0aa8f8e81bf003405e800701be0e2c0238e330a2a044a06fc4010086011c0859202801b001c05e80eb019a02f2003c0071c96001c06f80bd0a2a03a2003c0070162037c05e84011116010ca7292030f121e0428a87d510f644240068ee52196333c6698098801b51b43158ef2800f037c05e80071c4a550c410800d1b95001e05e80df000e412a06fc0df017904860239084823b1d8498f836f0325046e20085152a8623ac411832d20110466b9994bf1b75044e02385d32eb20d5c765410b8a2a41fa003c4010a2a121caa192031046001c9ee4107808e38c2082d5e30d8e0572006c4870ba655dc006967682030924a6e40ff82be552414140fd8a661bd44f840f7958e2bbc1308b0881e7031471f40eb9b9e38bc0308e412aee373a067c0cf1c81038e2a894e081bf033471f40dd80b255da067c62b1db1033676b80c5881e18aa061d47f067a112c94b40c1a1a6028c77340bda1a242944d78ee6817300041e440a9a30a5872051d15d03f2094444d85450b8e15f4b0f887710fa1e0c3cb91f68137156413740998b9a0944208889b22ba44e484b90ff272e561430a81e5276601741ad931081131f243ea85d301020924b169146810b096c57740838f2e5e8a040c5d323020924ae9921e8097092c1969254809300f499f404188062f6a016d5831c11008e011802d0e5a331400c8ff3002642ec0208e4301565bfc6ca4041804600b400990bb1db65934821402d804600b4020870d04961cb4009804920420ddc025832301362e02025cb3f2bfa2cc2024c72d00260202020c02d00461cb40098ccd208e00647fb80131dc2103c020902106ee02ac6cc80590402098a020c04900263b84207838b164202ac7ad88a91b3100b6011802d0e1a10340208077009501fe16e80da80ef092c022c5d9008a560a025c72d009630b400c8e9c8097012cb268e0a80970064b268c0c808300b4206870d00461cb42f58c871d6e00640258fd4805b008c3968013199a411c7708e470032010c2078ff7289a1e04884802d00824084a26878122121e243e48197049203bc11580a70f663eca020c40f0086004c12488ad26fa172c2f88fb2805b004c823944d0f0244243c487c9216a00b424394971eb6103c0cb824904564df405382ef0d723eca011c72d002617ac1a180190046010403b80ab010a409403f837701063a8c68e820104d248d4a25408384a2311c6b097992faa1f3a03fd0071dfa243c6db407780821cb42f583430032004c86980771de2020c751407780261cb42f583430032008c02090d30156512c41188210f8e442498795831ac10106011872d0bd60d0c00c85190802010403f80ab010a01dc04483770abe10a2044ce972dfe3442042c3f90dfa08e4590879f2b52180c2f184d7045206aa03fc0410e1a008c39685eb06860064009807f0102100428c8429104620a43e387d5010a0ddcaee4085ab063a5a03fc70d080214643968251008e020404284291052)) (q (ReplayFast.packedGroup 6 0x486c09182c102ba193c34e867305d901e620c852d004a12940bc92cf136e1434bd385cb0e16109c0958823105247e4404887b25364ca484b8e6c804b12b4573865b15110036256800d017a0e2ca7287890f021e1c3c1850f22a2208c0128f672056056c229832480cb011c80c80791c62057c88f404d82f25262006d2cf15ce49ba001c00321be009c0018047024a01348448e55001a1014777400da0aa01bc445812721b6044c8014003804e00340008003010e394429683832ca60484092819302fa2f140bd84191112432437a93a7251a1d7c225871500ca52ec8338fdd1d825c0c8364087824a14b41c1819302fa021c0448dcb1ba64adc37a8dc70ebe1c5403240898a5a0e0cb2981250326059405b817d178a05ec20c888900ce013420280890dea4e9c07e928d0ebe112c22d88670d4a1c54282808b055601941db8b1b042238a40718e06811314b4b298125032605f45e2817b083222240448e251cb209b453994da816f011c7198dcd1c3e4e9c2028800810f04942968383032605f40bd9653178a021c20c8889016e03ac0f193a681d73aec4458ef2816f14b41c18125032605f40b28405290a21ec05b86f5274e4a343af844b0e161c5484b806529762fe47ef40b78a5a594c092819302fa2f140bd8419111202da043c047010e3b2c75a899b274d021e092852d0706064c0be8165008e1014a42887b20fe047437a875f0e161c5484b8065029240ea001c4ad07f60004092852d001a0e0c0c9817d02f6594c5e2804d004e000c0838067083202243b1876104da072437186ef0a0a10c41db8289067e0b044af859508f5000e2568001024a14b40068383032605f4b298bc5009a000c033841901121d8c3b0826d0dde141421883b3076e0cfc043958901ed000e0138125000214b400683830326059402389251f420554505800300123b242029320801b003472a800d205a009c0008925029e1e0c41194c91ddd01b6363806c816f412c00ec88b218d0036000800d0a5a049406384dd00de090458e811514450036000800d124a090452a97171c31003600684ad07f6009c000801d02ae49ba042d6991dd500762568925024a013406381030226007463280eb0db202146f997611f3502161a88fba803b24940818419095a031c12081c701d612b436c801d12be2c9c14a85030e0d00360008925004e003470c97571f1100361218027008e0004006815714a900361218925024a013426e80b7083200341dd97db28da55840fc85b3010a38043288f8313de3a42042c243010a2c8c2ac8f80801b00347de4103808e3e82006c4ad0206003205bce871bea3e9404bc4050c55009e05580271c7d022620c804d024a064c0bd88890a96039c3358430804f054c0134031802600c2013ce3f215a009c76b40658706249414797e0804f009c032406d88961352013d0a9023200040138383251a1bd485140279dae40840008119004e4b3c03680890f12495c7c8408981124082036d46d00021c5c20e852d29ca1e243ea850f214e04a48aa86c70b963452013c06d07064a3437a802680db4b3c810806d012e3b64744880502ca047473987710f121e043e491070271025e81080b7012d01b681092cf0ee601b408ec04d06b102de3c091070f121f2496780b720e63e7c402816502710466000811928da04741c1928d0d8e42a4094d0a7207e153ca05411da1523b5c81084ad00024b3c03684dd012e1e243c087870faa1fe488491510652092465c8fab092e147c90e82672b0a21341e583730251046696781191dbe41e47d88155264d046676b8afb20e1033e124924c816f1c5c296840b0232025c0b28781034a221a013d0b320e63b6420580ce800302ac0004019808e41fa000c0010032001c05b80270bd60d0c60b8bb11ca9009e00c8e230032393400c8007016e004c1c58e4b004e394a000c0191c46006405b800700265b542f58343027e04741fa85330de258ac0988e631cbe37541e487fd0002383ca3f8069237904c637883f50a66479c09841458de214cc26a8395284104c66e88e531bf20944098944a823b00647268007003202dc009811c827f04fc733411dadaa39546e88e4b1ca609441e49809000237e4a3f811d0cb502de71f801982de001c00980b702e2063c00380130312001c20091170716168c02385eb0686004c0cb80191dde438467a900304a2513447589ef0f121e040ff81fb0faa21ec8848267272e0d3c26f84e502da05120cbc5eb068614cc1cf417182de001c05b801302e2063e75c80df20a505c600381711dce4354202949082e3001c20085eb0686004c0b8949121b6476c00c900282e317ac1a18cef21c205c43788069264502de0038013016e062677380df21a502de0b78007031202dc0c7804d024a1004023904b2066145408988eb1fad02de05b818f88023cecbee904a816f004c75c904b209e414c128922330123f5c05b8f92831359ec0b7411d824a0134a0196970a9604720b8ceed21b21ff4800411d830a061c08e416f82a6001a06fc2510822176419688ad0f1e037a0b1c1652805054e76b801300c905163f587e50c3221942ea413f983e39246ed80190ffa384a08cd3fd012d042e1259136801f581ca724007800e41440078007135e3ae2076c7d510f6442404c40c38c563ae2042cbe5010902f675c8f3b0077) (q (ReplayFast.packedGroup 6 0x2062018049071624940408be317ce346c6b683931a91020620184271046351c201838b0b49010602080258092009203dc5d9010901060248041071233f2027c3f5011a106424c83ef0bc2091c2939323122248bc0274049809201ec2108013271a17a203dc07b08420202024c03d0bd60e2c201944b009251fc41188290faa21ec3e395830cc21764051843b07a1028e3e3824b23da56bc13285a7014502de6f384531c9501ee01e96510132108403d40a38146175c1e886170c2a1abc29c87e8814719fc34086188137432c99c8f66813300f4b1b4097893e0d9a045c41d08e616348f44089912a1d8a043c41d08323b4a031c3f724ea5c8c2938499011a1074917856100c610e2042c493290d02060098e5280e30e2c8e485cd11723a8a033c05112e101966f389251bf1018e1fb808d0962179420d97230a4e49d4264856108e60b5a027c473099100b62ec802c809b1004773404b82f256ca01dc52d009900c612295c6805f011c6c1402d84aa4af2013c4210026368a012c42100263692011c72d000d000e001940680334decc0a80e4801f57dc8c2884a80071e2407687808003003c03380030026000401184190986006401380ab04b600948298eb901be388a012d52b004a3bb46e8802b1d59009620c84990a4e54ac1fa85eb06861cb4012825112f2091c1f785e1122211cc23340259ca6009481540278156000400c80030026009c12d802d005e372c712836d285100be6e88e4b04a2146ca148b35104206440c3818d22122cc455a8a25227203c402f953d182a3044017402d8002000c0098019004e00b406f8ebb065a208ca14402d8032000c0098001005a096c013964d0496012c5778377046a3ab2016c027005a392ca1488230f8e0ba2016c40301be3b9428d88eb1d3d009e7768e532d32414a00cc0ab003238fc06f8ed68033018c001400f8006004c0008023001e0064055952b008e009c6e68ed31d5600ae1bb804a804f02ac01380df020d009e02380ab2a5638ec80f903b004b0ddc1248070803300040018023001e54ac81083770156004c00c8dcf00963b8200cc0010006008c007952b20420ddc055803104a2009400c9030804b43fcaff8794803301c4717400f8002003c0018013008e02ac00c80251d6a37347658ed30086146c201802b168e480475581551ce2183c74340258006004c000800f008e02ac00c8e31080a037c023903b211e010c28d802b168e480480f81551e9e183c7d34019801e011c0008003002600946e68e9b1d963b4c28d8018804b003c02380010006004c20280251c6638eca2188230f8e00b2012c04701be3fac164908e801f3b5c00180ab002600940078e211c8238bc7238de521fe52543c74025800602ac0008023002624940128e411c5e391c6fb90ff091a0d32012c003001f02ac06f8030801b0a0492783cf1da2108a001c0ab0006414400180850019000e001800f1c45006620188ea801f000c75c80970019000e0018dd1135e0032001c03b001a00043968043004e600c032802500ce0eeca3680c10832000c0278219022606340c0818b0032003c925854506d245142e493850689000ea7287890a1e052c02197ff0146022c289800320010196032800c807700ec711800d016e00ee00680010102046c01d8eac810326bc6e8403ba9ca1e2428795bc804f010cbce401d82b61b3c968865d0f0e0f3cb37400d815642a476b8e3f001a000439680810d8e1b3c013801d20823ce4a0387890faa1f24124862b23de099c20782ef06e21cfc82183450a4e4e14b6e401d8d920c34396806f29ca1e243c0850f0faa1f2488482490ba62becad8911d278655cc8f7822d04ce56142a2801d03f2077c106800b032a1cf402781d70f7e02849c287ed05f22a7a00ec78122121e2443d87d50039009e04086c7001a40fca7287890faa1f2412491ef04ce0bbc1b8834719e20d1200ecc6f18e63fd404c8ff6801b38fc00090210da20202001c559001d00060558003000239540098eef01be4382000c001004e000c009800d003a388cbd38e532896208c404803b298a51fc05c8dc48077112c51696d6803b249471197a71ca6512c4118809028a0e2c6fc85a51c95003600180270026007400694c920a60944a75401d80865a64b1b8eec801b01047764003804e02240018027001a011c0ea8e55010e3d1401d8ec4801b0004013800d000600747118e4b0932041c20c88491ba2101408380670832130c6088de71826573472783bb150a51b41da84791ca61644109809b02465b64bed401d804e0004006801d016f3ae420280c2803b222ca7287890a1e006424c801d0832212404b841900ce14b46198ee907762a14a3683b508f23bb42c88104803b011c92295a48033007400c83bb28da3b94045c0a321950036013800d01134144042c0851ca10036013800d1caa011c0ea9055010f011c037888b00ca59cc1dd81431ddd00360018027001a021c7118dd1040a379a043c383000214b401380bd004a1064a7287890f021f5443d910900ca0eec542946d2ac211e423985910b1601e41358bc1186602646754079aca65b8a032c88b012e3ba2012c047012e3b22006c0010a5a12b4001845f004e0fec03280670832130c0068e23004a01e448f84a502f226dca8e948d0776212428686bb08f2558410985910b16) (ReplayFast.packedGroup 6 0xfc404b82ff026905f61dc848b0b1a4e3c89285c282f70fc4258405187e201420bbd3d907b205820b8d30527b105be01e828f2bbe1194225810d258105b620b858d07720ec430f94b12649058620b858d0aca25a20aec08f093e0fba017c02f0c3d055e00981538de214bc5d9414f8cde052e29f85768293004c20b85df0c3e0fcc300875f0eb616c4172881e828b0ee434a41438e420f6420b8433086a5daa04bc3f1082e025a0a0c40f09265dbc9f9413f87e21eec891928082730fc4be486e9250104d624f808f227650e2022c0450f1d00c620a80308263104412a85632c9504b69a38ae4825714c41f884368253004c0114057a2ca015a093c3e9037d013e02781ac807300e49494123857205da090c04f28ad0476027938a823717d40094119af82004a08ac7dd0025042e027854c81eb15fc3c740e78822042a033c10d11b5015e8cd894b01cd013e1f980128073105c0094007800e00e4056804c8073392c003c071007202b403d8081000e4e3402740078102015c9878251009e1e549c487d502265e64003405787ee5c8c93a8671009e014c9c494ef0226015c165804b02f210648869249141d015e987878f0f8e5884083404f954e021201ccdd100ae01240388d030072013c987879510f6304c60b8e4d176200b472a404f882214c407a930f0f22205c033804f290239440908e2280cf14c41f88413077210da027c3f100cd00e602b8049007214c41f8860d093210548d0927508b2045499194530772013c92982b902f60974abe404f809e142208ac04907e210540388d030a62045408d8066822b012402b83f10a620ee4a1940679c72019c70f40f587e20464713403980e237442988d03023a3934987879510f600e47188413077258f4a298e552cd6394201ccd03023a4c3c3c888171bce00e4bcf81f9022a388c1288e4d0822136ca40857d024239442b6860b0b8a386436694ab08ae03d46fc4121a61e1e5443d808309ce425a08ec53107e21054711811b1c620ee4a2980671ca1046e9878791102e1e3c3e384990822046ca408e5108d254aca468e192c4237e208dc5cd04a2018487f81350f221c2c40b94ff0a0d04660338e60822b2a9c706400d801a25da089c00d2041041e0068faa820b00346604103801a32f207fc00d196d03de0068cba81db003428f40eb801a42a2074c00d216d039600690bc81c7003485240cd801a40fa061c00d1ea5030600690aa817b003485640b9801a32d2055c00d1971028e0068f7e813300347da408d801a429a043c00d20e102160068fee810300346c8407d801a3fca03dc00d1dad01c6057800080af015c056805700e2393a033c03d261e1e3c4048067010501c66e880af1c46340c036c20b007a5e7a033c4852799015e30680490156096c12583c71665014620c849907dd013e2de8506809b00348514049801a38fa023c3f723cd010611981d0801b00342108000804f0924066911c801b00344d78026801b003475c4031894a0fba013c027001a35da012c20b004900be1d48506804f0034013802f271a4142017c00d20a21084009800d20a6100c0068bdb1c45009e0069051001a108400990532dfe3f5a012c0392f3d003601289af005e0034013402f801a00bc6d240259a320036abd800c804300848c2925101fe0f1a006c0471d9200bc02084211dda106c027802f004a108402092b7001a0124776841b009a008c2c68ee70802109c411882923f21f544238e9f1dde4e2428c81610da20ddc2f782670e8a172c018404d9ba200f402695a28093003402080490a4e12641fb95ed2e4501266e88041001a149c01e95a3246601b4a5d400d801a3b9402080e91dcd0036772802f007a10840208eed0092011c04392b71d3e3b24027800d1cea114c994956728fe203c28d83cb0a1e3bbc94d87172bd25f4a027c03d1dd20f1c4bf854f0416015caf585ac801b0094020803d124a3a2c02480471d924adc74f802f1dda023400682332ae2576c40488232c1a4c14777400d808e3b242c681610db2055c00685130a363bbc38b92ff244206141814049808200f46e88ee52476568c3c192332976208c25c842a80830094775402f805e26bc02040458f8e47ba017c02f1a3101060128da3005f00bc012803d080651fc225944b104647e46238eeb00820124242804480930fdc26c86c72bc501161c595ba808301046238ee5007a100ca3f844b289620943be88231012208462384531cea023402880670176249494480572dca00cc9b18071051e12140ce8708808300f4201947f188e0104772838b07aa114c7344041a56e00f4201947f0896512c412877d10461f1c8fc8c47071601047508e8d2b725884757404187aa579474095b91d0500be0178d032c9a3462017cc4701323742012c025009200ba012c025008201f40229389009204b46ae4045808201f49c6840300920e2c027807b093e4c8c042804501023442042c0a3300e359a040c24b08060e2c0a080451a4901ee1258081092601ecb088d548103343469f80458496584402284e9044d013e020807d271a108400985eb0686013c024902517d634746b0825123b636cc5d88db92f321f3c3e392d680fb01246ce808100fa01246cf40818092367404080411642012404240a386da343a040c04901023674042c403084e208c40493291a61)))) (q (q (ReplayFast.packedGroup 6 0x177c009841707e63edc04783ef009641fc0b690c704164c3495380d1212901ae0118063007a0164006801307e6105c2ef815d1d1e51ec3c487810f0a1fe488481af0efa14c40c99095272a4444039854501a61804363806b0146082c867406b9d1e44149ae8f8904c20caa025c013082e177c0d7804b0f02201c365947a80c7008c0068013082e177c03180290026105c2ef8e4d1c9602dc24380a51c621c940b08e4e80c70fcc0ae8193015a3864726813b1bf1012e00984170bbe03a2011c00d0026008c0578d3080470034009804b021602bc0118e8f26723674009947b0f0202bc085952b1a8e014e0c88d6a80970034025805300c64ce46ce4063801a02bc009405380260fcc20b85df02ba02bc747947b0f02441c6a393691b3d012e0068023802602b40098021815e340a006c00d20a20084006814b004648ec3c487d50096413c1059572809703342958afb02ee40ca011c00d043e0332010c00d209a103c010862b1c45008605680cc801b00347b2802300960084006814b007a016429590d700a6394499c90c909320fc410596432e6d014e0568020809700347b28023004200340a580ad1ca2434488290d71f7a4ce486483f10a6250e422587248083082c3929095089650e47474023801a3d94010800d015a008c02093392191010620b812b0772270c8424023801a3942010c0eb001b052c010800d00460104295803d015a379c04a8781009605dc7a4404b883a04d2020d7bf1ec5008e061800d8042052c0068023111600f402c80950f121e143de877d0132068c5f780950f0244243c487c919b2337412491ef27aa0284177804b1d1e01fc7dd4023801a052c01197bf015a393a011c00d02965efc046400d801a4ce4011800d0042052c0bf8afb20fe126429183f109ae18ac363923e8047052c006809100de02c2006c021083a052c01e806f001a02b429585731826010422f8e4b016e008c718858d12d20ee409193d902e20ec403583d902863954239861f0d9e1c745ce81890dfe19bc0be4041815a14ac20e849907e201f4a478807072e112c8d0400d8042052c01e838b00b20124031804d001a244c1cb8085101e201c406881100a61f243ce877f296607e4079810701660544451876501b6044c0ca827d008103ce39582ef23dd018e07f972300c6112c079808481af174c0c7914680474ca4403881329fa11a420580590716174ca4d40218042035c7b0402180464ce406b80212189008e06b8023015a3932074c1af04e1035e06280d681cb5efc86340d78296008401180dd0c9502960c680f88047038c010814b00b2008cabb8059020a040c0748047881e0e2c0a092e122260b540138491091e0ddc1ba85550a8e1fc2010c04702960084bdf8afb0a62031405190ce80ff02543c487d503ce059c0b480b30f0a1e6c3c091070f92092431596a901ae066cac2826705ee04dc03f876881470fc49ec9080813300f4b3097331ffa06c43b640478042031407140218042011c0568de6808f052c0108047015a5efc0378e4f00fb105c71883b92ff9011e010814b015a3934972840b2f7e028c72783f1082e01646098c171c1a37e4298924702ba50e4264854925c100860a580c3008e038c207805900de021c010807d020e124c889407da2f250b40b282ef27f1011e02c840b25ca0124023807d00464e2405280e4808f4b94205838b00b2028c04c80470a66021405e9389014b150c089409980460262051c40b007a02cca7c816b05861e3cb5c942a8133028c9c480990225011e205803d0716016448a804708961b1c1cb880f100e143c884881303ee0294a9294fd049a11ac2f781090be5052e0388d7700e205d40a589c31b0505d60a5814902ea35dc6d194e50f12143c0628d9f03034f0c6d0817f8a5605da0bac0af0291053ea7287890a1e18ac9e1840f219d052e0a480af015a340a0a4c00101010486295943281c314d4a29409f893e02ecac09382805f14c437e823525ba1354b34946308c500a605680128037004c20b852b07e650cc2ef83eb005e007c22c801b0f6209d40ba81b3013e14149d4401baa56004c20b852b07e650cc2ef83eb005e1f8438b8029002e062c0c080e113d64ae481683a915e2188c34885fb047607ac0eb400f80260fcc2ef841707de52dc02a9711001e09e40dc914d003503f637286f70dfa1bc408a8013015e0f1420b85df296e0fcc2fd80fd07de5b1c0ce801708b2088caa240fd8936049c29f814f0c9e0154111406980260fcc2ef8601022a02bc1e284d52cd2116c1f580fd024e01a40a540fd802659a424e83eb07e6177c3008121082e03f411d80550ad206ec007403380260fcca19817f0e2e00cc0a4411b8026105c1f985df0b6a16ec01c91a710621802019c6eb0026105c2ef87490d4a046cc069700801f52dc1f7800f0d220eac01984d10721067600984170bbe08ec08c814f0aee1a44324825680d3048400983f30bbe18040e68417296e0fbc0348127075613420cbd38518a5064e29883f308da1bf4b348601093656520c8c2492c71018e9c48062831f497c8c04099881e05042a180988283174c124814082674564884824923de04cca67418d88160e343f285cb035d0626923869a815305dc00ac969002a16341dc8417031a02a20c3c03d00b24cec03a4135a91e0fa40d740978a62) (ReplayFast.packedGroup 6 0x121c9b28095002244b2006c00f001a03340568e230032013482780af241a35da007c019001a00a400980ad001e2494295801507e600e4019801b0046010c01a806b00c601647dd90c7269605547fe9095272a07e42a2816f0322409a01ac0230086003400c8029002602b4007801507e600e4057852b0066006c4928da11a8e36743188c0926ee4e543c08d5d0a8a046411a80528047003400c8029002602b40078015007202bc0638d0300ca393c02c803d041652cc3bd87790f8e442432b81a70a8a383408c82351c32033cb7e401ba34249d400d8520802b00640148013001a02bc0568e511b460134011400f803200a4009800d015e013c0078015006a011c021805700c6367c6a3882f1b39015e6d090cf1f7622348634047806a010c02b804700c7082ca59877b00c31e0ca72404780ae003400c80290026013c01a83f3015e2f7c02393771ab9015e00680190052004c0278015006a0fcc0578da119b6011cbfd8ffc806b003400c80290026013c00a80af015a340c7268e4f006a01846fc4035801a00a400980ad0032013c00a8e4f015e340c60983f3006a011e047811d094e12a405d841b0bbe52dc02a97112a8a4d1c30086730ee9005600a97f6801f006420d804f0bbe00a4009800d015e02b42988063008e04ac0338157027a015c03486e50dee03f408c94bb08962394007823a80cf340c7268df91c9e0186105803d0f41013e00c80290026003405780ad1ca2368c05480238046435a01cc3f30b1a00e2023c3b92c82051201cd4a90071004e00980ea80530064027800d015e00a40268079124a011c2958043012a1e0488487890f92143c0c085d304924f0cbc88133032201640508cdb19be3ff4813816500fa01bc973806100ce526203ec3f1234204e422585e50b265e94af74079801a0064014804f009a053a037c0e51b39018686d97bf1b4d013e0148001012202c2014c019001a00a405680af1a065efc727804d82fe02a2014c01900020204bdf808d0b1a0164006804901fe03dc0148925096a041c026804f017a14b497f871725b6022c0c2869904d9013e24682490ba6016405586cf0f4a4b9c98080d7022621a44378873010a0a3c8849159026645443eb82331182533c52684c72b0a06640cd81670cca11349c84029817202ac01480e2808f351cbdf8fba806b069c7064019806a011c00c9033015e1bec6bb4019806a0064023804300f2018403790851f42360c1f98095049215ac45780ef1fca103c80c9081009e0f140904079806a010c1c58019008e0034030806f195a32ac7d08d8329ca174c12481412f7e1e243c0856b01de4204841850f22123f9480c852b299e047c9238165027241fc9739089110e09cc1c192ff094207d403c406f938600d2030c0af008d00d602380ad1c4600d472885df1c62105c30693190f1e1e44404877d102e018472584db0afa1a440ee80af1a0600f4487928b2e5501860068047015a38c498c8791102e1df401a8e510bbe304c60b8e23082e04ac0578d03078a229426d803d121e52cc5d8857d1c1a07e4348862300aa15b40f781970c3900d602380ad003237e401a8e4b091a38c4030840b222500d6023800d015a388c7188061071600646fc8c13182e4c642e993f72dea1e3c9f982f11c1a47e47268e1902724f0c9238e4e8033003403e8019124a42042079033008602541248781115e44246c18163014d0066006804700de018c03e80bb011e105c03f90510bbe0fcc1f786e1006a00dc00c81251aed01fe4e1807c80c714c41f896e900c6027c673407d801a011c056806f1ca2177c20b808f07e60fbc25384a9124a011c05685df1c62304c60b841726321e4440b84db0afa1a44311812703d602bc07083c523ae046c2e2406f801a2494037807d018a420203ec40b0c5601be0068047015a305c60980631c9638c403089252aee3932031c417012d012e0fe8108808f003406380cd015602e4043840b008e012400094e50dba0202023c00d008e2494083808700c2102c00980eb01fe12d405f804c808f038c0438061002603ac06680b9015600a609480470179008e1058186802f0e2c96a400d801a004c20b83f3002e008c025810b1e763e4c0148e8f0242018c82592d1091a42543c0820b031a413c1dc903280c754ac80792b503221e02025c023002e00342ef8013082e0fcc79d904d081e00a48828f9302ba412c42f92d08053005c00680291c45008e00b800d002602bc6bb4017801a004c20b85df00460164025810b002e018c048852b00d606bc7a497f71ec6082c986909508961eec4764063802e018a035c7812475005e006804b0216008c02c838b0026105c2ef806b01223a3ca3d87810f0a06bc3be852b267242549ca911103f215149818195002e41fc10597f7218d005e08c80130bbe05eca958017013a46e2035c00d0096042c011801307e6105c05681211bf201ac72580b7091a1c940528e4f077238c2035c00d0216004c0568df90bbe588c0bd952b22e60a7a025c023007a0164006801307e6105c2ef804b00d63d840378f5f03063c3404783ef00fa3d240b68f630416035203ec5df0026105ca50406f809600342ef8013082e0fcc011806b1ec2103c02c815d1e1a05ac588406b8096018e00680291bcd012e011800d00c601ac02593392189012e882933900b2)) (q (ReplayFast.packedGroup 6 0x14200ec0650033017499c804880030174024800d003200e44928001004e011c0328453003a001a013d2cf00890006021801700ca18342e6953f004e02bc000815b242a1b1c0208017082a14aca46892500760e0c0444001802e1054295948d124a04bc26e800100760e0c44a96e10ec5009e00b852b094a10540bc806b0a19006602b80690072005c00c80ad0092003491d878510161df43c08813220e1e24287803700ca05542469157006a009c028805b0732580c1cb8cd5255e113405a82090e1d009e0138023002e02b402480650772013402293c72a7e59d402780410062001a00cc00d00ca123426e8069008e02cc02e804924761eb444e878506a61e6c01c8453292e006400e80530f6e03b2035c369028d01a600b80af0059019600b806500cf02b40244065802e02bc016803924761e1440580170006549c22587ba80c70174024405381e2014a02fd279243d00f601e959d07464abc945839707320794b94405d815a005a02cc4172ff9000600083ac80af00047454053800205ca028c0011d91013e0008e9e809300046e84047800239d2022c0011dd901060008eac8073000475c403580023ba2016c0011a3100a60008c34804f000461b4023800230ca010c0011861005e000807a802b0004773400d80023baa003c0011ddd000e7728001801a000400180070045003605680010006001c0068e52800300540568000802b0004013852b082a000c7118017001a394c72885cd0042340c0418015090a1234385867d1bf1009e0018e4d002e00347298e511c46121c01080831a0500860578000802f003400b800107e6000c72680211c9e009c1dc8120804f000c00b8e4d0042393c711802704b617640018e31071a0004128841116660ef4681930f0f1e2024a04932900c9008600180271c46000c000806d0041005e0008003015e340c7118027261e1e5c00b40278006394a000c00100060122000c023004e104401a802d005200b400080e301ba020201ac035004e008c00080eb020e0204590930f01ea044a01ac001004610440838081091a01648894027804e00b60758001005a0164040402d804644e43c787c7271a4b5c0424027804e044c00080232bca21a4884930f0101009e01380eb271a000401184110186020404280cd00b20e2c3cc40278046104401680ab017255b407393c900ee009c08082272766017c02e835b03fe4c42016c085001a096c0118251095a08cc061845f019a114c576402984921294a1893b702ca0bbc02280a680371a4c8cb8116802b0164baa400381be003401c8da5006a00a401c801b0046000c6758f6719de094c00a90cb07e2126402891a12cd217b4363802d247e437200ac0390036000c7b389251f7e0554011852b0052005486e97f7108a4362018c11f082a0e0c09083d71092076c12d868a802b00e400d80031ece24947df803718121e143be8781220e1e242878783091a0554676805919d213740189095272a01cc48983cb03f208242a280b5022e4004973816f0f4e40ac42980ed002900a667480230072006c0018f6719da421c49296571f7e00a4865403f807e4dc432786e70c0100fe14981ce8073037c0578022806b00348294031806e0164001877b0f1e4eaa00dc0df0035005e20885d9002d006e00d800d21a6103c016c249115d00a601b8c090f0a1df43c091090006102c66a9119255d0096047812c803300fc0ad9330801f173c2e894408007000c00c8059007e442a001c0230032016401f8025001a000c88590ca8007056c00785eb004a031c22f800308a62a22007c025006a006402c800f0052432400690cb00624314987879510f600e483f841301c200b486640399386412a016c02d219500c61f9808f0a5610542528179006225f4286403580324b443c09109006a00e40078120807300649688781221200e400696ae80730064968878122122f7201ac3f3001a544a014c0351d1e009400c8059007e0034001838b28f614943c487810f0a1e1c3ea9109220e1e6c8a8930f21ba00a467690cb1f7e137422980b323e2586400e80d90eca05a40b380ed0222079c9554003801a41440019052806b006402c80350f02442401c800d227200a201cc00f0a561054a2940359d1e0094968947b20950096012853107e2006401f80c7001a00d48f394390ce202543c0910900720594b5e9178807349a4464841121a500d600680250032016401f910b00510096012801900b200fc0638035001a442c7df4035882a14c409f948c804b00fc0a680930f020064884812f261e14c41f8800f293e00648818028801f003c012800d20a204c48294029a1a644147df400f804a006401a83f10a62003c0208018801f003c01480390772437457d90868073003c86c4035a672003c86580298822094401440258bd6006402c80c7004a0034829809b26964004017902b02b2500484a9111272a1e0410581fd08aa204c86c93450772136c8434029807e48b44a3878f0f062024b5b947a804b00941dc8025003259348198aa7264e507c7eb92d102b215b4825860b201d009600c964d004a413a00cc149015e00646bb4023801a0302001cc93191e000a00dc00d1b490066b26800f018202bc6d2401582be5ee2009c78b081100161058013000a1f12009c24b041609943e287d1001647f2008c037081a) (q (ReplayFast.packedGroup 5 0x11401c8017001a0014000805d0092000c0a980070036013c2b6860b00560102002c017015e00d4000805d00924a840164001800200d4028800d000a177c00b816d12d2007c08e4005800a005c0578012800b0004028800d002e14c4bfb8034800300e4006800f0bbe005c02e8049000201c40168153027a001c8ad804080030014022803900ba01240009377009d0006001800d0bbe005c1f98417000252dc02e80490046014400a9711015e00b40048571003a0094013400980320034b88802300ba01240218017082e177ca5b83f3023208d410594e500821e043c28841220e1df400380750dd60024012942300ad007602e89750091006600685df00ba012400b83f30c0215149b9400f808a0016038800500590036038802d001e003401c805d00920e2c001800b24761e243c087c90032011400085cd002a589c02b92912b59006601c802d001a003c02e804924761e144059157006a1df400b80030016105c02c83b92976244c028844b009e335402a810d2b82482c0208241038e015c1788b00801f005c03380710072010c0008015004200340058017005a004491d87810f0a204c4059157006a01340288397080e0e649a7952512821134025400b8016011c00c80388017000c01c800b00c600340078071000200b40228015002e14c41f880430b9a48ec3c0838b081a1f94242801c801f002c031800d0002011c01780170b4618341f88531015e4f64016923b26e652ec3c085550896113c409943900420144014801500ae101c9a795252c6607f4007402f80e200b491d87851016455c01a400b80e200b4023805d0092445c02185eb0716002c02d933d24764a849a792a729764dcc3c4878103fa082408780cb089e11543e488130eca14ec2ae885522fe4b2434093450fc61ddc17a946e801701740248071005a005c023853107e248ec3c487850f921df440580512fee00d4105930b297648ac027844b001600bca1c804101f6015a00ec5cd00bd004e0018011805a017402480450022004a00dd33d0071004e00a800180720074000801b008d000600080130216015a00dc01b00ca000402e804900e2004c00b852b022a00b410585a300660f149bb857307e60554888947d272a112c3c087850046013c2a293b1220e1df4b88922b007e0024a1180408037000400b852b0026042c038801d00ba012403284dd005a006c013c15500ad006e02e80490bd651ec88887810f0a015c01a910710261df4405848d2fee014402d933d255e335401e8209016a006a009c071005a011400e800100ba012402180170a5601940028047124a0174024803500ae5fdc04a848d0026) (ReplayFast.packedGroup 2 0x2e02bc0168017001a001400585a30002017402483f30bd6000c30685df0072008c00d804f000e15b4923877b102a335495794bb26e604340fc81fd089619849a295032a4a0a5404e840701920052003c05d00c20122001c02d0022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35455 : (runProg 6 (evenMask 217) (s35455,get4 s35455 0) p35455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3931 := (m.poolC true [31] [4, 32] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [4] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 42] [4] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 28] [4] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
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
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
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
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [43] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 45] [58] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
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
  have Z6649 := (m.poolC false [43, 63] [24] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [58] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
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
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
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
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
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
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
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
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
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
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h24 h36 h38 h44 h56 h71 h72 h78 h80 h85 h98 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s35455 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3618,(R (R Z7550 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u24 Z1001 24),Z4704,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1960 37),Z6046,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2800 u120 120),Z6929,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z181,Z3833,(R (R Z7777 u44 44) u108 108),Z181⟩,⟨Z1329,(R (R Z5148 u36 36) u78 78),Z1329,Z1329⟩,⟨(R Z2221 u108 108),Z6498,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7054 u71 71),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R (R Z4176 u56 56) u78 78) u120 120),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1489,(R (R (R Z5450 u22 22) u56 56) u120 120),Z1489,Z1489⟩,⟨Z2420,(R Z6721 u98 98),Z2420,Z2420⟩,⟨Z3206,(R Z7167 u71 71),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z808 72) 80),Z4424,(R u80 (R u72 Z808 72) 80),(R u80 (R u72 Z808 72) 80)⟩,⟨Z1645,(R (R Z5749 u56 56) u120 120),Z1645,Z1645⟩,⟨Z2606,(R Z6847 u98 98),Z2606,Z2606⟩,⟨Z3372,(R (R Z7313 u44 44) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3689,(R (R Z7705 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z4917 u56 56) u78 78) u120 120),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2011,(R Z6102 u71 71),Z2011,Z2011⟩,⟨(R Z2854 u120 120),(R Z6993 u98 98),(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3874,Z7796,(R (R Z321 u5 5) u8 8)⟩,⟨(R u27 Z1365 27),(R (R (R Z5188 u56 56) u78 78) u120 120),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u101 Z2313 101),(R Z6562 u98 98),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,(R Z7089 u71 71),Z3100,Z3100⟩⟩,⟨⟨Z593,Z4228,Z593,Z593⟩,⟨Z1519,(R Z5493 u22 22),Z1519,Z1519⟩,⟨(R (R Z2461 u16 16) u44 44),(R Z6745 u71 71),(R (R Z2461 u16 16) u44 44),(R (R Z2461 u16 16) u44 44)⟩,⟨Z3257,(R (R Z7208 u44 44) u108 108),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z872 65),(R (R Z4500 u56 56) u120 120),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R Z1788 u36 36),(R (R Z5819 u56 56) u120 120),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2646,(R (R Z6865 u44 44) u108 108),Z2646,Z2646⟩,⟨Z3433,(R (R Z7363 u44 44) u108 108),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3749,(R Z7742 u98 98),(R u1 Z41 1)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5075 u78 78),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u121 Z2100 121),Z6192,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2938 121),Z7010,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4066,Z7816,(R u65 Z447 65)⟩,⟨(R u91 Z1393 91),Z5296,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2350 u38 38),Z6607,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3149 121),(R (R Z7134 u71 71) u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4314 u22 22),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R Z1547 u78 78),(R Z5588 u36 36),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u121 Z2529 121),Z6768,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3283,(R Z7253 u98 98),Z3283,Z3283⟩⟩,⟨⟨Z921,Z4552,Z921,Z921⟩,⟨(R (R Z1866 u98 98) u108 108),(R (R Z5927 u44 44) u108 108),(R (R Z1866 u98 98) u108 108),(R (R Z1866 u98 98) u108 108)⟩,⟨Z2693,Z6882,Z2693,Z2693⟩,⟨Z3512,(R (R Z7382 u44 44) u108 108),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3789,(R Z7759 u98 98),(R u1 Z101 1)⟩,⟨(R u24 Z1206 24),(R Z5116 u78 78),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2166 u108 108),(R Z6256 u98 98),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z2954 57),Z7028,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z501,(R (R Z4130 u22 22) u78 78),(R (R Z7832 u44 44) u108 108),Z501⟩,⟨(R u91 Z1425 91),Z5402,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2388,(R (R Z6641 u44 44) u108 108),Z2388,Z2388⟩,⟨Z3187,(R Z7150 u71 71),Z3187,Z3187⟩⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4355 u22 22) u56 56) u120 120),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u91 Z1585 91),Z5691,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2565,Z6801,Z2565,Z2565⟩,⟨(R Z3315 u120 120),(R (R Z7273 u44 44) u108 108),(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u27 Z941 27),Z4624,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1896 101),(R (R Z6004 u44 44) u108 108),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2732 101),(R Z6907 u98 98),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3570,(R Z7530 u98 98),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3633,Z7564,(R u1 Z9 1)⟩,⟨(R u24 Z1006 24),(R (R Z4716 u56 56) u120 120),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1970 37),Z6066,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2804,Z6950,Z2804,Z2804⟩⟩,⟨⟨Z187,Z3840,(R (R Z7781 u44 44) u108 108),Z187⟩,⟨Z1345,(R (R (R Z5161 u56 56) u78 78) u120 120),Z1345,Z1345⟩,⟨(R u37 Z2281 37),(R Z6536 u98 98),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7060 u71 71),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4188 u78 78),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1498 u85 85),(R (R (R Z5460 u22 22) u56 56) u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2430,Z6727,Z2430,Z2430⟩,⟨Z3210,Z7179,Z3210,Z3210⟩⟩,⟨⟨(R u80 Z813 80),Z4448,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1659,(R Z5771 u36 36),Z1659,Z1659⟩,⟨Z2621,Z6852,Z2621,Z2621⟩,⟨Z3378,(R (R Z7346 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3694,(R (R Z7715 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R u21 Z1060 21),(R Z4981 u36 36),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6134 u71 71),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2858,(R Z6997 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R Z326 u5 5),Z3881,(R (R Z7800 u44 44) u108 108),(R Z326 u5 5)⟩,⟨(R u91 Z1379 91),(R Z5192 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),(R (R Z6573 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R (R Z7118 u71 71) u98 98),Z3105,Z3105⟩⟩,⟨⟨Z605,Z4246,Z605,Z605⟩,⟨(R Z1525 u22 22),(R (R (R Z5505 u22 22) u56 56) u120 120),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2469,Z6750,Z2469,Z2469⟩,⟨Z3262,Z7214,Z3262,Z3262⟩⟩,⟨⟨(R Z904 u22 22),Z4512,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1799,(R (R Z5847 u56 56) u120 120),Z1799,Z1799⟩,⟨Z2656,Z6869,Z2656,Z2656⟩,⟨Z3441,Z7369,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3757,(R Z7747 u98 98),(R u1 Z45 1)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R (R (R Z5084 u56 56) u78 78) u120 120),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨Z2112,Z6200,Z2112,Z2112⟩,⟨(R u121 Z2942 121),Z7015,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z462,Z4078,(R (R Z7820 u44 44) u108 108),Z462⟩,⟨(R u27 Z1397 27),Z5328,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2355 u38 38),Z6614,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3160,(R (R (R Z7138 u44 44) u71 71) u108 108),Z3160,Z3160⟩⟩,⟨⟨(R Z669 u78 78),(R Z4324 u22 22),(R Z669 u78 78),(R Z669 u78 78)⟩,⟨(R Z1551 u78 78),Z5601,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2548,Z6773,Z2548,Z2548⟩,⟨Z3291,(R (R Z7258 u44 44) u108 108),Z3291,Z3291⟩⟩,⟨⟨Z926,(R (R (R Z4574 u36 36) u56 56) u120 120),Z926,Z926⟩,⟨(R u37 Z1879 37),Z5963,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R Z2699 u120 120),(R Z6890 u71 71),(R Z2699 u120 120),(R Z2699 u120 120)⟩,⟨Z3524,Z7387,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,(R Z7764 u98 98),(R u65 Z129 65)⟩,⟨(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R Z5124 u78 78),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1227 u8 8) u22 22) 24) u56 56)⟩,⟨Z2170,(R Z6362 u98 98),Z2170,Z2170⟩,⟨(R u121 Z2974 121),(R Z7037 u71 71),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z509,(R Z4140 u78 78),Z7839,Z509⟩,⟨(R u91 Z1429 91),(R (R Z5413 u56 56) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2398,(R (R Z6645 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3194,(R (R (R Z7154 u44 44) u71 71) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z738,(R Z4362 u22 22),Z738,Z738⟩,⟨(R u91 Z1592 91),(R Z5714 u36 36),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2574,(R Z6829 u98 98),Z2574,Z2574⟩,⟨Z3319,(R (R Z7277 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u27 Z954 27),Z4648,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1901 101),Z6008,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2748 u85 85),Z6911,(R Z2748 u85 85),(R Z2748 u85 85)⟩,⟨Z3577,Z7534,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3641,(R Z7691 u98 98),(R u1 Z17 1)⟩,⟨Z1019,Z4724,Z1019,Z1019⟩,⟨(R u37 Z1974 37),(R (R Z6073 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2824,Z6957,Z2824,Z2824⟩⟩,⟨⟨Z247,Z3859,Z7786,Z247⟩,⟨Z1351,(R Z5172 u78 78),Z1351,Z1351⟩,⟨(R u37 Z2290 37),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3074,(R Z7065 u71 71),Z3074,Z3074⟩⟩,⟨⟨Z579,Z4204,Z579,Z579⟩,⟨Z1503,(R (R Z5464 u22 22) u36 36),Z1503,Z1503⟩,⟨Z2434,(R Z6737 u71 71),Z2434,Z2434⟩,⟨Z3234,Z7184,Z3234,Z3234⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z4464,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R Z5779 u36 36) u56 56) u120 120),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2630,(R (R Z6856 u44 44) u108 108),Z2630,Z2630⟩,⟨Z3385,(R Z7354 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3716,(R Z7733 u98 98),(R u65 Z33 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5005,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u72 Z2046 72),(R (R (R Z6141 u44 44) u71 71) u108 108),(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R u57 Z2929 57),(R (R Z7002 u44 44) u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u72 (R Z402 u71 71) 72) u88 88),Z3931,Z7804,(R (R u72 (R Z402 u71 71) 72) u88 88)⟩,⟨(R u91 Z1383 91),(R Z5215 u22 22),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2332,Z6584,Z2332,Z2332⟩,⟨(R u57 Z3118 57),(R Z7124 u71 71),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z619,(R Z4256 u22 22),Z619,Z619⟩,⟨Z1530,(R (R Z5538 u56 56) u120 120),Z1530,Z1530⟩,⟨(R u80 Z2476 80),(R (R Z6757 u44 44) u108 108),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3267,Z7242,Z3267,Z3267⟩⟩,⟨⟨(R Z909 u22 22),Z4528,(R Z909 u22 22),(R Z909 u22 22)⟩,⟨Z1812,Z5851,Z1812,Z1812⟩,⟨Z2676,Z6873,Z2676,Z2676⟩,⟨Z3456,Z7374,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3763,(R (R (R Z7751 u44 44) u98 98) u108 108),(R u65 Z66 65)⟩,⟨(R u24 Z1158 24),(R (R Z5091 u22 22) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2134,Z6210,Z2134,Z2134⟩,⟨Z2946,(R (R Z7019 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z472,Z4096,(R (R Z7824 u44 44) u108 108),Z472⟩,⟨(R u27 Z1401 27),(R (R Z5359 u56 56) u120 120),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,(R (R Z6630 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3173,(R Z7142 u71 71),Z3173,Z3173⟩⟩,⟨⟨Z678,(R Z4334 u22 22),Z678,Z678⟩,⟨(R u27 Z1560 27),Z5636,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2554,Z6777,Z2554,Z2554⟩,⟨Z3297,Z7264,Z3297,Z3297⟩⟩,⟨⟨Z930,Z4596,Z930,Z930⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5974,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2708 37),(R (R (R Z6894 u44 44) u71 71) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3547,Z7516,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3816,(R (R Z7769 u44 44) u108 108),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5131 u78 78),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2194 u44 44),Z6370,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2978 121),(R Z7044 u71 71),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4150 u36 36) u78 78),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1455 21),(R Z5431 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2406,(R (R Z6649 u44 44) u108 108),Z2406,Z2406⟩,⟨Z3198,(R Z7158 u71 71),Z3198,Z3198⟩⟩,⟨⟨(R Z747 u16 16),Z4374,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1606,Z5733,Z1606,Z1606⟩,⟨Z2585,Z6837,Z2585,Z2585⟩,⟨Z3327,Z7281,Z3327,Z3327⟩⟩,⟨⟨(R u91 Z977 91),Z4664,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1933 101),Z6017,(R u101 Z1933 101),(R u101 Z1933 101)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6921,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3596,Z7540,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R (R Z7698 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z1031,Z4732,Z1031,Z1031⟩,⟨(R u101 Z1995 101),Z6080,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2831 u56 56),(R (R Z6985 u44 44) u108 108),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3863,Z7790,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1356,(R Z5177 u78 78),Z1356,Z1356⟩,⟨(R u101 Z2304 101),(R Z6548 u98 98),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3089,(R (R Z7085 u71 71) u98 98),Z3089,Z3089⟩⟩,⟨⟨(R Z589 u44 44),(R Z4216 u36 36),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1510,(R Z5481 u22 22),Z1510,Z1510⟩,⟨Z2443,(R (R (R Z6741 u44 44) u71 71) u108 108),Z2443,Z2443⟩,⟨Z3246,Z7204,Z3246,Z3246⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4480,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5798 u56 56) u120 120),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2641,Z6861,Z2641,Z2641⟩,⟨Z3408,(R Z7359 u98 98),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3722,(R Z7737 u98 98),(R u1 Z37 1)⟩,⟨Z1141,(R (R Z5063 u36 36) u78 78),Z1141,Z1141⟩,⟨(R u57 Z2067 57),(R Z6154 u71 71),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2933 121),Z7006,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4058,Z7808,(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),Z5261,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2341,(R (R Z6603 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u121 Z3138 121),(R (R (R (R Z7130 u44 44) u71 71) u98 98) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4272,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1537,Z5570,Z1537,Z1537⟩,⟨(R u57 Z2490 57),Z6761,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3274,(R Z7249 u98 98),Z3274,Z3274⟩⟩,⟨⟨Z914,Z4544,Z914,Z914⟩,⟨Z1850,(R (R Z5863 u56 56) u120 120),Z1850,Z1850⟩,⟨Z2683,Z6877,Z2683,Z2683⟩,⟨Z3489,(R (R Z7378 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3780,(R Z7755 u98 98),(R u1 Z89 1)⟩,⟨(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R Z5100 u22 22) u78 78),(R (R (R Z1195 u71 71) u85 85) u88 88),(R (R (R Z1195 u71 71) u85 85) u88 88)⟩,⟨Z2150,Z6219,Z2150,Z2150⟩,⟨(R u57 Z2950 57),Z7023,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z481,Z4116,(R (R Z7828 u44 44) u108 108),Z481⟩,⟨(R u91 Z1421 91),(R (R (R Z5378 u36 36) u56 56) u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2380 u78 78),(R (R Z6637 u44 44) u108 108),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3178,(R Z7146 u71 71),Z3178,Z3178⟩⟩,⟨⟨Z688,(R Z4342 u22 22),Z688,Z688⟩,⟨(R u27 Z1571 27),(R (R Z5659 u56 56) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2560,Z6797,Z2560,Z2560⟩,⟨Z3309,Z7268,Z3309,Z3309⟩⟩,⟨⟨Z934,Z4612,Z934,Z934⟩,⟨(R u101 Z1892 101),(R Z5992 u98 98),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6899 u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3563,(R Z7525 u98 98),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3823,Z7773,(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R Z5144 u56 56) u78 78) u120 120),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2214,Z6394,Z2214,Z2214⟩,⟨(R u121 Z2982 121),(R Z7048 u71 71),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4160 u78 78),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1470,(R (R (R Z5439 u22 22) u56 56) u120 120),Z1470,Z1470⟩,⟨Z2414,Z6658,Z2414,Z2414⟩,⟨Z3202,(R Z7162 u71 71),Z3202,Z3202⟩⟩,⟨⟨(R u80 Z754 80),(R (R Z4406 u56 56) u120 120),(R u80 Z754 80),(R u80 Z754 80)⟩,⟨(R Z1629 u16 16),Z5737,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R Z2592 u98 98),(R Z6842 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3351,Z7289,Z3351,Z3351⟩⟩,⟨⟨Z989,Z4672,Z989,Z989⟩,⟨(R u101 Z1941 101),(R Z6030 u71 71),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2796,(R (R Z6925 u44 44) u108 108),Z2796,Z2796⟩,⟨Z3603,Z7545,Z3603,Z3603⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3619,(R (R Z7551 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u24 Z1002 24),(R (R Z4710 u56 56) u120 120),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u37 Z1961 37),Z6060,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2801 u120 120),Z6931,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u72 Z184 72),Z3835,(R (R Z7778 u44 44) u108 108),(R u72 Z184 72)⟩,⟨Z1330,(R (R (R (R Z5153 u36 36) u56 56) u78 78) u120 120),Z1330,Z1330⟩,⟨Z2222,(R (R Z6506 u44 44) u108 108),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7057 u71 71),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4178 u78 78),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1494 u85 85),(R Z5452 u22 22),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2424,(R (R Z6724 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3207,(R Z7169 u71 71),Z3207,Z3207⟩⟩,⟨⟨(R u80 Z810 80),Z4428,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u80 Z1648 80),(R (R (R Z5757 u36 36) u56 56) u120 120),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2613,(R (R Z6849 u44 44) u108 108),Z2613,Z2613⟩,⟨Z3373,Z7317,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3690,(R (R Z7712 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R Z1040 u88 88),(R (R (R Z4962 u22 22) u56 56) u120 120),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z6114 u71 71),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R Z2855 u120 120),(R (R (R Z6994 u44 44) u98 98) u108 108),(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3875,(R (R Z7797 u44 44) u108 108),(R (R Z322 u5 5) u8 8)⟩,⟨(R u27 Z1372 27),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2316 101),(R Z6564 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),(R Z7090 u71 71),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u80 Z596 80),(R (R Z4240 u56 56) u120 120),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨(R Z1521 u22 22),(R (R (R Z5495 u22 22) u56 56) u120 120),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2463,(R Z6746 u71 71),Z2463,Z2463⟩,⟨Z3258,Z7209,Z3258,Z3258⟩⟩,⟨⟨Z883,Z4504,Z883,Z883⟩,⟨(R Z1789 u36 36),Z5829,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2647,(R (R Z6866 u44 44) u108 108),Z2647,Z2647⟩,⟨Z3434,Z7366,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3750,(R Z7743 u98 98),(R u1 Z42 1)⟩,⟨(R Z1147 u88 88),(R Z5076 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u121 Z2102 121),(R Z6194 u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2939 121),Z7011,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4072,Z7817,(R u65 Z450 65)⟩,⟨Z1394,Z5297,Z1394,Z1394⟩,⟨(R Z2351 u38 38),Z6609,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7135 u71 71) u98 98),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R Z665 u78 78),(R Z4316 u22 22),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1548,Z5591,Z1548,Z1548⟩,⟨Z2537,(R Z6769 u98 98),Z2537,Z2537⟩,⟨(R Z3286 u56 56),(R Z7254 u98 98),(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨Z922,(R Z4556 u36 36),Z922,Z922⟩,⟨(R Z1867 u98 98),Z5954,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R Z2694 u120 120),Z6883,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3515,Z7383,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3791,(R Z7760 u98 98),(R u65 Z116 65)⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),(R (R Z5117 u36 36) u78 78),(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6262,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u57 Z2955 57),Z7029,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4132 u22 22) u78 78),Z7833,(R Z506 u78 78)⟩,⟨(R u91 Z1426 91),(R (R Z5404 u56 56) u120 120),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2389,(R (R Z6642 u44 44) u108 108),Z2389,Z2389⟩,⟨Z3188,(R Z7151 u71 71),Z3188,Z3188⟩⟩,⟨⟨(R Z695 u16 16),(R (R (R Z4356 u22 22) u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u91 Z1586 91),(R (R Z5702 u56 56) u120 120),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2567,Z6803,Z2567,Z2567⟩,⟨(R Z3316 u120 120),(R (R Z7274 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u27 Z944 27),Z4628,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u101 Z1897 101),Z6005,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R u101 Z2734 101),Z6908,(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3572,Z7531,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3635,Z7566,(R u1 Z10 1)⟩,⟨(R u24 Z1008 24),(R (R Z4718 u56 56) u120 120),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u37 Z1971 37),Z6068,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2805 u120 120),Z6951,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z191,Z3841,Z7782,Z191⟩,⟨Z1347,(R Z5165 u78 78),Z1347,Z1347⟩,⟨(R u37 Z2284 37),(R Z6538 u98 98),(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7061 u44 44) u71 71) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z560,(R Z4194 u22 22),Z560,Z560⟩,⟨(R Z1499 u85 85),(R Z5461 u22 22),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2431,(R Z6731 u71 71),Z2431,Z2431⟩,⟨Z3211,Z7180,Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u72 Z820 72) 80),(R (R Z4454 u56 56) u120 120),(R u80 (R u72 Z820 72) 80),(R u80 (R u72 Z820 72) 80)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5772 u36 36),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2623,Z6853,Z2623,Z2623⟩,⟨Z3380,Z7347,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R (R Z7716 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4984,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z6136 u71 71),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2916 57),(R Z6999 u98 98),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3883,(R (R Z7801 u44 44) u108 108),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u91 Z1380 91),Z5196,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,(R (R Z6574 u44 44) u108 108),Z2325,Z2325⟩,⟨(R u57 Z3106 57),(R Z7119 u71 71),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u80 Z608 80),Z4248,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1526 u22 22),(R Z5506 u22 22),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u80 Z2470 80),(R Z6754 u98 98),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3263,(R Z7238 u98 98),Z3263,Z3263⟩⟩,⟨⟨(R Z906 u22 22),Z4520,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1801,(R (R Z5848 u56 56) u120 120),Z1801,Z1801⟩,⟨Z2662,Z6870,Z2662,Z2662⟩,⟨Z3443,(R (R Z7370 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3758,(R (R (R Z7748 u44 44) u98 98) u108 108),(R u65 Z62 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R (R Z5088 u22 22) u78 78),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨Z2117,Z6202,Z2117,Z2117⟩,⟨(R u121 Z2943 121),(R (R Z7016 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z463,Z4080,(R (R Z7821 u44 44) u108 108),Z463⟩,⟨(R u27 Z1398 27),Z5341,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2358,Z6618,Z2358,Z2358⟩,⟨Z3166,(R Z7139 u71 71),Z3166,Z3166⟩⟩,⟨⟨Z670,(R Z4326 u22 22),Z670,Z670⟩,⟨(R Z1552 u78 78),(R (R Z5604 u56 56) u120 120),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨Z2551,Z6774,Z2551,Z2551⟩,⟨Z3293,Z7259,Z3293,Z3293⟩⟩,⟨⟨Z927,(R (R (R Z4576 u36 36) u56 56) u120 120),Z927,Z927⟩,⟨(R u37 Z1880 37),Z5964,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2700,(R (R Z6891 u71 71) u98 98),Z2700,Z2700⟩,⟨Z3525,Z7395,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R Z7765 u98 98),(R u65 Z130 65)⟩,⟨Z1254,(R Z5125 u78 78),Z1254,Z1254⟩,⟨Z2181,Z6366,Z2181,Z2181⟩,⟨(R u121 Z2975 121),(R Z7039 u71 71),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4142 u78 78),Z7846,(R Z510 u78 78)⟩,⟨(R u91 Z1430 91),(R (R Z5421 u22 22) u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2401,(R (R Z6646 u44 44) u108 108),Z2401,Z2401⟩,⟨Z3195,(R (R (R Z7155 u44 44) u71 71) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z739,(R Z4364 u22 22),Z739,Z739⟩,⟨(R u91 Z1596 91),Z5718,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2578,(R (R Z6832 u44 44) u108 108),Z2578,Z2578⟩,⟨Z3321,Z7278,Z3321,Z3321⟩⟩,⟨⟨(R u91 Z967 91),(R (R Z4658 u56 56) u120 120),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1902 101),Z6012,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2753,Z6913,Z2753,Z2753⟩,⟨Z3579,Z7537,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3642,(R Z7693 u98 98),(R (R u1 Z18 1) u5 5)⟩,⟨Z1025,Z4726,Z1025,Z1025⟩,⟨(R u101 Z1985 101),(R (R Z6074 u44 44) u108 108),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2827 u56 56),Z6958,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3860,Z7787,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1352,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1352,Z1352⟩,⟨(R u37 Z2291 37),(R (R (R Z6543 u44 44) u98 98) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3075 u44 44),(R Z7066 u71 71),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z586 u16 16),Z4206,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1504,(R (R Z5466 u22 22) u36 36),Z1504,Z1504⟩,⟨Z2435,(R (R Z6738 u71 71) u98 98),Z2435,Z2435⟩,⟨Z3239,Z7185,Z3239,Z3239⟩⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z4468,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R Z5783 u36 36) u56 56) u120 120),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2632,Z6857,Z2632,Z2632⟩,⟨Z3386,(R (R (R Z7355 u44 44) u98 98) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3718,(R (R (R Z7734 u44 44) u98 98) u108 108),(R u65 Z34 65)⟩,⟨Z1138,(R (R Z5008 u56 56) u120 120),Z1138,Z1138⟩,⟨(R u72 Z2052 72),(R (R (R Z6142 u44 44) u71 71) u108 108),(R u72 Z2052 72),(R u72 Z2052 72)⟩,⟨(R u121 Z2930 121),Z7003,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4050 u78 78),Z7805,(R u1 Z411 1)⟩,⟨(R u91 Z1384 91),(R Z5221 u22 22),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2335,Z6588,Z2335,Z2335⟩,⟨(R u121 Z3132 121),(R Z7126 u71 71),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z621,Z4263,Z621,Z621⟩,⟨Z1531,(R (R (R Z5547 u36 36) u56 56) u120 120),Z1531,Z1531⟩,⟨(R u80 Z2477 80),Z6758,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3268,Z7244,Z3268,Z3268⟩⟩,⟨⟨Z910,(R (R Z4538 u56 56) u120 120),Z910,Z910⟩,⟨Z1813,Z5852,Z1813,Z1813⟩,⟨Z2677,Z6874,Z2677,Z2677⟩,⟨Z3463,Z7375,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3764,(R (R (R Z7752 u44 44) u98 98) u108 108),(R u65 Z67 65)⟩,⟨(R u21 Z1162 21),(R (R (R Z5092 u22 22) u36 36) u78 78),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2135,Z6212,Z2135,Z2135⟩,⟨(R u57 Z2947 57),(R (R Z7020 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z475,(R (R Z4106 u56 56) u120 120),(R (R Z7825 u44 44) u108 108),Z475⟩,⟨(R u27 Z1402 27),Z5366,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R Z2377 u78 78),(R (R Z6631 u44 44) u108 108),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3174,(R Z7143 u71 71),Z3174,Z3174⟩⟩,⟨⟨Z679,(R Z4336 u22 22),Z679,Z679⟩,⟨(R u27 Z1565 27),(R (R Z5647 u56 56) u120 120),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2557,Z6778,Z2557,Z2557⟩,⟨Z3302,(R (R Z7265 u44 44) u108 108),Z3302,Z3302⟩⟩,⟨⟨Z931,Z4600,Z931,Z931⟩,⟨(R u101 Z1889 101),Z5986,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6895 u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3548,(R Z7522 u98 98),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3817,Z7770,(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5136 u78 78),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2207,Z6371,Z2207,Z2207⟩,⟨(R u121 Z2979 121),(R Z7045 u71 71),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u27 Z520 27),(R (R Z4152 u36 36) u78 78),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u21 Z1461 21),(R Z5432 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2409,(R (R Z6650 u44 44) u108 108),Z2409,Z2409⟩,⟨Z3199,(R Z7159 u71 71),Z3199,Z3199⟩⟩,⟨⟨(R Z749 u16 16),Z4388,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u24 Z1608 24),(R (R Z5734 u56 56) u120 120),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R Z2588 u98 98),(R Z6839 u98 98),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3337,Z7282,Z3337,Z3337⟩⟩,⟨⟨(R u91 Z979 91),Z4666,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1934 101),Z6019,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),(R Z6922 u98 98),(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3598,Z7541,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,Z7699,(R u65 Z22 65)⟩,⟨Z1035,(R Z4910 u78 78),Z1035,Z1035⟩,⟨(R u101 Z1996 101),Z6086,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2849,Z6986,Z2849,Z2849⟩⟩,⟨⟨(R Z298 u78 78),Z3864,Z7793,(R Z298 u78 78)⟩,⟨Z1357,(R (R (R Z5179 u56 56) u78 78) u120 120),Z1357,Z1357⟩,⟨(R u101 Z2307 101),(R Z6550 u98 98),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3093,(R Z7086 u71 71),Z3093,Z3093⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4220,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨Z1512,(R Z5487 u22 22),Z1512,Z1512⟩,⟨Z2449,(R Z6742 u71 71),Z2449,Z2449⟩,⟨Z3247,(R Z7205 u98 98),Z3247,Z3247⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4486,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1737 u38 38),Z5799,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2642,Z6862,Z2642,Z2642⟩,⟨Z3415,(R Z7360 u98 98),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3724,(R Z7739 u98 98),(R u1 Z38 1)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5065 u78 78),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R u57 Z2070 57),(R Z6162 u71 71),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2934 121),Z7007,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4060,Z7810,(R u65 Z437 65)⟩,⟨(R u91 Z1389 91),(R (R Z5264 u56 56) u120 120),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2342,(R (R Z6604 u44 44) u108 108),Z2342,Z2342⟩,⟨(R u121 Z3142 121),(R (R Z7131 u71 71) u98 98),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4280,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1539,Z5571,Z1539,Z1539⟩,⟨(R u57 Z2497 57),Z6762,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3276,(R (R (R Z7250 u44 44) u98 98) u108 108),Z3276,Z3276⟩⟩,⟨⟨Z916,Z4546,Z916,Z916⟩,⟨Z1854,(R (R Z5869 u56 56) u120 120),Z1854,Z1854⟩,⟨Z2687,Z6878,Z2687,Z2687⟩,⟨Z3491,(R (R Z7379 u44 44) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3783,(R Z7756 u98 98),(R u1 Z92 1)⟩,⟨(R (R (R Z1197 u71 71) u85 85) u88 88),(R Z5108 u78 78),(R (R (R Z1197 u71 71) u85 85) u88 88),(R (R (R Z1197 u71 71) u85 85) u88 88)⟩,⟨Z2162,Z6220,Z2162,Z2162⟩,⟨(R u57 Z2951 57),Z7025,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z484,(R Z4122 u78 78),(R (R Z7829 u44 44) u108 108),Z484⟩,⟨(R u91 Z1422 91),(R Z5380 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2381 u78 78),(R (R Z6638 u44 44) u108 108),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3180,(R Z7147 u71 71),Z3180,Z3180⟩⟩,⟨⟨Z689,(R Z4344 u22 22),Z689,Z689⟩,⟨(R u27 Z1572 27),(R (R (R Z5668 u36 36) u56 56) u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2561,Z6798,Z2561,Z2561⟩,⟨(R Z3311 u120 120),Z7270,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z935,Z4616,Z935,Z935⟩,⟨(R u101 Z1893 101),Z5994,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6900 u71 71),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3564,(R Z7526 u98 98),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3824,Z7774,(R u72 Z173 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5145 u78 78),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2217 u108 108),Z6400,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z2998,(R Z7049 u71 71),Z2998,Z2998⟩⟩,⟨⟨(R u91 Z541 91),(R Z4162 u78 78),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1476,(R Z5441 u22 22),Z1476,Z1476⟩,⟨Z2415,Z6660,Z2415,Z2415⟩,⟨Z3203,(R Z7163 u71 71),Z3203,Z3203⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z4408 u56 56) u120 120),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u80 Z1635 80),(R (R Z5739 u56 56) u120 120),(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R Z2593 u98 98),(R Z6843 u98 98),(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨Z3352,(R Z7310 u98 98),Z3352,Z3352⟩⟩,⟨⟨(R u24 Z990 24),(R (R Z4680 u56 56) u120 120),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R Z1957 u98 98),Z6034,(R Z1957 u98 98),(R Z1957 u98 98)⟩,⟨Z2797,Z6926,Z2797,Z2797⟩,⟨Z3613,(R (R Z7546 u44 44) u108 108),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3620,Z7556,(R u1 Z6 1)⟩,⟨Z1003,(R (R Z4712 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u37 Z1962 37),(R Z6062 u98 98),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R Z2802 u120 120),Z6948,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R u72 Z185 72),Z3837,(R (R Z7779 u44 44) u108 108),(R u72 Z185 72)⟩,⟨Z1331,(R (R Z5154 u36 36) u78 78),Z1331,Z1331⟩,⟨Z2276,(R (R Z6508 u44 44) u108 108),Z2276,Z2276⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7058 u71 71) u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4180 u78 78),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1495 u85 85),(R (R Z5454 u22 22) u36 36),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2427,Z6725,Z2427,Z2427⟩,⟨Z3208,Z7177,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z4436,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u80 Z1651 80),(R (R (R Z5764 u36 36) u56 56) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2616,Z6850,Z2616,Z2616⟩,⟨Z3375,(R Z7343 u98 98),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3691,(R (R Z7713 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R Z1041 u88 88),(R (R Z4975 u56 56) u120 120),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z6129 u71 71) u98 98),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R Z2856 u120 120),(R Z6995 u98 98),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3879,(R (R Z7798 u44 44) u108 108),(R (R Z323 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R Z5190 u78 78),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z6570,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),(R Z7093 u71 71),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 Z602 80),Z4242,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨(R Z1522 u22 22),(R (R (R Z5503 u22 22) u56 56) u120 120),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2464,(R Z6747 u71 71),Z2464,Z2464⟩,⟨Z3259,Z7210,Z3259,Z3259⟩⟩,⟨⟨Z887,Z4506,Z887,Z887⟩,⟨Z1791,(R (R Z5839 u56 56) u120 120),Z1791,Z1791⟩,⟨Z2649,(R (R Z6867 u44 44) u108 108),Z2649,Z2649⟩,⟨Z3437,Z7367,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3754,(R Z7744 u98 98),(R u1 Z43 1)⟩,⟨Z1148,(R (R Z5078 u36 36) u78 78),Z1148,Z1148⟩,⟨(R u121 Z2106 121),(R Z6196 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2940 121),Z7012,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z455,Z4074,(R (R Z7818 u44 44) u108 108),Z455⟩,⟨(R u27 Z1395 27),(R Z5314 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2353 u38 38),Z6610,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3155,(R (R Z7136 u71 71) u98 98),Z3155,Z3155⟩⟩,⟨⟨(R Z666 u78 78),(R Z4320 u22 22),(R Z666 u78 78),(R Z666 u78 78)⟩,⟨(R Z1549 u78 78),(R (R Z5594 u56 56) u120 120),(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨Z2541,Z6771,Z2541,Z2541⟩,⟨(R Z3288 u56 56),(R Z7256 u98 98),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z924,(R Z4560 u36 36),Z924,Z924⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5958 u71 71),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2695 u120 120),(R Z6884 u71 71),(R Z2695 u120 120),(R Z2695 u120 120)⟩,⟨Z3517,Z7384,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3792,(R Z7761 u98 98),(R u65 Z117 65)⟩,⟨(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R Z5120 u78 78),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1224 u8 8) u22 22) 24) u56 56)⟩,⟨(R Z2168 u98 98),(R (R Z6265 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u57 Z2956 57),Z7032,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4134 u78 78),Z7835,(R Z507 u78 78)⟩,⟨(R u91 Z1427 91),(R (R Z5408 u56 56) u120 120),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2392,(R (R Z6643 u44 44) u108 108),Z2392,Z2392⟩,⟨Z3192,(R (R (R Z7152 u44 44) u71 71) u108 108),Z3192,Z3192⟩⟩,⟨⟨Z724,(R Z4358 u22 22),Z724,Z724⟩,⟨(R u91 Z1590 91),(R (R Z5703 u56 56) u120 120),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2568,Z6804,Z2568,Z2568⟩,⟨Z3317,(R (R Z7275 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u27 Z945 27),(R (R Z4636 u56 56) u120 120),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1898 101),Z6006,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2738 101),Z6909,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3574,(R (R Z7532 u44 44) u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3637,(R Z7688 u98 98),(R u1 Z11 1)⟩,⟨Z1013,(R (R Z4720 u56 56) u120 120),Z1013,Z1013⟩,⟨(R u37 Z1972 37),Z6070,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2806,(R (R Z6952 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3854,Z7783,(R u101 (R u65 Z227 65) 101)⟩,⟨Z1348,(R (R (R Z5168 u56 56) u78 78) u120 120),Z1348,Z1348⟩,⟨(R u37 Z2285 37),(R Z6540 u98 98),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3052,(R Z7062 u71 71),Z3052,Z3052⟩⟩,⟨⟨Z565,(R Z4196 u22 22),Z565,Z565⟩,⟨Z1500,(R Z5462 u22 22),Z1500,Z1500⟩,⟨Z2432,(R Z6732 u71 71),Z2432,Z2432⟩,⟨Z3219,(R (R Z7181 u44 44) u108 108),Z3219,Z3219⟩⟩,⟨⟨(R u80 (R u72 Z821 72) 80),(R (R Z4456 u56 56) u120 120),(R u80 (R u72 Z821 72) 80),(R u80 (R u72 Z821 72) 80)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5773 u36 36),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2626,Z6854,Z2626,Z2626⟩,⟨Z3382,Z7349,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3708,(R (R Z7717 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4995,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z2042,(R Z6138 u71 71),Z2042,Z2042⟩,⟨(R u57 Z2923 57),(R Z7000 u98 98),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u80 (R u72 Z394 72) 80),Z3890,(R (R Z7802 u44 44) u108 108),(R u80 (R u72 Z394 72) 80)⟩,⟨(R u91 Z1381 91),(R (R Z5204 u56 56) u120 120),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,(R (R Z6576 u44 44) u108 108),Z2329,Z2329⟩,⟨(R u57 Z3112 57),(R (R (R Z7121 u44 44) u71 71) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z615 u108 108),Z4250,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1527,(R Z5507 u22 22),Z1527,Z1527⟩,⟨(R u80 Z2471 80),Z6755,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3264,Z7239,Z3264,Z3264⟩⟩,⟨⟨Z907,Z4524,Z907,Z907⟩,⟨Z1808,(R (R Z5849 u56 56) u120 120),Z1808,Z1808⟩,⟨(R (R Z2670 u36 36) u56 56),Z6871,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3446,Z7371,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3760,(R (R (R Z7749 u44 44) u98 98) u108 108),(R u65 Z63 65)⟩,⟨(R u24 Z1154 24),(R (R Z5089 u22 22) u78 78),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2122,Z6204,Z2122,Z2122⟩,⟨(R u121 Z2944 121),(R (R Z7017 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z470,Z4088,(R (R Z7822 u44 44) u108 108),Z470⟩,⟨(R u27 Z1399 27),(R (R Z5348 u56 56) u120 120),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2367,Z6622,Z2367,Z2367⟩,⟨Z3167,(R Z7140 u71 71),Z3167,Z3167⟩⟩,⟨⟨Z676,(R Z4328 u22 22),Z676,Z676⟩,⟨(R u27 Z1554 27),(R Z5615 u36 36),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2552,Z6775,Z2552,Z2552⟩,⟨Z3294,Z7261,Z3294,Z3294⟩⟩,⟨⟨Z928,(R Z4584 u36 36),Z928,Z928⟩,⟨(R u37 Z1883 37),Z5966,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R u37 Z2703 37),(R Z6892 u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3545,(R Z7512 u98 98),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3813,(R Z7766 u98 98),(R Z139 u71 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5127 u78 78),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2188,Z6368,Z2188,Z2188⟩,⟨(R u121 Z2976 121),(R Z7042 u71 71),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4144 u78 78),Z7850,(R Z511 u78 78)⟩,⟨Z1446,(R Z5422 u22 22),Z1446,Z1446⟩,⟨Z2403,(R (R Z6647 u44 44) u108 108),Z2403,Z2403⟩,⟨Z3196,(R (R (R Z7156 u44 44) u71 71) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z742,(R Z4366 u22 22),Z742,Z742⟩,⟨(R u91 Z1597 91),(R (R Z5721 u56 56) u120 120),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2580,Z6833,Z2580,Z2580⟩,⟨Z3322,Z7279,Z3322,Z3322⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4660 u56 56) u120 120),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1903 101),Z6014,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6915,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3589,Z7538,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3644,(R Z7695 u98 98),(R u65 Z19 65)⟩,⟨Z1029,Z4728,Z1029,Z1029⟩,⟨(R u101 Z1986 101),(R (R Z6075 u44 44) u108 108),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2829 u56 56),(R Z6982 u98 98),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3861,Z7788,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1353,(R Z5175 u78 78),Z1353,Z1353⟩,⟨(R u37 Z2294 37),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3076 u44 44),(R Z7067 u71 71),(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4210,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨Z1506,(R (R (R (R Z5469 u22 22) u36 36) u56 56) u120 120),Z1506,Z1506⟩,⟨Z2437,(R Z6739 u71 71),Z2437,Z2437⟩,⟨Z3240,Z7186,Z3240,Z3240⟩⟩,⟨⟨Z830,Z4470,Z830,Z830⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z5784 u36 36) u56 56) u120 120),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2636,Z6858,Z2636,Z2636⟩,⟨Z3388,(R Z7356 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z35,Z3719,(R Z7735 u98 98),Z35⟩,⟨Z1139,(R (R (R Z5017 u36 36) u56 56) u120 120),Z1139,Z1139⟩,⟨(R u72 Z2055 72),(R (R (R Z6143 u44 44) u71 71) u108 108),(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R u121 Z2931 121),Z7004,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z417 1),(R Z4052 u78 78),Z7806,(R u1 Z417 1)⟩,⟨(R u91 Z1385 91),(R (R Z5231 u56 56) u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,(R (R Z6601 u44 44) u108 108),Z2336,Z2336⟩,⟨(R u121 Z3136 121),(R (R Z7128 u71 71) u98 98),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z622,Z4264,Z622,Z622⟩,⟨Z1533,(R (R Z5568 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u80 Z2481 80),Z6759,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3270,Z7246,Z3270,Z3270⟩⟩,⟨⟨Z911,(R (R Z4540 u56 56) u120 120),Z911,Z911⟩,⟨Z1814,(R (R Z5853 u56 56) u120 120),Z1814,Z1814⟩,⟨Z2681,Z6875,Z2681,Z2681⟩,⟨Z3465,Z7376,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R (R (R Z7753 u44 44) u98 98) u108 108),(R u65 Z69 65)⟩,⟨(R u21 Z1164 21),(R (R (R (R Z5098 u22 22) u56 56) u78 78) u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2137,Z6217,Z2137,Z2137⟩,⟨(R u57 Z2948 57),(R (R Z7021 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z478,(R (R Z4108 u56 56) u120 120),(R (R Z7826 u44 44) u108 108),Z478⟩,⟨(R u27 Z1403 27),(R (R Z5369 u56 56) u120 120),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2378 u78 78),(R (R Z6632 u44 44) u108 108),(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3175,(R Z7144 u71 71),Z3175,Z3175⟩⟩,⟨⟨Z680,(R Z4338 u22 22),Z680,Z680⟩,⟨(R u27 Z1566 27),(R (R Z5648 u56 56) u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2558,Z6795,Z2558,Z2558⟩,⟨Z3303,Z7266,Z3303,Z3303⟩⟩,⟨⟨Z932,(R (R Z4606 u56 56) u120 120),Z932,Z932⟩,⟨(R u101 Z1890 101),Z5988,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2712 37),(R Z6896 u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3550,(R Z7523 u98 98),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3818,Z7771,(R (R Z164 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5138 u36 36) u78 78),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2209,(R (R Z6374 u44 44) u108 108),Z2209,Z2209⟩,⟨(R u121 Z2980 121),(R (R (R Z7046 u44 44) u71 71) u108 108),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4154 u78 78),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u21 Z1462 21),(R (R Z5433 u22 22) u36 36),(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2411,(R (R Z6651 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3200,(R Z7160 u71 71),Z3200,Z3200⟩⟩,⟨⟨(R u80 Z751 80),Z4390,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u24 Z1615 24),Z5735,(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R Z2590 u98 98),(R Z6840 u98 98),(R Z2590 u98 98),(R Z2590 u98 98)⟩,⟨Z3339,Z7283,Z3339,Z3339⟩⟩,⟨⟨(R u91 Z980 91),Z4668,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1939 101),Z6022,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2784,Z6923,Z2784,Z2784⟩,⟨Z3599,Z7542,Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3668,Z7701,(R u65 Z23 65)⟩,⟨(R Z1036 u88 88),(R (R Z4911 u36 36) u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1998 101),Z6088,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2850,Z6988,Z2850,Z2850⟩⟩,⟨⟨Z317,Z3866,Z7794,Z317⟩,⟨Z1358,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1358,Z1358⟩,⟨(R u101 Z2310 101),(R Z6554 u98 98),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,(R Z7087 u71 71),Z3096,Z3096⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4224,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨Z1513,(R (R (R Z5490 u22 22) u56 56) u120 120),Z1513,Z1513⟩,⟨(R (R Z2458 u16 16) u44 44),(R Z6743 u71 71),(R (R Z2458 u16 16) u44 44),(R (R Z2458 u16 16) u44 44)⟩,⟨Z3251,Z7206,Z3251,Z3251⟩⟩,⟨⟨(R u65 Z859 65),Z4488,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1765,(R (R Z5812 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2644,(R (R Z6863 u44 44) u108 108),Z2644,Z2644⟩,⟨Z3417,(R Z7361 u98 98),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3743,(R Z7740 u98 98),(R u1 Z39 1)⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5066 u78 78),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R u121 Z2093 121),Z6170,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2935 121),Z7008,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4062 u22 22),Z7811,(R u65 Z441 65)⟩,⟨(R u91 Z1390 91),(R (R Z5294 u56 56) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2345,Z6605,Z2345,Z2345⟩,⟨(R u121 Z3143 121),(R (R Z7132 u71 71) u98 98),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z642 u5 5),(R (R Z4300 u56 56) u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1541,(R (R Z5582 u56 56) u120 120),Z1541,Z1541⟩,⟨(R u57 Z2499 57),Z6763,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3277,(R Z7251 u98 98),Z3277,Z3277⟩⟩,⟨⟨Z918,Z4548,Z918,Z918⟩,⟨Z1863,(R (R Z5870 u56 56) u120 120),Z1863,Z1863⟩,⟨Z2688,Z6880,Z2688,Z2688⟩,⟨Z3495,(R (R Z7380 u44 44) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3784,(R Z7757 u98 98),(R u1 Z99 1)⟩,⟨(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z5111 u56 56) u78 78) u120 120),(R (R (R Z1198 u71 71) u85 85) u88 88),(R (R (R Z1198 u71 71) u85 85) u88 88)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6228,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u57 Z2952 57),Z7026,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z488,(R Z4124 u78 78),(R (R Z7830 u44 44) u108 108),Z488⟩,⟨(R u91 Z1423 91),(R (R Z5386 u56 56) u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2382,(R (R Z6639 u44 44) u108 108),Z2382,Z2382⟩,⟨Z3181,(R Z7148 u71 71),Z3181,Z3181⟩⟩,⟨⟨Z690,(R Z4348 u22 22),Z690,Z690⟩,⟨(R u91 Z1580 91),(R Z5670 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2563,(R (R Z6799 u44 44) u108 108),Z2563,Z2563⟩,⟨(R Z3312 u120 120),Z7271,(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩,⟨⟨Z936,Z4620,Z936,Z936⟩,⟨(R u101 Z1894 101),Z5998,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),Z6901,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3568,(R Z7528 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3825,Z7775,(R u72 Z174 72)⟩,⟨Z1307,(R Z5146 u78 78),Z1307,Z1307⟩,⟨(R Z2219 u108 108),(R Z6494 u98 98),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7050 u71 71),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4164 u78 78),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1477,(R Z5443 u22 22),Z1477,Z1477⟩,⟨Z2416,(R Z6713 u71 71),Z2416,Z2416⟩,⟨Z3204,(R Z7165 u71 71),Z3204,Z3204⟩⟩,⟨⟨(R u80 Z760 80),Z4414,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R u80 Z1642 80),(R (R Z5747 u56 56) u120 120),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2594,(R Z6844 u98 98),Z2594,Z2594⟩,⟨Z3353,Z7311,Z3353,Z3353⟩⟩,⟨⟨(R u24 Z995 24),Z4684,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1958,Z6036,Z1958,Z1958⟩,⟨Z2798,Z6927,Z2798,Z2798⟩,⟨Z3614,(R (R Z7548 u44 44) u108 108),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3632,Z7559,(R u1 Z7 1)⟩,⟨Z1005,(R (R Z4714 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u37 Z1969 37),(R Z6064 u98 98),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2803 u120 120),(R Z6949 u98 98),(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R u72 Z186 72),Z3839,(R (R Z7780 u44 44) u108 108),(R u72 Z186 72)⟩,⟨Z1344,(R (R Z5155 u36 36) u78 78),Z1344,Z1344⟩,⟨(R u37 Z2278 37),Z6512,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7059 u71 71),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4184 u78 78),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1496,(R Z5457 u22 22),Z1496,Z1496⟩,⟨Z2429,Z6726,Z2429,Z2429⟩,⟨Z3209,(R Z7178 u98 98),Z3209,Z3209⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z4444,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R Z1654 u88 88),(R (R (R Z5770 u36 36) u56 56) u120 120),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2618,Z6851,Z2618,Z2618⟩,⟨Z3376,Z7344,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3692,(R (R Z7714 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u21 Z1055 21),Z4980,(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6130 u71 71) u98 98),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R Z2857 u120 120),(R Z6996 u98 98),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3880,(R (R Z7799 u44 44) u108 108),(R (R Z324 u5 5) u8 8)⟩,⟨(R u91 Z1378 91),(R Z5191 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z6572,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),(R Z7094 u71 71),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u80 Z603 80),Z4244,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨(R Z1524 u22 22),(R (R (R Z5504 u22 22) u56 56) u120 120),(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u80 Z2465 80),Z6748,(R u80 Z2465 80),(R u80 Z2465 80)⟩,⟨Z3260,Z7212,Z3260,Z3260⟩⟩,⟨⟨Z898,Z4508,Z898,Z898⟩,⟨Z1797,(R (R Z5843 u56 56) u120 120),Z1797,Z1797⟩,⟨Z2651,(R (R Z6868 u44 44) u108 108),Z2651,Z2651⟩,⟨Z3439,Z7368,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3756,(R Z7746 u98 98),(R u1 Z44 1)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z5081 u78 78),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u121 Z2109 121),Z6198,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2941 121),Z7014,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z459,Z4076,(R (R Z7819 u44 44) u108 108),Z459⟩,⟨(R u27 Z1396 27),(R (R (R Z5323 u22 22) u56 56) u120 120),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2354 u38 38),Z6611,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3158,(R Z7137 u71 71),Z3158,Z3158⟩⟩,⟨⟨(R Z668 u78 78),(R Z4322 u22 22),(R Z668 u78 78),(R Z668 u78 78)⟩,⟨(R Z1550 u78 78),Z5599,(R Z1550 u78 78),(R Z1550 u78 78)⟩,⟨Z2547,(R (R Z6772 u44 44) u108 108),Z2547,Z2547⟩,⟨(R Z3290 u56 56),Z7257,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z925,(R Z4564 u36 36),Z925,Z925⟩,⟨(R (R Z1870 u98 98) u108 108),Z5962,(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R Z2696 u120 120),(R Z6887 u71 71),(R Z2696 u120 120),(R Z2696 u120 120)⟩,⟨Z3519,Z7386,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3799,(R Z7763 u98 98),(R u65 Z118 65)⟩,⟨(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R (R Z5123 u56 56) u78 78) u120 120),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56),(R (R u24 (R (R Z1225 u8 8) u22 22) 24) u56 56)⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R Z6267 u44 44) u108 108),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),Z7033,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4138 u78 78),Z7837,(R Z508 u78 78)⟩,⟨(R u91 Z1428 91),(R (R Z5412 u56 56) u120 120),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2394,(R (R Z6644 u44 44) u108 108),Z2394,Z2394⟩,⟨Z3193,(R (R (R Z7153 u44 44) u71 71) u108 108),Z3193,Z3193⟩⟩,⟨⟨Z735,(R Z4360 u22 22),Z735,Z735⟩,⟨(R u91 Z1591 91),(R (R (R Z5713 u36 36) u56 56) u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2571,Z6805,Z2571,Z2571⟩,⟨Z3318,(R (R Z7276 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u27 Z947 27),Z4644,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1899 101),Z6007,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 Z2740 101),(R (R Z6910 u44 44) u108 108),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3575,Z7533,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3639,(R (R (R Z7690 u44 44) u98 98) u108 108),(R u1 Z15 1)⟩,⟨Z1018,Z4722,Z1018,Z1018⟩,⟨(R u37 Z1973 37),Z6072,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2819,Z6954,Z2819,Z2819⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3858,Z7785,(R u101 (R u65 Z238 65) 101)⟩,⟨Z1350,(R Z5171 u78 78),Z1350,Z1350⟩,⟨(R u37 Z2287 37),(R (R (R Z6541 u44 44) u98 98) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R Z3073 u44 44),(R Z7064 u71 71),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z567,Z4198,Z567,Z567⟩,⟨Z1501,(R Z5463 u22 22),Z1501,Z1501⟩,⟨Z2433,(R Z6734 u71 71),Z2433,Z2433⟩,⟨Z3233,Z7182,Z3233,Z3233⟩⟩,⟨⟨(R u80 Z822 80),Z4460,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R Z5775 u36 36) u56 56) u120 120),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2627,Z6855,Z2627,Z2627⟩,⟨Z3384,(R Z7353 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,Z7719,(R u65 Z32 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),Z5003,(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u72 Z2044 72),(R Z6140 u71 71),(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R u57 Z2928 57),Z7001,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u80 (R u72 Z397 72) 80),Z3891,Z7803,(R u80 (R u72 Z397 72) 80)⟩,⟨(R u91 Z1382 91),(R Z5214 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2330,Z6580,Z2330,Z2330⟩,⟨(R u57 Z3117 57),(R Z7122 u71 71),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z618,Z4252,Z618,Z618⟩,⟨Z1528,(R Z5508 u22 22),Z1528,Z1528⟩,⟨Z2475,Z6756,Z2475,Z2475⟩,⟨Z3265,(R (R Z7241 u44 44) u108 108),Z3265,Z3265⟩⟩,⟨⟨(R Z908 u22 22),Z4526,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1811,Z5850,Z1811,Z1811⟩,⟨Z2675,Z6872,Z2675,Z2675⟩,⟨Z3449,Z7373,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3762,(R (R (R Z7750 u44 44) u98 98) u108 108),(R u65 Z64 65)⟩,⟨(R u24 Z1156 24),(R (R Z5090 u22 22) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2126,(R (R Z6206 u44 44) u108 108),Z2126,Z2126⟩,⟨(R u121 Z2945 121),(R (R Z7018 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z471,Z4094,(R (R Z7823 u44 44) u108 108),Z471⟩,⟨(R u27 Z1400 27),(R Z5353 u36 36),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2369,(R (R Z6629 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3172,(R Z7141 u71 71),Z3172,Z3172⟩⟩,⟨⟨Z677,(R (R Z4330 u22 22) u36 36),Z677,Z677⟩,⟨(R u27 Z1559 27),(R (R Z5634 u56 56) u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2553,Z6776,Z2553,Z2553⟩,⟨Z3296,Z7263,Z3296,Z3296⟩⟩,⟨⟨Z929,Z4592,Z929,Z929⟩,⟨(R u37 Z1885 37),Z5968,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),(R Z6893 u71 71),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3546,Z7513,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z141,Z3814,(R Z7768 u98 98),Z141⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z5128 u36 36) u78 78),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2193 u44 44),Z6369,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2977 121),(R (R Z7043 u71 71) u98 98),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z512,(R Z4148 u78 78),Z512,Z512⟩,⟨Z1447,(R (R (R Z5427 u22 22) u56 56) u120 120),Z1447,Z1447⟩,⟨Z2404,(R (R Z6648 u44 44) u108 108),Z2404,Z2404⟩,⟨Z3197,(R (R (R Z7157 u44 44) u71 71) u108 108),Z3197,Z3197⟩⟩,⟨⟨Z744,(R Z4368 u22 22),Z744,Z744⟩,⟨(R u91 Z1598 91),Z5732,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z6835,Z2582,Z2582⟩,⟨Z3326,Z7280,Z3326,Z3326⟩⟩,⟨⟨(R u91 Z973 91),Z4662,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1904 101),Z6016,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6916,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3595,(R (R Z7539 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3645,(R Z7696 u98 98),(R u65 Z20 65)⟩,⟨Z1030,Z4730,Z1030,Z1030⟩,⟨(R u101 Z1987 101),(R (R Z6076 u44 44) u108 108),(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2830 u56 56),Z6983,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3862,Z7789,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1355,(R Z5176 u78 78),Z1355,Z1355⟩,⟨(R u37 Z2296 37),(R Z6546 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3077 u44 44),(R Z7084 u71 71),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4212,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨Z1507,(R Z5473 u22 22),Z1507,Z1507⟩,⟨Z2438,(R Z6740 u71 71),Z2438,Z2438⟩,⟨Z3245,Z7187,Z3245,Z3245⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4472,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z5785 u36 36) u56 56) u120 120),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2639,Z6859,Z2639,Z2639⟩,⟨Z3390,(R Z7358 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3721,(R Z7736 u98 98),(R u1 Z36 1)⟩,⟨Z1140,(R (R Z5038 u56 56) u120 120),Z1140,Z1140⟩,⟨(R Z2058 u120 120),(R (R (R Z6144 u44 44) u71 71) u108 108),(R Z2058 u120 120),(R Z2058 u120 120)⟩,⟨(R u121 Z2932 121),Z7005,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z429,Z4054,Z7807,Z429⟩,⟨(R u91 Z1387 91),(R Z5248 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2339,(R (R Z6602 u44 44) u108 108),Z2339,Z2339⟩,⟨(R u121 Z3137 121),(R (R Z7129 u71 71) u98 98),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z624,Z4268,Z624,Z624⟩,⟨Z1535,Z5569,Z1535,Z1535⟩,⟨(R Z2482 u108 108),Z6760,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3271,(R Z7248 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z913,Z4542,Z913,Z913⟩,⟨Z1817,(R (R Z5857 u56 56) u120 120),Z1817,Z1817⟩,⟨Z2682,Z6876,Z2682,Z2682⟩,⟨Z3467,(R (R Z7377 u44 44) u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z88,Z3776,(R Z7754 u98 98),Z88⟩,⟨Z1168,(R (R Z5099 u22 22) u78 78),Z1168,Z1168⟩,⟨(R Z2140 u44 44),Z6218,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2949 57),Z7022,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z480,Z4112,(R (R Z7827 u44 44) u108 108),Z480⟩,⟨(R u27 Z1404 27),(R Z5373 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2379 u78 78),(R (R Z6636 u44 44) u108 108),(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3176,(R (R (R Z7145 u44 44) u71 71) u108 108),Z3176,Z3176⟩⟩,⟨⟨Z681,(R Z4340 u22 22),Z681,Z681⟩,⟨(R u27 Z1570 27),Z5656,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2559,(R Z6796 u98 98),Z2559,Z2559⟩,⟨Z3306,Z7267,Z3306,Z3306⟩⟩,⟨⟨Z933,(R (R Z4608 u56 56) u120 120),Z933,Z933⟩,⟨(R u101 Z1891 101),(R Z5990 u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u37 Z2714 37),(R Z6897 u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3551,(R (R (R Z7524 u44 44) u98 98) u108 108),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3820,Z7772,(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5139 u78 78),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2211,Z6386,Z2211,Z2211⟩,⟨(R u121 Z2981 121),(R Z7047 u71 71),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4156 u78 78),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u21 Z1467 21),(R Z5436 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2412,(R (R Z6652 u44 44) u108 108),Z2412,Z2412⟩,⟨Z3201,(R Z7161 u71 71),Z3201,Z3201⟩⟩,⟨⟨(R u80 Z753 80),Z4394,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u24 Z1621 24),Z5736,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2591 u98 98),(R (R (R Z6841 u44 44) u98 98) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3341,Z7286,Z3341,Z3341⟩⟩,⟨⟨(R u91 Z982 91),Z4670,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1940 101),Z6026,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2788,Z6924,Z2788,Z2788⟩,⟨Z3602,Z7544,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3670,Z7703,(R u65 Z24 65)⟩,⟨(R Z1037 u88 88),(R Z4914 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z2009 u71 71),Z6098,(R Z2009 u71 71),(R Z2009 u71 71)⟩,⟨(R Z2853 u120 120),(R Z6992 u98 98),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z320,Z3868,Z7795,Z320⟩,⟨(R u27 Z1363 27),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u101 Z2311 101),(R Z6556 u98 98),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),(R (R (R Z7088 u44 44) u71 71) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u80 Z592 80),Z4226,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1516,(R Z5492 u22 22),Z1516,Z1516⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z6744 u71 71),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,⟨Z3252,Z7207,Z3252,Z3252⟩⟩,⟨⟨(R u65 Z866 65),(R (R Z4498 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1787 u36 36),Z5814,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2645,(R (R Z6864 u44 44) u108 108),Z2645,Z2645⟩,⟨Z3432,Z7362,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3746,(R (R (R Z7741 u44 44) u98 98) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5072 u78 78),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R u121 Z2096 121),Z6190,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2937 121),(R (R Z7009 u44 44) u108 108),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4064 u22 22),Z7814,(R u65 Z443 65)⟩,⟨(R u91 Z1391 91),Z5295,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z6606,Z2348,Z2348⟩,⟨(R u121 Z3144 121),(R (R Z7133 u71 71) u98 98),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4308,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1544,(R (R Z5583 u56 56) u120 120),Z1544,Z1544⟩,⟨(R u121 Z2516 121),Z6765,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,(R Z7252 u98 98),Z3280,Z3280⟩⟩,⟨⟨Z920,Z4550,Z920,Z920⟩,⟨(R (R Z1865 u98 98) u108 108),(R (R Z5871 u56 56) u120 120),(R (R Z1865 u98 98) u108 108),(R (R Z1865 u98 98) u108 108)⟩,⟨Z2689,Z6881,Z2689,Z2689⟩,⟨Z3508,(R (R Z7381 u44 44) u108 108),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3786,(R Z7758 u98 98),(R u1 Z100 1)⟩,⟨(R (R Z1199 u71 71) u88 88),(R Z5115 u78 78),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z6254 u98 98),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u57 Z2953 57),Z7027,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z495,(R Z4128 u78 78),(R (R Z7831 u44 44) u108 108),Z495⟩,⟨(R u91 Z1424 91),Z5401,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2386,(R (R Z6640 u44 44) u108 108),Z2386,Z2386⟩,⟨Z3186,(R Z7149 u71 71),Z3186,Z3186⟩⟩,⟨⟨Z691,(R (R (R Z4354 u22 22) u56 56) u120 120),Z691,Z691⟩,⟨(R u91 Z1584 91),(R (R Z5689 u56 56) u120 120),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2564,Z6800,Z2564,Z2564⟩,⟨(R Z3314 u120 120),(R (R Z7272 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨(R u27 Z938 27),Z4622,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u101 Z1895 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 Z2729 101),Z6906,(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3569,(R Z7529 u98 98),Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z175,Z3830,(R (R Z7776 u44 44) u108 108),Z175⟩,⟨Z1324,(R Z5147 u78 78),Z1324,Z1324⟩,⟨(R Z2220 u108 108),(R Z6496 u98 98),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z7052 u71 71),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R (R Z4174 u56 56) u78 78) u120 120),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1483,(R (R Z5444 u22 22) u36 36),Z1483,Z1483⟩,⟨Z2418,Z6714,Z2418,Z2418⟩,⟨Z3205,(R Z7166 u71 71),Z3205,Z3205⟩⟩,⟨⟨(R Z776 u71 71),Z4422,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u80 Z1644 80),(R (R Z5748 u56 56) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2600,(R Z6846 u98 98),Z2600,Z2600⟩,⟨Z3359,Z7312,Z3359,Z3359⟩⟩,⟨⟨(R u24 Z1000 24),(R (R Z4696 u56 56) u120 120),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1959 37),Z6040,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2799,Z6928,Z2799,Z2799⟩,⟨Z3616,(R (R Z7549 u44 44) u108 108),Z3616,Z3616⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35455 ok35455)
