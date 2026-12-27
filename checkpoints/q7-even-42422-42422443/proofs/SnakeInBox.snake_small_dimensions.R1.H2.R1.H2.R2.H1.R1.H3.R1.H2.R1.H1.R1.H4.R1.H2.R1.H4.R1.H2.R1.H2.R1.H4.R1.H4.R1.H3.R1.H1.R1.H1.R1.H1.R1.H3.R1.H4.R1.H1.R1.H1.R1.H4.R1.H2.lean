import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s29518 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260747) (lf 57349) (lf 57349)) (node (lf 59927477755949) (lf 8486529180390187106332) (lf 59927477755949) (lf 59927477755949)) (node (lf 1486246157188972610) (lf 129749620490291) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503584176538181550126) (lf 129754184122416) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1302663) (lf 109964250251288) (lf 1302663) (lf 1302663)) (node (lf 1564857) (lf 7084360466799689891884) (lf 1564857) (lf 1564857)) (node (lf 1549304248285167640) (lf 8117450172732132589576) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 16443547829) (lf 8191345257408394657840) (lf 16443547829) (lf 16443547829))) (node (node (lf 32437673631771) (lf 1116999922454822970) (lf 32437673631771) (lf 32437673631771)) (node (lf 35738221912093) (lf 9372081032898448162936) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657805345) (lf 8707745985290935238668) (lf 8657805345) (lf 8657805345)) (node (lf 9445872513900345000124) (lf 8781641079862801956934) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2214846493) (lf 7895981166252251250712) (lf 2214846493) (lf 2214846493)) (node (lf 106115691421857) (lf 13154803780) (lf 106115691421857) (lf 106115691421857)) (node (lf 1621361843598295080) (lf 8707908122574102265882) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3162395))) (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 12819243183) (lf 1080969474288910366) (lf 12819243183) (lf 12819243183)) (node (lf 6376005711) (lf 1153057309863182440) (lf 6376005711) (lf 6376005711)) (node (lf 141303419363565) (lf 129755526299716) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1269907) (lf 109964250300446) (lf 1269907) (lf 1269907)) (node (lf 3825639465) (lf 9150548925446248644652) (lf 3825639465) (lf 3825639465)) (node (lf 9224371956933029675162) (lf 8781641045777941495816) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410315284712) (lf 8560181066288524214332) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 33537319477275) (lf 16107765955) (lf 33537319477275) (lf 33537319477275)) (node (lf 103916399665309) (lf 1153057303420731400) (lf 103916399665309) (lf 103916399665309)) (node (lf 64328745951333) (lf 8191345237617185357836) (lf 64328745951333) (lf 64328745951333)) (node (lf 9445881521099734106302) (lf 1153042459476590672) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1335331) (lf 131954818351128) (lf 1335331) (lf 1335331)) (node (lf 9445602263833815416992) (lf 15972810803) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 128108474212521) (lf 8781442900588476366880) (lf 128108474212521) (lf 128108474212521)) (lf 3195179))) (node (node (node (lf 1543577607) (lf 3285391) (lf 1543577607) (lf 1543577607)) (node (lf 132503030849705) (lf 9297933724652820332584) (lf 132503030849705) (lf 132503030849705)) (node (lf 51132995625029) (lf 7305604282303086018568) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007715) (lf 122060555403356) (lf 1007715) (lf 1007715))) (node (node (lf 14295670941) (lf 1144021519011135528) (lf 14295670941) (lf 14295670941)) (node (lf 12416524441) (lf 9150422829054728552500) (lf 12416524441) (lf 12416524441)) (node (lf 1135028616763703452) (lf 7231844329804901122060) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 17114816699) (lf 8707755023276515573828) (lf 17114816699) (lf 17114816699))) (node (node (lf 14832345243) (lf 131956831969382) (lf 14832345243) (lf 14832345243)) (node (lf 9298023808194401697964) (lf 846761400327438362) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1099008067021611234) (lf 107762474844186) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304359002353) (lf 8781713149551467921500) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 15503515783) (lf 9150296715071022415900) (lf 15503515783) (lf 15503515783)) (node (lf 7822338331541218279556) (lf 990895278289027123) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846282987) (lf 8117459193125526880288) (lf 16846282987) (lf 16846282987)) (lf 3506485))) (node (node (node (lf 1188972292462395396) (lf 3219847) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 417811) (lf 9371810772940340330536) (lf 417811) (lf 417811)) (node (lf 122609976533143) (lf 96766150443016) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121131109) (lf 7305793455477668479024) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429642899) (lf 131954482987054) (lf 14429642899) (lf 14429642899)) (node (lf 1126003273486450842) (lf 9298276011418640646208) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144036915530088606) (lf 127552744914956) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 141304224768189) (lf 8781650085962545086532) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 10551960982613844549654) (lf 8486204919017992585240) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 12953575583) (lf 1112497970349654048) (lf 12953575583) (lf 12953575583)) (node (lf 128108608413863) (lf 9445615755937240875034) (lf 128108608413863) (lf 128108608413863)) (lf 3227907)) (node (node (lf 8560118009301034123400) (lf 9150359765465805717532) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128106595147973) (lf 108863664291910) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104396091565) (lf 9445723845626832846880) (lf 139104396091565) (lf 139104396091565)) (lf 3408193)))) (node (node (node (node (lf 155655) (lf 3211601) (lf 155655) (lf 155655)) (node (lf 130304007577741) (lf 1144046257217454108) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794243) (lf 130849266335795) (lf 1794243) (lf 1794243)) (node (lf 132507192058031) (lf 108864268189756) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1155209) (lf 1135014318682636312) (lf 1155209) (lf 1155209)) (node (lf 1564851) (lf 1080966176693501996) (lf 1564851) (lf 1564851)) (node (lf 6376087635) (lf 891787498379329544) (lf 6376087635) (lf 6376087635)) (node (lf 1040503) (lf 8707863098672456384560) (lf 1040503) (lf 1040503))) (node (node (lf 10404369013426501156891) (lf 954870336271843392) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 68723570810925) (lf 806221308240166920) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657707041) (lf 8117459182130410602508) (lf 8657707041) (lf 8657707041)) (node (lf 2089087) (lf 8781650087062056714310) (lf 2089087) (lf 2089087))) (node (node (lf 4362346525) (lf 6862972505321892069400) (lf 4362346525) (lf 4362346525)) (node (lf 106115557171361) (lf 655411) (lf 106115557171361) (lf 106115557171361)) (node (lf 128108608659625) (lf 107762877497376) (lf 128108608659625) (lf 128108608659625)) (lf 3326235))) (node (node (node (lf 1597603) (lf 3457383) (lf 1597603) (lf 1597603)) (node (lf 1071961176731410598) (lf 9298194927933650157598) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 7449862223) (lf 76974940848136) (lf 7449862223) (lf 7449862223)) (node (lf 141303419363505) (lf 120959567364166) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161240211) (lf 1144021518340046878) (lf 14161240211) (lf 14161240211)) (node (lf 4362543129) (lf 1117024660526923820) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 9445777875628221857800) (lf 8389369941) (lf 8389369941)) (node (lf 1153058410315186360) (lf 990895278289190972) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 51131384569883) (lf 963886881576763476) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021021) (lf 16577036300) (lf 139100906021021) (lf 139100906021021)) (node (lf 13134604257418583777378) (lf 9445723834631716569100) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 70927023841401) (lf 1153043558988234832) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 124256760676515) (lf 9150539907251877609496) (lf 124256760676515) (lf 124256760676515)) (node (lf 1614019) (lf 846773490995847216) (lf 1614019) (lf 1614019)) (node (lf 136904835670185) (lf 8191201133424225517600) (lf 136904835670185) (lf 136904835670185)) (lf 3326251))) (node (node (node (lf 1122439) (lf 3391859) (lf 1122439) (lf 1122439)) (node (lf 11879686313) (lf 7084360464600666636328) (lf 11879686313) (lf 11879686313)) (node (lf 14295916741) (lf 8781343808202534502408) (lf 14295916741) (lf 14295916741)) (node (lf 2056437) (lf 140752253354076) (lf 2056437) (lf 2056437))) (node (node (lf 954862087250788484) (lf 878307491996762156) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 4228358203) (lf 1080969476167958586) (lf 4228358203) (lf 4228358203)) (node (lf 1826911) (lf 8191075021639542636556) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 999906875724660804) (lf 2072701) (lf 2072701))) (node (node (lf 14832378013) (lf 136355549569144) (lf 14832378013) (lf 14832378013)) (node (lf 9298023808193998979228) (lf 84670381948954) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1099008067021611204) (lf 122056126218266) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 141304358904001) (lf 8781713150650979549278) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 31339370061833) (lf 6862945485923151052828) (lf 31339370061833) (lf 31339370061833)) (node (lf 1630279) (lf 107764152664132) (lf 1630279) (lf 1630279)) (node (lf 1639378441399517284) (lf 8781541979780278698016) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3424567))) (node (node (node (lf 13490135177) (lf 3473789) (lf 13490135177) (lf 13490135177)) (node (lf 1466515) (lf 7896161319033439420456) (lf 1466515) (lf 1466515)) (node (lf 1108007568553853078) (lf 9127460872) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389566517) (lf 8707746005082144538672) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 878304193998700596) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 1117010368754810966) (lf 35738222026797) (lf 35738222026797)) (node (lf 6376103969) (lf 6936768482219049484300) (lf 6376103969) (lf 6376103969)) (node (lf 141304224719085) (lf 8781713136357328388164) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12819112095) (lf 7084261376612771282968) (lf 12819112095) (lf 12819112095)) (node (lf 17114325179) (lf 135800424103968) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 8560181047596826542106) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 1342130966160048162) (lf 7084360458003596869660) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 127556839325892) (lf 1112519963132674118) (lf 127556839325892) (lf 127556839325892)) (node (lf 9298240007368016167116) (lf 8707908125872637149216) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3178821)))) (node (node (node (node (lf 548883) (lf 3342681) (lf 548883) (lf 548883)) (node (lf 129754184654988) (lf 9150359766565317345310) (lf 129754184654988) (lf 129754184654988)) (node (lf 14832738501) (lf 140746079264848) (lf 14832738501) (lf 14832738501)) (node (lf 140203773485231) (lf 129754989428796) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1450121) (lf 878307490923020316) (lf 1450121) (lf 1450121)) (node (lf 1564823) (lf 1080969475228434476) (lf 1564823) (lf 1564823)) (node (lf 14832853203) (lf 8781541966586139164680) (lf 14832853203) (lf 14832853203)) (node (lf 2023655) (lf 882808886426894396) (lf 2023655) (lf 2023655))) (node (node (lf 120409073901723) (lf 131954483134528) (lf 120409073901723) (lf 120409073901723)) (node (lf 95509714830349899919687724) (lf 16577003528) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 15369789603) (lf 8781541968785162420236) (lf 15369789603) (lf 15369789603)) (node (lf 141304358985967) (lf 9445777909713082318918) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 10805829785) (lf 8486313005409049673752) (lf 10805829785) (lf 10805829785)) (node (lf 141300197728417) (lf 14764703795) (lf 141300197728417) (lf 141300197728417)) (node (lf 136904835915977) (lf 122056528871456) (lf 136904835915977) (lf 136904835915977)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (node (lf 35737416622121) (lf 7084324435803647606824) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150867) (lf 8117197971152999383048) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 130855172161606) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295474323) (lf 878307491728326696) (lf 14295474323) (lf 14295474323)) (node (lf 8120639513) (lf 900825490267832366) (lf 8120639513) (lf 8120639513)) (node (lf 12839492372788973043740) (lf 84671790792716) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389615675) (lf 1071960072789819452) (lf 8389615675) (lf 8389615675))) (node (node (lf 51131384569869) (lf 1117010368419266646) (lf 51131384569869) (lf 51131384569869)) (node (lf 106115557073053) (lf 98415686582284) (lf 106115557073053) (lf 106115557073053)) (node (lf 130307766132963) (lf 9445777877827245113356) (lf 130307766132963) (lf 130307766132963)) (node (lf 70927023808577) (lf 1153051255569743952) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 11342766243) (lf 9298185917435860516888) (lf 11342766243) (lf 11342766243)) (node (lf 1613893) (lf 96762392371248) (lf 1613893) (lf 1613893)) (node (lf 893035) (lf 882793493264105504) (lf 893035) (lf 893035)) (lf 3244337))) (node (node (node (lf 1237127) (lf 3252619) (lf 1237127) (lf 1237127)) (node (lf 12953460905) (lf 7084387486198430908456) (lf 12953460905) (lf 12953460905)) (node (lf 16443416773) (lf 7305631303900850290696) (lf 16443416773) (lf 16443416773)) (node (lf 2056439) (lf 140752387571806) (lf 2056439) (lf 2056439))) (node (node (lf 2080579607) (lf 131954482970668) (lf 2080579607) (lf 2080579607)) (node (lf 8254906427) (lf 9150620990736868098106) (lf 8254906427) (lf 8254906427)) (node (lf 140202699612375) (lf 9445453618654073847820) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889361469) (lf 1153029265336959044) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12684861581) (lf 1144050657881211000) (lf 12684861581) (lf 12684861581)) (node (lf 8523358271) (lf 10737836064) (lf 8523358271) (lf 8523358271)) (node (lf 61029808136231) (lf 792718202181648410) (lf 61029808136231) (lf 61029808136231)) (node (lf 141303956250817) (lf 9445804952201567518828) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 128104984289447) (lf 1080956280014962716) (lf 128104984289447) (lf 128104984289447)) (node (lf 12027736550504384708614) (lf 1044942877702815812) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1639378441399468076) (lf 1044923081460154400) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3359035))) (node (node (node (lf 147336437276676) (lf 3408255) (lf 147336437276676) (lf 147336437276676)) (node (lf 12685090997) (lf 1080990365681238056) (lf 12685090997) (lf 12685090997)) (node (lf 5839167513) (lf 129751499767816) (lf 5839167513) (lf 5839167513)) (node (lf 16980582645) (lf 8191246178216592326704) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410057) (lf 131954483036212) (lf 3825410057) (lf 3825410057)) (node (lf 33539064504349) (lf 1080990369707769956) (lf 33539064504349) (lf 33539064504349)) (node (lf 8657821777) (lf 7231970430594467725324) (lf 8657821777) (lf 8657821777)) (node (lf 141304224653501) (lf 999907975236288582) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12819095707) (lf 6346436649659320827928) (lf 12819095707) (lf 12819095707)) (node (lf 35738356260913) (lf 999887084515123232) (lf 35738356260913) (lf 35738356260913)) (node (lf 1908841) (lf 990876586591518746) (lf 1908841) (lf 1908841)) (lf 3293449)) (node (node (lf 1417261) (lf 7084387479601361141788) (lf 1417261) (lf 1417261)) (node (lf 127556839325832) (lf 135804450734160) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298226494919463764140) (lf 9445804910420125663264) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 1433647) (lf 9150395795362336374814) (lf 1433647) (lf 1433647)) (node (lf 14832738445) (lf 1071977664975962163) (lf 14832738445) (lf 14832738445)) (node (lf 1144046262788374702) (lf 13153992772) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 11879587981) (lf 131954482839580) (lf 11879587981) (lf 11879587981)) (node (lf 2023575) (lf 1117002670294368300) (lf 2023575) (lf 2023575)) (node (lf 16846151899) (lf 1062924286098538504) (lf 16846151899) (lf 16846151899)) (node (lf 113643749955258445950943288) (lf 9445615774628938547260) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 981886983818403986) (lf 116561655914580) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 106115557187765) (lf 990890333439754248) (lf 106115557187765) (lf 106115557187765)) (node (lf 8634112179769926238370) (lf 1044912086343876620) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304358756543) (lf 999920069864292432) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 106113677893785) (lf 1080966175351324696) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595545776) (lf 15570108467) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132506789388489) (lf 140748226822176) (lf 132506789388489) (lf 132506789388489)) (lf 3375401))) (node (node (node (lf 1155205) (lf 3309933) (lf 1155205) (lf 1155205)) (node (lf 1369129474381430828) (lf 8412490009113151242280) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14698569875) (lf 8781280757807751200776) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011597586608) (lf 15570108496) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12147957893) (lf 1035935127954047016) (lf 12147957893) (lf 12147957893)) (node (lf 16711622837) (lf 9298194936729743179822) (lf 16711622837) (lf 16711622837)) (node (lf 121510330736797) (lf 8559982881516640485388) (lf 121510330736797) (lf 121510330736797)) (node (lf 16980599003) (lf 891820483728162884) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914654638235) (lf 131956697751652) (lf 103914654638235) (lf 103914654638235)) (node (lf 139100905971885) (lf 10335182874) (lf 139100905971885) (lf 139100905971885)) (node (lf 130307766132933) (lf 720660608143589402) (lf 130307766132933) (lf 130307766132933)) (node (lf 8658067521) (lf 8781650099156684619868) (lf 8658067521) (lf 8658067521))) (node (node (lf 11745419427) (lf 6641539521041959993372) (lf 11745419427) (lf 11745419427)) (node (lf 117111747322053) (lf 882808893070671932) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040960235) (lf 8707745996286051516448) (lf 16040960235) (lf 16040960235)) (lf 3375413))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 900825489865179176) (lf 1466419) (lf 1466419)) (node (lf 6376054855) (lf 8560009900915381501960) (lf 6376054855) (lf 6376054855)) (node (lf 1859795) (lf 130857722298476) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 878304193596047406) (lf 10268893331) (lf 10268893331)) (node (lf 855787295844221082) (lf 8486466149786613104704) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 139652943790294) (lf 108861046964236) (lf 139652943790294) (lf 139652943790294)) (node (lf 114852675792889672658288700) (lf 8781641078763290329156) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615939724) (lf 6346382606463792283672) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341871) (lf 792721498770374688) (lf 8523341871) (lf 8523341871)) (node (lf 131407277777123) (lf 8560136011600552755226) (lf 131407277777123) (lf 131407277777123)) (lf 1157564759124345024)) (node (node (lf 828759099802173576) (lf 6862963500321660567580) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 963880284776317062) (lf 1112519962998456388) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 130307900350637) (lf 8191345248612301635616) (lf 130307900350637) (lf 130307900350637)) (lf 3277117))) (node (node (node (lf 11610988677) (lf 3277185) (lf 11610988677) (lf 11610988677)) (node (lf 417831) (lf 9298275998224501112872) (lf 417831) (lf 417831)) (node (lf 991317) (lf 7305757404690416893960) (lf 991317) (lf 991317)) (node (lf 16980549861) (lf 999895880608383024) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 878307492936286266) (lf 12416458905) (lf 12416458905)) (node (lf 68723570860061) (lf 9298276032309361573990) (lf 68723570860061) (lf 68723570860061)) (node (lf 1056861) (lf 882782498147827724) (lf 1056861) (lf 1056861)) (node (lf 139104664395965) (lf 1153030364848586822) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 8191210140627843104918) (lf 8486258962213521129496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862567457) (lf 16577331248) (lf 70922862567457) (lf 70922862567457)) (node (lf 66527500738601) (lf 1071941381092147226) (lf 66527500738601) (lf 66527500738601)) (lf 3244301)) (node (node (lf 4094009357) (lf 9298023790048298139676) (lf 4094009357) (lf 4094009357)) (node (lf 876623) (lf 135804584968272) (lf 876623) (lf 876623)) (node (lf 13503584176538450182222) (lf 11811815472) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293511))))) (node (node (node (node (node (lf 155653) (lf 3293515) (lf 155653) (lf 155653)) (node (lf 59926672416781) (lf 9150620974244193681436) (lf 59926672416781) (lf 59926672416781)) (node (lf 1679555) (lf 129754385449040) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 130853695766576) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433735) (lf 954870333587488792) (lf 1433735) (lf 1433735)) (node (lf 1515687) (lf 1080962878158569516) (lf 1515687) (lf 1515687)) (node (lf 1794139) (lf 8191237149027105013768) (lf 1794139) (lf 1794139)) (node (lf 16443416757) (lf 8781641067768174051376) (lf 16443416757) (lf 16443416757))) (node (node (lf 50031738724379) (lf 1135014320964337722) (lf 50031738724379) (lf 50031738724379)) (node (lf 68723839311917) (lf 98415686901772) (lf 68723839311917) (lf 68723839311917)) (node (lf 1056849) (lf 8781532961585907662860) (lf 1056849) (lf 1056849)) (node (lf 9445872513899808129212) (lf 9445723866517553774662) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 2214846489) (lf 1080958478769815576) (lf 2214846489) (lf 2214846489)) (node (lf 141300197744817) (lf 16577495108) (lf 141300197744817) (lf 141300197744817)) (node (lf 132506789404901) (lf 8781713113267584204826) (lf 132506789404901) (lf 132506789404901)) (lf 3195163))) (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 16040468655) (lf 131954818400286) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 1153057310265835630) (lf 7449747535) (lf 7449747535)) (node (lf 132507192107185) (lf 130855037943876) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1728659) (lf 963877533244899358) (lf 1728659) (lf 1728659)) (node (lf 3825639449) (lf 9371909854331165917228) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 9445723832432693313544) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360888) (lf 8707755018878469062716) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51129505521691) (lf 136352865214584) (lf 51129505521691) (lf 51129505521691)) (node (lf 139100906021045) (lf 806232303625043980) (lf 139100906021045) (lf 139100906021045)) (node (lf 59930430971973) (lf 8560280119092047478796) (lf 59930430971973) (lf 59930430971973)) (node (lf 9445881521099733975230) (lf 1044957166320730192) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 319523) (lf 1117002668952191000) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 15973376110) (lf 1597507) (lf 1597507)) (node (lf 136905372803273) (lf 7231970441589584003104) (lf 136905372803273) (lf 136905372803273)) (lf 3244331))) (node (node (node (lf 2617319431) (lf 3309935) (lf 2617319431) (lf 2617319431)) (node (lf 12953460911) (lf 9371720700947792756776) (lf 12953460911) (lf 12953460911)) (node (lf 6241820741) (lf 693629114774667272) (lf 6241820741) (lf 6241820741)) (node (lf 1007667) (lf 127558113624156) (lf 1007667) (lf 1007667))) (node (node (lf 810733705035399300) (lf 878297596391964716) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16711622825) (lf 9297996781644673400884) (lf 16711622825) (lf 16711622825)) (node (lf 1135028616763637916) (lf 7305631306099873546252) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 16846250171) (lf 8781541999571487998020) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914386186381) (lf 1117019164512288870) (lf 103914386186381) (lf 103914386186381)) (node (lf 9298023808194401697948) (lf 1112496870435356698) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1062977070778040516) (lf 108861986488346) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 141304359002305) (lf 9445795936206219739228) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8486285992611741450374) (lf 9297870667660967264284) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 999902477677985843) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1126030764565946594) (lf 8191246169420499304480) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3522869))) (node (node (node (lf 1188972293469052934) (lf 3375485) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 1482931) (lf 131954818482216) (lf 1482931) (lf 1482931)) (node (lf 1108007568553951430) (lf 103363220307976) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131061) (lf 882802289357127728) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429708439) (lf 1116999921649516590) (lf 14429708439) (lf 14429708439)) (node (lf 1126004372998078618) (lf 9372062987713613070400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 778333) (lf 129751768203276) (lf 778333) (lf 778333)) (node (lf 139105067180253) (lf 9445732872617296904260) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10805829787) (lf 6198817661073102192664) (lf 10805829787) (lf 10805829787)) (node (lf 17114341567) (lf 87966299349024) (lf 17114341567) (lf 17114341567)) (node (lf 131407143526599) (lf 891797393983979546) (lf 131407143526599) (lf 131407143526599)) (lf 3252619)) (node (node (lf 1044936280432255112) (lf 9297933718055750565916) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 110514274869385) (lf 108859637760070) (lf 110514274869385) (lf 110514274869385)) (node (lf 132507057627309) (lf 8560289137286418513952) (lf 132507057627309) (lf 132507057627309)) (lf 3440961)))) (node (node (node (node (lf 286727) (lf 3244369) (lf 286727) (lf 286727)) (node (lf 130304812884109) (lf 6346436652957855711262) (lf 130304812884109) (lf 130304812884109)) (node (lf 1925315) (lf 135805658841168) (lf 1925315) (lf 1925315)) (node (lf 140203907735727) (lf 12617121852) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1319053) (lf 878294296783290396) (lf 1319053) (lf 1319053)) (node (lf 1466535) (lf 9150422824656682041388) (lf 1466535) (lf 1466535)) (node (lf 6376087579) (lf 8117459179931387346952) (lf 6376087579) (lf 6376087579)) (node (lf 974951) (lf 8781650074967428808752) (lf 974951) (lf 974951))) (node (node (lf 10404369013426366930962) (lf 963877535526600768) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723570810909) (lf 1112466082901360648) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 8191246158425383026700) (lf 6913040483) (lf 6913040483)) (node (lf 115457138711704186634616894) (lf 9445732873716808532038) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4362346521) (lf 6862999526919656341528) (lf 4362346521) (lf 4362346521)) (node (lf 141300197728441) (lf 1466448) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803303) (lf 108862389141536) (lf 136905372803303) (lf 136905372803303)) (lf 3375389))) (node (node (node (lf 873787397950718084) (lf 3539303) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1450033) (lf 9298275992726942973982) (lf 1450033) (lf 1450033)) (node (lf 22549241934) (lf 6936606350433440595976) (lf 22549241934) (lf 22549241934)) (node (lf 141303419347177) (lf 122059079008326) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 12147957907) (lf 878296496611885096) (lf 12147957907) (lf 12147957907)) (node (lf 8120705081) (lf 9298276000423524368428) (lf 8120705081) (lf 8120705081)) (node (lf 6241820701) (lf 8781713103371979554824) (lf 6241820701) (lf 6241820701)) (node (lf 2056315) (lf 999902477678149692) (lf 2056315) (lf 2056315))) (node (node (lf 33537319477261) (lf 1117009268907638868) (lf 33537319477261) (lf 33537319477261)) (node (lf 106115557138605) (lf 806241099718197260) (lf 106115557138605) (lf 106115557138605)) (node (lf 13134568226422340206660) (lf 8707863078881247084556) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 8658083965) (lf 1062977062656868432) (lf 8658083965) (lf 8658083965))) (node (node (lf 3154452519) (lf 9150548914451132366872) (lf 3154452519) (lf 3154452519)) (node (lf 1630403) (lf 882803945067020336) (lf 1630403) (lf 1630403)) (node (lf 9150666052579048063144) (lf 8560136014899087638560) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408175))) (node (node (node (lf 10134560903) (lf 3473779) (lf 10134560903) (lf 10134560903)) (node (lf 12953460909) (lf 8486313014205142695976) (lf 12953460909) (lf 12953460909)) (node (lf 134705007206597) (lf 87970057289736) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007267) (lf 127558247841886) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519223940) (lf 109964250415148) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 4094124059) (lf 9298023806540972556346) (lf 4094124059) (lf 4094124059)) (node (lf 8523604055) (lf 8560009903114404757516) (lf 8523604055) (lf 8523604055)) (node (lf 70926889558125) (lf 1044942872669454404) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 103914654638221) (lf 138554572824700) (lf 103914654638221) (lf 103914654638221)) (node (lf 4362592315) (lf 990876586591281178) (lf 4362592315) (lf 4362592315)) (node (lf 1892455) (lf 127553684439066) (lf 1892455) (lf 1892455)) (node (lf 141304224751857) (lf 9445804944504986124382) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 57727649128457) (lf 900812294920142876) (lf 57727649128457) (lf 57727649128457)) (node (lf 12027736550504854511682) (lf 999906875724562483) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1639370194860933164) (lf 9445624766435030515744) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3473719))) (node (node (node (lf 13490266249) (lf 3539325) (lf 13490266249) (lf 13490266249)) (node (lf 1482805) (lf 9298113868637915480104) (lf 1482805) (lf 1482805)) (node (lf 9076798001593970114710) (lf 120955406614536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564565) (lf 8781532981377116962864) (lf 7852564565) (lf 7852564565))) (node (node (lf 18143619768329) (lf 878307492533633076) (lf 18143619768329) (lf 18143619768329)) (node (lf 35738222026781) (lf 139654084493438) (lf 35738222026781) (lf 35738222026781)) (node (lf 778321) (lf 7231916387398939181068) (lf 778321) (lf 778321)) (node (lf 141304224719069) (lf 9445795923012080205892) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14966595743) (lf 8412426949922274918424) (lf 14966595743) (lf 14966595743)) (node (lf 17114325167) (lf 990879885126164512) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 8707755000186771390490) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3178761)) (node (node (lf 1342130966965370924) (lf 7896017197248293535772) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 110514207752328) (lf 1153030368271532102) (lf 110514207752328) (lf 110514207752328)) (node (lf 9298240007368016167084) (lf 8781695102167609573408) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3195205)))) (node (node (node (node (lf 548899) (lf 3490139) (lf 548899) (lf 548899)) (node (lf 1062952877965025420) (lf 9371720695450234617886) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906480325) (lf 140754065293392) (lf 15906480325) (lf 15906480325)) (node (lf 140203773452463) (lf 130854501072956) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1450145) (lf 109964250284060) (lf 1450145) (lf 1450145)) (node (lf 2023615) (lf 9298023798844391161900) (lf 2023615) (lf 2023615)) (node (lf 16846135515) (lf 9445624753240890982408) (lf 16846135515) (lf 16846135515)) (node (lf 2023639) (lf 8117450201319434911804) (lf 2023639) (lf 2023639))) (node (node (lf 837756402579759250) (lf 1116999922857476160) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 95509714830349899919622172) (lf 882803942382665736) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15772475619) (lf 9445624755439914237964) (lf 15772475619) (lf 15772475619)) (node (lf 141304358985951) (lf 8781713137456840015942) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 106113677910169) (lf 7896044216647034552344) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197695665) (lf 14765416540) (lf 141300197695665) (lf 141300197695665)) (node (lf 136904835915945) (lf 127554087092256) (lf 136904835915945) (lf 136904835915945)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3195245) (lf 4630618117) (lf 4630618117)) (node (lf 35737416605737) (lf 900814494748737576) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 8190984947447971807240) (lf 14698586323) (lf 14698586323)) (node (lf 1085498367919587504) (lf 140750776959046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14295670931) (lf 109964250382376) (lf 14295670931) (lf 14295670931)) (node (lf 12953526453) (lf 1144024268192858158) (lf 12953526453) (lf 12953526453)) (node (lf 139103053766869) (lf 7231817308207136849932) (lf 139103053766869) (lf 139103053766869)) (node (lf 8523833435) (lf 1153024867290447932) (lf 8523833435) (lf 8523833435))) (node (node (lf 10478164998020239958042) (lf 1135024766928781398) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 139101174472877) (lf 999876091076919308) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108474425541) (lf 87971265249306) (lf 128108474425541) (lf 128108474425541)) (node (lf 8658083905) (lf 1153052355081388112) (lf 8658083905) (lf 8658083905))) (node (node (lf 11745435815) (lf 9150620972045170425880) (lf 11745435815) (lf 11745435815)) (node (lf 1459212463387459588) (lf 98418102501424) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7449960547) (lf 8117450185926272122912) (lf 7449960547) (lf 7449960547)) (lf 3260721))) (node (node (node (lf 1368199) (lf 3375481) (lf 1368199) (lf 1368199)) (node (lf 132504104607913) (lf 900822191330246696) (lf 132504104607913) (lf 132504104607913)) (node (lf 1098999269653364932) (lf 720650712538939400) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2056419) (lf 129757942218856) (lf 2056419) (lf 2056419))) (node (node (lf 1677910023) (lf 1116999921515298860) (lf 1677910023) (lf 1677910023)) (node (lf 8254873627) (lf 1144024269400817728) (lf 8254873627) (lf 8254873627)) (node (lf 122610245099679) (lf 96766418878476) (lf 122610245099679) (lf 122610245099679)) (node (lf 68726792364093) (lf 8191345268403510935620) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14832345229) (lf 1144052856904466556) (lf 14832345229) (lf 14832345229)) (node (lf 4228341807) (lf 12013797408) (lf 4228341807) (lf 4228341807)) (node (lf 108203214782563847118798886) (lf 7231970438291049119770) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 1157564759124410608)) (node (node (lf 128104447402121) (lf 9150341751067296202780) (lf 128104447402121) (lf 128104447402121)) (node (lf 127008023060679) (lf 1112516664463523908) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057873125) (lf 1062937480238071840) (lf 132507057873125) (lf 132507057873125)) (lf 3506491))) (node (node (node (lf 147337511018500) (lf 3441023) (lf 147337511018500) (lf 147337511018500)) (node (lf 1098981675520925874) (lf 9150620980841263448104) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 991319) (lf 130851011411976) (lf 991319) (lf 991319)) (node (lf 16712114405) (lf 8707755012281399296048) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780631) (lf 1116999922052169780) (lf 10805780631) (lf 10805780631)) (node (lf 68723570860085) (lf 9150621013826612281444) (lf 68723570860085) (lf 68723570860085)) (node (lf 6376005665) (lf 7305757406889440149516) (lf 6376005665) (lf 6376005665)) (node (lf 141304224522429) (lf 1044943972181082182) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14966579355) (lf 6641584554839210524696) (lf 14966579355) (lf 14966579355)) (node (lf 35738222010417) (lf 1071944679626792992) (lf 35738222010417) (lf 35738222010417)) (node (lf 66527500755045) (lf 999883785980477466) (lf 66527500755045) (lf 66527500755045)) (lf 3326217)) (node (node (lf 4094042157) (lf 900822190524940316) (lf 4094042157) (lf 4094042157)) (node (lf 127556839309448) (lf 122052099571763) (lf 127556839309448) (lf 127556839309448)) (node (lf 9298240007367613317292) (lf 103365904662576) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3162439)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 4228259887) (lf 9297969747952281223198) (lf 4228259887) (lf 4228259887)) (node (lf 15906480269) (lf 1153042459476590643) (lf 15906480269) (lf 15906480269)) (node (lf 1144046262788341934) (lf 120959433146436) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 96767761809544) (lf 1116999920441557020) (lf 96767761809544) (lf 96767761809544)) (node (lf 9076653869361316282518) (lf 7896161321232462676012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14967070875) (lf 1152996279988125704) (lf 14967070875) (lf 14967070875)) (node (lf 141303956283625) (lf 891816085681651772) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 981886983952621714) (lf 117661167542358) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 106115557187757) (lf 1044933528968298504) (lf 106115557187757) (lf 106115557187757)) (node (lf 1876069) (lf 1062926485121794060) (lf 1876069) (lf 1876069)) (node (lf 140204578824415) (lf 1044956066809086032) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 12953329821) (lf 9150422813661565763608) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933595545760) (lf 15570722920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 132506789388457) (lf 7231916398394055458848) (lf 132506789388457) (lf 132506789388457)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 1369129474381414440) (lf 8486276985408123666472) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8043744303020015894674) (lf 9445363544462503018504) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 974965) (lf 15838576720) (lf 974965) (lf 974965))) (node (node (lf 14295441541) (lf 131954482937896) (lf 14295441541) (lf 14295441541)) (node (lf 12953526441) (lf 7084387492795500675124) (lf 12953526441) (lf 12953526441)) (node (lf 139103053717661) (lf 8707556834106585333772) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980598971) (lf 8117459212916736180292) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506840682651) (lf 1117018065000661092) (lf 121506840682651) (lf 121506840682651)) (node (lf 139100905971869) (lf 12013748250) (lf 139100905971869) (lf 139100905971869)) (node (lf 134705812644037) (lf 8117288053041151606810) (lf 134705812644037) (lf 134705812644037)) (node (lf 8658034753) (lf 9445732885811436437596) (lf 8658034753) (lf 8658034753))) (node (node (lf 15503515811) (lf 6862900449926877265948) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 1112497972228702268) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726115) (lf 8781532972581023940640) (lf 15906726115) (lf 15906726115)) (lf 3391797))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 434227) (lf 1080969474959999016) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 8707583853505326350344) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 140753327095916) (lf 1728691) (lf 1728691))) (node (node (lf 10671562903) (lf 878307492130979886) (lf 10671562903) (lf 10671562903)) (node (lf 1126004373065261234) (lf 1117024661869101120) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 122610177982622) (lf 9395896332) (lf 122610177982622) (lf 122610177982622)) (node (lf 114852565098911132447113276) (lf 9445723865418042146884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1302559) (lf 6862891440528599253016) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 846764694902824992) (lf 8523341855) (lf 8523341855)) (node (lf 128108608643271) (lf 882790194729222170) (lf 128108608643271) (lf 128108608643271)) (lf 1157564758855909568)) (node (node (lf 1044936280432255142) (lf 7084324429206577840156) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 1035937878814244998) (lf 1153029268759904324) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139104127639725) (lf 8560280130087163756576) (lf 139104127639725) (lf 139104127639725)) (lf 3309885))) (node (node (node (lf 11611119757) (lf 878296495538143256) (lf 11611119757) (lf 11611119757)) (node (lf 417815) (lf 9372080988917983051816) (lf 417815) (lf 417815)) (node (lf 696345) (lf 846751502105542664) (lf 696345) (lf 696345)) (node (lf 16980549845) (lf 1044931877553176624) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393353) (lf 109964250529850) (lf 12416393353) (lf 12416393353)) (node (lf 35738221977645) (lf 1135043461646352504) (lf 35738221977645) (lf 35738221977645)) (node (lf 761889) (lf 8117450174931155845132) (lf 761889) (lf 761889)) (node (lf 139104127525053) (lf 8191345269503022563398) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1318945) (lf 9150341748868272947224) (lf 1318945) (lf 1318945)) (node (lf 70922862469153) (lf 12616958003) (lf 70922862469153) (lf 70922862469153)) (node (lf 1621361843598311524) (lf 1153006175592775706) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3260685)) (node (node (lf 7315365933) (lf 963880281889751068) (lf 7315365933) (lf 7315365933)) (node (lf 745539) (lf 127550328799283) (lf 745539) (lf 745539)) (node (lf 13503584176538450182190) (lf 120958090969136) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3342663))))) (node (node (node (node (node (lf 286725) (lf 3342667) (lf 286725) (lf 286725)) (node (lf 59927477723149) (lf 9298194926834138529820) (lf 59927477723149) (lf 59927477723149)) (node (lf 1794253) (lf 129750358917200) (lf 1794253) (lf 1794253)) (node (lf 132507192090799) (lf 140749300564016) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433759) (lf 963877532842246168) (lf 1433759) (lf 1433759)) (node (lf 1515671) (lf 9297969755648862617644) (lf 1515671) (lf 1515671)) (node (lf 6376104027) (lf 8781532959386884407304) (lf 6376104027) (lf 6376104027)) (node (lf 9298276040562678857908) (lf 9445723854422925869104) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10404224882845128286226) (lf 1144021520219095098) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723839311901) (lf 1466487) (lf 68723839311901) (lf 68723839311901)) (node (lf 663585) (lf 9445615748240659480588) (lf 663585) (lf 663585)) (node (lf 9335178535360133824700) (lf 8560289158177139441734) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 4362346527) (lf 9150359763266782461976) (lf 4362346527) (lf 4362346527)) (node (lf 141300197744801) (lf 13289021510) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835916005) (lf 96767761055776) (lf 136904835916005) (lf 136904835916005)) (lf 3277083))) (node (node (node (lf 1335443) (lf 3408231) (lf 1335443) (lf 1335443)) (node (lf 16040452263) (lf 9150611968144450551838) (lf 16040452263) (lf 16040452263)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 141303419363561) (lf 140750642741316) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10403111059) (lf 131954482855966) (lf 10403111059) (lf 10403111059)) (node (lf 8120639541) (lf 1080989266438029356) (lf 8120639541) (lf 8120639541)) (node (lf 8389369947) (lf 8707863076682223829000) (lf 8389369947) (lf 8389369947)) (node (lf 1153058410315284664) (lf 8781541995173441486908) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 138551888470140) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916399599773) (lf 1112477078286237708) (lf 103916399599773) (lf 103916399599773)) (node (lf 64328745918533) (lf 8707854071681992327180) (lf 64328745918533) (lf 64328745918533)) (node (lf 9445881518900173848766) (lf 1062971565098647632) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 811043) (lf 1144024266716463128) (lf 811043) (lf 811043)) (node (lf 565315) (lf 17181335680) (lf 565315) (lf 565315)) (node (lf 136905372803241) (lf 7305757417884556427296) (lf 136905372803241) (lf 136905372803241)) (lf 3260715))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 132504104607919) (lf 6641611585233067819048) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510330785989) (lf 8117261021547782684680) (lf 121510330785989) (lf 121510330785989)) (node (lf 111830139851395718072385586) (lf 129757136912476) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848893111255172) (lf 878300894926897196) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 16711622809) (lf 9298023803242437673012) (lf 16711622809) (lf 16711622809)) (node (lf 9298154428528259072156) (lf 720652911562194956) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 16846119099) (lf 9445624786226239815748) (lf 16846119099) (lf 16846119099))) (node (node (lf 121508719730843) (lf 1135033563021803622) (lf 121508719730843) (lf 121508719730843)) (node (lf 9298023808194401632412) (lf 84667764465690) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099005867797004484) (lf 10335420442) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 141304358969585) (lf 9445804943405474496604) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1384489) (lf 6346436651858344083484) (lf 1384489) (lf 1384489)) (node (lf 8412670170696942895236) (lf 891820490371940420) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1941613) (lf 8560181050895361425440) (lf 1941613) (lf 1941613)) (lf 3359031))) (node (node (node (lf 1188972293469052932) (lf 3391869) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1532083) (lf 1135017068535447592) (lf 1532083) (lf 1532083)) (node (lf 1108007568553951382) (lf 107761266884616) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389566565) (lf 8117450194722365145136) (lf 8389566565) (lf 8389566565))) (node (node (lf 14429642887) (lf 1135014320159031342) (lf 14429642887) (lf 14429642887)) (node (lf 1548349) (lf 9372081002112122585152) (lf 1548349) (lf 1548349)) (node (lf 6376104017) (lf 130851279847436) (lf 6376104017) (lf 6376104017)) (node (lf 139105067180221) (lf 8781695121958818873412) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 122606352326811) (lf 6346391613663047041048) (lf 122606352326811) (lf 122606352326811)) (node (lf 12819325103) (lf 98417028759584) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 8117459189826991996954) (lf 131407143297191) (lf 131407143297191)) (lf 3318163)) (node (node (lf 3959808045) (lf 7084333436405832597532) (lf 3959808045) (lf 3959808045)) (node (lf 128106595147913) (lf 135802974240838) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104127590605) (lf 8707863089876363362336) (lf 139104127590605) (lf 139104127590605)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3293521) (lf 548871) (lf 548871)) (node (lf 103365905588364) (lf 9150341752166807830558) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925339) (lf 140746078945331) (lf 1925339) (lf 1925339)) (node (lf 140203773485287) (lf 120958896275516) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1450125) (lf 878296495806578716) (lf 1450125) (lf 1450125)) (node (lf 1466519) (lf 9297996777246626889772) (lf 1466519) (lf 1466519)) (node (lf 104576584825608357357961242) (lf 8191246156226359771144) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2040055) (lf 8781695110963702595632) (lf 2040055) (lf 2040055))) (node (node (lf 10404369013426501148690) (lf 1026927930309902400) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723570745373) (lf 720650710592782344) (lf 68723570745373) (lf 68723570745373)) (node (lf 15504023779) (lf 8560181039900245147660) (lf 15504023779) (lf 15504023779)) (node (lf 115457138711704186097745982) (lf 8707908146763358076998) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10625612834976808796184) (lf 7896017195049270280216) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 106115557105825) (lf 974928) (lf 106115557105825) (lf 106115557105825)) (node (lf 132506789404873) (lf 10738073632) (lf 132506789404873) (lf 132506789404873)) (lf 3490077))) (node (node (node (lf 1089541) (lf 3211625) (lf 1089541) (lf 1089541)) (node (lf 26941189365801) (lf 6641602578033813061672) (lf 26941189365801) (lf 26941189365801)) (node (lf 6107603027) (lf 7305541231908302716936) (lf 6107603027) (lf 6107603027)) (node (lf 132507057856689) (lf 127556637229126) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14295441555) (lf 878300894658461736) (lf 14295441555) (lf 14295441555)) (node (lf 3825541145) (lf 8486313017503677579310) (lf 3825541145) (lf 3825541145)) (node (lf 8389369885) (lf 9445795890026731372552) (lf 8389369885) (lf 8389369885)) (node (lf 8523849851) (lf 1044938474622943292) (lf 8523849851) (lf 8523849851))) (node (node (lf 51129505521677) (lf 1135023667417153620) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115557138589) (lf 882803942651101196) (lf 106115557138589) (lf 106115557138589)) (node (lf 13134604255219359170628) (lf 8781650055176219508748) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 70927023841345) (lf 1071984262045827152) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 6912548903) (lf 8486529178191163850776) (lf 6912548903) (lf 6912548903)) (node (lf 1728707) (lf 1112496871911751728) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 8781496943784004911136) (lf 1925227) (lf 1925227)) (lf 3178801))) (node (node (node (lf 11208302727) (lf 3506547) (lf 11208302727) (lf 11208302727)) (node (lf 132504104607917) (lf 1080962877890134056) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832804037) (lf 6936696422425988169736) (lf 14832804037) (lf 14832804037)) (node (lf 2007251) (lf 129757271130206) (lf 2007251) (lf 2007251))) (node (node (lf 954862087519273092) (lf 1026927928967725100) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 8254890043) (lf 1117002671233892410) (lf 8254890043) (lf 8254890043)) (node (lf 6376054815) (lf 8707583855704349605900) (lf 6376054815) (lf 6376054815)) (node (lf 70926889492573) (lf 1062957271447371844) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 121506840682637) (lf 139654084452478) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592303) (lf 1071941381091909658) (lf 4362592303) (lf 4362592303)) (node (lf 61029942616135) (lf 130852219371546) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751809) (lf 9445795942803289505896) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10920940896786848227366) (lf 7822176177757792567324) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 12027664488512300269574) (lf 999906877402497092) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1639378441399517228) (lf 990879885126402080) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3506487))) (node (node (node (lf 7379454317793297612932) (lf 3359103) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11363716799950966136882) (lf 1080989266169593896) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 712789) (lf 122054918258696) (lf 712789) (lf 712789)) (node (lf 7852564533) (lf 9445615768031868780592) (lf 7852564533) (lf 7852564533))) (node (node (lf 31338296188937) (lf 109964250480692) (lf 31338296188937) (lf 31338296188937)) (node (lf 68723839311931) (lf 1144050658216755320) (lf 68723839311931) (lf 68723839311931)) (node (lf 1056863) (lf 792710505600253964) (lf 1056863) (lf 1056863)) (node (lf 141304224719037) (lf 9445804930211334963268) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 122608365609119) (lf 8486213926217247342616) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114325151) (lf 990890335050367008) (lf 17114325151) (lf 17114325151)) (node (lf 9076870068535266164902) (lf 8781541976481743814682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211529)) (node (node (lf 1342130966965354530) (lf 8486313007608072929308) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1044945627757707400) (lf 120952453726259) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 8855504637150434525356) (lf 9445777888822361391136) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3227973)))) (node (node (node (node (lf 9518817198302440767492) (lf 3277149) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 129754989961356) (lf 6862999530218191224862) (lf 129754989961356) (lf 129754989961356)) (node (lf 13758931085) (lf 999920069864292403) (lf 13758931085) (lf 13758931085)) (node (lf 1144046262788374758) (lf 140750105870396) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10805682313) (lf 954870333855924252) (lf 10805682313) (lf 10805682313)) (node (lf 1368215) (lf 963880282963492908) (lf 1368215) (lf 1368215)) (node (lf 14832853147) (lf 990866690986868744) (lf 14832853147) (lf 14832853147)) (node (lf 2039929) (lf 8707746011679214305340) (lf 2039929) (lf 2039929))) (node (node (lf 981871590655615122) (lf 1135014321366990912) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 95509714816837451367415836) (lf 74772159815688) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 15504007331) (lf 990868890010124300) (lf 15504007331) (lf 15504007331)) (node (lf 141304358887647) (lf 9445795924111591833670) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12953329823) (lf 8412553050711841521688) (lf 12953329823) (lf 12953329823)) (node (lf 141300197695649) (lf 14899634270) (lf 141300197695649) (lf 141300197695649)) (node (lf 128108608430249) (lf 129753110380576) (lf 128108608430249) (lf 128108608430249)) (lf 3211553))) (node (node (node (lf 1122437) (lf 3244397) (lf 1122437) (lf 1122437)) (node (lf 11215908654132681343016) (lf 7822194198753371848744) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14698602707) (lf 8559919828922833928200) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837104) (lf 14764703824) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12147990681) (lf 954870334661230632) (lf 12147990681) (lf 12147990681)) (node (lf 12416622761) (lf 8486529190285791756334) (lf 12416622761) (lf 12416622761)) (node (lf 139103053766813) (lf 7305604284502109274124) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114833147) (lf 8781641074365243818044) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164998020239958028) (lf 1144031966183538774) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 139101174472861) (lf 1044933529236733964) (lf 139101174472861) (lf 139101174472861)) (node (lf 130307497681093) (lf 7231844337501482516506) (lf 130307497681093) (lf 130307497681093)) (node (lf 8658067577) (lf 8560289170271767347292) (lf 8658067577) (lf 8658067577))) (node (node (lf 11342766215) (lf 9298194924635115274264) (lf 11342766215) (lf 11342766215)) (node (lf 1459221259480481796) (lf 990888681219186736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255299691) (lf 8191237162221244547104) (lf 8255299691) (lf 8255299691)) (lf 3309873))) (node (node (node (lf 1630343) (lf 3408249) (lf 1630343) (lf 1630343)) (node (lf 16174817457) (lf 1080966176425066536) (lf 16174817457) (lf 16174817457)) (node (lf 1761367) (lf 8117288043145546956808) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 130857453863016) (lf 2056403) (lf 2056403))) (node (node (lf 2080563219) (lf 1135014320024813612) (lf 2080563219) (lf 2080563219)) (node (lf 94905178124558541550665754) (lf 8486457142587358347328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 140202699612319) (lf 103363488743436) (lf 140202699612319) (lf 140202699612319)) (node (lf 114852675792889672658419804) (lf 8560280149878373056580) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14832607389) (lf 5829873772398985314328) (lf 14832607389) (lf 14832607389)) (node (lf 4228341791) (lf 10738393120) (lf 4228341791) (lf 4228341791)) (node (lf 108203214755541699262988326) (lf 7305757414586021543962) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 9482770506747171700928)) (node (node (lf 128105521225897) (lf 9297915703657241051164) (lf 128105521225897) (lf 128105521225897)) (node (lf 127008023044231) (lf 1071964475467087940) (lf 127008023044231) (lf 127008023044231)) (node (lf 139104396091627) (lf 1071944679627030560) (lf 139104396091627) (lf 139104396091627)) (lf 3178813))) (node (node (node (lf 147337511141389) (lf 3539327) (lf 147337511141389) (lf 147337511141389)) (node (lf 466983) (lf 1117024660258488360) (lf 466983) (lf 466983)) (node (lf 712729) (lf 140746616209416) (lf 712729) (lf 712729)) (node (lf 16712114389) (lf 8781541988576371720240) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893321) (lf 1135014320561684532) (lf 10268893321) (lf 10268893321)) (node (lf 33539064438813) (lf 1117024664285020260) (lf 33539064438813) (lf 33539064438813)) (node (lf 8657821729) (lf 846753701128798220) (lf 8657821729) (lf 8657821729)) (node (lf 139104664527069) (lf 1062958370958999622) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14966579351) (lf 6862945483724127797272) (lf 14966579351) (lf 14966579351)) (node (lf 35738221944865) (lf 11811577904) (lf 35738221944865) (lf 35738221944865)) (node (lf 57731273498665) (lf 1044919782925271066) (lf 57731273498665) (lf 57731273498665)) (lf 3178765)) (node (node (lf 3288702989) (lf 1080966175619760156) (lf 3288702989) (lf 3288702989)) (node (lf 647235) (lf 122057803939920) (lf 647235) (lf 647235)) (node (lf 1957999) (lf 107763951239216) (lf 1957999) (lf 1957999)) (lf 3211591)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 7449485359) (lf 8412553054010376405022) (lf 7449485359) (lf 7449485359)) (node (lf 1062970472097415308) (lf 1071978764487606323) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1144045712696983726) (lf 122058944790596) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 1204243) (lf 1135014318951071772) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9150539918246993887276) (lf 1515577) (lf 1515577)) (node (lf 14698569883) (lf 8191345235418162102280) (lf 14698569883) (lf 14698569883)) (node (lf 136905641238713) (lf 8117459208518689669180) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1286173) (lf 125357748936804) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 1112519958971924488) (lf 106115557187741) (lf 106115557187741)) (node (lf 59930430972003) (lf 1071933684510752780) (lf 59930430972003) (lf 59930430972003)) (node (lf 140203773386943) (lf 1062970465587003472) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12953329817) (lf 9297996766251510611992) (lf 12953329817) (lf 12953329817)) (node (lf 9445602264933595480224) (lf 15570231400) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899593) (lf 792721500716531744) (lf 136904835899593) (lf 136904835899593)) (lf 3522857))) (node (node (node (lf 1613957) (lf 3162479) (lf 1613957) (lf 1613957)) (node (lf 11879702701) (lf 1080958479843557416) (lf 11879702701) (lf 11879702701)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (node (lf 958563) (lf 15972810832) (lf 958563) (lf 958563))) (node (node (lf 14295670937) (lf 1116999921246863400) (lf 14295670937) (lf 14295670937)) (node (lf 12953526425) (lf 900822192135553076) (lf 12953526425) (lf 12953526425)) (node (lf 1135028616763703500) (lf 8781343810401557757964) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 17114816747) (lf 8191246189211708604484) (lf 17114816747) (lf 17114816747))) (node (node (lf 10537361549) (lf 1135032463510175844) (lf 10537361549) (lf 10537361549)) (node (lf 139100905906333) (lf 792718200235491354) (lf 139100905906333) (lf 139100905906333)) (node (lf 134706081079493) (lf 8560009910810986151962) (lf 134706081079493) (lf 134706081079493)) (node (lf 14167680482238421467200) (lf 8781695135152958406748) (lf 14167680482238421467200) (lf 14167680482238421467200))) (node (node (lf 11745419399) (lf 7084261378811794538524) (lf 11745419399) (lf 11745419399)) (node (lf 125908377215173) (lf 103366106153020) (lf 125908377215173) (lf 125908377215173)) (node (lf 16846266603) (lf 9445615759235775758368) (lf 16846266603) (lf 16846266603)) (lf 3424565))) (node (node (node (lf 9740061028098481635332) (lf 3539321) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 483379) (lf 9150449844055423057960) (lf 483379) (lf 483379)) (node (lf 122609976631495) (lf 8781370829800298774536) (lf 122609976631495) (lf 122609976631495)) (node (lf 9224480056518695862450) (lf 140753461313646) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10268893319) (lf 109964250431534) (lf 10268893319) (lf 10268893319)) (node (lf 9224227824150620029082) (lf 1135039060378615872) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139652943790238) (lf 120955675049996) (lf 139652943790238) (lf 139652943790238)) (node (lf 141304224768237) (lf 8560289157077627813956) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 52229017165851) (lf 7084252369413516525592) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953575611) (lf 1112496870838009888) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777095) (lf 8191237158922709663770) (lf 131407277777095) (lf 131407277777095)) (lf 1157563659344281792)) (node (node (lf 1044931881915957384) (lf 900814493943431196) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 8486466154191170060422) (lf 1153057307447263300) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104396091621) (lf 8707854082677108604960) (lf 139104396091621) (lf 139104396091621)) (lf 3350935))) (node (node (node (lf 13758734477) (lf 878304192119652376) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123072213014) (lf 7084333445201925619756) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8120868889) (lf 8781496930589865377800) (lf 8120868889) (lf 8120868889)) (node (lf 16980549813) (lf 1062946276331094064) (lf 16980549813) (lf 16980549813))) (node (node (lf 828750302635278472) (lf 1035935129162006586) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738221977629) (lf 1144050660901109880) (lf 35738221977629) (lf 35738221977629)) (node (lf 8657805393) (lf 8191237151226128269324) (lf 8657805393) (lf 8657805393)) (node (lf 9445872513900345131228) (lf 8560280150977884684358) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 18144022470681) (lf 6862963498122637312024) (lf 18144022470681) (lf 18144022470681)) (node (lf 96718788228421268288241696) (lf 12617932860) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621353597059760168) (lf 8560280126788628873242) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3293453)) (node (node (lf 7315234829) (lf 131954818383900) (lf 7315234829) (lf 7315234829)) (node (lf 876611) (lf 127555362160720) (lf 876611) (lf 876611)) (node (lf 13503516619794991923246) (lf 122057602613296) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3162443))))) (node (node (node (node (node (lf 548869) (lf 3178833) (lf 548869) (lf 548869)) (node (lf 130304812916909) (lf 1117024659453181980) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 135805524607056) (lf 1925325) (lf 1925325)) (node (lf 140203907735783) (lf 107764756545596) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 11678236806) (lf 1116999920173121560) (lf 11678236806) (lf 11678236806)) (node (lf 2023609) (lf 7084387488397454164012) (lf 2023609) (lf 2023609)) (node (lf 6241869851) (lf 9445615746041636225032) (lf 6241869851) (lf 6241869851)) (node (lf 991351) (lf 8560289146082511536176) (lf 991351) (lf 991351))) (node (node (lf 10404368998033204142098) (lf 109964250579008) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 33538661785629) (lf 135804450734131) (lf 33538661785629) (lf 33538661785629)) (node (lf 1056801) (lf 891789697402585100) (lf 1056801) (lf 1056801)) (node (lf 9445872510601273245884) (lf 8707863110767084290118) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 2214830105) (lf 9297933715856727310360) (lf 2214830105) (lf 2214830105)) (node (lf 106115557171377) (lf 16577511494) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108608659657) (lf 103364830920736) (lf 128108608659657) (lf 128108608659657)) (lf 3293467))) (node (node (node (lf 1597587) (lf 3424615) (lf 1597587) (lf 1597587)) (node (lf 16040583343) (lf 9150620975343705309214) (lf 16040583343) (lf 16040583343)) (node (lf 7449731143) (lf 5903588682303826657288) (lf 7449731143) (lf 7449731143)) (node (lf 132507192074417) (lf 13288210502) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14161207443) (lf 1116999920575774750) (lf 14161207443) (lf 14161207443)) (node (lf 4362543145) (lf 1080990365949673516) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605853) (lf 8781650052977196253192) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933496) (lf 9445624781828193304636) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51129237069837) (lf 139651400097918) (lf 51129237069837) (lf 51129237069837)) (node (lf 139100906021037) (lf 12013633548) (lf 139100906021037) (lf 139100906021037)) (node (lf 107598678076773038304280644) (lf 8781641047976964751372) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 2105473) (lf 1071978764487606352) (lf 2105473) (lf 2105473))) (node (node (lf 15235080355) (lf 7896161310237346398232) (lf 15235080355) (lf 15235080355)) (node (lf 581699) (lf 17181892736) (lf 581699) (lf 581699)) (node (lf 132506789159081) (lf 8117414157129253093408) (lf 132506789159081) (lf 132506789159081)) (lf 3309867))) (node (node (node (lf 4764917767) (lf 3359091) (lf 4764917767) (lf 4764917767)) (node (lf 16174686383) (lf 9150368779262130241576) (lf 16174686383) (lf 16174686383)) (node (lf 14832804051) (lf 8707556831907562078216) (lf 14832804051) (lf 14832804051)) (node (lf 2023669) (lf 130856648556636) (lf 2023669) (lf 2023669))) (node (node (lf 954862087519273106) (lf 878304193461829676) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 1531963) (lf 9150620987438333214772) (lf 1531963) (lf 1531963)) (node (lf 1135028616360984732) (lf 8117288045344570212364) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 9372081034554964132026) (lf 990899676335702084) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 12684894365) (lf 1144040762276560998) (lf 12684894365) (lf 12684894365)) (node (lf 9298010295745849426076) (lf 98416626106394) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008066820260036) (lf 120956614574106) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 141304358969537) (lf 8781695136252470034526) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 26940786663433) (lf 6641584557038233780252) (lf 26940786663433) (lf 26940786663433)) (node (lf 8412670172895966150788) (lf 1112497972765573188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 68726792429613) (lf 8707755003485306273824) (lf 68726792429613) (lf 68726792429613)) (lf 3408183))) (node (node (node (lf 11342651529) (lf 3416479) (lf 11342651529) (lf 11342651529)) (node (lf 1466531) (lf 1144024267790204968) (lf 1466531) (lf 1466531)) (node (lf 1108003719927611542) (lf 108860778528776) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8389566549) (lf 8191237171017337569328) (lf 8389566549) (lf 8389566549))) (node (node (lf 7895918115861830975622) (lf 1144021519413788718) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35738222026805) (lf 131955624050772) (lf 35738222026805) (lf 35738222026805)) (node (lf 8657821789) (lf 140746884644876) (lf 8657821789) (lf 8657821789)) (node (lf 139105067049149) (lf 9445777908613570691140) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 10805829783) (lf 6641539518842936737816) (lf 10805829783) (lf 10805829783)) (node (lf 12819325087) (lf 87968916832288) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 8191246166121964421146) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3547567)) (node (node (lf 1342104577880981538) (lf 6862999529118679597084) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 128106595131529) (lf 1044943977214443590) (lf 128106595131529) (lf 128106595131529)) (node (lf 139104127590573) (lf 8781650066171335786528) (lf 139104127590573) (lf 139104127590573)) (lf 3547567)))) (node (node (node (node (lf 286739) (lf 3342673) (lf 286739) (lf 286739)) (node (lf 129754989985965) (lf 7895981169550786134046) (lf 129754989985965) (lf 129754989985965)) (node (lf 128657491853506) (lf 140749501890640) (lf 128657491853506) (lf 128657491853506)) (node (lf 131407411994799) (lf 122058407919676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1319049) (lf 878297595318222876) (lf 1319049) (lf 1319049)) (node (lf 1564839) (lf 900825490133614636) (lf 1564839) (lf 1564839)) (node (lf 14967087323) (lf 8707754990291166740488) (lf 14967087323) (lf 14967087323)) (node (lf 2089207) (lf 7305793462074738245692) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1035935129564659776) (lf 102815008792731) (lf 102815008792731)) (node (lf 95507501207548606221221916) (lf 12013600776) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772459235) (lf 8707754992490189996044) (lf 15772459235) (lf 15772459235)) (node (lf 115457138711701987074490430) (lf 8781695123058330501190) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 10805829789) (lf 8412526029114077249560) (lf 10805829789) (lf 10805829789)) (node (lf 141300197728433) (lf 2023504) (lf 141300197728433) (lf 141300197728433)) (node (lf 132506789404841) (lf 120957017227296) (lf 132506789404841) (lf 132506789404841)) (lf 3408159))) (node (node (node (lf 872488965) (lf 3309929) (lf 872488965) (lf 872488965)) (node (lf 35737416622125) (lf 6862963506918730334248) (lf 35737416622125) (lf 35737416622125)) (node (lf 6107619411) (lf 630578719991365640) (lf 6107619411) (lf 6107619411)) (node (lf 141303419347121) (lf 129755660517446) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12147990675) (lf 878304193193394216) (lf 12147990675) (lf 12147990675)) (node (lf 8120639529) (lf 9150422825756193669166) (lf 8120639529) (lf 8120639529)) (node (lf 68725718556701) (lf 9445804897225986129928) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389615707) (lf 1062952873400860732) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384602653) (lf 131955758227542) (lf 51131384602653) (lf 51131384602653)) (node (lf 139101174472885) (lf 891811141905858572) (lf 139101174472885) (lf 139101174472885)) (node (lf 13134604257418583777348) (lf 8707908114877520871436) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 8658083961) (lf 1071986461069115472) (lf 8658083961) (lf 8658083961))) (node (node (lf 6912598055) (lf 9150611964845915668504) (lf 6912598055) (lf 6912598055)) (node (lf 1859779) (lf 1112497971423395888) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 7305793446681575456800) (lf 7449976939) (lf 7449976939)) (lf 3211569))) (node (node (node (lf 13355786375) (lf 3539315) (lf 13355786375) (lf 13355786375)) (node (lf 16174686381) (lf 9150395800859894513704) (lf 16174686381) (lf 16174686381)) (node (lf 16443482325) (lf 7231844327605877866504) (lf 16443482325) (lf 16443482325)) (node (lf 2007219) (lf 130856782774366) (lf 2007219) (lf 2007219))) (node (node (lf 1237015) (lf 1035935128222482476) (lf 1237015) (lf 1237015)) (node (lf 4228341787) (lf 9150611983537613340730) (lf 4228341787) (lf 4228341787)) (node (lf 8523603999) (lf 8781370831999322030092) (lf 8523603999) (lf 8523603999)) (node (lf 70926889492541) (lf 1071964470836330564) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 121508719763613) (lf 1135043458626453624) (lf 121508719763613) (lf 121508719763613)) (node (lf 4362592287) (lf 1153006175592538138) (lf 4362592287) (lf 4362592287)) (node (lf 61029808365639) (lf 140747824168986) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224686273) (lf 9445804950002544263272) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 10920940896786378440712) (lf 8412471988117571960860) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12027736546106338197510) (lf 1112511166905303108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13429788191944845590572) (lf 999887084515360800) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3522871))) (node (node (node (lf 1155085) (lf 3383707) (lf 1155085) (lf 1155085)) (node (lf 1387172460663054386) (lf 9298185926231953539112) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 8120885333) (lf 127552476479496) (lf 8120885333) (lf 8120885333)) (node (lf 7852433461) (lf 891809488611885104) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797321) (lf 1035935128759353396) (lf 2214797321) (lf 2214797321)) (node (lf 33539064504365) (lf 9150548947436481200212) (lf 33539064504365) (lf 33539064504365)) (node (lf 778273) (lf 8707655913298387664908) (lf 778273) (lf 778273)) (node (lf 141304224653533) (lf 990900775847329862) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10671579287) (lf 9297870665461944008728) (lf 10671579287) (lf 10671579287)) (node (lf 1581121) (lf 990879886938439712) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 9445624763136495632410) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3227913)) (node (node (lf 1342130966965370914) (lf 1080962877084827676) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1044945627757707400) (lf 120958292295760) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298240007368015970476) (lf 9445795903220870905888) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3293509)))) (node (node (node (node (lf 1106053) (lf 3318163) (lf 1106053) (lf 1106053)) (node (lf 1062952877965025420) (lf 8412526032412612132894) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 15906611405) (lf 999920071542030428) (lf 15906611405) (lf 15906611405)) (node (lf 1080995317913796782) (lf 108864805060676) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 11879424137) (lf 1035935127148740636) (lf 11879424137) (lf 11879424137)) (node (lf 2023591) (lf 131954818514988) (lf 2023591) (lf 2023591)) (node (lf 14967070931) (lf 999873890375827464) (lf 14967070931) (lf 14967070931)) (node (lf 8658034793) (lf 8781532987974186729532) (lf 8658034793) (lf 8658034793))) (node (node (lf 981886983952629915) (lf 1144021520621748288) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 95509714830349899516968988) (lf 98415418146824) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15772442787) (lf 999876089399083020) (lf 15772442787) (lf 15772442787)) (node (lf 141304358887615) (lf 9445804931310846591046) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805813401) (lf 8486340027006813945880) (lf 10805813401) (lf 10805813401)) (node (lf 7121298999747529801888) (lf 16577708126) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 136905372803301) (lf 130852622024736) (lf 136905372803301) (lf 136905372803301)) (lf 3277089))) (node (node (node (lf 13221568645) (lf 3260781) (lf 13221568645) (lf 13221568645)) (node (lf 1369121227842879528) (lf 7895981175048344272936) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134419) (lf 8707493781512778776584) (lf 14430134419) (lf 14430134419)) (node (lf 1153054011731804336) (lf 14898937936) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295474329) (lf 1026927928699289640) (lf 14295474329) (lf 14295474329)) (node (lf 12416622745) (lf 9150620984139798331438) (lf 12416622745) (lf 12416622745)) (node (lf 139103053717709) (lf 693631313797922828) (lf 139103053717709) (lf 139103053717709)) (node (lf 16980599019) (lf 8781713131959281877052) (lf 16980599019) (lf 16980599019))) (node (node (lf 10805813403) (lf 1035953271707844708) (lf 10805813403) (lf 10805813403)) (node (lf 103915996946589) (lf 720660606197432346) (lf 103915996946589) (lf 103915996946589)) (node (lf 134706081112293) (lf 7305631313796454940698) (lf 134706081112293) (lf 134706081112293)) (node (lf 70926889590849) (lf 8707863122861712195676) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15503532199) (lf 6346391615862070296604) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 999895880608145456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 909419) (lf 8560172043696106668064) (lf 909419) (lf 909419)) (lf 3326257))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 8855301943827497320616) (lf 9150422822457658785832) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 5839151175) (lf 8191075019440519381000) (lf 5839151175) (lf 5839151175)) (node (lf 2056371) (lf 140753058660456) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 1144021519279570988) (lf 5838725143) (lf 5838725143)) (node (lf 138001394393243) (lf 1080980471687053376) (lf 138001394393243) (lf 138001394393243)) (node (lf 140202699579551) (lf 107761535320076) (lf 140202699579551) (lf 140202699579551)) (node (lf 114852675792889672658419772) (lf 8707854102468317904964) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 121508719730829) (lf 6198808653873847435288) (lf 121508719730829) (lf 121508719730829)) (node (lf 4228243487) (lf 16577200160) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563297027211302) (lf 846761397710192666) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 1157564759124410560)) (node (node (lf 128105521160329) (lf 6641602571436743295004) (lf 128105521160329) (lf 128105521160329)) (node (lf 1035945575462789314) (lf 1071964471440556100) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 139104127639781) (lf 1153009474127659040) (lf 139104127639781) (lf 139104127639781)) (lf 3195197))) (node (node (node (lf 1206988891270258692) (lf 3211649) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 516147) (lf 1135039058768003112) (lf 516147) (lf 516147)) (node (lf 8120885273) (lf 7231916385199915925512) (lf 8120885273) (lf 8120885273)) (node (lf 16712114357) (lf 990888681219424304) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780617) (lf 1144021519816441908) (lf 10805780617) (lf 10805780617)) (node (lf 68723570860077) (lf 1117024664419237990) (lf 68723570860077) (lf 68723570860077)) (node (lf 761937) (lf 7305793435686459179020) (lf 761937) (lf 761937)) (node (lf 139104664527037) (lf 1071965570347958342) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14966841503) (lf 900812294651707416) (lf 14966841503) (lf 14966841503)) (node (lf 70922862567473) (lf 12013928496) (lf 70922862567473) (lf 70922862567473)) (node (lf 66527500754985) (lf 1062934181703188506) (lf 66527500754985) (lf 66527500754985)) (lf 3195149)) (node (node (lf 7315267629) (lf 1080969474154692636) (lf 7315267629) (lf 7315267629)) (node (lf 745551) (lf 122053777408080) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 108863462883376) (lf 69826438291503) (lf 69826438291503)) (lf 3227975)))) (node (node (node (node (lf 1204359) (lf 3457381) (lf 1204359) (lf 1204359)) (node (lf 11142328850567662002214) (lf 9150422816960100646942) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436465223) (lf 1153049059969204328) (lf 5436465223) (lf 5436465223)) (node (lf 132507192107241) (lf 127556503011396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237139) (lf 1144021518205829148) (lf 1237139) (lf 1237139)) (node (lf 4362543157) (lf 1080981569856520236) (lf 4362543157) (lf 4362543157)) (node (lf 16846119067) (lf 8707854069482969071624) (lf 16846119067) (lf 16846119067)) (node (lf 141303956185273) (lf 8191246184813662093372) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18143888236557) (lf 126457260564582) (lf 18143888236557) (lf 18143888236557)) (node (lf 139101174472891) (lf 1153019920025387016) (lf 139101174472891) (lf 139101174472891)) (node (lf 59930162520133) (lf 1152998479011381260) (lf 59930162520133) (lf 59930162520133)) (node (lf 9445881521099734106334) (lf 1071977664975962192) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 864779649745649816) (lf 963880281621315608) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 9445602264933327044768) (lf 15839158380) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 136904835899561) (lf 8117360113933724549152) (lf 136904835899561) (lf 136904835899561)) (lf 3162411))) (node (node (node (lf 1105927) (lf 3211631) (lf 1105927) (lf 1105927)) (node (lf 106114751783081) (lf 9150359772062875484200) (lf 106114751783081) (lf 106114751783081)) (node (lf 5704933445) (lf 84671522357256) (lf 5704933445) (lf 5704933445)) (node (lf 958515) (lf 17180917840) (lf 958515) (lf 958515))) (node (node (lf 12147990661) (lf 1135014319756378152) (lf 12147990661) (lf 12147990661)) (node (lf 16711688377) (lf 1080966177230372916) (lf 16711688377) (lf 16711688377)) (node (lf 995415378645057692) (lf 87970325725196) (lf 995415378645057692) (lf 995415378645057692)) (node (lf 17114816731) (lf 8560181070686570725444) (lf 17114816731) (lf 17114816731))) (node (node (lf 12684861595) (lf 1144039662764933220) (lf 12684861595) (lf 12684861595)) (node (lf 7084401006900703232156) (lf 846761396367941658) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9003074085041039229124) (lf 96767358402586) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002361) (lf 9445777921807710224476) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 15503581351) (lf 8412426952121298173980) (lf 15503581351) (lf 15503581351)) (node (lf 8412670172896167502018) (lf 135802303152188) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040943843) (lf 891800692518862880) (lf 16040943843) (lf 16040943843)) (lf 3473717))) (node (node (node (lf 1188963496369373188) (lf 3187075) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 417827) (lf 9298023796645367906344) (lf 417827) (lf 417827)) (node (lf 122609976631447) (lf 9445453616455050592264) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389599349) (lf 7231970450385677025328) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429659287) (lf 1035935128356700206) (lf 14429659287) (lf 14429659287)) (node (lf 1126004373065261210) (lf 1144046259633373248) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 139652943757470) (lf 122055186694156) (lf 139652943757470) (lf 139652943757470)) (node (lf 141304224768221) (lf 8707863109667572662340) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86441664369572614550798358) (lf 8412417942723020161048) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12953575599) (lf 891800691847618592) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777063) (lf 8707745992987516633114) (lf 131407277777063) (lf 131407277777063)) (lf 3162371)) (node (node (lf 1044936279962468488) (lf 1080958479038251036) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1035945575395639430) (lf 108857020432435) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 132507057823917) (lf 8781641058972081029152) (lf 132507057823917) (lf 132507057823917)) (lf 3375425))) (node (node (node (lf 918828892453707908) (lf 878307490654584856) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515699) (lf 6862999537914772619308) (lf 1515699) (lf 1515699)) (node (lf 991257) (lf 882780299124572168) (lf 991257) (lf 991257)) (node (lf 16443547861) (lf 1071953475720052784) (lf 16443547861) (lf 16443547861))) (node (node (lf 1269787) (lf 131954483085370) (lf 1269787) (lf 1269787)) (node (lf 68723839311925) (lf 1144052859924365436) (lf 68723839311925) (lf 68723839311925)) (node (lf 6241787937) (lf 8560172032700990390284) (lf 6241787937) (lf 6241787937)) (node (lf 9445872513900345131196) (lf 8707854103567829532742) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342749213) (lf 7822194189957278826520) (lf 35736342749213) (lf 35736342749213)) (node (lf 96718788228421268019740704) (lf 13153894451) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1621361843598311464) (lf 8781650062872800903194) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3326221)) (node (node (lf 33538393350157) (lf 8412679153700431380508) (lf 33538393350157) (lf 33538393350157)) (node (lf 876635) (lf 135805256138832) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 127555160834096) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3195211))))))
set_option maxRecDepth 524288 in
private def p29518 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ed440885cd0b9608dc240866103921a6442d8855108a219c40f88650a5a190436c4fcd87c20f6c0df82289f2720c441c885f102e1e043be90049e6b305c03941a593fa034c0d24ed38da608140988dd98b9a3d9403a4385870a0e5414d4c8384d2099c0154c179eca173260ac203134120be81a808681a7104421080d30fc313dc2828dd881a7108420a841101a6155e27b8d2081a7108420880931da6023c6418f931e6a01541a587e1005e072c20f842108460fe427b8f37182a305c101807313421df43bb881710c220e43da882f0eda172c11d806100ca14741a680d3008603c423f827d0afe1f3c7e685569f27107c21084f71df53cd6210842309ee3ce2769c4f71d01320e27b8c9c934300bc0e58f928fc313dc79a434b8aba0f847d241a58e4e27f420f842108460fe476f8ee11d7a0154820841919fa268404382190446399c10185051b6a023c641802f209201cc3be881710721ed43d385cd0b9608e411b81eb03d219940e4834b05da0694296837d0fc220724d0c4212082108c77089a10c521894733842113fa3b7c20c8cfd0406107c75e8055179e0fe420284030a0a36d40b3808f031e320c1f9802f00e60f643be8465102e10c441c84c115cf1b242e649a18842107c75e8055010a2f3c2118ee1080e100c30b855d0a0a36d40b3808f03220fcc4d083d908f611942188ae693fb107c21084230806104c20d8417207e40f48258ee11da63af467e80550c4213fc1ed855d1b6a3b740478c832092021c0b1818f1aba049c4fe504ba07e105c2098407080a4114310871509ba021430c503f882e104c27b85031db540f620b8413084240f481f5049805e08641118e67039607d47c95047902e1ed281ec4170826107c2038405207a4114310871509ba18541e98ebb02d613fc6d75045884613dc76c50438e2a1d4a820c421207f13dc769503d882e104c211840509b6136438a8ed909fe05ac6dd503b82d6136a79dd039207613ac27b8f3aa07740e479084e31e5140e6276850309f23c6281bc03d082211341e0503582ce05a414d5033835a3d4a818c817107140be20a807ea05b103426d502b8c06103a814c0e108c93f4634783691fa11c8e3478722a04f0c9c35d86fe85b3099416c50258cea032a811c07320431dfc3ee880f0855407e21e83b2900b2014200501d8fd62022437c77f0fba203a16cc36705b11f461b183988d4b1a3435242d584ba1ac41aa810105aa1e2e3e8886f0f1604ca2d4c68d0b51406e030901990a21dba354c68d057e168c35450178d1a1aa280ac86110653dde3468f76a0270b147bb501186c61d241cf500f84ba040416a500d84ba0b52805c7df10db21bc43647e190ce1f82804c291073d401e0cd839ca00b01c400181068fd721843f550039f5e0ed2800cf670ee93fee1d28fa180663fec03845a98b523e827ffc43108cd3ff61d280731ff70ecc7fcc77f0fba1fc27fbc86f0fa13fd62c78fee9fe7142c2934c3d824e30f27f8c67d01953fbe0db856a9fdb14c432e4fcf8d1a167c35147c38d1a3f3a158c25d06aa040434382b101a21f0a7f5c36b0c2d3f7e33c8fde9f4f0aec1b1825307313dae0e6827d1ed61e623e1c15f0f2309f47d387908ecf1d9c3e1426d84b609b27f4c24f04211e6e422879a9fcf099436082e290af216442b4fe58cf21c027f1c5990c713f5e1328fd69fc31ad437f4fdf8bba1bfa7eecd8703f232fa7edcfd310a93f6612786388fcb1d9c3f24d7d9afa348c08f8dda9faf0d7416c4829908a20a2423c68d0cee0ae435147698ed2211c3224fd58a1a15aa7e9c8670f753f4636087228f8b1da43e2827c904721bc411456d837e18242b64fcf8ce21a8a7e6c76710553f2e19680c89f93099434786c10cb909ce13182729f8f38040fe8cd29f8b208c43787989f8707f42d885cc9f831ad43904fbf930a11e44bf4707892a0452381c7070c921c0a7dec2650d760b827ddc69301be10c423249ab8d1a19cc4d54fb98ca615027dbc26505b13e6e3468fb694c319ec38245498d1a3e6a2a1c691037614542b443a18a86192c2a4439d87420a041ce4a5d94c21cbc52e4fb7858619d43534fb595b62bec3968afc9f67052422684be8727028408a438387260e0c14d47658eca20ba7d8cf8b1f1a3ebe41a8fad90a21fb27d5c28f07313ea615f86a89ec300ec7b04fa790b21f227d2c3ab07b53e8e3468fa185861aa27cfc6930c06103c21a84d10d7e1194148872283c7037c07e41dd83ba0a0c0f149ab85861a9a4d4c9a7135211b44d54f9d858a1aa27cdc2c50d4d269e2398479134d3e660df850d0ad13e5e33986a09f2b038c26b836d08ca19543914f9380e608dc7c8c77710c21eba7c7c85f0f3d3e361d2852300620ed23b1c0730ef21d8c3f683b49f17148c2e54f89908220527c3c5b9035206ec0dc86169f0b1d943d34f838b72103a7c0c4970cb93dfe43087a09efb126c2074f7b808a01827bcc5b7043a07a27bbc6710d493dd615e839e9ee7219c42447f390be1fca7b8c8610ed93dbe2d885ca9edb09f43dc8f6b90de1f127b4c79f10be1dd27b3c85f0f013d9641c88170ef9199e25486670db13d8e1b486c105b93d8620a83c29ebf0af40ce80fc9ebb1a3c30981bf0add2bde57b857514e93d6e0db85689eb301ec10b4f5781be11927aac1d503a20a6a7a9c50b0aa5) (q (ReplayFast.packedGroup 6 0x4bc6b2463b9dd20fe431d85cd1f9918ee1ba883710821f6418984ff0596359216fcb6102b60fdc6f08b6f1b8220c40948a6683932d840b98f4308463ba40ad8dad0e2a05dc21083f907ee07242e68de11ad60dd409082df0f5e1ecc43088410f061f5c3cb8107062e063404e826b01d2054c01c80c285bf35ac11c823b0432072c78686250c32170416f82cd859627d403d8a888393106438a848f09b21a4c0ba817302b620c4419883710be218442087950f5e1f648058375047208ec0d581c903964014393818d06260c5c075825d06a618ec42c887305960b346b4870d0c4a054c504463b8f921ef413e863b04dd402e3c08693091e05d40ad83f716de0b2c0849005823a12fc233c44708cd3d0e7748e2f1d6a33626d6c4230a0a3722649c51b078d2d862118ee90a0610845b08e9f1d4e3a8c7528f3d1d3a13fc6d2808f18f23ad40458cf296c3108c281842107f22d840478dad191e324c6458ed3011630b26d6cb611dd210847a18dad1e0e3ad40458d0a9e873ba4281808b1e8536b621184211dd2140c5b09005011636b2761c69308cd36b62118dad1d86218438a876d09ba137c2048405081a126c349900b1a1e35ac01780730efa205c3d3903d9f96021c30c803f0c4a01840e58f0ca0170fe41fb85cd1d6a20c441a88371a1232d442f8851108204a43cf87ed102a12c421e8fcb010e186430e801700a618946868fd51f1a0f1c67b500581163b0c7a18f3d1e0e3ad46854f439e2a3ad46894ec39e263ad46884b6188463ba428184211e8601bc0448b611d86324c27f8c8a96c314145b04fcd89fe3bfa5b0c4231dd2140c2108dcb1b8e37846e18dc90e2a20c441a883710be2144420879f0fda205426e84211b86108c6e487151dd637045b083f708121014206849b1a6e04a4258843d1f96021c30c861d002e014c3128dc51faa3e341e38dae9f970fe410c8f45859607aa7a1c22b1dda0dd46d688610f5e08e410c8f3f810e012404d4dad87f220cc2e68dac992732346488c931e7b123c3204eed8842108c1fc8dcb1b8637245eb87151b823bae24784dc9dd307cc0fb8ea29d87330c0448c509d8302843834eb5805e32126d6cd0f0eee36b403a812b011e371a74bc12b00e93a160508e8389360452736c07b152539ae75387151d4936ee1fc8f071b763a7a6f0c3f91b8e36946ddc2010b9936e681586349b5b1ddc41983f90b9a323c6878da7805e01ca69dd047101932161fc8f34982b1a4c34784e095db0fd426184c101a610f47d04ab38d261a3c26c49fd88460fdc0848505059636b234ec6270c2d069603887750eee217c43087810eda041c004806081a71414069869d082213dc55981a513fa108c02a8aed02d6021c049808f0432140c20884151e8a34a47a18e8519460d2c10189a11e7d2bb62818de081a71a744fe80d28d3b140c27b8ab3034a27f4210842307f23b6c7768ee31dd61064682869d0a0a36f234ec05517ba2f6c2038405080605ac26e84db010e1c6c38e846108ba024c0478219044a184c305829b1cda321c7d28203005e0fcc039877d102e20e43da87a70b9608dc0f4851b038a06842d585190d3a1972559c4f7034a107c55985031d892ace0d2841f0822140c7814359805e01820d2c1a506b22bb45594bd79b8e3b4c6614aed89ee2bb25b7c16b02e634da5b6cfcb01892bb6208841f08461014780871509ba05ac569c5051b812ace1ac81a5083e108c2028ec30e2a13740b585051b5d1e1642087848ddb33dc5598ec086b314145698411034a1bb41ac89fd084610145768b6d09ba1c6427b841108063ad47a08ddf00aa021c1028093011e08647418ca113423f3479e4b6d884613dc0b58dde95db1044202871509ba2db427b8b6f024a2bb25b7c16b02e634ea5b6c4f702d6369a576c3f7080a1c5426e815b082213dc559816b1bb92b4e37689fd034a0d6421183f9080a015456984dd010e1c5410c8ee91d2e14141028dbb0126023c7358c85005e01cc3be881710721ed43d385cd0f2308e417681ea81ab042408580d50f220582569c6ed13fa06941ac83f702b605ac0b985051b7234d46d1812515670814558c075151f1dd4533c85f0f02269616581088ddb069421184050dda104420c8d030e2a13740b5850519811bb60d284050dda1054822871509ba05ac27b85051b651bb6211840509ee349c2828715198e1b860b584dc8c831c5426e441d806e01b21edc6e10dda19721c5c04f07c63e921acc423034a27f427b8421080a0f6c38a84dd09b205ac0ba81770a0a120402a806f083a3624349806f05ca1c9c203841116de37745b686410aca0f4c14d829d0716021430c86290136367c55889a506b21c3c4368a8e934b2b4c1188a6700ce0b0c4d2847f15d92a3e6ee8d9f04060a7403782e50fbe0df41088a8e95632acc55883510e1e2046805837c8c83104402a84071f4a18741f182190446315460a8d9e883b10742088db68903101c312855d0c29107620e834b1bb50f6e02a8423034a27f427b8405080612042088f410a0a377c0b580870126023c10c8e831942080c4d08f3d07c20f6c2b084dd0e3208a2240c06f05ca069439389fd08460fe42028ee9083a2f5c37985051b760e440b5814f09b6021c0cf84c108aa024c047821901d210f47358c85040600bc4d080730efa1dfc40b87dd1072) (ReplayFast.packedGroup 6 0x1d4c15f839702ee089c26e840d0c31072616f8e9b19e6108c2108e9f1d46072431d8e9d0d9a39ac7538ea51dd21b243b7816b17ae023c2068c79005e01cc3be8777102e21843da876d1b92189475081cb13420184747c2191bc300fc0434dc98eb23c3430c4da5843208e23b7ce9d09fe369231dc2df1d36108474f84231d4a0724364876f011618ea6aac43d098918ee6d284190c76330e79e817519851dbe16f8e9b19e6108474f84231d4a3ba475181c90d9208ac3b785031d4d2f862088d688edf123c1fc8bd70e2a3cf46d2815b02ee05cc0ba8d551986299c2088e8f1f163a843128be080cb072c1ba80ef04761ec4428876f00c7019400080629b8f04c46e1c4431ff537067af82bd1b770a441cb4daf9f16148c8014d69875235a425e4d6d889611145f14d6b875200f41e34d69889611146874be18eb21d4c15f839695a7217c3f4482f836608a216dc26505b50b7e0e486c905be2b4c4178b6f0116414a569c2df011607245f08ad31f9a371a569c6d315a5359e08e839297c30b7c0458be09acb123c2614be197c2370a689c4950985343e5f1840e9987123c38a84bd09b2322e3498ffe99133edc3634be38b8216fc32e4be185be07243648b6f891e1f2620c879182a6130a16fc1c907f235a416f87c9105e108c21087911bc22dbc6898be102d61c545eb808f081a126c645802f00e61df43bb881710c21e9c3b68be31da640f46b54be39aca3f2c0438619007e18948258efc97c30fe47814bd782d619025b7c6cf0da23bfa417cef50da63bba3c8c1c905be1f246b4822b07ee1e441ba812b1d2e1df43ba881710be1ed43c082390432415479f815b02e613fc4d28d648f93343c3698d088f230fe45eb8dc085bf35a40e482df0f922dbc6e28be11dea341c364882f081a1e4475c8149089a131a5f0c6c907ea1084685882f092a359c0a484c7087a11347d08ebc905f1b244174b6f8d922bb6247882f8292130a3e4c2df1ad20724202840708221f246e28aed1dea341c75c87918d9e3be40198be117ca1b241fc80730efa205c41c87b50f4e3e2c77986250f22186430b87170abe1a7c1428051105d1a7e1c2829b0d3e1d723c8c3f904321e42576cd6903921b242108d0b1d7a00cc039877f0fba1fc41fa83b313fb10f40a484c08f930b7c6b481c90f923bd468386cf1df2104475c803300e61df43ba881710be1ed43c084c902d6023c79e8c891dee087411c830517c62f7c0bd84a307ee08e411b837305da0dc40e380d51ac604ec6dd47c99c5e108c0e486cf02d638c479e8e3285bf0b7c82a46ed85660e5a16fc6ed1ad20724364822b091e0b7c6838dbf1d2e04ac1ba877d0efe1dd440b87dd10be12f43da87f10f0208e410c843d07ee0fd404d8049010e056c0b98d63020e113400183b31d710b7e37687c91b8e142416f47c983921b3c37682df9ad21414211848f1dda330c6e58dc916de0b7c38a877509b2217c80546eda0aa10442038d6903920fe43e486ed1dea341c75c86cf1ada27f403a8ef90efa1c5479e8817010a20e430c8f8b0c4a3bca376c7c90dda10140e486c91b5e2bb468750598432415e0ad80869b5f108c3e486ed0822101c6b481c90d9e27f46d787c91ad208ac7768f3d06ea0e7410989da8ddb1bb482acdc320a736fc2778ef09b8710842828dc29b8b1ef477b84291de11ef621184211e111bb63768ef50a0a371a376c11d0456026c2088d6903921b3c6b689fd1b8a3be479e815b010a05cc6b187bd0dd937160e486cf023a012420884071ad2414c6d7c15b010a05cc3de85051b5d1bb61fc840707ee1c5437686191f1618945588d0c9b5f0fe46d78dcb1f161c546e286250c31414e2028d6904563bb479e84dd010e0dd41ce90518c16084c5484d6d8846341c6df807506ea1df440b87b5043a08e24fec22b013601246e48ef71a220dd474b877d0eea205c42f87b50f0208e410c808702b605cc4fe8d6ca09f07dc2e6504d891e3cf47f084dc9ee33dc4419504b83960182824c027081d3c0e7838ed31df5344e1fc8d131e2a3b4c7814c8b87f230b46478ed31915411638a86189f6710447d950418d760b6a81fc3af0cb94016074805c9f270af41cb4f4387ee20c441c885f102e1e043be8107000601da6b3cd0b024a359a786c21906de08e23dec8390f7a205c65a877d00e937861fc8f131a223b4c78041c98392389a6ddcd631d823bba6d6c43d096134de0b98ec08f9336b40b987c91a6e04946614dad823a36b46618e850f9136b608e812b026204946e08ec11a6d35be42087d89ad308040ff8d0e97770b2c1894b618fba1dfa386c03107650b7e092807483932d840ad842107ee07240b581631d3e36ec6b3808b05be342a0e4cb6102b63ba421083f903923a7c7518da502e605d42e68d550e1a299e1fb811f1f251c366798bbb08463a942108e9f09fe3a74233863b8a123a9a233c715091e10640a984bf08ce13620e4c1c9084238aa0e4cb6102b63ba40b9863b0392299c38681211ad11c363868d698a1235ba3cbc8410f2d1c361fc83f71ad21c342e64d698a123c52533c63b0392140c6e5463b8a0a18ea504c7af047121ce10c8fcb04721f5e3cf885f0f591f26095812119691ef61fb870d94ce20c231dcb6102b60fdc6f08c5116de022466182df824a3e4a0e4cb6102e6072416f863b0242))) (q (q (ReplayFast.packedGroup 6 0x1f1c13e82cb16912d9e1ba820104560fdc36486cf0da63c846b88a6702121e0442f87ad16ce3c6c5b7c62519e52d9e11d81cb0112325204ec3750402109c20f83f907ee3c7c6bc86d30b9a20c4419883710be218442087810f2a1f6440a8107062e12c401c809d04d610f406480e90319019620f8065023a04840978a219d0a35c2032c37504020fe4510849b16ce107c2138a21093601941ba820107f23c7c3698b678b9a20cc41b886110821ebc3ec8239062608641638a8f810e007c08d40658112107c3698c950d9e3c843648064944302241ba8201084e107c1fc8e3d14421734419883710c221043d787d90626299c2808a8f059635ea547c3750e2a137420682cb188608e411d8219039618643128d7494cf0b2c6b84a21883e1b4c71a40658402107c1158cf30c4a019478d400384020b340e4841f07f20fdc6e686d30b9a20c4419883710be218442087810eda1f6440a800302b605cc69c81291349000e0e4841f084e37541668dcd107208ac510800306260b1c1658d390936045c26e8715073a1c0c7364a21823a04a47428d388007072420f84271baa0ddc6eb8715059a373441c83f7096210f426e849b083e34e41b883730112314c0228b6316ce10941fb803905960c5406a810b04d6071c04e8003200a032241cc2cd0392109420f83f9107226de78c8d171da63c9241cc1c9083e0b345108375045635a40e4841f059a2884603837507f20fdc10089b702b605cc0ac8a670da617344188833106e20e442f88611082205c3c087950fb220543be8dad16dd299e68a8a8f1ae126de0e482cd136d1e4e40c8792936f08ac20f84271442299c79f8213044e08046038375136e056424d86411a6d301e095812f1a2926de4ed89b7072e060c15e895894cf0fe478f8ed31a3928861fc8dd31b9a3b4c66248779d8235ea3e4c00f03d91c3600281ec8c1b048465b42cd83920b34212841f1c6e299c115839d083e18346e9837503e6107c2138f2f091e10641fb870d02b605cc6bb81210f921b241658791862604247b387d48e1b137443b860b0c222444207460d891e299c20c822b073a107c1fc83f5040218341ba87910b9a20cc41a886110a21ebc3f68a2102e6301c08e8121097e10f422680891ab61c346214c0786ea106411588730c6a054c4fc8891097e103c33d85c10dfd28861158da510ef137404380231b722882439c87315211e4620c86c90f211836100848f14ce08ac1ce8427083e0fe46eb8dd50d9e0ddc2e68833106a20dc430885110821ebc43b87ed0fb218340b98d39083e10641fa8bbb0112047462984bf087a11343868db08c1b123c20c808909ba314c384873d0d2a123c26e823b047207140e582191ba2021c011840f2056183456e85ab0cf24132533cc07084a107c1fc8d171e523c9410186cf182e299a603c41f0456123c60383751a6e35a668d81ff1d2e1df440b87b50472086479f815b02e62a3c6bb4d3786ea107c1fc82011a6e056c0b98d690d9e173441b88391082205c3ec877d1d2e32dc0908bba9ad3347c5478d7a9a6f08041ba822b084e107c1fc8f3f09ba086469b86cf0b9a20cc4308a089a6f0e748288f32980f0fe46e98dd7198a080436785cd1072205c3be8075023a049469b8d3888cf0ea41f39036859b07242138425083e0b346038f251e5e374c79e815b02e605d46bb8a8f08ce346a547c12107ee07fc5478e96859b07241668425083e38dc213841f091e38f438a8f3d09b205d4349846694432884548818110e701ec4fb42cd87f2080416685cd1072205c3be81c910e6299e212841f1a2e3a5c6e74873839208041fc82cd0b9a20e440b877d10e620c442f8781083e0fdc79e815b02e6299c74b8cb7024226925b7c3f71d2e32dc0908107062e063404e826b01d2031a533ccc51a7204947a14873884e107c6ea8e971a390b3653386c903922dbc20f84251b9e107c21284191d3e0dd45fc8bf5084e3c9c1008089192e3a6c7648d69081a12546b98873059a18940328f22859b35cc5fa82cc9d37109420f8089192e106474f84271e4e08041fc8e9b1f6218947914e9f823a048426184951ae53a6e212841f06ea2fd42138f270f92103424a8d7310e60b3630c8f630599299e0e48a670d9208042138425083e38dc24784c3097a330c68e843d023a08ac1fb83f51baa0dd474b877d0efe1dd440b87dd10be1ed43f887810472086479f815b02e635e4083844d00060ecc7674a6788221b241008425083e08ac1fa8a671a2e3b246e7803306ea04ac039877d0eee205c43087b50f2a08e410c8f3f02b6063423d8fa094cf10441008427083e08ac1fc83f707ea299c6628d1d19f23cf4679815b02e6189465b8d190242148c7c58831106a217c42887810fda041c00183b494cf10442028427083e08ac74d87151e7a33cc26c815b02e6189422a8201083e0fe41fb83f51d3e36c46ad8ecb06ea04ac74b8a670efa1dfc3ba85cb102e1f7442f87b50ff61e0411d81070aea00241e84e9f84020fe41fb803300e61df43ba881710be20e43c08f8b1ba235d409589a499e71c546794e9b840208ac1fb8dd506ea04ac74b877d0eea205c42f87b50f0208e410c8f3f02b605cc4d28d788edf00cc29187628c77072c16fc0ef00c507260e482df1d3618ec045876e9d3b05cc7424e6b906621844044cf38eb2) (ReplayFast.packedGroup 6 0x11ae349846a88cb1a4c23244698d2611a24d5c59f13552dbe1d48f6096cf10f425f4837892620da5a4c6c90981210e40b884295a714cc29d865c95630ea41f883c294430ea45104a7b891e40ea53cc2230c2d1dde430877714cd0136025804c94cf07f40394a2187e240da026c04d053527f62d785fe93f30d6402f82ad1ed526de7e281cc90ef00cc43b4999805e21da461c3a9206d1dce3ee877290ef40840384873808a0d6242cc0450b011f1e13e86451ee61f1a424c2bd018520e60b7829a906f124432e4835801e042a3b1c0330ec520ce6e28425084e3c9a0ebc1d705351836419812b0c1920ce66281251a7120b67c287868f9f09f43f387ce8f0721843c14827904e04a40978d38904f37340908d70902b072c03147ed8eda1f6643087768fab0eb420747c9805e0b323ddce930d9a3a62337c0450cdd1a7e34f80708f6f09947b147b5922e1cbc48947a782c63b023d0c6bf0e451e7e36985cc8f2b00bc0e580731f2208ea0d2c02f03491e4653c872f14f51e06569879e8e2f1c5c11386188eff410426142dd84ca0d9c16e469f8eee21843b685808cdf00bc2c0c0ef00bd0fd645588c90462230a1b8c6530b8215ac30e431385962a220e4c00503d101761ba82388007072420f800300ba3abc1898371023a107c2128eab02d6023c63d8203005e3ad403986c90efe1f743f883f51d52049c7428d5687eb107c2128eab084e3ac45df8bbd07ea123c5f084c1203e3a42189c1c9083e01740018eaf06260dc60458cf48627107c2128eab011e31ec02284271d62080c0178eb500ea1b243be8777102e21843da876d06e23aa43668eb30e2a2f5c030840d03960c4c6e443718d92107c2128eab084e3ac45df8bbd07ea123c5f08e9113fa3e8202ec0030116017206ac859104d017600181c9084a107c02e815b02d6058c6b981f31a2e04941fb8ab080bb0724001866f084a107c047805d023a0dc406a8c2f024a3b04621437186e23c640988d1686e304741b88d1502523a1465b4371823a04940988a2081ab047406a8d17024a3b046b940d58b023cf41b880d48b03047468d81251d8235da1b8c1f30d9e0dc21b9c7dd0f6d035608e8d1f024a21da02ec003011e072420f866f03e610941fc805d185e325c64c80d51da6325206ac08f07f23cf464d86cf1bb1017602e81c9083e000c0f9842501aa0dcc78c8d171e4a1b4c75a43738392107c71d81c90006017406a841f0cde07cc1b8841f03e60fe41fb86cf0da63454790807517ae1df43ba849b102e217c6b88a670f4e1e5206ac41f0cde07cc21280d51a2e2fd45fc8f251d6a01d436486cf0efa3ca440b87b5047208ec10c81cb010e3c8c02980510c4a0e143ac87170d3d035620f866f1e7a38ec20f81f301aa0dc675a8cda81ab107c3678e3e80bb000c04781c9083e19bc0f983f900ba03546178c951da6326206ac1c9000619bc20f81f3011e017421283f9136e0724001866f083e07cc047805d06e20dcc1bb836f02f610941fb87910b0230046028d1b1e6200bc5eb807509361dd43bb8d7710be218416587810eda03540e38f7a8b03000c0e4841f07f20fdc2e68833106a20dc430885110821db441687ed102a3ad468a84b1087a347c38a8bd70812101424c85810e0a19e4338875b0c4a34640e58f8d1ef633e401683c68b031d643ab86250d2a34640e58f8d1ef6160467c802d19251e4620f86c90f421b4c68d8f31005e1c5403a87590eee189443087911e551e8620f8d151e4200bc38a80750eb21ddc31288611e361e463b682cc80bb0ddc212841f00ba325c79e8c9a80bb0dc41b9836f084a107c3c88d171e4a3ad4017807505da1dd43bb885f10c21e043b6805d1ae604ec760405d883e10945fb8bf3008a05ec1fb805c8f2301141b8837306ee05ec212841f07ee0fd42478f3d182a3cc468f8c11181a303c75a802f00ea1b24176877f0eea1ddc5f087dd10be218476887f10f021db41d98061087a071c26080d5027635ea337c41f084e38f218bc4310cb9017606a81c700ba03a40a4819e8627189475642cd83963dea001c1c9083e000c705406590921912001c1c9084a107c1fc83f7059a20e40018f191e4a373c369812f04020dd42e6883710821f6440a8317062612c4135843d059602746b9400390720b340e4841f00063c746e9812f06ea07cc032815b02e635dc33782cb07ee1e42337c1c9083e000c166883900ca05cc6bb81f31ba60dd478e812f0d921b4479882cb083e109c797822b0112326433781cb16de3caa032c41f03e6374c1ba8f1d025e08ac032849b0f420e743818f310da21e9673689f88f43107c21386411e5d019620f8d770596374c1ba812f07f20fdc03283130fb21f54420885f0f4a1e563c082a080cb107c6bb82cb1ba60dd409786d11e62107c2138f2f0e2a35dc6e980891932300c032808700a219bc0e58f2b0c4a186443985c11ebe0b8407789988cdf0fe41fb823b0f5e21843c187a105431f24085406587f2086411c87af1efe07aa001c839059a07240328002813b00e409e80a101950196032841f02e60274090812f1ae10276032817302b60dd4100841f07f20fdc04e8b670b9a20cc41b886110821e543d787d9102a0c4c53384b106ea0c5c3378313083e08e411d818d01120a845dd8c4285430a841a981ab04b603ac13787bb10ce)) (q (ReplayFast.packedGroup 6 0xe40a9807ea19b114469b50cb890e423a864c13d0725431e01790c5825a01c2861c495023126667bf87d90b6207f43fe8073090600144cc81188e1b3dfc3ec85b103fa1ff403a807302061c32860c13702ca0e4a85fc48f1f6542f634685aa9f4f17cc2f686b71f4d42ee00a87789d3f14e474f50b98dde130c20685e8a16f16f42dd844b088a197285ac0450eea1de43f9901900be11d41e650b3a062172a407c773101d42c638a84dea14342841e750af8dde12f23fbc7f7101542b62e590ab9cd61dba854c87317c5429e01790a58ede21bc03950a3890e1ff2850c5751ef5427e2868fa49a1f0eac6874daf874a36ba69cc0311a7142762dc8618a1371a0413950998b8a083a84bc3f116dd4256286865ca127126424b907aa12306e40d450438c52410a847c5b10ff9423628681bb03513f3e1f38fcea1171c5430a50898b6207dc0f450878b6207a27ffc1191ffe0452842c2a50d0d420e14a82288f031e041da5081898612fc33d86b70cb941fe1b381188daf207436b507d893e127483d4f719ee2172a83dc5350a7a197283cc1bb0a2a06a283bc3e31185075e01a844d10ce0314065868101f609ca0e9c1d303ad41d633c8540a0e7122c838c4290f9541be7e08076a0db127c1b282daa0d704b47d05069844a089c14d5067888e3ea2832c17502ee0a6a831c4371d8541860a080a102310b4e16981eca0bb417442c4d7990b2011421284591af1417e20781190d860b6a82ec76d0fb221e27fac0c51fea032a82dc1fd16c201ca22fc45f08754156051845d0875414e0fe85caa0a305742458106a0830144029829a93f3109c4fc483982e220e281ec0a120060e4a81dcfa9081d26de0d689b7106540de2e585ad081d3e861d38fa0a06718642c1861ca0531fb442c501f87563e0a809c0590535402e2d785caa00b105c37a844f09893df62dc8f7ca007131408c8fff86ce1f9a06dc3e3007a113406280cb01b63fd615b80fc9fdf3f040384fed83fa0ac27eac51b1bb11f1e01c807e85a70b3c16987c69d6719dc7594fcf882614e464b4fa188863e827e6c0c30d0603127e5c2b504e53f160398fc19ff20ed27d4c5bd1f4f16ec32e4f9d8186326c0624f9988b20f327cbc1f50b6e369c5b088049f2b20dc32e85bd081d3e4629c8866818f00bc0634f8b8752104c2074f2f9e5e1f227b9c65908c9217e2dc861f10bd3ace15c86a490e7028c21d40cd9d6621ca063c44307661fc45b08ed28033033400c80c69ed7369c3f683589ec71f647b0c1f500e53d6e10e89a09eaf058c0434f53882614d429e83bd106e13142eb840e9e87127432e4f2f8eda1f647694f0d8a1606b42a9866b1e07209440b85289deb105c2f487d58dea1b8c41b87d50cb93bce0b18d729ddb0d943f34ee99d661f22769c1f51b4d3ace3f68da69d63105c757c6ef0bd13ab67b48f789d571dd403b43d188e20f42754c54b079d3a9e0c78086905314dc7f647ff8a52207c3ff476190521d82751c43108c93a862dc86230bd93a7e2dc861f0bd93a6e243810a9d330f341d987f30fd13a5e209853d0be219ec1e34e938cf61c02748c7f30ed5120638a84809d0b00e40654d778c4a190438a8d769cdb1c5426c4dd98d92173a6e2c6cd0ba136e62ae83d69b5b19fc2a04da5809e00aa6bcc76b0fe60f326bbc40d0c2935ce09b83929ad301546adc219010d355e0198d3988860eca69bc4490cb933d624d86408c8b1f943224cf387ce0f1264dc68304e532667b38487021600443e549f98a9a0f3a4d3c5fd10861fe24ccc2c703d921e6017807090cf104401e844d078d219601983b290c30f84461485f8aba185a07cc2031b4d03ce07980f90535214602a808683870a6c2af81c2909f1b041b482da909b15747d2484b80aa0d2a422c00b03d1210601789f88eff09943bf43718ca20dc241ec41f13311dbe20f842a85630e943b7417d82fa0ac2419c68b2065206623f89a68d331a2c7a945558d1615522a9c68b0aa50ece1d283b2876f0e941db43b5874a0ed2343c6870d311c2e344870a8e1f1a2438743cb874e0f2a1e8c3a707a10f3e1d383ce84df096c13743cd874e0f323d3c1370f4d1f9e13290408fbb20cc3dec41f0f791e763f3879c8f531f743d447898fba1e223fec8610ff9123640c848c8f1b20643c6481f908a207a032c86700c920764338864902f219c40e47db902e1f6a409c84110f1005642880148fef21443fb47cb90be1f2a3afc85f0ebd200e42f883c8c8b213c3224801909a19123ffc84b0c891236409848c8803200420047fd8ffe10023e6c80308011f2e3fe840084fb1f3413e47618f9609f200ac76100291d7e3af8014992f00dc1e14c938d1a404a354c7510d5131ee3488fee98a71a447fa4c43886e40a2608c68f1f8130361618fce8adb1a442b64c078d223f52602c7491f4d30063478f9497f31a347ce4bf78d1a3e5a5fac68d1f512efe3488f9887bf0eac1ef43d787560f5a38fc68f0e3d0b8e13282e285c3099417047218d1e1c8221dc3ad08751a9e34686a68d471a3435146a18d1a1a821e0c3a907811c9634787248ad71a442b5456f8d2215ba2b3c6910acd2ef63488f5a8ad31a442b443dd87560f721ecc3ab07b114661d78518877f0ea41df43c787520f1a1e2c3a907890f0e1d483c28353099c0d44bbb8d263d5a231c69308c5) (ReplayFast.packedGroup 6 0x12fa8acc86522b217ca817c03b205d3b060a08ec0a3e70f8c64b51ef84ba096c09591eea3e3124c83d51ef86ea0c3a8f6c045226d47ae20f9160a3d312540a284c48273059424d81390229451616286a48fbf00cc7b0437da28a1f7c1be40ab815600aa8f3c43d1ff9479601f8580a3c704b46e1486383ea2682244c4890ed2218c36c51e184060ac2864c40f207f0eb481f50038832054c0508495200643228efc13d1d390036003800d00c1477633a86a08eef10ac3bb8808a3b707f485347ed805e1f243f6915c956300f455850c1893643028ecc4131ad53e660228f98a3af01143ba91d58fe63e628e9c03707c60f028e8c0a10235473e2188462a0e3121483851bd8a36219a193c3271dd93f6e8de8fdb2109473620d807ea39702840894f99884a3e628e4c54508261502308c611081d471e35886d8a38b19b413651c38cc215e48e0c2af0d0d46fe334826c9f4716947d151bd8cc609b28ddc2b3237319f413951b78e9a0afc7bb51b583fa36528d4c14f235146ce33886a0a3631ac480651af8e5a46b6356870aa3570d9417148359f1e3d9c0f581e707fe20d28d4c6f30985469e28d8fee857319dc15c86a6a34b0ae433b8272a3470ce426251a1824a0b2c8cfc077062a35be6b7877aa33b21b43cc519b8df617ba8ccc73f1eed1f4615f87470fa11c6633a854882db1c640b684dca32f0cc41ce486f90de01d28cac8090edd464e09680749d2b08dc15382389a033a540ff8d00a32307fc0988074a31f1dbc7b1cf6310114636017918b80e61f6440490dca3131be432e5145808245128c3c05500554616205861ca30705c4050905ea1e716dc8794787808a1e1c3b75181835200aa8bfc3f90855326616585b7193145f62cc83a0a2f734040fc8e949ef700842a18fa49d231ccc2ff49a7884e269c8b0480f809e3e923c3c80f00c10ff60228f7b1d2227e21fdc3fb00220ff48bd82cb0f0e3e140f6517b859604a4085484d80aa21328bcc13f1d3945de04f80f5019145d6069842aa2e7108c2108ee0a1a710148695171806e0f128b7c2a504dd45b612e83550f9d15b61e9858d0ad91c3e1ad870ea2d7142c2aa469d84461a72850c0550ac63e92824c0311012201c40587eb0fe6406485083b485af127c16b90489f6316c47d845b58b5e16d43ff51698b72105c87187a1081d448e891912a8f9b16c40fd82cb08021f343c28f850216003c882516786ea08ea2ecc12b00ed174e2e985d91479459601883b28d330f9c64b41e983d21a628b1c417081a17542625161808a0f3a8afc6c90b9145761018072a2b714d429e88370979456608e8b66a2af080c642515581c6119221dc0a90875454e8008070a2a33d5414d914f870e095a857c6f10bd5404e24790ae80af015c809514d882a0f02437c86f0edd452e0b9811aa293123c26c514780760f1a8a2c0430f89006e012801b0191450e28384ed1bc945060b882daa27f0eac207513d80aa0f6289dc2bd073544be06f8ec2a25b0a4414080fca093412408c4cef88220f1a3fbc3cf0fee10aa674c24b07392a362088037078d276e0aa801893af10640ab807e81773e9476140ad817602b4015430186020c1c17a8aba85fb0bf454289d705ce276a542c2fd05d60bc454049e384c62a344f18a8505f2275a53fc55d00aa276623283de85fb276453f82fd150d278e54682f305e2278a546c26504c62a3453f830b13b12a4e1328263225d268e549912d13452a4e54981fd03f633a2549cae919dd037606e8a93150a0b9c54640dd81ba2a1c1798a8081bb0bb417f8a7e81b3037406c802aa2730524226803d019544de018805ea26b00cc0394e8584c609a47425133829e44c637984c0a25f053c1c886f3068544b61018ae8a257148c1da51298c42439a893c531106d3fbe0198feea24b0384015511f8ac60f7a574ce0103fe38424d1d11f19c5267e4cf847508e6268a4cfc99f08fe2ba2891d01d085544860e58c70a23f080c1008cd4a10b198c8424ffd80663ff288ec40d15df1a4434786149377015c7d249a9938626e417989ba903326a440c847508f62bba026c04d00d9446e2d784230f95444e8898e38a233080c2e65117828e0e440cf4107824e121c0835115901210aa889d11309ee390c0a49110a227444c27b8e42a22738e420b8e530822387c20c8ce103fa2d22263c7791f5a0ecc21e84c18982101426351118a0a364a887c11f040601d2862c0332189305e60b8076a21b04ec383510b859620143d481eaa21309c4061510783ea079a882c5b103d92d2601980730fb220243bc8fad080a0ecc215843d16923212881c0450799440680e83b2a1ff049c2f9c03300e117ae2f584070be543f630490fb837e15a287cc59f03b543de24d81168d7300ac64181b905351ade35b86b9081d43d62b98698a1e708740f550f187ca013c42650ef875210442074f9b93563e6c1e24763874a1d8a876c74106d6182c60850eb8e5a43a61a8837c869f0d3c1be42dd821e0b72873c5b90bdd439635a8722855b1de43ec8fad055a0ed2871c48f081d43863118616a1bf10ac1fc85caa1bb108c21550db8e2a186a86cc04521af27e4816c7f70edd26de81684d906da1c820f4c1a3035e07a2156c0450eda1fd402f8061079e0ab44db507fa0fe0e4a86ac48f09b5434e20685eca1a304ec24a84bea19f)))) (q (q (q (ReplayFast.packedGroup 6 0x3a6c1db8bdf061a1df43ed8b4d167e400459b4b4d961a0c343be8f85002a097412f806f05ba0e0c0b98b4d1e7d0c36019807300e243141868b5a97bf13fc5ac4b0d961a2f7c20b86fb029e17c420684c297bf2c3400a826104ba097c01983a517be2ec45f68e9b168a058c0fa8f610efa1dd47c2875f1d1e079a5efcbdf17232e4474d8b3897e72cf474d8bb497bf0054130825d04be00cc1d2816317be1f7c3be87751f0a1d7c01f80870432441a5efc4f717692c3658684170df617c420686fb082e05542614ba184ba097c01981f51ed23d82586cb0d17da2d8c74d8b45027e3a745bdc4e917e52dce202840d0be12c365868e9b16e213fc59b4b71827e3a741c1c4ff07052c562728bb6961b14145b5432184ba096c019832093b33bcc59e43b784ba096c01981df09fe2d645ad832183fe04c48cf42dd83ea07e45d442c19d8205048c141df80662f045da8b6b022307fc8008d6f00e500560ef8623002a0eda087c3f31f4900560ef862f0c46024412382550126005401983a516e62c345b191a10b6e27642118809082e1bec3ec87eb0ffa01c48b284831aa900565d0801520ae043c088401584c2097c01983a5003e00fc04080152176202c08e811f025a485c3838b9082232ce41608345028a0b72087d057167204440438b390582043a088c3230642021c08891fd05b927665b18b6b1d362cdc09f8e9d070713945b841ef8d26038c14d41df81262d440ef83b7174207bc604851b243507be0ef8ba1076e07bc019808120ae0b042f5851b24120e0c12b838f05ba105c1fec1451a250e0e1c181ef03be020482b803301222e841db82c10bd6146c904816f02e60ec40e28251177a043c34085450cb227640199219162a2fec1fe8bde85bb306c5c442c1974200cc37d922f16f5077e0f7809307060e942dc92131832077c043801f007e014c02a90bb180e0474900812b21a6045459f41df983216e40f7861924260e0c12e825b076202041b681df04ae0b0428685450c921a0416d8abe8583097412d85eb05ba487a0efc09104a206dc0ef82b5058230742f590e70a36105c9138fee983b0db412e825b0fce2aec0c5898a983316e490981ef07060e948cd8c19010e00fc02980552176301c8698d66983316e48cd81ef0c320e0c1b68c1d04ae0e3c60c8de10e4617ac87386490ca6472260cc15b183130762dc81ef0c320db490980930706024412881b703be0a1415a8c1d02f23784087c341021e0d226f0c6f121c930762dc815b233630660b9922c83df00cc10c8223010a0edc5d08c090a3616dc0f74c098066434c2f586fb1ace2dee03887d9101243745c44b5f8d2242f25a6c21903cd0ede0198b5e87070244130825f00660e9404983b707062d6c58681f900e61df43ba8f850ebe480c9058b4c87070edc019838316bf2dec0fc920687070edc04983a504460e0c043801f007e42ec08e9201244e04ac3838b3e870716e490985590abe088c30c8aef04b20db41c184171dea17bc29b86e30dde19741d6916887070db40ad825904ba096c916817302de0a6c7aa825707060acc7e88abe876f024c1db8b50969b01145b985ad16be2c1e2ae9212876f0edc5a68b07082e1bec8cd85eb081a146c043803f24192c1e1d28b071bc242ea583c2591ace488c096849f21a612745838828969b056c5a684170df6466c20684c304c20974019811d028a01c43ba8f67020a2ce25a6d15102b6098412e8033245e01c43ba8f67020a48a46048c19169a05cc2728c1ca45f04b45c85151876e09641d285b924262bbc30c855f233648bc043801f007e014485d9151023a488c1b48112a45f09640ad836d245a05bc8a8522d84c20974019922300e21dd47b38105169648ae27f8b44876f024c10c8223010a2d44916922f0b5a10345d0825d04be48ac37d83b70bd548be91685ed0bde14c429b86fb0dca2e849148259025a488c6b38b071e8548b62028417174248ae6b39229a4522e226b3cd672445306e27f8509183548a62118876a0af098412e8033023e01c43ba8f6720ae041216ec25b0bda17ac20b86bb2376021c91382dd13dd489e095812d1781489659b8e9b16d5488e096811f1695488620b86fb029e35923c0c6790a8907be12e825f0f0207ba90fd1bb157d48760958876876f146c1db81eea4372e2490cc03321fd485e86e8b44a34343745b14c9983f24682542c1291931036e06d88c286030c0454250b9882e42e290ac0310b013f6e1528fda87f7004c1fd45d9805e17627d8c1f71f61484e11190e0a2ef00d48bb51af86a246ba8b7c66322dd33d60b28cf4906715d4419521182ee0dac04350cf8832433a8ddc32f2375453601d914ca28f10548a34c4381be322a606c69318851e8e3398c0c876f00cc3d18f851f5a1df41db85f31aab04746aa520f84ba097c2db81eca41b00cc1d2826104be1d7c85d87e9023a35541db501da03a10aa8cdc4172335482e2db9202a27f125489f4f699ed207b2904d0ff1689407680e83b4a40f01cc5d0877d0b6e3e1490152058b5a480e12e825f03f207b2900c11f024a2d6a8ffc6ef23fb105c26151fb892a04ec26151f986f608e28fbc1f51ff947be37d91e8a1ff0ed480e90dca00307fc8f74e9b824e43fc800826104ba3a6a85dc26104be00cc85d85f29fd73fac30a4bbd8a1a16245de51f5891e) (ReplayFast.packedGroup 6 0x10642478d0f1ace433c37c820e96a30f641ef855d07e519162b283de82bb0484165815c80c3011420f80311012201c40582610fd61fcc80c9165076a45847868060862714146898e9b1782141418983a516aa2d440188d9721ba20243f583b50a3e45944068843100e40547bf904708461494322431388322d4c5ab90011b160eac28184eb1b32364438a8f3d091e2dec871914902e617042df845d1a660b8c84081f71f62055c6c98d87041e189418950018ede3e5640487eb22ca202c80c88070fe6107c7ca4ff983ee483c3224f95a20611c48f64f6f82a612fa2bfc47d0afd078e60680cb018a0adc0f14ae7a19e359c0f88ae69ed3083c8674f438b62413a789c1f1219d3c0e165812113e13a6e2828c4a9adf35bc26e4e8f8aba0f7a6f0c339019537162d785cc9adf1c2410c85fe9ad30eac1604d678832054c2624d5b86ea08740f982388aa7142c78185529aab2f0c04d46458b5e07dc10e90f30f96173411c8e950bfe1ac4176842d0c8a43aa69dc7050ea92f0e0448bc319b5344e27b8d8e993313ac6c84c9188a6032260ec2912105306e2918d9298330bfc7ed4c0984d2098c0644bfb8846107c7894bf3885634ec11b40f5806a03d404f80c481f703ec13889da80bb080402e4bed81ea027c0734bdf82aa12fa5e1c08917692f062828d94976f14146c24bb58a0a32fa5d8c48702521f325d4c4f30fc12e861b28228969707cc5a54b3d8b6e2cf25c8c15b1ad12dee0bb822710a12dd6606802a96e307dc7b74b6b843a17fa5b1d0311b892d6e04e813d0832125486791a320052d661138177010d2d3e88d8806814b029408d4b4d892a1312416c1f302420b2c879882d02b92d2e1ba8121059608e441a87ac968b028409e80c4822f125408b4b3fa102103a59ec21d0bf92ce60a284c0966f04f48e54b1586f608ea586c419227d200e4018830960f16e458342c1892a0b024fcc49520c1276609581311b991f7e347869302d613823edc38d06911eae202840d0bdd1e3e348869300aa0f7a3bfc4170bd6458c2f8475f80ee3fe41d946d58846108479c46438846107c648463f883e108464643b7840e0e0e37d85ea862b317c27e8c548623081c8cd430f882e3e5213cc4170bd2103425e4277884e440a130c41f008a412212fc62f044616e4822423d89161f2a10fc04513f10576245815d0211079e1318265068d044613482650231042e6c781271a6503fe0199022802b08f4088801503e2098412e803300e61df43ba8f851ece03fc08583b71c161e9c5a281250efd042e00a81f1006601cc3ec8809062103fe088823d0216024c07f410b802a07c4019807304be1df43ed8f85047a044420b84a304f209dc12e825b0b8a07b40f3920f07fe087c3d5881d061e3ff4085843d0d921bbc1c183151932047409584bf092a2cda1c1cb5b0a123852187c6430c7e097412d8b631c1604ac18a830f06f21b52085c03300e609843ba8f6704ba3ff421e84bd0982125408e810b0a0a2cda11ec23d022200540f8826104ba00cc03987751ece2e841ff838302162ce4186c14506190e0e00a81f1006601cc08886fb06430474263430d8df6105c689423d802a081c5ba41df88863ff2088c111002a07c45c88033074a097c13080730eea1d7c01f877d1f0a09741864111847a08ac19081df1d360edc1c1922502222cfa1dbcb630222382a1c1c22b03be00cc1d2825f04c200540f880730eea1d7c01f877d1f0a09740f38219010e05cc1c14321802a07c411e832117222dc45c44321806601cc3ec880917da0c468bf8ba0847b08f404983b717610c360b18b14847b00540f8803300e61df411e8bf3244a081c1888e9b245508f600a81f1006601cc3be830d062208f45ef8bb0847b0c3400a81f1006601cc3be8311074a097c13087750ebe00fc11e84f716f62d8a11ec173047a021a188c7db1f0a07c4321827904ee18fc12e825f04b617145e08b6b02560c54187920b03ce0de410f86d5103a1eaa186c015040e0c32088c03302210c365da8bf3027e3a742718bb682c3127c7a1401582c2146c00a803305b9005600a8b7485bb3f043ef4161802a2c340b0830d01fe105c019878f05ba07fc039877d1f0a1f6c18892050be10c460ff825d04b61b243778315062204941bb8b4e85bb0054130825f00660e9459f83210efa1dd47c28f670ebe00fc16e89d904ba097c58acd5b03cd2766130825d02b605ac086848b17851e3e0b087a706190c8600a8033064103fe130825d00662ea407f8b3d024a01c43be87751f0a3d9c3bfc10b07fe480a07fc0ff092a2762186c161161a0054019830d1762382c0888b62861b0054130825d00660c343bf878f03fe01cc3be87750fb21f6c7b3880920022cdc900810b07ee10aa3c7c50516b51dfe24a841701420504760811902e21dfa190c2dd00e50c362828b5884f705cc7604161961a005418681611762382c5f683211d361b245a28b731de505861868b0d002a0edc27b817b04f6098432182770c7e097412d85c500662f040ff80730efa1dd43ed8f67162a2d2c092810502160c54187848b06ee058436a881d0f1d2c560b18033074a097c1308bc103fe01cc3ba875f007e3bcc09b8405081a472c0438eed0be10ede5da8bf321822c52186cb0d002a077c1868bb11c162d8c8628d6f20010c3600a8b0d03be)) (q (ReplayFast.packedGroup 6 0x9843b74b4f9ade210c40690dc80af015c23083de969b1a3c30d4b4984e20a6a575cb4f21b92ba628d8fc4940f0fe42e649dd8d1a1a3c3ad49a5a20210aa156c033055920d61658125106a3aaa3afc7d90fd64562244c033097a130c21e811d0ebd08f60a08495207901860a08b4c80bb018402e8e0080c308f40fe8061047a01747fe84eb087a110c6fe8dfb091e26940a48488934b018402e8bb690cb1e9c69f4845823e34fa244cb49097d070e01990a480c337e402ec0611c76070c02e8061047a080c6348da71ffa1df421e8443206238d488e904e83a7118c326843101ea45dc0a382728387023c02ec23d00ba01bc04d405d80c208f402e88451c7503ee0aa80f480bb018471d823d006601846c6915d0ef61e5c3bc8fad0efa3e145c78b8b2292148c101804900de08442d8805d1c7a355c7fe8e35087a1224705815501ea03ec83480870386074c27781771c6d070e6ab8e3502aa012404381c313ba13bc08f8e3702e635120e1c15501ea38f401a8b8f17160124043806909de276c0628e3704e200940bb81c2891304ac244815b010e3b0410c8f451a8912261ba847b031901762d88035006645743be8f85208e40c45c68b890406016c10e8f7921e6446402e8489047208dc0d082c70d92382c713836f038a0eac1f28341015601b2422c2030ec512063798b3880c3120411e803300c2211410184f71ffa408c21e842322ae391c364904e908b018411e848109ee21145748e591c8a437440487eb10ca10f489985031cb5211601984f71ffa13ac811843d0846140c23c8a0680c308f424080610066211410184f71ffa13ac81190a5087a455c28186c9221a15744d28a23209e3902511c16b1aed26968278e48908b08f424081f5006613dc0398ffd09d6408c852877d0ef20fe4281847b1f0a4064726808f02d626945118851226e08644224a079e923d045fd8f5102d643040a484c122663bac4288d831d6e43b439f8125140d288e77f8cbd1e29269664f8cbd1959018611e803300c2269410182b12046108c72a49a580c218cc1d889a503ba0fcc53191211ca52696047848080c3120411e803300c2080c15884f72046390c21085031c9632f472b4061847a018401981f5204620462108e4c80c308f424083b1011e0fcc0b5808f099217d40bd806100aa42844288fa50432184c87e8a2315d607d41ad803300de01cc54b877d0a06084c823870f05ca3a54408823880c300cc27b85f5217a018477f8f3d0a063c52240c23d00662f048ae87d9101243742828d97047a00cc5e085030a0a080c81191570d923ff4254843d084242944d28d8b1b22363c2408d989bd705042604481891e120425e49a5847a2f04019915d0ef23eb489587d910121dd47b3820320463ff486e83f70842455c21e84a90d9214142818deb1bb6378c6f684c11e7a04740a0815502b634f44d28daaa0e3055489841178276045a18fc35d063e1f9a827c14909811226101803322ba1df4818900b0a3e14942d79119074a1dd482786af208e47e489f805d20e2122260bc6cd182d454641c8850a0a3047c8a99050a293148c71c41d397162e3c0e9513f806645743be8843208e40c410185af084e17fc88c8e95047217f411b91af0aa246740e75051823e4142891c6790a8d44763648fc29adf108c6b7511b884603fa156c41f055944360018e29220f053c26045b5807e3c322d9c5b30b693d8e7b190dca17b463c647458f8b1e18ca189d11d182908f6189808b047a336a7fcc2cb21e53c360b580869adf16bc2fe406180c21dba11ec313011608f2696c4f71bf53446349868f09bd08f611e8cd2997b05ac79e4cb589ee349a11ecb33047a108c672823d0842446a11ec23d166713dc66e423d99c642f41898b33220e08f402a842b10121fac1d28031100e40547bf880d208e210c8b283b50cd6147c0bd8cb5043232f44fe86891ff132f62158807074a1e9c7868cbc996b10ac40383a51eae34b42d7913e847b0c4c85e8ce31666441c2158807074a35bc68885af047a1e9c65a4d6f9ade42f2883c42b224613242158809100e016c1d883a51ade44345a88c0d220e16c489fc23d196144361d287a7221935be7ca842a9667338c85e8031085620243f583b50a3e4594335880d1086411c7bf9015100e0c4c0bd83a51f2a448c88d8d6f166605ac247885109ba086438489fd19c935be6858d1102d6123c2d78d6f010d448e40487eb22ca10f44059019003e005c01f913701d20524062511b99be0c4c0b58f3d0a06339a696c8091eae0e946968cbca21b32d4696c48b211d2cce5998ff91a5942f685e8c28a20f058c88650bd811e0c4a85dc4eb19bd420e10883489f5f30341ef4d558366076a5e1c35f07311be61af822886272f0c1898d550df237e22e7c3b51f5e173a37cc6f91b1941861bb8dd68df31be45b3c4ef1c6d1be66c68c691c761be4573c4fb1c691be60188b670fde1fc48188f850ee621642c08e270016106424783ab081e16b486781f1171e2e2c7bc8e3d15ce111c37c4b6782a6123c20c803116ce0eca82bc58707bd413e2d784270f9541262d784270ff9400e1b187249aab336c189cbc3062635527d8c4ff1bf53c362d8823c90031154881448d891a20026cfc0312245343e0a981e286270c4c5db4b5589ee367a37cc419091e1be42278d0e8df3) (ReplayFast.packedGroup 6 0x44e28afd15d22bd45662099158a2bf00f48b083a904ce09a4015805522fe455c8af517f9e8a2c3a8b0cb5301162c9a8afd0a7170945760498b52a2b314e41f083c28faf3de410e87d7046d455e0fa8b76864300cc7f7832100e5452632d828d2291454e20985390bd145262ae908b14fd44fe20b81550df6123c262513791e20b9c47f4fc582a201fa4aec27f051a098c1348fc4822309941348113022202042048c828f0f0dd4464418383961e1a0c0c18303022572898c44d1fb944ae1d4803b1905449e0fe911b805e408a0f3c15503cd2d4e2828b52a1c300f40154fed88260f847f641e78df6079a863c417203d416e0fc8b7c8d3f00bc828811f00121a7a829c2230b7243826d2c26704d20eac6d24fdd82a63a12735c3ab009e39aa7a2c0491e893f1607e80c29f4f082c8e64f65892a0442735c035190537a620b8fa70dea17aa6edc055075644f47d28c0d0ac246026ecc537061d36de7b2900a9b57219c2478eff21dd2dd602a83ab16e9333602a83ab07e62dd689e8f7b16e92d765dd83de8ed314143b44b258a36376425e4b238efa39ac43347698ed2446a573c44d10ce10440aa848f20aa43bc262850f07fd1da666d8769005e2b9c591905b10752c8e433851b0b5e414a3b4c13f1c31091e12388508d73144c2b443598d02197210fc08d0122017c625805f043e431c86c8d92843f087c02f83a7164a431c85387690d72476c6ca862d0a7212341ac4769889a219c208851b0a72365435c81550ed1087e02f90c7164632fc86c8db7027e37a410f84f71bb5087e86c8db7214e109c1d381f10b6e07e410f8daa9647431c02f8b231a252c9602f8cbe9647449c863805f1fba2c8c85381f11b2a055431686fb0882079c5ae8fc496472c8c5928fc519993f76863805f1fba429c65f5127a18e017c89381fd197d449e8c68cbea18f017c6c650af812231aa6e3cdc71c15017e282805e9ea314dc8934aeb812231c202fd11b011a017a3b4c5af21ba2bac4048483202a457c262405f8a0a017c7a88e1919b642bc1038769171e44ac71c90c71c6944ae0aa86fb03ce44823b4d0af171e2e2c3b450af805e382c5c490ae8ed3104c01e85390c5a0f1c2248768a2430ea40aa88c31ea6219a7a8ccdb1c762e66017902914cd0e0e15e80fc80bf0234282805e843f00c40aa84170df62e643f487cb0906130a02fccdb00be478c71a405fa242336c018815500be081c37d83b30fea087c5cc87f116c201cc1c18e3880bf0ec40488f5100be38ea7a8cf511a3544860468505008a382c66d812b0be644763bc90192429446e0488c68a21b05cc04350c7843e35bc8635101893605cc26d50bd8a36457a85ac49123e142ce24784bca15f40a42ec4fed8a720efa7e2c6fb02aa081c20b862d03d60c443d585310a6e102c2628447061d3dce24d817302293d4670c813f1e93023466d45c38a1e170a4ccc0a113313d161d4803719051f8627587e09e8314146c44f158a8606a47b983de9dff143c2e186490a813ade2118eaba046000486b4e6b8a3642ca72dc1fd19ad38b632a86fe81bf037c2344da99cd6402a6c1cd9709fe391a5d4cba91c6e38d42748d8c97532ea46bbc5031b311e061d78403081617bc3c085ec9ae332fc2798cde999313fc2728cc89a970afc40c4d3b88b20f2a3bfc43508c90ece01987d90fd601c41da83b3023a1dfa628c50515cd1b9e28284ef1e490ffe3739188859f07f47174109888e028c0624105859e04b408f8c44801f0414084800f07fe07b261ec3370191306e00f80c2973b0c7408d4b99876a0ecc3bfc51b087a1dfa35cc1f91b0d06f635c81bd05352e3637782788883105c2f587ab0882130a5c4c1f91c1521068d280c88f33385428484f11b511e5e1fb83f905411da610385eb0dee3e9a292c48f029212fa1dbc41713f23b041b383b705b61f9c2de85e88a3f107c85a448d840e42ba22bc40d0989110608e91a68727028409b80c2870718b40f881eb0df6105c18885310a6e079c3d5840b098a111c5c7830e86470c8c06543599b1e13f46cc42df8a12328a169c13f1c210b4637d84170be10b3e61e8c548563370c72242ad98d6049c61f41eb8c5a0e0a0d1c6fb0efd063622b848c827f024402f40ed827e0e4a075cf770d4a19d4262405f9fda03ac02f8e3881d7017c07581fd056231ba075c05f03fa00cc039822b22360ac415687630a3e14940498e5518362e745cc8e2d09e6392c2d8822310a2056c0b980eb1a95017e02f8c5118d1017e2b88c511a7607f402f803300e61de480c80ed10a2216471340ed9a7631440fe80ed1c6e13bc69d40ed8b62056c5c68b890ec6147c29281731a8a03ae08f803300e61dec3cb877920321df47c28ffd01de485416f843f031a002c0208043054e0b4a02fcb8d171200cc039877920321df47c287630a3e14947fe822b043216c40f59087058e002c0d1835900be03b407581cd10821e6416782d10ed2351422089f91c6935be3f987749a7731440498d8c98a314146b78d3b03fa024c0e18c509adf141469d803303fa01cc115857123160ab40498d8a9a7714140fe80332316024c02a83b11b2e088c313855d010e2d4430d84eb09ae36421c7c38f04ad1dde20f80330eed19462828c5c8c8f191c328868f1a752fee09881251ae12ede250840e8f9b122c09287cc84c3))) (q (q (ReplayFast.packedGroup 6 0x40547bf908f0fe607a42858f430d5e0f344128665085e0192589cb1322c213dc58c4b139b4e1f64404876f0a062faa2dacb13165a16d45e440f781ee2e2a923c5031c0940ee29e903aa48b13f42808db0a48713443d0524183ee07f4675523f87520ebc20585450a8e18ac91c523d8d8e40fa91dd1f7005548e61d484030bde151a91bc457233548d681787c7074148ce1af8243073d09161af8245073d48c666e81f51bf548be1b187229f8f0d8c3a3839e94d707dc7e349cd94d612b425489cc94d729ac25589d49afb10240154d3d83ea3f1a65ccd7d245e32e40968d3ca45f35f40918127199548b6201840b0be146b620983c6a01f0d54807435b899e0d6c8d64893912600aa915c069033a026a0e7c2af0356073a914c41b0bd1489e17c8f5ea44b101426e5223805e20d60fc8834a43f0f84576464580b219127afc7351c2934d609581251a693b5e1d483ea856f0adc8dc4457880e115a680c68d0d1e1d4a3ddcd010f763842680c6d10d9e3b5a678c0691ebd29b6536894895ef07ec6784af59c2a140c7054a6d8af222ea100ca6d15ee2bd20dac35d05b502e66808201040633c2055c0b9015506c60da81b0a1f343ec1ef42c3858643e290dc60b045148662e0840e9b5336a486e521789261244909d07b10cd3dbe2268f6ea41b3fac872520b80623f046d352098d422fdc33885e8a1133dfc847821d002642220d8c1b10055481e288802aa38b0bc48e2471f8d7a1c7a0d1c1550345478e20b848f0dde3064261843d23c5481637784c081d70afc07552038cc6421436bc6d710a948066fd906318d50fbe1d483eea3fb381c1658d40a3f311448a34fb98c923ee28fbc51103512ede32c865309412bc61658d3495b3192432985468a2f00a40d486590ca6145c5db4ad58cb2192c2294a7195aa11b456c4a6d95e229b42b98a7095e315e42bb8af087ab303401583d501ca11a23e3c1510f8d47c67db82db0142127c82f49a78b6e269a864c2a1107540ee1d4909320751b8e84990d28bab1b8c2ea86f52191478e08e8ffaa3b716e47c551cd807a41ec1e151bd82923ed67a988669c3f00bc6bc4abb97c6416a551c227010d1f1e20d87c69427136c26f84991c85279e2bc89e6856b0ad48dc4a0f86120bdc55d44cd899a283c2658a12899b13342678aa295870ba418182fb15852bfe70f8fb515fe2b7a07ec283052a03f28d3c05523473c3404d51a1806e0f8c027806ca0ff318c831c1cb15d9387e3848e1e83af10440eb478187521e020f5c20703d527a615f89e8a0ab028483f4bed892e4152246c62f0919012e0258bec81c303848314b6596a62d92601c13b18053d4e1d48f52a1031034840519f8d7a103a7d9c4951f6546762668e0ea31316bc21485fca30f129c8884dd983ea408a298c5311bb1460e01d9158a2af0d2c00b9158a29319642a049a78a9a08744d351298c2a3fac3d05119807a4562889c37b1c2944462d791189caf2fdc8ee8d6a90c7086443149bb93763a8a72ac7890191394e75980c29c97110c8fb4e438c160dac3904e398cb63b0a70fcfb51c3e2bfe3988afe9c3f1ca456e4aff8e6e2bfa6ffc28d0cb611926aac2031be909061208d5496b711345ad4aed95da38e265ec60f037e1ae2637d1f307c6013c84f8e5495db2bb42758e4a81b7028406d41d7806e02840a0844d03ae0c8e19191e895db2bb46ff809322912bb61158aed1ca631bc721805d1c3e32f4404901519c346f45b84c6f98de455c6704d938c3a185c38a863898df364c6378e39011e44426c9caed1ca6080c8948da695db38e488984f70a0614147218e571b261bbc57651818416275a8abd1570116364a3e3c20b0f8d457e85b90eea2531f644048cbd9c7232f42155095892e126420687150c4244a42f686150dd24252883c6c917c135b66b6905a997b32f4883515789fe38e265eccbd2293364c2828e389cab47cc6d691d2997b38e42118e550a06395c27b8cbd1c85441e72584211c71404e09388789833105c80949f18092021a28ac1bb0a2a15aa191c15501420c8c4fc41d383a611a2099c26d02661e343e049e98ea2165c35149e78e6e3062327cdf503fe381a180c65b0c9e114a17ec2fd060227c44f382e913d127c617d82ef13e1416e1d4841121c540b620b86ef22513e3e09380708f5304940ff80768f1319d435242a18f121ea41504f6596a62f225e2d02d23d520c61ae86c68e1b20c40028f8f2209001e3ec8a67000e1c325cfc0551f4904ee09d915f17012e6e327865b04c609a422980ca9677437440490231efe1e5e0028f788b6b429c5e2413b973e16d45cd8f650276416c0ef413b973e16d47b28b7d0b6a2e6c0fc8b93173600cc0398b5302761dd47b3877d1f0a2cec16581250f2e03fa7b2cb53028e0994131838d040e0cfa5cdcb5301322c9a16ec0330a360b725c2c6fb220d16d607b8b9f161e16d428d8031172a0ed459387f116c23d922dac5b50c9e0a2c13f81d917362c3c0188b95164e455c81190a508462e145d185b90c3e15748a486a50b553d968ab8072972b022c5a945b596a6022c5a98b77164e2c3c8ab81cb134213ac7b582190b6a2e52133c26704d20eac8c340f7806a03da09dc13b1ec930262dc841721c503de8af8b530c9e196c131826901ee030c604814908a545fe048805ca2c32d4c89cc26304d2) (ReplayFast.packedGroup 6 0x4934068900719d2067435e86bf0e7a103c099c027003a030a06bc40f0bc618d2068c25506c61d249268c05200e33a40ce8195109e0e6414e817b0fa20dbc3918e430e42132430380d1132e06ac28d8fdf01ae057c5638a03144e2be425681350cd20404099415f82be3d7c17c82f313d9057e5028a2915722b444da413585e20bcc50240d7949629cc3c685d081a309541b18749249a30148038ce9033a06544278e430e421cf43918399053a1f4409a80d10bbe3f7c7f18acd157a11fc4ad87c1133903462fa815f01a2285450f8a1d106620947e9916e81a306b434585f501ae2b3c560899b155e20cc12d80d102f9035e06b847f1315035e12d847f01ad05f61ab876081af06b434585f5132a262443e883306ae40ac41584d10f9e035c4c9415f92ea11fc52b413584aa0d8c3a4924d180a401c674819d032a213c72187210e7a17d439190f709920e6414e828502f61f44347870900ca0dbc09a817d12ae17842ef81af207e40ac268815e835f1c8c42787210e7a17842ef817b0bea04d426486850bea057c921895e82bf06b40d7835504ba1a2c3d9881301a209f43c9815f020211d44ff495fa03e322a4abc255041d204e4d8895f135e1f0639a830b1c291ece4c7835504ba1a2c068827d0f26057c080847513d506be0d6868b106620ac8b680d101ae06bc4c6473d80fa178c10941af906620947e9866d04dd05f61aa825d0d1607c40be873d0f66274c523897b035e03447b691c48f6715cc3d9847f12ad1ece17881011c2a37cc6ac823b0c3e1ebc8238e111c164054406842b0e6a281a0bec9c712e6293c0be8a448e7b07c43c68e151be608ec3d985d11026274c39e8101095a492a0bec1af02f91e3617882f313aa3f7c4e745d183e238546f9873504761ebc80a85d11c2217842ef8a6e826b04d4506847f12c504d64b0896712d628944e085df1fbe0bc451584ad237e1f043c6813500de084a4b5c96b137e3f7c4e189a91ebd25ae1788e150e6a11fc4b58fdf12dd259e50c8a1713723f7c9138a1a92c320cc4128fd312c2259c23f8a1892c319b413682f1138211fc4aa41ab8e42181c39190f70992390c4cb81ab144e11fc4b641ab835629cc23f8978835726440d58af3135a2ad45688a0083570d5412e8961156e280c4d981ab05e204048e280d116823db24b0c47f12c20bc457a4991955a2b1c4f6899115a306ac0be4997932e11fc568524d85660cac1cc524b8cd20c2c09952498b320fa291bc615037e18628e6c413239918f620983c08a2b14542b583af005514be2dc861f0c2914ae295863d0a5d34f65358d3d19c5476e8558f82a3371bec8cd51b58aca115a8d4c4930d6e13128cdd19b0aca48da8cac3b3232945f60b5819ea2c3146c24650b9a3fe18ac85c4da58822474c222844b23e6013c1f1803709260f5c6d2909f0cb945763038756a2ab080c811514b97ee477467750b99ea242e259fc837167d0f5e349869107ad42d685a8b72a28b307423243bf882212442498ad3077e112c20688370ab614640108fa4a24b20240f883b2a187188c87345e5906e11145f190ee8baf175c2f2840e987b30f40624323807a10442268322a15712442985099a126476a3e5c3a922f9040e08187caa0db3bcc2f7500f806240727decfff1f7940361f68920a00b1b74374903e949346944278a4912253bce37286f7207d37fe147828103c12ba601986fb233617a40f88ae89b6f134c8aa47d386aa40340af87930fa533860d5823103992ff6171834297d7123c8d44be782c604dc779906d23952ece1f990a0974710d426884a0972b1d1c39041d98d62403a0d9c2bb036607625c9d1b5197d2df60a290c28acb1034802906680b301642b28fa496cb43742a991ea966b146c7584b2f83f2408a3cfc5b103f61e7a596c51b20392cae10490ce8f2f07d43cb8f609637104c01e91ad17da40ea58cc3f322790d3e22480c482ff05fc1a74b17857e1a8a589c67522892c263a1832f07310396072912486fb04ec5e442698b6e109c402426584ca09a424d914a8133024c5bb406586fa300c04c806503ee2dda04cc37d01312c163e38e0a81332c145c5809916a52c16601806503fa2c9a087c055021d019603280f6960705ac7754a9380aa278e89e858d07bd019603289e3011a024c3b48b6494bb15d4576406580ca2e8a3c8ca5d0e721e42524c729122d1e766db8da6839f197c0e787290f3a21748e048178a16209440b852c93c72e2c5a98a4902922d4c032813b0b8a18d45248a9313c6433c84c813a93c7019409d85c50c6a0994131821716fa0bf43a789e2949313dc5c9442f84ca098c52482f314a101962178064945b001c88a406580ca21365c5915d16ed16d6210902280cb01941bec5c501ef04ec5c540658456019402e86390e4e03dc7a2808f1ec909668558b7081ef16d413f828b0456078412c826504c603dc1088a2f145a026c0bd8b0f164e2c144d0879504363dac14f82e706f916d6115805d16362cd45fe8bd11b4e1f64404876f17ce00f413340f7a0c62c3a032c6270c3e03dc3128065085f2e545c541e99bfe0f7a032cc030bea0174032884d07c22f242818bda80cb16d40328bb31662303c58b802f1b4e16c479a877d0d9a40c46708bee80cb15c412c8b1316562cbc5818b09074e107c0228bc50ede16c44048807215a)) (q (ReplayFast.packedGroup 6 0x1f0c35186730bd125be04c862307520eac1f4892092db0ea41d5896d0a9a385a4b6c3a91c45259e46988cf0aee22aa4afc8b10e6e22f242cc90712461cdc492409984560ea4316885912b602644af495b87522e0a42cc62d025e2164346868f12af2534397894890b3216443ec3a91c0d21661d4822b013218b42058403025e386442c85ef0bd2092c3c691a50b3a23b449282ff120d2166205840307520ebc3ea87e989fa386a3cdd2451d8e14246d9478d9296252439b89108f0f252c39a89488ec72534398894887df1ccc47b409981323d9216ec94d0e5a252a16bc59d124104be1d4812f05ba34144ab87631b7a0eac16b8e1502560fba16bc3a905ba255c09783ab05ae0fbe3cd8ed085bb262416e876313190b7616e8957025e1d8c1f7862d01350fbe4b6803312e6102c20185ed0a363f044b683ef081625cc20185ef006601cc5d28ba71de61e4a1f7c40b12e6100c2f6851b0bde25b401989670ec608ac42683ef1fde0ed43f4821f0fe6256c4b78ef310f90fbe4ab878707de31d23c3c7631bad0fbe4b68033081625cc20185ed0a360ed43f8877310b2259a16ec957025e0b7461d8d3112ce098468f42dd80660fbc702898f0f1a1e1c16e86388f0f1d8c4b387930f0e42946eb42dd92ae0194019896712e60b749168c751de6060c609478d931e01943b1895707de38144c489730816100c6f68ca918421e347a6498f87de26244b987630816100c4c78ded183e30847a6906d0f0d263e4ab83ef1c0a00cc4b389730816100c4c785ed0bde146c1da87f116c21dcc89a82cd0f262c8458f8ef2931f255c1f78e051312259c7978cac931b3cc42828dee87df26341f78920931b0fbc4c489670ec626347a68623043e3d3a4c6c3ab12ae26244b383af131a188c2b3891f0a9a3ccc1308cae931b3cc41308cac87df0eac4ab83ee931325b44b389570ec60ea44c48dbd1732321a4c5d02900e526264b6813f12ae04bc3b1809a8f1b1e1c77985f10a361e32007c2cb001d1e1e3c98e0512e61d8c3c38e1492af255c0488e0492af255c4b68973003a009c0fa88cb1ffa01a421e887b019211f475988d28f0f0e743c3497b924625e6239891a92eb220423f892290fb04ac70a47c188121f0216bc3a9025e34145ee87631b7a2f6c201812d023e0b5c76d8d61207e21f422791e885af0ea40978d050ec636f42058403023a047c16b8d6092e71d8c71f81f107520eac4b689731b96070c6de496f8ec60eac6e5840b0122087c62f8df112de47aa4b9c5051c7d25be2a58a7892db04bc71f87630a0a3342097c12f1c7d25ae03d88f9112220ac17882b511d51fae204802711220c2c7de891485d30ba446482ef11d50ba617482e711890bde0e788c511ea0bdc47441cf839e231c1848902839f0bbc17988d4825f04bc0468e04825f1d8c6cc89570456017411587630f8e38541ce8375039e1fac448812f1c911fae3b1822b0f8e0e7470a837512d9073e4b3841f12d610ac406904710121fac3b1822b0f8e0e7470a815306ea241c2048403075200741d5807f112207c42f0916704722454262882b061610f442788eb22ca3acc1f48917122615c40e7496d80f607cc464496b92da25bc3e3896a92df1d8c6cc496d845601744ab496b84561d8c70a839d06ea24424adc40b12b51d8e045876319cd259e1d58e328ec70eac71980931c0a255c019808f00ba171471f8ba7174a31d420f876303e21e4c7798b2d2459258e0fa81c28ec7098489a87631ffa03343ba87d90cd6071c3f9880916c92586017918e92bf102c201820720d924be22c892e92b72bbc611495787523892495c3ab07520fa243ec3af07520eb45ed8bdd07fd20f64958833875a0eac23f8473110644bc494482b912223e417c8914904b126490c4823882640ea409c2852011201654a84731531200e24a90c68fa7193471647c1804e0454192811a8f7f07d47ad47b3a46e301c30a474d8e9a2c5a3cdcd05190e20f476247939c2a07fc702478d83ea482a3c5d09908260f0a3b0c3af240d1cf60648c3d23491a1671584e51c5119a61f08db88c0730a409f8c708bc70e9440245d18d6a19c439f86fe84a70aec12990108aab06747c945299f7e11ec23f8a9c86af239439b88e286ab1d0460841c983fa0724533423f86be08fc1cf42a3847e06ca13ec3390569096e0cc8f92839b19cc4f441ad854e142c0d6866d04da1ee43df8823103e1e6c41985550a52073467085af084e08cc4fe88030b9906ae810807481a31e2c8d8407d8e9206ac03e86bf01a201e41c48e4306c61a3c03280d682671ac408087d281af4104043407d84aa0d8c3a4924d01a20cc409980d700fa08442f1902a80fb01f481540d784aa0d8c3a4924d01a20cc409987210d7a035a0d7c2a3237d05f612a83630e92493406883310266390c35e817c826709541b18749026a04ca03cc74904aa03440d7820b06c6493419881ab00f218d430581351836021a0d7c36304aa1d241cf82830356026c0d7822913e106be3058f3e835706ac0ca836304aa1d241cf8285026a0344198924d04b61c8c26a81af026640aa12dc6030e36096c0bc41ab86c609543a4813501a20cc49268721026606aa12dc2d7035f01f42f1821083571af435f82550e92035a0bec74904aa182c06b415f857e1a9209ac19d1ee9034612a83630e92) (ReplayFast.packedGroup 6 0x8bc91642b584fa04641d482b5119207cc70342b58132083408c8911023204bc2f083a9056a381a13ec3a9013237d20d6c907035a16743c6422f835a0b5a08cc3a9013204646fa41ad8b32165c42c411984fa040c1198119025e06b416e822f0b3e168c492872d124d06b613e811906de04bc2058403035a17a416bc2d70f1906b6384827d020604bc1bb811904820d542c585970e72251449e81ad1d6623d21aac3a3025d09f60978103046204641b7809904fa0d541ab89a90f190e8e39c86da86ab2fe442391dd053f007401380c884fb04bc081823302320074013822f0b3e211c8ee8bf9019108be398822f11ad046608c83a91702222a08cc099025e0ea408c8e07013204bc2058403075e0ea41bb8bad0faa0ea427c8e6482332eac1bb8bb882070d5408186710d1a102c20183af075200741d680271eee3acc649827f0faa3242081c10306aa046448f82410b8a04bc2058403075e0eac1d1876321da3d742f685ab064e09f439d893b12862404479850b053e0b9c33689948ec704bc48f810307461d8c3f588bd0b4e248a415c28523711fae39888c10b4e249a3b1c40b080617b411789488747040c1aa812f0bba1d8c1aa891f0b8a0ea41d6868f0d6a0df441441038206247c45889110b4e241a1aac103123e04bc1d183548b3f2544396894e86ab040c48f812f12be22ec2d188b28233040c097811911620d5439c88be86ab046445d812f0206046445883550d1a0ea403285e11de622ac8d28e0705f622b21aac8b10e7622f2117c7370e62254c2f0894c8233040c48f812f023208bc46d859f06aa0d5a2cfc12f0b3e239c3478ef300ca23822cfc73111c21694471422f8232040c48f8099025e102c1d4859f0fd608bc34685a51de618645d5821d17a908be1d783a9075608bc488891700ca187c6298ef3121e17dc5ec47eb8b8a0ea434787ad86fa3bca117c3a90f5a1cc44a480650bc23bcc11788d28f5b0ea44a680650bc23bcc46b822f845e2eb22cfc103123e04bc1aa859f132e1b6e39d894e8b3f04bc2cdc9150b131cd448941198206247c097811907470d543c685a710b10d5620584030b4a167c2f442b5922a01ec41587eb149223aa08cc02302321f9c11fc367010d046615a812f0132247c081823f08060ea400e8355074601fc0c78e0707520ba408c88f887470ad404c85e1074644dc4b543a38752397c488812f07520dec0458da286ab008c043423f8752083432786db119208d639d88d28367046472f837b1b4504661bb83791b35040e48f8099025e102c2048403075a0d5415d886902060e64149828906c60d7436388290bd2169c2d2898e8207247c1aa88690b3607c41b7809908120ea41d1802707560cc418d81191bea385c6a081b30b12388c10e85b7084e08d446c888f02061eb20d9c2bb047e023c0d945898816100c30f86170b1217a22cdc40b080617bc2cd922c90d30d5415d80990e9a0e6419a886891172e0c77948698df60ea400e895b17363bca36dc40b080616942cf85ec895f066c061435581320ea42578355117601945c185279de61b6a1aac4af123e04bc14082bf117a22ec30f83550e5e2302257c12f117e12bc39a88bc895f247c04c88bb117e09042e2840b0806162c2cb82bf117217c445b850b0cca149c40f8869095e1b6e3a68398895f0afc17283310636222c45786b10db612bc3c488b49353182c31b49958a4e20843b3826c923f0904576490d80461e8e0ca80868e9b008c1af86a386c2021a120c099075e0eac2b887a30d461d344ca85e1135224341208579123e31ec45949a9875e0ea41d5894311a6159c63d8609117a238c1168df484831a8c4ca87a30ae202641d783ab121a15e412089a90c0f181c2b349a99172267603581dc8483019409789a90e6226744d788b90482461431b4241857609024d7c3af07561a442b58ef3135b0a0c7d549a9875e0eac4a38c7b118126761d783ab121e31ec458490d8bba019409783af075624dc34885670ad6181c7798283051e24fc1cc8731121926561d58571075e1e8c351874d132a26742b38607025e0ea41f4898e933b0ea41d589430af224dc924891e932b1d3435187a30ae204bc4ca89430e6a25124cac3af0756159c1d783ab18f6181c45e88bf0e5223023a6c571075e0eac3a6856b0506405a3a6c571108e1a3435180650f460ea4477899d0bc219c477988cf0e9a2654487499d8ae21e8c0978945133a251c3968bf5121d26763d189450d46102c2018997121e073403e85f0932f1ce409746a38ae21e8c1d783ab128215ac14186a3132d25ce4b989488f471e8c2b8840b080648243d1899792921a5c097498d8d1e1ad481f47a3813215c44cb81dd0f462674035898c933b3e8c4cbc7a30ae20ea41d589970aea0fa448e49978ae20ea41d583e91165265617d8e068f471e8c2b8896d075e0ea400e802707561514340867f132e26541f6899b80d203224cbc12f0d2e22f24cac5771245264e0cd834693230ea41d5806b07d9193e3278cd68f4715c404c81dd0f461774097806b12461cd4492498f92462494394892692df0ea41d58bc70a9a2f621abc35711b5257e4af88be92db0ebc1d486730a8902661d58099075e25bc2b38aed12da0ea41d583e9123d25b64b7896c931b24742b98922931325244a089738aee22ea351c40b0806))))) (q (q (q (q (ReplayFast.packedGroup 6 0x25c1ab8e0700f219c437f86bb11f20ba403d821486af01f403c812f0cfa469437f89130d6a0d56397891686670554703429780f20ea4710812f0d9e052c04b815510f9073623c89128297025c0a5807d039a245403c8703067a09bc464423580fa24420a5c14b039b04bc03c83a9052d052e04b814b066601e4381833d025e0ea41aa81cd04690d5603c81510e050cce0a58354865f1a042a342bb80f63fa20a5c14b05760cbc1629017124a168c4a5432f87520eb4197867508a50cbe00e80270e790c6e1d783a90ce6151a15dc14b11aa01e4137c3a904de38820a5c14b012d09be1d481cd03ee02346fa414b8ce201e437e8703067a1ad409783a90e66235c7108e5b02961e6a04bc07d00f204bc448809704de226c39c8733113a227c33886b50df90a5e71086cd1c3509be03e88910e7604ba04bc07d112204bc04b873b1135025e03e8891012e01e409783af075a1a343998899113e040603283ff0ba1025e097840908060074013889d098a1cdc44d8b131ca501f604b826f00fa01e409783a90e061eec4a54097812e0524137809700fa01e40978409075200740138195033a35cc0618fcd04c63f5c44c88ff114a04046af8b431aa640fc367894b0d6a3acc4ab426f80fa09bc04b827d071a01f403c83a902322342137c32b06620ccc122c12f003a009c06180cb16261e1a04bc07d00f2025c122824b11a2100c1d4801d1f8a0732122c07d00f2091446883a91c4207ec70342458496025a0e6ce5b1c41026600e80271ca9025e00e8027073a025c8cb832b0e9a026204bc39d00fa01e4201801d1f8a34f4468407d803a01f40e68255073a025c4eb812f07521e6a04bc07d04aa0e7404b8296839b01f400e802704aa073412282bd056609bc8cb80c284df01f40e6824505660af403c809704aa0e74097835711a609bc46a872911ae182c31a426f803a009c13741cd80fa01e404b8255073a00740118027010e0d841cf8135056608441ab88d3039a2354137c3350185073639a812e812f01f415f824500460954351839e80fb025c13781cd049a162c15f807908161024201819b032a01f426e86350c3a2f0c19984c31e75073604b826f0b4601e41d4827d0576073446542bb84fa0e341ab88ca84df01e41d48e2100ca04bc15d827d063609bc1c6832f06af0ea408c432f87020e241c68079025e0ebc00e83ad004e234c397873511ae235434786b516120ffc37e867b01950c6e15d827d00f20ea40e688d3033a11fc43d427d8806007413e42bb849a01e41078297825e0ccc03e82b484df0e341d48331066a4904469873511a9040e06182bd202102e61d783ab0c0d025e03c83a90756040c04b8ce9017209bc04a900c84df040c04b824b00f2084a05cc24b0c71025e03c809704aa18e204bc10300f202e41d483ab11a2073404b900c839b45ec0fe8af68173040c03c84030752007480388d100fe02e46758e69040a397a081c07902060cc419a81cd00f2057c1208639035909061d48e20839b0ea412a815f038b38840d6c8d11272171c4a5410395da01e400e802702060954128815f02fa211c8128b1682fb29b449c415f87520e82081c15f02062bb4011817d035a07141cf92330d4507161d783ab05060aec2b58988835b01e431c417d908e0afc3e1834706ba0e7a0afc0790496009c199832b003a3f644a580c3025e2fe409a894906c61ca44a64103871a066c0ce8079020504669208e2082070074097802701860cbc42386390f0d01e61208aed04de07340d68119025e0ebc1d68079063648b429b8fc905690266424839e80f309bc08c81cd0132057c0d6829702fa04bc08181c50752007401182b520220af403c922d0b321e6c03689d7013505f6097817d056b0ad4397873512a50ad64a7872b12a105f6486840902fa264a14bc26f039a06b40af861f00ca046404c812f08161024201801d075a0cac1598319065a48b403f8599056a0e7c4868229052e20a436390031aca249439a88d311360b5e2569230856b102c20483ad05260d8c1ae86c7105109be0af861f013204644d6839d0df224320e6c15f00ca04bc204840307522e0c70c85d50fd106b60af80650232026434682bf0a4e057c08c81cd0d1a019404c840b0806007401385f1035a40fc33a867704de465c065426f82320afc04c826f17862432137c15f035a04640e6840b080617c430f840906620e040758b95032a137479d41ad82be04640e6840b080617c404c8409056a0c6c03e86c682bf04642058403035a17a429b815f04dd0ad615f840b08121f44418839884df06b43c3812e835b046404c8403075200740d6826f050e09fc77988d1073a193c13ec19b00fd09be08c827d020602641d488d1045a23845c08b831de62f0a0d6c119236e026408c8333135a040c0e285e7048217141d783ab0b5606b42b7909d06be2f0c926829d11e224e4336852b10421d9c13741ad820607142f38b5f02320ccc04c840b08060ebc00e802706c61ad4926839904fe0af43ea8e930191046608c8911023206b4489812f05ae178439a8914835b247c08c81ad0b46241a0d6c68d056a17141d487ad0232247c097840b080606b42f442d7856a09f408c81030482026409783a9119208b446d891100ca0b5c5e98ef3245a24544b689130e5226a448b42d7922201941d48b831de6) (ReplayFast.packedGroup 6 0xeac19b429f80520ea41d5829f066f01a41f5429f8d1e1ad4155829e860724ac01442fb88121c4c26c426b85f6245413588ea85f70c0c47a82fb11a90c0e18183548613209c705414382863e9a17fc2930512401214bc289052d0aee15d875b025d0b1626784cb11450aae1d783ad0b2909ae135830906a90a9e32f82ab0dae1a1a117c3371eb102d6360884f235602143e04029924201942c58029016a1d142bb80b88053241c4938029016b248c4ba83ab08f22464621897880531ccc0978029003a008c013874b124a08bc18282ff112623b405a8881018211ec48c422f8e6604bc3a58925045e21d43f28871103a1ab4014801d0046009c3338919054e43ac0c4818b112602dc44042a7854e0aa445988810b4a1c62117d1af045e132426588a1058a246a2c5c5970b36167c1b18743026a2484032858b1319167e2cb892712421d3c097872f236e248a2cdc5970486092c46e88cb063e079447d4597924a02642cb87491241165e492809905ae25ec3a889208a7f17742cc853e836f0ebc1d581b68b2b098c33e865c865b0bec463413985ae04e419642bb857624422c6c4791079162e33d867104f915ce33085730d0d16261438293072d15de338898c8adf19ec4c6452b929a17dc4a0452783f237ca257c93b0aee24da235c3a9075616341f443ef87520eac31583e8876b22f42b988b687470ea41d6868308a50e7e2058403213617a21adc33106b50d7e019906e86b7102c20185ef02bd0d664a588f105fe2442197c3af07520cba1abc3af075a098c1ac435591920bfc462433b8d1a1a3c3aa4333929225042b98938836f06dc2ca856a84fb20f423d827d110d0cb6196888508da220a196c47508f624a218dc7510e920b9e16b82dd85ba11d423f893085bb221c239888485af10241d683ab08c60b5676180e309b9073e0e788c4858b0eb41d580e308d502e605c809912290ad620689b680af0a3402b429786c60b7213ec479106509a60f98ff884a70e9c134424d84aa48aa122c303141d08d601983b4845f1cac1ad41d980722d120e6c4131d3d06be21a8db681331b2404c4199880a425202bc28500ad064e20390808297107c43b41038d1a191a080c3a720910266080812f02961e1c12a810302020264097814b0f0e0ad4129901105060d8c90d8735117a234c471822d1bf214246c24103820204bc0a582b506c61e1c04c801d004e09348cb924d0205052e0808099052e0afc0a5822f124e0954808414b82020afc04c82970816248449585910d4a19244a683631f8e1a745ca4101829604bc05c8588813302e40c980991222040416289070b46405a080c91110fe040423d890882030854483409983260a5c20483ad07560264148828906c60d841ae82dd0702241445484dd0cee11ac47b893505e6467204cc09903260afc1cc801d004e06640808331249a08d2080c147052e064c04c81cd245a04047598346820309f40138d3d11ae040417341998132066413e88d10816100c2f78d3c833302640c982bf07320cc4926824481330e340c982bf234a06bc0cc8098835f0e3412a8193234a09120c9c12f0e6a0a5c05c891312a20d8c0c982b3035e49341cc88d304fa0cb444d84090806130c16b41af8172244c09782550f0d064e47980b91226064c18582d4832723cc0ec8193035e221a16ac19b1135064e05c8913052e25440bd8409004e064c0cc88a7022a226c25682e705aa2402173c3631fcd076605c8913052e25441b18409004e1ee47fb82e7110e064c0cc88a7022a226c0ec8fe712010b9e07480b91226007401384ae852f04bc384829705690b76205840905260d7491e4297825e0a5c395894a852f052c35489250e5604ba0a5c0b9122208bc48340b9825e02e4384872d02960b741178924817304bc1d18997017224942ce892a8173265c4a589970172168c49240b9932e254c05c8945124a16a449e8a5d117d02e62c580b8842b168c8ee41cd8b2e25b203ec215122101e60e6807d00f2047400e8027046b032c58980c2839b3acc03e4097846a1ed203ec07d025e025c2cd812f012e0e8a0a5c59f0e6e1cc44a94097812e052c03e812f04c619f44c6835504c619f44c68234829701e408e807d025e007401383ab0196030c621873b08e6242a09cc67b07520eb4229410182723f4204bc07900fa04bc489811d003a009c11a868f0d6a0aec032903f0cf63fc203cc14b012e040403c8155234901e608081cd012e01e409783a3025e0cec33e8fe1046904060808297025e0e8c0e6429782020734097829705771cec4a44297825e07340808097029608d434784bb075e0eb403283ff0e7623cc11a84030752381c1bc82e71b12240486887b6846b1cec3998950842b1ccc4a641018202052c0e68079025e0ea45c086710d1a0ebc1d483ad07fe40fc2e886bb07de381c1738733120904060808925045e252a080c1cd0296025c10a80790752388408085c7012e08bc15d88ca842b0ea447882ff066504060e6814b00f204bc10a83af07520404891873b127504061d783ad0d1a0c6c3998939020224fa10ac1cd025e085449e8737127224ec48e822f87520eac2d183e8842b04bc1d48079074201f411741cd80fa0a5c48a83a9046a01940a583af075a07345c183fe839b01f404b814b052e245425d8909039a0ea403e8297122a)) (q (ReplayFast.packedGroup 6 0x93c4a180290a7e22e4157807d00f21c9c11987410e9e24dc4a391c310ba1f94065833d112d032e487835100fa01e4393818921d20dfc09c8231064e237a04bc0470052025c0db8940812f057c0238029026a04bc03e83a9038a025c8dd80ca812f04bc0af8b5f0b56025c2b8807d00f21c9c1d488f104fa2e040be903f0d561aec36f82e91c3609bc46988d7118e421417882c910a62234436819b0e1613a46c4417d8cf604bc137858d11a5025e03e8079075e0ea41d587431eba025c12b8df482bf0b740af817d15d906b68f58d6f1b4d04be09782970122084209ac587128104be04482968197098c03e807905761d72023c1cf035a04bc014840b08060ebc1d4804704a217bc2cc86810a89011e09a807d00f2011c3158aec808f04d40d6812f00fa01e42058403075e0eb42f4868101960d5c35581b5073e0acc3aa8fc91296244447f82ed008d06d60978403081606b42f480cb06ae1aac09a82e50656011e0d6804700fa01e4393894912960a9c48840cb8806102c2f4868100fa01e4143833b01960e7a0d6c12f04c601f403c81cf0de2401414391b8825f073c09782f70a9601f403c840b07521bbc37486f1035a08b4802898d15de2f644ee81b5016d08b61d4822c836b066c1218588825f0bdc08e812f00fa01e41d483ab036a01ec0e78135048218ac7658ebf10de33fa120c2f7036a073c03d807d00f21d7412a83310419073e0238240836b011c097807d00f21c9c46988c511aa198c1358249210a3f6c42d82e506aa073c40f81b51fe623320dac3a915b206d2135c02900fa01e420584030752007401383ab04a217bc2cc83ed00d248fc33f80c884930ea42b883a104d504d6135812f0a9600a409a853f0bbe259a09ac571005204d44b9824913390bde2bb80288497102c201867b0cfe17a2023c02907520eac0239249008e1714097807d00f21c9c4a488d1065e23c417b89730b2a3f6c4a588f105ca0d64185824b1eb2226217bc029075216841d04297899e00a2023c0470a960a5a15dc67d131a0aea16ec991005108b6180822c853f01f420583a915de2f6214bc5970051011e135807d00f2011c3188aec808f09ac097807d00f20ea45768df5008e189410e8e22808f1a2c03e80790e4e0ea41d58aed1c2e2dfc70c8df50c4a107c711842b0a9e1544404880d100e405482388430fe6402c6e282391d2a27f433286ad06a214b440d886d0f8a1c2c023845b079904be0f8812f04a209be03e826e848301f4120427d80fa01e41d783a9075a2e047038b8307b509ae2a5802906660bfc29f83b484a301f403c840b08060ea42e285f10bda0df4310862b200a25bc5e9412f83e200a403e80790816100c0978251025e01f403c86dd005208cc0f883a9075a1e040f28b83105109461f785ee825f07c4128812f0752165456c832f04fa0b9413581b505ed09f603e80790e4e25247ed88f084a31f2c01441e580fa0ea45c041ad805201f41f78078826b15c43c0412f8ae2057a05cc12b040a01d205bc52b11c102663898ec3051a40fa03ec07d0806102c05b80990bd20cb204cc3a9075600a41f4807d013202e4318862b00b902de18180b70b3200a205bc303025e01f404c875d0171026605b81e5013200a4265831a8197102c1d7832b247102de03e80290196007401381350ade100c205807d019602dc33f85e9026a079404c827d0ea60d8c21e811d1ff60a5c0d6829f04a2090c1c78e11109e0bda14fc19b053e0544671429f875615541fa8c8b05b90a5e12583311eb102de03e80cb03ca026413e875306c61a3c204840307520eb41d58453098605540cd80b704fe40fc389846305b909f60f28099019601f4205840908060ea41d6868d0cea1d1c14b8453098605540a0819b04fe322481f41e580fa07944a7894b01960afc3a8878883cb01f41d683ab08e624cc897847f111104d620484030182130c1d140cb845a09f403e801d004e1d1c04c81350486092c47288d5053e3acc065831d03ca240a14fc29f073504d63a38099125a0d8c09a833487370d8c15f8747073511b6236892d09562272236c4ad0952225219ac47b11110956205840304aa092c2f742ab803a009c06483350dd909f601484cb055609f21fac2851b750aae03e801d004e0324346840b0812098c33b903f0d8e0c641554335803a009c5b642ab803a009c420429f803a009c0ce819b018908b61d683ab0b1a20f413e846d225e24c209cc90f05d623f2097c59d0051025e1fa822d117501f61d4801d004e0eac014829f055604e4097809700fa168c10a83ed108e266a09cc29f0052133c034832d0dde04e2196c02922fe133a17fc4af0af215d44a142338cf208ca155c2ab066a066c196822b073a16242cd82ff04fe40122cdc32d066f08ac02e432d85560cd40cd884d065a0e742c4900500b90cb61d5802907520cb213fc27f109a08ac1cb40e981d247b2155c029003a009c19b84cb05ce1a3406182ab0dbe3aca173c02909960a7c173433780520ea41d58337053e04e229fc5a7132108ce1d783a90a7d08b6119822d11b5165e1d483ab07d20fac03585aa865b02441f542e985d223e419688e88b2b0ebc1d491228b17140c27c8e34867b0cf47ac4577803a009c2b7c4cb01850a7e01483ab053e15bc146827f1916132c8cc82dc899f0eac76b44cb8752) (ReplayFast.packedGroup 6 0xc3e1ba9112856f2bbc7c081ac83b341e4015409d83b20adc04e430b99be45e466a41018202362a137c6fb0bd109b67488238840b188c102410184de0402102c2070dca439a085c28b094104066c2810104da08140fa841f021613ac3b781ab1b22202408e8e9d000e34ca085c10b03ea230c433841f16a606ac08e8b571ea63652085c1f5083e3654275841305d206ac6c8849b02150c0e30c80852449007600e923a8603007441242ff803a175a17dc01d23510bde00e8b3e837b00740de40e5803a03920d8c01d0361036600e80d88157007405542e9803a3e0a173c01d07a90b7600e91f085af00747be42c9803a3022162c01d0a610b0600e82c08577007418742af803a1842056c01d01590aae00e9168854f0074641428b803a1ada13ac01d21c5092600e8f9e835b0074207402b803a00aa080cd8504ea09b4102841f049207d408081ad051643740d58809023a13ac80a8de320163a7428d8867197106b600e82a70ede1044404901509d6379c433848f0a3640da080c27504da06b41028c4b07ce0402153c4f71bbd04066cb88c303ea107c86e81ab1012363c80a918702010a2e86b8001231d09d61368205035a312c6c28d951f9e07d420f8d971d562bb212dd015211e3d0c2419106840b06b412d826d040a04fc0488c4e840b096c13682050eee366c0fa82e5083e0e9c3b79023035620240028f7f202a3d0c003908f210e4414253821b01a1081620f83a70eee368c102876f0356202408e89991a69096e0d6828b04ea096c6c442a589362e74741425b84da096c68982a18df60a82145cd9504b609b414586fb1b120a868ca81f103850a2e20f828b1b3636cc0fa81ab024e34cc27591791b690a7e86e8809052f1f647bf8796851700cc20f8dd916a909f610685ec8467007430f84171f0642ac11942758122316a12dc25b04df06b40488c4a84db092465f425b8492107c6c28cbf1b12096c07f426b8542178a131c44b0a76451a12dc1f31b0d095600e84151f060714248849320f6425a128d07b1561093e8479114849b1b14170424b87f62ec2124c1ad0112312a0e2c01d0b72106c7c1861f18120714855855924523ac4906852e845f1a445a641e588323dba0e7c5b90c5a414c5778559038906b66c581ad15da01141248cbf21ae365c85381f116ae08bc0f28b53039e2e4a0d6c249197e00bc11781e51b1607046cb81ad0a3e2e4c6d341ada0a607342a581f10359092604681e484871c543d94241a0ca035a117c22f1b1507960f28d84847b123c73641e59b16258465f8d8b0ede201c3f98d1303ca08bc00e84111b2a3e6486788671b2207c428d90e30b5a42b2119c20d21a508b61bb823a83cb3614119822d1b16344c11981e50306463c7c88cca83cb07943b7918f1f2a3302119cd131b162d4c1178b570463230c0a98fb4845f1dbc7ca8d88845b00bc65f41e5805e00c466041cf803a104c75090c30446414c7c190990d6e301c83d829505060a3c24e807c838b00742dc841723b63bd20e0c21f1b1506de00e80a121c104de09b91ca836b0ce48dc41958dde105c22081f109120c842068b34830b16ec7c58ad4830306140c0417d8cfe0c5a0afcb9f0ab6376a06ac85701aa15cc13a90f4827300740a084950142415420c905e826b105c8f7823c825f0b2c6a440cb888a12fa05bc01d0376070401540b58e7e304204cc01d0f42467c3914097883e1fda03ec17901ad01e68ae875c808f3adc6fc402987c644f2013d0631d0e008e0e58dfc803b0074014807d00f20c0c2d1869b004e07940114027803a1a3403e8079075a0eac231809905ad008e00e868d00fa01e41d483ab0d3640fc17d8e17125e387200ec2e7003a025c014807d00f20fbc3ae401d812e01f403c801d0dde008c3488026804701f403c801d0e86025c377874f0046090c05b822d053e4012011c07d00f200743a18047128e025c37886ef0046009e1169004804701f420483a90d262acc2c48bcf032a0b1200ec097005201f403c840b0806095405a87490bd2032c0978135003a26744c4401d816a100c205809700fa01e43a485e9019604bc1b1868f04aa0ebc00e8023004e0eac2b385150e220a2c81f824b02720bda09ac0b50806102c04b807d00f21d242f480cb025e0d8c347825508120ebc1d483ab17a204d42b38711207e092c25e8ed508da04e60cd835b04b60aaa09ac09700fa01e405a874901960d8c12a8047075e0eb44a288ef026a0b9418582f30aaa225c47e819b1f92092c1554135808e250c03e80790e4e025c05a8749019623bc84288551fa60a944a2865f04d904be04b85c5008e00a403e80790e4e0ebc1d685710a6e161c7e48943128a23bc47e86b105e6480a065c2b30816100c2f7832b073d02d604b807d00f20c0c3158752812f00a404b846b00fa0ea404b8047075609bc467824f016a3984731841f178a10ac63b88070fe60f3c0008089214a33aa05ac0470196251404b802900fa0ea403c840908060eac05a812f112e130c2568ebb1d8e2f146408069063504be03e807904de233c014807b049a0c6a05ac0471286032c4a2865f012e09bc467824f005214fc45c807d00f21c9c487823111be04bc05a860b11fa18cc17686b10ae216648e0893710aa279c40e88ef0db212b41178896825f01f43ab80788197025c023826f119e))) (q (q (ReplayFast.packedGroup 6 0xc261e485b90f66106c17486bf0a6a00e4250865b01463e1c6be8053180e020c30b41839c1616e41ce809d1462177c2f383af14be10bc20f409d88b6382a040c001076a02241e581dd0f8e382c20d82e9011600e42dc83c907da0fd403d89cb0612028424f809d0c421c5c16e8b37010202140c18616813b0e742358e93013911ae52c8a65060a272a20fc41b05d216e4577841f0f6642643d0445b861e41846ce4453822241f220fc41b228e48a433d840385161c021fac1dd14660f2e1e58c6887d30b5c39181711546007c08943cd879a0f3e0008f48879b000471d8001076a1f1c70581f31bf10f2e8318df8876b000466d43af851e301c7f543ab89e632921d3c1f50a4d0de620b85b9205a44a417440d185f203421adc1f516750d6620b91ee86a7113c83343499d8245044fc433b889a20dc85490ee867330cc0ae8c24864b123c11e86f30d262f82130c34706920d74171425d8b72188430a425b882e188419c4259891e06b40a485650a490946247915e83ab16f41ad414b8b6e2daa04bc5b7076900061ac8001080630a40a5809704c2335c2b883c909fe288466e409786b2000404b876f100e1fcc404841f079204040478c29220611542758cdf19c6107c1d38a7b19ba43048658cb081730ba4249849104a1025e00083590172025a0c6c4f30201025e0008359031a052c20f8ce50a9a43744068843043e025a05cc0b9038633720c6c359000202e466e818d19ca070e16490ba831b052c0008359011e436461440b986b200040a580b909ca337c0c6805b16522c9c2b883c904c2335c2098378831b0f2400083591852023c1b14183816e145205cc00102960d6420f8ce50a9a436486e8c29101a210c0488097967a334a000c14b000200bc0c183c9012e13fc080851f01260eba04bc001005e052c0c183c921b2025c28281010172063404982c91bf5063600083f50792011a05cc3c90002052c01781830a0a040427580931bf9025e1e48e03008f14140ea400189ee011c0a590af09d60eac247800115d6105c05c82e9012d000620f83a70ede07f42d88809100e408c3fe90151efe001c3f9800500023f0c2e59105079e0f3435785210a3a0974345818c8173052c20f854d21ba201c3f983cb08aa29ec10f4097812231ca023c4f702960f24023809718c237ec2758dfd0592023c701810121ba435c40480010fb201c413d8844812f171409d841f07921dbc0fa9023038606ac4048005023a3dfc7bc84eb012e31ac7208e9d011e114c6a34097882e025c17482c90926124470e8b972425025e20b8e231c9e1134433848f05fe1312023c359083e34f407f804718c237ec7008df50ede202400381d71a7d011e1ac8d3d083e1dbc81181ab101200143ec90151efe13ac0238e451f864414003908701720be41a980d0808f0d6469e841f008e03fc04b833b18e1025e20f814b06b234f4811876f100e1fcc00083cd08aa13ac0168809008e08442b883a70792025c11e8639152e0fa4034914b130611dc554409780920a9c7268325172e096a023c359042234f40a585710c66025c0238e02812f052c2b8841f07921dbc8118a971012001400083f100d63dfc7bc8097147a39642ba825886770cec6324453823e040221cc51b0469103e0fa8df488170db455143b5a1464304612414b8a0a052a1d5c09118d9052e0a583c903ab024c08041d183a2075412043218a0632ba150c44d2265052e1ac83ab19a60ed41d583211a5a0f241508df3029604ac092886502010eae19083ab06b2100c8008c2888070f241fd43b580ba0c821d6c62b171909f62dc827c8757258c1904335a462408a190c335064234b219ac33506420f242758dfd0a0a0eaa19acdf506430ed41908335053e388a19ac3b506420a7c57683ad1cb2258419a43ad875a31cc1f388c307df13dc72343b587920d44190835919ca335c27b8cdd011e30a486e88070fe60d647cc90bf19bd0c861da83211bea2ddc1ac8aed16f213dc6fd83ef07ea318401b83e708050fd61ac8d3d214d0ebe1e4850509d6404c0808dfd218234fa190c3b507ea0d6420f83c915da10241d783ef1c4235540d584eb1c3a023c13d8101023e0c82204c4f71c35100e20883c10786112c29985e487eb0d6457683f507de119c19d896118e10cee20f83a7075a1dbc5878b1106750fd61e483f507f7023c1a840b9840602e488791931c1a39048bc8d4687eb25841eac4f718d50ed61e4835106b2023c1ea83b487df171409d823287ab107c614876f09d6201c66f87f3100229ea1dac35916650ebe6328b81075a08cc71043ad883e00bc8aa43aba17e04021d4c20303550e8e38e861887431c4c569439f8bda17c41cdc6f10c6d0e3e3778d0121710dfe21c8d7c86fb054491a4379a1322ac21b1c4ff02010c5e18083170e021564845435b893206b21acc3c906af022c1a843558c52436a025c0e500950d46282810084df485c1744233882e16e430f81cf05d22bbc1198f5104dd0cf640490150b5a054c867844d10ce115c0f88fd48677096c40443398b723aba0e2c5b90c3e2bbc0e2433595da388c7e78c7286670ccc461430f861e38141bc8df286673e441f8433189d63872197c41904e90cb62ed91b4864f14242798e50864b45fc70e4321a2fe350218ecad3228e47e469b431b864a095a18bc28b056d) (ReplayFast.packedGroup 6 0x10841648c6c846b00cc07f901d03e207fc28d82d118c5063e19a84a7031e00bc20b85c502761e3c17482c90926124411a862104fa07c41bc86fb216a103a1bcc5c50276484c327427d805e0de48114235882e0ba4248849305921e3c2e2813b04fa41ec6fa81f5046909f620b85b908d508d62da8e1c831f0cd42538aed005e171409d85b9059208d4310827d0df6063c0f882d10a3640741bcc4210a0639420c7c02f1ffa408c21e84211bfa3944431850910a232640c784c084fb0b2413e879309e237f40ff8e0e84fb00bc6d390230efa10848238dfd004e383c1168e50846b0b243c784170b722ba413e851b046a1fc45b0913503e217bc1bc85630fa9129e10285c502760f5a155c5b90c3e2bbc20b81ad05563d4412d446d8c1206bc428446b8bd21bec13ec41704f90f5e2dc862315de200c20b905304462c1c1eb82e90126158c428909d09220aec77a836d0a7a05e40718b18866b081419a83d488b71394636433589ee3374017845b08420cd404984f31b1d116e27b8cdd00fa38a41028e4108b637ec8d3821924622684576855d0a5e1c542818e4888b713dc720825f012639242848d8e88a713f4719443389fe3642212c4fd09fe36621ebc62304460ba442884d521390c9e26b83de859b049c24381a4840b02241668425086605741648327040a0f5c71b84f5039b073471f4433864e081416684331c9638d2219c2cd012237e2193c2cd19b50816212817b064e0b3470c8e6b04091096166808f1b190c9e166807d1c4d0b360448425059a10cc0ae82c9011e114c64c84f31a92047c0e6832688a7023c1648d708867023c217c5051a250b3616690c70592369470e808f09e63622166c08f0a0a171409d8d891b1e0b342728d90884b01f427b8e29059213ac715441f89e636121dacfb11b09081616685b91f16369410283b4859b00dc16643f59a321a5c68f43d79a8a047c66d42cd87c60f5c3c54205a1e2013c20991d323e60f8c29a83d900b20f5c218817d040a0b321dac04f0b72104c01b91d323e60f8c7c583d907ae10cc83e8c0d177611940ac82851f390ebe6fb81f31c110dfe10685ea86bf00cc597433389d63c2a166cfbb039f46840ed828508c9073612d902d0a3607c41af41998b7206640d64081a39e118c24884c480fb01f4046808080fb0ed404085b90c4601f4188837f040e073400082cd039e1de47d68001083e355c70c41cf9c3236348628e3480fb000466d833306fe01f4040822b109a188c2dc81cf082614e48a9822320a60ba4117828b0ab2127432e867b23b1073e19980011c160b344ec807d0102414c04883af0a962e240e787750fe610941fa8dc31d910ebe311822302e60eba212c08100023c6464a8425008a3aa482943af8936427442791d0866701f40aec41702b901f60008d4500fa0b340ac80011c16209c0408623044642743db82cb13e901f6164807c839f44d470c407d8002382c166860d039e0f24040822b109a105c00086230b72088c829809105d210bc577909d0f6e0ccc25a85e9075e301c14a828300f9073e040822b109a073a217c6230446427420b82e90b72129c12d85e9013212cc1b691ad002e021a199ce0b07da0b2c4f942cd81260202096c129196d02060968081083e000404584fb1b19020604083b4825b105c096815d892a0ba2096c0011bf2105c0408001079216e409683b504ea31a45c58b8f1c6e35140e2825515da386404580311b1a0b343b6878302ba2c1213fc3ed14a504b6040808907690336144827e810302040478001010204b420b85b904ea2d9c6c6408188a600046348081083e105c00085b9066603340228aed0f9209d43b591d51c6d03360228417000216e42e285f50ae2187c5748e0b03fe0332199c081083e0f24199846a81030004634846d1c960004251808108b600bc30f85b91ec21de43bd90191f1212a420991531ad63e2c364843d090610bc25844a9808a00042c08db088db392c000846d18d111ce2398d6a88db00bc00084a30102116c30f806f0b723d843ba877b0fe63e2470c841322a635ac0e68f8b1f321b2421e820d090638dc25886f12182049c27c8d7a87a3058c09b412d883e0dfc0008fcf07a2398c7d0812d011e36721e8c37f1f9e11b2066d135019a482c7fe87750ef2071c33587f32032154c1e891ec88e70a2c866445b8a72386215bc301056d0dfe20f808186fe020442684130792116c2398ab1094f188c11185b915de104c829909906120ebc60382950506024c03e44738122116a201c4130b723a5c2f685f10c42100a22dc37f08a502062e2808106fe114c00080931c3200048358d8c88a700046fc441f800238d21bfcaed0b8a02041bf845a87eb109469d437f879200042e28081083e11cc209806f045616e41bf85ed0bd2083437883f486ff3d14024803708260ba429a84531f0e0dfa239c5c5010211b600081f51c6a077c235c0011c31116e00081f51dd231a2229c4130b720ba47a28aef0f661afc849907d0941107e57686210b8a107c040442f825a363220fc00103ea3ba463483f5811e38fc71a85011b190f3e05180a109410f365db81ac861341f40d640818102000471d4081879a0f3c0404183a0fe37ca040c3b50f8e106c174808b007216e400083c9011207741e580811562060c3108aef0f661c54184813d08a5)) (q (ReplayFast.packedGroup 6 0x13dc1058e80846313f40458d20845b108c1af420b806607d47b0877d208e210c10584230b6e0874136420b83be3ce20e2c1c5087a115a104c7270df60c440a78207071a1f6c38f8eb315fd081610289df15060bc45444205840a0c1c17a8abe840b27d417789ee83d307a439d873315f907a656f872f15b5070e0e181ac83cf089c1d141cd8f1e45420e4c4a304dd06ce0f381b282fb1a4c0be40a7892e029a0e2c41715d106d603285d4836705548cd41998b8a29aa0aec02d1b2504c62d881c8825f0f841df40a7814e117a096c1011b7d044673784f11ce103de17e8e0a81bb066c04d40c786da026205cce0b17f604b468a407d80fa03741228ac505de2b2a03ec36f15860372016c02d00fa389c05c841b0b72407c06382c9092203dc30f855d0a5e3fac08882aa81ef02e43e380f6825344c411840f7805a382c10280b9018e03dc1e581dd0b722c3420d901f049a37e46a281f3059628bc03d89c90242022c6c640f7845621340da40c781721f1c05c80f70836407c063805503d1031e20d901f093612740638111851a29fa07bc0b90f8e00b40978df91c6a382c10283cb03ba02e420d901f01ee35140948d451c1609340f982cb046503de05c841b203e126c1028055022244ac07b86211e75044601c8131027a0442097c08d017100b605c85c5027606640e2812f01720664164807d0b7238ac210815d0416275c0ab82d1205e00b428d901d1c2d057603e812f040a319c05c8199165637dc83181dd1c122e1c2e2813b0836057417482551a860934165827e825f02e40cc82c90b8a04ec20d85b9203e1244097861f04ba2bbc162825a825f02e43e380b903320b24102812f056631b2097c0b90836407c2dc8199161a09343c78055040a171409d81b503ba124424982c9039a418c09782090366022c01d907b19de096c22584b323ba0e7441b9229223e06bc12488510f22086470a8d4f169636620d9d1fd14aa022c31081b284131084018901d0a36096c04584f309e23662097ce0f025e35240f98a2f011601ec6c88121139107366fe808b083d06ce1ce8799036613cc57881cd1b7906ce1ce8d5d1dc606cc1658a50839b06cc52841b58836407c16485b90c4608248618aef205a1f542b19128833302e43e380b900fa06640da861f1c522e1c2e2813b083616e417486850602125c4149229062e1ba422941b580fa066471482050172319c704841b0b720ba40468df703ba0ebc83184fd1c66188438b81b503871b1416d41998b8a04ec05c80c70172171409d827d0332106c16b901f040a022c12681c3073a073463a8c6b18c630fc63086d106ee0b2c0f98acb150e178456441cd8b8a04ec13e81c30172106c80f82d7049a022c3c782050332077424b830105f2073401d907b0805073613e80b90116171409d81c30b72106c180901f05ae066410281dd049a0be411681cc85f30e7417c842520c638346a38d8f05960dd452842f9873a37cc6c28d3f061e01ec78142b788b631aa159c08b09e6312a063c41b203e015406381e884fb02e415980b9011609f2159ce4109e6022c6c7427d89ca10ca137c4ff062909762dc861f0aba44a20ccc41b0b7206b4180862304122bbc0cc4233939201ec51741c38c42070a0daca3d14aa01ec4e882f105d60be45268a5b14ee0acc0da40c78836407c24e849f0f1e16e442f861f0aba20a411390d3245214bc16d807b07d2106c80f807b0c4216e42f386e9018d04c609e8130833306640e6422d821e182442884d3163107a62ae852f07be1afc5d141cd8bda3f943d541c38172106c2dc871504ba158c15b86e9245219cc3a941318f1e0154098849d093e126c1e780391f9a35f483c8b5c82632ecc0b040f78b722bbc20d901f00760c248d692290cf604f4063caef093e1c040b087170ac614643f38617004a021408940b98172336c102807d1c4e031c20b8b8f0b8a03dc2dc81e905d204c48908e1907e644f45cf846d15d104c605c8205026201f471380c703d20f2c66d8c691bf2200c6a2802f1c161ea409281ff0efa09f48238e19045a0732098c0b900fa389c063820504dd031e1028233017201f471380c71c32455c5768df919b638d463481310c42218c71f91a709ce38da098c0b919b6081463482331bf238d40638e1900fa389c8ab81dd07962bb409885c501ee070c6a282cd02b6218c42840c7817208cc6fc8e35040a31a40638cda84bf0db487241318172336c71a8e0b026208cc12f8e190172336c1028c69005e37e4038877d208e01f471391571c1607fc1e5822d1c7e18840ee8413171e171407b85b90e2e08342f68309031e3512119c0b9046638d212fc0b91c6a371c66d42338172024c6c685011c7e097c5b341e98aba015411982c903d109f6102826f03ba105c174849109261e3c13e8065242509f6102826f041a28f2137c22b109a0f5a11ac41308e617a2100c0551eae026a0e1c5b90f1e104c18482e90bd21bdc37881612412158c100418f859608347db8a2e8173171409d8335046601f40c78205170e0cd420b85c50276070c05c8e16838701f4102818f18ce0cd41d883ed038637dc0ee906314c618841648e3309e238aa0e1ccd902ba024c1648d4302021a7c715418f866a070c19a85c5027608cc19a82050b72063c2538c6104fa08d46328b11082e171409d826e84fb) (ReplayFast.packedGroup 6 0x119c43085c50c66008c2788dfc88cf123c8d390ef08a632f40ee85c50c6606641088eff147a2a9c5528cd30aea00bc8c58e8c88c3123c877844d10ce143c22f4453a34e0f845cf8561013608a41b58b0288970b147014433808e34b21e9c14f23e90b5e1f982d7227907ae07e81ea808f011c0498e9a86f73e147b3800e859f0f4c61c40db8282036a023c08d008d0b1643390cf0a3607c46d44047858a024c023835082cb123c000802d010e305400b8d6d059e369c3be9031060d011e023809302ca14141bd4165808e213427b8433012605948938505084236420b2c78f084a123c82d85ad02ca07f48838eb482cb0594215443381262ed21d1c44d082212540a083232079011e02382c485af105c24781ad0b760d4c22942c581263d0207ec055058a117482b913c808f011c27b884d0866112c23082d7012603f216bc09305ad03f63c78055007a113443391210a7a14d415d80a300560e8c07e446190c21e3c24790ef1b5642dc58d4453891e117415d86f50979112e219845308c2024c2258d9709e6393a230c02f091e43bc2d68a6703fa2c8a22fc48f082212f483a886688b71da4672445399ca024c3b48cbe889700bc2e284230ed22e4c8114433812610962828d8e883f024c663416590121f6480a8879023a107a08bc165022d107e208844d10ce42f426242b38d260aca16bc4eb05ad103e2758556880719e46b543dd80aa3c343c78461044a2dec0798147061245f21a7c05510a23a9c0b38191069d0f6e1c883db06890e3601e855b07c218d42c1838d07864334389922481c7038c1ee81431f160a3c0de8bb721f1038e02a80e310a106f660685170055050e60e80550f1e08a414181bf0379044e01d8143027a044a1f6cdff105d0d3e01e8c0d069e11921f4c055183a0f747c58bb721f61dfc1ef43dd807a16ec65e83df181a0f5e848802a837b0f7c60681bc837301540dc8f56873f32f45df839e83730f440db81b917410f4e61b8769184d0e8e88c805507450efe01e915905060a1420983d3077d0f360168c7286f31b0c1bc40e381c605e41478517005630341e683de87a700f4606831708c90f362b486b9176e3e2a071c29501c60efe1ef85690d720f320e1c2db0d86070a0c2c41303aa2c6c0c290cc85bb34bc9118d8082273a740508055036e00f42a18f7b07be078c1dc844908ca0a440b782dd022503f601e91d923ee426c07e80c887470a141418f14874311245f6416182c235ca1c6c03d07c20f141e08bed074248921c4c4eb1a550e0601e91d90c7a14e41f8437b805a3652146c3e116de14cc8a684150cd20a34180817c849707ec12543278c4e1574193861a86f31b140d6436d873a1c0c3d2436394fa01ec4f2435f8e4e1894011433588222faa17cc2f913490c5e01583118cb206a2187c639005a18da184c38907020a6a183c411164a33ba17cc43d209d0bd61e98614812b13dc67d4023812a008c2758df885671a441ee42aba0c6298a05bc83f0295025605b80948467000466c41d3817a420a0e7c0011c2d025604a805d1c31057e27284f31bb900360e5800c81b7036c7604095812a02de2758022812b38ec17a808b055602541e581dd0466057a04ac2ab012a0f8c027803707b20e2c60680b7039e10c417b9170839f2eec0e7409585ea025417a80230466074c10882b3153d0bde326914881ef0cfc07b42ab8556022c17ac02309de3632155ccdb05ee0bd401182ab10c203e43be884320620f845cf884b0a9638f402a84290b5e44448c485f90d92086438487a30eb23cea155c2ab18d10bde155809a85eb0aac0118c691c4e336c178d1d701f10ace22c8e2683a711a414281d28557023c23382ab1b9a13bc01142ab89c6008a119c20319b5008e6fe80231c99057e1088a3c8047008c04582aa804708cc0af81dd15da008c1088199147908ce155809505e208cc0af82f115da0acc66f42f19c6e00dc12e804f07c60e2c177c3d920f20b9a174cb6f229a2e7c2868dac8047008c63642d78a0a3792159d1e11c390aae71b85051b210a867dd917084ff113c22382f682bf057c6fe423380ba3b7a0afc15f00ba38720afc27f1c6e0004119815f011638dc0af827f08ce00044308d0b1e16323401791550542000a146c3e10aba26ec334427f84de38da13ec465050a0a440b38c1d01ad09be27b8e4082bf017470e8e3702be097412dc3e100aa3e942ad803b1bb5057e0af8dfc84672184783415f9c6e057c02e809b00023af467e90f10465057e71b815f04b6026a136c2032319096e12d825d800238aa12dc41107ce00dc34c85331bb5057e04d8e37006e096c1f3815e84b700041b18efa825f04bc8af8fec84ab00046fb424986f6091610e81f5052e2822116c5db1de9071611681c50a06141c6e7400f83f2003a118c727175108b627a81c509e23632105c78f17d108262b281ac838b13b471b820b0f4e13b40e2808b19bd0716276802d038a383c104837703fe00041198033226a1df482382390432462c6bf8f09024a01543d18ea713ed08267078209045a024c74542098126399a0e2c20b09da00b40a78209046608c4019814f1ec21de47d681c5011e329a0e2c6fb038a4592119d17306b63b82104c20b005a08242768e671d16053c118c42300661bec0e289a4841713b471b84ed046200b42768e1d0126)))) (q (q (q (ReplayFast.packedGroup 6 0x108c807851b03be00c44d2843d0366171406e81f10345037686e880d1086411c40480310846269406e900e836704440ef81b51e2606ca0dac111002a06d40f98cd481bb0e9406e41df83d61f1c27b811103be08ac91841eb8222077c27b81f31c19077e01681df036a360a0efc1b509ee0054016808b1a4d06d608881b3806217141d2842321ba403c4d28809101a411c42180dd8cd616dc06e842d0ff903767bf821d241e2cf411b8575040d005608881f5036600540008031005a462c6d381b50202037475286fb029e131a0dac0312316000401684f31e12478c2848f1681bb005401680dd0fba03fa06ec1111ffa10f4000802d0062462c10581b3082e0054037822b23c6123c8fa8f17091206b406e8377036a176c54841b3822207d40888015053e000401681df1e01005608881f5022201bc115809b0222369c3bc90191ffa10f4905851b02461e3c00a806f0456171409d802d0762063407f84210a0611ec2398815075a3d1a091c29f022100560918015022207d42e281eb1ff9048e0918110802b005408881f5005a369c3bc8fad0365005603781110456469c10c80310762108c86e900f134a2024406880b10861d9480c80150ae2072c40a810f0a9615fa00ac66b002a17141d2843f040f081c2d987fd0bfe17f4359850b0ffd081e344868b0c0107ae2758443083d06ce69c8e46824700c47b1410586d603f40ca8111008e0414091860303d6309c58582070a1230ec31781b283d71bec10381eb005a0ecc40484f321ba329a0f5c4eb18ad048e088836b020a048c27f84f31939048e27b8c54820b03f40ca8111008e2134082860307621e3c0f582d6820b04441b58047032a03f408284f7093d04168bc82cf020a309c618812318490b3e27b8c55186214247f79161194503f617c82cf027203f2167c001032a044402382cf005a0dec16780fd06d60654088804700aa088c886849105a613cc61942d3805a04fc1d542cf80020dac0888047059e04043218c2d243a31e2167c047022206541b582f901fa0b4c6258327059e0ce409f8caa86731da41d54327882e35a2169c0fd04f60be207ec195011a03f2135c419091e0cb40d640fd80020dac0ca8111008e0e9407e802d064e09ac6208c2d191a31e431f87cd191d09ae016826b005a0e941698c25184e0ce46198c3709161e142d8842108010b4e111885102b600b41694327805a0004193837b985a04fc6474327844600b4428832702b609ac1698c25186a30dc16585b10a4607ec6d7870d0b950b4e23685f3027e1df43ba837b188d09ae1698c2a81fb0dac088804701fa14146138c5d189a34cc62b846d084609aa07ec00105f20dac0ca8111008e0ec442684a9189a31e463e876901fa3842254c00105f20dac0ca8111008e213425481010c86487461644a9876203f4167813f0a0a316a253c4f70a0a315224fcc31027e327a248c02d184e04fc62d446d824a30fa1b5c09303290be608883d484d7122c16581f90b6e09aa12ac4f7186108a62728c32837f13dc6504195822231820c6cb03037e29ea088c195008e01740ca8229000206347028111032a00b40c68047076208a470281c50c6e2a4c236836b006209544d2843d011600e4687418d85f20dac0ca802d045211b402383b1109a00e40c6848d891a18ac666418d80020634738448d82a61bbc20b83b10f1e0cb40d68eb11ea2130413f850d021d0dae0ca82f90135082620b84950282082403042f9832a00b4114825508da011c01892470dde0be2114c46d04520cbc0ca8001109a0dac5d7832c86d711b4114832f109a1e3c196c153065a433a114c195013611b40ca848c837f123c20b81ad0b76075401691a708ba0dac7d48721105e08a460c81bf0cea05f4087862b0b551236247814923fe491a236c1951a5909e638a86250c29095621184211d1506560468255008e11b42828279032a024c6bb4473884610847a54279812632fa07ec78f05ae03f4316878f082e123c0d6835317da37a42ed827888db1414023809308c3365409f8cbe832b18bc0ca444b8916442a219c02d19c9107e79c802d1e6d0956046804704aa107c27b802d027e391220fc04704aa107c66e80931991107e27b841e864f088c02a832710a1107e0498001044600b41d88d25198e342402a8851064e348c0878d9f1f1a148c2a583f90fde40c43b285090b9215ec69486c90d2a410a12ac255008e2ccc27b8e451c8e024c6c7841f0a36437440487d9226a07e4706848d0a12392220fc03121fd09560238255027e32d212ac13f0ed213dc20f4047808e0954630419388ba064a12ac0471bea011c230844b08660954425802d05d21e3c02a808b109a11b423982fb82ae00ec20a844d10ce2d6c0f182fb05ee191488f83ff23ee0cec6b38d7d0d02027c4ed912d19e22ff2239c02d1ed111b6425802d0f1e2134247832f1ada16fc8a390751acd112e2308047086600042258e7500022ebc16281291ce5112e225878f02523802233c50900451186023843308ce0954016846d08c213ac744446d99a607f46d387d910121df481888670a36437a230c84b005a1182233c433008e119c12a446ba37a230a233c78f08ce213446188671c023d4c0a4809a86ff01548d3848f21de32f41ef845d0f1e42dc4118fa90136306437a92210c6e0dfa233c0011bee) (ReplayFast.packedGroup 6 0x44ac3c78ae705f5050e04b8aec816302c406e85c5012e0054023822b0c66050a058c0fd01ba0b1404580b082870fcc11581dd055503f6045842e816314146cb4097812e050c0008cd9028603f443080970162103c0a1c1050162096c1ab40b1828602c407e83e1012e0054023822b234e212c5cf82190a9603745a78ce4816304140a188610162005420440b18286022c5a9878f00aa005402380dd0456171401d8415051a0f841e083c307423e9428d853315a6158424c828b035206b401585ad0d8602cc058902f03e2083c2e5834310760dbc1b98239043a0fba0a1c09700020d5c66c4097812e005402380dd040600bc03987d9101201bc0a1822b0b8a140c01181650c4a1ef4215416580020cca04bc06f0246050c07e835101ba0054023816b012e060c208848f160629ec13a82af0b5a3c340b280511c71060e00084f71c51025e07c87d9101200042e284f70a06025c8ba8f0117d63c5a0a1c123028603f442580dd002a011c101911b084213dc4308f388287037400a804704da0054023822b01fa212c27b84531c8d04060e3881722d503f600a80011c2e00547a080fd002a388c2ae84eb0a0638745118e2481fb0054023842301f90376000810101ba319a04bc003012d040600080dd1c5e050c0c18015008e000406e822b0326061484b803b2302418c0ee83af0ba60004045832f020213cc7154193830603747c881848307000406e802d1c62000406e8685028603740008e2901ba060a0c2c015039d060e211800121ba201c3e391df1c122a146a1414381ba064c00a804701ba000414f8cd881c7005414f804681bb038c06e8c7081c7050c06e80e30f1e04a41ea40e381ba038a0a1c0dd027631c407181430f1e0054023822b08d6026a0a1c185030606d40718413005a015400a8047045600f40d981b9032a050c0d5828f03e206f41cf83de832b00b402a8015008e08ac0dc83bf028e1e3c428834f032240d41ef81bb032a006415c88188357063c0d541b3802a011c115809a830b00b40da8015008e08ac0c780e303061e3c0c29179212606ac0f88b7307361b8a0d5cc29055a06aa0c1c2b7002a011c0d981b5005a08ac8d38219030506ce11583a71851060e0c78015008e08ac0d98183000a328490087d6836b446407141b38306408c618418f884631ca0c1c015008e08ac2158bf31012060c3ec91911851038e00a8c6481bb0374071808b178103760718015008e03741158d3d0712204488d414d8c6604be1158d3d0422418c089c1dd1479037600a80470456026c07180dd00aa044c1a58015008e08ac8d382191a7a084483181dd025e0f7c02a834b20c608ac69e8b7b027643041ee8e1105ba26840c78cba825f182451e4113802a011c115809b002a011c11591a701c634f4108811307da18cc8318a3c8227038c00a80470456084469e816b01ba1e3c1f08b9f07c204ec115838d152d038e06e813b025e0534071878f0251038e00a8047045600b404591830076104c02a811301c5053609780dd0276053400a80470456026c016878f002a011c0d9846b04561b54918911b1a4d06ce00a804703661e3c23541b3884608ac918911b19b905360a6812f01ba04ec2518015008e08ac0ee90630fc2128c0168055036611240ca854307be45141a7419588a21124016803d16ea0ef402a81b7032906ce01e80550f1e476429a81b307be30341eb834e8367476401e841320f22efc0158ea7014641ec14589cc832b104c3c78fa9035a00b402a83bf032a12845db86a707be0a2c35f823521fa18dc3d18756832b0fa41a7414d825e037409d8fed07c244f42188015008e08ac016809b0f1e09f2097c12f011603743c784f702521092097c02d01ba04ec09783ef025e0054023842309ee0d6c66e412f805a1e3c00a8047045604bc1bf4111a23626848b98219234d041600a808b1e81037600a813b01ba38840828015066104163c7801509ee09ac70d40dd802a04ec7108015008e00b406e91731c4603f61ad8cd681bb00b43c78015008e08ac0d98015008e037427b90dd1db1037640487d91da6335a04bc02f1bb1005604b8195011a000406e8195020a00541bd40dd802a0cdc0884097866e00560008097002a319a04bc097002a0f3204bc0970f8e06d404b841b0582037400a80fd043a312c61f8b4b18c5037604b81b5029a03f42118015074a04e410e8c3f01ba318a0a6c097036a00b42e2813b029a005463641b5836a005425341b58116025e04b802d002a194400a81b51851063618a81c905bd025e082822b005a025c00a81bf163a171409d83b1031a13ac65341bf812e005401681be81bb07cc2db844a812f0054614809701ba1bec01990dd224a462a06ec01501ba171409d83b1020a08ac5858097031a30cc615841721ba20242788f7f18761bbc8fd82691849037606e8104812f00540da8c31045206d400a83a5186243744048423012d06d614f810481bb08ac01983a72315005606e8015032700040168e30829b105c24781ad0b7607540a691ff056a2acc0c94015836a1f1c00a41b5802a1e3c06e81df022206d420b822b0b8a04ec016808b0582054c196839d035a09347098e5d1b2e35341bb8f02836b171409d81df002a06d40ef80150072171409d802d076212320dac78f04d506ce0c6809a802b005421980dd8222)) (q (ReplayFast.packedGroup 6 0x478f415b80023cca0abc0011cf105360008d74828700046eb413b80023732098c0011a8904be0008b46824700046bd41198002358a08bc0011aa104460008e7a821f0004791410d80023742083c00117fd04160008ef681ff000477840fd8002389a071c0011a0d03760008eee81b3000473740d380022f92068c0011df102c60008e18815b000471b4097800237e204ac0011c7d01ce0008e3480cb000471e406380022e2a02bc001171d01360008cf8808f0004676403b8002346200ac0011b1900260008cda800f31a4000c001002a002400380910a0a001c047804d005a36840fa80ff1ffa108421e8de709ee140c6ef8c191be100560008007009a00b40448ce4800300ec00080331ec60052000c0070112000400a804700760e9421190dd0b6e202440687fd19ba411c24384851ab60c2c6584001800e02240268417002a011c000803b074a108c2e2813b19b243743c785b7101220343fe90470906356c0d68cd506a61bec0aa8456808f001c0478089197d00ee01d829f002900ee0038089008d0056282803b0029013e368836c809b0134004c5050012001a026d17f000d002604780091b11011e0048cd680870e2c01b804f07c60bba00ac007001b023c6c2400989ee001c004802d011e003400a8424808301348fb80d8802b43c400a4009801a001c83b8008802b10446374009801200361fd80068013001c01b83e30082010c023801500760104004800d1bb9011e020800707c600dc02184ff002a0104004815f1bc9010e7e78b74801b00342334041802a002402084f70a0a3772020c00707c6013c1ec845d002a2d4c159841303aa473201dc091000d005604780068013001c04880090769003600383e3173e00a402786330b1e160c150841c8013003400383e3009e0e2c1d880d3192e00248e9400d800e00341c5854b002a0a7c6c140158b6207dc00a8b3d107e405484485cd094a14146634015999e13fc693400d87c6013c1c58b6f229a00265de841d211a02b2003c007002a0024632400780ae001c210800918da00ec85f800907a9001e000800918ce00ec0bd804100c640842518015008e003406e820300e6001421588091efe405410185b1000e0192020c03b0086003400480dd056e13dc2818a2d194633d4622403b8086212c3c780dd0b8a2d4c01d80411ada416c2df845e80cb04c40f68fc304360342031c0630019010e004818f0086038c0064063802a011c1d480dc8087003400480dd00860c8427584f7194e32840b58eeb066a213c08b8a2d18910036006805780020024633400d80120034614808b00770024275850518ad00360068009185203742e2803b00ae1e3c02a912b1ada451c247841517c212fc33c815701f9015e04580418012129a01dc08b01ba00ec197833d0081010e00486508083002486e86508077002427b8ca1002a011c06e90dd101a210c4049015084607dc5b8821d167a15d45f9400da43e002406e85c5001a212c1748c34801b00240068c290076096c5ba400d80120054023822b001a30d42298254801b0024045800d0a0a3162006d13d00aa44ac5b7909f229a05f420a8499035a1af4145808b173e002443085830b0a1d4c0c6400981ba0054023822b0002025c0588057001233dc75f82030396446c4d08f6b0842086401f91a31d79002606e8015008e003407c877920321dd47b3877d206200bc1018057016208ac03281cb0f2a446c4d0904b00c60aa41fb83f90842321410c834d0012010402185cb0e7221448d382010a42056c5e58bcd1aba069408687cf020e0c1443591c680cb005402b809700ca13ac76e406580ca037400a8047001a03e43be9047005e080c02b80b1012e08ac8d3810f020a182430786131daa408c27e8c851dce1b246e44065802a011c06e800d0406015c0588097045601940888ee480cb048c006c0b100ae025c00a8cff008e072c06e822b0b8a0254032810519fa1084215880b203204645f98219040232cc245800d049d041602b80b1012e0054023822b234e043c3098b03013501960588057002a340c03284eb19f9019602b80b1012e005402380dd0456019204ac0570162005404a4065a34e043c10c854b169d015e02b80b1002a011c06e822b00ca072c0828203223626847b58421043200fc043809b02d60972082c057016208ca032c0b1012e0054023800101ba3434101802f01f21f64811918b101210846428f0f22ea140c27b8f050d923c446618efc80af0054023822b016201940a181cb01ba066402b821913422fcc2108cde80af03742e280b1002a011c1158057012e08440cc81dd0286072c04d806500aa214475381670322032c4b88475146d019602b80b1012e005402380dd045617148d3848f21de0414302812e80af050c00a80470162037411580570406268488d82190842469c1374057828602c40a6840f0bea025c00a8047045607743c781cb016203742e284c9234e2dec10c8225025e0664108809b010a0194187860b0c122fcc11b817b14161c9c521805707f21ebc38783850536405443a8a31053a17343f28cdd0da643aa0a6c0b1012e005402380dd020b08ac2e2814c8197104423281af019502c604583510162041207ec48f15762f8422e823d0fa502c607e80dd0b8a0054023822b1ed203f4058809701ba1714174808b00aa) (ReplayFast.packedGroup 6 0x19e30580748097038418b8ec280830224048802d042234f40248087044a003401b91f7005601041f383e300d20eec0708fb90096181430581ad09be0f3a025c02d0122023c02584db081a090c5fb85288083012401b802b00ce00b400e800d078201b420280411096027407084db00d502760248087011e189430584dd175101062028049010e00b417b80410c12182c1568bbb00eb13340564041880a0124043802d00d6010426d406b8122023c02540678092021c11280370122019c03583c5058614a2025c2310045010601682f7080e012405d86130605007600e8175052a00dc02091f700950106006823d003a0224016809102ea34f414c82851e8a0a4414a8241043200dc1e3840509b603940d080090082047407a404180ea1df47c2908703d5007605f8295050a00dc0488043013a206400e89ab19e6076a00ec0370086027405f881900820f9c00e40bf80d2019c020409d852a0394188846280830a6414a8291050a3d1401b80410789007615c9176801b003407d800d050a2a3484d9176801b00dc20883c107ce474c5468f45012201240068293003a11a404e8727017e0a7c377915a817f10448e9803707820f9c546828f180e0a4c7a28049044e102c30e840d0a1e12f4375833a813b00dc20883c107ce452c8e98049151a003400e846905a90076147848f242205dc27080e10039003601b841107820f9c048808f001a02fc393839d013a0c3c8a58ad70122023c393839d013a041a05fc08f021a02fc08881d702f1044601b841107820f9c546848f183243bc25e850f0dd6150205fc10d0822474c5468111091e3cf460c80bf0b8643ba088c1110822474c07e41118822474c234810d001a023c088801504b602441ba84ef02ad053604780148223023c00a803708220f041f391d3151a096c048808f022213bc08782d5057219cc3538283180e0224538854d02ca00b401181c304261d2c03e41119f26352c1cb410d812200dc20883c107ce452c187808f001a02741ce8ad7020f11e456d400d806e10441e083e70122023c169800d020e0c3c086817306b2008a086c08f05a605e4247841117bd041e37991e9216605e2006c411011200dc1e083e701220b5c00681070d2e0442083c03708220f041f38a8d0a363d1404782d10d2e09a4083810d029a44840f6414d8406402c41d8b6109da443c087817302990b4628d802d05a21a5c0f642d1811e1a5c0868b7110762d84887832302990036208803707820f9c044872705ae141c01b914b01220c3c0448f45011e081c00681f505a22aa216bc08f0a0e08ca169c03708222a348e9804905a6123c4f881ad0a1e435407083d685a700dc20883c107ce474c23482d305ab01a440c42d3a0e2452a168d12104210b3e0ca876902c90316016823c817f195424c80bf05aa136205fc4990d7a06b2057c341068a02fc057802a813f031400c809f16910b360fe81c6853f18cc01142598542050a129c149082e05ac2478b031aca30548ff8c110512105c12c423d801601ca0e5c23308b60932005c1cb001507fe127821f01c507060e0823c8397024c009405f832a059402f80fe8017002c03940ab83fe1762008d051002241ca005c00b002713ec00a400b80e60b3c005829f011e001c0328097015645e400980ac815701bc69e8da716c2051c04781cb015604c407e848704a502ae0378d3d042204dc01e8147011e01543c7826707c22e7c89e90790ac2156c07282e700560c241d091a717420cfc1ed80b301560b1e7598528839718cc13e81dd13a2049c098413780ba02c2005c2cf00ca025c14f808f000e002c009813122f202b2005c00b005e023c2438f8f16c204dc12980fc826f07d488c827d15da26845c882cc8017002c0988163026e07d41638da70efa3e14879400b824e370c05840058396002c00287d6801708740e582370fae1ec4005901a853f019414f82cf8116002214fc25b011e01cc04b8007043a004c0178835053e02b2009c1f5005e10a42428f971ec2004c756404f838e072412d8375036e013c0e741af84b61c0c1ce81af0f490aae2d882aa858b0ffc59c41af8d9e1b4c0d742c180e6138c05642b7828e442215ac49503590ace26882f4831706044aa818b1379042e08581ac821312540d683530269037e23180df02110ab605d84e0835713bc27d81aa855707ec36785ce854b101c2e085bf219a0f1a08ac11502360a9418d42a9823e04c2150c50709f606ba0d1c2d106a6068a14fd0c10261003e092800e82731f1c09c40db9f66036a14ec49d08750a36315838e85170a2c37e41298ebe1fd207bc0570251000600080f68173000405c427d80020f2a04ec001013909be00083f484db0004306426980023cb212ec00117e1096e0008e0a84ab0004598424f80023472126c0011a3508f60008dd4847300046074235800230ba119c001198908a60008d1e84370004609420b8002302a103c00116d107b60008f2a83d7000471d41df80023c920e7c0011e6107260008dd2838f000473e41bf8002398a0dec0011cfd06ee0008e768373000468a41b780023c720dac00117dd06ce0008f1a835f000479041ab80023c620d2c0011a2d06660008f28832b00046e74193800231fa0c7c0011d9906360008eb8830b0004768418380022f220bec0011d9d05960008f2682bf))) (q (q (ReplayFast.packedGroup 6 0x5f40c7842701f21df405ac843029502be0158252813b057c06e8427052e02da019c02b006501f6000802b0512195c3908033960608f2000c093013a096c015823d02d63bac045820d109e00cc000819d03360e543a387490a52326c1024001805608f4247816d012605ac045809d04b600cc775884f041a000403e80bd029245f203ec093005608f460c805d217e02c2000c00100fa065c05a84bb0a5102760b5802b047a022c0a786f3072244cc91081d3033d01ee11e802b811600aa03ac30f04fa044a015c02b00f610145eb858b012900ae004808f0056005c03d8075005a02bc3ef80931a7a06b45eb8007218200bc04e82a50a3602546d3877d00e62d8c0f5409d825e300c0da8239024e0272057c093012e0024047807b000e00b424b840d060201d401580550042005c057825d036a06dc06e87ed017e06ca057c08f092e103418080750056008400b816b015e02ec85880c1017e13e411c40c189f2086a05fcad3078e0f0c86680c10a3102ee03a802b00a60154049808f1562301c041815c815f00ac02880551d8502762d88c1680f7024c164805d016229ec164848f0056014402a816b08223b0c645864d07a6413425e402b82d63c3403a802b091e3bac20882ae805702740578075007a0a9c0b5807b0116024c786822516b2023c68880f31a2200f40168d3d044a084405d802b078e101426d80c901c20d2c05f40c9805a34f416380c8805700f415383bb23ee0334051802a81770f041e28405244a47dc26d86130056039421b80ba813b02bc03a816b00f6022c049802d1a7a3c3404e83b9042248947218a96813b01d42248451015e00f4153807b1e1a08940b58b591a2203cc866809d077a2b4c06986a1133d027603a803d054e1124228816b1a222f8c0d6807b219a02bc016808b0126023c1e180f5042201d4425803d054e01ec0b58d11219a11242288be3011e030428c802516b23c3411280f3015e00b437e90c10092024c0678a1301ce41a415b825b01ee16ac8d2809c81ef0a8c7e5807c819f023c03a803d054e01ec0b58d11219a0304224845117c62d64786822501e602bc01686fd2182012404580931a7a05ec26484d1009618540678285042a03dc172814701f6040c23f896512fa04cc4c34103951628440998aaa81f700b469e89e108fe256207bc25b073209cc03e40f5807a0f0c1878ab10566447a060c5630ab20fc2057c075007a0a9c860807b02d6022c049802d1a7a3c341128b59011e190438a8405092e344426f80f3222e084c05c80b3019a433406983c3018215b40578752818301d401e816b1a220a9c03d802d0126022c5ac8f0d044a03cc88b821304b643040248d3d011e288c0ee827d145e271452082f305da066c0608a8081a70ef4288850d01ca02ea066cd6b15a602fe0ee827d146a11ec4b840b394c2100c38240af881a164415983f0813b02740cd82bf068e0e6204ec07d0682096a03dc4990e361b8203cc0b303b101d6049802d026d01a6393830f1479019e22081f1226a12243bc840d1f5a10e42f440118596004200ec01d011a025a00ec08b002a01a409880670456022c172801d019a1624016806700ca20b4056826b0479007603382cb06ea07cc03a801d1e0501d6033812106ea07cc034802d05ca3edc1b28363043a0192036c02d01ee08f2034c02d027208f2033c7c704b501268d5823f05c500160fb8004806f1a34347810315fe086a014c0370052001a01bc0070122003401b825b00ce0124226823d005a07d41664049806a012400680b122fe07c402b802d047a105c22782a703461bec0aa830d0986124c41b876101660982033c007001a10f4034806680d7156413c4069800e00342268c5080cf3ff4058404383ba09f44bb4037800e00dc62840418f1e034a01bc0890122025c1ba800d006e113405840378012024404b917f005a0914032403383f207cc0234023882e0124153878f101e09d415d855b16e9007603d8a86802316c43cf8487219100360118091001a025a007c83520b2003a006c08f002a0034014806504920252006c00d003a08f409a8029047a0034047801d183200540588065055217cc3ba80330b6e04c400880ac805302240044023801a00b400ed17f0161006e38a835e801b0104011800d006e08f400d83c1078a101c00e80852065007601b801b0782101c048800d047a00b48a68d3d04220f1402080231e8a01240338085003a187430c8043005242845bd8059061e07bc83a8529057a01e200ec037001a08f400d8049078a019c01682f70122453469e8211003a3b0c4024067806e3e6c339854900d9006e0068023003605cc160401b812200341f3801d047a00b40448d3d04220f8c01b806900360a0c1608529202e1a9c32686731d860f1c2028e6c803701a40118085012200341f3808f003a08f401680891a7a08441f180411e8a00dc024804b06e2019c15c80c900360064051815900d61a34353829b0ce20d841b3834080d708f4016809107ce02241088f4500920a1c14082c105c60afc05791b30ce21d2c5f1904480cf019c4c08aa108fa2a6a033c06712fe11dc54e406788e211bc4c24041801a08f41608715011e096415084f90275008e006823d003a003401b8091009200b404380890422089469e8041078e0f1420283e30096136c03390390045) (ReplayFast.packedGroup 6 0x8f4115884d001e09440488b1b0701003e02f802d011a000411e8031002e02c40078d3323c6141c091400f80be00b404680010162014c11e822b109a003c03d825a801f0234000803100de005c136805f005a0244003802f03f201dc3be87750ef23e147b39019001e00fc02a9215038101ee20b827506a644fa038c1490519017e03d805f00c30004056405f802a017c01881eb00de1da4032405f89f601cc01881eb0122001c017805f023e01c409f80b10efa40c403080410456213403e808d007a021a046c07b0159021e208848f04ea35b42d6830680fb07ac0fe803080c3005c09880150122001c018802f00c101ee04984ef0029018608f905c80bf005c0984031811a002200fc01d0011005e05a808d00c201ec1148093003e00b40ff801700f6024c04680b5045208cc0b984f50349007e0488007011a018403d804d0062007c01d80b50452017c12d824d0a460aaa03dc061011a02d403d802d012602c4230807d02e604fc0e784f503bd01f602f825b00f600b4049808d00c202c4230812b0122001c01780710ef2406411191e5010d005e1238017038901ee046822b109a01f40b18053047a029404e807a814b08f4030807d02c602c40298173011a08ac426809d014a13d4230409d882e042203ecec10479018604983a30175017e04680090126017c03e827b00c101f605a91791751018605a802d074602c409f81df09da073a02fc06f002e017c0b1806100f613b40524061861a08f202fc23d092a03b200fc09300c2007c03e801709da017a03ec0b5019a056a03dc0b5028602fc0ad401f80aa018402980bb016a08ac4268017011a007c549913d07be0f842c3855b0ac2164405880c900f601f410481cb027e450c0e7407d80a608ac42684bb096e09fa03dc017016a1c9404680530456213440c829d058a0edc89d80a503d213bc0a1401f817602d400b808d00c2007c3168247039605bc2328ea30c9a19546f586ff028a032c05b80b0803f005c60680bb00f6088403e8deb010a125408d801f0e0d01f660684951d4605bc03e8707028a12e40e1407b802e30340308053017608ac426809d10a2119475181711eaa02a42b081cd019e01ec6f540cf826a02ea03dc6550c9a02d437f807b229d02a603080530456213404e885102e23d5432c864d017612545cf83e1015237ac17f85468153193405d80b500c2014c115884d0b561a9415f82571bd61964116807b8caa193437f902716f9018605a82230c4e018402a855d10a23a3c600861a80c302ec4fc80a90c4e088c05a80bb092a005c030807b011a0244003831f03d2033a054c627044602d405d8495002e018403d86190b82101c30d822f005a08ac42686710b262f8c37f80a9028a2df4075902704ad01ee7e8825f151d018600b82230c4e02ec05a80d301a201ec05d80b500c21e2414083fd038627e2068c017011a02d40488007019f050c0cc82291c3e034203dc0170446189c11780bb016a08ac42680cf01ae0ad42e0922f0c36157c06c835d05b60e1c03d40d993f202ea06bc0170446189c05d80b501a7101c30c8fd113f1033e31380cf0e721cd456d40cf95ba1cec57d40bb802e02ea066c21f01a10326115884d050208840e640bf8ed2073a05dcba9016b005c04980b5035604ec2718194816f04fc0f540b58126023405a802d074602c423083a3016202d40168017016e04fc37340b78122001c1d180b10062023405a822b109a18a4111822f013a005c0d28d7901c601545a884651d4619542408348816b023424a8093002e08ac426814123fe072c05a82070382072402a813f0162104487784c3097e1bcc36f86eb088a19742898faf1ffd02d600b8093011a12540a091ff09de029616781de813b0a14148816f01ad01f60b780a480f720e406b40538082087c1054051842234f44e2401f86523bb200bc49b02e6024413d807d003e005c02a8051023608f411191011d86322c32a805307e201ec31380af06d20272057c6190c36101c2c383c680a709ec03e805100aa000411e91011d8619643268c8b04460234016801f1ee604740298017016a15ac1aa80af0466141c11440af815e02c41e091c9078902d613d807d00a2015411e91011d8619541118c8b003e005c31380b50782101c0f3809c816b09ec11e807d00020234016801f1ee6047405880af046613ec0dc40af827e0ac204ec1730936046c60a826503a2045416d407da21a088c11e407b812201541f5406784061e72023c18b0302061c0c48968802307ec008403386f20b8a015c6ef00cd002e0188e98800300ac00084a30015000601980010056023c023807b091e29ec87784110d7a1c841489211002e01547618c8b07820f1c25e83d307e214e43e94047805601f411e80330e1200ac047808b14f6093c11a804d08aa02740718093084e011c13b80b50ff10276019800100560154049921100ba1c8420b81d480fb00cc347870900fa0004015808f02d602741e480550126214490882190e4219543248653047a0aec02e818502fa06fc0c781930b5e080c07c802f1e6a26843be86cb2062411c421900b046e04042fd409d8056027411e80af0056123c53d8455012606f406c81bf016e0172057c08f000d02760478007005600cc38480af013902de20b812904ed02be11580330e1200ac057805d031a)) (q (ReplayFast.packedGroup 6 0x15400389e30016059c04e88508017105c751846522c610d40d640078292001443080010016071400380a5109a0a32001c02d047a00140018041001a00d41f2844f088e0d4c0114007811600b411e8417000e08e40158254800f022c016823d02921e9c1d2808f000e00040028003008242e40cc815b0452048c214848b1f2d002e0029119000207140168183030a01c411e4009800a212c430823c800b0024002805b00520052002c009000a026a004c01300ba02c4002800b047a17d400980cd011e001c0018041007a006c133801f00120b940a38011044e0894079809f08a20ee41de80190066058c05080ad07260adc0288563016e005c15c831912e228c451d800f147228fc0348a0b01e203543f1817e8033000c020801b007a099c002800b047a0044112822701e600240a3809f0892007c1dc845117c6000400983d1021600641c88f3a8033005c1a240118012051c00f803d0036099c02a8005001608f40478001000601041a780bb10a21e8c3228169032240d404f82710031002601e801b00aa00140058013019a023c000825b00f600241a780bb10a21e8c75383df0172064416c82fd12b201e4013400984b6001400980cd011e001c005800904322f9c05c80211342024404b80110119008600081b309c6043a00fc03d0036002c11e8001173e44f4850805903520b9a00dc00301f90066228844907722f8c019810b06850026002800880270314005c053000a002c0bd802900b6026a005c14d002602dc0054013800a000c071812d0002023c3d380ff000e046424583f1118606341d2805d005a1f747cb810480170014001804100160064047801322721044226846b019e017c89980931cae29d4137820303d5004e002800b0032023c00d803b009a004c02e401b800a002c00c808f040603440098aec803307d4119400b803200f413380050006010400a846b03d6002483b8007007a099c07c877d208e002a00cc0050032023c006823323ce02c200ccaed01a6004e0038005005a00243df80648017017c00280030082219c22680db0016026c23581491f7201d44e2913304760b8401f825a8017000c02080172242021a002c08b002a002c045801d00ba02c42268fdd10ce146c86781f10112001c0a980390006001405b8aed00a603f402a863b0ee2411c3b28b150afa0254009854b064a078c1ef4013a19e07c48b3825a800b2bb400e8089000e014c0f5800500c9002e039808b0025000e029800b002a006412d837500060f2400d40198792000c00580150052016c00f8019082a2ac428d806d06fa07c40f585b115da03bc7b88814803700a402d80b700be0fc452c80c901de010a001c02f003e006411e841500da00f400580150052016c1e4800302a201fc4ae801b006e011432586530b7e1564299828b228e14640128021034e012c02380bd162644b41a1804923be02640188094808f011c061808504e2187483280c6809702a4195838301850116005802f003e00641e4823d002a00a402d803d000605444ae801b006e2ea401e895d082a0c04866831d014e028c7fa40378182097200dc06d0196189400d805700960c4c042822e800700bc00f8019047a1054036800b002a0f2412d800300fa0dd40f9902f023a04f4022804f0196189400d8301016600dc02580578b7e01aa025c415060200f4866831d229a02bc24b80a710e6020c112804a809f02fc0274045836a04bc1258c02806f02d401b401980320022017c019001200bc0a9801f089a3a14433800b002a00a402b89a715da098c299883703c900be0a9801f089a3a14867806d11861044433803d00160054014805b07920fc402b806500fa098c299833b106e03846f084c4803f02c402e801f00330064005801500a600bc058802900ae018c022876d0fb202ac07c825b224207aa022c00b002a19bc014402f8052011488e8ed30051006611e800b002a00a4017806f131600b4066400b811e001c03b814900ce02c40308f9908b21fec3b98081001610f40748018801700041e4805d005a1f740478007008a002a040c067016201741e4806108b2023c000802d0fba001c0228081087a002a040c0670162017403b8b85079201dc03380b100ba105c0a4800101ae11a4415808081af096c1e4807700ce02c402e8149240a023c1f5808b0f4e035c0308459026204944fd40d780020694276822880cf035c03b88670a3600f40458149011e001c00083c900a6015c03180090fda019c57680650a6614ec06f833a81af01dc02b806308d607aa069c05d0161034602e818e80ef022c0048077018a07aa056c16302c101de04780070002014c17880ac80a306c403b400f801e0142067c00f1345010e007804280d3003c0344075801e01d2066c00f1a79006e007801a8197003c1af40c9801e3702027c00f009d02fe00781ae8177003c10040b7801e09f205ac00f0b1102a60078812814b003c702405d801e017204ec00f1839026e007809a812f003c0e34093801e0c3a048c00f037502360078116810f003c106407d801e083a03dc00f042d01de00781e080bf003c0ee4053801e025a013c00f03ba009c23d847514d1009e0078007004e138c900403f85d628ba018c0310e6a1cbc39d8ae4806300c43998739160100c6570872b15c5005e108800f80be00b4046800100a6) (ReplayFast.packedGroup 1 0x1b001202c402e801d0002026c00480b100ba39ac0014001800a0004016884b01a5000611e800510c2034c0a480050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29518 : (runProg 6 (evenMask 217) (s29518,get4 s29518 0) p29518).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2552 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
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
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [24, 58] 1 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6251 := (m.poolC false [12, 29] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 46] [58] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6669 := (m.poolC false [45, 63] [24] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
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
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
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
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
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
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h18 h21 h36 h38 h44 h48 h56 h71 h72 h74 h82 h85 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s29518 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3666,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1110,Z5178,Z1110,Z1110⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6617 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2831 u56 56),(R (R Z7509 u18 18) u82 82),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u72 (R u71 Z331 71) 72),(R Z4084 u36 36),(R u72 (R u71 Z331 71) 72),(R u72 (R u71 Z331 71) 72)⟩,⟨(R u91 Z1379 91),Z5432,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u44 (R Z2247 u36 36) 44),Z6842,(R u44 (R Z2247 u36 36) 44),(R u44 (R Z2247 u36 36) 44)⟩,⟨(R u121 Z2981 121),Z7673,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z621,Z4504,Z621,Z621⟩,⟨Z1514,Z5872,Z1514,Z1514⟩,⟨(R u48 Z2451 48),Z6998,(R u48 Z2451 48),(R u48 Z2451 48)⟩,⟨Z3207,Z7785,Z3207,Z3207⟩⟩,⟨⟨(R u48 Z781 48),Z4958,(R u48 Z781 48),(R u48 Z781 48)⟩,⟨Z1635,(R (R Z6362 u18 18) u82 82),Z1635,Z1635⟩,⟨(R (R Z2673 u36 36) u56 56),Z7392,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1182 71),(R Z5264 u56 56),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨(R u37 Z1960 37),Z6700,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2887,(R (R Z7528 u18 18) u82 82),Z2887,Z2887⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4216 u36 36),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1396 27),Z5485,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2325,Z6872,Z2325,Z2325⟩,⟨(R Z3099 u108 108),Z7701,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z674,(R (R Z4576 u36 36) u56 56),Z674,Z674⟩,⟨Z1532,Z6028,Z1532,Z1532⟩,⟨Z2552,Z7022,Z2552,Z2552⟩,⟨Z3259,(R Z7807 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z830,(R (R Z5017 u36 36) u56 56),Z830,Z830⟩,⟨Z1658,(R (R Z6393 u18 18) u82 82),Z1658,Z1658⟩,⟨Z2689,Z7432,Z2689,Z2689⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3823,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1234,Z5325,Z1234,Z1234⟩,⟨Z2122,Z6770,Z2122,Z2122⟩,⟨(R u57 Z2923 57),(R (R Z7552 u18 18) u82 82),(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u74 Z504 74),Z4312,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u91 Z1428 91),Z5595,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2378 u112 112),Z6936,(R Z2378 u112 112),(R Z2378 u112 112)⟩,⟨(R u121 Z3144 121),Z7738,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u74 Z704 74),(R Z4696 u56 56),(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1548,Z6251,Z1548,Z1548⟩,⟨(R Z2589 u82 82),(R (R Z7310 u18 18) u82 82),(R Z2589 u82 82),(R Z2589 u82 82)⟩,⟨Z3292,Z7840,Z3292,Z3292⟩⟩,⟨⟨(R u91 Z982 91),Z5070,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1760,Z6509,Z1760,Z1760⟩,⟨(R u101 Z2740 101),Z7455,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3569⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3868,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5372,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2214,(R (R Z6794 u18 18) u82 82),Z2214,Z2214⟩,⟨(R u57 Z2948 57),Z7643,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4408 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1498 u85 85),Z5750,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2434 u103 103),(R (R Z6955 u18 18) u82 82),(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3188,Z7761,Z3188,Z3188⟩⟩,⟨⟨(R Z749 u7 7),Z4916,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u91 Z1585 91),Z6316,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2630,Z7361,Z2630,Z2630⟩,Z3321⟩,⟨⟨Z1040,Z5099,Z1040,Z1040⟩,⟨Z1847,(R Z6570 u104 104),Z1847,Z1847⟩,⟨Z2794,Z7478,Z2794,Z2794⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1137,(R Z5189 u56 56),Z1137,Z1137⟩,⟨(R u101 Z1898 101),(R Z6621 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2839,(R (R Z7513 u18 18) u82 82),Z2839,Z2839⟩⟩,⟨⟨(R u72 (R u71 Z380 71) 72),Z4116,(R u72 (R u71 Z380 71) 72),(R u72 (R u71 Z380 71) 72)⟩,⟨(R u91 Z1383 91),(R Z5450 u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u37 Z2287 37),(R Z6848 u104 104),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7679,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z642 u5 5),Z4520,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1518,Z5954,Z1518,Z1518⟩,⟨(R u48 Z2455 48),Z7003,(R u48 Z2455 48),(R u48 Z2455 48)⟩,⟨Z3211,Z7789,Z3211,Z3211⟩⟩,⟨⟨(R u48 Z793 48),Z4967,(R u48 Z793 48),(R u48 Z793 48)⟩,⟨Z1644,(R (R (R Z6369 u18 18) u82 82) u104 104),Z1644,Z1644⟩,⟨Z2677,(R (R Z7401 u18 18) u82 82),Z2677,Z2677⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3789,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1196 u85 85),Z5305,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u37 Z1972 37),(R (R Z6717 u18 18) u82 82),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2894,(R (R Z7533 u18 18) u82 82),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z450 65),Z4252,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u27 Z1400 27),(R Z5503 u56 56),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u48 Z2341 48),Z6880,(R u48 Z2341 48),(R u48 Z2341 48)⟩,⟨(R Z3103 u108 108),(R Z7706 u104 104),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z681,Z4592,Z681,Z681⟩,⟨Z1536,(R (R Z6048 u18 18) u82 82),Z1536,Z1536⟩,⟨(R Z2563 u18 18),Z7026,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3265,(R Z7811 u104 104),Z3265,Z3265⟩⟩,⟨⟨(R (R Z878 u82 82) u85 85),Z5026,(R (R Z878 u82 82) u85 85),(R (R Z878 u82 82) u85 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6449,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2693,Z7439,Z2693,Z2693⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3835,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u72 Z1239 72),Z5341,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u74 Z2152 74),Z6777,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨(R u121 Z2931 121),(R (R Z7556 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z509 74),Z4328,(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u21 Z1449 21),(R Z5659 u56 56),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2382,Z6941,Z2382,Z2382⟩,⟨Z3158,(R Z7743 u104 104),Z3158,Z3158⟩⟩,⟨⟨(R u74 Z710 74),(R Z4712 u56 56),(R u74 Z710 74),(R u74 Z710 74)⟩,⟨Z1552,(R Z6263 u104 104),Z1552,Z1552⟩,⟨(R Z2593 u82 82),(R (R Z7315 u18 18) u82 82),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3299,Z7846,Z3299,Z3299⟩⟩,⟨⟨Z1006,Z5076,Z1006,Z1006⟩,⟨Z1765,(R Z6538 u104 104),Z1765,Z1765⟩,⟨(R (R Z2774 u38 38) u56 56),Z7459,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3877,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5382,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2221 u108 108),(R (R (R Z6798 u18 18) u82 82) u104 104),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u57 Z2953 57),Z7649,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z565,Z4424,Z565,Z565⟩,⟨Z1502,(R Z5765 u36 36),Z1502,Z1502⟩,⟨(R u48 Z2439 48),Z6971,(R u48 Z2439 48),(R u48 Z2439 48)⟩,⟨Z3195,Z7766,Z3195,Z3195⟩⟩,⟨⟨(R u71 Z758 71),Z4926,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨(R u91 Z1592 91),(R Z6320 u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2642,Z7366,Z2642,Z2642⟩,Z3341⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),Z5116,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R (R Z1865 u104 104) u108 108),Z6596,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2800,Z7483,Z2800,Z2800⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3732,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5219,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1936 101),(R Z6627 u104 104),(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2847,(R (R Z7519 u18 18) u82 82),Z2847,Z2847⟩⟩,⟨⟨(R u72 (R u71 Z385 71) 72),Z4148,(R u72 (R u71 Z385 71) 72),(R u72 (R u71 Z385 71) 72)⟩,⟨(R u91 Z1388 91),(R Z5460 u56 56),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2307 101),Z6854,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7689 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z660,(R Z4540 u56 56),Z660,Z660⟩,⟨Z1522,(R (R Z5976 u18 18) u82 82),Z1522,Z1522⟩,⟨(R u121 Z2523 121),Z7007,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3239,Z7793,Z3239,Z3239⟩⟩,⟨⟨(R u72 Z808 72),Z4986,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨Z1648,(R (R Z6377 u18 18) u82 82),Z1648,Z1648⟩,⟨Z2681,(R (R Z7406 u18 18) u82 82),Z2681,Z2681⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1206,Z5316,Z1206,Z1206⟩,⟨(R u121 Z2093 121),Z6725,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2903,(R (R Z7537 u18 18) u82 82),Z2903,Z2903⟩⟩,⟨⟨(R u74 Z492 74),Z4272,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u27 Z1404 27),(R Z5532 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2354 u38 38),(R (R Z6918 u18 18) u82 82),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z3112 57),(R Z7710 u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z691,Z4640,Z691,Z691⟩,⟨Z1540,(R Z6070 u104 104),Z1540,Z1540⟩,⟨Z2568,Z7033,Z2568,Z2568⟩,⟨Z3271,(R Z7816 u104 104),Z3271,Z3271⟩⟩,⟨⟨(R u91 Z964 91),Z5045,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1712,(R Z6461 u104 104),Z1712,Z1712⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7445 u104 104),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3854,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u72 Z1244 72),Z5352,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u74 Z2163 74),Z6784,(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨(R u121 Z2935 121),(R (R Z7560 u18 18) u82 82),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4356 u56 56),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u21 Z1462 21),Z5699,(R u21 Z1462 21),(R u21 Z1462 21)⟩,⟨Z2420,Z6945,Z2420,Z2420⟩,⟨Z3174,(R Z7747 u104 104),Z3174,Z3174⟩⟩,⟨⟨(R u74 Z714 74),Z4728,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u27 Z1560 27),(R (R Z6293 u18 18) u82 82),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2613,(R Z7335 u104 104),Z2613,Z2613⟩,⟨Z3308,Z7852,Z3308,Z3308⟩⟩,⟨⟨Z1022,(R Z5084 u56 56),Z1022,Z1022⟩,⟨(R Z1789 u36 36),Z6554,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7464 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3589⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3882,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u74 Z1345 74),(R Z5408 u56 56),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u44 Z2227 44),(R (R Z6803 u18 18) u82 82),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R u121 Z2973 121),Z7655,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4456 u56 56),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1506,(R Z5853 u56 56),Z1506,Z1506⟩,⟨(R u48 Z2443 48),Z6982,(R u48 Z2443 48),(R u48 Z2443 48)⟩,⟨Z3199,(R Z7771 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R u71 Z764 71),Z4937,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1608,Z6329,Z1608,Z1608⟩,⟨Z2647,(R Z7371 u104 104),Z2647,Z2647⟩,Z3357⟩,⟨⟨Z1095,Z5127,Z1095,Z1095⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6608 u104 104),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2804,Z7488,Z2804,Z2804⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1148,Z5244,Z1148,Z1148⟩,⟨(R u101 Z1940 101),Z6665,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R Z2856 u103 103),(R (R (R Z7523 u18 18) u82 82) u104 104),(R Z2856 u103 103),(R Z2856 u103 103)⟩⟩,⟨⟨(R u72 Z393 72),(R Z4176 u56 56),(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u91 Z1392 91),(R Z5470 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2316 101),(R Z6860 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3074,Z7696,Z3074,Z3074⟩⟩,⟨⟨(R Z669 u69 69),(R Z4556 u36 36),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1527,Z6006,Z1527,Z1527⟩,⟨Z2537,(R Z7012 u104 104),Z2537,Z2537⟩,⟨Z3247,(R Z7803 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z815,(R Z4998 u56 56),Z815,Z815⟩,⟨Z1654,(R (R Z6385 u18 18) u82 82),Z1654,Z1654⟩,⟨Z2685,(R (R Z7410 u18 18) u82 82),Z2685,Z2685⟩,Z3508⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3816,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5321,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u121 Z2109 121),Z6729,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R Z2911 u104 104),(R (R (R Z7542 u18 18) u82 82) u104 104),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z499 74),Z4296,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u91 Z1424 91),Z5579,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2373,Z6928,Z2373,Z2373⟩,⟨(R u121 Z3137 121),(R Z7733 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z700,(R Z4680 u56 56),Z700,Z700⟩,⟨Z1544,(R (R Z6237 u18 18) u82 82),Z1544,Z1544⟩,⟨Z2579,(R Z7299 u104 104),Z2579,Z2579⟩,⟨(R u48 Z3280 48),Z7835,(R u48 Z3280 48),(R u48 Z3280 48)⟩⟩,⟨⟨(R u91 Z973 91),Z5060,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1749,Z6494,Z1749,Z1749⟩,⟨(R u101 Z2729 101),Z7450,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,(R Z5363 u36 36),Z1254,Z1254⟩,⟨(R u44 Z2175 44),Z6789,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z2942 121),(R (R Z7564 u18 18) u82 82),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4376,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1494 u85 85),Z5727,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R Z6950 u18 18) u82 82),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,⟨Z3181,Z7757,Z3181,Z3181⟩⟩,⟨⟨Z721,Z4906,Z721,Z721⟩,⟨(R u27 Z1571 27),Z6301,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2621,Z7349,Z2621,Z2621⟩,(R Z3314 u112 112)⟩,⟨⟨(R Z1036 u82 82),Z5090,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R Z1813 u103 103),Z6564,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2786,Z7474,Z2786,Z2786⟩,Z3602⟩⟩,⟨⟨⟨(R u72 Z285 72),Z3890,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u27 Z1368 27),Z5415,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u48 (R u44 Z2235 44) 48),Z6830,(R u48 (R u44 Z2235 44) 48),(R u48 (R u44 Z2235 44) 48)⟩,⟨(R u121 Z2977 121),(R Z7662 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z603 74),Z4472,(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1510,Z5866,Z1510,Z1510⟩,⟨(R u48 (R u44 Z2447 44) 48),(R Z6993 u104 104),(R u48 (R u44 Z2447 44) 48),(R u48 (R u44 Z2447 44) 48)⟩,⟨Z3203,(R Z7775 u104 104),Z3203,Z3203⟩⟩,⟨⟨Z773,Z4947,Z773,Z773⟩,⟨Z1622,(R (R Z6356 u18 18) u82 82),Z1622,Z1622⟩,⟨Z2662,(R Z7375 u104 104),Z2662,Z2662⟩,Z3375⟩,⟨⟨(R u21 Z1103 21),Z5146,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1880 37),(R Z6612 u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2827 u56 56),(R (R (R Z7504 u18 18) u82 82) u104 104),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3668,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1111,Z5184,Z1111,Z1111⟩,⟨(R u101 Z1890 101),(R Z6618 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,(R (R Z7510 u18 18) u82 82),Z2834,Z2834⟩⟩,⟨⟨(R u72 (R u71 Z332 71) 72),Z4088,(R u72 (R u71 Z332 71) 72),(R u72 (R u71 Z332 71) 72)⟩,⟨(R u91 Z1380 91),(R Z5439 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2276,Z6843,Z2276,Z2276⟩,⟨(R u121 Z2982 121),Z7676,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z628,Z4508,Z628,Z628⟩,⟨Z1515,Z5879,Z1515,Z1515⟩,⟨(R u48 (R u44 Z2452 44) 48),Z6999,(R u48 (R u44 Z2452 44) 48),(R u48 (R u44 Z2452 44) 48)⟩,⟨Z3208,Z7786,Z3208,Z3208⟩⟩,⟨⟨(R u48 Z784 48),(R Z4962 u56 56),(R u48 Z784 48),(R u48 Z784 48)⟩,⟨Z1641,(R (R Z6364 u18 18) u82 82),Z1641,Z1641⟩,⟨Z2674,Z7395,Z2674,Z2674⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u71 Z1184 71),(R (R Z5273 u36 36) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u37 Z1961 37),Z6712,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2889,(R (R Z7529 u18 18) u82 82),Z2889,Z2889⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z4224,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1397 27),Z5487,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,Z6873,Z2329,Z2329⟩,⟨Z3100,Z7702,Z3100,Z3100⟩⟩,⟨⟨Z675,(R Z4580 u36 36),Z675,Z675⟩,⟨Z1533,Z6042,Z1533,Z1533⟩,⟨Z2553,Z7023,Z2553,Z2553⟩,⟨Z3260,(R Z7808 u104 104),Z3260,Z3260⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z5018 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1659,(R (R Z6394 u18 18) u82 82),Z1659,Z1659⟩,⟨Z2690,Z7434,Z2690,Z2690⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3824,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u72 Z1235 72),Z5326,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u44 Z2128 44),(R Z6771 u104 104),(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R u57 Z2925 57),(R (R Z7553 u18 18) u82 82),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u74 Z506 74),Z4316,(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u91 Z1429 91),Z5596,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2379 u112 112),Z6937,(R Z2379 u112 112),(R Z2379 u112 112)⟩,⟨(R u121 Z3149 121),Z7739,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z705,Z4700,Z705,Z705⟩,⟨Z1549,Z6256,Z1549,Z1549⟩,⟨(R Z2590 u82 82),(R (R Z7311 u18 18) u82 82),(R Z2590 u82 82),(R Z2590 u82 82)⟩,⟨Z3294,Z7841,Z3294,Z3294⟩⟩,⟨⟨Z985,Z5071,Z985,Z985⟩,⟨Z1761,Z6513,Z1761,Z1761⟩,⟨(R Z2748 u85 85),Z7456,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3570⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3873,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z5378 u36 36) u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2217 u108 108),(R (R Z6795 u18 18) u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 Z2950 57),(R Z7644 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4412,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1499 u85 85),Z5751,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u48 (R u44 Z2436 44) 48),(R (R Z6956 u18 18) u82 82),(R u48 (R u44 Z2436 44) 48),(R u48 (R u44 Z2436 44) 48)⟩,⟨Z3192,Z7762,Z3192,Z3192⟩⟩,⟨⟨(R u71 Z752 71),Z4921,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨(R u91 Z1586 91),(R Z6317 u104 104),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2632,(R Z7362 u104 104),Z2632,Z2632⟩,Z3322⟩,⟨⟨(R Z1041 u82 82),Z5100,(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨Z1848,(R Z6571 u104 104),Z1848,Z1848⟩,⟨Z2795,Z7479,Z2795,Z2795⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3691,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1141,Z5193,Z1141,Z1141⟩,⟨(R u101 Z1899 101),(R Z6624 u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2841,(R (R (R Z7514 u18 18) u82 82) u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u72 (R u71 Z381 71) 72),Z4128,(R u72 (R u71 Z381 71) 72),(R u72 (R u71 Z381 71) 72)⟩,⟨(R u91 Z1384 91),Z5451,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u37 Z2291 37),Z6850,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7680,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z643 u5 5),Z4524,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1519,Z5956,Z1519,Z1519⟩,⟨(R u57 Z2490 57),Z7004,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3234,Z7790,Z3234,Z3234⟩⟩,⟨⟨(R u48 Z796 48),Z4979,(R u48 Z796 48),(R u48 Z796 48)⟩,⟨Z1645,(R (R (R Z6370 u18 18) u82 82) u104 104),Z1645,Z1645⟩,⟨Z2678,(R (R Z7402 u18 18) u82 82),Z2678,Z2678⟩,Z3451⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3792,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1201,Z5310,Z1201,Z1201⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),Z6720,(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2896,(R (R Z7534 u18 18) u82 82),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z488 74),Z4256,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u27 Z1401 27),Z5506,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u48 Z2342 48),Z6881,(R u48 Z2342 48),(R u48 Z2342 48)⟩,⟨Z3105,(R Z7707 u104 104),Z3105,Z3105⟩⟩,⟨⟨Z685,Z4612,Z685,Z685⟩,⟨Z1537,Z6054,Z1537,Z1537⟩,⟨(R Z2564 u18 18),Z7028,(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨(R u48 Z3267 48),(R Z7812 u104 104),(R u48 Z3267 48),(R u48 Z3267 48)⟩⟩,⟨⟨(R u27 Z941 27),Z5033,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6454,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2695,Z7440,Z2695,Z2695⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3839,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1241 72),Z5347,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨Z2160,(R (R Z6779 u18 18) u82 82),Z2160,Z2160⟩,⟨(R u121 Z2932 121),(R (R Z7557 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4332 u36 36),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u21 Z1455 21),Z5661,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u48 Z2388 48),Z6942,(R u48 Z2388 48),(R u48 Z2388 48)⟩,⟨Z3169,(R Z7744 u104 104),Z3169,Z3169⟩⟩,⟨⟨Z711,(R Z4716 u56 56),Z711,Z711⟩,⟨(R u27 Z1554 27),Z6269,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2594,(R (R Z7316 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3301,Z7848,Z3301,Z3301⟩⟩,⟨⟨Z1008,(R Z5078 u36 36),Z1008,Z1008⟩,⟨(R Z1786 u36 36),Z6549,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7460,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3577⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3879,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1307,Z5388,Z1307,Z1307⟩,⟨Z2222,(R (R Z6800 u18 18) u82 82),Z2222,Z2222⟩,⟨(R u57 Z2954 57),Z7650,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z570,Z4428,Z570,Z570⟩,⟨Z1503,(R (R Z5785 u36 36) u56 56),Z1503,Z1503⟩,⟨(R u48 (R u44 Z2440 44) 48),Z6972,(R u48 (R u44 Z2440 44) 48),(R u48 (R u44 Z2440 44) 48)⟩,⟨Z3196,Z7767,Z3196,Z3196⟩⟩,⟨⟨(R u71 Z759 71),Z4931,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨(R u91 Z1597 91),Z6325,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2644,Z7367,Z2644,Z2644⟩,Z3351⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),Z5119,(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6598,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2801,Z7484,Z2801,Z2801⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3739,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1145 u85 85),Z5221,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1937 101),(R Z6628 u104 104),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2850,(R (R Z7520 u18 18) u82 82),Z2850,Z2850⟩⟩,⟨⟨(R u72 (R u71 Z387 71) 72),(R Z4152 u36 36),(R u72 (R u71 Z387 71) 72),(R u72 (R u71 Z387 71) 72)⟩,⟨(R u91 Z1389 91),Z5462,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2310 101),Z6855,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7691,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4544,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1524,Z5990,Z1524,Z1524⟩,⟨(R u121 Z2525 121),Z7008,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3240,Z7794,Z3240,Z3240⟩⟩,⟨⟨Z809,Z4994,Z809,Z809⟩,⟨Z1650,(R (R Z6378 u18 18) u82 82),Z1650,Z1650⟩,⟨Z2682,(R (R Z7407 u18 18) u82 82),Z2682,Z2682⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1212,(R Z5317 u36 36),Z1212,Z1212⟩,⟨(R u121 Z2096 121),Z6726,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2908 u104 104),(R (R Z7538 u18 18) u82 82),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4276 u36 36),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1421 91),(R Z5550 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2361,Z6922,Z2361,Z2361⟩,⟨(R u57 Z3117 57),(R Z7711 u104 104),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4644,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1541,Z6083,Z1541,Z1541⟩,⟨Z2570,(R (R Z7293 u18 18) u82 82),Z2570,Z2570⟩,⟨(R u48 Z3274 48),(R Z7817 u104 104),(R u48 Z3274 48),(R u48 Z3274 48)⟩⟩,⟨⟨(R u91 Z967 91),Z5048,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z6462 u104 104),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u37 Z2712 37),Z7447,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3858,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1245,(R Z5353 u36 36),Z1245,Z1245⟩,⟨(R Z2164 u108 108),(R Z6785 u104 104),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u121 Z2939 121),(R (R Z7561 u18 18) u82 82),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z520 27),Z4360,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u21 Z1467 21),(R Z5716 u36 36),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2421,(R (R Z6947 u18 18) u82 82),Z2421,Z2421⟩,⟨Z3178,Z7754,Z3178,Z3178⟩⟩,⟨⟨(R u74 Z715 74),Z4732,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1564 27),(R (R Z6294 u18 18) u82 82),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2616,Z7343,Z2616,Z2616⟩,(R Z3311 u112 112)⟩,⟨⟨Z1025,Z5085,Z1025,Z1025⟩,⟨Z1799,Z6556,Z1799,Z1799⟩,⟨Z2780,(R Z7465 u104 104),Z2780,Z2780⟩,Z3595⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3883,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R Z1355 u82 82),Z5409,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R u48 (R u44 Z2229 44) 48),(R (R Z6804 u18 18) u82 82),(R u48 (R u44 Z2229 44) 48),(R u48 (R u44 Z2229 44) 48)⟩,⟨(R u121 Z2974 121),Z7657,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z592 74),Z4460,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1507,Z5854,Z1507,Z1507⟩,⟨(R u48 Z2444 48),Z6983,(R u48 Z2444 48),(R u48 Z2444 48)⟩,⟨Z3200,(R Z7772 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R u71 Z765 71),Z4939,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1617,Z6341,Z1617,Z1617⟩,⟨Z2649,(R Z7372 u104 104),Z2649,Z2649⟩,Z3359⟩,⟨⟨(R u21 Z1097 21),(R Z5128 u36 36),(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z6609 u104 104),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2805,(R (R Z7501 u18 18) u82 82),Z2805,Z2805⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 Z1150 21),Z5245,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1941 101),Z6669,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R Z2857 u103 103),(R (R Z7525 u18 18) u82 82),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z4180,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨(R u91 Z1393 91),Z5473,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2317 101),(R Z6862 u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3089,(R Z7697 u104 104),Z3089,Z3089⟩⟩,⟨⟨(R Z670 u69 69),(R Z4560 u36 36),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1528,Z6014,Z1528,Z1528⟩,⟨Z2541,(R Z7013 u104 104),Z2541,Z2541⟩,⟨Z3251,(R Z7804 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u72 Z817 72),Z4999,(R u72 Z817 72),(R u72 Z817 72)⟩,⟨Z1655,(R (R Z6386 u18 18) u82 82),Z1655,Z1655⟩,⟨Z2686,Z7424,Z2686,Z2686⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5322,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2112,Z6730,Z2112,Z2112⟩,⟨(R u57 Z2914 57),(R (R (R Z7543 u18 18) u82 82) u104 104),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4300 u56 56),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u91 Z1425 91),Z5587,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2374,Z6929,Z2374,Z2374⟩,⟨(R u121 Z3138 121),Z7735,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z701,Z4684,Z701,Z701⟩,⟨Z1545,(R (R Z6238 u18 18) u82 82),Z1545,Z1545⟩,⟨Z2581,Z7301,Z2581,Z2581⟩,⟨(R u48 Z3283 48),Z7836,(R u48 Z3283 48),(R u48 Z3283 48)⟩⟩,⟨⟨(R u91 Z977 91),Z5061,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1750,Z6500,Z1750,Z1750⟩,⟨(R u101 Z2732 101),Z7451,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3564⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5369 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2188,Z6790,Z2188,Z2188⟩,⟨(R u121 Z2944 121),(R (R Z7565 u18 18) u82 82),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4380,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1495 u85 85),(R Z5747 u56 56),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R (R Z2430 u103 103) u112 112),(R (R (R Z6951 u18 18) u82 82) u104 104),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,⟨Z3183,Z7758,Z3183,Z3183⟩⟩,⟨⟨Z724,Z4909,Z724,Z724⟩,⟨(R u27 Z1572 27),Z6305,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2623,(R Z7354 u104 104),Z2623,Z2623⟩,(R Z3315 u112 112)⟩,⟨⟨(R Z1037 u82 82),Z5091,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨(R Z1814 u103 103),Z6566,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2788,Z7475,Z2788,Z2788⟩,Z3603⟩⟩,⟨⟨⟨(R u72 Z287 72),Z4064,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R u27 Z1369 27),Z5417,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u48 (R u44 Z2236 44) 48),(R Z6831 u104 104),(R u48 (R u44 Z2236 44) 48),(R u48 (R u44 Z2236 44) 48)⟩,⟨(R u121 Z2978 121),(R Z7663 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4476 u36 36),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1511,(R Z5869 u56 56),Z1511,Z1511⟩,⟨(R u48 (R u44 Z2448 44) 48),Z6995,(R u48 (R u44 Z2448 44) 48),(R u48 (R u44 Z2448 44) 48)⟩,⟨Z3204,Z7782,Z3204,Z3204⟩⟩,⟨⟨Z777,Z4949,Z777,Z777⟩,⟨Z1626,(R (R Z6357 u18 18) u82 82),Z1626,Z1626⟩,⟨(R (R Z2668 u36 36) u56 56),(R Z7376 u104 104),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,Z3376⟩,⟨⟨(R u21 Z1104 21),(R Z5149 u36 36),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u37 Z1882 37),(R Z6613 u104 104),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2828 u56 56),(R (R Z7506 u18 18) u82 82),(R Z2828 u56 56),(R Z2828 u56 56)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3670,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1115,Z5185,Z1115,Z1115⟩,⟨(R u101 Z1891 101),(R Z6619 u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2836,(R (R Z7511 u18 18) u82 82),Z2836,Z2836⟩⟩,⟨⟨(R u72 (R u71 Z334 71) 72),Z4092,(R u72 (R u71 Z334 71) 72),(R u72 (R u71 Z334 71) 72)⟩,⟨(R u91 Z1381 91),Z5441,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2278 37),Z6846,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z2998,Z7677,Z2998,Z2998⟩⟩,⟨⟨(R Z639 u5 5),Z4512,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1516,(R (R Z5899 u18 18) u82 82),Z1516,Z1516⟩,⟨(R u48 (R u44 Z2453 44) 48),Z7000,(R u48 (R u44 Z2453 44) 48),(R u48 (R u44 Z2453 44) 48)⟩,⟨Z3209,Z7787,Z3209,Z3209⟩⟩,⟨⟨(R u48 Z787 48),Z4963,(R u48 Z787 48),(R u48 Z787 48)⟩,⟨Z1642,(R (R Z6366 u18 18) u82 82),Z1642,Z1642⟩,⟨Z2675,(R (R Z7399 u18 18) u82 82),Z2675,Z2675⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3786,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1193 71),Z5300,(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u37 Z1969 37),Z6715,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2890,(R (R Z7530 u18 18) u82 82),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z443 65),(R Z4240 u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u27 Z1398 27),(R Z5495 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u48 Z2332 48),Z6875,(R u48 Z2332 48),(R u48 Z2332 48)⟩,⟨(R Z3101 u108 108),Z7703,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z679,(R Z4584 u36 36),Z679,Z679⟩,⟨Z1534,Z6044,Z1534,Z1534⟩,⟨Z2558,Z7024,Z2558,Z2558⟩,⟨Z3262,(R Z7809 u104 104),Z3262,Z3262⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z5020 u36 36),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6398 u18 18) u82 82),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2691,Z7435,Z2691,Z2691⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1236,Z5327,Z1236,Z1236⟩,⟨Z2148,Z6773,Z2148,Z2148⟩,⟨(R u57 Z2929 57),(R (R Z7554 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z507 74),Z4320,(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R u91 Z1430 91),Z5606,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2380,(R Z6938 u104 104),Z2380,Z2380⟩,⟨(R u121 Z3150 121),Z7740,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z707,Z4704,Z707,Z707⟩,⟨Z1550,(R Z6261 u104 104),Z1550,Z1550⟩,⟨(R Z2591 u82 82),(R (R (R Z7312 u18 18) u82 82) u104 104),(R Z2591 u82 82),(R Z2591 u82 82)⟩,⟨Z3295,Z7842,Z3295,Z3295⟩⟩,⟨⟨Z989,Z5073,Z989,Z989⟩,⟨Z1762,Z6534,Z1762,Z1762⟩,⟨Z2753,Z7457,Z2753,Z2753⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3874,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5380 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2219 u108 108),(R (R Z6796 u18 18) u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z2951 57),Z7646,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z558 91),Z4416,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1500,Z5752,Z1500,Z1500⟩,⟨(R u48 Z2437 48),(R (R Z6957 u18 18) u82 82),(R u48 Z2437 48),(R u48 Z2437 48)⟩,⟨Z3193,Z7764,Z3193,Z3193⟩⟩,⟨⟨Z754,Z4922,Z754,Z754⟩,⟨(R u91 Z1590 91),(R Z6318 u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2639,Z7364,Z2639,Z2639⟩,Z3326⟩,⟨⟨(R u21 Z1044 21),Z5104,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1854,(R Z6572 u104 104),Z1854,Z1854⟩,⟨Z2796,Z7480,Z2796,Z2796⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3694,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5205,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1901 101),(R Z6625 u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2843,(R (R Z7516 u18 18) u82 82),Z2843,Z2843⟩⟩,⟨⟨(R u72 (R u71 Z382 71) 72),Z4132,(R u72 (R u71 Z382 71) 72),(R u72 (R u71 Z382 71) 72)⟩,⟨(R u91 Z1385 91),Z5452,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2299,Z6851,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7683,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R Z644 u5 5),Z4532,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1520,Z5969,Z1520,Z1520⟩,⟨(R u121 Z2516 121),Z7005,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3235,Z7791,Z3235,Z3235⟩⟩,⟨⟨(R Z798 u8 8),Z4983,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1646,(R (R (R Z6371 u18 18) u82 82) u104 104),Z1646,Z1646⟩,⟨Z2679,(R (R (R Z7403 u18 18) u82 82) u104 104),Z2679,Z2679⟩,Z3456⟩⟩,⟨⟨⟨Z35,Z3794,Z35,Z35⟩,⟨Z1202,Z5314,Z1202,Z1202⟩,⟨(R u57 Z2070 57),Z6722,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2898,(R (R Z7535 u18 18) u82 82),Z2898,Z2898⟩⟩,⟨⟨(R u74 Z489 74),Z4264,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u27 Z1402 27),Z5516,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u48 Z2345 48),Z6882,(R u48 Z2345 48),(R u48 Z2345 48)⟩,⟨(R u57 Z3106 57),(R Z7708 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z686,Z4616,Z686,Z686⟩,⟨Z1538,Z6062,Z1538,Z1538⟩,⟨(R Z2565 u18 18),Z7029,(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3268,(R Z7813 u104 104),Z3268,Z3268⟩⟩,⟨⟨(R u27 Z945 27),Z5042,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6456,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,Z7442,Z2700,Z2700⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3840,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1242,(R Z5348 u56 56),Z1242,Z1242⟩,⟨(R u74 Z2161 74),Z6782,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨(R u121 Z2933 121),(R (R Z7558 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z511 74),Z4348,(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u21 Z1456 21),(R Z5669 u36 36),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u48 Z2389 48),Z6943,(R u48 Z2389 48),(R u48 Z2389 48)⟩,⟨Z3172,(R Z7745 u104 104),Z3172,Z3172⟩⟩,⟨⟨Z712,(R Z4720 u56 56),Z712,Z712⟩,⟨(R u27 Z1558 27),Z6285,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2600,(R (R Z7318 u18 18) u82 82),Z2600,Z2600⟩,⟨Z3303,Z7850,Z3303,Z3303⟩⟩,⟨⟨(R Z1011 u18 18),Z5079,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R Z1787 u36 36),Z6551,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z7462 u104 104),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3578⟩⟩,⟨⟨⟨Z191,Z3880,Z191,Z191⟩,⟨(R Z1330 u10 10),(R Z5404 u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u48 (R u44 Z2224 44) 48),(R (R Z6801 u18 18) u82 82),(R u48 (R u44 Z2224 44) 48),(R u48 (R u44 Z2224 44) 48)⟩,⟨(R u57 Z2955 57),Z7651,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z582,(R Z4432 u36 36),Z582,Z582⟩,⟨Z1504,(R Z5787 u36 36),Z1504,Z1504⟩,⟨(R u48 (R u44 Z2441 44) 48),(R Z6974 u104 104),(R u48 (R u44 Z2441 44) 48),(R u48 (R u44 Z2441 44) 48)⟩,⟨Z3197,Z7768,Z3197,Z3197⟩⟩,⟨⟨Z760,Z4932,Z760,Z760⟩,⟨(R u91 Z1598 91),Z6326,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2645,Z7368,Z2645,Z2645⟩,Z3352⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5122,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R Z1867 u104 104),(R Z6605 u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2802,Z7485,Z2802,Z2802⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3746,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5235,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 Z1938 101),Z6653,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R Z2853 u103 103),(R (R Z7521 u18 18) u82 82),(R Z2853 u103 103),(R Z2853 u103 103)⟩⟩,⟨⟨(R u72 Z390 72),Z4156,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u91 Z1390 91),(R Z5465 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2311 101),(R Z6857 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3052,Z7694,Z3052,Z3052⟩⟩,⟨⟨(R Z666 u69 69),Z4548,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1525,(R Z5997 u104 104),Z1525,Z1525⟩,⟨(R u121 Z2529 121),(R Z7010 u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3245,Z7795,Z3245,Z3245⟩⟩,⟨⟨(R u72 Z811 72),Z4996,(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1651,(R (R Z6382 u18 18) u82 82),Z1651,Z1651⟩,⟨Z2683,(R (R Z7408 u18 18) u82 82),Z2683,Z2683⟩,Z3470⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3813,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R Z1223 u56 56),Z5318,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u121 Z2102 121),Z6727,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R Z2909 u104 104),(R (R (R Z7540 u18 18) u82 82) u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z497 74),Z4280,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1422 91),Z5572,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2365,Z6923,Z2365,Z2365⟩,⟨(R u121 Z3132 121),Z7721,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z697 u10 10),Z4648,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1542,Z6086,Z1542,Z1542⟩,⟨Z2573,Z7297,Z2573,Z2573⟩,⟨(R u48 Z3276 48),Z7833,(R u48 Z3276 48),(R u48 Z3276 48)⟩⟩,⟨⟨(R u91 Z970 91),Z5049,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R Z1735 u36 36) u38 38),Z6469,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u37 Z2714 37),Z7448,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3859,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u72 Z1247 72),(R Z5359 u56 56),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2170,Z6787,Z2170,Z2170⟩,⟨(R u121 Z2940 121),(R (R Z7562 u18 18) u82 82),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4364,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨Z1470,Z5720,Z1470,Z1470⟩,⟨Z2424,(R (R Z6948 u18 18) u82 82),Z2424,Z2424⟩,⟨Z3179,Z7755,Z3179,Z3179⟩⟩,⟨⟨(R u74 Z716 74),Z4904,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u27 Z1565 27),(R (R Z6295 u18 18) u82 82),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2618,Z7344,Z2618,Z2618⟩,Z3312⟩,⟨⟨Z1033,Z5086,Z1033,Z1033⟩,⟨Z1811,Z6562,Z1811,Z1811⟩,⟨Z2781,(R Z7466 u104 104),Z2781,Z2781⟩,Z3598⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3886,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u27 Z1364 27),(R Z5412 u56 56),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u48 (R u44 Z2230 44) 48),(R (R Z6805 u18 18) u82 82),(R u48 (R u44 Z2230 44) 48),(R u48 (R u44 Z2230 44) 48)⟩,⟨(R u121 Z2975 121),Z7658,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4464,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1508,(R Z5857 u56 56),Z1508,Z1508⟩,⟨(R u48 Z2445 48),(R Z6984 u104 104),(R u48 Z2445 48),(R u48 Z2445 48)⟩,⟨Z3201,(R Z7773 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u71 Z768 71),Z4940,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1620,(R (R Z6353 u18 18) u82 82),Z1620,Z1620⟩,⟨Z2651,(R Z7373 u104 104),Z2651,Z2651⟩,Z3372⟩,⟨⟨(R u21 Z1098 21),(R Z5134 u56 56),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u37 Z1878 37),(R Z6610 u104 104),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2806,(R (R Z7502 u18 18) u82 82),Z2806,Z2806⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1152 21),Z5252,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R Z1957 u104 104),Z6681,(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R Z2858 u103 103),(R (R Z7526 u18 18) u82 82),(R Z2858 u103 103),(R Z2858 u103 103)⟩⟩,⟨⟨Z406,Z4184,Z406,Z406⟩,⟨Z1394,Z5478,Z1394,Z1394⟩,⟨(R u101 Z2320 101),Z6869,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3093,Z7699,Z3093,Z3093⟩⟩,⟨⟨Z671,(R Z4568 u36 36),Z671,Z671⟩,⟨Z1529,Z6024,Z1529,Z1529⟩,⟨Z2542,(R Z7014 u104 104),Z2542,Z2542⟩,⟨Z3257,(R Z7805 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u72 Z820 72),Z5000,(R u72 Z820 72),(R u72 Z820 72)⟩,⟨Z1656,(R (R Z6387 u18 18) u82 82),Z1656,Z1656⟩,⟨Z2687,(R Z7426 u104 104),Z2687,Z2687⟩,Z3515⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3818,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u72 Z1230 72),(R Z5323 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z2117,Z6764,Z2117,Z2117⟩,⟨(R u57 Z2916 57),(R (R (R Z7544 u18 18) u82 82) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z501 74),Z4304,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u91 Z1426 91),(R Z5588 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2376 u112 112),Z6930,(R Z2376 u112 112),(R Z2376 u112 112)⟩,⟨(R u121 Z3142 121),Z7736,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u74 Z702 74),Z4688,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1546,Z6245,Z1546,Z1546⟩,⟨Z2584,Z7303,Z2584,Z2584⟩,⟨(R Z3286 u56 56),Z7838,(R Z3286 u56 56),(R Z3286 u56 56)⟩⟩,⟨⟨(R u91 Z979 91),Z5062,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1752,(R Z6502 u104 104),Z1752,Z1752⟩,⟨(R u101 Z2734 101),Z7452,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3566⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3864,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5370,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2207,Z6791,Z2207,Z2207⟩,⟨(R u121 Z2945 121),(R (R Z7566 u18 18) u82 82),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4384 u36 36),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1496,(R Z5748 u56 56),Z1496,Z1496⟩,⟨(R (R Z2432 u103 103) u112 112),(R (R Z6953 u18 18) u82 82),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,⟨Z3186,Z7759,Z3186,Z3186⟩⟩,⟨⟨Z728,Z4910,Z728,Z728⟩,⟨(R u91 Z1580 91),Z6312,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2626,Z7357,Z2626,Z2626⟩,(R Z3316 u112 112)⟩,⟨⟨(R Z1038 u82 82),(R Z5092 u36 36),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨Z1815,Z6568,Z1815,Z1815⟩,⟨Z2790,Z7476,Z2790,Z2790⟩,Z3613⟩⟩,⟨⟨⟨(R u72 Z289 72),Z4076,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u27 Z1377 27),Z5420,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u44 Z2239 44),Z6837,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R u121 Z2979 121),(R Z7664 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4496,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1512,(R Z5870 u56 56),Z1512,Z1512⟩,⟨(R u48 Z2449 48),Z6996,(R u48 Z2449 48),(R u48 Z2449 48)⟩,⟨Z3205,Z7783,Z3205,Z3205⟩⟩,⟨⟨Z778,Z4954,Z778,Z778⟩,⟨Z1629,(R (R Z6358 u18 18) u82 82),Z1629,Z1629⟩,⟨(R (R Z2670 u36 36) u56 56),Z7384,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3378⟩,⟨⟨(R u21 Z1105 21),(R (R Z5153 u36 36) u56 56),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u37 Z1883 37),(R Z6614 u104 104),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2829 u56 56),(R (R Z7507 u18 18) u82 82),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3689,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1136,(R Z5187 u56 56),Z1136,Z1136⟩,⟨(R u101 Z1892 101),(R Z6620 u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2837,(R (R Z7512 u18 18) u82 82),Z2837,Z2837⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z4112,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R u91 Z1382 91),Z5443,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u37 Z2285 37),Z6847,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7678,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4516 u36 36),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1517,Z5930,Z1517,Z1517⟩,⟨(R u48 (R u44 Z2454 44) 48),(R Z7001 u104 104),(R u48 (R u44 Z2454 44) 48),(R u48 (R u44 Z2454 44) 48)⟩,⟨Z3210,Z7788,Z3210,Z3210⟩⟩,⟨⟨(R u48 Z790 48),Z4964,(R u48 Z790 48),(R u48 Z790 48)⟩,⟨Z1643,(R (R Z6368 u18 18) u82 82),Z1643,Z1643⟩,⟨Z2676,(R (R Z7400 u18 18) u82 82),Z2676,Z2676⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3787,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1194 71),Z5304,(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u37 Z1970 37),Z6716,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2892,(R (R (R Z7531 u18 18) u82 82) u104 104),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z447 65),Z4244,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u27 Z1399 27),(R Z5499 u56 56),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2339,Z6876,Z2339,Z2339⟩,⟨(R Z3102 u108 108),Z7704,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z680,(R Z4588 u36 36),Z680,Z680⟩,⟨Z1535,(R (R Z6046 u18 18) u82 82),Z1535,Z1535⟩,⟨Z2562,Z7025,Z2562,Z2562⟩,⟨Z3264,(R Z7810 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u65 Z872 65),Z5021,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6400 u18 18) u82 82),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2692,Z7438,Z2692,Z2692⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3833,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u72 Z1237 72),Z5337,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u74 Z2150 74),Z6776,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u121 Z2930 121),(R (R Z7555 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z508 74),Z4324,(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1447,Z5644,Z1447,Z1447⟩,⟨(R Z2381 u112 112),Z6940,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3155,(R Z7742 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z709 74),Z4708,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1551,(R Z6262 u104 104),Z1551,Z1551⟩,⟨(R Z2592 u82 82),(R (R Z7314 u18 18) u82 82),(R Z2592 u82 82),(R Z2592 u82 82)⟩,⟨Z3297,Z7844,Z3297,Z3297⟩⟩,⟨⟨Z995,Z5075,Z995,Z995⟩,⟨Z1763,Z6536,Z1763,Z1763⟩,⟨Z2771,Z7458,Z2771,Z2771⟩,Z3574⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3875,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5381 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2220 u108 108),(R (R Z6797 u18 18) u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z2952 57),Z7647,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z560,Z4420,Z560,Z560⟩,⟨Z1501,(R (R Z5757 u36 36) u56 56),Z1501,Z1501⟩,⟨(R u48 Z2438 48),(R (R Z6958 u18 18) u82 82),(R u48 Z2438 48),(R u48 Z2438 48)⟩,⟨Z3194,Z7765,Z3194,Z3194⟩⟩,⟨⟨(R u71 Z755 71),Z4924,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨(R u91 Z1591 91),(R Z6319 u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2641,Z7365,Z2641,Z2641⟩,Z3339⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),Z5115,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨Z1860,Z6586,Z1860,Z1860⟩,⟨Z2797,Z7481,Z2797,Z2797⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3696,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5214,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),(R Z6626 u104 104),(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2845,(R (R Z7517 u18 18) u82 82),Z2845,Z2845⟩⟩,⟨⟨(R u72 (R u71 Z384 71) 72),Z4136,(R u72 (R u71 Z384 71) 72),(R u72 (R u71 Z384 71) 72)⟩,⟨(R u91 Z1387 91),(R Z5454 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2304 101),Z6853,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7688,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,Z4536,Z647,Z647⟩,⟨Z1521,(R (R Z5974 u18 18) u82 82),Z1521,Z1521⟩,⟨(R u121 Z2519 121),Z7006,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3236,Z7792,Z3236,Z3236⟩⟩,⟨⟨(R u72 Z805 72),Z4985,(R u72 Z805 72),(R u72 Z805 72)⟩,⟨Z1647,(R (R (R Z6372 u18 18) u82 82) u104 104),Z1647,Z1647⟩,⟨Z2680,(R (R Z7405 u18 18) u82 82),Z2680,Z2680⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3799,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1203,Z5315,Z1203,Z1203⟩,⟨(R u57 Z2076 57),(R Z6723 u104 104),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2900,(R (R Z7536 u18 18) u82 82),Z2900,Z2900⟩⟩,⟨⟨(R u74 Z491 74),Z4268,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u27 Z1403 27),Z5529,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2348,Z6883,Z2348,Z2348⟩,⟨(R u57 Z3111 57),(R Z7709 u104 104),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z687,(R Z4636 u56 56),Z687,Z687⟩,⟨Z1539,Z6066,Z1539,Z1539⟩,⟨(R Z2567 u18 18),Z7031,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨(R u48 Z3270 48),(R Z7815 u104 104),(R u48 Z3270 48),(R u48 Z3270 48)⟩⟩,⟨⟨(R u27 Z954 27),Z5044,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6460,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),Z7444,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3841,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1243 72),Z5349,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u74 Z2162 74),Z6783,(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2934 121),(R (R Z7559 u18 18) u82 82),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z512,Z4352,Z512,Z512⟩,⟨(R u21 Z1461 21),Z5695,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u48 Z2392 48),Z6944,(R u48 Z2392 48),(R u48 Z2392 48)⟩,⟨Z3173,(R Z7746 u104 104),Z3173,Z3173⟩⟩,⟨⟨Z713,Z4724,Z713,Z713⟩,⟨(R u27 Z1559 27),Z6289,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2606,(R (R Z7319 u18 18) u82 82),Z2606,Z2606⟩,⟨Z3305,Z7851,Z3305,Z3305⟩⟩,⟨⟨(R Z1013 u18 18),Z5082,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R Z1788 u36 36),Z6552,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2778 u38 38),(R Z7463 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3579⟩⟩,⟨⟨⟨Z247,Z3881,Z247,Z247⟩,⟨(R (R Z1331 u10 10) u18 18),Z5406,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u44 Z2226 44),(R (R Z6802 u18 18) u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨(R u57 Z2956 57),(R Z7652 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4452,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1505,Z5793,Z1505,Z1505⟩,⟨(R u48 (R u44 Z2442 44) 48),Z6979,(R u48 (R u44 Z2442 44) 48),(R u48 (R u44 Z2442 44) 48)⟩,⟨Z3198,(R Z7770 u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u71 Z761 71),Z4935,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1606,Z6327,Z1606,Z1606⟩,⟨Z2646,Z7369,Z2646,Z2646⟩,Z3353⟩,⟨⟨(R u21 (R Z1068 u5 5) 21),(R Z5123 u56 56),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R Z1868 u108 108),(R Z6606 u104 104),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2803,Z7487,Z2803,Z2803⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3756,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1147 u82 82),Z5241,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1939 101),Z6655,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R Z2855 u103 103),(R (R Z7522 u18 18) u82 82),(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨(R u72 Z391 72),Z4172,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u91 Z1391 91),(R (R Z5469 u36 36) u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u101 Z2313 101),(R Z6858 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u44 Z3069 44),Z7695,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z668 u69 69),Z4552,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1526,(R Z5998 u104 104),Z1526,Z1526⟩,⟨(R u121 Z2532 121),(R Z7011 u104 104),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3246,Z7796,Z3246,Z3246⟩⟩,⟨⟨(R u72 Z814 72),Z4997,(R u72 Z814 72),(R u72 Z814 72)⟩,⟨Z1653,(R (R Z6384 u18 18) u82 82),Z1653,Z1653⟩,⟨Z2684,(R (R Z7409 u18 18) u82 82),Z2684,Z2684⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3814,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5319,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u121 Z2106 121),Z6728,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2910 u104 104),(R (R (R Z7541 u18 18) u82 82) u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z498 74),Z4292,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1423 91),Z5578,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2372,(R Z6924 u104 104),Z2372,Z2372⟩,⟨(R u121 Z3136 121),Z7730,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u74 Z698 74),Z4676,(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1543,Z6233,Z1543,Z1543⟩,⟨Z2578,Z7298,Z2578,Z2578⟩,⟨Z3277,Z7834,Z3277,Z3277⟩⟩,⟨⟨(R u91 Z971 91),Z5058,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),Z6473,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7449,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1249,Z5360,Z1249,Z1249⟩,⟨(R u44 Z2172 44),Z6788,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z2941 121),(R (R Z7563 u18 18) u82 82),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4368,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1483,(R Z5721 u56 56),Z1483,Z1483⟩,⟨Z2427,(R (R Z6949 u18 18) u82 82),Z2427,Z2427⟩,⟨Z3180,Z7756,Z3180,Z3180⟩⟩,⟨⟨Z717,Z4905,Z717,Z717⟩,⟨(R u27 Z1570 27),(R (R Z6296 u18 18) u82 82),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2620,(R Z7345 u104 104),Z2620,Z2620⟩,(R Z3313 u112 112)⟩,⟨⟨Z1035,Z5089,Z1035,Z1035⟩,⟨(R Z1812 u103 103),Z6563,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2784,(R Z7467 u104 104),Z2784,Z2784⟩,Z3599⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3888,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R u27 Z1367 27),(R Z5413 u56 56),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u44 Z2233 44),Z6819,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z2976 121),(R Z7661 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4468,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1509,(R Z5863 u56 56),Z1509,Z1509⟩,⟨(R u48 (R u44 Z2446 44) 48),Z6992,(R u48 (R u44 Z2446 44) 48),(R u48 (R u44 Z2446 44) 48)⟩,⟨Z3202,(R Z7774 u104 104),Z3202,Z3202⟩⟩,⟨⟨(R u71 Z770 71),(R Z4942 u36 36),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1621,(R (R Z6354 u18 18) u82 82),Z1621,Z1621⟩,⟨Z2656,(R Z7374 u104 104),Z2656,Z2656⟩,Z3373⟩,⟨⟨(R u21 Z1099 21),(R Z5144 u56 56),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u37 Z1879 37),(R Z6611 u104 104),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,(R (R Z7503 u18 18) u82 82),Z2824,Z2824⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3780,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1173 u7 7),Z5255,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u37 Z1959 37),Z6698,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2886,(R (R Z7527 u18 18) u82 82),Z2886,Z2886⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4188,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1395 27),(R Z5484 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u101 Z2322 101),Z6871,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3096,Z7700,Z3096,Z3096⟩⟩,⟨⟨Z673,(R Z4572 u36 36),Z673,Z673⟩,⟨Z1530,Z6026,Z1530,Z1530⟩,⟨Z2547,(R Z7015 u104 104),Z2547,Z2547⟩,⟨Z3258,(R Z7806 u104 104),Z3258,Z3258⟩⟩,⟨⟨(R Z826 u112 112),(R Z5013 u36 36),(R Z826 u112 112),(R Z826 u112 112)⟩,⟨Z1657,(R (R Z6390 u18 18) u82 82),Z1657,Z1657⟩,⟨Z2688,Z7428,Z2688,Z2688⟩,Z3517⟩⟩,⟨⟨⟨Z88,Z3820,Z88,Z88⟩,⟨Z1232,Z5324,Z1232,Z1232⟩,⟨(R u44 Z2119 44),(R (R Z6765 u18 18) u82 82),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z2918 57),(R (R (R Z7545 u18 18) u82 82) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 Z502 74),Z4308,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u91 Z1427 91),(R Z5594 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2377 u112 112),(R (R Z6932 u18 18) u82 82),(R Z2377 u112 112),(R Z2377 u112 112)⟩,⟨(R u121 Z3143 121),Z7737,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u74 Z703 74),Z4692,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨Z1547,Z6249,Z1547,Z1547⟩,⟨Z2588,(R (R Z7308 u18 18) u82 82),Z2588,Z2588⟩,⟨Z3291,Z7839,Z3291,Z3291⟩⟩,⟨⟨(R u91 Z980 91),Z5067,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1759,(R Z6504 u104 104),Z1759,Z1759⟩,⟨(R u101 Z2738 101),(R Z7453 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3568⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3866,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5371,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2209,Z6792,Z2209,Z2209⟩,⟨(R u57 Z2947 57),Z7633,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4404,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1497 u85 85),(R Z5749 u56 56),(R Z1497 u85 85),(R Z1497 u85 85)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R Z6954 u18 18) u82 82),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3187,Z7760,Z3187,Z3187⟩⟩,⟨⟨Z747,Z4915,Z747,Z747⟩,⟨(R u91 Z1584 91),Z6313,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2627,Z7359,Z2627,Z2627⟩,Z3317⟩,⟨⟨(R Z1039 u82 82),(R Z5098 u56 56),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R Z1817 u103 103),(R Z6569 u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2792,Z7477,Z2792,Z2792⟩,Z3614⟩⟩,⟨⟨⟨(R Z298 u69 69),Z4080,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u91 Z1378 91),Z5431,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u48 (R u44 Z2242 44) 48),(R Z6840 u104 104),(R u48 (R u44 Z2242 44) 48),(R u48 (R u44 Z2242 44) 48)⟩,⟨(R u121 Z2980 121),(R Z7665 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z618,(R Z4500 u56 56),Z618,Z618⟩,⟨Z1513,(R Z5871 u56 56),Z1513,Z1513⟩,⟨(R u48 Z2450 48),Z6997,(R u48 Z2450 48),(R u48 Z2450 48)⟩,⟨Z3206,Z7784,Z3206,Z3206⟩⟩,⟨⟨Z780,Z4957,Z780,Z780⟩,⟨Z1631,(R (R Z6361 u18 18) u82 82),Z1631,Z1631⟩,⟨(R (R Z2672 u36 36) u56 56),Z7390,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3380⟩,⟨⟨Z1109,Z5166,Z1109,Z1109⟩,⟨(R u37 Z1885 37),(R Z6616 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),(R (R Z7508 u18 18) u82 82),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3663⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29518 ok29518)
