import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s36403 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3178785) (lf 130852890460196) (lf 155655)) (node (lf 1368103) (lf 105562445316160) (lf 1368103) (lf 1368103)) (node (lf 128107132035269) (lf 846754799298174990) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 936857583540109382) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171595) (lf 3539287) (lf 9445669823322025230406) (lf 1171595)) (node (lf 16040583343) (lf 774702706307989528) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 13960110160) (lf 14295916691) (lf 14295916691)) (node (lf 2007267) (lf 8117306060842591354894) (lf 2007267) (lf 2007267))) (node (node (lf 5838725143) (lf 878307490654584856) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 9298275991627431346204) (lf 12416622761) (lf 12416622761)) (node (lf 12839366271999406669852) (lf 7674539163777948139528) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 17114816699) (lf 7305649324896429572116) (lf 17114816699) (lf 17114816699))) (node (node (lf 990895282651873428) (lf 109962438205480) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 9298023808193998979228) (lf 136352864600176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 140752589652176) (lf 666610819571810318) (lf 140752589652176) (lf 140752589652176)) (node (lf 70927023743073) (lf 8117414153830718210074) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 1204363) (lf 3326251) (lf 108864268189756) (lf 1204363)) (node (lf 57728185999369) (lf 136352865214584) (lf 57728185999369) (lf 57728185999369)) (node (lf 1486246157188972610) (lf 1062927585371848718) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13429788193594314407980) (lf 14899314782) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 14026924173) (lf 3539303) (lf 8781695123058330501190) (lf 14026924173)) (node (lf 417811) (lf 1134990677303492632) (lf 417811) (lf 417811)) (node (lf 134705007206597) (lf 1062971569863491678) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121131093) (lf 8560172033800502018062) (lf 8121131093) (lf 8121131093))) (node (node (lf 84122774184073) (lf 774704907143184412) (lf 84122774184073) (lf 84122774184073)) (node (lf 1126003273486450842) (lf 864783494948585512) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 8781388844198808289288) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 8117450179329202356244) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 122606218076303) (lf 1008900883859898412) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 1112473779482869768) (lf 17114325179) (lf 17114325179)) (node (lf 15906709669) (lf 882786900220870676) (lf 15906709669) (lf 15906709669)) (node (lf 141304359002305) (lf 9445624763136495632410) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 13221798021) (lf 3408193) (lf 8781541999571487998020) (lf 13221798021)) (node (lf 15637749897) (lf 123158389456992) (lf 15637749897) (lf 15637749897)) (node (lf 6375989319) (lf 1112492472388780058) (lf 6375989319) (lf 6375989319)) (node (lf 110621361578709332567638062) (lf 1153049057351958632) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161207443) (lf 3539315) (lf 8707908152260916215888) (lf 14161207443)) (node (lf 134702322458773) (lf 9297933718055750565916) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1152998479548645384) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1040503) (lf 9445669792535699652622) (lf 1040503) (lf 1040503))) (node (node (lf 102815008792731) (lf 107212853608476) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738221912093) (lf 900825490133614636) (lf 35738221912093) (lf 35738221912093)) (node (lf 123710025097375) (lf 8707745983091911983112) (lf 123710025097375) (lf 123710025097375)) (node (lf 139104127525053) (lf 8560226080294565445652) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362313753) (lf 1135002772938129454) (lf 4362313753) (lf 4362313753)) (node (lf 1597507) (lf 1071931485487259656) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 999883789067599898) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227907) (lf 8560289133987883630618) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13356032135) (lf 3195211) (lf 8560280149878373056580) (lf 13356032135)) (node (lf 12684992653) (lf 1135043458626453624) (lf 12684992653) (lf 12684992653)) (node (lf 1712209) (lf 999902483382517820) (lf 1712209) (lf 1712209)) (node (lf 62129856913489) (lf 6051225688587089690638) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283283) (lf 3383707) (lf 8560289170271767347292) (lf 117110136283283)) (node (lf 1564839) (lf 1008916278163537948) (lf 1564839) (lf 1564839)) (node (lf 14832853147) (lf 6051198663690790535176) (lf 14832853147) (lf 14832853147)) (node (lf 1153058410315284712) (lf 8781695092272004923406) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 4093878293) (lf 109961767116830) (lf 4093878293) (lf 4093878293)) (node (lf 139100906021021) (lf 9150593972437638709312) (lf 139100906021021) (lf 139100906021021)) (node (lf 70925010329681) (lf 127552476479496) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358756543) (lf 8707908119275567382548) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 29139809902627) (lf 1008913531397734458) (lf 29139809902627) (lf 29139809902627)) (node (lf 12027664488512300269574) (lf 135804585345118) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908841) (lf 882808890453426236) (lf 1908841) (lf 1908841)) (node (lf 3326223) (lf 8191237164420267802660) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 8781641061171104284708) (lf 548883)) (node (lf 6912598055) (lf 1135012668542779456) (lf 6912598055) (lf 6912598055)) (node (lf 1044949476249747652) (lf 882803942785318926) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1007723) (lf 1044943974597197894) (lf 1007723) (lf 1007723))) (node (node (lf 774704907278172292) (lf 3244381) (lf 129755660517446) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 810731503327019032) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8043744303020015894674) (lf 1153057308252569680) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023651) (lf 9445471634152094990350) (lf 2023651) (lf 2023651))) (node (node (lf 14429659287) (lf 1008889888743620632) (lf 14429659287) (lf 14429659287)) (node (lf 16711688377) (lf 900825489194090526) (lf 16711688377) (lf 16711688377)) (node (lf 12839492374438441811996) (lf 8559982879317617229832) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2072701) (lf 8191093040436098662420) (lf 2072701) (lf 2072701))) (node (node (lf 1302559) (lf 1035935127954047016) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 1135030259722092640) (lf 8523358271) (lf 8523358271)) (node (lf 1859747) (lf 882783601685987342) (lf 1859747) (lf 1859747)) (node (lf 70926889590881) (lf 107762474844186) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 1597587) (lf 3424565) (lf 120958896275516) (lf 1597587)) (node (lf 11342766245) (lf 116561319690324) (lf 11342766245) (lf 11342766245)) (node (lf 1695883) (lf 846775146168942612) (lf 1695883) (lf 1695883)) (node (lf 138554371817644) (lf 17181016192) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 14026907785) (lf 3244397) (lf 120960238452816) (lf 14026907785)) (node (lf 1466515) (lf 8264852999531353325596) (lf 1466515) (lf 1466515)) (node (lf 1098999269653364932) (lf 666609719791747080) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7852433461) (lf 108861181181966) (lf 7852433461) (lf 7852433461))) (node (node (lf 101165338640532) (lf 837755301926486044) (lf 101165338640532) (lf 101165338640532)) (node (lf 35738222026797) (lf 109962437984296) (lf 35738222026797) (lf 35738222026797)) (node (lf 69825364451415) (lf 7674692286165279014920) (lf 69825364451415) (lf 69825364451415)) (node (lf 139105067180253) (lf 8781532965983954173972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 855771350710796430) (lf 107213927350316) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1581121) (lf 1112492471180820488) (lf 1581121) (lf 1581121)) (node (lf 16443613381) (lf 990873291277959188) (lf 16443613381) (lf 16443613381)) (node (lf 141304224751841) (lf 8560226083593100328986) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 8191291225207982391364) (lf 2617319431)) (node (lf 1342130966160048162) (lf 1144037463741677664) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 6375989263) (lf 990890334647713818) (lf 6375989263) (lf 6375989263)) (node (lf 140203773452495) (lf 6051198666989325418510) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46730922074131) (lf 3424633) (lf 127558113624156) (lf 46730922074131)) (node (lf 9002839869819446395028) (lf 6862999529118679597084) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 6936615357632695353352) (lf 1794139) (lf 1794139)) (node (lf 2089207) (lf 129751902421006) (lf 2089207) (lf 2089207))) (node (node (lf 6862900449933387776138) (lf 1135014318951071772) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 68723570810925) (lf 7084387492795500675124) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612319) (lf 108860778528776) (lf 140202699612319) (lf 140202699612319)) (node (lf 9445872513899808129212) (lf 127553281785876) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1297089471254331416) (lf 878307492533633076) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 1630403) (lf 135800021942298) (lf 1630403) (lf 1630403)) (node (lf 131407277777123) (lf 1153006176398475290) (lf 131407277777123) (lf 131407277777123)) (node (lf 3547567) (lf 8707908122574102265882) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188972293469052934) (lf 3178833) (lf 8560289157077627813956) (lf 1188972293469052934)) (node (lf 130304812884133) (lf 1144052856904466556) (lf 130304812884133) (lf 130304812884133)) (node (lf 1513271053890756686) (lf 1112503470323793988) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084186193) (lf 7674539167076483022862) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 117108257235077) (lf 3539327) (lf 9445777921807710224476) (lf 117108257235077)) (node (lf 2023575) (lf 8265096193911231774748) (lf 2023575) (lf 2023575)) (node (lf 14698569883) (lf 7674512142180183867400) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315186360) (lf 6936669407425293664276) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 86322065875085) (lf 1008893187278503966) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115557073053) (lf 1144019866925006912) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510321745) (lf 8560280116893024223240) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099734106302) (lf 7231862351899992031258) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1315079681447600162) (lf 1116994971498381370) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 127008023109831) (lf 135805524869228) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642281) (lf 999902480765272124) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293461) (lf 8117459195324550135844) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1138821) (lf 3408169) (lf 9445795905419894161444) (lf 1138821)) (node (lf 11745419399) (lf 116561655914580) (lf 11745419399) (lf 11745419399)) (node (lf 1044949476249747592) (lf 9529876494) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040943843) (lf 13959790672) (lf 16040943843) (lf 16040943843))) (node (node (lf 1216014783430647814) (lf 3162463) (lf 8560280150977884684358) (lf 1216014783430647814)) (node (lf 1581231) (lf 7896044216647034552344) (lf 1581231) (lf 1581231)) (node (lf 51132995510293) (lf 16577708126) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056403) (lf 8117414147233648443406) (lf 2056403) (lf 2056403))) (node (node (lf 14429708439) (lf 1116999920173121560) (lf 14429708439) (lf 14429708439)) (node (lf 9150449853405299277976) (lf 900814494748737576) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 139103322218709) (lf 6936714436824497684488) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889492541) (lf 7231970434992514236436) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 4228112399) (lf 878297596391964716) (lf 4228112399) (lf 4228112399)) (node (lf 8523341871) (lf 1135043453861691504) (lf 8523341871) (lf 8523341871)) (node (lf 15906709731) (lf 990869992743075854) (lf 15906709731) (lf 15906709731)) (node (lf 70926889394241) (lf 8707745992987516633114) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 130854501072956) (lf 10000343173)) (node (lf 15637749927) (lf 117660831318102) (lf 15637749927) (lf 15637749927)) (node (lf 1794187) (lf 16577101844) (lf 1794187) (lf 1794187)) (node (lf 69826572574823) (lf 1071977666989375580) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1204243) (lf 3285391) (lf 130855843250256) (lf 1204243)) (node (lf 93091568025198314593337380) (lf 8486258964412544385052) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9003002017000365523092) (lf 891789701160681480) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114357) (lf 8707754993589701623822) (lf 16712114357) (lf 16712114357))) (node (node (lf 32437673631771) (lf 109961632899100) (lf 32437673631771) (lf 32437673631771)) (node (lf 33539064504349) (lf 7084360466799689891884) (lf 33539064504349) (lf 33539064504349)) (node (lf 105784551419033653416149022) (lf 8560136001704948105224) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141304224719069) (lf 8191246162823429537812) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 999903581552427150) (lf 1135014320024813612) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 8657575993) (lf 1112503466297262088) (lf 8657575993) (lf 8657575993)) (node (lf 1099008067021586628) (lf 1071938084570775572) (lf 1099008067021586628) (lf 1099008067021586628)) (node (lf 1157564759124410592) (lf 127553684439066) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 9445669822222513602628) (lf 4764852231)) (node (lf 1417261) (lf 1144040762276560998) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 1112518860668239898) (lf 16040730831) (lf 16040730831)) (node (lf 1076488969238724782) (lf 7674512145478718750734) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 46732801187861) (lf 3539321) (lf 127558247841886) (lf 46732801187861)) (node (lf 1515699) (lf 9297969746852769595420) (lf 1515699) (lf 1515699)) (node (lf 6241869851) (lf 78074452492296) (lf 6241869851) (lf 6241869851)) (node (lf 13872528070710259515496) (lf 8560280120191559106574) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 8043618172539877081226) (lf 774706006654812190) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115557187765) (lf 954873084245606452) (lf 106115557187765) (lf 106115557187765)) (node (lf 9371954918371161194654) (lf 8781541966586139164680) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 8560280123490093989908) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 1335331) (lf 107214464221236) (lf 1335331) (lf 1335331)) (node (lf 178126521409602) (lf 108861047365702) (lf 178126521409602) (lf 178126521409602)) (node (lf 128108608413863) (lf 936838891842437156) (lf 128108608413863) (lf 128108608413863)) (node (lf 3227913) (lf 9445795899922336022554) (lf 3227913) (lf 3227913)))) (node (node (node (lf 145138219417609) (lf 3293521) (lf 8781695121958818873412) (lf 145138219417609)) (node (lf 1433647) (lf 6862891440528599253016) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 999906881429028932) (lf 15101206735) (lf 15101206735)) (node (lf 13577380161132323209296) (lf 8559982882616152113166) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 7822122132367603810436) (lf 878287699444989976) (lf 8781713150650979549278) (lf 7822122132367603810436)) (node (lf 8120639541) (lf 1008892085954936860) (lf 8120639541) (lf 8120639541)) (node (lf 53332555817045) (lf 8559955857719852957704) (lf 53332555817045) (lf 53332555817045)) (node (lf 8523833403) (lf 8117261028144852451348) (lf 8523833403) (lf 8523833403))) (node (node (lf 121506572230797) (lf 1116999920575774750) (lf 121506572230797) (lf 121506572230797)) (node (lf 139100905971885) (lf 1008922878186094676) (lf 139100905971885) (lf 139100905971885)) (node (lf 141302345490653) (lf 8560289124092278980616) (lf 141302345490653) (lf 141302345490653)) (node (lf 2105473) (lf 8117306067439661121562) (lf 2105473) (lf 2105473))) (node (node (lf 12148056227) (lf 1144016569262653498) (lf 12148056227) (lf 12148056227)) (node (lf 8486430125394151096454) (lf 666610813599121422) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257865) (lf 936856484028481604) (lf 15638257865) (lf 15638257865)) (node (lf 3490073) (lf 114360215797796) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1138823) (lf 3162411) (lf 8117450201319434911804) (lf 1138823)) (node (lf 1384489) (lf 126457260564582) (lf 1384489) (lf 1384489)) (node (lf 876623) (lf 990890333842407438) (lf 876623) (lf 876623)) (node (lf 68727060930667) (lf 1062963870664851536) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13892837519) (lf 3342687) (lf 8707863110767084290118) (lf 13892837519)) (node (lf 105564794618024) (lf 109961364242456) (lf 105564794618024) (lf 105564794618024)) (node (lf 12544308434414017740820) (lf 15972810803) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1728691) (lf 7674728318260832927758) (lf 1728691) (lf 1728691))) (node (node (lf 1677910025) (lf 711654512359882780) (lf 1677910025) (lf 1677910025)) (node (lf 138001394393243) (lf 900818892795314216) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520916) (lf 90169080578056) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 114852675792889672658419804) (lf 8781496937186935144468) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86441664369572064459407374) (lf 864785695783780396) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953575583) (lf 135799082385416) (lf 12953575583) (lf 12953575583)) (node (lf 15906660517) (lf 1071934786035892238) (lf 15906660517) (lf 15906660517)) (node (lf 70926084087873) (lf 8117459189826991996954) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 11074117765) (lf 3440955) (lf 108864805060676) (lf 11074117765)) (node (lf 101716168319113) (lf 1144031966183538774) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436465223) (lf 1112518860265586708) (lf 5436465223) (lf 5436465223)) (node (lf 69826438324271) (lf 1071978766501003358) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 10134659219) (lf 3457393) (lf 9445723872015111913552) (lf 10134659219)) (node (lf 103916265447573) (lf 6862963500321660567580) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419007622332438) (lf 999876092217769992) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007253) (lf 8117504219226196017166) (lf 2007253) (lf 2007253))) (node (node (lf 10404368998033204142098) (lf 1008892087766876188) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 68723570860061) (lf 7084387488397454164012) (lf 68723570860061) (lf 68723570860061)) (node (lf 140202833862875) (lf 107761266884616) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224522429) (lf 9445624759837960749076) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6509813789) (lf 878307492130979886) (lf 6509813789) (lf 6509813789)) (node (lf 12953559225) (lf 999897532694511624) (lf 12953559225) (lf 12953559225)) (node (lf 1099008066618687652) (lf 882790198755754010) (lf 1099008066618687652) (lf 1099008066618687652)) (node (lf 1157563659344150720) (lf 8560280126788628873242) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 129755526299716) (lf 10134610055)) (node (lf 59927477723173) (lf 138551552344176) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893165199) (lf 1112510065246175268) (lf 13893165199) (lf 13893165199)) (node (lf 62129856946281) (lf 8559955861018387841038) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10182981059645553180693) (lf 3416479) (lf 129757942218856) (lf 10182981059645553180693)) (node (lf 2023609) (lf 9297996768450533867548) (lf 2023609) (lf 2023609)) (node (lf 104576584825608357357961242) (lf 8707502788712033533960) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 13872528070710259417144) (lf 8560289127390813863950) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 6241361947) (lf 837756401438113822) (lf 6241361947) (lf 6241361947)) (node (lf 103916399665309) (lf 954873085050912832) (lf 103916399665309) (lf 103916399665309)) (node (lf 1843297) (lf 8560226073697495678984) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 8560289130689348747284) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 11208532131) (lf 864793392365174842) (lf 11208532131) (lf 11208532131)) (node (lf 13490495621) (lf 1146999) (lf 13490495621) (lf 13490495621)) (node (lf 9076870068535266394278) (lf 1044925282899525668) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211535) (lf 7305793448880598712356) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13490135177) (lf 3359063) (lf 114362497499206) (lf 13490135177)) (node (lf 11142328850567594819598) (lf 711652311524687896) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6107619411) (lf 1112503470458011718) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 7231862345302922264590) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309060) (lf 878296495538143256) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825541145) (lf 1035913683719208988) (lf 3825541145) (lf 3825541145)) (node (lf 53332555767837) (lf 6051225685288554807304) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 8781343814799604269076) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730837) (lf 878296496611885096) (lf 121508719730837) (lf 121508719730837)) (node (lf 9298023808194401697964) (lf 123158725001312) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 123709958095056) (lf 8707908112678497615880) (lf 123709958095056) (lf 123709958095056)) (node (lf 70927023841345) (lf 9445471640749164757018) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 11342749829) (lf 963877535526600768) (lf 11342749829) (lf 11342749829)) (node (lf 128106595147973) (lf 806229005224329230) (lf 128106595147973) (lf 128106595147973)) (node (lf 16712016041) (lf 1044942875085570116) (lf 16712016041) (lf 16712016041)) (node (lf 3277083) (lf 120957285662756) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 286727) (lf 3211553) (lf 140748495257636) (lf 286727)) (node (lf 3154452519) (lf 107215269527616) (lf 3154452519) (lf 3154452519)) (node (lf 114912455598217) (lf 846775145766289422) (lf 114912455598217) (lf 114912455598217)) (node (lf 8255283307) (lf 13288702022) (lf 8255283307) (lf 8255283307))) (node (node (lf 1269899) (lf 3391835) (lf 120959567364166) (lf 1269899)) (node (lf 16040452239) (lf 9297933715856727310360) (lf 16040452239) (lf 16040452239)) (node (lf 14698602707) (lf 16577593424) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 8191093037137563779086) (lf 2007251) (lf 2007251))) (node (node (lf 10268893331) (lf 109961364463640) (lf 10268893331) (lf 10268893331)) (node (lf 12416622745) (lf 6641602572536254922782) (lf 12416622745) (lf 12416622745)) (node (lf 105181121531399715726983196) (lf 84671522357256) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846250171) (lf 7674584206371291693076) (lf 16846250171) (lf 16846250171))) (node (node (lf 990895282651873420) (lf 109964250382376) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 4362592315) (lf 139651399532656) (lf 4362592315) (lf 4362592315)) (node (lf 6913024035) (lf 693632417336082446) (lf 6913024035) (lf 6913024035)) (node (lf 70927023743041) (lf 8560136011600552755226) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1335435) (lf 3440943) (lf 8117459208518689669180) (lf 1335435)) (node (lf 10920940896786378440740) (lf 138551888470140) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1695939) (lf 1071955127135223822) (lf 1695939) (lf 1695939)) (node (lf 1639378441399517228) (lf 15570403432) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1171593) (lf 3309929) (lf 9445777909713082318918) (lf 1171593)) (node (lf 1482931) (lf 1143997876692451352) (lf 1482931) (lf 1482931)) (node (lf 121510330671253) (lf 1112518865902731368) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121131061) (lf 8707745986390446866446) (lf 8121131061) (lf 8121131061))) (node (node (lf 101715094446217) (lf 878296495806578716) (lf 101715094446217) (lf 101715094446217)) (node (lf 1126004372998078618) (lf 954873083440300072) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 69825498701911) (lf 9445471630853560107016) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224768237) (lf 8191237155624174780436) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 122608365592731) (lf 1008913530458210348) (lf 122608365592731) (lf 122608365592731)) (node (lf 12819226783) (lf 806234502379896840) (lf 12819226783) (lf 12819226783)) (node (lf 16443580613) (lf 891794099475628052) (lf 16443580613) (lf 16443580613)) (node (lf 141304358969569) (lf 114359544709146) (lf 141304358969569) (lf 141304358969569)))) (node (node (node (lf 1105927) (lf 3440961) (lf 9445624786226239815748) (lf 1105927)) (node (lf 3959808045) (lf 1117015862219309152) (lf 3959808045) (lf 3959808045)) (node (lf 7449731143) (lf 882803943590625306) (lf 7449731143) (lf 7449731143)) (node (lf 140203773485287) (lf 1071986463082397804) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 14161240211) (lf 3252619) (lf 9445795929609149972560) (lf 14161240211)) (node (lf 6936804533563976614036) (lf 900815593455075356) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1108007568553951382) (lf 5460875831733246869512) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 120955809267726) (lf 974951) (lf 974951))) (node (node (lf 120407194837147) (lf 1116978478823964700) (lf 120407194837147) (lf 120407194837147)) (node (lf 68723839311917) (lf 9298023798844391161900) (lf 68723839311917) (lf 68723839311917)) (node (lf 140202833862815) (lf 8781532959386884407304) (lf 140202833862815) (lf 140202833862815)) (node (lf 9445872513900345131228) (lf 9445669795834234535956) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6510092317) (lf 1135014320159031342) (lf 6510092317) (lf 6510092317)) (node (lf 565315) (lf 1071931486091722760) (lf 565315) (lf 565315)) (node (lf 61029808365639) (lf 1044919785341386778) (lf 61029808365639) (lf 61029808365639)) (node (lf 3318163) (lf 8707863086577828479002) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7305658333200028598407) (lf 3260747) (lf 8707854102468317904964) (lf 7305658333200028598407)) (node (lf 15906349229) (lf 1144050654123114616) (lf 15906349229) (lf 15906349229)) (node (lf 1513271053890756686) (lf 1112519962461585468) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 70926084202577) (lf 6936669404126758780942) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 99516339658901) (lf 3441023) (lf 8707863122861712195676) (lf 99516339658901)) (node (lf 1564823) (lf 109961632677916) (lf 1564823) (lf 1564823)) (node (lf 14967070931) (lf 6936642379230459625480) (lf 14967070931) (lf 14967070931)) (node (lf 9445854497302812360888) (lf 8781713106670514438158) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6241361941) (lf 109964250300446) (lf 6241361941) (lf 6241361941)) (node (lf 106115557138605) (lf 9371954901322555981888) (lf 106115557138605) (lf 106115557138605)) (node (lf 6510338129) (lf 129751499767816) (lf 6510338129) (lf 6510338129)) (node (lf 140204578824415) (lf 8781695095570539806740) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 29140078370853) (lf 1035935129162006586) (lf 29140078370853) (lf 29140078370853)) (node (lf 12027736546106338197510) (lf 127555362455656) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528037642343) (lf 891816089708183612) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391763) (lf 8707745998485074772004) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 548899) (lf 3195173) (lf 9445723847825856102436) (lf 548899)) (node (lf 15503532199) (lf 1135014321366990912) (lf 15503532199) (lf 15503532199)) (node (lf 936859236700815496) (lf 891811142040076302) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040960235) (lf 1062958373106712646) (lf 16040960235) (lf 16040960235))) (node (node (lf 1171471) (lf 3277149) (lf 130855172161606) (lf 1171471)) (node (lf 1433773) (lf 9150395792063801491480) (lf 1433773) (lf 1433773)) (node (lf 1744981) (lf 14765416540) (lf 1744981) (lf 1744981)) (node (lf 2023635) (lf 7231970431693979353102) (lf 2023635) (lf 2023635))) (node (node (lf 10671546515) (lf 1008913529116033048) (lf 10671546515) (lf 10671546515)) (node (lf 12416524441) (lf 1008916278297755678) (lf 12416524441) (lf 12416524441)) (node (lf 123709890978005) (lf 8707556831907562078216) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889607277) (lf 8707601874500905631764) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 2080595983) (lf 107213658914856) (lf 2080595983) (lf 2080595983)) (node (lf 4228341807) (lf 1144037459111051360) (lf 4228341807) (lf 4228341807)) (node (lf 15772475619) (lf 891790800940744718) (lf 15772475619) (lf 15772475619)) (node (lf 70926889590849) (lf 8117450182627737239578) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 1597603) (lf 3506485) (lf 122058407919676) (lf 1597603)) (node (lf 92919941079177) (lf 1117009268907638868) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794243) (lf 882803943187972116) (lf 1794243) (lf 1794243)) (node (lf 1957999) (lf 999920072951316572) (lf 1957999) (lf 1957999))) (node (node (lf 1712269) (lf 3260781) (lf 122059750096976) (lf 1712269)) (node (lf 1482805) (lf 9371657643955939688476) (lf 1482805) (lf 1482805)) (node (lf 990909030104334484) (lf 693631317556019208) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980582645) (lf 8117459183229922230286) (lf 16980582645) (lf 16980582645))) (node (node (lf 101165338640520) (lf 878304192388087836) (lf 101165338640520) (lf 101165338640520)) (node (lf 35738222026781) (lf 1117002670025932840) (lf 35738222026781) (lf 35738222026781)) (node (lf 69825364451359) (lf 103363220307976) (lf 69825364451359) (lf 69825364451359)) (node (lf 139105067180221) (lf 9445615752638705991700) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999886538786652302) (lf 1116987274916986924) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4362592317) (lf 882803942382665736) (lf 4362592317) (lf 4362592317)) (node (lf 16443613349) (lf 999880490532716564) (lf 16443613349) (lf 16443613349)) (node (lf 141304224751809) (lf 9445669799132769419290) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 8560226106682844512324) (lf 4764803079)) (node (lf 1342130966965370924) (lf 126456924340326) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 7449731087) (lf 1112510064575086618) (lf 7449731087) (lf 7449731087)) (node (lf 140203773255855) (lf 6936642382528994508814) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 29139004497941) (lf 3449251) (lf 129757136912476) (lf 29139004497941)) (node (lf 9002857884217955877012) (lf 7084360458003596869660) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6376104027) (lf 7231763262812585050120) (lf 6376104027) (lf 6376104027)) (node (lf 2023655) (lf 130851414065166) (lf 2023655) (lf 2023655))) (node (node (lf 8043492070650799079562) (lf 1144000076588236828) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570810909) (lf 837768494254080052) (lf 68723570810909) (lf 68723570810909)) (node (lf 140202699579551) (lf 8117459179931387346952) (lf 140202699579551) (lf 140202699579551)) (node (lf 9335178535360133824700) (lf 129752305074196) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1297089473536049180) (lf 109964250480692) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 1728707) (lf 135802303643708) (lf 1728707) (lf 1728707)) (node (lf 128108608643271) (lf 846766899294863396) (lf 128108608643271) (lf 128108608643271)) (node (lf 3383707) (lf 8781695098869074690074) (lf 3383707) (lf 3383707)))) (node (node (node (lf 145137145552902) (lf 3211601) (lf 8707863109667572662340) (lf 145137145552902)) (node (lf 130303739076749) (lf 6198808653873847435288) (lf 130303739076749) (lf 130303739076749)) (node (lf 184725470445649) (lf 13154803780) (lf 184725470445649) (lf 184725470445649)) (node (lf 70926084153425) (lf 84671925010446) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 117110136316053) (lf 3309953) (lf 8781713149551467921500) (lf 117110136316053)) (node (lf 9076653869361316282518) (lf 8265105201110486532124) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16846119067) (lf 81372987424776) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 7231817312605183361044) (lf 2056315) (lf 2056315))) (node (node (lf 103914386186389) (lf 1008913529518686238) (lf 103914386186389) (lf 103914386186389)) (node (lf 139101174472877) (lf 9298276011418640646208) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838173) (lf 8707854069482969071624) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 7305649328194964455450) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11342749859) (lf 1116999922454822970) (lf 11342749859) (lf 11342749859)) (node (lf 127008023044231) (lf 130851279847475) (lf 127008023044231) (lf 127008023044231)) (node (lf 1621361844068098150) (lf 1044938477039059004) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3326229) (lf 8191246171619522560036) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 9445804912619148918820) (lf 1204357)) (node (lf 15503581351) (lf 117661167542358) (lf 15503581351) (lf 15503581351)) (node (lf 1044949476249731208) (lf 12013649934) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16846282987) (lf 990906276626792528) (lf 16846282987) (lf 16846282987))) (node (node (lf 1216014783430770703) (lf 3211615) (lf 8707854103567829532742) (lf 1216014783430770703)) (node (lf 1417385) (lf 7822284261949826400280) (lf 1417385) (lf 1417385)) (node (lf 64327672045589) (lf 16577790056) (lf 64327672045589) (lf 64327672045589)) (node (lf 2056371) (lf 8560136005003482988558) (lf 2056371) (lf 2056371))) (node (node (lf 14429642887) (lf 1134990678310223896) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 774711502401011752) (lf 1531963) (lf 1531963)) (node (lf 123709890928797) (lf 7231862342004387381256) (lf 123709890928797) (lf 123709890928797)) (node (lf 70926889361469) (lf 103364025614356) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 6375596047) (lf 878300894926897196) (lf 6375596047) (lf 6375596047)) (node (lf 8523341855) (lf 1144050653250650224) (lf 8523341855) (lf 8523341855)) (node (lf 15638225093) (lf 999877191997833230) (lf 15638225093) (lf 15638225093)) (node (lf 70926621089889) (lf 8781532969282489057306) (lf 70926621089889) (lf 70926621089889)))) (node (node (node (lf 11074084997) (lf 3522871) (lf 140750105870396) (lf 11074084997)) (node (lf 12416524453) (lf 1117010368419266646) (lf 12416524453) (lf 12416524453)) (node (lf 1925259) (lf 990890334245060628) (lf 1925259) (lf 1925259)) (node (lf 62129856897071) (lf 1153042460282191964) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1812111379) (lf 3309935) (lf 140751448047696) (lf 1812111379)) (node (lf 93091568025198314593337364) (lf 756690506821730332) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098999269653250196) (lf 936825697434468360) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2072821) (lf 8781541969884674048014) (lf 2072821) (lf 2072821))) (node (node (lf 50031738740763) (lf 109964250284060) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860085) (lf 900818893063749676) (lf 68723570860085) (lf 68723570860085)) (node (lf 105785658228184424664121374) (lf 8781496930589865377800) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719037) (lf 8560181044298291658772) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 8191210140077751713934) (lf 1144008872681259052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806492703664705601592) (lf 12013600776) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1099008067021586596) (lf 1153002877863591956) (lf 1099008067021586596) (lf 1099008067021586596)) (node (lf 1157564759124410560) (lf 129752707727386) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 120959433146436) (lf 10134560903)) (node (lf 4094009381) (lf 136348770959472) (lf 4094009381) (lf 4094009381)) (node (lf 14027448463) (lf 1071955127940530202) (lf 14027448463) (lf 14027448463)) (node (lf 1144045712696787118) (lf 81373390077966) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 10182836931263069331474) (lf 3187075) (lf 129757271130206) (lf 10182836931263069331474)) (node (lf 1564857) (lf 7084387479601361141788) (lf 1564857) (lf 1564857)) (node (lf 6376087579) (lf 8117206978352254140424) (lf 6376087579) (lf 6376087579)) (node (lf 113643749955258445950943288) (lf 8707854072781503954958) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 878296495940796446) (lf 1286173) (lf 1286173)) (node (lf 106115557187741) (lf 1035937877538422836) (lf 106115557187741) (lf 106115557187741)) (node (lf 9371954918371161129118) (lf 9445624753240890982408) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 69826438225983) (lf 8707854076080038838292) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 303139) (lf 1116999922052169780) (lf 303139) (lf 303139)) (node (lf 178126521409602) (lf 114361222922320) (lf 178126521409602) (lf 178126521409602)) (node (lf 131407143526599) (lf 11007000612) (lf 131407143526599) (lf 131407143526599)) (node (lf 3260681) (lf 7231970443788607258660) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10268778631) (lf 3342673) (lf 8781713136357328388164) (lf 10268778631)) (node (lf 3154436111) (lf 7084252369413516525592) (lf 3154436111) (lf 3154436111)) (node (lf 15101206729) (lf 1112516664463523908) (lf 15101206729) (lf 15101206729)) (node (lf 13577380161132188991568) (lf 8707556835206096961550) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 7822230220957885309074) (lf 711652313336627224) (lf 8781713156148537688168) (lf 7822230220957885309074)) (node (lf 4362543145) (lf 9150593952646429409308) (lf 4362543145) (lf 4362543145)) (node (lf 68725718605909) (lf 8707529810309797806088) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255135803) (lf 8191048004439824875540) (lf 8255135803) (lf 8255135803))) (node (node (lf 121508719730843) (lf 1134993976845107230) (lf 121508719730843) (lf 121508719730843)) (node (lf 139100905971869) (lf 116561655234644) (lf 139100905971869) (lf 139100905971869)) (node (lf 141302345490641) (lf 8707863076682223829000) (lf 141302345490641) (lf 141302345490641)) (node (lf 70927023841401) (lf 8191093043734633545754) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 99517413531813) (lf 1144021520219095098) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466154191170060422) (lf 806225706689396750) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257833) (lf 13154484292) (lf 15638257833) (lf 15638257833)) (node (lf 3162395) (lf 8117504231320823922724) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204359) (lf 3195179) (lf 8560172059089269456956) (lf 1204359)) (node (lf 22542605918217) (lf 13422911600) (lf 22542605918217) (lf 22542605918217)) (node (lf 745539) (lf 1112510063769780238) (lf 745539) (lf 745539)) (node (lf 68727060930605) (lf 1071971069919608912) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7600842271574514024582) (lf 3514795) (lf 8781650087062056714310) (lf 7600842271574514024582)) (node (lf 434227) (lf 1008889886931681304) (lf 434227) (lf 434227)) (node (lf 121510330785989) (lf 17181892736) (lf 121510330785989) (lf 121510330785989)) (node (lf 9224480056518695862450) (lf 107761669537806) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677893641) (lf 878288799225069596) (lf 1677893641) (lf 1677893641)) (node (lf 855787295844221082) (lf 810740299420041256) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1008927827197329564) (lf 8117306057544056471560) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 114852675792889672658419772) (lf 7305793440084505690132) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 87421577519247) (lf 878307491996762156) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114341567) (lf 806222407751811080) (lf 17114341567) (lf 17114341567)) (node (lf 15235326117) (lf 1152999579328708622) (lf 15235326117) (lf 15235326117)) (node (lf 116061638510497148122693696) (lf 8191246166121964421146) (lf 116061638510497148122693696) (lf 116061638510497148122693696)))) (node (node (node (lf 13221601413) (lf 3178813) (lf 8117459212916736180292) (lf 13221601413)) (node (lf 128104447385737) (lf 1035951072684589152) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 1112519959777230868) (lf 6376005711) (lf 6376005711)) (node (lf 69826438291503) (lf 1153043559793819742) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10403094675) (lf 3482023) (lf 8560289163674697580624) (lf 10403094675)) (node (lf 101716973625493) (lf 7084324429206577840156) (lf 101716973625493) (lf 101716973625493)) (node (lf 122609976631495) (lf 1044912088491556872) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007221) (lf 8191291195521168441358) (lf 2007221) (lf 2007221))) (node (node (lf 10404369013426501156891) (lf 1008892084880957468) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738221977645) (lf 900822191598682156) (lf 35738221977645) (lf 35738221977645)) (node (lf 140202833862871) (lf 8117450172732132589576) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 114359142055956) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362330137) (lf 109964250431534) (lf 4362330137) (lf 4362330137)) (node (lf 17248559293) (lf 1112516660436992008) (lf 17248559293) (lf 17248559293)) (node (lf 1099008067021340836) (lf 936833394284298266) (lf 1099008067021340836) (lf 1099008067021340836)) (node (lf 3162371) (lf 8707854079378573721626) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 130855037943876) (lf 11208351879)) (node (lf 12684992677) (lf 139647305891952) (lf 12684992677) (lf 12684992677)) (node (lf 16040845519) (lf 12617932860) (lf 16040845519) (lf 16040845519)) (node (lf 70926084202605) (lf 8707529813608332689422) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190675) (lf 3441021) (lf 130857453863016) (lf 99516071190675)) (node (lf 1564851) (lf 7822284264148849655836) (lf 1564851) (lf 1564851)) (node (lf 14967087323) (lf 8781289765007005958152) (lf 14967087323) (lf 14967087323)) (node (lf 141303956283625) (lf 8707863079980758712334) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537051025429) (lf 878304192522305566) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100906021045) (lf 1008916280579457088) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690051153) (lf 9445669789237164769288) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 8707863083279293595668) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 15235063971) (lf 878307492936286266) (lf 15235063971) (lf 15235063971)) (node (lf 954873085387358340) (lf 2023564) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076843046387410583718) (lf 1062939681409040420) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3244303) (lf 7674728330355460833316) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13490266249) (lf 3408215) (lf 8191291226307494019142) (lf 13490266249)) (node (lf 11745419407) (lf 756688307798474776) (lf 11745419407) (lf 11745419407)) (node (lf 5839151123) (lf 1112510067527876678) (lf 5839151123) (lf 5839151123)) (node (lf 111830139851395718072385586) (lf 7305649321597894688782) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1237015) (lf 878300893584719896) (lf 1237015) (lf 1237015)) (node (lf 8120639529) (lf 9150620974244193681436) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 6936669400828223897608) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 9445426601454356086804) (lf 16980598971) (lf 16980598971))) (node (node (lf 121508719730829) (lf 837761898996252712) (lf 121508719730829) (lf 121508719730829)) (node (lf 9298023808194401697948) (lf 1117015866312949856) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 140752589668572) (lf 8781695088973470040072) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023808625) (lf 7231970438291049119770) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 12148121765) (lf 1008911878976176192) (lf 12148121765) (lf 12148121765)) (node (lf 110514274869385) (lf 1112473779885522958) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638012073) (lf 1062957273595084868) (lf 15638012073) (lf 15638012073)) (node (lf 3293467) (lf 122056797306916) (lf 3293467) (lf 3293467)))))) (node (node (node (node (node (lf 548871) (lf 3277089) (lf 8191345250811324891172) (lf 548871)) (node (lf 6912548903) (lf 1116998270033264704) (lf 6912548903) (lf 6912548903)) (node (lf 128106595131529) (lf 846754803257671694) (lf 128106595131529) (lf 128106595131529)) (node (lf 893035) (lf 990900779068653638) (lf 893035) (lf 893035))) (node (node (lf 10537246853) (lf 3178845) (lf 122059079008326) (lf 10537246853)) (node (lf 131403384938639) (lf 6862999526919656341528) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134419) (lf 1112516665268830288) (lf 14430134419) (lf 14430134419)) (node (lf 2007219) (lf 8707601871202370748430) (lf 2007219) (lf 2007219))) (node (node (lf 10671562903) (lf 109964250251288) (lf 10671562903) (lf 10671562903)) (node (lf 16711622837) (lf 6862963501421172195358) (lf 16711622837) (lf 16711622837)) (node (lf 12839492374438441861148) (lf 8117261021547782684680) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 16846119099) (lf 90169885884436) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414155484147122316) (lf 954870334661230632) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 9150621006130030886998) (lf 4362592303) (lf 4362592303)) (node (lf 1892579) (lf 738668413609869326) (lf 1892579) (lf 1892579)) (node (lf 70927023611969) (lf 8781496940485470027802) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1597579) (lf 3375413) (lf 8781541995173441486908) (lf 1597579)) (node (lf 10920940896786378440712) (lf 139651400097918) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1794255) (lf 806229005626982420) (lf 1794255) (lf 1794255)) (node (lf 16980484331) (lf 15838838892) (lf 16980484331) (lf 16980484331))) (node (node (lf 1712271) (lf 3178861) (lf 8781713137456840015942) (lf 1712271)) (node (lf 1532083) (lf 6862900449926877265948) (lf 1532083) (lf 1532083)) (node (lf 134705007206549) (lf 1112519965414375528) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389566549) (lf 8781532962685419290638) (lf 8389566549) (lf 8389566549))) (node (node (lf 828746454143238280) (lf 878297595318222876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548349) (lf 1008916278968844328) (lf 1548349) (lf 1548349)) (node (lf 53332690001951) (lf 7231970428395444469768) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224768221) (lf 8560172037099036901396) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 122606218043535) (lf 1035935128222482476) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 1112479277041090568) (lf 17114325167) (lf 17114325167)) (node (lf 16443580581) (lf 936830095749414932) (lf 16443580581) (lf 16443580581)) (node (lf 141304358969537) (lf 8117504225823265783834) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1006706695) (lf 3522881) (lf 114362363281476) (lf 1006706695)) (node (lf 7181131821) (lf 1117015865977405536) (lf 7181131821) (lf 7181131821)) (node (lf 5302181903) (lf 1112503467505221658) (lf 5302181903) (lf 5302181903)) (node (lf 131407411994799) (lf 1153051256375214188) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 7748434236364146507923) (lf 3375481) (lf 9445804936808404729936) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 8264925057125391384604) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108003719927611542) (lf 5682236760618164142088) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974935) (lf 122055320911886) (lf 974935) (lf 974935))) (node (node (lf 102815008776339) (lf 1116999920441557020) (lf 102815008776339) (lf 102815008776339)) (node (lf 68723839311901) (lf 954873083708735532) (lf 68723839311901) (lf 68723839311901)) (node (lf 140202699612375) (lf 9445615746041636225032) (lf 140202699612375) (lf 140202699612375)) (node (lf 9445872513900345131196) (lf 120956211920916) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 6510092313) (lf 1144021519413788718) (lf 6510092313) (lf 6510092313)) (node (lf 581699) (lf 98416223944724) (lf 581699) (lf 581699)) (node (lf 61029808136231) (lf 1062934183850901530) (lf 61029808136231) (lf 61029808136231)) (node (lf 3326211) (lf 8781650062872800903194) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3293515) (lf 8781641078763290329156) (lf 1122313)) (node (lf 15906218125) (lf 1144050657881211000) (lf 15906218125) (lf 15906218125)) (node (lf 184724396580942) (lf 1112497972765573188) (lf 184724396580942) (lf 184724396580942)) (node (lf 70926084186217) (lf 7231817309306648477710) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 117108525703317) (lf 3473791) (lf 9445732885811436437596) (lf 117108525703317)) (node (lf 2023615) (lf 1117002669220626460) (lf 2023615) (lf 2023615)) (node (lf 16846151899) (lf 7231790284410349322248) (lf 16846151899) (lf 16846151899)) (node (lf 1153058410315284664) (lf 9445795893325266255886) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241624093) (lf 954870333990141982) (lf 6241624093) (lf 6241624093)) (node (lf 106115557138589) (lf 1116998268758130752) (lf 106115557138589) (lf 106115557138589)) (node (lf 8657838175) (lf 130851011411976) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 8781713109969049321492) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1315075283132653602) (lf 102263910432826) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 127008023060679) (lf 127552745037928) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243881) (lf 12617613372) (lf 62129454243881) (lf 62129454243881)) (node (lf 3195157) (lf 8781532974780047196196) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1161964990027153414) (lf 3309861) (lf 8707863092075386617892) (lf 1161964990027153414)) (node (lf 11745419427) (lf 1144019867797536832) (lf 11745419427) (lf 11745419427)) (node (lf 8560226109437932765320) (lf 1112497969141694478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15906726115) (lf 1071965572361470022) (lf 15906726115) (lf 15906726115))) (node (node (lf 1215997190170861574) (lf 3293533) (lf 140750776959046) (lf 1215997190170861574)) (node (lf 12953444521) (lf 7084387477402337886232) (lf 12953444521) (lf 12953444521)) (node (lf 51132995625029) (lf 16577691740) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 7305757407988951777294) (lf 2023603) (lf 2023603))) (node (node (lf 14429642899) (lf 83572212760600) (lf 14429642899) (lf 14429642899)) (node (lf 16711622825) (lf 109961766895646) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 8781343808202534502408) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732019293) (lf 8781388850795878055956) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 6375596059) (lf 1116999921246863400) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 9372063005305799114848) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 936826797214531598) (lf 15504007331) (lf 15504007331)) (node (lf 70926889525345) (lf 8191237158922709663770) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 7158066364012550996100) (lf 3359031) (lf 127555966140476) (lf 7158066364012550996100)) (node (lf 128104447402149) (lf 1135023667417153620) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925315) (lf 1112503467102568468) (lf 1925315) (lf 1925315)) (node (lf 69826572574827) (lf 1044956069225103452) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1712265) (lf 3309933) (lf 127557308317776) (lf 1712265)) (node (lf 33538661720085) (lf 900812294920142876) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269653364884) (lf 846753704886894600) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2040053) (lf 8191246159524894654478) (lf 2040053) (lf 2040053))) (node (node (lf 101165338624136) (lf 864776899690758172) (lf 101165338624136) (lf 101165338624136)) (node (lf 68723839311931) (lf 1134999473396514856) (lf 68723839311931) (lf 68723839311931)) (node (lf 69825364418591) (lf 8117414143935113560072) (lf 69825364418591) (lf 69825364418591)) (node (lf 139105067049149) (lf 108861583835156) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999903581552459926) (lf 1116999921515298860) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575929) (lf 891811141637423112) (lf 4362575929) (lf 4362575929)) (node (lf 15906414757) (lf 1044916486806503444) (lf 15906414757) (lf 15906414757)) (node (lf 141304224555201) (lf 120956614574106) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1543626759) (lf 3227973) (lf 8707800059272789360708) (lf 1543626759)) (node (lf 1342130966965354530) (lf 1117019164512288870) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14027448519) (lf 999897533902471194) (lf 14027448519) (lf 14027448519)) (node (lf 1144045712696983758) (lf 7231790287708884205582) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46731190542357) (lf 3473785) (lf 130856648556636) (lf 46731190542357)) (node (lf 516135) (lf 900818891990007836) (lf 516135) (lf 516135)) (node (lf 6241869907) (lf 7305550239107557474312) (lf 6241869907) (lf 6241869907)) (node (lf 2023639) (lf 140747018862606) (lf 2023639) (lf 2023639))) (node (node (lf 8043618172539944263818) (lf 1144021518205829148) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570745373) (lf 9297996781644673400884) (lf 68723570745373) (lf 68723570745373)) (node (lf 9371954918371161194702) (lf 8191246156226359771144) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 9445872510601273245884) (lf 130851816718356) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1297089473536049176) (lf 954870335466537012) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1859779) (lf 135802840514628) (lf 1859779) (lf 1859779)) (node (lf 131407277777095) (lf 882795696313892900) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178761) (lf 9445777885523826507802) (lf 3178761) (lf 3178761)))) (node (node (node (lf 145138219294726) (lf 3244369) (lf 8781650085962545086532) (lf 145138219294726)) (node (lf 130304812884109) (lf 6346382606463792283672) (lf 130304812884109) (lf 130304812884109)) (node (lf 123709085573321) (lf 16577495108) (lf 123709085573321) (lf 123709085573321)) (node (lf 13577380161132323242088) (lf 8117261024846317568014) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 117110136348821) (lf 702645114081869848) (lf 9445795936206219739228) (lf 117110136348821)) (node (lf 4362543157) (lf 9371909845535072895004) (lf 4362543157) (lf 4362543157)) (node (lf 9224371956933029675162) (lf 8117233999950018412552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 7674539170375017906196) (lf 8523849851) (lf 8523849851))) (node (node (lf 121506572230805) (lf 86870747643934) (lf 121506572230805) (lf 121506572230805)) (node (lf 139101174472861) (lf 9372062987713613070400) (lf 139101174472861) (lf 139101174472861)) (node (lf 8657838161) (lf 8781641045777941495816) (lf 8657838161) (lf 8657838161)) (node (lf 9445881518900173848766) (lf 7674584209669826576410) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 99517413499043) (lf 1135009370007896122) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486466157489772093634) (lf 130851279921262) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1621357445551800360) (lf 1071960074803331132) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3375385) (lf 8707755005684329529380) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 7305793462074738245692) (lf 1335429)) (node (lf 15503515783) (lf 123158725681248) (lf 15503515783) (lf 15503515783)) (node (lf 647235) (lf 9530433550) (lf 647235) (lf 647235)) (node (lf 1126030764565946594) (lf 999913475881549904) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 9961593105864873598982) (lf 3277151) (lf 9445723866517553774662) (lf 9961593105864873598982)) (node (lf 1581229) (lf 8265006119719660945432) (lf 1581229) (lf 1581229)) (node (lf 12544308438262509879364) (lf 15839158380) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1859795) (lf 8781496933888400261134) (lf 1859795) (lf 1859795))) (node (node (lf 7895918115861830975622) (lf 1134990677303123992) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124059) (lf 8264925063722461151272) (lf 4094124059) (lf 4094124059)) (node (lf 139103322218653) (lf 7305649318299359805448) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727329366109) (lf 8117414150532183326740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6375858207) (lf 837764098019508268) (lf 6375858207) (lf 6375858207)) (node (lf 12953575611) (lf 1144052852273938544) (lf 12953575611) (lf 12953575611)) (node (lf 15638225061) (lf 1044913188271620110) (lf 15638225061) (lf 15638225061)) (node (lf 70926621089857) (lf 9445615755937240875034) (lf 70926621089857) (lf 70926621089857)))) (node (node (node (lf 13221568645) (lf 3359035) (lf 8560280145480326545468) (lf 13221568645)) (node (lf 11342749833) (lf 1135024763170685014) (lf 11342749833) (lf 11342749833)) (node (lf 1053962173398139018) (lf 999897533499818004) (lf 1053962173398139018) (lf 1053962173398139018)) (node (lf 69826572574767) (lf 1044957168736731230) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1812127763) (lf 3375473) (lf 8191345275000580702288) (lf 1812127763)) (node (lf 93091568007182266614972436) (lf 9150341751067296202780) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 9396355080) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 9445624756539425865742) (lf 16980549845) (lf 16980549845))) (node (node (lf 50031738707987) (lf 954870333855924252) (lf 50031738707987) (lf 50031738707987)) (node (lf 33539064438813) (lf 810742498443296812) (lf 33539064438813) (lf 33539064438813)) (node (lf 105785658228184424395685918) (lf 7305793433487435923464) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 141304224653533) (lf 8707754996888236507156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 2080612377) (lf 1144021519279570988) (lf 2080612377) (lf 2080612377)) (node (lf 12953575613) (lf 16577003528) (lf 12953575613) (lf 12953575613)) (node (lf 1062977070576468132) (lf 738675010679635994) (lf 1062977070576468132) (lf 1062977070576468132)) (node (lf 1157564759124213952) (lf 130852219371546) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 122058944790596) (lf 11208302727)) (node (lf 7315234853) (lf 136352529055856) (lf 7315234853) (lf 7315234853)) (node (lf 14966972615) (lf 1112497970618089508) (lf 14966972615) (lf 14966972615)) (node (lf 1144045712428351662) (lf 8117234003248553295886) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 10182981046451145187346) (lf 3219847) (lf 130856782774366) (lf 10182981046451145187346)) (node (lf 1515687) (lf 900822190524940316) (lf 1515687) (lf 1515687)) (node (lf 6107586587) (lf 8190993954647226564616) (lf 6107586587) (lf 6107586587)) (node (lf 13872528070710259515448) (lf 8781641049076476379150) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1946378261) (lf 783713205909569566) (lf 1946378261) (lf 1946378261)) (node (lf 139101174472891) (lf 1035926877858742324) (lf 139101174472891) (lf 139101174472891)) (node (lf 9371954918370892693662) (lf 114358336749576) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 8781641052375011262484) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 319523) (lf 1135014320561684532) (lf 319523) (lf 319523)) (node (lf 21743837250) (lf 1146931) (lf 21743837250) (lf 21743837250)) (node (lf 131407143297191) (lf 990882087370981412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326217) (lf 103365099356196) (lf 3326217) (lf 3326217)))) (node (node (node (lf 110511187370119) (lf 3391829) (lf 9445795923012080205892) (lf 110511187370119)) (node (lf 7449600047) (lf 8264843990133075312664) (lf 7449600047) (lf 7449600047)) (node (lf 123159329751240) (lf 1112519962998456388) (lf 123159329751240) (lf 123159329751240)) (node (lf 1007733) (lf 8781343811501069385742) (lf 1007733) (lf 1007733))) (node (node (lf 7822230218758660702340) (lf 878294296514854936) (lf 9445804952201567518828) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 9298167905236374257692) (lf 4362543129) (lf 4362543129)) (node (lf 68725718605853) (lf 8781316786604770230280) (lf 68725718605853) (lf 68725718605853)) (node (lf 17114833147) (lf 8559982885914686996500) (lf 17114833147) (lf 17114833147))) (node (node (lf 103914386137229) (lf 1135014319085289502) (lf 103914386137229) (lf 103914386137229)) (node (lf 139100905906333) (lf 1117009269243183188) (lf 139100905906333) (lf 139100905906333)) (node (lf 141302345474257) (lf 8781650052977196253192) (lf 141302345474257) (lf 141302345474257)) (node (lf 70927023841393) (lf 8707601877799440515098) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 11611218085) (lf 109964250579008) (lf 11611218085) (lf 11611218085)) (node (lf 8486466157489704943750) (lf 666610818162524174) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136904835915977) (lf 990899679557025860) (lf 136904835915977) (lf 136904835915977)) (node (lf 3195163) (lf 8191291207615796346916) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335431) (lf 3244331) (lf 8781532987974186729532) (lf 1335431)) (node (lf 31338833158153) (lf 13423370352) (lf 31338833158153) (lf 31338833158153)) (node (lf 876611) (lf 999897533097164814) (lf 876611) (lf 876611)) (node (lf 1639378441600868458) (lf 1153035863212425296) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9597722761) (lf 3408231) (lf 9445732873716808532038) (lf 9597722761)) (node (lf 483379) (lf 1035911484695953432) (lf 483379) (lf 483379)) (node (lf 121510330785941) (lf 999920075568562268) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007157) (lf 8117450176030667472910) (lf 2007157) (lf 2007157))) (node (node (lf 3825410057) (lf 756690508633669660) (lf 3825410057) (lf 3825410057)) (node (lf 1126004373065261234) (lf 837761897184313384) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1135030266232520860) (lf 8191093033839028895752) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 114852675792889672658288700) (lf 7674728321559367811092) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218076311) (lf 109964250415148) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325103) (lf 806225706286743560) (lf 12819325103) (lf 12819325103)) (node (lf 16443613417) (lf 693635715870965780) (lf 16443613417) (lf 16443613417)) (node (lf 141304359002361) (lf 8560181047596826542106) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 11074183301) (lf 3350935) (lf 8191246189211708604484) (lf 11074183301)) (node (lf 12416524425) (lf 123154631360608) (lf 12416524425) (lf 12416524425)) (node (lf 7449747535) (lf 1112479278249050138) (lf 7449747535) (lf 7449747535)) (node (lf 110621361578709332567834702) (lf 1062977064804384872) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 14161191059) (lf 3391859) (lf 8781650092559614853200) (lf 14161191059)) (node (lf 103915996881045) (lf 900814493943431196) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 1062926487001071624) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443416757) (lf 8560226076996030562318) (lf 16443416757) (lf 16443416757))) (node (node (lf 10404369013426366930962) (lf 1008913529384468508) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 35738221977629) (lf 837764096207568940) (lf 35738221977629) (lf 35738221977629)) (node (lf 123710025162911) (lf 8191237149027105013768) (lf 123710025162911) (lf 123710025162911)) (node (lf 139104664527037) (lf 8117504222524730900500) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6509813785) (lf 107214061568046) (lf 6509813785) (lf 6509813785)) (node (lf 17248559289) (lf 1062947927477813256) (lf 17248559289) (lf 17248559289)) (node (lf 1892455) (lf 10335911962) (lf 1892455) (lf 1892455)) (node (lf 3195139) (lf 8781641055673546145818) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 140750642741316) (lf 13355835527)) (node (lf 11611185293) (lf 139651063988336) (lf 11611185293) (lf 11611185293)) (node (lf 14966972559) (lf 16577429564) (lf 14966972559) (lf 14966972559)) (node (lf 62129856946257) (lf 8781316789903305113614) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235091) (lf 3539325) (lf 130857722298476) (lf 117108257235091)) (node (lf 1466535) (lf 8265006121918684200988) (lf 1466535) (lf 1466535)) (node (lf 14832853203) (lf 9445372551661757775880) (lf 14832853203) (lf 14832853203)) (node (lf 136905641238713) (lf 8781650056275731136526) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 51129237069845) (lf 864777999202385950) (lf 51129237069845) (lf 51129237069845)) (node (lf 103916399599773) (lf 109964048597056) (lf 103916399599773) (lf 103916399599773)) (node (lf 70925010329693) (lf 120955406614536) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358887647) (lf 8781650059574266019860) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1017911383462019235) (lf 109964250529850) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1630279) (lf 135804451127388) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266164902) (lf 1071946880663797796) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260687) (lf 107763145932836) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7379454317793297612932) (lf 3424599) (lf 8560226107782356140102) (lf 7379454317793297612932)) (node (lf 16040452263) (lf 6641602569237720039448) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1112511167039520838) (lf 14430150867) (lf 14430150867)) (node (lf 2023669) (lf 7674584203072756809742) (lf 2023669) (lf 2023669))) (node (node (lf 2080579607) (lf 878304192119652376) (lf 2080579607) (lf 2080579607)) (node (lf 8120639513) (lf 1116978477548830748) (lf 8120639513) (lf 8120639513)) (node (lf 68725718556701) (lf 7231817306008113594376) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 6936714443421567451156) (lf 17114816747) (lf 17114816747))) (node (node (lf 846763051944411276) (lf 878304193193394216) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9298023808194401632412) (lf 126457259884646) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1153045214564942032) (lf 8781713103371979554824) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023808609) (lf 7305757414586021543962) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12148056197) (lf 1008913531800387648) (lf 12148056197) (lf 12148056197)) (node (lf 128107132035271) (lf 806234502782550030) (lf 128107132035271) (lf 128107132035271)) (node (lf 1117020816129196200) (lf 1071964472849842244) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3326235) (lf 127554355527716) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 286739) (lf 3326241) (lf 8707854084876131860516) (lf 286739)) (node (lf 6912532515) (lf 1116999922857476160) (lf 6912532515) (lf 6912532515)) (node (lf 128107132035209) (lf 1112492471583473678) (lf 128107132035209) (lf 128107132035209)) (node (lf 909419) (lf 999907978323411014) (lf 909419) (lf 909419))) (node (node (lf 11611119757) (lf 3195229) (lf 127556637229126) (lf 11611119757)) (node (lf 131404458745999) (lf 7084360455804573614104) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569875) (lf 1153035865829670992) (lf 14698569875) (lf 14698569875)) (node (lf 2056439) (lf 8781388847497343172622) (lf 2056439) (lf 2056439))) (node (node (lf 10268893319) (lf 954870333587488792) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 900822190659158046) (lf 12953526425) (lf 12953526425)) (node (lf 12839492372788973043740) (lf 8191047997842755108872) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 9372081034554964132026) (lf 8117306064141126238228) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 990895282651824268) (lf 963877533915988008) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 4362592287) (lf 1117015860944175200) (lf 4362592287) (lf 4362592287)) (node (lf 1925347) (lf 846754804666957838) (lf 1925347) (lf 1925347)) (node (lf 70926889590897) (lf 7674728324857902694426) (lf 70926889590897) (lf 70926889590897)))) (node (node (node (lf 1335443) (lf 3391797) (lf 114361826410556) (lf 1335443)) (node (lf 10920940896786378424328) (lf 1008922877850550356) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1925327) (lf 806234503185203220) (lf 1925327) (lf 1925327)) (node (lf 16980484269) (lf 15973056622) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155209) (lf 3195245) (lf 9445795924111591833670) (lf 1155209)) (node (lf 1466531) (lf 7895918118056491204636) (lf 1466531) (lf 1466531)) (node (lf 134704470204565) (lf 639588122027474952) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389566517) (lf 9445615749340171108366) (lf 8389566517) (lf 8389566517))) (node (node (lf 84122707067016) (lf 878300893853155356) (lf 84122707067016) (lf 84122707067016)) (node (lf 35738222026805) (lf 1035937876733116456) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701855) (lf 7305757404690416893960) (lf 69825498701855) (lf 69825498701855)) (node (lf 141304224768189) (lf 8707745989688981749780) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122608365592719) (lf 94567329038380) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 846775145363636232) (lf 17114325151) (lf 17114325151)) (node (lf 15637979301) (lf 9933258772) (lf 15637979301) (lf 15637979301)) (node (lf 141304358772929) (lf 8191291202118238208026) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1543577607) (lf 3547567) (lf 8117504248913009967172) (lf 1543577607)) (node (lf 1342104577880981538) (lf 1135030264486920288) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 7449862223) (lf 12013748250) (lf 7449862223) (lf 7449862223)) (node (lf 140203773485231) (lf 5682263785514463297550) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1220629) (lf 3408249) (lf 122060555403356) (lf 1220629)) (node (lf 9002857885867424759956) (lf 9297942725255005323292) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108007568553853078) (lf 6051171642093026263048) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2040055) (lf 127552879132686) (lf 2040055) (lf 2040055))) (node (node (lf 120409073901723) (lf 1134992877333479452) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538661785629) (lf 7896161321232462676012) (lf 33538661785629) (lf 33538661785629)) (node (lf 122610245099679) (lf 7674737322161552801800) (lf 122610245099679) (lf 122610245099679)) (node (lf 9445872513900345000124) (lf 122055723565076) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1297071879068287000) (lf 878304193998700596) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 1614019) (lf 135799619289108) (lf 1614019) (lf 1614019)) (node (lf 108203214782563847118798886) (lf 1071941383105658906) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3514795) (lf 9445732849527552720922) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666164743) (lf 3342667) (lf 9445723865418042146884) (lf 22541666164743)) (node (lf 103915460010125) (lf 1144052853146370172) (lf 103915460010125) (lf 103915460010125)) (node (lf 184725470322766) (lf 936856486645727300) (lf 184725470322766) (lf 184725470322766)) (node (lf 62129722695761) (lf 7305604285601620901902) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 99516071190661) (lf 3506559) (lf 8707908158857985982556) (lf 99516071190661)) (node (lf 1368215) (lf 1144024266984898588) (lf 1368215) (lf 1368215)) (node (lf 14967070875) (lf 7305577260705321746440) (lf 14967070875) (lf 14967070875)) (node (lf 1121531563521933496) (lf 6051225691885624573972) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 51131384569877) (lf 963877533244899358) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472885) (lf 1135012667536048192) (lf 139101174472885) (lf 139101174472885)) (node (lf 70925010313297) (lf 8191345235418162102280) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106334) (lf 9445795896623801139220) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1315079681179164706) (lf 107214866874426) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 127007083520135) (lf 135805256433768) (lf 127007083520135) (lf 127007083520135)) (node (lf 66527500754985) (lf 990895281510514748) (lf 66527500754985) (lf 66527500754985)) (node (lf 3277077) (lf 108862657576996) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 8781713118765142343716) (lf 1106053)) (node (lf 15503515811) (lf 1144021520621748288) (lf 15503515811) (lf 15503515811)) (node (lf 1044945627757707400) (lf 936847138313863182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 1153030365654286406) (lf 16846266603) (lf 16846266603))) (node (node (lf 1216014782356905990) (lf 3342685) (lf 8191345269503022563398) (lf 1216014782356905990)) (node (lf 1433769) (lf 900822190256504856) (lf 1433769) (lf 1433769)) (node (lf 64327672045637) (lf 14899634270) (lf 64327672045637) (lf 64327672045637)) (node (lf 2056419) (lf 103363622961166) (lf 2056419) (lf 2056419))) (node (node (lf 10671546503) (lf 107212585173016) (lf 10671546503) (lf 10671546503)) (node (lf 16711622809) (lf 1008893185466564638) (lf 16711622809) (lf 16711622809)) (node (lf 121510733455517) (lf 9445426594857286320136) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 9445471637450629873684) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 2080563215) (lf 1135014319756378152) (lf 2080563215) (lf 2080563215)) (node (lf 8523341883) (lf 1144040757645934694) (lf 8523341883) (lf 8523341883)) (node (lf 15772442787) (lf 9530605582) (lf 15772442787) (lf 15772442787)) (node (lf 70926889525313) (lf 8560172040397571784730) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 129754989428796) (lf 9463472261)) (node (lf 11342766217) (lf 1008923977362178134) (lf 11342766217) (lf 11342766217)) (node (lf 1925339) (lf 12013699092) (lf 1925339) (lf 1925339)) (node (lf 62129856929839) (lf 1062970467734618204) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 114358739894408) (lf 3342701) (lf 129756331606096) (lf 114358739894408)) (node (lf 64325524299797) (lf 8264898035527627112476) (lf 64325524299797) (lf 64325524299797)) (node (lf 1098995421161226388) (lf 882782501905924104) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712114389) (lf 8560181040999756775438) (lf 16712114389) (lf 16712114389))) (node (node (lf 1269787) (lf 878307490923020316) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 6862999537914772619308) (lf 33539064504365) (lf 33539064504365)) (node (lf 105785658228184424664186958) (lf 8191201120230085984264) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224719085) (lf 8117459186528457113620) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552459918) (lf 1135001673426501676) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8657575997) (lf 1112497968739041288) (lf 8657575997) (lf 8657575997)) (node (lf 16443285669) (lf 1062930885316018196) (lf 16443285669) (lf 16443285669)) (node (lf 141303956119745) (lf 122056126218266) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 8781587035567761784900) (lf 2617368583)) (node (lf 1342130966965370914) (lf 1135033563021803622) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14966989007) (lf 1062947928685772826) (lf 14966989007) (lf 14966989007)) (node (lf 1144045712696983726) (lf 7305577264003856629774) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 46732801155093) (lf 3506553) (lf 140752253354076) (lf 46732801155093)) (node (lf 93696104730989123072213014) (lf 8264952078723155656732) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 8255152219) (lf 7674485120582419595272) (lf 8255152219) (lf 8255152219)) (node (lf 2039929) (lf 8191345238716696985614) (lf 2039929) (lf 2039929))) (node (node (lf 8043618171440365453450) (lf 878294296917508126) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 95509714830349899919622172) (lf 7822284277342989189172) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8265145767599913156766) (lf 8560181037701221892104) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 8191345242015231868948) (lf 2089087) (lf 2089087))) (node (node (lf 1297089473536032792) (lf 1008913530995081268) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1613893) (lf 108861046964275) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 891802895568650276) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211529) (lf 8781713113267584204826) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972293469052934) (lf 3260753) (lf 8707908145663846449220) (lf 1188972293469052934)) (node (lf 1062952877763625100) (lf 6641530511643681980440) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14027448521) (lf 990899682174271556) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510992464) (lf 8191048001141289992206) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6641530511650192507012) (lf 702645109250031640) (lf 8707908159957497610334) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 8486511165991677591580) (lf 3825639449) (lf 3825639449)) (node (lf 1810525) (lf 8191020976244990836744) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 84672327663636) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186381) (lf 107212987826206) (lf 103914386186381) (lf 103914386186381)) (node (lf 103915996946589) (lf 9372081002112122585152) (lf 103915996946589) (lf 103915996946589)) (node (lf 123710025212113) (lf 9445723832432693313544) (lf 123710025212113) (lf 123710025212113)) (node (lf 9408965512754617893054) (lf 90170288537626) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11611185315) (lf 1135014320964337722) (lf 11611185315) (lf 11611185315)) (node (lf 7896134315035445444742) (lf 140754065391744) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16712016103) (lf 891820487754694724) (lf 16712016103) (lf 16712016103)) (node (lf 3408153) (lf 9445624768634053771300) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597573) (lf 3522857) (lf 107764756545596) (lf 1597573)) (node (lf 8486285992611741450374) (lf 126457260105830) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 745551) (lf 16577052686) (lf 745551) (lf 745551)) (node (lf 1941613) (lf 1044949472155336784) (lf 1941613) (lf 1941613))) (node (node (lf 11745353871) (lf 3318163) (lf 8560289158177139441734) (lf 11745353871)) (node (lf 1581225) (lf 864774698855563288) (lf 1581225) (lf 1581225)) (node (lf 12544308438262509879316) (lf 16577822828) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1859763) (lf 7305793436785970806798) (lf 1859763) (lf 1859763))) (node (node (lf 1253401) (lf 1135014318682636312) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 7084360464600666636328) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053717661) (lf 7674584199774221926408) (lf 139103053717661) (lf 139103053717661)) (node (lf 68726792364093) (lf 8560136008302017871892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 52228882915343) (lf 878304193461829676) (lf 52228882915343) (lf 52228882915343)) (node (lf 12953575599) (lf 9372081032898448162936) (lf 12953575599) (lf 12953575599)) (node (lf 15906660549) (lf 1062927586781134862) (lf 15906660549) (lf 15906660549)) (node (lf 70926620958785) (lf 108861986488346) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10000375941) (lf 3391803) (lf 8781641074365243818044) (lf 10000375941)) (node (lf 15637749925) (lf 1135024766928781398) (lf 15637749925) (lf 15637749925)) (node (lf 1695823) (lf 1062947928283119636) (lf 1695823) (lf 1695823)) (node (lf 61030076833839) (lf 1062971567246245982) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 82814444134824463330082835) (lf 3441009) (lf 8560280156475442823248) (lf 82814444134824463330082835)) (node (lf 103916265447589) (lf 6641602571436743295004) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248672278) (lf 990868892963012616) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549813) (lf 114358739402766) (lf 16980549813) (lf 16980549813))) (node (node (lf 10404224882845128286226) (lf 963877533110681628) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 68723570860077) (lf 9297969755648862617644) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025195735) (lf 7674728314962298044424) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224653501) (lf 8781541973183208931348) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4362330141) (lf 837765197531136046) (lf 4362330141) (lf 4362330141)) (node (lf 17248559295) (lf 990890333439754248) (lf 17248559295) (lf 17248559295)) (node (lf 1099005867595432100) (lf 846761401736724506) (lf 1099005867595432100) (lf 1099005867595432100)) (node (lf 1157564758855778496) (lf 8191345245313766752282) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 127556503011396) (lf 13355786375)) (node (lf 7315365933) (lf 138547794247792) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 990890335318802468) (lf 16040714439) (lf 16040714439)) (node (lf 9372022478413690945710) (lf 8191020979543525720078) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10182981059645553156114) (lf 3391869) (lf 140752387571806) (lf 10182981059645553156114)) (node (lf 1515671) (lf 8264979100320919928860) (lf 1515671) (lf 1515671)) (node (lf 8255135771) (lf 8559928836122088685576) (lf 8255135771) (lf 8255135771)) (node (lf 13872496543863466164280) (lf 9445723835731228196878) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 4093878299) (lf 878300893987373086) (lf 4093878299) (lf 4093878299)) (node (lf 103916399665325) (lf 1035937877941076026) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371950412022486253726) (lf 8191291192222633558024) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 9445723839029763080212) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 811043) (lf 1144021519816441908) (lf 811043) (lf 811043)) (node (lf 14295834821) (lf 1466508) (lf 14295834821) (lf 14295834821)) (node (lf 9076870068535266394310) (lf 999889286625738788) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162383) (lf 8117414159328276348964) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11342651529) (lf 3490133) (lf 9445804930211334963268) (lf 11342651529)) (node (lf 7449468943) (lf 702645112269930520) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 936857586157355078) (lf 5839167571) (lf 5839167571)) (node (lf 1007699) (lf 9445426598155821203470) (lf 1007699) (lf 1007699))) (node (node (lf 7822230220957683957892) (lf 774702708119928856) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 9371954881531346681884) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057749) (lf 9445399573259522048008) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 8707556838504631844884) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 1144021518340046878) (lf 121506572181645) (lf 121506572181645)) (node (lf 7084401006900703232156) (lf 1035951073020133472) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1153045214564942032) (lf 9445732839631948070920) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 70927023841377) (lf 8781388854094412939290) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 12148088997) (lf 954870336271843392) (lf 12148088997) (lf 12148088997)) (node (lf 114912455614661) (lf 693632411363393550) (lf 114912455614661) (lf 114912455614661)) (node (lf 16712016073) (lf 999906878811783236) (lf 16712016073) (lf 16712016073)) (node (lf 3244315) (lf 9445669804630327558180) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597575) (lf 3309867) (lf 9445615774628938547260) (lf 1597575)) (node (lf 57727112224777) (lf 136352864755832) (lf 57727112224777) (lf 57727112224777)) (node (lf 876635) (lf 1044933529370951694) (lf 876635) (lf 876635)) (node (lf 1639371844329750572) (lf 14765097052) (lf 1639371844329750572) (lf 1639371844329750572))) (node (node (lf 1171597) (lf 3424615) (lf 8707908146763358076998) (lf 1171597)) (node (lf 417827) (lf 1116976278525575192) (lf 417827) (lf 417827)) (node (lf 117112149942421) (lf 1112516666208354398) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389599349) (lf 8191237152325639897102) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428896601853558792) (lf 878294296783290396) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 900825489865179176) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 8707601867903835865096) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 114852675792889672121417788) (lf 107762072190996) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 105014032031887) (lf 954870334929666092) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 806229004821676040) (lf 12819325087) (lf 12819325087)) (node (lf 15906709701) (lf 846758103201841172) (lf 15906709701) (lf 15906709701)) (node (lf 141304359002337) (lf 8707755000186771390490) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13221666949) (lf 3375425) (lf 8560181070686570725444) (lf 13221666949)) (node (lf 15637881001) (lf 123152819290179) (lf 15637881001) (lf 15637881001)) (node (lf 5436465167) (lf 846775146571595802) (lf 5436465167) (lf 5436465167)) (node (lf 110620845065368920025317422) (lf 1071984264059142248) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10403111059) (lf 3506547) (lf 9445732879214366670928) (lf 10403111059)) (node (lf 134702859460773) (lf 8264916049926136627228) (lf 134702859460773) (lf 134702859460773)) (node (lf 122609976533143) (lf 1071933686255829000) (lf 122609976533143) (lf 122609976533143)) (node (lf 991351) (lf 8707800029585975410702) (lf 991351) (lf 991351))) (node (node (lf 10404369013426501148690) (lf 85771236016156) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311925) (lf 9297996777246626889772) (lf 68723839311925) (lf 68723839311925)) (node (lf 140202833862863) (lf 8560172030501967134728) (lf 140202833862863) (lf 140202833862863)) (node (lf 139104664395965) (lf 8191291198819703324692) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6510092319) (lf 1116999921649516590) (lf 6510092319) (lf 6510092319)) (node (lf 1153027620231151800) (lf 1112518859460280328) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 57731273482311) (lf 990876589812842522) (lf 57731273482311) (lf 57731273482311)) (node (lf 3219847) (lf 9445723842328297963546) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13355901063) (lf 3162443) (lf 8191345268403510935620) (lf 13355901063)) (node (lf 15906218149) (lf 1135043454868357240) (lf 15906218149) (lf 15906218149)) (node (lf 16040714383) (lf 990895284127760444) (lf 16040714383) (lf 16040714383)) (node (lf 70926084202601) (lf 9445399576558056931342) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 99516339626131) (lf 3359103) (lf 140753461313646) (lf 99516339626131)) (node (lf 1466519) (lf 9298023790048298139676) (lf 1466519) (lf 1466519)) (node (lf 16846135515) (lf 5682263782215928414216) (lf 16846135515) (lf 16846135515)) (node (lf 141303956185273) (lf 8707908115977032499214) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569883) (lf 878307491057238046) (lf 51131384569883) (lf 51131384569883)) (node (lf 139100906021037) (lf 1008911877164236864) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510338141) (lf 122054918258696) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887615) (lf 9445732846229017837588) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1351717) (lf 1008908580441292858) (lf 1351717) (lf 1351717)) (node (lf 12027736550504854511682) (lf 122055186694195) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9076870067985174806694) (lf 1153011673956614180) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293455) (lf 8117450188125295378468) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1155211) (lf 3490135) (lf 8781587036667273412678) (lf 1155211)) (node (lf 12819226767) (lf 6862963498122637312024) (lf 12819226767) (lf 12819226767)) (node (lf 14698586323) (lf 1112518863621029958) (lf 14698586323) (lf 14698586323)) (node (lf 2056437) (lf 90169483231246) (lf 2056437) (lf 2056437))) (node (node (lf 5838675991) (lf 864774700667502616) (lf 5838675991) (lf 5838675991)) (node (lf 12953526453) (lf 1134992876326748188) (lf 12953526453) (lf 12953526453)) (node (lf 12839492374438441861204) (lf 7305604282303086018568) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 17114816731) (lf 7231862348601457147924) (lf 17114816731) (lf 17114816731))) (node (node (lf 990878240020267148) (lf 878307491728326696) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9298010295745849426076) (lf 1117019164847833190) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 140752589668560) (lf 9445795890026731372552) (lf 140752589668560) (lf 140752589668560)) (node (lf 70927023808577) (lf 103364428267546) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 6641602578041397330052) (lf 1035935129564659776) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 128106595147913) (lf 1112479277443743758) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 1153029266142658628) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 129753378816036) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p36403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140490dc88710d5229e45388d510d548663e787e591aa1f9290bc40108e90f561ea861ea4230f1c9088518a42b128424d907ea427041487f52118942126c90351b18d9a46c2907c0b302791fce3f9920d91a6212243ec8cb10f90c76152831ca417071c904c7f311a62002403c83d100d476646a87f523b1481e83f8434a40b451c383507f8c26184434d507ba13641fc223907aa13710f421d909aa40702cc069518589b647ac8c28552a40300a421a51ff822e03c28fec75d0ca547ee37d831c90770f3434d434f869e2064469883aa3f3157428251f7903622928fac12305d547ce20b91b4a3e31d6432951ef91622012443c8d5110d131636684c4915722ac89e8504a3db136c2a951eb89b61d742b88552a3d3059428251e7810602ec8ab51e58176139c0a551e38d9a1b242ab51e18d9a1b242a651df85ba1a5c2ec51dd8b9a19428edc0f106ca03d23fcc8b10ff1476618a813aa3af15a470f51d5806a01f2399c7270e661a6a8e9c05707f60fc28e8c5551119473e15482a7005922b644b88ad0c4147362b490c6a39717341fc83f0a3931d743d851c790e6223c23284170a01471601080130111470e01f84a307b547062b4846a8aab225c45645518aaa10942a8482d884e10bc2a7476b821a130a18dc6c9074220b2162c6c90ed507b61528357058e0b1418d803d03da02ec01651a98dda1b043ba86350ea9298e15180e306060b1a52fc08314af0a948d44a5393da1e2c4f44a0d94c6294c50487731419294e3bf878b14cd281652b8a0514be1e3c52951bf80d61f5e3eb88d30f99219e4338420a357212c43551a9873e0c6a372c6c70dc91f4646187d0a307460c49483371241460e19c834d1329237e8c188dea30f235445351258d8e44924fdd16f05652426187912491ff23fc4fd91a9121123fe8c391ab11fd461e0e29186862f0a7418b51bd810602048ddc2d705a606a28dcc83f11c3238446f51b789a6065c09c51b5816604e28d9c7d91097235442543d5909a0f528d8c11108fa13128d7c85911861f6a46ec89111a621a2422c845108e2372414c8cb105146b606782b2906b238441a51ab837e23ca8d4c1bb038a25a28d2d1a51365469e041835b22a946964cc877f1355468e10585daa3430b8c092519f8b221a6a8cec1af056545b6363830d22d9466e36385f90dc5290e363916c947b0e94328487990f228f45298797140121e652188790f2627ea43cc7950f2e28f23ffd18310f112ce16784b30ffd46660b38dbe934f1e1c4d351638742458a159c29b0565465e36486f50ecd21d646c8874a32b24b43ca893e919f233c08f519382aa058c6df519185460d9c17f86b7058d463e2f48a1aa30723844624a5794ae1e2c3c38a0094af295c3ca8a0891770bec35f9182902b22ec40a518d810602042a181aaa2cb150c8b2516381060a943808322946b03fc07e8a3522c625ca8c5c8431193232c46451898d661d1a8c3c1bd12b9233e3e388ce85970a8c165517781060a948bb51858dea1d128c1c2250dae460640a88bb119945fe15182ff058d06be41388c6835706ac17181aea2fb1a3c3a15163874e458a8bdc6b70dea1d1a3e4c7c9108945e62c285b0a2ef0e5418d5163810602040889162a2eb1b1c356917105aa1b8a8b9c6c70d620c1437147ef904e1fba8b8c5850bb545be420882791b2209a416c7010ed51f2e3e5882d059d204e4658812a2434484885516d8d561b8a45cc8bb117134a618a8d28a2d71a4c17551698dea1a6a8b3c6bb059144e637a91390e85290e50287991485459608a82ea8fe305746dc47c78f8e1fc28b1c54b0365441e1529106a2c30a9436487010d35457e15182c485930a8c1644a6394be298c3bc8a04a20f1c04883515d91c221e28adc6f50ed145660ec82168fcf22c43f3515789c2052a3a6c2a5063a1a1c17542c385460b0a3a4c74d0cfe1d228aac2a50df60c8258bc2f705e22c5a8a9c6cd021211f42614a89952e2a2419e8a76a2971b1c356914aa2a31a3c2d95147854a0c6a88cc2cf223220fa5c9c6c7228d16ee365820f0b1a17622dac67f0d2212b2096c5b50d0216ea093c12d05ae049a5c8cb6317161e545c64b6596ca2e443bc8b9291531ae42d848a3877a0edc17547c38f86228a426c8a91047230c42646e986121ba213cc279059e208c259c8cb10610fc61e483f0895712ac34184b2a29f19fc34884a886170c2c8a6c1090255452e18686e6a29303ac2575147861e1b9a8a2c2130b0a17628a1c6ad0dc14506088854b074e130c348876a9037234c40c47bf8f7e206c124513f85fe0efa89ec8b1111544ee1e183d4a273098c3a35137843e01b240fc7c3103d44d63058434a2670f0c1ea81e922632144406c897101944be271869aa25b4434124512b91aa206a886d10d103544a62738434a24f012c03651258d561b92891c4b7224319ec43d88d9117921564698854a23f202c46a87cea23b181430f511b85620b3c412911991c220b288bc11b039144560288090a227234c3eb511191a61fca887c7f5221b23543ec510b88ee12da884c45b0ca9441e1d08322a20b0e84380831ea207117c04d510183d607e401650ff860e04aa2efc2130bbd43f610585d8a1f7021c0c350f98212130a118c23f04620baa5c2c6c30d8a2e1287bc2ed064e0eca368c6bf0da12a2e17682f51515) (ReplayFast.packedGroup 6 0x4c96268818b0272482690481c8a647127c936532189a2062c9498138a63f41fc894531d8aae153c3ae8580a63704744198880a633443404952ef87924bba98bd309262b0724989d1ef0fb945260b69148a62300cc11a807ca61f0184175530988924c22986c18b23e6023a985c0b301a94c260c9808ea60f0e7c18e53058e76129428f53038c1644a60419128a603225c28f52ff8a3e053c97ec39f112d4bee10f9126a5f303c407b810525ef0c0c09552f5808a01aa979c11b00d5236622b88d8a5e309ac01c8088a5df182c92b52ed8d624b32975c449032e024a974c0ef0d7a03c2973c60f0c1a1a6a972c0ef01e21af48af52e38c5210d438484c90a0d4b8635d82caa5bf07fc2d582c6a5bb1cd431452db87c609c42de8650a4fb181c0e9927ca5b342f434d860f08694b5e30387e2a5ab181c41852d3878e10d2968c69509854b3e30591dca577112495d52cd860a1b92965c0bd091103e61f191af222903ce07c801301e54b2610f92c7a276496403652c58b2e16a41eb90bd0a3e4b0e3128434a58313a434d52bf8e76479639490bd23ca1a6a95ec84b22754aee0cb808ea573124406a52b78e5e1a6a95ac6f50edd4ace1d087010edd467e2ce919ea56316142ec52af889609dc8e552ad88fa130a955c7f908414aa6268813ca54f132c28052a5897e0452951c6b50e8d4a8642a87cca53f074c31191f704914a763ae854ca53702cc0ae8138a5331c1418f52978216043c0165295a226023a949c7f90fba023a948c7d9011d44b68968094a51f1fcc935528d83a60922945c5cd07d94a2642484d10fc544a622d9128a50f1ae42d9528580ae00b23e2c60503a61f144335283a4b244ea940c0f10d7607ec181915ea4ff09244108866a4fb09dc124527b8996219a93cc45900ba09c404d527783b200b293ac4d1027549ce24f869aa4e31884937c41f0a0949b62cd85af0d3549ae24883d0a4d31ab42f785850b65499e00381e4a4c3444426892610271499616788e2a4c74444268813d24c300243f1525f89a2483a92ec5c107c548de1f1863f10b722cc42d51fb8176052a8f8c3f92295477622b91dca3d7011404751df88ae0fba8e5c04501212116422871ca30b116402e809aa29302ec078510b80f20fba87bc55321371c041d0831ca0f7065c8db88eb8002023a46cc5cd07e108f602e8846845f08bc11e82ea91af116c8c248d5820a04aa469c687246d232e21c84669187184c8f848c188b647f245fc6bd2291171e36185c687a30f0c1e844b78d8a12da45ec6c522151b5635f86d48db31afc36c46d38d7e1b4a36bc6bf0dad12e636284b88eaf1b043ab47558d821d521efc3c507bd0f8e1e283e285630a6c15842b585360ad21f0c3c507c1226e1c190f6912f0a948fd4891a0f610e484d484788ae472a41ec45b23d5205e4238816859f232c16747c5907a1f12410c83d1041203e41e880e8ffb20f43fe47eb907a1faa3f0c83d0fc120c646a8830801b2354006480b91aa202a43fc89b10fd21de44d88769107236445e44d991b2136205bc8d9016d219646c88d6906f236441b4863912e23aa3e0c8c30f81216646188588fc7234c3f147bb91a61eea430c8d3112119ee460867a90bf22fc33d44d991061362210c863084120c64308420905f219421047e390be1082167c831059d1ef641782ce816f1f8c05b400d8f7a00323e2c7c500191f063e0800c8f771eec00651c3810602040d543d587860f5288ac445222924263638908a3530e448d451a38d96468a3b5c4850ed5456e364915aa3370c348cd51758bde45d28b8c6cb22e1455e0419156962f0bec58b51418d9245028a1c6c722851ba636386e8a28b1b2c8a2414d810605320a4c0830291053e041814e82a3020c0a843f587920fd21f6c3c907d9440e04091028137020404d47678d921d9a545c2f715150c8e152832286430a94190476f8d921dba3b4c6c90ed1052e041814a89130f2c244408980fe0222373c6c70dcd1b8e36386e28dc31b1c370476d8d921db2062c2a901890b1e15182c68bb71b2c2ed45df8d96177a2ebc6cb0bad43f636590fc8bb31b2c2ec45dd8d9617721f9c3c907e50fbe1e483ee83bb0a9c0ee50f98d9a43e2260c6cd0981130e36684c2898f1b34263468d8d1a477a8a5c3c723852e162fc914a91631afc5c248959162225292dc5d5042d496642587cea4af115c21a50bd89be42f292ac4250a35494e13d91589167225c45952518b26168c34d524f88be0a0c328524d80a6015417547d5907a1f52925c6b30e89492638b8504a48f1acc3a5524583360baa85ec4dd0d3541ee83d8441088642f2921d07f0c9947468e88622a43f207c3fd4833859e211c41947f591aa1fd2402d21f1009222e90f888aa4831b6c3dc43db878e0f6a91fcdb702b2379a8f2c3cb0869407e80c870f203d441604191e4882b0a9488243d3882e1054248850707a648f644588b1109d48ee26d851aa41b1bfc1624819a41a206218fc2a5073e0c7a91cc15702ca36fa455c419082e1c5c45552378d1e184c2ed8656a46b15ac2825233854a0c7a918c7110e2e3b5a917c69b20fe0f3421a522d855603d244fc8cb113d48ae09e8007049948a623e869a915722ac31052278dbe1eca45ec8bd0cf5489601b8169017603da911c09d1ab548861e384052385487e45887d2a43b)) (q (ReplayFast.packedGroup 6 0x13149d984c281bb03a406e802c96630764215843100660154016434186820d1c19a8b4895772ce45958ab7064e2aea595cb3906560cc45984b2796fe2cac2f18b26a483097ca0e4b43808a4a540364b07832e0c545834b3995722cbc19e8b38967f1cc49204b37a92a2d0c59b8327167d5256a4a8b3906662cc2a4ac32d067e2cbaa3fd28300d53abe075947e820f3abc0cb8f9c8207041c081802ca92746ac2325491887e0242a47c43f291b01148df8090a91721a4233507ba222444c224907aa9131fe4437548790d6119aa42c04500a232c2a41c10d005917262e48650a903174c1fa547f8d7a0b22a3ec045011951ee21f8092a8f301442228094a8ef10fc2335475a356119aa1ed43d08cd4de6351937895f3179c57c4b7f8bd217945bf5473885e1094a38c6cb0d921932a37c04500d951b602f83f0a8d70114a105469807a03baa33c42b08620b7c03191cea8cb17d43735463a5d646de88791b6a8c317c48b853a5807a03cc07882a32749517e926807ca8bb114423a545b8c0210f43f154598312153aa2bc8eb027151569e9886b109649aaa29c4d10a095146265843b1061513e1f28656a89b01441f1530d82aa4c32a25d13d0a1151263a88532a88f444409b450780a20f8206bd25f01ae0ccc283529b89a24a6aa22d23d0a0d510e1e8923d0a015106302824ca87f012c1f0543da3560f423f7c2b50fde047aa1dc67f0dc950e610985d8a86f0b9c2ed543589ce0532106c02d239e083417554338dee1be421a543187221d52a17c3ff00ae2362a16c6f50f3e1d0aa15c6a30dad48ce1ca9232a8530d941df54278dda1d52a12c67d0d1612ba8c5c6a10efe462c36a431f82820c7aa11d13b07aa208c20c886d08cd508621f8467283f4f74048541d8c1618a2a0dc6f5058947e626591f8a833065c26993ad011d505e26d941588b610d2a09c43d0cc2119a884c75d22115046025940f90ee1984a06d3c51195502e12e8088a8130e9c3b754078e12146244fc5ff0e1218a243ec66d116e227c43e85c70cf212daa02c7d123fd4da69b491faa807208c89d5401a5fe052a9ffc4e10a354ff6217851aa45b48b469553fb8da6462e8c583b2a7f315c494e522da45a102a9fac03702ee0222939c4a724e548b62088de52042409c91693f4a7ef139c948c16923f548b6948804b08720f1401d902927a621ac43687d100d6045c40583d70b4e167c7ea902f03a609540f4922d00194a4601d81770946022404f85a72502094421c8e8f1faa3dfc0e9818b25214fd69fa804b08723c4c81492f3279e4f4a9fac04b08723c4c97987cd0fa2215443683e108ca232c25a85590ac615b4815903309b64a74818865d27e7167c81753f1a79e11929f7c31327db13840a753eb8eba1604416529d88b64a7294ad2950f994fa634a8614a7cf183c30684a127cb126c34d533183a60032948d1eb25221f644059330a7c715a49f0c18b27bf10fc9ec8464a7bb1f8443953db8fc621a29ecc869222647aa457c255115d4f5e0599290a7ab062c04753d38ad21192457c6670c0a187c0f2880f901e22ba9e8c66725f6232c9e7c7d510e54f3605b87bca797181433393c991964efe9df886aa45b02c491653c78e6a14620f2c1d303c94f1642c886ca78711742a753c18c0a4efe8c3861ea77b4b2c83f53bb89a220c29dcc3c90b12161401683f307e211543b553b78ae214729dac45522a54dfe1e4937ea76711541f853b189ce06c29d7c60b0ca54eb63f08866a75711148f591b3a36644ea9d4c1a122094e9e212809923f54a0601d9280a71b1aec9c65399843e4e629d2c0b905d54e8e89d885110a620343ea81e5000601b29d0d2ab02794e7e18e870308694e7637d9232a737045c07a5399a5f644c688f81e4871744c40f24279871609e296ac44325a94e5e2c2869aa72b13942719360a72720cc46853918c0a1f8a9c7c051088a023a8ffc3d100d6122c8ff5281817648949408088a71b07ec8af538b8c0a20c29c4c585041e07bc0ee53878c164e163ae864ca70710448a553818a6212d41f7537f88ae481a124c60504914df60a792fd02954a9e248926b247a4a9a9bdc70f0ad614229bcc2f10da54dde13b9114a6eb206489d5373909e214c3f387d501ab4dbc06a53718a3a146c35a86f70d354dbe000806aa6db122c1e8536b81664cb292cc04525e649649355369873e053a9b3c8650e35201640281c8a6cb16d430a536384ee44b298bc1930abe4c5a259c4eb09d24d820ccc4b303314d862cb85a90d354d7e025887725424bca9aec887254d4d6e89e8420a6b34a9c98493578fc2223a9aad27d221a4452986c04525e61f3c3e687f522264c329a9c18b23d54a461e28051031600349485351841e16340ee534f87f6452a9a6c4c90fc54d2e08884c6a6931acc2d95347888e1f8a9a2c303058d4d0e1ce831ca683127497341a5834a069c17552a78abe4a9a99fc16d267b02ec0a7533b81ee066c97b5339886a053c381831ca66f136c28c5335817a4cce25d8488a66302c400380f7055607a2997c117039107c60f8802ca65b0634980c4d302714976303824880b3016402d82eaa48b13ac274926c90ef110c92e485f833e491226ac0bb260247ea24bc4d509ae125c43b885ea6574b9c21a5301829e067c9805329a136155a993c833110212dc45e84cd0a01) (q (ReplayFast.packedGroup 6 0x38a40ab8de5009a25b4aa387af06c626bc47b89ab132a0bf434f86ef02b21b5438e8865118d0d66026807f010636f43b892ed140a551c1ac83631bca0c544f289e90f0e27b21acc9af134e26aa167c07f010636f4218851d02b2387a164c44b263249f2026c07f0592558c6d380831b7a013471492ed059e46441b9815523290b3e02692ed00fe38a44bd8e250592558c6d380831b7a28141b281552aad013603f95631b4e020c6de81552a8a0b2403f897b1c4a0eec3b88605064a020c6de95631b4e02cc0408d8f17aa2f644b6955706b20b3c4868a0113ca0bd41c182430766210c41f804d11c2518c710956914b61d74713844b2a250b3e164807f12f63894aa2955706b20eec3b88325010636f4ab18da7016602046c78bd517b225b430d8a09122627b417a838304860ecc4e08843107e2384a318e212ad2299c3ae83a5146a0a2410082ceaaaf24fc30d8946aa8b0b2403f83bb0ee20c940418dbd2ac6369c05980811b1e25b48d383730e72387c0ae8929125a23b41c1824305ea0ecc41f88e128c655a44a5879f038a24e24bdc2c904a25514976807f1c520b24ab18da704a2020c6de84330c5246441b98741232a057470f42c9aac6094403f80831b7a10cc6f2825304ae0c546e98e250b42388c31486b7234e0b24aab897b13c9558e03f95711c4a55bc12884330c5255cc6f2954506e60d9cab18e28aae710cc128807f2ae2389431491a70d6e020c6de8253062a374c4f285a103ee388caab897b92f617a44f4557184ae09546e982bd1bc955be128807f010636f4219815902ae387c6f282bd1ba60954a9d8e24aadb10c439c93b6aad7062c4ca8a5f12a155a6378875691d323a43e483b2aacf064c7d755658c3640baab0c2950ee24bb4041807f2ac228141b891950a2a060a164c3010d7607dc1645563925a24fc3ca92ed128555863b892ed10f1557e1fe88d8aabb1ac4aab404d809a013c167555b87320efa47fd1c311fd556618282c6aaaf0c143735555860a1ac48af52db888a4b6aaa9c51101e155461b8851eaa9f0dbc1ac8994aa9b046c0695195a32a250aaa5c6bb22bd552635e80ed22fd551e1a89176aa8b10ccaa0c7370c5154fe409822292db01fc0408d8f2a8254fc4b680e301d610c4041807f1c2236f421f815702b2379470f82bd0a36147c6e985590e121d0439c8e251c5219a412a860508ca550e4538620aa8354fc4b680e300fe02040578079126154fe181953f020a02b4095553f92da038c075843100fe0204a9f8d8f031624640ab81591bca387c15e851f1ba61d041b88e2504aa2542a9fc08300fe36f2a9cc18b123125ce0c5818d1d8925b603f80831b7a369ca9c8303086604a40828155031624640be837306de25cc4a8896d0c52186c712553d84c654ee3a08628aa7301fc0408d8eaa6f0f241e59498aa6b1e74892553385c6130aa85d50b0a6122663f08898aa6300cc15b823903fd54be0bd9524aa5b05c4044473f8e7e1a6aa55c04729554a562249294aa4b00e4a92552b8d3641fc1e69416aa5315a42345527833e02ec99c552584ce0222a91c163222d54869e7846aaa0b012ca8288ca85870c0c1615513aa260242a8fc05110ed498e18a860724c5547690d8504aa3710b401653dba7b6118aa8cc04d031e023aa8bc6b114c5545697484a901e1544e3ef88b30c81544600e85bb07e1543e02b83f0aa1b16142eb550b91321f84047550980de48640695507887e01142339505a79e01b2a81c4d1031604eaa80c4b50c7a16f41f652a18096449c9508876883b106c004841d29fa0c543fdc7fb29ff207c12654fd862a057c09e54fb857a07faa7cc05d11b153de0b593a8a9eb08ac0ec81fea9e702e409080f4a9e316ac2cc869aa9df156ca76c43b08d1523e13b948ea9d7104c226840e871b0a741c68832a9d3064c5a154e7832247aaa72d2bd10d5538e21e865d08d1480604184eb06324802283c4450a0d53861fe84750a764a2aa6fc43d08cd5376a3a913aa5b70144889885525b60242a6dc60504ae0c54210882f0ff2207c09e80072881536689d8851103e15540e982550c0a44cca20862305560c4c384837e827313440ac8138a9af05942af9249899649229c0c4cb10c2444c2af93090326010c9c0450790aa444c0288507011e12d4a2c54d5808a4b22a69c04b07c55346384861ca99f165c2d490bd0a3153361e894cba47a13faa64c1110985531e1fb83daa98b030c24454c38ae611d2a60c313297f09c412753c789b615c49e354bd84f20932080c101117952ee17886d4a61f017c98753ff82e24ffaa5cc1050a9d52de335846aa96b01e409354b389b611542a654b1814e102aa57c18b1f6552b6025806aa95701243e554a9804e005407a46d7a3021b5aa53c0ab1c4952960538cf2a94701e40954b4f863a053a56dc86f08c92a1e56d8a87019a032c5a74a87950e29ca92bc3c924ad52861568a6ea93f011421f93f1a7e201aa8dfc045087e2a4e8df91ea950f2a1c0688a92a93b017422c83eea517115c945549b860e0efaa4cc1090989525e17182d3025511c61f7847108aa15fa900d201029d468618391a1077d4c1e0a7930702954e4e1c19392a92b11142834adb94e62b2c0678adaa76710fc2325295832e47aa5bfc7410e7e16c25a4c6a10da91db62a183a70ed92ce60bd808881d3) (ReplayFast.packedGroup 6 0x56e622c95b8a573056408d80b3257157a63888620abcf1dac01651b582aa46d2af1c4d12bc5554630281e5101e188a903d22502d213849fa9551240d579615e8378abc7056428055e1850e069c88155df89a254a4a2d886884cf099ca5d55ddaa52498443455db817e0542aecc1712baf138428f55d58b9e4562ae9c2bb03fd14c60c684d30a61574626992ab2379573e0ab94da906f0c5c41b87bcab9b02ec0b480f0ab9702ec0b59468ab9305c4270814cab17139cac555c7857a04a2ae2d3710869570e9df94ecaaff182cabf552789c2549a99fc4e1267d57062b583af039507c60fe81f0ab7f061cac58182ab7b0684881801b02a156ee2178628ab731b2c366805d07e956de26884cb1a0d1fce93587f3253556d62ad85671aed564e3a095932a7956ce36583f4a4bb074c92e55b1888650fa8fec45d0506182c8fe55afa9ca296aad6cce91a0246f46ab55ab887656a626987e2a68f132c3039346ab4f046c979800101a556960258876ab4713442658fa6ab43134c0c6813aab3f0a8c152837eab3b0aa4152814eab37042c0829468ab33158c2b690e4ab2f1ae42575595817605ac01e82bd01ed4b0627592c0ab2710bc28e54ed8ac653b2ac8d1ab08d5549e04091e702da549aac7c41307e1563600b802b03fd562e05d8150ab1319fc34785b6ab0f0fd420755858d9a044417555838e6e506aac0c2ff2ab555fe2e6924eaafb228c14c4b8f8b82197c3a88b8eaaf71acc2db5579a9ca232aa85d13b235649daa83c4192a1553a60869506a4c7057c93154e1889a53823f7c2ef0fdd4ee634493b8a8331124a0c53d7888a4f5a8c5c2f723154c860ac9320a53f095494f532582b24c92164c27705912cae22494e886830d04595550388724f4a0d7c2f1035d53f626894fc932b0564a81441d8f0e2652005c00b0839519e16e9466a8530bfca1452a580be4a9205bc2a1016d55de2c79514a9e700c4a7954f5806653d2a26c445289955a61c79568aaeb113ca61548188ae5202a32c6af28c950ae178942aa4bf057492f554986ca55224aac36712a924263d48908aae700ec1ed4eaf86063aba3b5c6cd0ed5466e356919aaae3109c314556f8c0e0932ab6c5590a3955ae1e48434aac7020c2709256aac309dc0c982c8aaaf212489d5553820a06c2aa7c74126d5551e89d91ab28255516279861caa73132c29855158e061852a89c6350a65542e265855b0c5e18e4a7788dd91ba14caa83c109097a5452a7dc6bb0b6147fe01e91fea5530a8414e92a8947b28f432650fd8b0a17cc87e54bb807a53eaa31c66729b94fee2b48500a7b300ec044429b85420a6caa651e782da479a9d0c57508e94e0621c94d2a6d713840b9851ea54f058c953430f861e1b928f9c15523e54c6652d948923794c2e22a8434a5ff036c01652998a1a10d293bc43b0ab6119252dc43b14b549260229308a47f132c282483b879620ea903c1770176138497f9290a37b05549b547eb8ad2124408d8163238e1f543f580d4a34f05a49d451a582aa4c2a8cac04b25e5142e1e3849b0a16481a8c6c43d0cba119a8b1c3c5099611043f148af843e22ba89cc50108762b6e89e8ada9bbf11249c04b49806a0fec1ed4a67843e541a52fc43f27b24f4a0a3c14725310e2e1c5913a94b7158c2324a53832611242af84cb2a1528d621f93d2941b00dc044495d8cce232a32ac45508b6175a327c655084e193a0d7c95d035e4de2504c3150c0e4e82502c55b28b622149244a01817605224f8c3c900c249da4f4c1090251191e323864b08692796041807f13bf48e491f49c18d7a03ac9a249b785f61b4a4d9c2fd169126ae17d85e90db1269e45c866c93430bcc2f486a30f2a4fea4ccc4ef0af1265634f85e90da525ee101822292db1a9c159495d8d460ac24aac2ff12a31adc8af494b8f560c2489248d5a37a2352489c5150b01243635194ba91ef14543a448f39c8a09546ef48e98dda1d5a1cec39d06451bbe1ce865286b301fc71342f591c21d52167c2551ba5013603f80831b7a0bd418a82cf009a0d6471492ed0dde23a48b191a7141923a64ca89d913d2294c3bf87970d6e27c44ef851522711bbe03f80831b7a0bd418a804d2a8e23ca09ec81b2222092c123841f000e04f21acc07f010636f417a8315064a01340408d8f2ad60bd4192807f010636f418a80811b1e062c1ac828b136e297c4aa435980fe020c6de82f5062a02046c78433085209c413b8e270ca6458c3ae91c312b10bd64b6804d059e01fc6f2836f11ee0d944cc82f52a9e0e0c0418dbd0102363c0c581c512a226840d5918d0a4226cc37788e8859f013403f80831b7a02046c7896d059e248447683591bca0d8c1ab892d12520bd41c1818b038a246449c81ab231a5584290894b11d323a4ab44359864a0c544948a5f2a710b3e026807f010636f416791a706b20d9c6f2831511e70a544ca435986b20b3c03f80831b7a055c026807f1bca0dc44d081c313310d66167804d12da01fc1ac88f31bca0dc447b81c1133123ce167807f010636f44b680110042056c0af8da72aa6387a377c77125da46921acc2cf00fe020c6de896d002200841b391911bca03c40af85111c3d0b3e167807f010636f41ac8e2902ae3794377807f010636f40408d8f12da05640c58e1f2ada470c4ae81c111e51bbe03f80831b7a)))) (q (q (ReplayFast.packedGroup 6 0x2cd2b93c26129b1583e70897272c1d5c86a3a8e24a787139c0d093c2ac1f583c0519721196a5cb46fc935f1b415cb6b9694111b595cb6025935f25e61f44436918d0b5a38f2b90d72108f55cae4379528ae43583c2d08da700964bcc3e8886d2e41501e2d7859b0c3a42f4a0357298cba19846bc560fac1e5c9e0519725996a012cb178da6ac1f374c6f9847b2c1e3842b91d4330d35583eb0787d110da463495097191c455c868c68e24ae33167c712560f8096583ab79c28f01351ef60c691bd09a65bca3a9d0bd0ae214643da849b0eb61a6a23dc0a3196906561299718816f11ec05b887b0f7a12dc3a9855f09960652b8fcda526e6384ab8ec1a12b155c6e05d95faae330c54b80571789a2056491a52a1843e4a82b47c70f2d1d5c56003824eae270bec11157118e2e1422b22d13b109e1f9c12c9644ae1f4d1c442923eae1b097c7125265875a4992affd6c504be57fa9dfc2550c0a199c9df8462ae17498c43452d18b76077496883f4ae1315b423452dd884e4b72b83c6910e895c160b082ad01a55c0e08484c6ae03074cab741e9855a07a2b7fc8a72cf55bf612b96a8adf7487c09b4c37987230dc1755475a8ea44eaabdc3cd085a55ec31456f980665b12b7bc2531bc55bd61299026ade71fd44498532ade3029c6e956ef887a10ec71c569982ae37aab36c1571bc9566608292e4ab2719acb4c516b82f2564a40cc81922752e063a0966c8e7f1cb439f4b7d8ad25662594c68722d52c9e5938b8116fa179c594413b826e04ec003841f04995bb602292f2add74ec40a756e98922432ab73c23304520baa475c18b11d604e2108c43908c90836106821105d52cd61568b34ad030a64adac2d52b6955ae0c59680a9d753acab5840ead0f113c2b79686ab6b0b4c1444c0dab6a359c2b08d6e9817302c606869aadcb10bc28f56e3887a3b72b70c44915254a0e941946ea47715bc91d56df831604e2b6ec35b01ed5b6e1ff83eeab23564489d56d98e461a6ab6bc68b09515b5693b8e82a9bf198ca6f54498896134c0cb9448ada7064c9c756338b7a58cab68c39b0ca55b3e1cf81b0ad9b1c943da56bf84fa5afab31c2a92cc55b2e0b591faad931b2c36385fcad8f0c8c1bc56c585460a9c0ff56c383124e3ab60c51309555afe14082eaad7b122c99b56bba22a18cca2656b983165aa20f2c21f03c95ade89286e50d5e147a97ed1e7267e4bf4aeb565f8546597ab5ac44f0ade0ff423a56b380ba08a42ea9252ad6306f49d956af807a0af4a5d802703b622a407b56ad87764bb2b55c6df0349575602d95d4ad530c54a208007026d5a9e3d492ecad4b0eec14c56a38cd25972b50c4ed0869206640c925cad3f1c241bc55a98bfe56a2b4ed65911665a6e438918cad33158423156978b9a4a2ca36864d147a130c34882c4ac371c3cb0d569584b60a629a2c6bb26895a4e02b83f2a5134a249355691a61e12fc1fa568f8c02196c30e568d8c02196430e568b8e1e1872549c04515255a26364864e89ff132c27f4015804e005407b4d2f899634bab43c4db0a0d586e32d961aad0b21ac8c3967cad071b1c36487b6812b062404a44f589ea1872b40c31524e959fe85484911e7559d622b85cd2cea51b4b398230acfb180432e8620acf7180432e861eacf34b040a85677912e426c3da567588ae173446c85fd28da018436f82eb2ce70a043af864eace317f42c285b8acdf01741f752358e1e48d2360c6c10d8618f2b36c4e102e61472ae5c2bd2b95575e0b695d6a66f15bc99b54758cba10f4a3a523f8abe48fa09ec315027956f627395bcacd705b49d4566984e24a32b12c0b92c49599e1ca8355112d125e279849688831104ad45665879a076c0165663854603d2b30c6b30b71596621e9658acbf0bfc17543d58cce0f52b2ec56d08d5596e0018248888f111cad456598c0218faaf9c65d2be5595e935923d2ca5595625a81892a71594e268849102ba1402b28c2bb01e559369c5964cac9f229c23145518d9a1b242a8564d90d649dab25c4d32715592641e8cc0ac8b046c15681612c8a44ca901c15702360ab4901484da276213431156478312479ab22c00701a5482e0c6920b2379590e35c84a8ac830fbcb1fc5f107e958f608d8f3aac77180422187e2ac73123c2469122a6e7046c935849102c64dcab1bc4cb271558d630282572bd158ce138864eaa571c94398952aac63012cb17c11b28fd508e3339422a89749ac24881632896213ab16c4352c571c0c19056298baa0fd2b13c157062a5682b12c0bb0359588e0bb851aa29b1dac07b80f1060645320cac1950a65588618a815715a54ede26d93b6ac3f17341fa561d86e203dab0dc6010c4149c60b29270ac331d8c383561781fa1fbab0ac1770a3d584e93c81caa67b05a499e56118a7a15fab07d2f31b4d58364368a5aa73702c49cd560ba6ea4a32a34c74f0cad048e0919468ac131344a2d4a058996281294fc605253d581e3ae85710f6d581605f802cac07460436956018c0e18faaffc6850d2e16c211cc031024202e4078422b847208ac17555fd894a1a6aafdc16b029d57e62b68e28a8d30aeca3455f7824202e408a55f582f2146a946c60504aa4a32af9c60107a957c6268815f29b557be08881aca39b158c8e655d3806608e4ae95279831249e2af6c02703fd57ae0d382872309) (ReplayFast.packedGroup 6 0x14ae1e4805d007e020405d802d239e1164adc86172cca14ac24f84a70d36130c2758111086a55dc0a8452b8792017401f8081017600b44f881d1239e56e4922932f230a53040a844478c5649e4a71886b230e21a401f84a30a564cecb3d95dd2bca111c6eb82591bd1111e300966d088d57966db82591b69577632e860124f2538c43591870c3a1c2425188690792020402e803f239e56e42d7859b217a147c0a98dbd088e3882ad8c65d014656c46578cb929ca53b2ad8c65d0c56028c8c6886b10e2212c3e1805d08b2104cad883f1007a16f489d8dcd1bf217b610f85ec9a5f34bc696452982a600fc051914d093e454c26181110a5206d458755b180ba11641e480810826569eb3795112bcd2a5e70881cd2b620fe48a58a9700ba475c22c83f12adf16f432e843d0c02538c43888b32cb209c48c281891b7a387c0ac95dcaa2b055c1a181cea9a30014a2d532f817600f40c4885f057603dc07a8153265d52aea728df28d8312fc25d85cb0ba21b029f4c25b27d120164028070a7d3017422c8a9b297654442dd83f5153652ec15e84592b720f240518081097e12ec93684e507ae52a4a19843502561c0c1dc829a9537017422c95b9045208cc54d532d894605e426d933525a6147c2c3873e8a5700fc02e8459079202042518179229a0fd42dd852a888f4444223800926592cfe05d83192bf52a7e0b2971095370694b794a9780ba11641fc83f10b9617441e48081007e02ec01685a703b92a4626d85710a321cc4b914a798f721ed436f876105d51b064518571167e1a6c3ad96cc8c7b000cab7452ba562451401682e12c4a461214dc25b2bc908c620883da839b02dc70180a3196a369c708865d2b62028c08d81cd024e08c48eb829b02c6055429481a11b7d08c605181270462046c32e843d0c0218ac295845901020f1c26d8435023656e42ac8e2317ae2a6c23381a110d621b46de91870fca1f440aa807101aa087c24594071ba508c602e811b08b256e432e83f92cde0fc425f84bb0ba2172c118852b8536055429481a11b7908c62b68bd71c5208c44519736839b384432e811b014656c454f812724f20a6c29494e310da1f4443888b310d2116404094ab039a4bcc96980050992516a294d185052229e40db8a96839b017422c86170c5607341fa811109861a449f441cda4f2538c43687d1023601c4439880703120734179886925e60014a2d8871116616f41f2858b1c421974300843d0c7a1b0408d86170c5614ac294829d2a2a2a42a55c05d08b219741e386170c560204b3783f12a221dac2de802d2cb2010413897392992461214dc43d0cba1804a71887111661b04439880710da1f4443587e5230e046c14d81c9039e06241c3918505164bcc06a80712b4e2a04024804705e61aa49c1833b22352a7ead88e110236017422c865d0c020fe4b3783f10b7a49e4a718a9f10d621c40a98163230e22ccb2c8271230a0444261848308fa387ca68851ea4f3158c7104a9f8cba538c4388873100e22cc0e492792cb12a76a5590aa9537017422c91852de609ec1488a7b2e7e2a74b9b85e715362a7c2b89142ae834ab428f573f8b161762b9cc6830d2a16cab07c6bb0d3508c645181a70a9608c4b0753e58b26168c9f25737952e06fc53c560f85d61b7c3d983110b4e168c39982caa957157c854452b8ac6046c32e843d0c02596431e83910a561d44a5581c9039a20fc0b083b2ac13518c71155b19c225416a3a8df2a79b058c6fa538383c659ea53bc16114ed071e19381c6a67702ec8f3816d26764522955d67d0aaa21c446540b7813e02da6ecd60910d12f9638983af0f3502de23d809f016d17163009504816f4aac708804b2c1e031c22193cd0b3e16b49c18dd925422f9471693d310d621a4436885510c21f449c095b100da01ac2e2821d023202da6ecd4111bb14e0e05183dd0b3e4e0a9e6d2ab1c22583c22183c5279a5cdcb9c886b10d2461c42a95a51c7a38b4b048dc32e7e37ac0b593a9268e38d2b9fc65d0c025cf638b861cae7702ec0c15739a7a6463471755058cba4f229e6d2ab1c22583c2d380c717aa38945ec93cd1ba54aae9558df2a79b463443488552b6221ac22183c5271611e49c085c510da1f44895865d0096074c12a928d2e02541403587bb04ea087408c813527995c8601e825b046e0af4b90573787ba028c9c15735896a1222962c3c702f21d048a584a3258a5cce212851eae4303dc01394baaadb452ca6fc5a708214aae04f92ab0c0e583c22183c51c225c84ab6937504c6181c0258443078a44ecad7884910a6208c71588550fc61f54436845d2b62132403694df08ca12d410c8e330ab25a9404b854eaadb05e43a0913b1092208c3f1886d099255b423252ab813e4aaab16c2572d0957ce4388464a5574aac70884431c3e4dd6a7293d2a5573794b078e112be65cd4b9983cf07ba028c04092ab08ba374c6de8253062a58b2955cdbd0c0e110c1e28157062a4aac6eb825326e95cd6a0897212e1b1684711562d89b6102c4ce962d167557ceb0795f31c225c346f2973304a236f418a8dd326eb4dd4b805733acd65686ad78e20a557134c95595a0abe70944af98e10ac1f027cb0740b788860f140e992d5001a134415080b6ae63183c19156858cba15a438b968508c55cbe02588cb2e5b4f3c9794b3584a6)) (q (ReplayFast.packedGroup 6 0x2146334adfa81a4e0254ac05d08b20fc2546c43f239529cea72846494e34f749bb49158c16505a3fcc76f0f611a4e2b494550922105ca21464188725152210d10d251906e60dc81bd036a2b720dcca95037229ca092c33f065a2d2a042d33b010a0492153c07f181104966098bd7014e1fe48898641084210fc0928bb7008a2fcc8f5412588422f5c3208a710ff201fc21f86930d0a0b4415382df05522a340b4816f024a1d2c48a804300a201145d68bbd079200b401d803929822e8a48ad113054a0aa404793090312054426484e7177231846508c350c0a1c5c08d89150fc52a362108c4694e3222c6248b9f14e2310c3f58b9a94e3312462786930d0a0a9415193d904c20a543a58c3f0e2e059456c8ad1064e2b7a3fcc64117ae10843e688690d2e29c451a8c49176e05a402292f318651a5e0538bd683d3074c0f4464197ae10843208c4688431a5c5eb818b087e325454681550166300c2b484d1264204e400287f9222221bc2108885173a54a2604c02f2489300e98680a7176d2a3664a80a715192fe6443843f0ad20564268952910622e7630c8504951b2a346198aa517392a360c5843f006e2fe45db856902b213445468801110a072428081170916598a5fccc8b154b10fc0c591eb222621a43ec8887008a15a40ac84d1264254a428280090c3220c234bc2db05be04bc0d482dd05a22f5c34b8aa5186e4c340538bbc954b0b4416f82a3055200dc0bb80ef014e04aa34bc6970d0a2a940bd952f04c22e9e9ec85b8954b029c5524b0583a64f5a552c43f17f2062c16882df054a0a8c1548b05174e47ac3ec87f518062a940aa8dc91851300e0a98177026e02cc6144b0582ae095c552808716092ff643494e297f30c5462d4bb382f24fa2597c461015d2a36889911111d529c6623888b85b60b7c15282a902924ec4ace4085810a2f5a295c25f297d021699d8265014e222c59782d105be0a941518bb3018e046c3f5812517f24c340aa8c190a56300c18a8a71150a29fc04282ad06762ff454682972d892fe613280a7165e046c604864117f2302e022947e98131fac08d8c19087e01148d98a9317e74c240c48c9c97672ecc604808917e6302c61986411849302e9fa816918912fce5d98c0901120b6c15382df054a0a8c09781a917e64fd40ba8c1918be10fc0c5831516862c1410c825303fe315a5f9cbf3087e46cc9a94c0985b60b7c152803700722fcc6198c270a5630a41298641035230940c58baa97670a941548bb3011200dc5f98a5f27c606240a48b9a976715a403f815317662e6c268944309164f8c5f9803702ea598c60181171812302c435886d0fea1f449b794fc981715a434b86930d0a1a64a818465181610f49778c22981310ac8e7804328fd2ece15282a902d22fcc52f8189032605442738c34973715a45fc8c25146a527c01b886b022e212c9b69662965f2e6c21f8b2f176e515451a8b9d10d621a401b87f5222602244758169173d2cbe15282a30a564fd45d38b9d02c22ecc5978ba297674fd45ce852b174e05849788171173e44ec0c580b3062a511c4244b2f855a094c55b8b2f02e20c545cf4bab862a2c12445c0a704ca222c6048bab087e01145d991eb14be1f6c63787d127ea4bcc6154bb3854a0aa40c4818b0326310c6f48c709117029c132807f078e00ec9ec91cf02a6010c5d98417087e10f421d8b9b184630742d6860b17fa167ca0b941d183e306438491370ad2222c2824bb3814e2ecc60982dd05be029c01d807f078e473c031804304ca4f64a8291eb26a64c2404881892a2a1f444368a35193a05c462684db04ee4bbc6294c9d854a0aa46248de91939545601d807f078e473c021826527b24bcc6178169188d541601d807f078e473c02187db22261f4443492f3146a322c0bb8c2ea983185c34b868503be16e2a5fc2352df14fa63a0959ea677027c5eb52858506117c3058650a48b0a9c15483c9250919060b8864093f70bb419389fb113537a627381509bab05cc3204dc9806e04ac0774a9784da0222548c0b326411906270959c8a5705ec3a0826d2b3d14a60438a7c888f03c418180f683a3167496c41cd839a02dc70141cd88f6111c54b805d079238440e6862b0102541401f91cf0a52475ca71886910da1f440e8852b27d2388c70f84d129a244dc6e9452ba3ae538c43588871c3e379426887172cda14120e8c03f1b7a475ca71886b225601741e48601010202ec0d0958b005a461418981d1297d14a61e4808100ba07347088a97088e541401f91cf08b256e432e843d0c02185c31584a32cd6136c996933525a6119c2c3886b10e221cc54891871166201c8a1861d2cf61c2412885190a3e15640a985290a560fd425f9611230a5bcc138827b04fe0a44320861505d619fc2d982bb0622045c0e795150ef240ca295d14521fa4ac414c82d505c20efa294cdb70e223722223ca97039a3844ad880a3088e15e471085290146111c295927900ba1164ab783f48a63017422c83c90102569a295c52924f2538c4348861087a12d42988dbc8a53028c223862b24f2538c439880710d644ac01f805d08b20f2432e8601010202ec01685bb07ea14a42958dd502d62bc26ead27929c621ac8c38887087a37546eb8e2b1bd20964b424dd59baa49146f2532f843e01c2922c2592cf537566ea94d71b95) (q (ReplayFast.packedGroup 6 0x4f14a4a55138c2610d29aed35d1127064c265843f0ad21f6443588930126544ca9446198c3248fa90bc573242d5d362a2864cadff5bfc8c65459a72a516a629c4db078e01fc0bb84a318a6146cb0a85712866492a529c04514a51f8e88987e3011e1324a2c56e18fc24922a3bc1932dc121de02888770cc251daba5c445292a503425a842f2539588e251962281f3014422280f8ae93182c0b884e104ca47149be862897f310fc0c59321011e00243ec911310d22fe2ba3c43f1092208c889885510da4e3ca4a852508c90c0621c946283e707cc18057458a2212aaba1c6fd0ecd53fe30294feae6f0f0c9a35723887a1984a9451358102117c89a53c38b024f0aab3c18b08ce4f749c7497392e6559c735410b86360e9c0d581b1241a042c0a757118a2a0db43a456f98d464de49b3d367118d5b66b6c859d25cd5b66314859d0b225b62b54c7f522565aa290fc3152c4e074c90f9440a6c7181c9b156dd9f86064c739485b84ee216ab6bc3c9078e103ab67c3151f1d454633f9150ad9b16240ee56b18a7a4d2ab50c6950d1e13b25c6c887230e2e32b42c60503a6188c8fb824c8b1f00ac0ee86950d1e163cb5046818d2a1a04254566f820a150c0d6566587925992b36c19303163f02b32c44d08695966318965887d71dac01683eb0226131ab2cc7550ce222e44724fcda0660c547e6472182ea1c82b1dd147063a02ec2759338a6570f1c9ca932a90432084447539f89ce4a4499e81a318124e7ab08c43f11d628d2afdc5692a3a28d2afbd38f27ba084287bc4e72b165b2c87b545b8c16116c9695405909650128bed1e7267e05b48be96ce97fb516c5fe55f580a2317aa3bd3c528ed579eb7f94e2a6df012c9b755e5a0fe14e2aeec5072bab10bc96d55b184aa49f295ac56f169b113c23a4287850e440a506c4eb09d24942390c26d14191c7e583903286030c044a846758e3e19d43904ad9874a4ad2568c5f125612b263ce9196868f2b241978349068e2b62564cad115920d345a64ad1866e0cd4568519d88a611d25cac6a3233a4de25b4c32906860cec5a64b6596ce2d945ca8b68ab4f40bc12a8dcaaaf70b54173812a98bf296c9ee9308989f00d462f43e18872012cabd87db10da0f849c7846510ba1f540de806a87c3012c21c83e1096a4e042de87db10da44549c788cb08ca09c40c486330ab21494818902b105a313aabdd57b1bc9567e2f288caaaf7208c3e8957b2276405aabdc46100960f7403292f31e2655ec8148a5f27c606240c98f7f2522139c815557ba45a452aabbc5ad202d55be98493dd29d9545601a83fb00ae01f2904c18d24112d9e3a78b66aa0b0f1cabd52538452494a116c22d2ba911061e28440a8d7199ca35528182d24a0296ac3c525a94da605d9368856b1aa415a533589c64cd2a60c0532bed107617d841c9bd304446f4533981064ce29b8c42f26e152fe08d8c6e957702ec9b48abaa8ab127c9285447a2262ee2a21c0bb02d2139c0c4814aa81b01443ae845b01f3194c32682710b7a03e2a05c44922261f8c0029308a41346f42b18155023648229f8c3c52c7523ae43588eb10d107462c881d0a7d344ec91e8504a70715a408d936e81b321ac43691870fca1f4406c938300d14f5e23393cf25e94ec61fc9674a72f15a4a4f5131a26251ba5d6c04517594dbe21c93f0a677193451e920c80df01bc88fd11f03c94c2e34a868109594ab6200945ca4df128c915c03f298d48561fe945ca39f10048a551b189860b8c18e518b822205428bec05f017e0fbc0889156a21f0fb486bd46d255937a629e92ac9b9310fca314ca1a5da03ba64ed1af292914be3a7852e90b7547c42d86590b821804221863e820f041c84b4c958d6645f42dc4b97972a2d945b5cb95172d2d9e5b58b65172a2d9a5b5c77b0f061dd45b54b978f1e2e5a5cac7950efe2e525b3c77b0ee62d9a5cac78b17291a6616f8699098531c61c4918a98df058c98b4c678946481a630c4e102da146a322c64504265cfa59fc4eb167d317e1fd8057277230625a7cb4f26d5315e0b8826527b1314e9ec86270a3d109e307842700ae2d249b0847d07dd313e22d8650989b56fca1a4c4989ce020c1e4930a988f44341274c4384da2ce2475c7f5222623aa61fc56f2be930de24f8488986b01849584c33a21e04da615c1a10aa530a627184e5085e116c3ae941d0c9a1cbc9cb4c2780fe55cc612d2150a71308e1368c1f8e6e507260ec57328b930669438b48982715bc26d874102f21472604c16f2a491636107858d0bb52ee60c5938e971b49bc3114b4f82f202ecb6e933e95a70c2435687af0dc90ad617780cf05692b2eab88652957712ac05d812301062b2c55d914f00664934569812105d6076401686b910752b4e25580bb229e4ba4ae584a908fe2d3a565c67d2dad2aee34c868509510d0655d834115a62b241948aca95a70cec1978ad296c72ee45674b6196c630245b08783171930263c0879916d92d8e3ca87930ef62d8a601cde71b3e05746db4bf397e6433c2ad90b297e715742b090a8977b435c8558567218d2ee6197834715ad2ede42488531046444c3ea886d175b023cb5892f49747027c6f2453f89b64a748d8883c8a730f1ca0b44858a7e14e421a410d8e6a5072062c485021a03125cfc03928152e7635786e490431ff4410922a9737) (ReplayFast.packedGroup 6 0x4a2ab2c6052e7955661dd87b2aa6f199c533450f8a26143c28b9210a9ff182ca9e450b8942142aa5bc567296d520e99a80e6a73b104ca4e532b8c1615e44608580a64b0e543d68355077d1ffe35082c10ffe1b52371c3090dc54bfe18487af17394bde1cd920c85631a9c19f82b091d31abc18748e786ca56021b7c36f21f521fe2968393058223a443f88e6a3071ac4aac515f8282025c0d551338226520a886c0ff023d03a623e80e88e3b0d849ce46778cee1c7287fd743232e18a281ac2532e013abe07880f5057a060a64fc43f087a36625d3c51309512e5e28884a890cf181c221886696df046c580c0b326492bfe10f8b2a95fb1804225886695f7095c40ec1d30c0a44ec426913310a20ccca7f47c58bc6285a1b1c08517ae02ac640413384aa074c3e283630f821f6440e808f02665102571cb67172e2dba556c05d08b2563a4f6c085190126be02282772841251e2af95388d134434a4845898c0a4f222c3c847001e0fe4945861307b611f49284363a256074c9c58135801a04d4a2040e78b524caa02ac05521fd036e1eb84aa80e72b9455685e915c5015603983032b8e015203bc07715e6251c578407780ee2c043c68afc80ef1e4c4d740758e0e20ea02ac30322ce036c0738eaf00ee4bdc35d807306c60d9c15183b500aa01e42fe96c92cbe4934107918307b618a4b38405580e60d441b2830322ce036c97b807500ee3abc07380a313da01e41da91670d76161c02a82912a6e16142c482168b0f1aec1b1836506a20d9c8bb965f0d9a1b2c2a88689154e2c9c64f407586062bfc18181292aca40d435d807306c60d941b38303057a2bec09580750b0e2e9c2c0857f2dca5ccc8af84db25a616e41e6858925fd2e9e20384030259161eadd86290a3e160420384030b0e16da344c6cb0d125b245938ba72d3216ca57dc07306ca0c0cab2836706c61aec97b9035057a5c0c57d812aae075b948a5953b2ce359c409656eb82b236d412a8dc4ad5b0f1c31485b8ad3356ecb8d8fcd2c535b94a9d5569a7b21c840965565877601caa9bc3db0b6d2e9e3908ba6aa370e6c16253cda79a3682a51c6ff225d4f5e6dc8df502ba3682345c68b09594bdeb568072a33311542065193887e4f5a8c1c4332a35457e218851ea06b0c0c07581289f9b38b40ac8fb09807464c6d34af9925624d44a6893d128a1a8457c4bf3926224cc0164bbd95d21a845794b318c6a50c257cc77d15f12bfe03b812a95eb080cb8949c195ae270457a4af98da2237cab44ad595aa2bb60b2902e95ab40bc0ab8fba94c7409c0b3815f1dd928065f98bbc93830cdc55f406180c2115cb1449af8f122bfa4a3c78715f124860ac8e6280e72bb4039491f923e300a039c04d00e51b5e49f8921086626bc3149565128d1756101971305f61a8436b40738d7601ca160c52d0201051614a93f480e70c0c095829505820c0c16381450baa4cfc531915f014e270406d80a313da01cc55e8a0095875a4c1f784570b7501ce11a80db05465b242ca90bd00e602b40f88423107654dc28d851f0f5a1bd42ab857e957b5a646e14a0185222b5456182431579175618182c701b6298c0a285d529364bdc0538a0100e624ccbaa4afb815a1602389c713203e40ba389c7130e22418a57ccb010f262bd255acab51f06056481a4ae795c62b545728ae70ef63f322eac30322be175411a812a8bab0b042ea96c9192517562ea830322be0a8c45181d9058e298c0a292f700e60a5414892ff1597248c49582431249175618183b7058e036c53181450256028c05385d4956b05940ab8fb885831784aae82c09177279449842c186060b0457c45d58e9a277a160c297117617541608ab501ce17844e08b270b0a0f6c2d84ab58606528a2eac29706061754a518b268bab22ec1818af91596166407182c101b60a442f089c105461b2c85e851f0e6a526c1708ab50baa176257cc6bb058d2b2e14b830301c6528c5658af9164d2b2e4f28aca95f322ec2cc80e70582036c14885e113820a8c55a85d513e21762565c943231e24722eac5d50c16115c8bb8652956b1b2c2cc8291052a54348b8860b05c2526c46090ff2e062cc4244869b0e461d645654ab1956a2be455885e315652be62f48af8956b2ad457e85e515f527b61cc8b28935f460c4d789ed066a251a8bbc6c90736597a594c74d035128061cc8a0113bd2bb603c90fe95d7095c6f0491f923e36740af8da8923f056c8cc48bb8606552a3a6d6eb029105161818395028a5d648af414789fa13ec5134145872a0c0c1518aed15d60c743438145249a484a0a2c29122ee0c0c1ca831d16522bb45759147028a19fc16380e713e2080415186872dce1c0c347909b112e051c3a689c125fe085c211851f0ca65d5c1818b9f08460a8cb7389c10ca6175c2f782950256019448f975b2eba1a7cbaf88bb13095d7e27e8e1eaebb28ac53289ad14aa26fc27e8635069a40dabadca2d131e298435088ba923f247c49a8949128a1a9445d4aedaeb2298a575d75b072a2bac8fd914695d71094215963a95570e5418e4aa7954e2aac575852d15ed2aae293852515d92a9e5548aa70a462aaa919c6fb24650f86747902107c234aabadc303072a0b1cbacc67f06395d5e2f085d68e9b07643a6575583e2552a97fc0e725fd5d4e0cb93deaea3141c3e6574f9196))))) (q (q (q (ReplayFast.packedGroup 6 0x1094ac790bd0d96561a1e9c45308b210321d2c7350b42450a0d7c363035e1bd436481fd007a00cc0fc8039002e00442cc85ad0b42189431386b329e219245648acd0992563c274847f07a6483497b83a503f2189c14c43d38e121cdc39a87a1030a1054122c3412056378448f83c31bce36dc6cf83d30a8e4a3c94487f3092209142928b46959b10d492b845108192b2637a86c9007a00e40098ac9232e50243b792b30e6e1cd43d096792f1e061448f8341156237aa324c6c92946571c8cc8434835f07e43138649159a1e840d78ad9053106be566879f0072517434686490dea1b240fe81f90b32168431286270d6606ba566c6490dea1b240fe81f90b32168431286270d660b1416d81af835e53c2324c6f50072005c00885990c4a1acc242864908b61d943ae8475282a1a360428bd28c9318940fc85990b42189c359868d15922c9c324915b07365e5a564c79d14860b4c8ad468d8d92005c008868d0caa528c21a46498ec21e8439a87370c4a005c0088485007216846f5967703fa00f401c8627030e0d020d7c6f50d9200f401c801303be06bc564919728121dbc95987710e6e1cd43d096792f1e061448f8b272f3506be01e8039002e00440ef97990ee21cdc39a875f0f421e74bce8649112e10d42748185123e2b941a08acd00e606babcec1df164e0a6432384e9030a105448f979b95ca0d040d78accaf331bd4a0a951b2f2f0e9414c579585c2176c51e57938022003c22b83ef09064bbaa0ad41b002e0044364876929465052ac7c6cd0df2563a2eec66715bd162e2ed85dd0b161d9422d8652af2316dc12f85b0af1f0b843af85d8af130fe49455237a376556a221c443246d21161798845248d5e0637a86ab0f3a1d12951c51725455dee0679780ac0b1e34bc455d38df61d2a091d5d3004e048ab01d77b1bcd089eb01822680a7020c0299604af1b029405b4c2b89ce1174615578b825e0c5abc4c4f70ce9491e3c783b28e3b189c923414182820e7c38e41f386e207ca1c2c38507655e1e2f481e3035d5e161028224af07136c28e409b80420044077405980b2026abc0c2ef12d90e3606880cd11f503f607e838caeff1b2c10982eaaefb19341098652964b2de459285e516ed5dee0b181651b3d5de62c685db079a00b2316c4cb087e15a444994510c5e18b404988990a655dde21f88eb08d15dd6305864ca45f1274252922e87ab181412a83d4956f0ccc55b57698c16117ca38883b217a44d2b14d76922694c163a09304a773597c9365305aa764c14b1444df8e72316a218cb490936128402b83fb006a109421884df2ee249149dc869aaee7126cae2d0bd2b895dc636686cb07d95dbe85e849b20fe4b4abb6c2d705a606c2bb5c0d105652d3e01f84a3169d5da626e8431084a0742a92c1752a495d9e26d85710a7e1462bb2c4e929e15d8ebad8628aec3181412a861eaebf0cfc4e84b9585e22e52baec7230e5e20eabadc72b0e7a20eaaeac41f0c39532635b82c681af02cc268849124d6212442791110fce44f406b53e9806e05a49aa467782de09849ec45478c521c249f442c38a8e5322071c0e30585125643a88650cee1252abbc399036153e621f808f27ba28d29f9c4910a022224411926a913f221c418889f0a094d561328088a34f139c0a55163809601b42f29380a273046c8c94133816604ca818c55b099644e2816d13d10de49da7eac27704aa4d5262dcc5b1eff409c06c8d2b014e379262ec45b10925754b384c5b815637925d1c0a31a55283629982710e9e194a1f0c05707fe01f206cd75b205215a406c902d07c23f5410f8ba31d1e4ecc9e7946e87c30f84817975d2aed0f86bb080d9205a5d6c814975d202e379403f83c70cce470443687d117463a3c0228aa518be299c9798f7f20563f547898455273d0366bae901727e65d6c814856907c23c4c08d80d926de408206cc3e11e26046cbad902902c6469c7ea85691bca5d7480b83f92ae61ae424584ad08fa4a2ca4e90311d1e538c02280d887c35d7480b83e107f2283421f843d1d1e53e48184a0d87c25d6c81485692eba405c62e8c5b141a11a4a71866920624ec48194a0daeba405c6f2975b2052317462d88692226027c7478045154a023c7bf8189141a4a421f0d75b205215a46f2806520420f8421c846510d6458c43451a7aeba169c80b5163878a4e2c302916309a240ac8d38f7eaeb75d7480b8de500765d7c12893f52a5a3c4c7bf930d2eb55d7ebb1902d1bca0194bb293f52ebe3c4c0938a8182362a02bb2cde52eca099481757659bca5d6cbb1902d0cce5d846f2975d202e10fc022956f08ce40ac43684550fa2314c9798f12aec75d846f2975d202e167c817807f18ba0fe4ab986b918b6126c2c990bd26fe40c432e91f11e2600ec04f8e8f008a4c34ab78f7f205605c4a968c4926e209442ac95e6aec33794032809f07c15d7e33586670cc240cc817810d20615d766f28bb72eb7027c7474bb7808a10fc5db913aa80709dca015759887e5372babc75d20555d5605d8169006e5012b9ec4830a8a13b2b8dd38f27ba2572b89c2f307655c0e1b483bead3346dc94a56719092208c283886d0ab20842947d28f24bd597e05e803d02f20af424e80f6ab8f113c2718434ab1f120ca785305885e4c149a05403808a500c3ed94908a1f117c28755818206) (ReplayFast.packedGroup 6 0x38e00b808912b6038c47d88e712a62b3447bc8f706520cb44d848f793360cdc50548e791ce06ec4cd833711ee282a4adc95b13360cbc4e4495b86520c9c4c9495392a60ca44af48fb92020ca447c48e7837a06ec4fe40fda066029c00b829505220a5c04488e701fa2b9c3a4971102ee468447d832f12a6268c0de88f891f7256c4f081bd11f903f600b8089206623ec07e899713de279c30d8253202103f681980fd164523ee3a4971112aa05dc4e78957234206f447d4b239362090c4e140fd866e26444d489791326254c101955501c626b407e88f891cf005c04488e7246e54b43a48b0795ce264c4ea8337138d2b9e5738997069227ba573c32f066626c207ec6bf05f6107407e88d0959b1d244a8817123752af63a486b702ee0b2a54ec5692eed233e39f851e8fe310b41319762844f0bec11347ab87920f1c20446f99416275419389ee8c4b4bb407a455d878e41722a8c45d01021394a89446f84aa5542236c121254908be117957c882b03fc17e88cf0da90f4e8e68a9c85bb015cb6d42a990d2444c122c27728f5084e04184e125dd07f6341970683f300a40a5835d02a106ce0c29306835f1464076851c830b0aa406194f081af00e401e81b3035e1cdc0c381af030a1eac55e8737036600f40fc803901ae1b2c5ee8bc71796059c55840d7835e18942d681b304260d8c008801708da11bc21a8737007a00e437c891f1c3e37cc6d38de501ae36f20c2c6270c4a16b40d9821306c6004400b846d08de10d4ac784c908e606bc391873703fa00f401c87092d0653c457386f908fe06148aa8244835f06cc01e80390b5a168438481af17c638b45f38dad1bf23904248855d1c6a2b9c23641af88da0b740d9803d0072005c00885ad0c4a0d8c0d7844f15ce10d42a88bdd178e2f3427381890fe62f220d7c1b3007216b40d78bdd082a2f320d7c6250b4216b40d98363160e11b40d7803d0072005c00883d31b4237dc6fa8b23086a2b3437c87f096471144226950d1bfa2e3c6f74acd806616b401c8caf007a3684312836308da005c00884350df236e405980a52d3236221e9c1b306c611b416e81af007a00e45a383d32b1e105471580a5180605fc0d58aa6882b0f4c2128b07007a00e400b80110c4a189c384913b109e44f459191f925c612446d543d3960e11b410981b3035e00cc01c8017002216b42d086250e1210d4566966507a654345e28b2308292d1e1b186f9168d2f167158e31171e381220ad13b1092213c42a913d23f210525a3c46d04260044312801708de10d2591c03d0072058c6d3455d89961574a664b07807238a2573c0170022189457346f98df25d92564c43b2b250b760d982dd0af5195658385d68a6f2f74a258bc688db084c01985ad074b168420942dd842600cc00b8011001e16b42d0862506c62b24209846d086a103c29b83f4842706cc01e81f90072005c008800f0b32168431283a5157a084c5a38b2305a20b745218b270caa45c421a853707dd2c8e01c81f9007a06cc1d28abd04262d1c2d08ac91645084e0fc8abd074a06cc01e803904262d1e39b87a9030e01cc286d60302ca05846d4421384260e942ac81b3007216b4384850d06c62d1c6f88e131c2a124426594cc8a1b2af40d7803d006600e42d685a10c4a36946d08ca9178a44ec28688491b462c1c42a95a51b612d1e0fc8abd035e16642d086250a1a2c1c2eb8b23a2862c9a583c451098f5df48b8864c84270e940d98b070c4e07e41d28abd010a1eb43d48b27053216642d094390426131c8b84b0788c215da573d5c7089e50cca78450d8022003c3129665089a1432572c491299649aa1d2c3a515792b6636586c7164d131e008862524ae51cc263468da2c6232a263c0110c4a5e4c92b86f929e110567038e392a3e364a1f4c7ab0dc50e960d981fd007a16b42d086250c4e1acc25583a50d8e1b9c8a1894b05ae0b4439b872329e20fa420a9027098e59fc82244c7968a2d4419d8b58882b005c008801308ea571c212844d098e12221f4c039007a16b40d984ab1be60fa46d384910ad22dc21d2c03d0b5a06cc25581f9074a10543464ac98d96005c00885990b42189432a84352866138ca78468d807216b46f9450dab1e0fba20ac03d007210546d3445389ca53c220ac49107d306cc01c8e1e874b2c8c5b985e916e906ce39487410e6a07e420a83a5157a2c9c36585990d6616b401c85a10a1a114c34690bd0022189400b84350caa0fa495181b31be237dc6ff85610cd62de2229c475089a1144a8641b383f210541d28abd164e1b2c28684530e521d040198039002e004400985990b421894359868d217a10d428d865509160f4442488551592495c95882e705c20c749be81b31b7a38846c78b071bc92b262de8e11196a4e047014abd8b4200e471143e98d9600e400985990b420fa4244868d29e10fa61f49437098d14362868453006600e4057450d8a2a005c00886252532105439a8741035e07e401c80130b421134228950d22862c9c2869155157a2b9a286c5150a1a1d049be464985d206c2229c415002e00443128649233a114c94c46498e6a16848a1841503f200e4324845f08b254345938e228c931cd42d09143082a07e401c80170022166431286b3086a1a3485e86cb164e2f9a20ac6b30c4a16842d6801100660d8c007859929d6)) (q (ReplayFast.packedGroup 6 0x26a457580ab014e103450e4aeb95d637ea805c335052a0a5c7e8c3cd078e00ac00b812d0b620afc0ff4fab81de12ba2edc2d50bb5275e4e889d30ef6275a7d0d027062a3e1a7bcc1311ef53ad64fa85f717892f765ee8bc49bfb37f45308797148d2e5e35a8b969d1329943bc8a609bfb1e2c3c88a449b6f14ec2604c73885a0f3421183c92f29179e12189e681fb03f42f38a5494a31b2437a883a85630bb41584955848627aa2aec6ad0b6d0cd61b1842d01c6157475a8db70c5254144aa8dfd079653c4744833492ab0f241e685d7078e3194639895518e90cd62ae80e31b6e541419a89c58056005c8b98633a33607fa19ac42d01c6157475a8db70c521bec1e483cd0bae37f421583c7005232247bc8bd314a23e8453289f30bc6406c8388335065e5b3c319894d13ae05444e283a328513e863bd8fa113d60a3412189be94a329343bd8a509f430f1c3bd8631131a17948384f7981c615746db8c89085a18a437d8a5514ba279c3bf8a0304860a444de4db7879a0f1cbc886270d5a36da2f3c5e713153ce683882771d413cae4de89bf0f0e270a75ac55d22863ad2772ca210bd2260a75ac3c90aba37f41b18423085a51c475a8e89098d3ad6071842d1b6e18a2744c42d079a009421192bf0dea46226fec55d01c610b41e384231bfa31cc744947118e93a261e383c918ca1b2c4aac5c10cbe292a2aec0e30aba25546fec3630fe1255621682630c521b1c364895518d32f4c52e8a550efe280a4aac263078e005c1b6808917991576071842d078e108c6a2855d05b20b9436386c918d251c463a866314ba29543bf83bf140515761e38d4506c610b42d080e30aba3f6c8138df104ca3a24314455d9a8a168407183c712aa09946f08eb50aba0a5452c8bc514065554baf455d878e10b421186631bfa0a545e285ef0ab93ad60718d450c4e2552753c6f517a525561b1842d0b420f2c314919f0df61bd47538eb51352279c194832f140625544e84eb5885a18a41e5919f0dea108c3318eb50ca65dd42f7829117a53ad621686290b420f1c7f28e8984a63a242fb899c9d4f10b41e384230792378480a80a7245a027c50e8e8b0cc603e480e4e898796322437a919e9cef15ac2b690469b6f0a545e2cbc514b229543c58a028f131e245228a470f0e29026d4c94912821e1c4a247898f1229643c98a608f131e343c48a549b472854511878d1439356e37a8bd314ba1dfc52a4d458156321a644c9b513521dec4d64c87878e37ca5e9cbd30f061e545324be397c61e0c3c78a6897c729743bc8a5897bb17dc50e4bd3941e1dec5034bc5978a282c3c38a06978b1e543c78a60975b1e5452249a58bca26925c7c7f522565bf25a3c31502752b3649e847312652496b2991a5037a4a6a0fcc42b03f1207688988552d751fce05696d68abb0a2c32840fd8bc617944c640e39c52038c055855d0fe6027c8618017014e356c40e8089124a03f48194925967205d40b789251e8503f605580e30fe6430c2ae83c9014e20741e3825701f92076128825d04c23fdc40e903292a742e495390be8fe7157405580e3013e3b041e482650fe6321c6449081085a0f3401284230c521acc8f287470dea03e489d90c51092444c9bb47f3802e022407180ab0aba1c84621816f1e8642e47d5926b0fe6213c0c587e71d824ae49114925a6e63efc9868ed691f71f64a0287da91cf272419989da81c70f1c00b80e326aa029c132809f11ce351475388fb1e564c3408d8f952a5a4e5c83348fba7ea05a483393e31f29239e071809f04ca029c1e488e71d6a3374025913b10a6208c3ea886d25e6540c72f93f51dad239e05383c9087e239c6a9913b1092214c41191130faa21b45d648e7814e44ec0288c5f0856108c4248853104659c488987d510da35dc9c78211037a52b2071c3c70792027c0718b9f014e239c8218d451d4e23ec0b881771f2a4c3479548fb9a8a3a9c83388fb2a0605a44368f2b0fa25bb2473c8e72066038c5cf8153013e0f244a989250d262b34591d4e514692b362b481531dca3ad472f92312a0605a44358e77110e514a4a9c0e3014e2e7c04f83c902e205dc4a98eb519ba58c472f49538792254c6a98d0f157b46cc5dc49538792302c89d811b10923beca238f38924b0f242158423212a3b5c0288c5f21ca59c489d48e781c62e7c0a980a7013e0f1ca92952f181223ec4738ed71ade3d5c9868fbe91cf1a4c77d96111cbd038e04f83c7002e029c0718261167202240a9817502de23ec47389250d2643b412a900a924b3d9c12a8f0e91cf029c071826111cd23ee83a8d451d4e419c5528f9491cf11841e383c901f9038e81980e304a6095c80840e38792118405380e3078e03f6205899c81c7038c819842d078e108c128828b010e426c32988e71282249407e894c91cf0944145829501c6426c4739033014e027c1e383c90382070c0db88fb208635147538439152523ee47d881d214e57dc77248fb9fde57dc74448e7884610b43299033078e280c4dc8a0f01fb18d483b9013103a43d2071d033013e10ac1e3802901fa038c1288087029e239c47d892f02ae3f447ca881d1ef123ee195832d064e2524493895123760c0c48d81bb11e1239e014842b029e0f244ed892b02ae070c0db8fa12bee39da071c0170112038c4cb89db06860cec4f78abd138d) (q (ReplayFast.packedGroup 6 0x10ac0a583c7150e1de43cb89c7019623f22f3c9c50d5613e46ad82bf02a608fc19a842d078e108c3a4874324021bec1bb826127ad13e66ad89c5057e054c00b802909f10d166ad89c5057e054c00b8029068a13e607b88e901dd0d1611f84f9068a272450589c5057e054c19a80e3079a0f1c1e58e770e260dec8b086af13ee13f42f344f9938a0afc0a9833508561aac37a8a510e860b44b5b4345938a0afc0a9833508560f1c00b80291ab637d4474851f01ee0d1415f8153002e356c01489c51bea23a407b842b0a3e0f1c4ea8a2d067a03447888f2109f2291c18d89569beb37d415f8153138a356c00b802901de39dc19a83c7068b0d1482c4e7788560f1c1e5851f0d5e12ba1a2c2bf068a356c0a9823f078e407c1c08261279937d615f81c1122d1e463c88a590f32291a3c8c78f0f2229026add2ed138b08fc0718bc5138a2f4e1b186b314a1271611f80e317a6280c071823f17a62714071823f17a6295218dc42b0052053c18d814a9a8b3a243c5877f14d127163bf8a5c92cb07ec16546b58d6a0f1c1e584a892af0f1c0a9801727ae22b613080888f2f0cac7bc477992ae03444b2435b8d6e1bec1ad87448bcf034479042bf915a0afc3bc85e7047e038c4e28bc50f2a1e5c28a8a40938b22b415f87790bce038c6a28515138a29126a2c8ad1a8932565e280e293470f341e394fa915b268c15f87790bce0cd407188ad0a2a5e043c2c7850f321e0c52448ad857e08fc19a80e3079a0f1c45686ad0f1e32524d1c2bf01c6268c456878f047e0cd41e683c70d5a32565ee85b08c6700ac00b8632975b27145d68a40938b1e643cb8a548f0b29743c28a4093471b1c3bc83cd07961dce39f82d1224916e61e683c72cc10afe11f833501c60f341e382bf0b7204b43598eb4857f1de42f3823f066a038c15f87730a2a1acc3a289fd0dea2236507878114051dce11f833501c6282c1e390590e22405a15fc25b0bce1de40b9823f066a038c1e683c7111a1dcc15f8eb50b611dce50580e30056005c1bc81ff2336281c3b99107141d22361e683c716fe0dcc83b47798bce08fc19a80e30056005c3bc888d14161d241b98375134607fc359919b0e863a9c50149a3847e22345058335078e3252446c335111a1df44d1488d81c61c2411f8bc501c60cd41e387130e1208fc446825b1389223675a80e28ef30cd407183c70ef21c4c6ad89a304b622326dbc3cb079236da6adc3c701c60cd4389878f0e1208fc6ad8bdd1fa1356e8cd89a381c61c244d14779847e0cd407187791bea1acc6ad87429beb1de46a2c9a301c52e6e1e683c703c627544d4c6bb0b71268e11f8bc48ef31de445649418d5e12a2456c335079a0f1c35685b10bee288a446c3350efb0f341e386ad0b711de62f383350e921aac1b98375079a0f1c2d885b90bf256322f3c23f066a038c49785e70efa25143bc87910f0a25244a686ab0dea1d0a3bcc77d128a1de497689268ef324f43be89450bce08fc497833501c610b41e380170796108c01482ab128223c4077877912921d2435584b10e8650b449a92010df6253406783770f063c9c7908eeb04a21344282888d0c0a22b23bcc2ab0efa25142f3823f125e0cd407183cd078e0f2c38487790e2625341bd905922c21c3c3578f21019e24d24a0c77d128a08fc49780e3121225243c789408efb08fc497877d01c5179e11f892f01c6179c4a2877d8f2a25022f3c23f125e038c2f3893d0f3225022f3c23f125e176c48488f10a2224d4014801701e20f1c9768927019e3c7a2edc0e308560f1c00b83cb0052252428f878b128a23a497686af1f550dae52a8a5d0ee629621aac77d14a908fe2ed823f06aa0a5414b89a9078e005c1e4898b217241dc4e88df303c602240ba8fd90156029c7ed8d132e5e3bfa1aac23f0bb60cd414a89a9052226f414b898b06aa0bfc1df83950bcd0d564d483c720ee27440f18fe304ae3f4a11fcd45047e0cd4071842d078e108c5cd901328e20d54355883b0dea41321aac23f01c60cd41e39013214e0d9c211842d28e22e6c2ed842b079a0f2c0148f3906d60d541b6873f20ee31cc0a78e770b020f1c4d1893d2dd637d279cc29501c60cd41e39013214e08fc3a4842d002e108c79c971113462bac04f952d052248dc329941b0d66235a4d1c9a30f2626b21b3c367227d08fe19a80e3078e08fc17f904f2026429c85c83bea09f08fc976823f066a038c14a89a5209e42e61b28f38847f351411f504f878e02ac5754ae7815637ca11fd04f1e72176c07183c7047e19a45738369134a09547ed9077846e5632573c0e3047e19a482790270e222754530877b14d20a5484d8ae6847f0a540718335209e176c4d2823f20ed429e216842321030e5cb68423f878e00ac00b823f077207fc81782531fc541de19a83c701c6404c82789a5084610b479c82911e56194c121839b077e0d4c4f5878713dd41c68ba8650a09f0c2435686e4a09b0a44329504386120e6ca1d8768a027404c334865b209d404e826866320e5402e12d85b89e73321c639c017052a02224d2c9b112f326b43c389a88637150c18d45db852a0a5c805833501c60f341e383c90522404c82180a501562bac4bc89910bb6175c4d28f388bb710b41e68423079231cc32885db077d410e82186650cd2412a821d06f0cd64132809c3c70792) (ReplayFast.packedGroup 6 0x267419489dc9337287421684230d9651c4b648ca50c6228624c9c3250d660c9c19d89dd133a189cae9478b8da61a844aa8a10863f0ea43b882fb0d9e28741e6802b002e0f2c00f80290e12107447e87b3118e234441387c90f2227743809161120e1ae44e58a11067e2684bc3878b070e26745f9896306ba0c7a4c5c3c707961ae45d349898d5625e652882d12a6925b615186b70d351bc6378838f079a0f24598875512da26e24b8c33b132d0bd6193889b204e40bc41f865d05e925be4f9832913691e4e1c4838313e512c607684b08ef32eb44fe8a070f26280a389c7130ef125b631586310bbe27fa3c0c3cd07961ccc3c0869a92af005c014893501e2247a3c0c42b00521bec392814f13bd0d561aa87810ef629121aac355148125561e383cb172d12c61e383cb0a2e12c207ec3cd079603f436585d70d6645a24a0c77b0f2629222ebc3cd0792242c2eb493d878e0f2c35e84a8921307ec4844797885a4e3431440fd81fa262452585e914991be63cb86f8921710b400b8025003e108c01483c92efa5de43264909879a0f1c4d44907879a0f2c151960e911b24044e48a0713f222344fb48e793360cfc4c947978f2e239a47ec6c70d921eca474cd6b1ae635049538cf28bf32954518890f13a2223451441f58bf207d245fc42b0796108c1e484c1098a04442a9488d819e1052433c2fd0da9157631d9430857f0afc0858a0a866b042c19a8a6883eb10b41e683c70aba1ab40fa86290b6120960c993aa8667042c3b88a2113ba272c1998b948fe3149451c47cb85f61f2a3cbc33f065a271a166c2f30f2e210c3c882cd13d61f2e112918108391e461798790859b0bcc1668205248e0cb44f147979192204c20e8225040a29323c8c383065a491a3c7c383065a0eca2aec3cd078e15723c6c1df17350dae16f836a80eb0e6c03a47138ab21c4a236c0b908d91e2e354976a8f0b17a457a477784c65502177c2ef23591dd61e288668ee7015c561476d8f062daa374c4db187d1afe2279216850b00dcae6405b80b6494a116c28504590fa635583e88587120c161410b8e12042a349d68314f118ce222940c8bcf1154996453f84ae5ae227cc4572d2d125e3528496871b1974aef436b85ae5a4219bc5710a7d0c6e0b1869284f30554905414782ca5702085c0e3028e042c3c4413180f2102a085c1470ee60cd4071838d073636dc19b86bf0f0e28c42f389d106d650a44f38da9063631cc14e8131121e0bf407f81b512de1db42a1862b0216022c14182971e56262c1018278826313e44b781311b79179e2f383c7079218cc239840a8c67038c19b87870c66243c03c85e68c670cdc17885e701c60cd40a3838d0f0e1dcc1cd8633077e0c943748827118e50ac2f0842d08560f1c01283c929d602b420446e9878e25b4bbd80c7019628a4b608da88c670cdc07181470f0e1dcc17f83b913a2316c1a4829513490cde07181470c663cac52a8335071a1dcc21683368c670a443b945e7828e179c52a80e3066a0e343b9842d05223cac19bc29512f218a430d833712aa0e6c380832306a60c6a19bd09b205e0cdc4f545e781c61e1c50e438d94ca1e1c52e4147828e0c3c19a8a250ee610b421183c9052241c4821414781c6368c3b9830901c60cd41c6836307361b1c216842b0796108c1e481470dd2526437285f50cfe546c3b4854f0ca20414b5f41478ee60c245ce80e3028e179c2fb91728bcf273c3c689d0828f0aac3b9830901c60cd41c686c707360efc1b187f10856005c014851901ea179c513890b1482033c3ba8147127a5c0c319877c8eeb3d4c33285f71ea1179e1558017005203d43c68a290bce243a3b9c2bf01c61dcc4fe878d14051dce64a82bf061e27d22f3c4f7019e3d122edc3c707961abc258438d94ba1e34524434d869a248c19c8996869b0d3419b892a86d70bfc1ca8351077d0cd619a80e30e9e0e341b54075885a10ac172839500e913f61e383cb117d0e363bd877514c10cd6071838d15a60cd21c6c38d0eea1ddc520438d94b21e045234335857e038c505877514050afe1d480e3178a0afc071879114460c3e2fb8334857f038c3c882bf071a13f4071878f07520f341e583c923361ab48ba830f17c628a44c5890f149636dc8b086a505e61b0c1028a3113ce03fc14e8383065a1f2c41291ad13a22f748b944fd878e0f2c35784fd0bb612a227ec3c70796144c4a042bf81c61e2c15f84fd0bce070448845e782a6038c27e8dfd1a8a0c6c3c584f9036e25c227ec153002e00a427e88e925da03da27ec153002e00a465044f9874e59ba15fc2bf07190cd61e383c908e6102215fc33502a639dc15f80e30f1e13e427e8a2889f3054c73b8f44866b0cd4976838d81c60ea45e2433582a6038c1d483351cee2f1219ac0e30f1e0afc19a4345871a27340658906866b28a406889d0857f0f1c255423f81c60d142f38be3057e054c4e285e709f239dc6ad823f066a038c1e38a0b139241643878f210196034448088e913ed179e1a2823f01c6179c3cb87138f0a22322f3c5e7138a1b1c1e683cb0ee6179c28889c512121aac27c8d5b057e054c11f833508560f1c01487450df6053c47e89570e2644924abcf1102ae3baa389c153005210ac0a78713013e46ea47ecda11bc2056c6dc4797868a08fc07187798f0a27f2389c1530052)))) (q (q (ReplayFast.packedGroup 6 0x1d2c3758409081615e42f0807b0146148403287930856029c14c81832b7e04bc0d1830f11c620e43ab89f312de0c5a187c8c910260c3c179822504020a2431586d90b610c3e4c682f70db103f61518055078e0f24bae82d92a9616840fb840d01fa029cb8642ed80aa0f1c1e482ed08150bbe32e972e85db0bb428a8055026210ac00b8423005201ec35a85810af203d4187818121f65634177815123c60a94bae85b885df0bb40a085150b021eb401480550262005c35a80f500f60bbc187c3750e6e1ffa177c1890af215641e4818121f606844208e8f204e57dc81042ed80aa04c41e3801700520f2438d852701de0c3c37d9745126a249c49788f10d520cf417682ef019e20ac3e3878b00ca06ec886891b2d6224da187c5270e621c6c5e98055085a0f1c00b842300520f240779745068a0c3c07187270e461c94324852d123e0224053828b15aa48b4329865d02ae3be2187c0550e362f4c1878c688c931c9c3928a631e7914b650181c1121d149e1b1871b17a6211443f8bd300aa10b421183c90a4e5df4a30864c8a4f0f2402a83c708160f34473871b078e1acc293873720160dda293c029002e015403c80ef0d6620ec29382e50d9a01ec3b8884511ce1c6c2ac8bd312160944313871d0146192429687ab204e318caf3902e9217005c04488411795239e39888e701c60a941e683cb06460c84172873291cf0a94422871b17a631a2398c42b0052053c473835f26f9192639885710c9220ea473c42b2b3a00a41e683cb11ce242c399937c921710ac014814b11ce005c044814f073e156402a870905d2242c05781b100f215c40778536921701541e383c91085239e215959d0052053c37d88450e362f4c43fcc6901c5211636386ab10751c6e21580290e36599c0a7471b8f5a0a541b18bd300aa211438d87410b011c6e3d6871b052a038c216842b079a009421189d7191221fc2c0857f23c64afa43fd233052a10b400b8089079a009421183c9246e556c05182d9245a4afc91c832f1255211614b87fe9087028c205484192b6276c4b889c6907f0f341e583630e651ffeac685b88fe30d1478981651e891eae19e89270656271a19ec33d064e24aa3c5c3c9078e102a098c3c7079204c23c1c7ab00a91de621584230eb615323aac3cd07965d74399826e838b1d5450581c513911d563aa89d5067626c23aac34311cd1c6e014842b0d8e1aac1e683cb0d361bec0a78025085a108c95f975b052231cc14a89df1595177e21684231806480428645db825a268cac642db82de2a5a03ac2db00e916c65328a07135a27ac3c983290eaa46e4b89452d940e27dc4fc8a0f12be2c5c3ff4527878e50920f9c1f314c10d561aa8a651282297227dc7790f6e038a1c2c38514921fc44bb4385870a25ac2918966870b149c2968a2e869322fc2a6430d879a0f2c4b642f5878e0f2cb2141f394aa186c4d641c585560d2447341c38d3e0bdc9b386d280ab015450a81f313ea28743cc80e3061a1ed43db86ab144a0e24b41842308ea0f341e583632eba1ccc34d86eb0df6277417a89cb0056005c00f8029038607145f9951712090c360f98055142a27d450e879901c65a0c1e6802b002e0f2c00f802917a6288c3dc8363061a185c0fa86ad1306458434d82f313ba1bac196878f1082219438d96050cea1a9c50884ef09f6272c2ed80ed17e50c360f98055142a27d450e879901c62f4c3dc8a23079a0f1c1e581f50d5a16c43be898322c217842f781df05e6277450c878f040a54fc42142fb879a0f2431586310bbe28620f9c1f305220a544dd899d2cce090c4ee41f3944607cc14889bb02160a541dd899d0486426c4ee41f380aa10ac21188bf0a9a284c0f98a19144a2854291842d08462874326863121a907ce0f982b38bde175a0f9ca230f62042a02aca1d05660bec5108385144a1dec07181f305ee0bf417889f5120a272c3d684fd00aa288c5088109020a284c43f896283e70c345108a1d144a1dec0718829079a0f2c1d487b30f1623443e48783064a07cc4ee82a50df620fc4e586b70d360b9444b483f83e6277437d83250056005c00f8029067a0cec5f9899d0a2a1c720f9c3270652272c0f9899c8f070e243bd83b2870b287415982fb144220a43c187710f3e1e9c51189f50d3e0bdc36988d10f920a4c147899d13760d0c1c24829879a0f242f085e3234628623c1c0e30f2a0c3614b89f485f70acc18682fb14461ea489242fb85661c240fa42b3943a15641e4898305f628843c18a2302161dc43d787a313ea289437683890566175c4858a190c621794b2c90a10db7539410842b385f628843c18a2302161ebc4fa87a3144a0e243768983143a0bcc3b882b3248e20fc47087550c6217bc50c42b3943a260c3c18a2305f6288408587af13ea1e8c51286ed07121b6c15989cb064a0d0caaa81fb13390ace179810b0ee20f1c1e586a7067e491c422884309de20a425482b3092228423c1c2fb144228743d480e3131228943c189f506120a4499289bb13ba090c14a899c85f70bec50e80e302161dec5118bd314490c7e1b18a5085f728744c182fb13ea1eb43d38a23144a107446288e123520a444dd42fb8ee2260c17d8a1d0bd20f341e58363063e288c359879f144a0e243c588d10f920ecc4cd975d0d361c944c9c3250d66264c4e589092ba6) (ReplayFast.packedGroup 6 0x23f41e583c9023e409c042919f0eb61d644488a7283c701d401286f8823f009421680750eee0afa085ce031b4e38447108dbd08721ef2071c5e9044d033634f89f9082a2402065c0550fe61e0a03dc69f082901d606686b9004a033403d80cb01c6042c03a87b108560f341e383cb22c212a4257851d02f205dc6f28295160d01d6071810b00f60334012842d08560f1c1e586c70d5e1e9403a84a9095e14740bc816d06c6481441d40e3819a00940718a610d5e0c2402a85f70dcd038e01280e3052e263a071c025019a01ec06589d505e21b3c3c486a30daa233445c8815148e015407187b1023e118452c85e90522270c3c286730ce2078c317884c823f1a8c1e383cb079204c4205891700ca06f44ba811f146e10540639596823f0f2c1e4854b0981032e21595490a3a24f203dc0cd25fe01541e383c908e6102c03d8065056a009416f8335061a2954532898d12220be4065898b061d032e97f80cb14c20f2c1e4893d0ae2130451980ff023e1fb447091a9052226fa065c3c70796031c25784ab0d7a144c4e980cb12890c360668055056a262c1878025019a015423982b5078e0f2420485e105be0c3419a87710d3e1b44463898b10ca1564245842d08460bfc49e84ef0ae217c43268891067a19d438c83250dd61e5c64b8906867b005c30b890907a20224411886d08ca3842187c3c7002e0f2c01480ef2b2d0c3601280cd00aa11cc15a83c7079210242f082df066a1dc452c840b00f6263c4d588cd102a245c17e80650be25e1452742dfa5fe1e9c071810b0b0215fc48b85130a8636a40da897485471d6c8cf40fd86d243ea066c0cd05be178407e802508560a5c148829505460c3c08587a70a320eec18680ab1c4a387c38b8c5a861b316c216909b004a10ac28c85e1061e042c02a86c908462c1c1a681530be2241c328875b078e0f041e4840b014e0c32187c30f14c10ad62398130819b03f4012801700521e940858291052a270c4d8831f019a4bb407b8353048627ba066c02501fa1b2416f85e10f4a042c1b1831f019a52d402a40cd852a26c41518297131e1e3414889c3145a10ac48b80cd05f225ec4088827056a275435883651076147c63985df12910b7e16f8297052a0f1c2ed431f87360c243d283be85db439c84985c121d503f61e383c901fa015423982ed08110c5eb748f4a85db0b7c07e8025066a1ebc02a847302620a5c148829505da178419a877103e617c41878317137a186c4c84317863e186c4da899f11f21bb418b8b30863f2974514890f14961bb42ae831791be26ca187c98f145a270c4d8878d0ba90bb602a83c7079211cca588e2485bf0094151c42d052a18a207ec055004a0cd43d883090bee03c635686e6819b005c01491da8143046c7a540258d66033407e805508e6009418f84fa804b033402a842d08560f1c01280a1015a53aa050c0cd0156033402a847305461e8445f80a102a610ac211854d0e1210b41e08bd71c422f6c41d82910e4a194c70f970f1c4d028606680fd00aa101c2f0847305461e8417680cd00aa11cc21582a30f42108c45f854d061e0e1490980f10e4a0d8c41d82e917b60284abb40f185461e84066805508e60f3400b83cb00521ad416f80f123220d1461887330fe10c3e0558e2085db10ac21188bf0a9a253456689370a46323c648883b0df61c9435a8af88547033407e805508e6038c5e9835481fb252c355897901fa038c066830f0e2503f607e86c7107d03f607e9125019a0a8c1b1884501fa1bac055978105da1aac230842b08461dc43d4872508ea1b9c45f85e10bea153419e83171482278451d838f2cb10cf62158423117e153452483179c3e157c71040fd819a02b407e842d08560f1c01284230f521b7ca75847481fb0a8cbc080e301fa0c3c06642a3819a0a8c187c47300a90a8e5e982a30e460c3c1b1884485bf10ac21188bf0a9a1ad416882df002e04acb318c8b191e4a9c617430f819a108c151842b09f622fc2a683632eba0ba46488385014a55da186ce251c4238447138a051c3d0bb615286fb1089033602a83c7079252c406642c19a1635acb088cd8819b108c5e980cd08560d2471083c900aa0f1c42183c91b1e380cafa8e108547038c1aa80fd92961c4a066c02901fa0bb402a96a7019a0dc435b89550262005c078896481fb03f417696a7019a0a8c28a836f010e0b0416c82bb0ea90b0617696a7019a0dc49c641419c3602dc70040fd85da5a9c0668bd301c60a5463440cd80aa2f4c17680fd019a00a4098801712aa03c48c880890d6e10ac63480e302820b1c16c830d0df61c940a78957123e2534491894512560ca4638414185da00a407e80550262005c4aa80f123222f4c63480e301120a8c2ac8709079a0f2c39c85370e650336176802901fa0154098801712aa03c48c880890d6e2f4c06680e3259a31a2066c0290262005c4aa80f123221adc15183cd07960f243d48a07019a27e436684c50e660b5c16340cd920203fc4978771085a005c211802901e227dc35080cd136611dc20a88c500ca45743c080af097251c405b8c3a81fb0bb435b805502622f4c25889130ee21eb43d480fd141e27dc5038901140626cc46288e122ba1bc44ed81410df6257c18682c10d9a27e207ec9130f521eb43b882ed0d6e14541b9805517a60f1c1e480fd2ba6)) (q (ReplayFast.packedGroup 6 0x14fa087c017017600dc99e814b26d206c4bb68105021e4ba40f680ee835f005c0b684e101764df49b491e7006e4ce428e93a70a825db4acc81b082834bf43a095d68263005c10782150059047e2f79170821745c459340ff835a016207ed59f2899034622683f707de30d41f6407b8cce470200fd2a120e5005e00b80ab003d005e00b83c70792102c053801f803e321a03ac4390a0e522a02ac0a71be500a60518e9a802f015403d801700520d8c41d8a151422007c21583c700e900a602a8a11005228843508a1d01fe005c03d801f047e1dc421683cd078e0f2c21183c918d640e4368883b118a234437588e10f92034451180fd13ba45845128b3113760bec82d942701f20e4c74d809712c503f6511801f047e1dc4216842b06261c1c3d389f505ee1e3a068c01700f6007c1e38c6b107608fc1e683cb2eba1ccc39287ad202e264c4fa4029802e01ec02a8a11003e10ac1e38029142a0d8c41d807580ea1bd4511851909ee414a03aca15003e08fc1e38a25117e284c3bc852320a900a650e801f047e1dc421684230f5e1e8c3d489f5144a288c1c48b8513060acc50c864d0c621794a1388e500ea269a00bc6ad1442005c17886bb1395005e50e80ff144219fc34e807b00aa284400f823f0ee20f1c36a88c5118e20d482b80171e3e1acc51189070b3a16944e590591fba03441568933092a13bc38680fc802f007c11f877114421a7436a88c710ea01545088017079600a41e480c7093211dc50994990d7603d207fca2110523b9207ec01f047e1dc4b7c861b133a43ec07e808706ba27d40bf89dd07065e2a066c0512ade032e0c9862c80ab1ae417a83cd0796032c8b089dd003e08fc03d836310761c9451183c7095e031c3b8842b00aa1e943d189f5035e272c35389fa8197032c2eb85ef00a9032e512842d084628643268a1d0c62007c11f82f500f60d8c41d872514461dc421683c700aa07d44c185e500ea41cc314866d116a0a2c47091a9137501d600f83c70c2e186c3be899d052a096c0fd89f5203a0cfc4e5405580f60bd41b1883b00aa01d203dca1d003e10b41e384230d961b24a388a19144a18c463a407594422874277801f047e1dc4375872514461a7c38c88db119210744c188290da64de417e89cb09fa241202ac6b905ea007c11f83c706c601543928c6d1075015650e8a21078e0f3430b88a90bc20f2c35c84af018e0bd400f823f0ee2288c02a861b13162674499890913960d2c5ca4055818e007c11f842b079a0f2c51187b1035e4584199402b887208449e283e2804b427c76f90ef2bea430200fc0cb078e0f2c00f86b9095e01ec08580c701fe009452c8075057e1dc41e383c900aa1ee40158a55056a36dc205869f121e28c4032841480f7007c065802500ea0afc21182f500f600ac2fb93a080f70f3400f86b90796042c8b083c7095e031c06585e1004a01d415f877107920154098840b0bf617dc2f880650f72262c6db811f019a0b344c6898700f623d2066c02500ea0afc3b880cd140d047e03a80251416245c0e089488217032c0128075057e03fc3d9401f8196007c01580ff8bee0152015c02500ea0afc02a84730f71007e0128075057e23f406583cd079601542fd85f70be21ee43d982b51b6e22c400f86bb120e4584375875b0056042c08f8a07131a29544888a3313d6293417980ff053a1e441c182052231047e48486170196009402a85fb0bc201d415f8771023e25fc4be832d0385047e34f89090c2e009406585e100ea0afc3b889b7118e21944cc8718821722c40128075057e1dc45058a2d122e263c5308a37149e27bc17b86a110ce03fc102829d272500ae0128075057e032c02a85f70f6623f400f89070eb60f3435d842d2d5a00ac15e802500ea0afc3dc87b30e9e156400b83c90af24dac59c810a80570f340128075057e032c02a85f70f660f2c00f86bb22c200ac47e89070eb60f243ac88910f7215645399026805701d401288f713b627bc1a18996803f009402a8075057e032c2fb87b90f660ad42f885fb0622047c00f81f32135007e0128075057e23f406580550bf617c42fb87b90f660ad46db8311023e00ac1e683cb22c2167434e83a1054a00a400b80f50bc21dc41e3801f079215c42a1840b022a019417585f9040205040e281f903c60c5c5168a2b0f9626120fcc055044e409a0a0c7010282426a015c3a1054a10b4015801f084600a4328821722ca4aca0f9c3a10e0200946db8075057e23f421684230ede19440f9915f05160e020f9c2a500aa0ad400f8029022a5afa0f1c325079a009403a82bf019601542fb87b30796047c8b0869d07421c0415287b9056a17ec1888db70be223f42f08771078e00ac00f80290792150c205811500ca0bac4468201042e2a2c0a081f30da6233446888150f9208941d98387129d05060fc839c823f009402a8075019617c421684230792078c08f82df204e0de41bd80871c32380412d828b1ba2194470d81411faa363216fc1e3004a01d415f80cb00aa17dc3dc85590be210b421183c9044e0de41bd8251010e096c145865105be390c6ed8e0b2f1a206413b8d9685bf0f24af386db1c19089e0128075057e032c2fb87b90ab21ecc81794e5004a01d415f83c9231a1194108843b2eae409208fc1e3004a015403a82bf019617dc3dc85590f66) (q (ReplayFast.packedGroup 6 0x1ae1e284610096540c435886910da44ac42a87d127021b0c340869d00da01ac10e821b02321a8c05b83890cba304413a46a3813e304415046a182d21a7e05d936908391a7604f8e7e8d1355cc24595e28d03027c76446798a4e3fe46ae80510872432c62f84b72d4646349d98559219a431c22d90cf0eba18cc217929d0aa612d40c4943f235e4e3a33ac45b28e6478225bc05118be10e41e2886910da444c42a820b0fa24454a8c94e7270250fca3786c30412087441988a1110212dc33c847927e2171a339c11b28ed19c6028886910da444c3e8930917724e3c97990e31f7606249fb8f528cdb027c66945db8c8e176a325c09f19b1192666c80b71af918c630488308bf3027c74245db8a4e014462f94e50422176ca3a913b037a35b462e8d66837b4eac0de8c0a8bb7014462f94e5042215b446584390baa555a293c09f1d8504061e2936f07a2082c98d810080ab176c29380a71c46191c2cf80548a4f176c29385f91976012ca81886910aa4e042de86311c7e182c9428d9518be4b6c22d8e348c63540c434911308c202dc9bb8d948bf3176c29385f90b3e37ca2fcc6470bb5149e042807f0bf2027c29386490c8e2eec66b905728b2014462f8d708a4f167c32385271a7117e62fc8ffd0c8e18c46b045f98c8e167c04f82650bf234e2324c2650c8e50743598709010a027c305807f2a06149c178886b27b2165c44381530bae48fc76c4647a9ca540a293c265283a1c2404f860b00fe15a4025950310d621b444387d125e60bc4726872127d2149a318c265013e15a421c83c50096540c9b7886b10d221b408d811d0232221c88988550fa24e04a1f806d0d86086c30d93d902a618bca738c5f04164c9a317c15304ca10e41e28e5927d239c4316c4d1113d186e7508f2527c64fa47c745fb99e258449f48d088bf315a421c83c50096540c435886910da444c42a87d1270250fc97986c30bee4dbc036811d0232086c2fc94f918be539c10581b51066227c44084cd096d17e621c8ea51c9a1c849f48e8b24c639922fbce791dfe58449f48f688be7330c9f48cc48bbf029c70f45db9c3e176c8648265283a1acc042860b00fe167c2c885d7239a1b6c82945dba192176c2cf90528bb7027c76194e5219a0a7c46545438c16176c6c8854318be21a4715821106a615b471945dba50a16f4015856d0ac638cc8fe8e2a8baf116c215853e8bab444c42a881d222a5464a269495041221f22e4ccd3232a39522dccdf30b63167c711455d9eee4fa47864551a9ee0c722a1c05118be4b6c22d8e2a8a834c4c0a3453f88b651c489783cc8a6f046c9b7452d8b7a00aa293c5270a0a132426883cd08b648fc737452782ca2482292c16502b233ea291c285244a0c0c4a8450f8e1248fa27bc3db0b46164c24d850f0a1613da1e3c051078d147605e8c368a27098c395941c8a0f44ac94640538eba16042834017802e014a27ec0170aa113ee00b92c289ef005cae244c1802e4a5a106c017041912e600b91328963005cac044af802e4e7a081c017020512a600b913487d7005c1f54499802e58ea24ac0172605121600b84848887005c48a41d1802e07420f8c01703e110d600b9526885b005c96c40dd802e0372215c0172865108e00b9416883b005c99c4415802e4c7a203c01722510f8e00b9100879b005c21a402d802e00b21e5c605251a47dc1d943c9ad521f621e3c2770c0e110a1e0c25324f9026600b95270132479a1d9c6670c3d0e4ea2283d0871f46dc95d43658cce0d92199d13b06de2bec19943899bb246321c2c171018650021c1d14b05f610421bdd36d2e410dce2d182ca848f4ddc9ee918c827f0c54269819725d61f643fa912b048e04fa1b8c55925390dbe62e913a86d3014421f8467284221a4138911310aa4e3ca2681890b7a052c0a6864f018645821b2c46710d6461cab24355a0f621a21a9c60b0c65091e0038246869b4a4c93a434badf651021a4c70506410d16265855b0a090d0e00595f0867f005c2d7845f01020f6c2cd850f0a165dca17dd3f5229617c4145968905f50cf633487112a86232a19acc2720550c5e02584db107a15c418b929c86675d1c8154317831212d404791af287d0c3e3659688861b098459c423f8c16117ca38823e85fb1d7415f42fb84c2167c0bb914b09460a2c2d185930be2193c17d90bd0a3e1bd43cf874485f7146c9fe92550b9242f217cd13b2506212410c82bf25b6192ca8d829885ef094c10b42f58a4a50fa179c25303d10bc600b804b10d221b496d82bf0fa2109422d86470dea01b410c82990f42546a16fc411184d0b362089572857f012c8898855292258cc9c042b58eba131a159c83d2d56581a02cc1a500b10a9626d93f88543074c12a8605297a4a3213ad12b230e095492e970125aa559413a86f3106d0a7e89d881d109103fe00b941d01020a0c22f9285226a5164a19917126c20b9c16a82e109d203fa14ed3cf24ed08fe00b9628844f1c5c31088ab2c9d08963308a66842f09dc344927c842b07eca5d420f802e02ec01f802c84170a7c15087ba84030dc44a841fb841617cc8b84029805234e20fcce791fb24ddc7f241f58cd659720f9c0d91a5507b60558e1e837f18349698680837306e40df81bb036e29d20f1c08309d64dfa0e2c6b92451070e0bb93f500fe138408741c182ae) (ReplayFast.packedGroup 6 0x389c05b8d8e8053005c0de8333005204d43be84df014e014462f803b010a43446af85a305f60c347a3812720560b2c351d30d023605841568faf0d3b05c453744df80a212de62f9054826b0ccc0148783014e1a8c0428135013e3b142b182fb26de0f2608d8e52826b012c868873108c20194979841122963d2204ec26527e900a61998085005202741e484df00760c340288439078a118462d84b7014e116c629807f09b61e145da8ceb0b4604ccaf281351a0512de12c807f0846184c2ff845b0886136c21c846100ca12dc18b833d0f0a4ecc64d85a30ab21d1490844df8e3610e425b83172d4641721e4c07f09b602147fe8fdd0076168c3c482fb061a316c26f8ba519c2095caf2816109360f241c28cf889bf10e418b8f05200619a4b97413589360e1204ec3330d0201fc22d8443010a416401d830d18a601fc221877921b100a61998085013a1a7409a8029013e137a3c4c40504825b24613413580fe10e41e2846100ca012c3c187850b460bec04f8c171ca6074c12a95e525e6046c24d87cf26de04d42ac93ff1cd51e162088c93184d1e0e04f8e9a89bf334460b8ec7080a309a04ec07f08860ccc04284610d02137c8378edf1946309c04e841089bf021426f877980fe110c26d8439078a325c7a5905903a6309c2d184052bca358c24d804b25e61f3c3e6800d10aa02c4b9a943e89bf116c03f8443192e41642d195e5093600ec26d817727ea314c05e961d2c290cce26f87790efa1e0c199817b2e4d1e0e3c1805118be3d1c05383751abd1e0e0288c5f01164fd40e182510116434c4b98faf0e424e3c81587d9062a055c3c0c7f5225604ea3bec05118be3fea3bcc36f09bd1a0603f84431ffd137e34084df2b5e027c76244df8d3a55e4334809f1d9a2bec26f97668eaf116c26d91e100fe108c3098177245e4ff2340c6810eae1b6c2b190d08eaf021436d85631d8a08fc869468180fe110c340475582ae0f22398c7d12c191c7690c92028bf3095c1e445c59d3e4824732435fab5e3352102c2650bf106f600b835f037a08147ea85c48e37029c69c45c5814e197468c972f0e3508160538205037914a62948a6e840b171423082048b9f207cb4d45c58cba1184b9785c50b9d1c6e78285c5a7ea09442e241bd837a1c6c800871d00a210e403284b718be4ecc82d90d50ab200ec26d9623024e3d34986811b1f6a2a4c0b8952d052a06e20ded4750e361b6c0de871d814e359238dc09f1d950dd6028962e86bf005c1af837521ba3ffc05386f98df2358a38cc7e52e091be602886f90e273d2c383c11b291d1be69fa8251042d0dd600b835f0df20dd438380a71a72167c6b0470788c2019413293f5024e1c1c2cf8c571e924c347d8470780ca102c0288f1f25e6046c3e6881d15311be600b835f053e005c0288c5f0df21cd486a93c7276e122c0b883d11f6a511c42446f98db615b486f46f3837a1b6a14fc29f2af10d7e1af86b48dd71f9490146b588c23b2405b90dc86bf09940538461040a4fd423086b506ea02dc1af46b580961184a3f811b1e9a173e05b8e5286eb416c2cf90da86bf3a6c2cf8ec6840b359405b8cd080d73ddc05b8e6080ab1d040bd9782802f015403582050de61be438380171c42181435a401780a22fe46de8dd31c461084138845b09ce1c6c3ae808b010a1c4c38c803504821014b6488c30b9e193c137935107b60eec00b926924a21bac3d9848103460dd41af874c8e3710e471482550c0a1c022e7c2410532193c1de83b70b9e4d4400b82ea8e331ab465a47138c8e37ca383c2050de6015403587071ba51c3612c871702ca2e32383cfd51c4d1c06334870f2a8654a2029c0530aad108621091148df712dc465420580aa01ac6c780a300aa01ac6c786f90de601540358205196a0a0c315856908720f14025950310d621a4436912b10aa1f449c0943f0b7a1b0c25a924f0c9e17fc9dd86fb26de01b408e81190436176a37dc4611b6a51446eb875d278508162b48461016e32fc5f58ddd17da012ca81886b10d221b49b7912b10aa1f4408e8119270201b410282a08df301540358e1e8deb074c12a81358c0a44ac09a88308de701540358e24817f02fc08a46f18cee316a369c60504ae1b4a376c7170ad254a44358887230e49c2375c593010a1184203845b0c26478c0e2931c8d4f5844a7c81890d4d1b66028856920e61904afb8c5f2c223d940c490f127ee3f3a368c0510ad23f8c32095f718be58440c486aa8d5f127c59f925080d7029c0354679821e4f621e4cbb903160f222edc20b054101ae2ed867900d61abc68c8d631a721b4433b856903e6096438b816527661b565c6886a8da71c5cab9848b23a22a7a368c05117f2340a363d6d326ae535a35ac439078a132c9d696d28d5f0144a818a5f27c6317c43681890fa24bcc35686ab048e1ab4028950310da1f44979886914be06244358c5f27c610e41e284610d5e1ad47868f0909ce116c02982be8d6b0624358d29109924e2a357c43910aa50fc25a84611eee3dcc22d82bf27d64b6a356d50310d2444c88a8855270208243618439287e21b43e8886b110e297c0c7819100a2317c2b483c528de4bd4105821d036a4c9a355cf0b1eea4fdc80646a79e4e3e449fb906a80d719e403586a28c2b18541e646a3813e33421efc71723d109d636186c507bd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x49343b283a12cf23702296c3a7275d0d4600b80cd004a0d442308527811602ba1b8c45b09ce4c721a8c16f002e03340128439078a0d446ca8cbb08be012ca81886b10d221b442a87d1287e4bcc25a8dad2e1a38f41418605271651449dd84c91c6a370c0d086fb2b790d460b79503002e0334012816f06a2169c435884b06e244ec6c4437190da1f44434885510d615a421c83c505060dc465786410c0a32a49dd9451195632e40d095bd29ee440c84d80430a5a193a1b8c283109610e41e2804b27024bcc89d85bd1b42493c32786050c264eeca288db91bee56f43b2855086a3005c0668025057f1684712416f802e033470f8025814e0dc40128527087205bc15f93d300a22fe42b48439078a1184435886910da4e2c88987d109924e3c0c4835108221b4a1a8c351252219dc78b92f31a610d466848f8325e6549477a42bf80a22fe421c83c527a653e4435886d0312212c9c587d1099244ec7c78d3f25221b620b7c5a70ad205bc0b282572a061c5c36a416faa060afc11b825d00a200e421c83c510d621a4436884b2716444c3e884c9222a4e3c138818905324a4489d85fb02de05340a583512bd917ee69292f31e210afea81823704ba01445fc856910d621c4434884b10c6444c88a827105320ea42fd96a522763e5467e86690e1e1e6c3a782be8bf721ac425913b1ef5149e1b88025014e097421c83c50a4e027c9ec85a719ae012ca81860510d621b49dd87d11ce24bcc0b48e588a4f027ca81860500fe10e41e2886b10da212c9dd94510fa2149c02592f3227639347328e9f08b612ba293d13b19950dc601285270bf6029c1b8473184ae1d521b8c3711aba414c1ba8f448c6f5cbcabc8f2086e3014462f8439078a1cc433486371f5a2ee43ec87db22264e2c42c88690992525423284b5218e0dc4867473188720f14233886b10d24e2c88984c917724e3c0c492912af23e2a30dc0a31d8500963a280250b5a4362012c7450c361cc42b4808b08c21de48378641004a57dcb088f6103124fdc7e447798e8a186c398860b0ad2014403f808518be1b6c92090690b5616642eb47458b4e168430d8731014e01440458c5f0e8a1de46b9474588724f4c43687d10ad21b6c97986a68e631cc4873805118be438424a83531f7243a40c5856d2bed1c6e27286130799186e04f861b0e8a16b476f461b813e1c6c30d87458b423b2238dc09f1da616847684191a4324692066c017016e03340c88d8f1c3e389c2b4871a871b58e41e8419183220e3402890c90ad22fe438d87448efb3424b978ef48e8b3f2c5cf80a702d235ec9c18f62871b10e41e28ee11da219741c685692a5239c44358c09110e461c26f8e928db34bcc792461b8c8e3a820c8c5a70c361b642b481910e3729c4a71420999fa5cbc77541918c361b640288bf90203029c015c0510056350c7c9950314be317c436818920da1f4427392f325223ca2015c56900a21904a81802b2bee317c43588690d8606240c781911096444c42a9115292a08240808d0d19ea4fdc6ba46d98c36091c866461b9d86186c05384390ad2538c43687d1078a0e34a3a8ccb1cca012c9798e4d0c6f05a45cf461b8c8e3a92066c017016e033431b8e431c5e186c6cb4637802e02dc066970c8c3729c4a8140cd819a186c2d385ad1dbe0144b088fc9014e2e7c6bc81692a065cb47b0462f88724f4c43687d11afa3b8c7e7804b25e653e462f8f6503124fdc878461b819a17ee2d390c8819b11842fd861b019a00942b492f10e36540cafa886b1d42190431740cd878a168436c863720d60334751463788720f14320950310d2444c42a874500a25844a7c8c5f222a51347e181891eb618dc9a692908e8b540c43497371db5186e2fd861b0b423b44afa90e08c37438cafa8ed28bf7186c3a287830efa029c69f8cd70c8217ea3c1c5a10efb029c3bcc56919b23504afb864103120b049fb8cf28db31b6477147458c361cc40538d688c37148402587450ad2540c36d886d0fa24bcc35385a10c351a9e3538ea28e8b4324398c5a121951c6e36d90688df753dc99440b7813e118405b8e268deb181c9dd44df8e2e57541ef43379a1a3024699413585d20b940d491e2826706243a78534802f00a400b8e2280db14cc2ff9468802f005c014813509be01b40428dd3066e37cc6c780510266146e62f8e20826701445ed8439078a146c65a8035080a48841ed8da70b46126c09984151b79146e21c86fb062e13de3348e28866f0214040845f17b637cc19b8e210a3632d401a840509ed146e2b18439078a4dbc52d8117023621a46d3803f2296128c8a485f11b7a56a4927433797b613f419b8cb5006a10149f283da866f117c26d825517b6020421c86f50ab215b49088e290e720cdc94e875d107a036428d84b5185606240a9943f1b7a5aa442b46f5809610e41e2936f08ca046c4358da70dea59ac6de44df80da16e4712406d89be1b6c2b18dd300da38841b78d8e80db028c65a808b2276214c3ea884910aa214440f862b08720f1402594ad00da50fc08e811904361b142ed44df8db615b42b18e210666363c71283531c510cce04084431c490a7e0518d8e826b00a414f813485f70954af3429f9c4e374c7ea8e2708c207346c741358052389401485b9026a00a414f8e26826b00a409a41bd8ada158c71d413588c2) (ReplayFast.packedGroup 6 0x503c62f86470c3658c46b3836f1ad9186e05a8ef10c3602d45dc87db22261f4442c88690d1a13d2344d1131772395230dc09f1ca9056e0ad80b303a60c543e087f7241d0e3e028838e89eb029c67642ef814e341a05ac0b502ee00dc177830d173e06ba177c0b527ea09440bb83dd0c3613d417780b527ea09440bb803708720f741868b9f205e005c36486890d4a0812364c6a51ee91a269a987d90fea44ac09d44f589ea02d49fa825102ee0f7430dcb9f2796005a2e1c5e1025913d617780b527ea094401b80a71a160c3404f902f19b2055c0c58bb9062a1e043ec413b83160c540ab813a85df027405a40c7909249aa05ac6c9018e1d1405a861b013e0bbc31686c9018e1d1405a8e9109ea3b4c333858889eb0bbc31686c9018e1d1405a8e9119a6306c1b1807f0b5a4fa47408e6d25f64a843e78ed50fea5164b138ece85df1b240638745016a027c74e40b5814e0bbc04f862d09ea10e41ee93d310da1f444359187110e15a423085c3173e054c0b480b5245a1a2473140b588724f4c43587f50df621a442a9187110e15a407e8cd9184239cca1f93810b7e02d22e1c5c30d8703f462d462d84c205d49ec45c399b24bec74244f5806e01fc39085ad26aa09940a98169013e316c21c93d310d615a41e284f508724f4c43587f50df621b43e8886910aa15a41e285c315be50fc97d86c30b7e02d473045c38c5a331227ac661113e107c26484d10b86516c73a42ef8f16027c21c93d310e6201c43591870ad2077c3c283c51d46199c1b2860527163a2c9dd84c902ea399417791fb022e062427a81c88f171e1404f87899d46332c9e88e788f0b00dc21c83c526aa09940a98169013e39942b493d309a21a9e44f886a8b13095c2c446a58096447c89b4609809644dc3e7880b0abb094c0f240fd8ad203f205ac7f5110e05941e284d12776578ca7e96270a0a18243528477016a448207ec66709bd031e21c83c5018e1d142ae80fd0cce2574b8d886b0312062c302938b09924a44a928f8104ae4f2207ec55d0d4e1d140638b9f02d2029c7dd8d6b177219c43ed87d110b203f4893455d8e8a031c364855d0cce2574b8d886b230e1e140c5878902d205d47b88f8104b244723c4d3d904a244723c2cfdf27a21de60538d3a8abb1a9c3a280c70d92418c803877927b2029c1288d6b043e15723bcc1691f762ee43ed87d125f6029c6b546a78e8a031c364803700fe1c849aa80a702a605a435385ad20323e2c5dc87d90fb6444c3fa885910d2547c0fa906520ce0d4cb13905e8d4f021421c86a70ef2559c3c1cd051ee24a843c14779810a19843bc87839a0a3ef47b88c4b28b2087c5958fb68ef3062c5dc87d90fb61fd489587d10ef23f5c97d8d2c8ef31de462c900928b2589c802477984a62d1a353cd3b1f163f7c2fcc18b043e2d0a2aec1d32261031e05380c68a3b13241e640c780a21d14a07855d01161b2403f843908c20f742fc825d010a15a49e98c5f2c2221ac4348887230e2154a4a84b5018e4f64a9281690a3a199c26f922d205631047c29573092e4c8a28ec07f0c5e3f0c628849724da138c28e40c788720144b088c5f0116031c3539525173e05a41b28f7a8eab4f0443545f98e8a157402885f9018e10e43aa856927a6317ca7c961110d606243558887230e199c26f8c5b04c205d4ab447558e8a1574028808b087215a49e98c5f29f25844356886b03121d540b4817519f61c3416047558ad24efc16091051ae5157602886c908721d14a0780a70aba4bc40b493d318be584443485f70b5a00aa2fbc60b0b5a4b6c22d8f8c8abb0144a078085011600dc063807f26aa05a462f96110eaa1ab42fb8c3d0aba51647b9475599fa341c6868ba128b11d161ee80248e370144a0790eb22765d1c62e90e28d93029c36446fba5522fda364c43907ba0094a3186470d9235ac379809f1da51b9633386d987a2461c36c46dbaca24e9236cc6052a8a4e2a364c5f907ba1b240128647013e334cabc94e5282219ac52d8ed51dae3b3c30582b588b60ad2364c72107ba01fc028802527d2317ca07864704ca1b2455e8fbc8d93507435986b51ace3edc0c593aa8d6b0d4c24b87468c8300dc9aa45f987ba178401245d58ab63b122e1d451277639ba24bc45b0e350e8627283cc86eb3a5457d8e8685df39e473295cb1d1503362d380cc841339745dc8ef88323012c08d819125e50336a97803904ba2e7c9fa952d02a616841d082ef06ea125c32e82090bf2033224bd01d0bf23e4a1bac375048e34342fc8d3286eb51d41ba8ef90bf23c62177c25d27ea027c24b8ea519960bbc7264497813e2e7c0a9803904ba54b49fa952f0872125c66d85518cba537224bc4972e5e1974765449788720f1472e8bf517e2392c723865d04ae536c56f943d2556170c24b43a1a05e1ad42a883a11e4e4c347c845519afa342c6799377062a062c0598c328743014462f84390db655e42b685d50f9a5bb47a5416f9a823c9c7c8920920d50336788972f1a4902fe14887b6804b0d440b78017019a00947119503053e21a4889938f0312445413884392da62154475823b0b2a0214a4a944d096a16f432786c91b7a16942a8864104b65a54b5283b507721b941d085fd22b252d405f82ea8c83426c0c394351c41154636480bb2cf2426c8b0959508fe5b2a1d0c6c90036)) (q (ReplayFast.packedGroup 6 0x4d7c7e742f180960bc4b18935f1f250bc6a078ef8855f0b342f083dd040e0194042816f05de02d423082f11dee314408d963128ee0aba178c20b040e012c0b782ef016a01fc22185ad05e24bcc08d96310f9a51dc2fb42f19de656bc77542cd8416081c032816f05de0b3408d82f1019a523c7e542f185de05bc105808b0d123eca166c0b50f0a3bda105c3dd040e012c0b782ef016a00a410582cd25e6046cb18935f0f9e3e4c7bb87e5101600ec10f830d1f0a079e1569705000f001c0f342cd9dce4a8477c420b87ba00a42f0820700ca02140b782ef016a11841058f751dee314410f963116560abe7c882df1f85082e1ee8029040e05bc17780b500fe0994221860b2a765074086820b02360bc4a3b81f51f8d082e77386091dd1081e0b78207014e027c662420785de05bc03f8051040e029c68585c918be503c68384431a19081e05382ef02de0f7401480b51a16099410388771a19081e67c8cdf0c16507408686b32a76343c1658cfb0cd62cd20b7c2ef02de0b34103952f04160abc0c88c5a855f027c05a8e5284170bbc0b782cd040e54bc3988c5a840f02d41ee802912ba199c9e888692e5e444c5dc809f1c9106460ab804b08720f14059972f25e60644333865d0f9e1f34105800d0fca2154aa6943f27020abc3628477040e160c2e3889d1106135ca6d42cd859a027c0538cd0866b181412a83b2859b02140b782ef08c20f740288bb90316317c889971b10d2005c8c680a7157a0b340668d7a859b029ca9783dd0e6234949168ba9066905be05385c506be1a9c1778461071e05bc324935f013e3b8a0b7c2ef0d4e0d7c2e2838f0bc202d421c846107ba192c02592f3032258c43e687d109162154436943f03ea12d41669075054a05ba1c7c15501662ee4986838f0fb6444c6b9885910d2547ca4a81f51afa12d41528d7e8b8b0d7c35382ef016a529405a8779016a10e45dc87d90fb6444c3fa87d110b221a497d951f03ea3c2c7b28f672a5e0c5c81796271eb50d7e35382ef016a029c346835f007616b404f830d0b520b2c2e287190de6012c979935f0f9e3a1c3758e948de717841ee950d08c2336c66386f319911c6617786a70d1a17141af803b061a09949ec809f07ba11842d680b3014e01fc221941d021a145cab9922d0e3e012c979920902361f3c38c8e828e3f335466e866b0f0517160aa80b304ca029c03f8bb9261a0e3c3ed911310b221a4a8f81f50e3e35921afc68d04ca029c35382ef00fe1e3c1af809f00fe029c132878f0b8a58c43c8d35f1d49171603f80a704ca1e3c668435f814e0bbc03f809f08860d7cb1885c486bf0d7c665478f82aa02cc5dc930d071e1f6c889885910d2547c0fa871f157a350a38fc443021a35da346c265014e1a9c04282ef016a1a342d6809f0e3e392466192a125f639743e8810d10da07d472f471f87ba11842d68265014e178405a8bb90fb6444c3e8885910d2547c0fa871f0e6a0434208862918764f9cab9471f99ee4bec787468d814e1a9c17780b50d1a1c7c3c6c09f0f17330ca088e5c8e3f01fc04f84431c9a56bc72b468d88c21a9c2f080a707ba103413282ef016a01fc5dc87db22261f4442c88692a3e07d438f868d19e91c7e04584430c165074086953d0356455438f8f5e8f07158c8de948908d51bce15685c108222d4a353c3dd002e1bcc04f80a70b5a1a9c3c185a71dbd1e0e1ee8017261a169c6bc46f385de027c3798ec90de60f7400b809f0b423b1a379c3dd002e029c5cf81532a5e2ee40c587d90fea1e2c8178783016a3c9c3798cf28f172ee43ec87f503160f7400b80a7173e054ca9785a10f0a02cc9868137062a34c23c2c3dd002e168405a8f488f0702cc18a81368ef3027c72d468980fe110c2d08e712bea3f022e4c5a11a110bbe05383dd004a082405a82ef12ba199c434886d22261f4404f85c917723bc4b978d0485df0f74012808505de082403f86891f76027c73685ad0f051a261ee8025010a0bbc10480b500fe1a243c2809f0ef216b46b547858b5a3d4a37dc86903e91a2605a820905de0f740128689010a01fc04f86fb0ef34824986935f1d9e3b4c60d94591da91bee68d8b050cd91a266768f0725f6027c34487cc8c3733b4a088f54866f33b49e88f0685df082430d80b51e423e2c1ee80250ef2012c904930d26be4bcc82f8e9d20ca1f343e8845d10aa21b49c0895d03ea16f4831938720cd082605a8439078a0f741778025014e15a49e9886b110e461c04f86fb0f0a03f43338605277e4e2ca2884c9041214dc6628cf92b6e0144a7c82472e9e0cdc0c484b508b6155c3ae968b1a1d0826333843927a621a442a911310d6461c05a8cdf1c8e3bcc0259411287e53e410484b50312116c2ab875d2d163bea3c2cef70a6e342a37dc0b5013e10e49e9886b014e0bbc1e284d12c224e2c16085371cb51b265d18cc88d4f02d47a542ef8c3602d421c83dd014e1a9c364809f004a4f4c434911310aa0bbc02585372822391c37d820918be17da177c09f010a029c03f8cc51742014462f951f05de516468646fb99be3b9c3568e468d93029c05a8eeb0a6e33f2353c26508720f1426886c927b2054c2b486a727a51b26053861b016a027cb088e4d199614de2b4853686ab0d5493b461b87ba0094323861b2c621b24053866c8d93029c1ee802500a2) (q (ReplayFast.packedGroup 6 0x2d404f802901fa09841048cd92c62396a014c01f000e0f7400b802909c204bc053805118be03f413082090056535489d8d7308b659c207ec3dd002e00a400380fd0bc25d24096401f813e07e405a800701fa05bc09783dd002e029c014801f19961e443c541f9816a001c07e816f025e0f7400b80a70052007c04f87892e920994104401f89c2029c1ee808b040e082c3ed938f0312052c009935503f2007c6a0420b8fa22164a8f8f292dda350a103c051014e081c130830d0026455c0c4938f0fb61f441048d4125e63c9a104c7412839081eba4905882df001c0b88028825f0f7400b86170b8603f6003803b01fa040612e952d005103f6003803b061a0f741b18461002e1784014952d18ae029c149809f04a245449e584112ae62b6425092870b0a2c9c37382d3063a5724bb682df1ffe437437c8ec8811f537c19f402b800e1a048064007814e023c177802b016a1d1400380fd0202027c3368e552c623a72080c051025e503c62f81011ad904be097963126be046c8329477020104be0288c5f0c36040624a82cc81fb3d4c6b5963120c5001e003808f0056027c07e85ad1da503f600385ad00a21d14047802b016a3d4c6b582ed25e619c408d87cd03ea51dc87682fd21c5023e1ee80250872518c05383dd004a199c01580b5011e18dc69d408f80560f74177802512ba21ac8c386670cee023cb978d2d019b181412b861e811f0bbc33b80b500560f7401286670b123c52015c0a7011e0f7406683510412191c05a802b02de03f2015c4390ad211944348855222604bc05a96d32a3e00ac10585371e4e125479140cd811e001c21c83c507ba0d444ae8667041221ac42580cd0db204040b7c537013e332a080c0b501fb027c72640cd92ba21ac425866708720f1436c895d0872014443687d1016a0d9460485fa811f029c066800707ba027c1a88209020214dc04785ad19b1023e21c856908ca21a442a81010a6e444c04f96d300a2023ca4a951f031212d42d68c09025e021403f862f177e03f46b94101813e02d408085ad1cb5040605a84390ad21194434885522260214b698051011e5254a8f8189096a16b4604807f18723d947ad80fd89ce125c22d8557213649b4061815080d7132c2ad951d29dd001e0538745020203f40358029013e02d472a8cd327a24bec10f8ed30f9e09943f2880b1096001c89d8e9c800f19dc9ec8e9102a60ab4003954c82033fe407ec06b0872040407e874527a621ac436884b0fa244ec97d809f014e332a080c06b0e8a033407e80a708720f7401493d310da1f4497d886b110e19dc2f0803b025e02d4325935504ca054c04f85f318b60ab40808cdb0cc217042d4950d05962d52080c495283a143c66a40fd80d6029c05a809f1c9214dc66340cd81fa1d12035c029016a0f74012806b02de033408082f1014e081c19b835f26be551c69d435fa0ca58c46b642f187ba0094035816f019a04040288029016a12540538c5f059b417c7a796311acd040638d9062819b0144014812f281e040421c93d310d6212c028940f18be00a406686ad2276082e82c8495014e34f2066c43927a621ac425805118be00a405a86d1092a03349358fe082df01ac1ee802500a200a405a803b02de082c16682ed0cee029c9aa8153066e0bc4a078d6c85e301449af96ed0236087c81b87cf055a0bc219bcf55254213d2176c5e107ba43ac1768661078d0b36105816f00760f740128051005202d4afa8677059a125405393551e9e40ac6b38153055a0c5eb76811b043e1f3c178d5091016001a166c06b02de432a105c16f00d60f740128029016a401c783820b200a1254804935f014e346a105c0b51e0e0144b6987db0fa2029c9798d1a840f014462f940f200a1254804416f80d60f740128051005202d421c94f927a6317ca07818910e221a4436886310aa1f44a4a84b502de1ab433b8207059a082c0538d32859b029c67a42078cee0f74012818910e2218c43687d1096a05bc35680b508c2081c105902b092a40ba105c86b10160bca103c207014e1254677420786e23d6a0b7c051281e02d406692f30cee316c0b780a71a4105be2b48207201a05bc273845b0cd6155c3ae9010840f029c24a8d1c82df4034273845b0aae1d3c3ae8be5202103367868f0b092a3c22035c3dd004a03340b7866712ba21ac8c397610872518c035416f87ba009402886672e9e12d44ae886b230e5c6c0c4940f18be00a423080fd2ec240241b8900481fb00a433b895d10d6461c44386c2819b0f74012895d10da1f444359187110e00a405a843900ca4f44a3196ed066e3bfc07e86771df901ae0538d12805305bc014809f1cd500a6035816f05de02d402880292a5e081c62f80cd0cce503cb97820b1df1033601482ef040e0194035816f016a0b340668fcb0cba1df2166c05100d600a41778c5f040e54bc045816f016a01fc21c820b02364bcc549949f0f9a06242ac8855292a12d44b9882d0845082e21c8ef31dd20c5c3028257067a3bea103c16f014e340a014c06b02de0f74014895d0cce21ac8c397611edd01ae0b780b5040e082c035809f1c8e39cc2d696311cc901ae105820702de0bbc23082af05e20b3403592a1013e39d2178c09f1ce50b36305809f2a7a39843048e62855f0f7400b420b840e05bc05a820b059a0abc17885ad1dee) (ReplayFast.packedGroup 6 0x8445e682b31bfd08460038025002e0c04042805b1c4608b40c794e50422156433a82f5056720f415983bd03490c06012966b0506028c00b818f010a001c21c846710d6461c1998301067a2b7c2de94e52212493c5758de11bfe17fcaf4433da30e32b4655860504ae055cb54862103121c44b24433380b6001cabc8df88323001c6c7833301fa009400380a3067a19a41b88da11bc232bc6ff8191107a06846dc43718146001cb92433d8146001cabc84111b410cce0038d8f00b6021400b80071c460c06141845b045a08dcb4a83b9076a0c3c02c41f5acbe565459f95fc81fb063c01280070666365a02dc00700b6014428d802501fa005c2d7805b031e021400384db066e116c1e381f52e365d3c0c4818b096a478c6de82f989b60be20fac02500b60cdc26d80fd002e16bc0c78085000e2fa472281f510d2444c42a8bb9292a371425a82f98106105461294c481fb063c180820680db128c5a792fc80b703f400b818f004a0214003843908c20f141ee808108be028c141805b067a16bc1c6895d10d621a43fa885505f20dc4251914b25fa166c916838f0bba50fc2de84b508ee2f840368bc888ef128c85e93bd25a50e3e65c962719550dc68c3866708720f141c7972f06e2367a1c7d1870cce10e41e2837119590be6012801708c20f74ab6895d10d2199c01280170b5e117c0408085000e10e41e283dd071e1774b9785bd178e36ac03682f91b390e3e2d7845f010202146548cb917324c6417c8caa871b0104042846107ba2fa4047433d831e09d4180c95d000e52aa13ac0071bf656bc71b405b8146020400b818f004a0214003846107ba016c13a85390bfe0c043668be917960a9412b833d17dd09d602d818f000e10e41b7946315d64f2a02dc007031e0214012808100b609d41e380a3002e11841ee830117325cbcab68bc686030104047405b804a136c051845f0102021400b800708720dbc23b838f02f2597c02d86130c22518c5e6922f119d016e00b8439000e028c23b838f057a00940bc8283071a096c22f808506022f3465785dd0b7a195c02d87630eca016419183b906ed11de33380070872518c208d72f195d0e3ea318da0871b06840b991030036455a1b8c2572716132496985ff0c3d0dbe0c7820685f313840b992d30c2241fcbb780c309124d2c0a5427588b6136c15285710e721b34908418f802e001cb86818f00a200942778017000e09d433585ad04be490408680d71bfe0be462f8cc106e208d4026c023009a07fa13ac5e1031e01440128017000e10e423083dd2ade16b413a84430812286a13ac5ad29ba37da0c7c017000e5c340128085002e001c2d6825f248204342d585990e525da46c48d9b0ada19acac84053ac4e3792012c36f00a20f74012940f02020dbc02883dd004a001c230838d18be014c7178e2b12ba5c6c434818b082236fa029c3dd004a0dbc21c93d310d22154a2685bf04ea5254435918700a253e40c78007071a317c1e280531c6e2f7c33383530c0a4e2c1c784cd2245014e1b7843927a621a442a944d0b7a525425a9113222a09c40289611000e0e3423083c508b64424029858109ce1f8c3028dc48823139c029438d871a0dbc02880070a850e36305836f00a20f740128017000e10e41e293d329f2317c4358869031e212c42a9495289a09d42df835325b6116c5ef838d0b5a37da1b7c00706de363a1d0d595167e4c8a1b7c0071c3e0f74012800708f6504471383dd004a10e49e9886910aa534c2de85e108c2019420894e50a6e21ac2b48007078a4a141d0836f0af238943338b7886df005c01e85bd00b64a14141845f07ba009421c93d310d6221c2f0808508c24424267836f0b02493c33a861124e60f6a1d0c5bd250a0a0c6d784770cce44241d0447b800e11ea267c76311a511de6d596371b5d0f1e333866b1c890dbe00384391bf637fc1b2971706dd0e868c38daf1b661814b45438f8e2a18721b7cde129ee36e217cc0170c16097c086924106de1ca417c435f8ec603e217ec55b09fd0bc630783a080db158c43084d3031a01b4ad542ed82625de200bc017055f0bb415782fd25f61f341c784390fa221b400384650ab20d7c1788e2085db0abc17e92fb0f9a0e3c21c87d110da0bb4232438f86be0abc17e92fb08721f3442a94d30b7a4f440038e25250a363a1b8ce3b088638ca1afc2af05fa4a840804353899e18c217ec007196a0bf41af8371055e198402880071c4e317c1a9437186be014417e83712ade0d4e30582af000e38841a9845b1c524b6c37d4371855e0d7c0288007281e389a1afc007053d0d4622d8557085e195a19fccbf0146366219bc83d054a062425a8c9d271d0bf60038e25055e199c4ae886b230e5d82029c855292a12d4889938f0312116c02942f589ee3892178c45b2bb90bbe283886a85db444c42a82f5271d0b7e32e86631c890b360e7811728bd082e2cf90ca8413167c7644207800e38920fcc74f275d05be0038e28825f1c8c3d94101800e389a07ec0071b1d02d63349708805712d42974029800e388a00fc60b1181005e6e98007800e005c01c8100802f0f740538017003e00a401580b5013e551c66d40b5805600a400f83dd002e029c05a96310f1900ae014801f07ba005c05380b500a2503c6b28051281e58c4a6a8f0c8053007c0978007014e)))) (q (q (ReplayFast.packedGroup 6 0x23244868b74866f0cdc8234351862e0994a0e807f0d660d8c30585910bae0dba1a6c007204e014418b8265283a01fc35983630c1616442eb80a727ea5d24199c3690fb21f6c3fa87d12b5a4bcc79f96271dd90c5e0038e1082b7134c0ad42bf892e467a118c0b127dd07e6136953a8193218406440df892e14fa064c45f0312025c0fc8532818f031c00390a8818f0324063836301be0144222800707ba0d442d682bf04620c5c70b8fa921761c840cb9027156a0cca18bc051088a001c18b833d00a21114003930903261f6c3e892fb1966340439081591a520d3219ecdd11eda1c840c58159204e0cce18a834c862f11140038d571f4e17e47fa42318b2e00fc305845b28e2131c3b1927304610afe2d68007057e4fa470b42bf892a001c9f48cb31ba22bfc70a40c9818e0d8c06f8051000e03246428f411c2e01fc0538d590236516463790ba8193031c1b180df06a216b40288445000e032418b8051088a001c1ee82bf152236ec6808c4500fe046ca2c94771f4d0afe0458c2d1b4a0dec03f803b08b60afa18bc33d1e0503262d68051000e1254199803b04ca19dc9aa941d204e054c3848051000e0f141b8837b055a0c5c6ab84cb0abe31bc98487d9110e140c064933086f733a457f8f3e86e3345c78194bf1fe90cce6d28cb3297e3852063c0c701be01442228007066637c4390864127d2054c7c3818b1f420d32199c333018e037c293807f0e4209949f4941d0d661ad41b7d1b306d30144003930917723e9a199c0df000e029c6f8860b2aae0144003911325b64c2422d8e14818f0d8c06f800706a2031c825816f1ab1031e0638051000e0da403f8265283a1acc35a8333066f3c7469b94bf20910cce1b8836e818f0144222860b000e0ccc0638f1d1a6e3f6c548821f1f0e2cac24a9048818f001c19b80c708b60dc692c92a71aad0cde78194d519d10cce1318051088a182c003836900fe00e497882db0a26507419981530b561664384853f066e0dbe79f882519d10da66f88da524b232ca1a8c007014e384206fc61701bd0cf65488f6c866f001c063819108b6568a199c72105b63c745488f868603132c2af853285f3562413a42f589da163c243802c857f182ca2c9467079909d6b5084ed0d0616da108cc1f25bd081e3b187590af507d6b5083cc83cf020c0c188ba8373020c05d802c818f4b6c06340df81be3b2406f81b9000e182c0fa807f014e0994a0e86b3040e0d8c2d680ab27b2165c0f38ebd199e39f40a981690bae4bec10f8e691d761f3c0c687f51016499c980420783ea029c06f827501be001c10382108567395c74f937319a908de73c8e4926e6331a10ad26b109e44f43f388492222124495389251d761254734420784be08520fac0df1b1d03fe04184b30799037e0fa81b9046e028c05280df04be099410340df800e0f7407f80de848f00f407a973b0db508de0dc8211013e02940518207800e32cc70b86a51ba106e600381b9040e08dc00382470b5a363c055862d2dea39f2123c251000e091c10ac60b007a363c03f80ab01123ae474c8c0f24824fa40a985ab0b32175c7348ebb09a2157c2a3420784a2001c1ee80ff01be07d6003820681bf02940518007013e37c470b8cb30096037c9648dd081bf0294003809f0146384c70b83dd081a0a0c22f93af250a16340408215204e059401e858d03f645c414c81ff02620c7c06f80728373094400383dd042206e407f823703cf0d8c003860b283a16a42cb8d8f00fe4f6405380ab0bae054c75e8eb91ca2333c73e8ebb02364bec10f855f0f9e20143f2880b031a39a433b81e7204d03fe1b1809f03ea4a1436580fe837308440dc8247848e029c13ac0ab000e3af474c8ccf1cfa012c9644247800e36246c68d951b0a44ec42987d525f602b46534211800e08442d682370b5a081a108c1b9042108de6cb80ab1d7d08460038d8f0156029c75c8e991ca24dcc6674207813e07d60528e188373028c00380a5013e37c4b8f8cb2832312441c9418f85c245c451e416fa6e63d02080d273259503f62d68d62816f0d8c1d0408f84b65aba00ac8a9002901d60dc8aa8805305e49824025967e49ccaca4017967e49ca003c029004a091c00b8007057e00940148051000e503c711405b894a4d02012c025020100a60038d8f016e0096003807500a2146c00b80290b4e016c0038be706de01d40128017005216bc0428439066e390405a8869222621545dc94951b8612d417c40758052005c2d38007002e0214012805b0052010423083dd1b2a2f9c051808e805300a4003807500a2146a03ac02900b600940428017000e01d407e8d891bf22f346fb845f0146165452d8605195e21a4436804b08821f446dc92f31b4207d421a40fd8052001cad040758052063c13a4029831e03f40128337040e00a4334816e8053005c0c7845b01fa009419b820700a2136c290805b000e10e41e28467284201d4435886904e215648c3911310aa4e3c5dc9519292a51340c484b50b7a0d443a78029046e4b6c2ff8831032237fc6dc821115d657a46f04211802e16540b985a506d1064621c846710e2218c435884b004a13bc00b800702de06441d483af2d2a37920c8c4790f361c2c26c887b117a0f4207ec0fd000e06441088d8e845b05e41bd421180b600940428017000e0c043348e23045a) (ReplayFast.packedGroup 6 0x11fc1a681530e12027c264803b2ae60bd402183e70ca21934138874f031a10fca4887d90fba221c44a83931a0a359c8e681970a650e4e2b48504831b334c6628cd50ad2063421a427589da120c22b83cf04ea4b3c2e6827107ea010c89d884922265244668414382a656ec35984c9010a03fc0b4814305960e4c6928d3d199633940c982ad04a62c0a1c9c3932b5e359a1c9c5690a8d04f60158085069a054c09e434d80fe115c305947104ca4bbcadd842b0d661d1c0ad809f26aa4f648e2800f069a13b413a84832c3d0d36359845728e24b042c29481147a225c3a68111029104f6042802b00fe115c305947104ca4bbcadd842b0d661d1c0ad8709013e13241c984c109da120c09e92cf0b3e173413883f500861244a48911320a621a41a6449189523a7209ec02b00fe4bbc04284570c1651c413295bb08561acc3a3815b013e1c241c984c109da120c030847f09920be401d957305ea010c1f3865104e204f4a4887db12e61f4489b8a5f219104f625484911cda3a444048253027912a62ea8505111244f43e8886f226e49dc25444c18c1651c404280ff09d24b048cf85850ca209c4260843f008a02443ec87db110e1f4489b9069068a4182260ce9d1d3e40b41a24393810a01fc22b860b28e2099497795bb08561acc3a3815b013e0f3c89d8849222644441c9827509da4b3c2e6848304e20fd402194911d8a3a3cb138e6a8727182c132913b1092444c428880d010a01fc22b947125de56ec21586b30e8e056c04f84c909d24b048cf85850ca209c41c98a8d09233b442ae8e90872744ec427913d0e120e4c1a2848b0922148c7ac94d51cad102e22b8283081646149d783a7283500ae0158e1088f74b04977437186c611ea14ec04b02763522015c371053a00ac042813b08f50e36756838d212d12a674f859f1db111ee22b860b28e2084c0409285050655fc20584a90ba646149d784dd085a0e9c2d48479835a04449ce402b8056374a220c4cb0869102e22b840a886b10ec46e846488170a0c25491850a924eba1eec54b27390a7609d80ae8193152c1fa402b9c3e0a74265855b087603241b883dd00ba115c93b886910c2388c2e6802b2ee90a761b883dd019204ec04084570c160a0cabf8653230a38d42a4854b25a64e72015c02b07e903261ee837102760a7404084570c160a0c06491850ca6102c2f08413293a152c710440ba5a6152471043dd86e20a741ee8df30816363c21a860b0882011421f8e231c5247742b38271283e1192220c4571c42388c3ae85cd2ee910d6a6a8d8e88170f74a858df287bb0a741ee85b11b1e087c21f804514ce51bc33587cd222602441388e29003e38821eec59f053a49dc434886d22261f441ee92491b290f7610f946f1b1d0f1e21f911310c22834a3d429d827632d2064c4cb0ab610ec141829d008649dc88180c910d10dbe1b79084871b011489b429d853a44da1b7c01f211904ee05180a7027638420dac80310021fd488994568277029c6c781b506de0f1c10994ff1ba644ec4288849103e44446de8c5b04a604ea0dac36f078e06d42218213010a37cc9a7840b02fa37946de831502ae062c1c641b586de0f1c10981ab07ba084c21a81b51b72055c6f041b580ae2d241fd84310936477c97790f912c206d448144359be6084c21892ef07f64d3c0be8930878f363c1e38b231c3d00c601881b8878f0f1c1eec085081637ca1e3c36f07ba10d4829808508ae182c1fd8c492ee2277c1e39458886b0dbc04283dd0ad210d46f944118062104221ac45700ae182c5a483fb1892165c8ef977113be060c0e29459127216049958723051650721f5c0230b1d0f7621a836f20a602141f589e507b910d62b4808506de15e46f98e2107d6064c8e189688817102c1b74411a6a206e2205c45700ae2d241fd859723be5dc428981c487d7115c02b860b006a2d241fd92d30b52477cbb8847f096612b43b590f90986060c16b92e487bb115c02b803507f6474c8ef935107d60f1e1fd808508ae182ca3880ff030624c21d0c56d0ac642721c7d5af1c0d0e3648c8a5712510deeb7b8dce86e3012c701436f80960da60538e0286a30bd4276848300c10d3693b9054866f45c432743338ab6132c90e94ee862f012c83c42fd887610fc756427990d6221c17e415b8c16116c61483cc818f194432784290ebe1304175404b8c16001c1b1831700fe029c04f8265283a1acc02585a100721664063830d0bae4fd40869749204e0ccc6678ebb1ca23b04734811b075e09e2025c31704ca027c053807f000e0f143058337018e54f49fa84232e92409c1998e7d199e3aec7288e690096056a199c00700a20cca19bc317013e001c305859f066e39f474c834d2a7a1c8410aceb9042a39421a6c363062e027c003859f1d320994a0e807f0d66182c2c885d71d76409c1a68eb902ca157c2658546869b001c8138317014e0d8c04f8ccf00960994a0e807f0d66182c2c885d71d760f149fa97491ca2056c7344337862e0994a0e807f0d660d8c30585910bae167c053800707ba0144205834d2a7a1c846118579095628045b8967f066d0d362cf8007208a0c5c132941d00fe1acc1b1860b0b22175c1a68579000e409c05383dd0b3e102c2f086170c560d449f482cb095659fc5a28b7116a22dcc500833b0cde1dc45ac88b71296)) (q (ReplayFast.packedGroup 6 0x14340c38b7d138101de01596b308ae182ca3883630506461442f825f04660a641de93af074e526c0cd917703420b142d6914f048d010e141918508ae4ebc1d381a128365acc3059471205640cc021850d030e01da021c03d017603bc1238153091640c46f3402b80860c5c015813d027507a60b782d3072a459c1c0416f86fe0df417f9166827b0d8c09e413b805601fc9778043027605bc611829d19020afa0b7c043204e00ac03f92ef08ae04ec3059471259e09c42cf84c904ca55fc1b182bf0b3a16441a692c102a63fc40fc816f1f4a3ae40f490b483f33e1c74c904903d3094c09f416f87a6151a09dc13b008605bc6aa41e596222c7c19d8b18832f51bc3eb809082df010c0158363013e05bc7f98e7d032e1c8461181e51e063fdc24a811b1eda15ac580419780560d8c04f804302de39f40228ff300fe115c132860b28e24bbc0ad834d1fea11240cb833d0301065e25981431fb64a9c781416f80560d8c04f804303d21c840f2849508fe065c0b78f87261a3c720b7d4d502de42da0f4c02b06c6027c021815b1d6e42ac22481931686087c85641978086085474c4043827607a40258d49008600ac0cb81e90096182c0fc8085047e01fc221974904ca04349fa83a1066208040c993de832f010ca7f81e9009600ac02181970276345404f974904ca39ec7b593f5261a3c020cbc04329fe07a401580430276012c03f8443013e5d24132941d035604349fa83a1046e353467f8ccd032e0caa11bc393043e0cc459582019c9e482473341e98056021409e8042836f296ca449626827b01fc97784570886182c132941d28e2043495f85d32675010e042802b009604f402181b71fd207a47fe82bf0b3e3faca858fd883d3308c7f787211e023154042807f296e21ac3fa884b24d63f6401d82db28b23dac8de8fea836f00ac0218c23027a021409d81b71a36348c2b3872119c2346c03f92ef0992079421a8d1302c64fca0dbc201027a00ac021813b00fe4bbc264826d0e420214a0e81e5086a12443848495001e2a5c0a981b71d023c1c9868f708087012c09e804302763454015809f1cf60114042815b18be3faa0c6c7050639010e042802b02b604ec021813d0402331c68e802b1a36156c03f92ef0992115c042860b04ca0d34a0e81530e120d144428193078d010e015807f25de132422b813d010a182c0f492cf0b9a0a741389471031a09941a6941d2db2054c384848309d20fd402182371d0247347b89753200908de2b48505110a44f4889886f29225b520c6c07f25de01740c6827483d300ac03f92ef0992115c09e80850c1607a411b93d902a60be47eb8c59200a03fc7b8809f1d024a540cb91d90fb10be60f48237040200ac9ec815300fe4bbc264813d283a1c242b48505227a21bc51a8a5b1d0508de132802a83d304f4015813b00fe4bbc2648085013e09941a6941d02a60be43848143036e3f7cad79004836f57ec11b413d810a00ac03f813b0096182c09e8721184607a422d8495092e0f342718351036e352c5d78ce71aa633fc2b393612cae34d20dbc3510056021409e826d03d20afc305807f08b60f3426484950e4204ec025809f283a10d4263873d0bae103424285490b0a19440db8f2f1f324c3475541b78ad22c2c1478291164a2d6c0db83388923182c03f845b079a09b4a0e873d0bae174cba6948086a302140f4847f00560d4415fc60b00fe116c1e684e328e20afa23fc02b086b182c03f845b079a138ca3880e686a300ac305807f03d2116c1e68497027a09b4042813b283a1cf429f85d30c9a151420983ec867315a42a38ea127c63e3a0f4c02b027a308c13687210276012c0f48c0d0672352c6a68ce71aa6132c1a88d4f0b3e507469a870915c90d463908ce72a1619ac69a94ef007621ac16d87f5237a33fa0f4c02b027a308c025833903d2423c84a843b0ac20d44848859f14e640ea1a8c7211e5e2b2443687d102364cba0f4c339005604f41a8804b0b3e07a21c6c11b008a31ba1a8c339005604f4025838d06a10e4e84b8f9d24123cca1c6c26d27b2054c04f941d0e120bf49e9886b10da221c3e8834507190d4619c802b027a012c0f4c721013e07a4ad78e970326297a19cc02b027a02140f2429d88ae182c2e6933a83cb01fc9778457184609b43058513283a51c499d873d0b9a174c2db92c10d3600ec23f835107ce55ca09ec13d03ca0a72195ccff1a4e094c8aa8baa83cb021401581e502b7182c03f845b079a125c132947102b509e613c927683cb012c09e820103ca423c7558aff2122167cad7903a83cb00ac132941d0e12012c09e82012042079417e81650ad20cac198cead27c23e6a0f2c02b04ca5074384804b027a0804810814303ca167c17e81650ad207a4195cadb247d07a679887eb2079079617e85690656094c0f281e91e650cae40695f28403027c015408796262c740438ab306620cac19c8b1b16422cb417f820086ab426c377831c831b01fc97784e909d656e48cf415b82b606321a8c45706a10bd61d7962084eb115c2e6977507ea1bfcb9e418da31256ea0a1c03702d2022209ec02b027604f4042834d02a601fc22b860b28e2099497795bb08561acc3a3815b013e050c13a818d1a7a332c69d835519f9063603f92ef010a115c305947104ca56ec21586b30e8e056c276848300c2) (q (ReplayFast.packedGroup 6 0x10e16381e5008617945ab832f16a504560428c76821b182c03f80de81f7450c0858e0881c7007494281fb0375033e170839b072e0cda060c0bd25bd01e68c18305017a49340f8404d98ca31e463d950b18f900c681390232056542c80a401d803a00862d0802a803b013434b801d0062110c026802b020a1cd48a1874108ae084c8aa87290e76008404084db00ae08542cc869b09764ccc28b8511093a153c8dd9237299221e4819825f068100c622b804d00ae08540158033003a084c2cc860b04be53fc05182350a564904018810d053206ac2d58729257e15fc34d8021004601e4b5f92df0242045203cc033004607fc18188fe8063115c305825f29fe51c4840810d0b560efc1198030809b007409e8371015d00c62cc82d105fe42f49778011019d007622b803100ae08540158033003a01e411a804c80f300ac0188235003a01e41da802b003a09a460f803100665b1450085ab00f21b8c2be8599053a115c02b82150b5a01940ef860b014e028c1dc8513248206aca8d836d2efa06cc2558c03155e2bc45de8af715e61dec0714079805600c411a802b003a09a460f803108ae450c09d802b0b3216ac019829d01f609a4b62845700ae085430581050e56560ca78977d05d612f41f780c100ae028c0d5807902290416920802a81f7015c019826908ae0b4ca9882b700460c4407d92ef0e5613b4241910a809b09a430596c500e6013492b40fb84d207fc1bc802306461c1497740db897e52e2039c4e308a500c6018801d0056166422b860b0b5a0d8ca38851329e216ac25d80df00320532018c031005600741348c1f08ae182c289951b209900c6015801d04d2307c2bb802b0b32115c305947106c616ac13a92410e1200741348c1f081616b4018807f25e21c849778153099201cc16282bf01b63efc7ab90e5241235ba06dc505227a21bc9d99277056501ce015836308ae182ca38801d0a2653c4018807f25de132492092f102a61c842cc85ab04ea1c241348c1f081616b437080db090e182c22b933b035601cca0d813b07c60f9c4b98b0a81b715b42b28190806300ac00e8269183e16b407d810500560d8c22b860b28e2007428994f110f24bbc24384570c1651c41b1802b03ee036c0184105805616ac00e8269183e1b82018c1052d29007601880a70039064679f90b50322412202fd1b32529010e1008b5c803b00ac2d5803125e201fc2cc84570c1649041b19471085609d434d9189030202f400e82bb03e2010c987401d805601fc2d58457248210ac1b185990c1651c434d92ef090616b40a684570c1651c401c826b003a017c0ff96e7051e1d7c9d742c796822ccc1938b3a858b2df415fcf4312a64142115d1cd204d01f622b8057042a00cc03e91df03d612e4115429d88ae015c10a8083248a09d208ac4bd022903ee07d8e1c850f004caf64275810611ea123d09b0dde451a11fc4e52c3108de0cf8286842b1b34ad9412f825e4adc3d9420186760ca45a541f9874e0e8c32941f788ae0a04100852d230900c60188e1083770a64082c283015d033e01181fe80ef0d1c5608ab7157101ce5b08b91170e1dfc5af404385024ebc3af917a806300c402183630056097c2cc860b13be060c03b85ab00e607e40198235020a4b7c0ff91bb268a45fc06780de820b182c01180de80e700ac2d580770062115c0218201228e060c4ef825f0b5a02bc082823500e504168bf91cd0af22b7456b8abf0652316a067c8ed123206ec49640738356451c0c189df019e01e48e68579172601cc55f8b63155259b474940cf80ca077c8e684ab0af22ba453a8acf1552033c354961680ef00c40158457008608048a3818313be182ca38836304be16b401e823f046e01dc0578057046a048c236821503665afc011925a80ef00ac12f836308ae182ca388201047e00f48dd8b29261e0b9c1b581052b3601dc75781f703e251944a1893f123a17a4b864237835608da11fc03d0036009c05c96e703fe0aec17596bf24b508de1b180af024608548e685791271085601e89f103650806015825f027608d405741b385d64c3ca7483ef2982104a0a6c41307dd00c624a803081f738ec6ff950b1c6503de5b38ae316ca1db43c38b6c81b708cc98783e28063010c22b860b28e20d8c0158599006214340c380db0b564b0416381b305ae5db4348814d0986426c2bc8aa71c41036e01881870a1a010c22b860b28e20d8c015825f0b32077c0578065006608d4a7a81ff0276009c2d592c102965db403b81b101b603ec08291cd0af21b9c5de8ae914ea2b3c06787ee8063316c041802b017607e402b81f108ae00ac12f82350276015c0188083007a02ec4f8860b28e20d8c07b821482770a0409d40f7805616b42cc836308ae182ca38825f0b564b0407b8153010613ec05d8200842b52a4a7991f484034734a38848b229e0d54b3c8189042a080421d846510e6201c0e542018402072a10ac3a916d22cda100c803100e212c8e383d120bd03de05d803d157603da0fcc043015d04ee9d7839b053101de22b860b28e201dc140852c80ef561498791de808700ac2d6845701460a0c8c293af074e010c23c802b08ae0a0c9d79185014616b41ee40438056115c14193af213646141d396b304be182ca3883630342217c0cd823305320ef4a4d831f22ee15f4a0d804300ee) (ReplayFast.packedGroup 6 0x20ba1a1c13b1fc50cde21e962c85df37cc19b82ee867b504c9e7932e866f027c21e83371d350ce621e83378242444c43493d286630964376431f808a085e12a821685ff058c17f42ef85de34e218bc4cb28150bbe18f905b1be6027c74d82ef008a12da177c317000e0cc481c843f0b9a181412a870120ba442413882ef14690cc618b953720ad0cb618a8820862f0c5c18fd05b044f118411343179be6027c18b905b063e3f7474d832d065f116c026432d8ad2091ca4f432b8cce44e2193c11b293d0c7e74d8aa51f110c5e04f90551d36011462f431184ae0d0a113c01d20b10886129903524ba0cb4b0940c98b9a032432741998cce089a024c43d023615a40b3972310d221b443992630fa2201c97980712a46073c0028049008e08841d5934703310c16439880710d61fd444381592bc604e40e4848b27350bfe08d8569282621ac43688730fca1f4440380d525e601c4a9181cf09260004024804704420e1c88d954c85fb0ee4b4a4123857a048cb65936929ea566c17542f988aa0ffca87805708210bb62738c4c85cb001c70240e987f6015cb4980e916910b6e3f096c2853b10ec14e42d1800e3822163c00720750b163958628844f089c455841f2a3a118a15fc00720710ad600390828567001c70642af806a167c1fd8b4900ae16a4256847d03d210a41f7429d887e5b8a14bc0071c1d08ae11587f8851b1f84a3c41eb80fe07aa027c4490abe132ca6b804f110a1804a05404f8326132ca6b8165110a223c88988612816201c9849519012614cc30181cb009e50c41c89264850f132c21d964c8477197411d42798d960fca13ac4290b0a474a135c43b28c509a638b806a848f046c78f41c5838a21aa11fc45f00ba17348c283f50c9e0e9caf7423b947e2ff211cc23b07c108ce8fd9369047206c2118c4572c3d08ae3dc839b0f6108a60038dee8427001c84442118cfa1a2a107c8af219108160038e028403161c27c41fba93a59548c241f79ba622bc71141eb82d24b0433c41e980ae120423e87730059079e0b094a083cb44ac0e99331046251020ecd63d1aa9071600187be83770fe42e6845721ae5e220d9c5b5021906462d7874a831f16b4aa5418d84ca4fd43a0953d2a5e05ec0b781e92e610616225935282b75d0c3b386ff0799053604f8e26827b22041d888328277011417b4131a52a2264a244121808a09dca484021831a451c04183cc803b008400e411fac56091a08ac25d0409044e26e838480532ecc01440db88aa036a086c6cd0389042e12a83ca820f11541b541058c2608fa071c43905f9037e041820e819f077c15740c791fa1d4a060c03d1d5d02be2c2865480f30b842c5405f84aa5a12026c083095d012e22593628087095490f403187f6109a015d02b2062409a00ec04b003a0454082805f0e461cdc39a802b0b5a097c018807f0072029c0ad840d0276013406083e900850136015801d0062012c08a810500be1cd439b860b00724bc403f87230ee21c240f581fb046608a41479673061e225c32880c72dce53c421295db09720604965908320f2122c13c836e8087012c00e8031014e00ac2d68115020a017c39a873702b6182c09d840d00724bc403f825f0e460a640608ad9050209f43d4879d023e53c444b84c7164a10941158043230603b418280bd09125afc08981f08063017c018804b003a04143d083e90056097c2d687230e6e182c06b82b5098e041c21481310242017c025801d022a04143d0860b098e10a4083802b01ae0ef41db825f0e4653c4148924d0c9e0bb42c680bd042100c6015825f00be007430582b50062028c07140318056012c00e8115020a097c2d6805f0e461cdc39a80af046a0a64140827d112e013401894f11c1210248b881e7021601e4021405f8096007408a81050056017c1f4810d00fe4bc41b685ad014e0a5c20680cf01be0efc09d82d50215043601585ad021904c608a840d1c12030656c810b164e53c416a81d9018204c2086c05f0096007408a81050056043422f80810c160a0c84086532836037e30585990b56037a086c10d08b6017c00e81050056182c12f9081027a00cc11a829106ce19442c681fe827b0434025801d022a041402f83e900561034704860b0b3216ac06f8a1f1436463c2f1898103f6285a086c0af005608d4019825f00be007408280cf28360d9c0ff858d0522193a083c1fb051a193a07dc1830681017e025801d022a0414015860b0b3216b42d5805f01be043407d916d03f608d42068a1f1c121f1450d40fb8056012c00e8115020a189c2cc85ab00be04342d6829904fa102407d405f80960074082802b0c4e16b402f8235053209f420481068243319463c95af18f9041e11a80a701f5017e025801d020a00ac2d6840d00be45b40fd8107250a048428a92f1015d0486025801d020a00ac2d6840d00be45b40fd81070e524a14114860b02420b8c172818f0502018c214864f07c60e9c0c28973211a2c2c58487991619041e2be8a0116b62ddc5bc8b7b0bc61e54851405f805616b400e840d00960414313860b03760a6404f828104fa506c8b884c7084a041c44b813b021645cc521828700865db40a8902b1a4e3a3480a805f1ef904ee83e90972b5e40fa083c04b003a027c01594ff181215f450081ab164a041c5854121803a07eca0d828f0c9d))))) (q (q (q (ReplayFast.packedGroup 6 0x66c0a44027818a009a0a4c45900ba4ea406f8149293a0fd41fc85ba818b11840e640758b520ac2013c02700ea03140cf97190349067e0c484ef0a1a10f4303819e834b504c711419f90d221cc93088071b3a15a488b418188b20174040862b08c247342bc8097158a060c0d682e1074e2bdc31d818115dd060e173811107ea06062ec973f03e9031603a84ef030e116402e95b90102461413f82910516451c0c083f9293a03142cf902f068207c41b94181824e13bc0c3850d00560e44070d39525a601de32283f50976039a03ac4ef0a1a061c093846100ea06840cf91cd0af229d404b8ac500ee028422c95b9010200840a792d30186183c9b040779276067c0d0843d0c561324275876f15ee18d431c93da80430c74381802080eb13bc2868187024e1164040918504fe0a4401584e7286a0c7438192d2805713bc23091cd0af201d2013c05d2b720204277803f0056060c4ef802707f2167c54a949d205e17440c084bf0576295c0d28221005a0f6c07080770b4e09ba03bc34100ee0ef43a442bba05e2a5421e918504fe0a44145977f228e0d0415d8fb300163ffa0c0c461239a15e4570402789de00ac4ef81830c5606041be8027070a0e46817843d27a65c2c6e243858102017401f802d017a1164adc80e6804f00fc22c80272a220f5c97c41bf85e2520c0df927286fb00fc22c805d2b7202048c296f304f609fc148828b228e0df401680bd01ce40bc1a0955d1c7a4514558437d807e009c2dd9511020e0bac1eb8446830313bc0c1803f08b20174040862b030200b43b583f506fa589417083718bb25cfc1b8437d88b202043159185287219141b8d6a125a5052601f914d093e130a015c62b0056054c0a4859f15d905269d480bb00ba037c01f84590b760fd48a6849f09860b8c0cd8499029100ae02e80df00560c161fc8a950443169c9a8402b80560c14b8e8703189100ae02e80df0c56116405d846105fe0b5c110902f0056122c0c742ff8b5a3892110c62b08b210f427791cd08ca21cc403886b2256221c02e95b901020b5c110818f0916129c24f850125ce1472110ce371bb608841a2418f807e5b340c7957b01e90b5e16b82d525a1060601f845900ba14c42dd83f507ae4532024c14d165e0ce402483250cee18b417f865d087a54a443588870ad239acaf1848b2ae60fe40c042ff9d92167c0c0cc11182a3b1c17f8e5280930d8c0a68b2f0672012421e865d0ad254a44358887230e137c7474049809200ec2778ec926aa06042d6843d06fa0e141c383711d890e1e03f845505e2520c24f9360870b40bc742800b1ce50df65fd8c0700162ffa1b8ce8f036e39aa024c3711d92167c7478c11182a3b1c0248e5286e34fa4764436fa6ca31221b6c8a70c390dae17b900c868f127c99a42138cba26ba0a6c21302990cf66f58ffd0016370a17fc11b067a0bfa109d78d013e380a0a6c14d000e3aa432e843d2a5221a48898120829b001c109836b0b5a3aa41a38007087a23ac1b6814d27d20dbc11290868427167c109436f800e3ff4780866122710db670482251b9d0dae0038eb1213e382c3309413044a2a744368fed1f3e1f445cf96ed02d23cd21b3c2f7205d0d1e0039413210d0ac697380fe829b3e747b582251ccd038e07182b102990c160d0971d29ee4d0c8c242b185de038c1b18283068e0d9cadc823d230a027c0c4856905620dac1b680412d66388c03d8873100e548c0c48e211b7a369c0d282bb06090db6711807b10d621b43fa87d11b7a374c09c8001226d0dae0d08e2085630a0c8c2818900ba027c11e845f08764f4c435887110d2221c3e1886129ae251c25a83f50b7a388c33385ed1ba601042b48873100e548c6f28da705620af4182436781c6027c10243558e1e19a4035434788c2007404f8e24865b10ec2ad9538864f22bc6da40e381c60bba100c32708ae0fe4bb88200864f116c1fc97890b9a5dc425d85870c9a1d8c928420187f24ec410040e381c62cba158cdbd1b4e2f6c05b83651bc9057619683de81c7038c0ae961106a905760718aa51d9605740038ea906c60d3476383471ca618b4747415d82ba14dc754415d86c60d34763811b0ad202cc0ae84d100f621ac4368873110e1f943fa87d1100e5c5c28280d324be4cbc0e782b122de226a071c36301c60c9c7da8461003a3eca193c3270cee1184003836706d601141b690a527d23cda1b6c01d205e31fc79a81652502122c253849f26b2105484c436786da0d9c1b790dd0b3e4fa47b1436f808a28d462f886d0fa244dc1b793e91e990dbe8788f65201e1154026436788c200741b38461003a011451a8a5f18be21b40c487d1226e1aac5cf81691e950db61a88ee327d239721b5ceb3003a3ac2193c3550ad20c9a1b3c34d21b10d56765835188c20074764434d87f2164cab9807f2f1206ec24b810c868f15a4333807b033321ac443918709bd038e0718569000e0d1c38b825702ca1b4c0cc8f9707f23ec21a3c34701b218b47774347823615a4a4f8e6a81c719dc1a68437087210fc21d86f1068e05941aa80e306a2393a1aac2570e2e15a4369819907f23b6472c835189ce1a821a3c43f08723aa40b382570e2e15a40cc8346869b1bc438b82570ad2059436a93d2868f15a408d86d307f2527c76342ef85de34e2005c4d10c0e0654129881f0016) (ReplayFast.packedGroup 6 0x5c4ae49783276e4fb46f4801b08e101860c596dc805b009c03b8df3043a387c1028461003a3894230836300c208f414191852b72017422f80810162388c33381f7008216bcb59927908d621ac8c3817d09c208dc0cd92d326fe5b9c2ff849b0186501c016857f03de55f20becda71b7a482471040b1a30a56e402e845f010200fc25180b102fa16bc2cd84770ed6044401681f1035a525ca54417d847a07da058c4a309c205b45a784d480c3118400e8e25010214e430885ff09fa0a0c8c281a12b723094af5823d00ba117c0308e230cce02c42d796b324da2a6c02c84bb07ea190ca59855900d61c240bf82fd02f902c60c4861108c200740f583f50c860882030c5390c2217fc61284db0312118400e803f068e179c936934903d6147c28c806102a61564b66802d0162388c333832708d621ac43991870fea201c30f813703960ca4ad3421d840a0d8c70f8201043a363c022851a843b118400e8e251c46199c10e8d8f087e119c43687d104775bb46d3421d9c46363c1a3914b0cce115c26d843f28d6119c1388869222647ac0c491e323ce08742d7926d20fe1d8ca278556843b10fc9a9832683a358d46f241bf88b2020426d82f1079a18343229185021a08720d3c45900ba02040e884bb2c7e527203bcdf300ee08120c7c0071e5902f633081be80ef2cbc0138e1f018a0d8c71285ad2e32020422c95b900ee069c05e818f1c4d069e2ac81bd0e6a0304a67418f9c46369c6e98661023606fa060c4a10936165c21640bdab72116402e8081007e128c96285a90b2e10b405e802d0182063a03bd71908b2020426d92d32b723894178860d27ce16b4a4193c700ee06240d381a10ed20874110d4b30ab2374c7118da71b7a087c08d81551009087626d821c80ef116404084db25a656e402e80772309087625d853d085a1cec28c41fb8ed6462c26141f58ae2228c34941eb89b614f49a48518837f548499740c5818a389a0d2c21d0541067e366827883333b8c3308ede8307403c3308ffc830336543308d9882ff147cb9982152179059e2518c6082bf10640aec15909a2095c0ae406b86da11aa013c02700d603820a6ccad19560c4465e404f82ca0d540274049a2260122070c0071a9101ae01382ef00d6027c0138cb48183167c22c805d0b5a0b5a035c36300d62cbc6688d6502720804060867701c2199cb088d08818310fc6b28139040203042b4846910d6461cab28d2a8293115c01d816925021a8404484a7085e139c14594710ca2174c0f5413988c200746b140e38c320c5a060c6671ac101d6230801d1ac901ae597806b0cee01d406080e280eb19dc2cf807501c73344070ca9d1a0501ae21e80e100d615a4071865d2e5240bc68585a70291038e0718139033211a209cc6c9153a33ea071ccd9153a342a035cb2f01c201ac277856901c6115427386a10c565ca41fc95730b260dba071c1f3087a11a44359187110e04e2035c0e3029a332466a8cc519b21c5c0af865d00d5053607184ef029a19746858d7315aa224c0c580cb0fea0024980414d8ad210f4234886b10d2221c29285692b6e13bc28282c10e2e5344ab7902a8293002c68f40e381c6332466a8cd902ca197413440e38ad210f427780e302920fe4ab9848b029a19748178d7319e6059c9ae414d8ad213bc234886b110e053408741498ad210f4b94846910d6221c8c38148829b0534697816327f505360b383330a121c5c6b941499a5615a409cc4df1ac5043e6718cef29ae33ca071c03b00fe11840b4857901122e7c0878251099208ec6b995611a3d03862cf8d610cc233442b485ad087a11a468c8d2b10d644ac1e040498326012418b40dfab6a0832060c65d1ac502e696b8868812f180413b825503a649fc002912c80eb19846b04049aa0e51ea015d77100e9009e17780e30092027c17780e3009205341b1802708c201240e6856906c60534024802b012e049c27780c1180605fc05c818901be06941fc859f293a028429e8a7481bf21cc40395231b4d02e622c805d2b72020405c40c186c60534024802b08b20174adc8081034202e68c28e250b3e038204bc461009207340a6804900560d8c22c95b9010238942779395037d00ae2308049039a0d8c0a68049087a18ac05c81271c4a13bc2cf8097180605fc0c09185052200aa04bc4ef0b3e473422c805d2b72020421e862b0182062404b81a510d2218471081fb065a12d41fa85bb07b200b406180748183116402e95b90102461413d80750d2a50e454a83f50d2a1dac2d681dd07b200b205cc4ef239a116402e8081007e060c06f80b903120304a4e83f507f211942dd886b005a1fd405881391b890306088876b035a130c01682e1292e1a5423e80c103b902e627791cd0306037c01f845900ba56e4040918504f609fc148828b029252741fa83f9287211942dd868f10d600b4191888701720bac15c837706f2054c38483451c6d05268c2827b09de060c01f845900ba02043b5802d060a052496884c303b61a44241861482930424040805d007e1dac016918504f61164277853107d60f5c06040df80ba56e405b816b01be052417396cc830700fc22c805d0102167c2d68531033e07d40c181ad05c20fac016876b06e20fd20fac45900ba02048c2827b07d600b43b58ad107e9067eadc816b033e12cc8fd419f82d6)) (q (ReplayFast.packedGroup 6 0xe412e952f2a5a03347458e65062a2cf2061c125087e0114061803904ba54bca968149065603520a4cf11022a3baa061c1490236030c82b40d581aa406a0a4cf25115e3bfa092c461003a05dc5cf812c81ab04547c74087805a009c0358061013e021c74d40d384aa095c73c952f1d15021e2308363005a01ac00e802700c2414c03b843f010e05c409380d3061a004c8ab8189048e2a4a069c171173e316c78f8171008a046c0b096ed1fba23bc3e780a184aa0792043c461003a01dc0508f1e80ef173422b807f006e05dc9fa830d05164774187864f085e184c91796e527fa1e7c925406188c200741b1820100ee021c03080d509c2558c0b88611173e034a06ac461003a027c7648461003a3ecc9868f4a81a716cc25086b30a3d0186230801d00760c34100809f08ae05240bb8c53173e3ffc764843f21b2087c0308b42810f118400e90ca80ef0d8c100803b013e01dc18680d301aa049c04381712a5a2e7c14a8ffd18b64b843338a8902363c12043c36301aa00ec186809f00fe021c73f825d07920334735803b061a316c090c257062a29fa066c3492c56495a043c0d5040200ec186843f008a04845cf8153010e199c233886b10d221b48c391130fa24f54b7680cd1dd1021e21f8fb1008a4c340c593d5010e3c5a090c045087e3ff4333846710d221b488987d127aa5bb477340d588ae080401d830d013e05240bb93f518a62e7c1288ffd18b6199c06a8e61036e3a0a06ac43f0eaa119a069c03b061a080404f807f03be0484970812701a60f2406a81712a5a0a4c0928667043e29ea092ce5903ce3a4a06ac8af1ce239647498125062a0ab429c962b1509034e186953701a605c462d80d51e91034ea9b8045087e316c7a48fb102c2034a090c03b061a080404f84570292314c09088af1ce2049674980431db10486022953718be434203bc20100ee0484092825d02fe060c33b8127032a3a447688e5504ae199c54041959e8a046c8c986672191060e7368ef106563ee20bfcec3261a3d12092ce811ffa0cac783412180fe18b40a48121173e054c7d6812518363a440db8ecf0277125c1a3926c824b40a4022843f01a504867408f7118b610fc022811582ae034e0c593d5010f2e3c3ec40778402083a035c02d013e00b4013806b01a601dc0038e9680ef0b1c003904100ee021c3838f1a81a70ad400380d32116001c7548007022a315c8444115808a0304003803b061a11840bb956d26aa0d9c7f640d3800e3aa4003908b00760c3432e80bd024e03040b8818f023629dc62d40c1831e001c9868f96817b4fd412896fe80d700b4013806b00ee414c74d808720b6416478f8265017a3f7401c952d014102f6132843f014205c48e293ed22ae0c4c0c491eb0fb244ac303827703a6093a050d30d1f11021e01b8177061a4d545cf902f20e60d0c7514077a0a6021c74d843f048e01dc01c825d173e54bca9681531e3e405c7c4818b26a602cc3ec87dd0fca1fd48f780d3038e04da043c177173e3a6c03bc04520b6085c7ee406b86c601ac03b80a10412021c2d68ec8810f021c01d830d00fe3b24132935518ae054c1e48115017a15b42b18c171d9a3b149e392dd018104567708e5d1d2a3a1c73a871d265d02f605e8ffd18b639247308661016611ac435886d10e61f9489587d1100e553497981cf062a0cec31e40bd817a39647498e710163480c3f4881f0329021e01d830d02ee47c49fa8c6726aa2e7c8a88edf04a20a4c08a8199205e0c8410f8086814300ec090812701620974a9685ad014205fa058c121024a00ec0c18c570162315c01d830d18b604ec782930d1edd060e21f830d205e0284549818b0e2643cc7b28fcf201e087c0b081712a5a0a4c535417f887e52bc549412580760c342cf85a70b4640bc05082cb1e963ffc9868161055a1a747d94121808a00ec186817723e24d545cf902f010243741b5956f05ee060a040c45518a501de76190cd041601dc3838f4480ef011403b90c9218e1984ab74077991a0e1c865406b807601ac14e80770102048409281eb04ba54b405841258076049412e952d02fe394c76292091cd505fe32e80452ade4634434886d22261f449a996ed1de50496300830d024a4634435918702fd049632e80452ade43441128ffa824300ec186817727ea319c5cf82512dfe06b474a8e75036e3b72040c03b061a169c2d191f10596049c040803b061a316c05890011e9a05c406ac11b03cd02062d1803b061a169c16586010cba020462d8e7f1d8a0964ae140818cba0114ab7902b1e8e1a8c7fd407780d6433476191cd29c621a48899249218d01ae01d807f06c6115403b8081061a314c26d92d302420974a9680b10076115426d825d2a5a04d45cf815300fe4b4c2ff830d18a61974109918d10d621b443991870fca1f444038c5b1ca639ac08d80d50166122caa694070556156403581cf2c560492090c12103d73b2c0d6d0db2a6e4002090c5ff00760c348c6886b10d2461c889812102ff3b1c62d8e7f02fb09641d940c38cce464a040d0cd04263b0a03bc455007601fc1fc95732ee202041868c5309b6126c96992510dee1c0c37e807718b602c412b843d08aa59ecaf388a50ab215b488994b323da12fc0c481a923d60b840fa8ecc81633ed47a6930d1d9502062d390cd1d860c7c7fc4077aae6) (q (ReplayFast.packedGroup 6 0xcdc66c40c18ad24f4c43588731096201c0e4811726da0a1205cc00b00f6009c01c82650286026618d8cea80f700e465a406780f63362005c0390132002c6828d2d062a019c230809f19a610fc0c580711ada00746b58257022a000c000834a80e3181c13b82450fb21fd48958059ae2a04da005c0990072118404f800b003a0b0462d8d030ad2021a005c0391a06009c1e180390132027c005961100e1002e01380390132027c0338c5b0016584466d400b89a20f0c21e80591412002c303800127761f649ea8cd70b42331a04cc039196e009c01c809908c200746558569195a05340af8cbc813332dc6558569197e0f0c21e84650dea21aa03dc65d019635ca038ccc519b20e2466d40678a4a34b40ab8d0480c32294bb0405d87321ed2023c45b0976173492140398072027c01c807b004e0d8c023805d08c20074b77927914e501760038e0308c20f3cadc81a700c1011e013804700ba001c1c7405d804e01ec01c804700ba56bc869405d86c6019c02e95af08c20734adc8dab1c6a38e408d913b28c6508c06982831092214c12881bd230a44443ea818923e64cbc0388dc11bae08640cd96b32af9017602e8e210876296c2b1886910c2031414182310b9a461425a81330c9d019e04c80672b5e38d4058d27901a5026623081cd2b5e38e2033c05d050608c42e69185047e0444161864f02da02648a087392e8101661e180b92825011e1028e25007211841b1804700f6009c0e68e27019256e41e784611c46508c128825700b23792023c0070072009c0339089000e022c1e18461039a373c5e88bcf008d019e7128461004e00e404581cd01620f0c5f68ddd17d6011e12a81d32276011c1c588511092046408e80670436207c2ed40b18192388c1ea8dd280b3017422e82832d660324af0918500b22ab40d082b7077245e42c28b7f0cfe5b1a01cc02700720334ad78ec480ab046c605403980f62cbc01380cd018209949fa8461003a049c765826527ea0f2400384db00fe0f3c230843d00aa02c401c952d1d5203647358455062a0f34b1583a5151d02c621e805504ca02c4061405580aa44ec2ac949281634fd41e48e7f01b202c40b0825301aa39aa061c26527ea394a060c0cd004e01ec597812104c209741b180c101860f2407e8e7f1d9259146008c05008d030e03f80c3092e001c09f84db0eae06bc2b88135245e492cb0a4121804e01ec59780cd01824fd426d807f024e0f24003813f079a049401c952f2a5a58ac7648e6b02420362092d3f5024904fe22d84551d6504961e48ec9182a30440238e7e81fb396c7248bf517e2011a06ac17114d9030e1ba8ee2817b1c44aa14081803a389a023d13b04aa582ca3f88512746080c023881f034901ee03d809f0101021e302815c810302040668351004e02f406680c3019a02f4040807b004e021c1e182871d89021e0438e7f0ad25494302832f1d1e05747354087a276213c411913d10da15a49e9841707be021c74740cd976e009a05ec027176e3b0a043c26102ea5362040c0bd004e02040438eca81870c6c72940c1a8ea3b22040c0bd00f6009c0408339008a0c6cb088a3518be3f14435886d2eaa3d72040c027017a0304040831b1e990206013807b017a020406080c327d258447da40c38636584452f8f6528863f3a060c3390179020606080c324d63d341e8848b154a3ed49fb80810509030e411886d1469030621f8550817b009c7619403219901ee01380bd0182118400e807b1c3e15a406180cd2a1638da066c0cd01a7199cac840cd87860a1c71a40c3819a0a0c06140cd800e118400e8e070876132c93b886b1c160f0c9c540c38ad246142e681890c9e1d3c2208e2080f7118400e8e250186033403d8e22819b0814064c45f0506017406491848187001c22f828308c200741e78e2f1c0a01748c280c91c5a2ab4a31913b0cce16f420c88512b2215543e185590ada18742f58e330e121b3c8e440c1804e387c5918d8e817b009c70f80871c4d0276aa38e22810f10f49ba40818312045c8df407ba27646ac03d406b800e51d4706402d908e5e241fc800f00321b341ed8c250375009e013802d1a7101865568413037e5272013c02d01c200b4013846106c601846ae806b003a358c100809f00760c34040825d173e54b40a98d6118b633446818667087e062c5c79486810300ec1008081061a358468c8ceb0182316a040c461003a358c0bb8b9f0076319c18680811a32316c68180431abd01ae0308027005a357404e806b01fa01ac12e809f1aca00eca96830d0c02316c6688d0304ae09dc18a85cf049501ae03580871aca030c05e8d18818700ec18681f2817b358c04f8c5704a63344681818b0591021e01d830d010e35ec6998d21018233d2043c60119d6358468c8c5b010e05f2035c59f1ac6027c01d830d017a359466885cf00d502f612b8c5a813b018401d8027005a3574186808127ea319c04e809f04a202f466c8d7d205e35cc6858277027d02f663380bd1a6635d40db8d0c81830cd4043c80f05e501ae93e8d1880c332d4016c027005a01ac03082bf010e001c04f8ea8810f021c15a803b061a001c09380c102e22e7c970818f02363f9c0f39020810f11841b1838305690186035802d004e01841138027005a01ac030809f00fe414c04380c31d42199c06988af1cf2) (ReplayFast.packedGroup 6 0x5cc0b7407b8016005c5a4849b09420fec02b819f014e4d3c34b803500f6020411a93110b3649b405e8099268a07fc128829500161a5c06295e71c4903162b692791c521c94063409984b6026205ed511276a1dca04cc099085211548a987732a6212c204cc05707de5444a9889e88103313c13a8c1880f7002c1209515002e169c0538431269e1a5c0518e2500f615642b6927901b638a4062812880f7169c16795e680eb0da40054017802e019600580a70409013e13b810a80930ea41db83bd059900ae053800a802f019400580a71c4e00ac00580a70ad2028c14e804f010a0fec02b819f00ea167c5a4848b0b2e01246c981810666058c0ac81651b02360c00b8d868093002c1fd85971692122c2cf808500ae067c157927300f65c8c43480491c4101ee71a84cb1126221c9fd81651f9a2cfc6f540758016028c1fd8057033e38dc6cb80490326200443494ef2e46032c71e80050012090499091d51b8a045c0e48c6f02ca36bc5a486af205d00ae015800b07f6015c22a83ef097602140cf807526c20d641784075809e4374015c02b00cb177c005402b801600ac02780a705fd00c616a84b08057002c05391d7087a0fec02b845507de12ec051804f010a067c03286630cc201d471e8e41006200ac3bb833c80eb002c1fd805708aa474c02790fd23aa0fbc25d84bf014e028c042819f0b3e168c2e892510bde0b7c451875b018a1ecc09487272ba60be4817826f12a203ea032c43d0016474c2de83fb00ae067c234886b10e2221c459806500622d2407f848b2bc602f4b0040659b2e181c04c404f8016029c0278e31009e002c053807500f619747158d9103260aa4a76404f80f601d4040800b014e0a7403285691c720cfc265804f1c7e199c234956f10d200149c84081801601d403d80a70ad2538c4348e210092363a027c56919320a74042800b07f6015c0cf80650482029c8ea8e39067e2fb408b8193009e37b404081c9100620048f7888701c65caa040c5a30b26054c0b181591b62371c35792c1046501d600580750102389a062c45523a6172c2e883fb00ae0fbc25d84bf033e0b4cada86df045e09bc92887330eb65562040c0810cba10f4300800b08aa474c2de807500f6475c6c894e310e222cc04cc2770c7d020604082510132002c1fd805708aa0fbc25f91d3006a08d498885850b4e54442ec81ff05aa04a40758b4881330204005807523ae538c43591870c2e0264b4788f2817b09dc6c14099801611548e9808104a216f4300865d087a01d48eb94e310e222cc31f827110d6461c443861721fa137cb5295a68103002c03a91d72bcd01ee051800a80eb0fec02b845507de12ec8e9807f2ae61ae487e84ad23aa039406e938927b100561338175057a076c00a402daf121a64016406789ce0f32030c75d1182193c21783e52539009e1a384e524d9002e00580268073173422b928b28da130a005c0750072002c05e8099087e01ec130952f02f6518ca6c8ffc807300e4003806700ea002c05e8cb104c254bc0bd806080cf01d40408363001602f401c807b08ae173403f8261061a54bc0bd8013001e08c410a80c52b5e019a062c42309b6125c25d86110d361cfc9b8851f0a7a14ec35e91570c9e0e741bf40bd807202f46ae40c390960f0c37240bd9646026205ac45b2709020601c80811ac9026603d809f00723342040d47500eb01d401c8d6280eb01d401c80e080eb01d403d80390132002c621826d02f654bc009800f0102551c05a954f1702455c9f68de903120c4c05e8cd71ffa181c13b824503a6311a05ec7412ae2590205ac07b0132063400540998072026421e8a72813315a46ae4081813e01ea03ac03900e901de230808080cf536468e4061a9b23452005c00b00f6019c01c802700c234ac09c8171173e0262030c00b00f6019c0b88b9f0072009c05a86c91a66344403b8277205e4a3432e881b00c102d60b88b9f00ee358c04ccafb1a3101de0b884e104ca47140a5937d27da0e7cab8802080e313840b6869e80cf001c0058039004e0f0c230836300f6019c00e809900e233ec3648d27205640bc21f826b1a6201dc67186052ba101c6681809f02ae02d421f8139062a095c3028070816b118400e83c319b2335421d84d32b9d026603383630072002c03d8d2b00fe108c2ff8461003a027c003809919fe3314685805d087e095c68780b50cd202f204cc09f0131030618a80708133055c03f84230bfe118400e8cd1062a10fc03882571ac501c60c587810fb24f5400180012df6093202ec4db08b604d42b882a5107a1d7425f84bb035254ac02e4067807201ec6818d2b013e055c18a8cd1031601c46b2400b8072357403d800b0072009c033809f013215a406080c508c20074061856906364ecc90d810e818b118400e83cf11d1030609c81f3018610fc0b283c301824ecc0c486b110d5030e66a843b09960f0cb264099804e00e4005807b00ce026405cc4e708b61a82033c07b0072009c04f80b9018a0a740338d7d1a662f0c5e08d75009e336a033c3c300ce54a443480c30d92012481540c38186012419b8d7280cf197403340c5804e00e4005807b000e139c0628d5108aa1a8418d8cf4818b02e40138039001601ec0628c5b06360cdc67940c589ce4fdc99e81a3063a4fdc0b480bb006e0f3c8a792f88187)))) (q (q (ReplayFast.packedGroup 6 0x169ca42844b196a38947018df30c020f140698e21249251dca0c87d90fb6046c6de884b0fa2369c0b680bb23fd034e65a85a71be6389470194852d0e1f3442492f3295a0f446d38117091600f4116914918b604546de40c99c46389442d8e02818f0f4438496bc818b002c0628d8f018e32d46e9804501a6113406a8e2307fa4ad423a93a11c421564714860704ee074c92481930262012c3ec8dbd04a2094c895917d0192316a06accb5043e01142258277032d034e65a8dd317b6380c0698e212492064c3ec87db22561f44b768da705920f04128802918b5034e2b793772d0e1f643e6912b2dda0f046d3916b18b503263a08173049e0c4c0b740c79b1e18ac06480c7089a034c1fe84752742156465a8e251c4238a4098865b0ea236f4041917d02b6049c6d3811b1545034e0648cb5019b388c6e98aff1c41031e06480c7196a388492487d910960334067d13b1be5033665a8e2124921f6c3e891cf0475032606496b5019632d47118dd329aa37ca065c56f07ee2d32064c0c7256a10047018df32d0e555a063ccb51c46374c9508e02818b02b400540c38ade5e0a003c00703b103060038bb0817b001c7d140b1800e320a051c007215d027600390aa8133001c6ab4085800e4112040c0071e7501f600390b080f7001c8594079800e42b203bc0071a8d01d6003907880af001c7f8404f800e3552024c0071d6d00ce98581b2802f001c854400b9c22001e00580a7053e002c0538461002e00747138033002e168400340338016029c71195470065001e0058017014e01dc003800b014e01f402483c3009e38840658e1e809f002c00b80a7040a015c03e86630cc2021422a82151c460ffc16e83f1097e12ec2e58e290ba2228c03c87610bde04ba024c00b002e029c03e86610b71001e00580a700fa198c714807b009e00cc00383c30016005c053843f0e6a012412083ff2d92181c13b81d31c42064c12282c90fb20944129912b1062316c12784d300520c4c04c8dbc809301f43308e3500924f7452d40078016029c0038e0703260aa452d404f8016029c03e86630cc2001c21f8017009e00cc232886b109601d41e8407daeb200ca024c0491c69013e00580a7010a49e4afc8bdb1c46380c1ff804e80f75bc4005407980160ffc02b8017010a115416e83f1097e12ec2e588a305d61b7c151812e809f015c027407589164f1c714406b82ae0302032c16b011d005e00580a7002e3892027c45507e21b041f740498326091200bc00b014e002c05180170092363c0328205009e002a032c1930ac60aa4a71404fa85e389a015c16b0245005e0158e23002e02c40194049802e3882019c02b0091005e0158016805f0a0403c9672802f005c00580a3040a1154a1783ff2a1e16f46c78e270cba09dcb4e4017802e475c0248033005e10fc9d9886b0186388a019c049002e002c0518d911b9238b2017c29f0015005e00580a70016028c6c7801700160814a178e231b92012200bc00b00d6005c017830c802f01ac00b825b001600cc042820500ae115410a804f04720ffc16e950f097612fc2e885cb0e7e019409482eb02f20af41da838080cb08d405183b92b6a5a52027c00b0146327cb048048802f389c005806b010a005c032805708aa0ffc16e82152a1e12ec25f85d10b961cfc0fa8dd31c5215b417d40178016028c04e80171b9a36240278df880d7002c0538e270016028c035805708aa0854042865d00f60ffc16e950f097e174462d8d8f04ae09dc03a88a503a259f4714870903e901ee024800b014601ec6f58dc91b0d01ee12b96fe80d7002c053800b01460acc0038d8b1bc6095c0354075a226206cb2d949080d709dc32e8601231a0714a10406580d6005c1144049802e37ca01ac887246900c622b91d30ba6015c1fd91df285e00d403f9573021a07a424b91532a6601f2010c07f0275005e2308017003a002c0538e250016005c01080a70d2e080410240218016029c711800b014e028c6c78667087e005c010800b0062029c8eb804900ca11a4435918710d2015c1fd91df046a5454084819f08ae01d412d86970c0a2a746ef8dbd1c4202dc25d812924da0adc18383192d3e1872024c00b08c2005c00e80810016029c01091d701460b4403d80491b1501ee21f8007277e373a03ac00b014e008470f40318016029c00b8461003a389401885a718b6002c05180a71b1e002c05380211c3e10fc1b28e22806300ac01840499b0a10e49df403188c2005c00e8e250042475c2308017003a09bc0058697006a01d4100840504820b9401896c90e2e01ec0038dcf06f6181438b81650e1a188c40188a50092206cb34829880eb002c0108461002e007403a808188ae474c2e98c1880f70b942b484610e9216045c48669052d01d600580a305ca00c40038d8b1c12373c21f8667066100c66e580cf1bc5008600586970146005c01a80310b5e08d403283fb00ae4d3c2188b4908ae54548ef97710936166c086915313d24dfc0f1876305a60c0c8dd80230aa607fc288825b00420412018c461002e00740058065285e020200bc00b014e389c003807b00ea0214005801707f6015c9a78b49033e4f9c24d93610e52165c5a4859f00625454149862880630fec01a80bd006227a408482d50bb203a2018c0572d260fbc9588429006101ee03d80748133) (ReplayFast.packedGroup 6 0x37940b280ad0136009c57d8e290e92374c085803d0916048c0c4958b21360c7455594970c4a03da091c541271d016e7018df3023a0154b658189015a016a07ccdf30c2e015404580711b7a02b40c5805ba75632d2029c11d08a202ac7108e03024638943058051032611241b18055261203e43ec87dd0e9e1fd444a80530602387a029cbdb00b653fc0298dbc824704740558e210326380c9c780ab1be611241e187d9024658dc70f41238fb201540558df30c2e11241e1808b00e2592c6de411d8016048c03a8051088a00740518085078601540928017023a02f4094c60501b5047601b8085014e05a405d93f7009e062408e412580aa00dc22d89ed0162022c07d830d27ea03fc2ff8c5b04a201ac05e4123801602740c98075010a029c9d5804e81eb03d47bf4121888a2d0a00ac219038200547bf411d808a23ec9c7410f8e2e043a08cc3c324f5045e9868dbc822b01442228e1f152236f2089ce21237a36f2088d7512dd90406139856b26f6073c09e88bc80ab0154573808480ab044402a81008217042c1e8411180aa0202080c0ab1b4d015602a8100820f1814083410f84ae2132086c0ad1969042e91e937a8203042c080804e821702b4084c0ab19690406053800a81f701fc211406f843e095403740f5888a0c42078c40128ba114402c8613040e194a04dc4510eba15cc04d40d790aa4b6ca4a842f01f5032e1fe9675242a006c2bd40bf8e1e199430e40b7816e3dfc12b8717150502be04184e1079901c6065807080e70074228860b2aea1d741fb80af0c99007e00e84510c16007caba85730eba193403985f5017d01ce00e95750ae61d74078872f08a2182c326801f28e202b4207828f0ba60f942db929d01ae57fc03940f1803a1144305864d0f6a1ec42f8830901e1016e2708083079a016c0a0407188a201c2012c4070c2205ac445802501e903ce2398b0e819711442708dd501e6032c08040ff80fe4cfc0e192070172139c18c922e819715bc8f040c389c20f3430880cb022641fa047c45109b615bc8f081790dd2030c252849d0e7e41fc2e98651051e023c09640f388a2020c270816d0176479c99f9369083a06c418c955305d248bc07f80f32bae15d41ad402f88b60a9441e8111035207e4017843300b9041e12b87111099041622d8c52820315bc2288083020103b626d856f08a2128c0b391cf0dd24cdc35988d701da0a942a68763249503b608881a9098a00bc0fe402d805a03b4228808309c20f34309836307ee11d4bb8850b298e003c020973907de46c40fd40ed9baa114404184e1079a18441fb977101964daca63873f00825ce2071d4d71efd00c6018942f189d02de21581908037236400c800f00364a2c25f85cd29c2011c3278281051e083436e85fc813718ccba5842f10ba0b6c2a94059807e1004a2a83da804f184c1af402388a20fdc1a380592ee249b405b825b057a03b409d80270ec6054c011809b11aa038c2ab40c980b203244ef80ec82070164059825b08a20fdc915977108ea127c2bd859b24da1ccc1dd82072ab20a6c5c287052976008c9bf4101892e03fe2708083245e3182076d22b08a20fdc076847480b30fdc915849f00b103b660e80ec81f7184483f84b5020103b624f80b3007e5dc4936907f040e194c147828b0276008c0ff94bb01da047c3a486d680b31ae4228847506c603ecbb8928720fe161432680590a760fb207ec08302e615bc91d867518490326059845107ee48ac0649771264503d604180f5080e125c308927281eb00fc05d84070c2216cc35d80f52af65b3403140fb86c60802075c0eb01a1019e227806681d712ec93640e988020f6c2c985a3042212b4240967881cb098c16240338066531a071c30b297502de05b95cb05d20b6409540638106018c0dc40e1a62a47aa06ec277158d036e9dd87d927a9024e2d3809301a5036610f846e812f112c04b40c98d22032206ac1ed002d01661fb805880630a9c01840b38d0a02ca067c2e3020d032e250976e81931a1c0f140b38cfa1a0c33f926c80c7040c03140938b4e010406894c7097616bc256400d8052029c0558057001a02f4065817100ae049c003808100d20c34009809322ad01a60b88f7f0192079a006c04f008a062c0c287d90fb61f4406787f50fca013c003808100d202cc0aa954d236a078420d800c8127062404940cfa7ea0944164409382e20b240498251062654b400993ec81974fd413081ae8127112c303827703a6311c04940c985961adc35e95d8818b02ac0538b9f02e205dc06240c781024c3405e40c5810202f4986804e805300a470f4059889a0fc4887800f298d00a600580c51b1e031c2d08029018e097c315805921fe38a47118e210cbe15943a88b8b08e62e0a02cc25f0aea1cd431485ab0c1e08ac5c286e706125a02014c0c704be02b426d844f0ade47842258cb5008a181c13b80910fb21f6c3fa912b0fa25bb46d3802918b601c46de818b062a055c02c40c79b1e0324226844b015a18ac65a8e250c02031c710819324921f643ef87dd109622cc44a80cb07fa4e8423a8e290ab2196c3a895010a69032e06980ce818f5ad465a80450896388c0658df3018e1f3c3ec92f3030a47ac6d396471b79034e22683f700820344a63859b08fa130c17385d928d9031e8c3884b018e5a32064c0ad0192)) (q (ReplayFast.packedGroup 6 0x2443ec91870c4500ce0118601005e1c5c192803706c601fc00e808b006602ec05380c10132469c27381a3033a4df406f80dc8067008c00080bc801300cc05140058066028c011816908960c4405e4001800200142258009000100ce01b872104ca029c9aa8f7f0286054c02780450046112c13b80910fb21fd4ab580bc80031344300844b01b62bf400087fd2dbd00c6279927e805f535c18b888480130024990402d869e092a013c1d304a60c543fd8994802b0fdc01f801526c1009613b828d0ee900462f080d109760fdc1b1803300221134bb880e6804701f400ec0130039006e024809f00150066009801d015a042400c801b0156033200dc013003a006c0074021803a114405580af0c16389200fc01d0037167ca5340198026007400785ad294d005624f83da8027005405580211c3e007c6e98255002a185c0568cb50032369c093801302c6046c137818714d9006600780ad196a181470f802f04aa074c5eb8bdb0c2e008c70193990842388c13880f08027003c0568cb5008a181470f802f17ae2f6c6d38127023601bc71184010036004c08a8e028027139c6d3811b1c3e058c12a8bd7001e4ab435f85591c521c3c00c8189004a004c0a5815106ba0d84541402581d20c4c02f4021803e374c12a81d3002a185c00780ad196a00946d38127023600846f2826f055a4b8453e4025a4de473c70193991c4500860568cb5022e003c0568cb5008a2f5c30b817301fa00b47108e0324920f1405087d8802b007c0058021002e029c007805704aa18144f6804f008a00947bf81650e2e036403c834d00ea00541e28445013a036c05e80b90102049c00392e1055a14a2012c04f001e19dc31680c68043003c01d8057061a3dfc053804f004202f498680430102041404e402180ae06bc0408127000e01a200fc02101561814010800f0b4e388c5eb8bdb08a2007c2778617011602b465a8045005e00c405980231c060f14222809b01b6009c7148dbd01ae199401288a503a1008e0568023019100c6302802f0a42003c0568cb517b22f546d3812702c6046c01883f72dda380c3e787cd0fa6111404d8887222621548f78e292a324454a738101287d00c62d38e2309de010430b83db183a16bc2da8e290e861c3c3328aa0805f003c0568cb517ae13bc30b8e210892132c18b838d249222146d387d929ae20c46f283c50206380a010c01f0016003c30289ed0162029c12e802f013a116c018804d0042549405e80f500e900c6027800f00fe13bc30b8081024e001c98680bd181202da017c0a7009e01145cf8153262e0c5c00388852a4a038a00fc02f015600bc007803508060fdc018801f08b6185c0458e1f196a380c26d811101da369a01ac031005e007c22d8474806300bc00f856f03d900be00f845b0c2e003c05889ed0016005c302807f2a5e16bc7bf8c530186095c04080bd261a01ac0278445006201d200fc00f0082007c017800f06c602b40558bdb1c42387c65a92490b5e00d43ec816709461fd46de859b2c4e42f46f285190e5a4ee201ace210ce6369a017c00f0082007c2ac800f0b4e1144020808b06c602b40558cb51c42387c7119249032615d43ec87db1c521fd43e88665005e03ccb7681ab00da369a017cbdb22960f6c6d3850b0106044a00fc09d0016005c22486052a5e3dfc12b806b017a0974a9640198236548c0708803082e00d200ad4d7110a444c92486c700ed003e0078df3001e02ac042400f802a00740558015001e00bc00c801d1c4a32d4711860b092a007c0318dbd1c52035426881590ad6151ca6a825f1ba500be00a8019003a02ac65a8e212366492200cc0ad0039003e00a8051001e00741fe92b508ae5dc41b180ca801f014400e83fd251612d4aaf8019001e50bc02a803908fa120c8a692ef1c4a358c869817714a6432a00ec01d014500561b18015015a0f0c02880ab17b632d40228605008e36f40c594191c4200bc70f80cb1c4644ec42888490aaa444c05f947d1c5209c42b98061183900be02a80ab0c2e0144045856f242a023c0178de5020e38a2023c0550156022c0298e1f196a01145ed861700a218140658e2329aa4b1c6e9821900ca043c6f2401586c6002c03380bd014e013c02280b10c2e0f0c028805501161814a0c809d00ba01c4023807929aa44ec02b885110924b1c40f91110029011e3ae84570b9a033c05a91092ce610bc13e96bf0352228c91385570d66011a038c01702b2062c03d85810ad65c5c04388851efe444c888817504c202344ca8243157d017605e8055006e01fc028808b01f60c340bb814500ba58ac7bf82f500f5019e02a8169006e022c0288457016203fc05d80a7009e005c302805b013a4fdc97c914f09ce4cf49b488ad0639016e22496e10231014e041845100e2138430583cc80a30474055805b00a2014c08e8df31c0638946de83c3088a007c0c58bb91c521f640318e1f09a20564091856b1bca098c44f40638116007c7148dbd0316114402a8c130886379408f8315075e256491b89d880b70144029811d00aa022c24a805b1c49014608e80ab00a1016e01b807f08a205a405d84e7009a019c05c80a90112053c308835701de55ec0ee806280a3380c02884451be60f0c08e80f91c3e016c0948dbc80b7014c27380550176047470180f91c3e37cc30b845100b6) (q (ReplayFast.packedGroup 5 0x84056801f021236f400c8e2303164ad410f8022800b000c0008017003a01f4000808b03be0032001c0050006002c00080c5002d001600180ab1c4a000404580291c4e16b4007400380ae02ac6e94001800202ac0024001800e00240028bd71c4a389c5ed86010006388400a8e23002232d41c6805b000200bc6d38df31b7a379459f8058802b17840018e210326132c00380091c4e38943008005012e00946e98e0301a602b46f9805b1969000e00380091c4e112c5ed8e2517ae001427780031be600542d38e230cb209dc0088cb52396000442d87d91b7a380c8c3809301d6559459f8de4802b374c00280031be6113c00380091c4e112c71282772b62095440f881b0fbe22948e5961b196a38a420194c28007001c0048e271c4a00546d380330916000c0b281591bca36f4aca8026800700cc00380091c4e389400180279ba60f0c225860104ee4a7c0e982550061000e00380091c4e000c7148277000a15cc00a8da7007a077c019848d091e0f0c227844b1c4a18045ed8bd517b22f5c04580271bca1c5c18882571b7a020c05d90f7015a06240d1819d196a47ac06f96e7008a00ac3ec804b114a2004418835303aa075cb4684f10cf6072c58a8817075a088a001c0151b4e00cc24583c3000e0024713844b1c4a18040168dbd2b2a000a016c4d126b65c5a001c0070012389c13b8e250e1e196c225860109de37940e883af04ae0c44452802d1b7a444c40d831304920bb40018094806700140568cb5005621241e8402ba226001c00492af1c4d009e0028573089e2f6c00380091c4e38945eb808b0776009c0008dbc804f096c27395cb02d600ac87b93692af60674b7382892d29005600280ad24b232d2004c0131c49001e0048e27001e167c00280091c4e003c05681090b5a374c711821f17b62f5c00c849500e636f4714818b0ad6048470180070832009c6f28513002a2dbc6d340078012389c00c84951b7a062c0ac84d1001e00140038bdb17ae06d454881471b4e3794289801480470fdc5a184451c05002630380091c42004465a80230066388c0088cb50012388431580052492294c3ed84b50b5a1f440688dd325f6380a019c59f002232d40048e210c0e008e02d8df2802302b40024009800a0434002800704ee112c04887d90012388c2cf92bd1be5002613b8005000e112c04887db10b21f648958bdb17ae18ac27795a51c0600246f980110b5a00546e9860f01ca0f0462d400984ee0014003844b23660242003c0450219001600580050046112c13b80a7009e001ca464005806e00147bf8175115900160b280050046112c00486010e2e00cc022827704ae) (ReplayFast.packedGroup 2 0x3014a00040558004800300046c7400580020122001c01b0003000400280030156005a001c08b0002000c00280c50019000e0028003002602ac03e40058006004c000808b0052389a001c005015600140018001011600a470f8e27001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36403 : (runProg 6 (evenMask 217) (s36403,get4 s36403 0) p36403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 28] [4] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 55] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 61] [4] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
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
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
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
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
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
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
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
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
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
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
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
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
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
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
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
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h2 h6 h8 h16 h21 h24 h36 h38 h44 h72 h85 h88 h102 h108 h114 h120
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s36403 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3469,(R (R Z7550 u44 44) u108 108),(R u1 Z9 1)⟩,⟨Z936,(R Z4538 u120 120),Z936,Z936⟩,⟨Z1856,Z6125,Z1856,Z1856⟩,⟨(R u37 Z2703 37),(R Z7001 u6 6),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3724,Z7775,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u88 Z1183 88),(R Z4962 u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨(R u121 Z2100 121),(R (R Z6602 u44 44) u108 108),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2932 121),Z7089,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4080,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),Z5190,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2351 u38 38),Z6771,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 Z3144 121),Z7206,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z720 u80 80),(R Z4274 u36 36),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1552,(R (R Z5783 u36 36) u120 120),Z1552,Z1552⟩,⟨(R (R Z2487 u80 80) u108 108),(R Z6884 u6 6),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3272,Z7347,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3525,(R (R Z7698 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1009,(R Z4580 u36 36),Z1009,Z1009⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6159,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2777 u38 38),(R (R (R Z7017 u6 6) u44 44) u108 108),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u72 Z383 72),Z3792,Z7792,(R u72 Z383 72)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5052 u120 120),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2160,Z6678,Z2160,Z2160⟩,⟨(R u57 Z2949 57),Z7133,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z593,Z4130,Z593,Z593⟩,⟨(R Z1498 u85 85),(R Z5369 u120 120),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2382,Z6804,Z2382,Z2382⟩,⟨Z3184,Z7251,Z3184,Z3184⟩⟩,⟨⟨Z765,Z4342,Z765,Z765⟩,⟨(R u91 Z1592 91),Z5968,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u114 Z2580 114),(R Z6907 u6 6),(R u114 Z2580 114),(R u114 Z2580 114)⟩,⟨Z3294,Z7369,Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3615,Z7739,(R u65 Z71 65)⟩,⟨(R u88 Z1034 88),(R Z4660 u120 120),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨(R u37 Z1969 37),Z6252,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2830,(R Z7033 u6 6),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z447 65),Z3841,Z7812,(R u65 Z447 65)⟩,⟨Z1353,Z5100,Z1353,Z1353⟩,⟨(R Z2217 u108 108),(R Z6730 u6 6),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7151,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z647,(R Z4176 u120 120),Z647,Z647⟩,⟨Z1514,(R Z5454 u36 36),Z1514,Z1514⟩,⟨Z2417,Z6845,Z2417,Z2417⟩,⟨Z3204,Z7268,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z789 16),Z4414,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1659,Z6021,Z1659,Z1659⟩,⟨Z2600,(R Z6927 u6 6),Z2600,Z2600⟩,⟨Z3321,Z7388,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,Z7755,(R u65 Z130 65)⟩,⟨(R u88 Z1135 88),Z4724,(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z2011,Z6514,Z2011,Z2011⟩,⟨Z2865,Z7054,Z2865,Z2865⟩⟩,⟨⟨Z495,Z3881,Z7833,Z495⟩,⟨(R u91 Z1387 91),(R Z5150 u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u101 Z2311 101),Z6750,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3099 u108 108),Z7168,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4214 u36 36),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1536,Z5735,Z1536,Z1536⟩,⟨Z2443,(R (R Z6865 u44 44) u108 108),Z2443,Z2443⟩,⟨Z3247,Z7287,Z3247,Z3247⟩⟩,⟨⟨Z885,Z4488,Z885,Z885⟩,⟨(R Z1787 u36 36),(R Z6084 u6 6),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,(R Z6982 u6 6),Z2647,Z2647⟩,⟨Z3390,Z7526,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,Z7555,(R u1 Z16 1)⟩,⟨(R u27 Z954 27),Z4546,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R Z1865 u108 108),Z6130,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7005 u6 6),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z298 u102 102),Z3745,(R (R Z7779 u44 44) u108 108),(R Z298 u102 102)⟩,⟨(R Z1200 u85 85),(R Z4987 u120 120),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2112,Z6628,Z2112,Z2112⟩,⟨(R u121 Z2936 121),Z7094,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4094,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1427 91),(R Z5258 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2355 u38 38),Z6775,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3158,Z7210,Z3158,Z3158⟩⟩,⟨⟨Z724,Z4296,Z724,Z724⟩,⟨(R u27 Z1560 27),(R Z5848 u120 120),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u121 (R u114 Z2523 114) 121),(R Z6891 u6 6),(R u121 (R u114 Z2523 114) 121),(R u121 (R u114 Z2523 114) 121)⟩,⟨Z3276,(R (R Z7355 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R (R Z7712 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u88 Z1016 88),(R Z4608 u120 120),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u101 Z1897 101),Z6190,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R (R Z2803 u102 102) u120 120),(R (R (R Z7021 u6 6) u44 44) u108 108),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨(R u72 Z392 72),Z3813,(R (R Z7797 u44 44) u108 108),(R u72 Z392 72)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5066,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2164 u108 108),(R Z6714 u6 6),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨(R u57 Z2956 57),(R (R Z7138 u44 44) u108 108),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z4142,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1502,(R (R Z5378 u36 36) u120 120),Z1502,Z1502⟩,⟨Z2394,Z6831,Z2394,Z2394⟩,⟨Z3192,Z7255,Z3192,Z3192⟩⟩,⟨⟨(R Z771 u80 80),(R Z4356 u120 120),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1606,Z5988,Z1606,Z1606⟩,⟨(R u114 Z2584 114),(R Z6911 u6 6),(R u114 Z2584 114),(R u114 Z2584 114)⟩,⟨Z3302,Z7373,Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,Z7743,(R u1 Z91 1)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z4672,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u37 Z1973 37),Z6270,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2849,Z7039,Z2849,Z2849⟩⟩,⟨⟨Z463,Z3860,(R (R Z7819 u44 44) u108 108),Z463⟩,⟨Z1357,Z5115,Z1357,Z1357⟩,⟨Z2276,Z6737,Z2276,Z2276⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7155 u44 44) u108 108),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z665,Z4184,Z665,Z665⟩,⟨Z1518,Z5587,Z1518,Z1518⟩,⟨Z2424,(R (R Z6849 u44 44) u108 108),Z2424,Z2424⟩,⟨Z3208,(R (R Z7274 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z4428,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z6040 u6 6),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2621,(R Z6931 u6 6),Z2621,Z2621⟩,⟨Z3339,Z7392,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u8 8),Z3689,Z7759,(R (R Z162 u2 2) u8 8)⟩,⟨Z1139,Z4732,Z1139,Z1139⟩,⟨(R (R Z2035 u8 8) u38 38),Z6540,(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2873,Z7060,Z2873,Z2873⟩⟩,⟨⟨Z500,Z3886,Z7839,Z500⟩,⟨(R u91 Z1392 91),Z5158,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u101 Z2320 101),Z6756,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3103 u108 108),Z7177,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z702,Z4226,Z702,Z702⟩,⟨Z1540,(R Z5749 u120 120),Z1540,Z1540⟩,⟨(R u16 Z2450 16),Z6870,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3259,Z7310,Z3259,Z3259⟩⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z4502,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨Z1808,(R Z6092 u6 6),Z1808,Z1808⟩,⟨Z2665,(R Z6987 u6 6),Z2665,Z2665⟩,⟨Z3418,Z7533,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3509,Z7565,(R u65 Z20 65)⟩,⟨(R u91 Z979 91),(R Z4556 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R Z1869 u108 108),(R (R Z6141 u44 44) u108 108),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u101 Z2738 101),(R (R (R Z7009 u6 6) u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3750,Z7783,(R (R Z323 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1235 72) 88),Z4994,(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z2135,(R (R Z6636 u44 44) u108 108),Z2135,Z2135⟩,⟨(R u121 Z2940 121),Z7122,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4112,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1446,(R Z5317 u36 36),Z1446,Z1446⟩,⟨Z2367,Z6795,Z2367,Z2367⟩,⟨Z3173,Z7238,Z3173,Z3173⟩⟩,⟨⟨(R u16 Z732 16),Z4316,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1571 27),(R Z5869 u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u114 Z2568 114),(R Z6895 u6 6),(R u114 Z2568 114),(R u114 Z2568 114)⟩,⟨Z3280,Z7359,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R (R Z7716 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u88 Z1022 88),(R Z4636 u120 120),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u101 Z1902 101),(R (R Z6208 u44 44) u108 108),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2811,(R Z7025 u6 6),Z2811,Z2811⟩⟩,⟨⟨Z406,Z3823,(R (R Z7801 u44 44) u108 108),Z406⟩,⟨Z1329,Z5083,Z1329,Z1329⟩,⟨Z2168,(R Z6722 u6 6),Z2168,Z2168⟩,⟨(R u121 Z2976 121),Z7142,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z621,(R Z4150 u36 36),Z621,Z621⟩,⟨Z1506,Z5432,Z1506,Z1506⟩,⟨Z2404,Z6835,Z2404,Z2404⟩,⟨Z3196,Z7260,Z3196,Z3196⟩⟩,⟨⟨(R Z775 u80 80),Z4364,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1625 16),Z6000,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u114 Z2588 114),(R Z6915 u6 6),(R u114 Z2588 114),(R u114 Z2588 114)⟩,⟨(R Z3311 u120 120),(R (R Z7379 u44 44) u108 108),(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,Z7747,(R u1 Z101 1)⟩,⟨Z1095,Z4708,Z1095,Z1095⟩,⟨(R u101 Z1987 101),Z6284,(R u101 Z1987 101),(R u101 Z1987 101)⟩,⟨(R Z2855 u120 120),Z7045,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z478,Z3864,(R (R Z7823 u44 44) u108 108),Z478⟩,⟨(R u91 Z1378 91),Z5125,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u37 Z2285 37),(R (R Z6741 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3073 u44 44),Z7159,(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨Z670,Z4194,Z670,Z670⟩,⟨Z1527,(R Z5608 u36 36),Z1527,Z1527⟩,⟨Z2431,Z6854,Z2431,Z2431⟩,⟨Z3219,Z7279,Z3219,Z3219⟩⟩,⟨⟨Z830,(R Z4456 u120 120),Z830,Z830⟩,⟨(R (R (R Z1733 u36 36) u38 38) u50 50),(R Z6067 u6 6),(R (R (R Z1733 u36 36) u38 38) u50 50),(R (R (R Z1733 u36 36) u38 38) u50 50)⟩,⟨Z2630,(R Z6951 u6 6),Z2630,Z2630⟩,⟨Z3353,Z7396,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),Z3694,Z7764,(R (R (R Z167 u2 2) u8 8) u36 36)⟩,⟨Z1148,Z4909,Z1148,Z1148⟩,⟨(R u72 Z2046 72),Z6550,(R u72 Z2046 72),(R u72 Z2046 72)⟩,⟨(R Z2884 u24 24),Z7064,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z507,Z4052,Z7846,Z507⟩,⟨(R u27 Z1398 27),(R Z5174 u120 120),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2330,Z6760,Z2330,Z2330⟩,⟨(R u57 Z3118 57),Z7182,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z706,Z4244,Z706,Z706⟩,⟨Z1544,(R Z5754 u36 36),Z1544,Z1544⟩,⟨Z2464,Z6874,Z2464,Z2464⟩,⟨Z3264,Z7314,Z3264,Z3264⟩⟩,⟨⟨(R u114 Z918 114),Z4510,(R u114 Z918 114),(R u114 Z918 114)⟩,⟨Z1814,Z6101,Z1814,Z1814⟩,⟨(R u114 Z2676 114),(R Z6993 u6 6),(R u114 Z2676 114),(R u114 Z2676 114)⟩,⟨Z3437,(R (R Z7539 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3517,Z7691,(R u65 Z24 65)⟩,⟨Z989,(R Z4572 u36 36),Z989,Z989⟩,⟨(R u37 Z1880 37),Z6146,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2755,(R Z7013 u6 6),Z2755,Z2755⟩⟩,⟨⟨(R u72 Z335 72),Z3757,Z7788,(R u72 Z335 72)⟩,⟨(R (R u88 Z1249 88) u120 120),(R (R Z5017 u36 36) u120 120),(R (R u88 Z1249 88) u120 120),(R (R u88 Z1249 88) u120 120)⟩,⟨(R Z2141 u44 44),(R (R Z6645 u44 44) u108 108),(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u121 Z2944 121),Z7129,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4122,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1483,(R Z5342 u36 36),Z1483,Z1483⟩,⟨(R Z2376 u102 102),(R (R Z6799 u44 44) u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3179,Z7246,Z3179,Z3179⟩⟩,⟨⟨Z750,Z4326,Z750,Z750⟩,⟨(R u91 Z1585 91),(R Z5956 u6 6),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u114 Z2574 114),(R Z6899 u6 6),(R u114 Z2574 114),(R u114 Z2574 114)⟩,⟨Z3284,Z7364,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3593,(R (R Z7734 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1029,Z4648,Z1029,Z1029⟩,⟨(R u37 Z1959 37),Z6224,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2821,(R Z7029 u6 6),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z434 65),Z3829,Z7807,(R u65 Z434 65)⟩,⟨Z1345,Z5090,Z1345,Z1345⟩,⟨(R Z2194 u44 44),(R Z6726 u6 6),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7146,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4162,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1510,Z5443,Z1510,Z1510⟩,⟨Z2411,(R (R Z6841 u44 44) u108 108),Z2411,Z2411⟩,⟨Z3200,Z7264,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z781 16),Z4380,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u88 Z1643 88),Z6010,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u114 Z2592 114),(R Z6922 u6 6),(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨(R Z3316 u120 120),Z7384,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,(R (R Z7751 u44 44) u108 108),(R u65 Z125 65)⟩,⟨Z1113,(R Z4716 u120 120),Z1113,Z1113⟩,⟨(R u101 Z1997 101),Z6380,(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨Z2860,Z7049,Z2860,Z2860⟩⟩,⟨⟨(R Z485 u2 2),Z3875,(R (R Z7827 u44 44) u108 108),(R Z485 u2 2)⟩,⟨(R u91 Z1382 91),Z5136,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2299,Z6745,Z2299,Z2299⟩,⟨(R Z3077 u44 44),Z7163,(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨(R u16 Z675 16),Z4206,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1532,(R Z5708 u36 36),Z1532,Z1532⟩,⟨Z2435,Z6859,Z2435,Z2435⟩,⟨Z3239,Z7283,Z3239,Z3239⟩⟩,⟨⟨(R u65 Z859 65),Z4470,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u114 Z1754 114),(R (R (R Z6075 u6 6) u44 44) u108 108),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2642,(R Z6955 u6 6),Z2642,Z2642⟩,⟨Z3384,Z7522,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3716,(R (R Z7769 u44 44) u108 108),(R u72 Z185 72)⟩,⟨(R Z1173 u24 24),(R Z4933 u120 120),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u57 Z2076 57),Z6572,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2926 57),Z7085,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z511,Z4064,Z511,Z511⟩,⟨(R u27 Z1402 27),(R Z5183 u120 120),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2342,Z6765,Z2342,Z2342⟩,⟨(R u121 Z3137 121),Z7186,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z716,Z4256,Z716,Z716⟩,⟨Z1548,(R (R Z5770 u36 36) u120 120),Z1548,Z1548⟩,⟨(R (R Z2483 u80 80) u108 108),Z6878,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3268,Z7319,Z3268,Z3268⟩⟩,⟨⟨(R u114 Z925 114),Z4524,(R u114 Z925 114),(R u114 Z925 114)⟩,⟨Z1847,Z6106,Z1847,Z1847⟩,⟨(R u114 Z2688 114),(R Z6997 u6 6),(R u114 Z2688 114),(R u114 Z2688 114)⟩,⟨Z3446,(R (R Z7546 u44 44) u108 108),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3470,(R (R Z7551 u44 44) u108 108),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),(R Z4540 u120 120),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1857,Z6126,Z1857,Z1857⟩,⟨(R u37 Z2708 37),(R (R (R Z7002 u6 6) u44 44) u108 108),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3735,(R (R Z7776 u44 44) u108 108),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u88 Z1184 88),Z4964,(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨(R u121 Z2102 121),(R (R Z6604 u44 44) u108 108),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2933 121),Z7090,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4082 u36 36),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1423 91),Z5209,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2352,(R (R Z6772 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u121 Z3149 121),Z7207,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R Z721 u80 80),(R Z4276 u36 36),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u27 Z1554 27),(R (R Z5785 u36 36) u120 120),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u57 Z2503 57),(R Z6885 u6 6),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3273,Z7349,Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3539,Z7699,(R u65 Z29 65)⟩,⟨(R Z1011 u24 24),(R Z4584 u36 36),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨(R u101 Z1894 101),Z6162,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R (R Z2778 u38 38) u50 50),(R (R (R Z7018 u6 6) u44 44) u108 108),(R (R Z2778 u38 38) u50 50),(R (R Z2778 u38 38) u50 50)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),Z3799,Z7793,(R u88 (R u72 Z385 72) 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5053 u120 120),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2161,Z6692,Z2161,Z2161⟩,⟨(R u57 Z2950 57),Z7134,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z605,Z4132,Z605,Z605⟩,⟨(R Z1499 u85 85),(R Z5373 u36 36),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2388,Z6805,Z2388,Z2388⟩,⟨Z3186,Z7252,Z3186,Z3186⟩⟩,⟨⟨Z766,Z4344,Z766,Z766⟩,⟨(R u91 Z1596 91),Z5974,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u114 Z2581 114),(R Z6908 u6 6),(R u114 Z2581 114),(R u114 Z2581 114)⟩,⟨Z3296,(R (R Z7370 u44 44) u108 108),Z3296,Z3296⟩⟩⟩,⟨⟨⟨Z88,Z3616,Z7740,Z88⟩,⟨(R u21 Z1044 21),Z4662,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u37 Z1970 37),Z6254,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2843,(R Z7034 u6 6),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z450 65),Z3854,Z7816,(R u65 Z450 65)⟩,⟨Z1354,(R Z5105 u36 36),Z1354,Z1354⟩,⟨(R Z2219 u108 108),Z6731,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7152 u44 44) u108 108),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z648,Z4178,Z648,Z648⟩,⟨Z1515,Z5462,Z1515,Z1515⟩,⟨Z2418,Z6846,Z2418,Z2418⟩,⟨Z3205,Z7271,Z3205,Z3205⟩⟩,⟨⟨(R u16 Z793 16),Z4416,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6023,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2606,(R Z6928 u6 6),Z2606,Z2606⟩,⟨Z3326,Z7389,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z139,Z3666,Z7756,Z139⟩,⟨(R u88 Z1136 88),Z4726,(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨(R (R Z2032 u36 36) u38 38),Z6528,(R (R Z2032 u36 36) u38 38),(R (R Z2032 u36 36) u38 38)⟩,⟨Z2867,Z7057,Z2867,Z2867⟩⟩,⟨⟨Z497,Z3883,Z7834,Z497⟩,⟨(R u91 Z1388 91),(R (R Z5153 u36 36) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u101 Z2313 101),Z6753,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3100,Z7170,Z3100,Z3100⟩⟩,⟨⟨(R u16 Z684 16),(R Z4216 u36 36),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨Z1537,Z5737,Z1537,Z1537⟩,⟨(R u16 Z2444 16),(R (R Z6866 u44 44) u108 108),(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3251,Z7288,Z3251,Z3251⟩⟩,⟨⟨Z894,Z4496,Z894,Z894⟩,⟨(R Z1788 u36 36),(R Z6086 u6 6),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2652,(R Z6983 u6 6),Z2652,Z2652⟩,⟨Z3403,Z7528,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3489,Z7556,(R u1 Z17 1)⟩,⟨(R u91 Z971 91),Z4548,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1866 u108 108),Z6134,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u101 Z2729 101),(R Z7006 u6 6),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z300,Z3746,(R (R Z7780 u44 44) u108 108),Z300⟩,⟨(R u88 (R u72 Z1230 72) 88),Z4988,(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2117,(R (R Z6630 u44 44) u108 108),Z2117,Z2117⟩,⟨(R u121 Z2937 121),Z7118,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4096,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1428 91),(R Z5270 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2356,Z6776,Z2356,Z2356⟩,⟨Z3160,Z7212,Z3160,Z3160⟩⟩,⟨⟨(R u16 Z726 16),(R Z4300 u120 120),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1564 27),(R Z5849 u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u121 Z2525 121),(R Z6892 u6 6),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3277,Z7356,Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3569,(R (R Z7713 u44 44) u108 108),(R u65 Z33 65)⟩,⟨Z1018,Z4612,Z1018,Z1018⟩,⟨(R u101 Z1898 101),Z6194,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2806,(R Z7022 u6 6),Z2806,Z2806⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),Z3814,(R (R Z7798 u44 44) u108 108),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1307,Z5072,Z1307,Z1307⟩,⟨(R Z2165 u108 108),(R Z6715 u6 6),(R Z2165 u108 108),(R Z2165 u108 108)⟩,⟨(R u121 Z2973 121),Z7139,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4144,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1503,(R Z5379 u36 36),Z1503,Z1503⟩,⟨Z2398,(R (R Z6832 u44 44) u108 108),Z2398,Z2398⟩,⟨Z3193,Z7256,Z3193,Z3193⟩⟩,⟨⟨(R Z772 u80 80),Z4358,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u16 Z1609 16),Z5990,(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u114 Z2585 114),(R Z6912 u6 6),(R u114 Z2585 114),(R u114 Z2585 114)⟩,⟨Z3303,Z7376,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,Z7744,(R u1 Z92 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z4696 u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u37 Z1974 37),Z6272,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨Z2852,Z7042,Z2852,Z2852⟩⟩,⟨⟨Z471,Z3861,(R (R Z7820 u44 44) u108 108),Z471⟩,⟨Z1358,Z5116,Z1358,Z1358⟩,⟨(R u37 Z2278 37),Z6738,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7156 u44 44) u108 108),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z666,Z4186,Z666,Z666⟩,⟨Z1519,(R Z5594 u120 120),Z1519,Z1519⟩,⟨Z2427,Z6850,Z2427,Z2427⟩,⟨Z3209,(R (R Z7275 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),(R Z4432 u36 36),(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6060 u6 6),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2623,(R Z6948 u6 6),Z2623,Z2623⟩,⟨Z3341,Z7393,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z3690,Z7760,(R (R (R Z163 u2 2) u8 8) u36 36)⟩,⟨Z1140,Z4905,Z1140,Z1140⟩,⟨(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R Z6542 u44 44) u108 108),(R (R (R Z2037 u8 8) u36 36) u38 38),(R (R (R Z2037 u8 8) u36 36) u38 38)⟩,⟨Z2876,(R (R Z7061 u44 44) u108 108),Z2876,Z2876⟩⟩,⟨⟨Z501,Z3891,Z7840,Z501⟩,⟨(R u91 Z1393 91),Z5165,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u101 Z2322 101),(R (R Z6757 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,Z7178,Z3105,Z3105⟩⟩,⟨⟨Z703,Z4228,Z703,Z703⟩,⟨Z1541,Z5750,Z1541,Z1541⟩,⟨(R u16 Z2451 16),Z6871,(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3260,Z7311,Z3260,Z3260⟩⟩,⟨⟨(R u114 Z913 114),Z4504,(R u114 Z913 114),(R u114 Z913 114)⟩,⟨Z1811,(R Z6093 u6 6),Z1811,Z1811⟩,⟨(R (R Z2668 u36 36) u50 50),(R Z6988 u6 6),(R (R Z2668 u36 36) u50 50),(R (R Z2668 u36 36) u50 50)⟩,⟨Z3420,Z7534,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,Z7566,(R u65 Z21 65)⟩,⟨(R u91 Z980 91),(R Z4560 u36 36),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R Z1870 u108 108),(R (R Z6142 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u101 Z2740 101),(R Z7010 u6 6),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3752,Z7784,(R (R Z324 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1239 72) 88),Z5003,(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2136,(R (R Z6640 u44 44) u108 108),Z2136,Z2136⟩,⟨(R u121 Z2941 121),Z7124,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4114,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1447,(R Z5323 u120 120),Z1447,Z1447⟩,⟨Z2368,Z6796,Z2368,Z2368⟩,⟨Z3174,(R (R Z7241 u44 44) u108 108),Z3174,Z3174⟩⟩,⟨⟨(R u16 Z733 16),Z4320,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u27 Z1572 27),(R Z5870 u120 120),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u114 Z2570 114),(R Z6896 u6 6),(R u114 Z2570 114),(R u114 Z2570 114)⟩,⟨Z3281,Z7360,Z3281,Z3281⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3579,(R (R Z7717 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u88 Z1026 88),Z4640,(R u88 Z1026 88),(R u88 Z1026 88)⟩,⟨(R u101 Z1903 101),Z6210,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2813,(R Z7026 u6 6),Z2813,Z2813⟩⟩,⟨⟨(R u1 Z411 1),Z3824,(R (R Z7802 u44 44) u108 108),(R u1 Z411 1)⟩,⟨Z1330,(R Z5084 u120 120),Z1330,Z1330⟩,⟨(R Z2169 u108 108),(R Z6723 u6 6),(R Z2169 u108 108),(R Z2169 u108 108)⟩,⟨(R u121 (R u114 Z2977 114) 121),Z7143,(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩,⟨⟨Z634,(R Z4152 u36 36),Z634,Z634⟩,⟨Z1507,(R Z5433 u36 36),Z1507,Z1507⟩,⟨Z2406,Z6837,Z2406,Z2406⟩,⟨Z3197,Z7261,Z3197,Z3197⟩⟩,⟨⟨Z776,Z4366,Z776,Z776⟩,⟨(R Z1628 u24 24),(R (R Z6002 u44 44) u108 108),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u114 Z2589 114),(R Z6916 u6 6),(R u114 Z2589 114),(R u114 Z2589 114)⟩,⟨(R Z3312 u120 120),(R (R Z7380 u44 44) u108 108),(R Z3312 u120 120),(R Z3312 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,(R (R Z7748 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R u21 Z1100 21),(R Z4710 u120 120),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1988 101),Z6286,(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R Z2856 u120 120),(R (R Z7046 u44 44) u108 108),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨(R Z480 u2 2),Z3866,(R (R Z7824 u44 44) u108 108),(R Z480 u2 2)⟩,⟨(R u91 Z1379 91),Z5127,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u37 Z2291 37),Z6742,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3074,Z7160,Z3074,Z3074⟩⟩,⟨⟨Z671,Z4196,Z671,Z671⟩,⟨Z1529,(R Z5612 u36 36),Z1529,Z1529⟩,⟨Z2432,Z6855,Z2432,Z2432⟩,⟨Z3231,Z7280,Z3231,Z3231⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4460,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R (R Z1734 u2 2) u36 36) u38 38),(R Z6070 u6 6),(R (R (R Z1734 u2 2) u36 36) u38 38),(R (R (R Z1734 u2 2) u36 36) u38 38)⟩,⟨Z2632,(R (R (R Z6952 u6 6) u44 44) u108 108),Z2632,Z2632⟩,⟨Z3355,Z7512,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3696,Z7766,(R u72 Z172 72)⟩,⟨(R u21 Z1160 21),Z4910,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u72 Z2055 72),Z6556,(R u72 Z2055 72),(R u72 Z2055 72)⟩,⟨(R Z2885 u24 24),Z7065,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z508,Z4054,Z7849,Z508⟩,⟨(R u27 Z1399 27),Z5175,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2335,Z6761,Z2335,Z2335⟩,⟨(R u57 Z3124 57),Z7183,(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨Z707,Z4246,Z707,Z707⟩,⟨Z1545,(R (R Z5757 u36 36) u120 120),Z1545,Z1545⟩,⟨Z2469,Z6875,Z2469,Z2469⟩,⟨Z3265,Z7315,Z3265,Z3265⟩⟩,⟨⟨Z920,Z4512,Z920,Z920⟩,⟨Z1815,Z6102,Z1815,Z1815⟩,⟨(R u114 Z2677 114),(R (R (R Z6994 u6 6) u44 44) u108 108),(R u114 Z2677 114),(R u114 Z2677 114)⟩,⟨Z3441,Z7540,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3519,Z7693,(R u65 Z25 65)⟩,⟨Z992,(R (R Z4574 u36 36) u120 120),Z992,Z992⟩,⟨(R u37 Z1882 37),Z6148,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2768,(R Z7014 u6 6),Z2768,Z2768⟩⟩,⟨⟨Z352,Z3763,Z7789,Z352⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5038 u120 120),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2148,(R (R Z6652 u44 44) u108 108),Z2148,Z2148⟩,⟨(R u121 Z2945 121),(R (R Z7130 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u16 Z576 16),Z4124,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1494 u85 85),(R Z5348 u120 120),(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R Z2377 u102 102),Z6800,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3180,Z7248,Z3180,Z3180⟩⟩,⟨⟨Z761,Z4328,Z761,Z761⟩,⟨(R u91 Z1586 91),Z5958,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u114 Z2577 114),(R Z6900 u6 6),(R u114 Z2577 114),(R u114 Z2577 114)⟩,⟨Z3288,Z7365,Z3288,Z3288⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3598,Z7735,(R u65 Z68 65)⟩,⟨Z1031,Z4656,Z1031,Z1031⟩,⟨(R u37 Z1960 37),Z6228,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2824,(R Z7030 u6 6),Z2824,Z2824⟩⟩,⟨⟨(R u65 Z437 65),Z3830,Z7808,(R u65 Z437 65)⟩,⟨Z1347,Z5091,Z1347,Z1347⟩,⟨Z2207,(R Z6727 u6 6),Z2207,Z2207⟩,⟨(R u121 (R u114 Z2981 114) 121),Z7147,(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩,⟨⟨(R Z642 u5 5),Z4163,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1511,(R Z5444 u36 36),Z1511,Z1511⟩,⟨Z2414,Z6842,Z2414,Z2414⟩,⟨Z3201,(R (R Z7265 u44 44) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u16 Z783 16),(R Z4384 u36 36),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u88 Z1647 88),Z6016,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u114 Z2593 114),(R Z6924 u6 6),(R u114 Z2593 114),(R u114 Z2593 114)⟩,⟨Z3317,Z7385,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,(R (R Z7752 u44 44) u108 108),(R u65 Z126 65)⟩,⟨(R u88 Z1132 88),(R Z4718 u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨(R u101 Z1998 101),(R (R Z6506 u44 44) u108 108),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2861,Z7050,Z2861,Z2861⟩⟩,⟨⟨Z488,Z3876,(R (R Z7828 u44 44) u108 108),Z488⟩,⟨(R u91 Z1383 91),Z5139,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u101 Z2304 101),Z6746,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3089,Z7164,Z3089,Z3089⟩⟩,⟨⟨Z677,Z4208,Z677,Z677⟩,⟨Z1533,(R Z5710 u36 36),Z1533,Z1533⟩,⟨Z2437,Z6862,Z2437,Z2437⟩,⟨Z3240,Z7284,Z3240,Z3240⟩⟩,⟨⟨(R u65 Z866 65),Z4472,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R Z1760 u102 102),(R (R (R Z6076 u6 6) u44 44) u108 108),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2644,(R Z6956 u6 6),Z2644,Z2644⟩,⟨Z3385,Z7523,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3718,Z7771,(R u72 Z186 72)⟩,⟨(R u88 Z1180 88),(R Z4948 u120 120),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨(R u57 Z2080 57),Z6580,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u57 Z2929 57),Z7086,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z512,Z4072,Z512,Z512⟩,⟨(R u27 Z1403 27),Z5184,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2345,Z6768,Z2345,Z2345⟩,⟨(R u121 Z3138 121),Z7187,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z717,Z4266,Z717,Z717⟩,⟨Z1549,(R Z5771 u36 36),Z1549,Z1549⟩,⟨(R (R Z2484 u80 80) u108 108),Z6879,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3269,Z7343,Z3269,Z3269⟩⟩,⟨⟨(R u114 Z927 114),Z4526,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨Z1848,Z6108,Z1848,Z1848⟩,⟨(R u114 Z2689 114),(R Z6998 u6 6),(R u114 Z2689 114),(R u114 Z2689 114)⟩,⟨Z3447,(R (R Z7547 u44 44) u108 108),Z3447,Z3447⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3472,Z7552,(R u1 Z11 1)⟩,⟨(R u27 Z945 27),Z4542,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1860,Z6127,Z1860,Z1860⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7003 u6 6),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨(R u72 Z284 72),Z3742,(R (R Z7777 u44 44) u108 108),(R u72 Z284 72)⟩,⟨Z1193,Z4979,Z1193,Z1193⟩,⟨(R u121 Z2106 121),Z6616,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2934 121),Z7092,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4084 u36 36),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1424 91),Z5210,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R Z2353 u38 38),Z6773,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3150 121),(R (R Z7208 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z722,Z4280,Z722,Z722⟩,⟨(R u27 Z1558 27),Z5829,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 (R u114 Z2516 114) 121),(R Z6887 u6 6),(R u121 (R u114 Z2516 114) 121),(R u121 (R u114 Z2516 114) 121)⟩,⟨Z3274,Z7351,Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3563,Z7703,(R u65 Z30 65)⟩,⟨(R Z1014 u24 24),(R Z4588 u36 36),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R u101 Z1895 101),Z6170,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u114 Z2784 114),(R (R (R Z7019 u6 6) u44 44) u108 108),(R u114 Z2784 114),(R u114 Z2784 114)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),Z3810,Z7794,(R u88 (R u72 Z389 72) 88)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5061,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2162,Z6696,Z2162,Z2162⟩,⟨(R u57 Z2952 57),Z7135,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z612 u80 80),Z4136,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1500,(R Z5375 u36 36),Z1500,Z1500⟩,⟨Z2389,Z6829,Z2389,Z2389⟩,⟨Z3187,Z7253,Z3187,Z3187⟩⟩,⟨⟨Z768,Z4352,Z768,Z768⟩,⟨(R u91 Z1597 91),Z5976,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u114 Z2582 114),(R Z6909 u6 6),(R u114 Z2582 114),(R u114 Z2582 114)⟩,⟨Z3297,Z7371,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3619,(R (R Z7741 u44 44) u108 108),(R u1 Z89 1)⟩,⟨(R u21 Z1051 21),Z4664,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R u37 Z1971 37),Z6264,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2845,(R Z7035 u6 6),Z2845,Z2845⟩⟩,⟨⟨Z455,Z3858,Z7817,Z455⟩,⟨Z1355,Z5108,Z1355,Z1355⟩,⟨(R Z2220 u108 108),Z6732,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7153 u44 44) u108 108),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z656,Z4180,Z656,Z656⟩,⟨Z1516,(R Z5464 u36 36),Z1516,Z1516⟩,⟨Z2420,Z6847,Z2420,Z2420⟩,⟨Z3206,(R (R Z7272 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨(R u16 Z796 16),Z4420,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6034 u6 6),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2613,(R Z6929 u6 6),Z2613,Z2613⟩,⟨Z3327,Z7390,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3668,Z7757,Z141⟩,⟨(R u88 Z1137 88),Z4728,(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),Z6536,(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2870,Z7058,Z2870,Z2870⟩⟩,⟨⟨Z498,Z3884,Z7836,Z498⟩,⟨(R u91 Z1389 91),(R Z5154 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u101 Z2316 101),Z6754,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3101 u108 108),Z7171,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u16 Z687 16),Z4220,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨Z1538,(R Z5747 u120 120),Z1538,Z1538⟩,⟨(R u16 Z2445 16),(R (R Z6867 u44 44) u108 108),(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3257,Z7290,Z3257,Z3257⟩⟩,⟨⟨(R (R Z906 u2 2) u50 50),(R Z4498 u120 120),(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨Z1799,(R Z6087 u6 6),Z1799,Z1799⟩,⟨Z2654,(R (R (R Z6985 u6 6) u44 44) u108 108),Z2654,Z2654⟩,⟨Z3413,Z7529,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3495,Z7558,(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u91 Z973 91),Z4550,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1867,Z6136,Z1867,Z1867⟩,⟨(R u101 Z2732 101),(R Z7007 u6 6),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3747,(R (R Z7781 u44 44) u108 108),(R (R Z321 u5 5) u8 8)⟩,⟨(R u88 Z1232 88),Z4991,(R u88 Z1232 88),(R u88 Z1232 88)⟩,⟨Z2122,(R (R Z6632 u44 44) u108 108),Z2122,Z2122⟩,⟨(R u121 Z2938 121),Z7119,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4106 u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1429 91),(R (R Z5273 u36 36) u120 120),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2358,Z6777,Z2358,Z2358⟩,⟨Z3166,Z7213,Z3166,Z3166⟩⟩,⟨⟨(R u16 Z728 16),Z4304,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1565 27),Z5851,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),(R Z6893 u6 6),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3278,Z7357,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3572,(R (R Z7714 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1019,Z4616,Z1019,Z1019⟩,⟨(R u101 Z1899 101),Z6204,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2808,(R Z7023 u6 6),Z2808,Z2808⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z3816,(R (R Z7799 u44 44) u108 108),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1324,(R Z5078 u36 36),Z1324,Z1324⟩,⟨(R Z2166 u108 108),(R Z6720 u6 6),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 (R u114 Z2974 114) 121),Z7140,(R u121 (R u114 Z2974 114) 121),(R u121 (R u114 Z2974 114) 121)⟩⟩,⟨⟨(R (R Z617 u80 80) u108 108),Z4146,(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1504,(R Z5413 u120 120),Z1504,Z1504⟩,⟨Z2401,Z6833,Z2401,Z2401⟩,⟨Z3194,(R (R Z7258 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R Z773 u80 80),Z4360,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1618 16),Z5994,(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u114 Z2586 114),(R Z6913 u6 6),(R u114 Z2586 114),(R u114 Z2586 114)⟩,⟨Z3306,(R (R Z7377 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3635,Z7745,(R u1 Z99 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),Z4700,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1985 101),Z6274,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R Z2853 u120 120),Z7043,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z472,Z3862,(R (R Z7821 u44 44) u108 108),Z472⟩,⟨(R u27 Z1371 27),(R Z5117 u36 36),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u37 Z2281 37),Z6739,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7157 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z668,Z4188,Z668,Z668⟩,⟨Z1520,Z5596,Z1520,Z1520⟩,⟨Z2429,Z6851,Z2429,Z2429⟩,⟨Z3210,(R (R Z7276 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4436,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6064 u6 6),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2626,(R Z6949 u6 6),Z2626,Z2626⟩,⟨Z3351,Z7394,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),Z3691,Z7761,(R (R (R Z164 u2 2) u8 8) u36 36)⟩,⟨Z1141,Z4906,Z1141,Z1141⟩,⟨Z2042,(R (R Z6544 u44 44) u108 108),Z2042,Z2042⟩,⟨(R Z2881 u24 24),Z7062,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z504,Z4050,Z7841,Z504⟩,⟨(R u27 Z1395 27),Z5171,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2325,Z6758,Z2325,Z2325⟩,⟨(R u57 Z3106 57),Z7180,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z704,(R Z4238 u120 120),Z704,Z704⟩,⟨Z1542,Z5751,Z1542,Z1542⟩,⟨(R u16 Z2455 16),Z6872,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3262,Z7312,Z3262,Z3262⟩⟩,⟨⟨Z914,Z4506,Z914,Z914⟩,⟨Z1812,(R Z6095 u6 6),Z1812,Z1812⟩,⟨(R (R Z2670 u36 36) u50 50),(R Z6990 u6 6),(R (R Z2670 u36 36) u50 50),(R (R Z2670 u36 36) u50 50)⟩,⟨Z3432,Z7536,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,Z7688,(R u65 Z22 65)⟩,⟨(R u91 Z982 91),(R Z4564 u36 36),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1878 37),(R (R Z6143 u44 44) u108 108),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2748 u85 85),(R Z7011 u6 6),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z326 u5 5),Z3754,Z7786,(R Z326 u5 5)⟩,⟨(R u88 (R u72 Z1241 72) 88),Z5005,(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨(R Z2138 u44 44),(R (R Z6642 u44 44) u108 108),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2942 121),Z7126,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z560,Z4115,Z560,Z560⟩,⟨(R u21 Z1455 21),Z5333,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2371,Z6797,Z2371,Z2371⟩,⟨Z3175,Z7242,Z3175,Z3175⟩⟩,⟨⟨(R u16 Z734 16),Z4322,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1580 91),(R Z5871 u120 120),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u114 Z2571 114),(R Z6897 u6 6),(R u114 Z2571 114),(R u114 Z2571 114)⟩,⟨Z3282,Z7361,Z3282,Z3282⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3589,Z7719,(R u65 Z65 65)⟩,⟨(R u88 Z1027 88),Z4642,(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R (R u101 Z1904 101) u102 102),Z6214,(R (R u101 Z1904 101) u102 102),(R (R u101 Z1904 101) u102 102)⟩,⟨Z2815,(R Z7027 u6 6),Z2815,Z2815⟩⟩,⟨⟨(R u1 Z417 1),Z3826,Z7803,(R u1 Z417 1)⟩,⟨Z1331,Z5085,Z1331,Z1331⟩,⟨Z2170,(R (R (R Z6724 u6 6) u44 44) u108 108),Z2170,Z2170⟩,⟨(R u121 Z2978 121),Z7144,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z637,Z4156,Z637,Z637⟩,⟨Z1508,(R Z5439 u120 120),Z1508,Z1508⟩,⟨Z2407,Z6839,Z2407,Z2407⟩,⟨Z3198,Z7262,Z3198,Z3198⟩⟩,⟨⟨(R u16 Z778 16),Z4368,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u88 Z1634 88),(R (R Z6004 u44 44) u108 108),(R u88 Z1634 88),(R u88 Z1634 88)⟩,⟨(R u114 Z2590 114),(R Z6918 u6 6),(R u114 Z2590 114),(R u114 Z2590 114)⟩,⟨(R Z3314 u120 120),(R (R Z7381 u44 44) u108 108),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R (R Z7749 u44 44) u108 108),(R u65 Z117 65)⟩,⟨(R u21 Z1102 21),(R Z4712 u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R u101 Z1995 101),Z6368,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R Z2857 u120 120),Z7047,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R Z481 u2 2),Z3868,(R (R Z7825 u44 44) u108 108),(R Z481 u2 2)⟩,⟨(R u91 Z1380 91),(R Z5128 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u37 Z2294 37),Z6743,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3075 u44 44),Z7161,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u16 Z672 16),Z4198,(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1530,(R Z5643 u120 120),Z1530,Z1530⟩,⟨Z2433,(R (R Z6856 u44 44) u108 108),Z2433,Z2433⟩,⟨Z3233,Z7281,Z3233,Z3233⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4464,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R Z6073 u6 6) u44 44) u108 108),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50),(R (R (R (R Z1735 u2 2) u36 36) u38 38) u50 50)⟩,⟨Z2639,(R Z6953 u6 6),Z2639,Z2639⟩,⟨Z3359,(R (R Z7515 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z176,Z3708,Z7767,Z176⟩,⟨(R u21 Z1163 21),Z4914,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R (R Z2058 u102 102) u120 120),Z6564,(R (R Z2058 u102 102) u120 120),(R (R Z2058 u102 102) u120 120)⟩,⟨(R u57 Z2915 57),Z7066,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z509,Z4060,Z7852,Z509⟩,⟨(R u27 Z1400 27),Z5176,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2339,Z6762,Z2339,Z2339⟩,⟨(R u121 Z3132 121),Z7184,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z714,Z4248,Z714,Z714⟩,⟨Z1546,(R Z5758 u36 36),Z1546,Z1546⟩,⟨Z2475,Z6876,Z2475,Z2475⟩,⟨Z3266,Z7317,Z3266,Z3266⟩⟩,⟨⟨(R u114 Z922 114),(R Z4516 u36 36),(R u114 Z922 114),(R u114 Z922 114)⟩,⟨Z1817,Z6103,Z1817,Z1817⟩,⟨Z2681,(R Z6995 u6 6),Z2681,Z2681⟩,⟨Z3443,Z7541,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3521,Z7695,(R u65 Z26 65)⟩,⟨Z1003,(R (R Z4576 u36 36) u120 120),Z1003,Z1003⟩,⟨(R u37 Z1883 37),Z6150,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R (R Z2774 u38 38) u50 50),(R Z7015 u6 6),(R (R Z2774 u38 38) u50 50),(R (R Z2774 u38 38) u50 50)⟩⟩,⟨⟨(R u72 Z380 72),Z3786,Z7790,(R u72 Z380 72)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5047 u120 120),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2150,Z6654,Z2150,Z2150⟩,⟨Z2946,Z7131,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z582 16),Z4126,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1495 u85 85),(R Z5359 u120 120),(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R Z2379 u102 102),Z6801,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3181,Z7249,Z3181,Z3181⟩⟩,⟨⟨Z763,(R Z4332 u36 36),Z763,Z763⟩,⟨(R u91 Z1590 91),Z5962,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u114 Z2578 114),(R Z6901 u6 6),(R u114 Z2578 114),(R u114 Z2578 114)⟩,⟨Z3291,Z7366,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3613,Z7736,(R u65 Z69 65)⟩,⟨(R u88 Z1032 88),(R Z4658 u120 120),(R u88 Z1032 88),(R u88 Z1032 88)⟩,⟨(R u37 Z1961 37),Z6240,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2827,(R Z7031 u6 6),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z441 65),Z3835,Z7810,(R u65 Z441 65)⟩,⟨Z1350,(R Z5092 u36 36),Z1350,Z1350⟩,⟨Z2211,(R Z6728 u6 6),Z2211,Z2211⟩,⟨(R u121 Z2982 121),Z7148,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z643 u5 5),Z4164,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1512,(R Z5450 u120 120),Z1512,Z1512⟩,⟨Z2415,Z6843,Z2415,Z2415⟩,⟨Z3202,Z7266,Z3202,Z3202⟩⟩,⟨⟨(R u16 Z784 16),(R Z4408 u120 120),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u88 Z1650 88),Z6018,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2594,(R (R (R Z6925 u6 6) u44 44) u108 108),Z2594,Z2594⟩,⟨Z3319,Z7386,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R (R Z7753 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u88 Z1133 88),(R Z4720 u120 120),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨(R u101 Z1999 101),(R (R Z6508 u44 44) u108 108),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2862,Z7051,Z2862,Z2862⟩⟩,⟨⟨Z489,Z3879,(R (R Z7830 u44 44) u108 108),Z489⟩,⟨(R u91 Z1384 91),Z5141,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u101 Z2307 101),Z6747,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3093,Z7165,Z3093,Z3093⟩⟩,⟨⟨Z678,Z4210,Z678,Z678⟩,⟨Z1534,(R (R Z5713 u36 36) u120 120),Z1534,Z1534⟩,⟨Z2438,(R (R Z6863 u44 44) u108 108),Z2438,Z2438⟩,⟨Z3245,Z7285,Z3245,Z3245⟩⟩,⟨⟨(R Z878 u85 85),(R Z4476 u36 36),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1765,(R Z6080 u6 6),Z1765,Z1765⟩,⟨Z2645,(R Z6957 u6 6),Z2645,Z2645⟩,⟨Z3386,(R (R Z7524 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z191,Z3719,Z7772,Z191⟩,⟨(R u88 Z1181 88),Z4953,(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨(R u121 Z2093 121),Z6584,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2930 121),Z7087,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4076,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1404 27),(R Z5187 u120 120),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2348,Z6769,Z2348,Z2348⟩,⟨(R u121 Z3142 121),Z7204,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R Z718 u80 80),Z4268,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1550,(R (R Z5779 u36 36) u120 120),Z1550,Z1550⟩,⟨(R Z2485 u80 80),Z6881,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3270,Z7344,Z3270,Z3270⟩⟩,⟨⟨(R u114 Z929 114),Z4528,(R u114 Z929 114),(R u114 Z929 114)⟩,⟨Z1850,Z6114,Z1850,Z1850⟩,⟨(R Z2698 u120 120),(R Z6999 u6 6),(R Z2698 u120 120),(R Z2698 u120 120)⟩,⟨Z3449,(R (R Z7548 u44 44) u108 108),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3475,Z7554,(R u1 Z15 1)⟩,⟨(R u27 Z951 27),Z4544,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1863,Z6128,Z1863,Z1863⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z7004 u6 6),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩⟩,⟨⟨(R u72 Z287 72),Z3743,(R (R Z7778 u44 44) u108 108),(R u72 Z287 72)⟩,⟨Z1194,Z4980,Z1194,Z1194⟩,⟨(R u121 Z2109 121),Z6626,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2935 121),Z7093,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4088,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1426 91),(R Z5248 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R Z2354 u38 38),Z6774,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3155,Z7209,Z3155,Z3155⟩⟩,⟨⟨(R Z723 u80 80),Z4284,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨(R u27 Z1559 27),(R Z5847 u120 120),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 (R u114 Z2519 114) 121),(R Z6890 u6 6),(R u121 (R u114 Z2519 114) 121),(R u121 (R u114 Z2519 114) 121)⟩,⟨Z3275,Z7354,Z3275,Z3275⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3564,(R (R Z7705 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R Z1015 u24 24),Z4596,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u101 Z1896 101),Z6178,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u114 Z2797 114),(R (R (R Z7020 u6 6) u44 44) u108 108),(R u114 Z2797 114),(R u114 Z2797 114)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z3811,Z7795,(R u88 (R u72 Z391 72) 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5065,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2163,(R Z6713 u6 6),Z2163,Z2163⟩,⟨(R u57 Z2953 57),Z7136,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z4140,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1501,(R Z5377 u36 36),Z1501,Z1501⟩,⟨Z2392,Z6830,Z2392,Z2392⟩,⟨Z3188,Z7254,Z3188,Z3188⟩⟩,⟨⟨Z770,(R Z4354 u120 120),Z770,Z770⟩,⟨(R u91 Z1598 91),Z5986,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u114 Z2583 114),(R (R (R Z6910 u6 6) u44 44) u108 108),(R u114 Z2583 114),(R u114 Z2583 114)⟩,⟨Z3300,Z7372,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3620,Z7742,(R u1 Z90 1)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z4668,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z1972 37),(R (R Z6266 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2847,Z7037,Z2847,Z2847⟩⟩,⟨⟨Z459,Z3859,(R (R Z7818 u44 44) u108 108),Z459⟩,⟨Z1356,Z5113,Z1356,Z1356⟩,⟨(R Z2221 u108 108),Z6734,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7154 u44 44) u108 108),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z660,Z4182,Z660,Z660⟩,⟨Z1517,Z5473,Z1517,Z1517⟩,⟨Z2421,Z6848,Z2421,Z2421⟩,⟨Z3207,(R (R Z7273 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z4424,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z6036 u6 6),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2616,(R Z6930 u6 6),Z2616,Z2616⟩,⟨Z3337,Z7391,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z149,Z3670,Z7758,Z149⟩,⟨Z1138,Z4730,Z1138,Z1138⟩,⟨(R (R (R Z2034 u8 8) u36 36) u38 38),Z6538,(R (R (R Z2034 u8 8) u36 36) u38 38),(R (R (R Z2034 u8 8) u36 36) u38 38)⟩,⟨Z2871,Z7059,Z2871,Z2871⟩⟩,⟨⟨Z499,Z3885,Z7837,Z499⟩,⟨(R u91 Z1390 91),(R Z5156 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u101 Z2317 101),Z6755,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3102 u108 108),Z7174,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z690,Z4224,Z690,Z690⟩,⟨Z1539,(R Z5748 u120 120),Z1539,Z1539⟩,⟨Z2449,Z6869,Z2449,Z2449⟩,⟨Z3258,Z7291,Z3258,Z3258⟩⟩,⟨⟨(R (R Z907 u2 2) u50 50),(R Z4500 u120 120),(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨Z1801,(R Z6088 u6 6),Z1801,Z1801⟩,⟨Z2656,(R Z6986 u6 6),Z2656,Z2656⟩,⟨Z3417,(R (R Z7532 u44 44) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,Z7564,(R u65 Z19 65)⟩,⟨(R u91 Z977 91),Z4552,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R Z1868 u108 108),Z6138,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u101 Z2734 101),(R Z7008 u6 6),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3749,Z7782,(R (R Z322 u5 5) u8 8)⟩,⟨(R u88 (R u72 Z1233 72) 88),(R Z4992 u36 36),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2134,(R (R Z6634 u44 44) u108 108),Z2134,Z2134⟩,⟨(R u121 Z2939 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4108 u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1430 91),(R Z5294 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2362,Z6778,Z2362,Z2362⟩,⟨Z3172,Z7214,Z3172,Z3172⟩⟩,⟨⟨(R u16 Z729 16),Z4308,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u27 Z1566 27),(R Z5865 u120 120),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2532 121),(R (R (R Z6894 u6 6) u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3279,Z7358,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R (R Z7715 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u88 Z1021 88),Z4624,(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨(R u101 Z1901 101),(R (R Z6206 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2810,(R Z7024 u6 6),Z2810,Z2810⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3817,(R (R Z7800 u44 44) u108 108),(R (R u72 Z401 72) u80 80)⟩,⟨Z1326,Z5081,Z1326,Z1326⟩,⟨(R Z2167 u108 108),(R Z6721 u6 6),(R Z2167 u108 108),(R Z2167 u108 108)⟩,⟨(R u121 Z2975 121),Z7141,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z618,Z4148,Z618,Z618⟩,⟨Z1505,Z5431,Z1505,Z1505⟩,⟨Z2403,Z6834,Z2403,Z2403⟩,⟨Z3195,Z7259,Z3195,Z3195⟩⟩,⟨⟨(R Z774 u80 80),Z4362,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u16 Z1622 16),Z5996,(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u114 Z2587 114),(R Z6914 u6 6),(R u114 Z2587 114),(R u114 Z2587 114)⟩,⟨Z3309,(R (R Z7378 u44 44) u108 108),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,Z7746,(R u1 Z100 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4704,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1986 101),Z6282,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R Z2854 u120 120),Z7044,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z475,Z3863,(R (R Z7822 u44 44) u108 108),Z475⟩,⟨(R u27 Z1377 27),Z5120,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u37 Z2284 37),Z6740,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3052,Z7158,Z3052,Z3052⟩⟩,⟨⟨Z669,Z4192,Z669,Z669⟩,⟨Z1524,Z5599,Z1524,Z1524⟩,⟨Z2430,Z6852,Z2430,Z2430⟩,⟨Z3211,Z7278,Z3211,Z3211⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4444,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨Z1712,(R Z6065 u6 6),Z1712,Z1712⟩,⟨Z2627,(R Z6950 u6 6),Z2627,Z2627⟩,⟨Z3352,Z7395,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u36 36),Z3692,Z7763,(R (R Z165 u2 2) u36 36)⟩,⟨(R Z1146 u85 85),Z4908,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u72 Z2044 72),Z6546,(R u72 Z2044 72),(R u72 Z2044 72)⟩,⟨(R Z2882 u24 24),Z7063,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨Z506,Z4051,Z7843,Z506⟩,⟨(R u27 Z1397 27),Z5173,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2329,Z6759,Z2329,Z2329⟩,⟨(R u57 Z3112 57),(R (R Z7181 u44 44) u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z705,(R Z4240 u120 120),Z705,Z705⟩,⟨Z1543,Z5752,Z1543,Z1543⟩,⟨Z2463,Z6873,Z2463,Z2463⟩,⟨Z3263,(R (R Z7313 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u114 Z916 114),Z4508,(R u114 Z916 114),(R u114 Z916 114)⟩,⟨Z1813,(R Z6100 u6 6),Z1813,Z1813⟩,⟨(R u114 Z2675 114),(R Z6992 u6 6),(R u114 Z2675 114),(R u114 Z2675 114)⟩,⟨Z3433,Z7538,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3515,(R (R Z7690 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z985,(R Z4570 u36 36),Z985,Z985⟩,⟨(R u37 Z1879 37),(R (R Z6144 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2753,(R Z7012 u6 6),Z2753,Z2753⟩⟩,⟨⟨(R u72 Z334 72),Z3756,Z7787,(R u72 Z334 72)⟩,⟨(R u88 (R u72 Z1244 72) 88),(R Z5008 u120 120),(R u88 (R u72 Z1244 72) 88),(R u88 (R u72 Z1244 72) 88)⟩,⟨(R Z2140 u44 44),(R (R Z6644 u44 44) u108 108),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2943 121),Z7128,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z565,Z4116,Z565,Z565⟩,⟨Z1470,Z5341,Z1470,Z1470⟩,⟨Z2374,Z6798,Z2374,Z2374⟩,⟨Z3178,Z7244,Z3178,Z3178⟩⟩,⟨⟨Z739,Z4324,Z739,Z739⟩,⟨(R u91 Z1584 91),Z5872,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u114 Z2573 114),(R Z6898 u6 6),(R u114 Z2573 114),(R u114 Z2573 114)⟩,⟨Z3283,(R (R Z7363 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3591,Z7721,(R u65 Z66 65)⟩,⟨(R u88 Z1028 88),Z4644,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z1958,Z6222,Z1958,Z1958⟩,⟨Z2819,(R Z7028 u6 6),Z2819,Z2819⟩⟩,⟨⟨Z429,Z3828,Z7804,Z429⟩,⟨Z1344,Z5089,Z1344,Z1344⟩,⟨(R Z2193 u44 44),(R Z6725 u6 6),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2979 121),(R (R Z7145 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z639 u5 5),Z4160,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1509,Z5441,Z1509,Z1509⟩,⟨Z2409,Z6840,Z2409,Z2409⟩,⟨Z3199,Z7263,Z3199,Z3199⟩⟩,⟨⟨(R u16 Z780 16),Z4374,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u88 Z1641 88),Z6006,(R u88 Z1641 88),(R u88 Z1641 88)⟩,⟨(R u114 Z2591 114),(R Z6921 u6 6),(R u114 Z2591 114),(R u114 Z2591 114)⟩,⟨(R Z3315 u120 120),Z7383,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,(R (R Z7750 u44 44) u108 108),(R u65 Z118 65)⟩,⟨(R u21 Z1104 21),(R Z4714 u120 120),(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨(R u101 Z1996 101),Z6378,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨Z2858,Z7048,Z2858,Z2858⟩⟩,⟨⟨(R Z484 u2 2),Z3874,(R (R Z7826 u44 44) u108 108),(R Z484 u2 2)⟩,⟨(R u91 Z1381 91),Z5131,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u37 Z2296 37),Z6744,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R Z3076 u44 44),Z7162,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R u16 Z674 16),Z4204,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1531,(R Z5667 u36 36),Z1531,Z1531⟩,⟨Z2434,Z6858,Z2434,Z2434⟩,⟨Z3234,Z7282,Z3234,Z3234⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4468,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u114 Z1752 114),(R (R (R Z6074 u6 6) u44 44) u108 108),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2641,(R Z6954 u6 6),Z2641,Z2641⟩,⟨Z3382,Z7516,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3713,Z7768,(R u72 Z184 72)⟩,⟨(R u21 Z1164 21),(R Z4917 u120 120),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u57 Z2067 57),Z6570,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2924 57),Z7067,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z510,Z4062,Z510,Z510⟩,⟨(R u27 Z1401 27),Z5177,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2341,Z6763,Z2341,Z2341⟩,⟨(R u121 Z3136 121),Z7185,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z715,Z4252,Z715,Z715⟩,⟨Z1547,(R Z5769 u36 36),Z1547,Z1547⟩,⟨(R Z2482 u108 108),Z6877,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3267,Z7318,Z3267,Z3267⟩⟩,⟨⟨(R u114 Z924 114),Z4520,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1845,Z6105,Z1845,Z1845⟩,⟨(R u114 Z2687 114),(R Z6996 u6 6),(R u114 Z2687 114),(R u114 Z2687 114)⟩,⟨Z3445,Z7545,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3524,Z7696,(R u65 Z27 65)⟩,⟨Z1005,(R Z4578 u36 36),Z1005,Z1005⟩,⟨(R u37 Z1885 37),Z6154,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2776 u38 38) u50 50),(R (R (R Z7016 u6 6) u44 44) u108 108),(R (R Z2776 u38 38) u50 50),(R (R Z2776 u38 38) u50 50)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),Z3787,Z7791,(R u88 (R u72 Z382 72) 88)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5051 u120 120),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2152,Z6676,Z2152,Z2152⟩,⟨(R u57 Z2947 57),Z7132,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4128,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,(R Z5363 u36 36),Z1496,Z1496⟩,⟨(R Z2380 u102 102),Z6803,(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3182,(R (R Z7250 u44 44) u108 108),Z3182,Z3182⟩⟩,⟨⟨Z764,Z4336,Z764,Z764⟩,⟨(R u91 Z1591 91),Z5966,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u114 Z2579 114),(R Z6906 u6 6),(R u114 Z2579 114),(R u114 Z2579 114)⟩,⟨Z3293,Z7367,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3614,Z7737,(R u65 Z70 65)⟩,⟨(R u88 Z1033 88),(R Z4659 u120 120),(R u88 Z1033 88),(R u88 Z1033 88)⟩,⟨(R u37 Z1962 37),Z6250,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2829,(R Z7032 u6 6),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z443 65),Z3840,Z7811,(R u65 Z443 65)⟩,⟨Z1351,Z5095,Z1351,Z1351⟩,⟨Z2214,(R Z6729 u6 6),Z2214,Z2214⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7149,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z644 u5 5),(R Z4174 u120 120),(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1513,Z5452,Z1513,Z1513⟩,⟨Z2416,Z6844,Z2416,Z2416⟩,⟨Z3203,Z7267,Z3203,Z3203⟩⟩,⟨⟨(R u16 Z787 16),Z4412,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R Z1655 u80 80),Z6020,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2597,(R Z6926 u6 6),Z2597,Z2597⟩,⟨Z3320,Z7387,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,Z7754,(R u65 Z129 65)⟩,⟨(R u88 Z1134 88),Z4722,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨(R u101 Z2000 101),Z6510,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2864,Z7052,Z2864,Z2864⟩⟩,⟨⟨Z491,Z3880,(R (R Z7832 u44 44) u108 108),Z491⟩,⟨(R u91 Z1385 91),Z5146,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u101 Z2310 101),Z6748,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3096,Z7167,Z3096,Z3096⟩⟩,⟨⟨Z681,Z4212,Z681,Z681⟩,⟨Z1535,(R Z5734 u120 120),Z1535,Z1535⟩,⟨(R u16 Z2439 16),(R (R Z6864 u44 44) u108 108),(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3246,Z7286,Z3246,Z3246⟩⟩,⟨⟨Z883,Z4486,Z883,Z883⟩,⟨(R Z1786 u36 36),(R Z6081 u6 6),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2646,(R Z6958 u6 6),Z2646,Z2646⟩,⟨Z3388,Z7525,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z3722,Z7774,(R u101 (R u65 Z227 65) 101)⟩,⟨(R u88 Z1182 88),Z4954,(R u88 Z1182 88),(R u88 Z1182 88)⟩,⟨(R u121 Z2096 121),Z6592,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2931 121),(R (R Z7088 u44 44) u108 108),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4078,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1421 91),(R Z5188 u120 120),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2350 u38 38),Z6770,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z3143 121),Z7205,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R Z719 u80 80),Z4272,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1551,(R Z5780 u36 36),Z1551,Z1551⟩,⟨(R (R Z2486 u80 80) u108 108),Z6882,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3271,(R (R Z7346 u44 44) u108 108),Z3271,Z3271⟩⟩,⟨⟨Z930,Z4536,Z930,Z930⟩,⟨Z1854,Z6116,Z1854,Z1854⟩,⟨Z2700,(R Z7000 u6 6),Z2700,Z2700⟩,⟨Z3463,(R (R Z7549 u44 44) u108 108),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36403 ok36403)
