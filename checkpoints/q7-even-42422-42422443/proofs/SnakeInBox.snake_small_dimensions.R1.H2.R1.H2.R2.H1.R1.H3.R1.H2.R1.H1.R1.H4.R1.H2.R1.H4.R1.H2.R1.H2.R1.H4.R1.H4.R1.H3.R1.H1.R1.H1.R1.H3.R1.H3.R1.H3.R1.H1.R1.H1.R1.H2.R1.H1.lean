import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 1071965570347958342) (lf 57349)) (node (lf 57727649128487) (lf 1117018065000661092) (lf 57727649128487) (lf 57727649128487)) (node (lf 141300197630113) (lf 1117019166458445926) (lf 141300197630113) (lf 141300197630113)) (node (lf 1639378441399468076) (lf 792710505600253964) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 7379454317793767399556) (lf 3359079) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16040452239) (lf 139653010292862) (lf 16040452239) (lf 16040452239)) (node (lf 14966972615) (lf 1466394) (lf 14966972615) (lf 14966972615)) (node (lf 2056371) (lf 8560136005003482988558) (lf 2056371) (lf 2056371))) (node (node (lf 5838725143) (lf 136352529252472) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 8486529180390187106332) (lf 1564839) (lf 1564839)) (node (lf 69825364451415) (lf 127555362160720) (lf 69825364451415) (lf 69825364451415)) (node (lf 70926889607277) (lf 108862389141536) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88521357582479) (lf 1116999921649516590) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557138589) (lf 131956429127724) (lf 106115557138589) (lf 106115557138589)) (node (lf 128108608643271) (lf 846751501300236296) (lf 128108608643271) (lf 128108608643271)) (node (lf 141303956119745) (lf 14898937936) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1335443) (lf 3309885) (lf 1335443) (lf 1335443)) (node (lf 1044931881915957384) (lf 783712106733486108) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1459221260487139394) (lf 1144052859924365436) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 69826438324271) (lf 8707754992490189996044) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1171471) (lf 3285391) (lf 1171471) (lf 1171471)) (node (lf 132503030849709) (lf 900822190256504856) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698586323) (lf 12617932860) (lf 14698586323) (lf 14698586323)) (node (lf 16980582645) (lf 1062927584633421838) (lf 16980582645) (lf 16980582645))) (node (node (lf 10330428900450345598984) (lf 878307490923020316) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 8120639513) (lf 123158725378078) (lf 8120639513) (lf 8120639513)) (node (lf 140202699579599) (lf 6936606350433440595976) (lf 140202699579599) (lf 140202699579599)) (node (lf 9445872513900345131196) (lf 87966299488288) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 35736342732825) (lf 1116999922454822970) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 1035951071677956148) (lf 4362592315) (lf 4362592315)) (node (lf 1621361843598295080) (lf 1062924286098538504) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 3178761) (lf 96762392510512) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3260743) (lf 1543626759) (lf 1543626759)) (node (lf 12685025453) (lf 123156577779752) (lf 12685025453) (lf 12685025453)) (node (lf 127556839325832) (lf 9395658764) (lf 127556839325832) (lf 127556839325832)) (node (lf 8855513644349823500462) (lf 891790796242763790) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 97316511015049) (lf 3219847) (lf 97316511015049) (lf 97316511015049)) (node (lf 132504104607889) (lf 900812294920142876) (lf 132504104607889) (lf 132504104607889)) (node (lf 122609976631495) (lf 15838576691) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089207) (lf 655386) (lf 2089207) (lf 2089207))) (node (node (lf 85232590957989897410068490) (lf 1135014319085289502) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12819341499) (lf 7084387486198430908456) (lf 12819341499) (lf 12819341499)) (node (lf 7181475939) (lf 8781289765007005958152) (lf 7181475939) (lf 7181475939)) (node (lf 140203773386943) (lf 9445777888822361391136) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 123705863938193) (lf 125357748936804) (lf 123705863938193) (lf 123705863938193)) (node (lf 17114325179) (lf 9298276008120105762874) (lf 17114325179) (lf 17114325179)) (node (lf 136905372803241) (lf 9445372553860781031436) (lf 136905372803241) (lf 136905372803241)) (node (lf 3490073) (lf 8191246184813662093372) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188972292462395396) (lf 3244381) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049777679) (lf 1116998270368809024) (lf 61026049777679) (lf 61026049777679)) (node (lf 1925315) (lf 12013649934) (lf 1925315) (lf 1925315)) (node (lf 1153054011731837104) (lf 103363622961166) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10537345157) (lf 107213659177000) (lf 10537345157) (lf 10537345157)) (node (lf 11363716799950966136882) (lf 1080966175619760156) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1007707) (lf 1112518862949941308) (lf 1007707) (lf 1007707)) (node (lf 8389615723) (lf 5369266202) (lf 8389615723) (lf 8389615723))) (node (node (lf 103364831715468) (lf 1144021519011135528) (lf 103364831715468) (lf 103364831715468)) (node (lf 68723839311917) (lf 1080990365681238056) (lf 68723839311917) (lf 68723839311917)) (node (lf 13134604257418583777348) (lf 8707583853505326350344) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 141304359002353) (lf 129754989428796) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 2751782947) (lf 131955758227542) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268288241696) (lf 16107962568) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906726115) (lf 7305631306099873546252) (lf 15906726115) (lf 15906726115)) (node (lf 3457321) (lf 1153030364848504900) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 90119) (lf 3408183) (lf 8707908146763358076998) (lf 90119)) (node (lf 57728185999369) (lf 1117019164512288870) (lf 57728185999369) (lf 57728185999369)) (node (lf 9445602264933595480224) (lf 1135043460572610680) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 139104396091565) (lf 846753700323491852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1155085) (lf 3228009) (lf 1155085) (lf 1155085)) (node (lf 1450033) (lf 131956831551590) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 12013043738) (lf 14966972559) (lf 14966972559)) (node (lf 9224480056518695862450) (lf 999877188910612494) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429659287) (lf 878294296514854936) (lf 14429659287) (lf 14429659287)) (node (lf 2023575) (lf 1135039057962696732) (lf 2023575) (lf 2023575)) (node (lf 12913148743045081579550) (lf 129750358917200) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 8658067517) (lf 129753110380576) (lf 8658067517) (lf 8658067517))) (node (node (lf 122608365609119) (lf 123158390014004) (lf 122608365609119) (lf 122608365609119)) (node (lf 139101174472861) (lf 9298276000423524368428) (lf 139101174472861) (lf 139101174472861)) (node (lf 131407143297191) (lf 8781496930589865377800) (lf 131407143297191) (lf 131407143297191)) (node (lf 9482770506747171569856) (lf 17180917840) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (node (lf 12550791341) (lf 109961632940060) (lf 12550791341) (lf 12550791341)) (node (lf 1630279) (lf 98415417704456) (lf 1630279) (lf 1630279)) (node (lf 13503584176538449985582) (lf 1044912086343876620) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961593105864873598986) (lf 3391859) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751783057) (lf 1035951069798907928) (lf 106114751783057) (lf 106114751783057)) (node (lf 696403) (lf 2023492) (lf 696403) (lf 696403)) (node (lf 16980549861) (lf 8781695092272004923406) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780617) (lf 1035935127148740636) (lf 10805780617) (lf 10805780617)) (node (lf 16711622837) (lf 1035951070201561118) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 8707493781512778776584) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 1153060609204256956) (lf 1071944679626932256) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1297071879269629976) (lf 954870336271843392) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 4228341807) (lf 9298276004821570879540) (lf 4228341807) (lf 4228341807)) (node (lf 128108608659625) (lf 8781713103371979554824) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178765) (lf 1071953475719954480) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4765048839) (lf 3244363) (lf 4765048839) (lf 4765048839)) (node (lf 15906349229) (lf 864785696119324716) (lf 15906349229) (lf 15906349229)) (node (lf 876623) (lf 846775145632071692) (lf 876623) (lf 876623)) (node (lf 132507192107241) (lf 1062927584632979470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 97317584773261) (lf 3359103) (lf 97317584773261) (lf 97317584773261)) (node (lf 8855301943827497320592) (lf 9297915703657241051164) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568553951382) (lf 15973376110) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8658034793) (lf 15972810778) (lf 8658034793) (lf 8658034793))) (node (node (lf 2214830107) (lf 878304193193394216) (lf 2214830107) (lf 2214830107)) (node (lf 35738222026805) (lf 900825489865179176) (lf 35738222026805) (lf 35738222026805)) (node (lf 15772459235) (lf 846751500763086856) (lf 15772459235) (lf 15772459235)) (node (lf 9445881518900173848766) (lf 108863462883376) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 123708011454617) (lf 138551888470140) (lf 123708011454617) (lf 123708011454617)) (node (lf 1581121) (lf 9298122889031309770816) (lf 1581121) (lf 1581121)) (node (lf 9150666052579048063144) (lf 846753699786342412) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3359007) (lf 9445624781828193304636) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110511187370119) (lf 3162463) (lf 110511187370119) (lf 110511187370119)) (node (lf 91277957943850287122137102) (lf 125357748519012) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15839371404) (lf 1112492471583473678) (lf 15839371404) (lf 15839371404)) (node (lf 111830139851395718072385586) (lf 122055320911886) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14295670941) (lf 107214867136570) (lf 14295670941) (lf 14295670941)) (node (lf 12685090997) (lf 900825489059872796) (lf 12685090997) (lf 12685090997)) (node (lf 14967070931) (lf 16576544836) (lf 14967070931) (lf 14967070931)) (node (lf 8523833403) (lf 140746078847002) (lf 8523833403) (lf 8523833403))) (node (node (lf 52229017165851) (lf 1035935128222482476) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 1135039058768003112) (lf 68723570745373) (lf 68723570745373)) (node (lf 129757943210210) (lf 103363220307976) (lf 129757943210210) (lf 129757943210210)) (node (lf 141304358969569) (lf 655428) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11342766243) (lf 125359359549540) (lf 11342766243) (lf 11342766243)) (node (lf 141300197744829) (lf 1117018065336205412) (lf 141300197744829) (lf 141300197744829)) (node (lf 16846282987) (lf 96766418878476) (lf 16846282987) (lf 16846282987)) (node (lf 3359023) (lf 130849266335812) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 1071978764487606352) (lf 77978150488493595035746308)) (node (lf 128104984289447) (lf 138554572824700) (lf 128104984289447) (lf 128104984289447)) (node (lf 565315) (lf 9150621013826612281444) (lf 565315) (lf 565315)) (node (lf 9298240007368016167084) (lf 891789696731480076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 9887652997285959254020) (lf 3539307) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 139654084034686) (lf 35737416605737) (lf 35737416605737)) (node (lf 22549241934) (lf 10738393120) (lf 22549241934) (lf 22549241934)) (node (lf 8121131093) (lf 1152999578522910734) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429708439) (lf 123158389784600) (lf 14429708439) (lf 14429708439)) (node (lf 3825639465) (lf 1008898686111252510) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 1071984262649856104) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224768237) (lf 792721500716531744) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 999887088878010510) (lf 1116999922052169780) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 139100905906333) (lf 8486340039101441851438) (lf 139100905906333) (lf 139100905906333)) (node (lf 9076870067985174806694) (lf 1071931485487398920) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162371) (lf 129757942218856) (lf 3162371) (lf 3162371)))) (node (node (node (lf 9463472261) (lf 3195205) (lf 9463472261) (lf 9463472261)) (node (lf 128655344107682) (lf 1116978479159509020) (lf 128655344107682) (lf 128655344107682)) (node (lf 127008023060679) (lf 891811141637423112) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192090799) (lf 8781650055176219508748) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 927828394321764486) (lf 3252619) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318390276241) (lf 1080989265095852056) (lf 97318390276241) (lf 97318390276241)) (node (lf 7852433477) (lf 1466448) (lf 7852433477) (lf 7852433477)) (node (lf 16443547829) (lf 10737680410) (lf 16443547829) (lf 16443547829))) (node (node (lf 828750302635278472) (lf 1144021518205829148) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416524441) (lf 1135039058096914462) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 5903597689503081414664) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 70927023726655) (lf 8781541979780278698016) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 106113677910169) (lf 1035935129564659776) (lf 106113677910169) (lf 106113677910169)) (node (lf 8523341871) (lf 1008923976758116410) (lf 8523341871) (lf 8523341871)) (node (lf 136904835915977) (lf 6493893502061884063756) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293453) (lf 8560289146082511536176) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3211601) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 864793392700719162) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695949) (lf 135799081828364) (lf 1695949) (lf 1695949)) (node (lf 132507192074417) (lf 6936696425724523053070) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 792721505079378060) (lf 3473791) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 483379) (lf 900815593455075356) (lf 483379) (lf 483379)) (node (lf 5839167513) (lf 17181892736) (lf 5839167513) (lf 5839167513)) (node (lf 141303956185273) (lf 96762392346650) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537319477261) (lf 963877533915988008) (lf 33537319477261) (lf 33537319477261)) (node (lf 33539064504349) (lf 1035937876733116456) (lf 33539064504349) (lf 33539064504349)) (node (lf 1876069) (lf 999873890375385096) (lf 1876069) (lf 1876069)) (node (lf 70927023841345) (lf 129754184122416) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 8265006124671624773784) (lf 1035944475614822484) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738222010401) (lf 1144037463540351040) (lf 35738222010401) (lf 35738222010401)) (node (lf 1925227) (lf 999876089398640652) (lf 1925227) (lf 1925227)) (node (lf 3178785) (lf 1071960072789819452) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110511187435657) (lf 3318163) (lf 110511187435657) (lf 110511187435657)) (node (lf 16040468655) (lf 131955623592020) (lf 16040468655) (lf 16040468655)) (node (lf 7449747535) (lf 98415820800014) (lf 7449747535) (lf 7449747535)) (node (lf 2007251) (lf 140747018862606) (lf 2007251) (lf 2007251))) (node (node (lf 954862087250788484) (lf 116561319952468) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 1515699) (lf 131954818383900) (lf 1515699) (lf 1515699)) (node (lf 8389353501) (lf 135805256138820) (lf 8389353501) (lf 8389353501)) (node (lf 16980599003) (lf 129749620490266) (lf 16980599003) (lf 16980599003))) (node (node (lf 17044242358287) (lf 1144021519279570988) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187741) (lf 1080969475228434476) (lf 106115557187741) (lf 106115557187741)) (node (lf 1892455) (lf 122054918258696) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 15972810820) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 11745419427) (lf 16107962563) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 138554572865660) (lf 106115557171377) (lf 106115557171377)) (node (lf 1941613) (lf 9395896332) (lf 1941613) (lf 1941613)) (node (lf 3506479) (lf 1071978764487606340) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1597573) (lf 3473723) (lf 1071986461069115472) (lf 1597573)) (node (lf 128104984289417) (lf 1144052856904466556) (lf 128104984289417) (lf 128104984289417)) (node (lf 1630403) (lf 1117024664419237990) (lf 1630403) (lf 1630403)) (node (lf 9298240007367613317292) (lf 1062926485121695756) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918820095555379332) (lf 3260781) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1369129474381414440) (lf 8412490000317058220056) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 5839167571) (lf 1062947929088426016) (lf 5839167571) (lf 5839167571)) (node (lf 8389566517) (lf 8781541969884674048014) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910025) (lf 1135014318682636312) (lf 1677910025) (lf 1677910025)) (node (lf 4362543129) (lf 1008905283181117470) (lf 4362543129) (lf 4362543129)) (node (lf 140202833862815) (lf 5239505895649074839560) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224719037) (lf 7305757417884556427296) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401632412) (lf 1008908583192444980) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 66527500754985) (lf 8781541966586139164680) (lf 66527500754985) (lf 66527500754985)) (node (lf 3326211) (lf 140753327095916) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1006706695) (lf 3342661) (lf 1006706695) (lf 1006706695)) (node (lf 59927477755949) (lf 810740301567524904) (lf 59927477755949) (lf 59927477755949)) (node (lf 8486466157489704943750) (lf 98415686139916) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735727) (lf 720654007852548110) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 79724190736521) (lf 3449251) (lf 79724190736521) (lf 79724190736521)) (node (lf 132503030833297) (lf 1008893188418813980) (lf 132503030833297) (lf 132503030833297)) (node (lf 5839151175) (lf 15570108467) (lf 5839151175) (lf 5839151175)) (node (lf 1040503) (lf 11811553306) (lf 1040503) (lf 1040503))) (node (node (lf 50029725442067) (lf 123158389833758) (lf 50029725442067) (lf 50029725442067)) (node (lf 1531963) (lf 1080958479843557416) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 639585918440816648) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358985951) (lf 1062937480238071840) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 123708011454623) (lf 1144021520621748288) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 8486529196882861523002) (lf 12953575583) (lf 12953575583)) (node (lf 136904835899593) (lf 8190993956846249820172) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244303) (lf 1062952873400762428) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13355901063) (lf 3342673) (lf 13355901063) (lf 13355901063)) (node (lf 26941189316623) (lf 123158188392512) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695939) (lf 135799215702030) (lf 1695939) (lf 1695939)) (node (lf 141303419347121) (lf 8560009904213916385294) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1237139) (lf 16107724811) (lf 1237139) (lf 1237139)) (node (lf 1532083) (lf 900822190524940316) (lf 1532083) (lf 1532083)) (node (lf 189121772027928) (lf 135802303053884) (lf 189121772027928) (lf 189121772027928)) (node (lf 1121531563521933496) (lf 103359462211610) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 10805813389) (lf 131952670171176) (lf 10805813389) (lf 10805813389)) (node (lf 68723570860061) (lf 1035951070872649768) (lf 68723570860061) (lf 68723570860061)) (node (lf 107598678076773038304280644) (lf 87970057289736) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 1729453183866994752) (lf 108864268189756) (lf 1729453183866994752) (lf 1729453183866994752))) (node (node (lf 1306097771362959395) (lf 1144030866671910996) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 70922862534705) (lf 1144046259633373248) (lf 70922862534705) (lf 70922862534705)) (node (lf 7449960547) (lf 1152998479010938892) (lf 7449960547) (lf 7449960547)) (node (lf 3326241) (lf 999907975236206660) (lf 3326241) (lf 3326241)))) (node (node (node (lf 7379382255801213173892) (lf 3391845) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11745419407) (lf 126458870759526) (lf 11745419407) (lf 11745419407)) (node (lf 5302181903) (lf 1062947927880466446) (lf 5302181903) (lf 5302181903)) (node (lf 2023635) (lf 8781442890692871716878) (lf 2023635) (lf 2023635))) (node (node (lf 2080579607) (lf 126456924602470) (lf 2080579607) (lf 2080579607)) (node (lf 2023609) (lf 1008923974744850460) (lf 2023609) (lf 2023609)) (node (lf 191323345469468) (lf 140749501890628) (lf 191323345469468) (lf 191323345469468)) (node (lf 17114816699) (lf 1153051255569743898) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 123158389964846) (lf 52231030431759) (lf 52231030431759)) (node (lf 139100906021045) (lf 1117002670294368300) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029808365639) (lf 140746616209416) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304224686273) (lf 127556637229126) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503515783) (lf 138553499082876) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728417) (lf 1135039061720793172) (lf 141300197728417) (lf 141300197728417)) (node (lf 68726792429613) (lf 130851279847436) (lf 68726792429613) (lf 68726792429613)) (node (lf 3326257) (lf 1153051255569743940) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 1153030364848586822) (lf 90117)) (node (lf 57727112241161) (lf 1135032463510175844) (lf 57727112241161) (lf 57727112241161)) (node (lf 7121298999747529801888) (lf 136355549806712) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 139104396091621) (lf 8191147079233580695564) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 131403384938639) (lf 131956697333860) (lf 131403384938639) (lf 131403384938639)) (node (lf 16040714439) (lf 974874) (lf 16040714439) (lf 16040714439)) (node (lf 1859795) (lf 8707709957593427836942) (lf 1859795) (lf 1859795))) (node (node (lf 10268893331) (lf 138551552508028) (lf 10268893331) (lf 10268893331)) (node (lf 1564823) (lf 9150611967044938924060) (lf 1564823) (lf 1564823)) (node (lf 69825364451359) (lf 135805256138832) (lf 69825364451359) (lf 69825364451359)) (node (lf 8389615725) (lf 10738073632) (lf 8389615725) (lf 8389615725))) (node (node (lf 122606352326807) (lf 1135014320159031342) (lf 122606352326807) (lf 122606352326807)) (node (lf 139101174472885) (lf 1144037462198173740) (lf 139101174472885) (lf 139101174472885)) (node (lf 131407277777095) (lf 7305757404690416893960) (lf 131407277777095) (lf 131407277777095)) (node (lf 141303419248833) (lf 15570108496) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 1044936279962468488) (lf 810733704497758236) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1459212463387459588) (lf 135805524607027) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 69826438291503) (lf 8781541968785162420236) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 9961448981879698046982) (lf 3309935) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783081) (lf 1008908581313396760) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 557107) (lf 14698602707) (lf 14698602707)) (node (lf 16712114405) (lf 8707863079980758712334) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780631) (lf 109964250284060) (lf 10805780631) (lf 10805780631)) (node (lf 12953526453) (lf 1080980469405351966) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579551) (lf 7305541231908302716936) (lf 140202699579551) (lf 140202699579551)) (node (lf 1153060609606975676) (lf 999887084515262496) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10625612834976808796184) (lf 1135014320964337722) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592303) (lf 1117015864970772532) (lf 4362592303) (lf 4362592303)) (node (lf 132506789404901) (lf 1071931485487497224) (lf 132506789404901) (lf 132506789404901)) (node (lf 3211529) (lf 999895880608284720) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3342663) (lf 2617368583) (lf 2617368583)) (node (lf 11879686285) (lf 1026913083681701928) (lf 11879686285) (lf 11879686285)) (node (lf 127556839325832) (lf 12013633548) (lf 127556839325832) (lf 127556839325832)) (node (lf 9372026984762365821102) (lf 78070694494222) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 97317584773263) (lf 3391869) (lf 97317584773263) (lf 97317584773263)) (node (lf 7084346957107568115856) (lf 8486258964412544385052) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 118211661586583) (lf 15839158380) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023655) (lf 14898937882) (lf 2023655) (lf 2023655))) (node (node (lf 1286173) (lf 1144021518340046878) (lf 1286173) (lf 1286173)) (node (lf 16845873339) (lf 1008908582387138600) (lf 16845873339) (lf 16845873339)) (node (lf 6778806307) (lf 9445372551661757775880) (lf 6778806307) (lf 6778806307)) (node (lf 9445881521099734106334) (lf 9445804910420125663264) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 123708011454621) (lf 126457260564582) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819226783) (lf 123158725656640) (lf 12819226783) (lf 12819226783)) (node (lf 132506789159081) (lf 720652908340920332) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162395) (lf 8560181066288524214332) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188972293469052934) (lf 3277149) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 61027123585039) (lf 1135012668878323776) (lf 61027123585039) (lf 61027123585039)) (node (lf 1925339) (lf 9530433550) (lf 1925339) (lf 1925339)) (node (lf 1153054011731804336) (lf 9530015758) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 12147990681) (lf 107213927612460) (lf 12147990681) (lf 12147990681)) (node (lf 11363716799950966136882) (lf 9150422815860589019164) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 745499) (lf 108863664209988) (lf 745499) (lf 745499)) (node (lf 8389615675) (lf 122052099473434) (lf 8389615675) (lf 8389615675))) (node (node (lf 1302559) (lf 878307491996762156) (lf 1302559) (lf 1302559)) (node (lf 68723839311901) (lf 9298194933431208296488) (lf 68723839311901) (lf 68723839311901)) (node (lf 130307766132963) (lf 8781370829800298774536) (lf 130307766132963) (lf 130307766132963)) (node (lf 141304359002337) (lf 130854501072956) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 3154452519) (lf 1117010368419266646) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228421268019740704) (lf 138553499123836) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846266603) (lf 720652911562194956) (lf 16846266603) (lf 16846266603)) (node (lf 3522857) (lf 122052099571780) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 155655) (lf 3424567) (lf 8781713137456840015942) (lf 155655)) (node (lf 10920940896786848227366) (lf 1135033563021803622) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 9445602264933327044768) (lf 1144050659827368056) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057627309) (lf 7305757406889440149516) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1206980094170578948) (lf 3309929) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 26941189365801) (lf 1117019161089736806) (lf 26941189365801) (lf 26941189365801)) (node (lf 16040714383) (lf 135804584968218) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 1044913185855406094) (lf 2007157) (lf 2007157))) (node (node (lf 10671546515) (lf 878304192119652376) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361316282518) (lf 1144046257217454108) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12913288357382577569822) (lf 135805524607056) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 8389566573) (lf 130852622024736) (lf 8389566573) (lf 8389566573))) (node (node (lf 122606218043535) (lf 1026927929504596020) (lf 122606218043535) (lf 122606218043535)) (node (lf 103915996946589) (lf 1008905284254859310) (lf 103915996946589) (lf 103915996946589)) (node (lf 9076870068535266394310) (lf 74772159954952) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 9482770506746634698944) (lf 127558247841886) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 872488965) (lf 3522881) (lf 872488965) (lf 872488965)) (node (lf 102266259734690) (lf 123155772473372) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027736550504854511682) (lf 12013600776) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13503584176538181550126) (lf 1062926485121794060) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 81605370723245044522893318) (lf 3424627) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 132504104607919) (lf 131956428963864) (lf 132504104607919) (lf 132504104607919)) (node (lf 5704933445) (lf 13289021510) (lf 5704933445) (lf 5704933445)) (node (lf 16980549845) (lf 9445777878926756741134) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416458905) (lf 131954482839580) (lf 12416458905) (lf 12416458905)) (node (lf 12953526441) (lf 1117015863494377502) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 8781280757807751200776) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 2089087) (lf 1153009474127560736) (lf 2089087) (lf 2089087))) (node (node (lf 1297071879269613592) (lf 963877535526600768) (lf 1297071879269613592) (lf 1297071879269613592)) (node (lf 4228341791) (lf 1080969476167958586) (lf 4228341791) (lf 4228341791)) (node (lf 136905372803303) (lf 9445795890026731372552) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195149) (lf 8191246178216592326704) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3260747) (lf 9597689991) (lf 9597689991)) (node (lf 15906218125) (lf 1026915282704957484) (lf 15906218125) (lf 15906218125)) (node (lf 647179) (lf 76970377764876) (lf 647179) (lf 647179)) (node (lf 141303419363565) (lf 1071934784021938190) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 97317584773257) (lf 3383707) (lf 97317584773257) (lf 97317584773257)) (node (lf 8855301943827497287824) (lf 900814493943431196) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1108003719927611542) (lf 15972884590) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926621024313) (lf 17180917786) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 33537051025421) (lf 878307491728326696) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738222026797) (lf 1008911880922071080) (lf 35738222026797) (lf 35738222026797)) (node (lf 15369789603) (lf 74771354304520) (lf 15369789603) (lf 15369789603)) (node (lf 9408965512754617893054) (lf 11811815472) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 123708011454609) (lf 139651400097918) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356260913) (lf 131956429291584) (lf 35738356260913) (lf 35738356260913)) (node (lf 8855486620552901755048) (lf 76970377560076) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3408159) (lf 999902477678149692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110511187370117) (lf 3211615) (lf 110511187370117) (lf 110511187370117)) (node (lf 11879702695) (lf 126457260146790) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 98415820701710) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 127552879132686) (lf 2023669) (lf 2023669))) (node (node (lf 810733705035399300) (lf 105562780467211) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 16443220149) (lf 1080969474154692636) (lf 16443220149) (lf 16443220149)) (node (lf 16846151899) (lf 122057803939908) (lf 16846151899) (lf 16846151899)) (node (lf 8255266875) (lf 999907975236206618) (lf 8255266875) (lf 8255266875))) (node (node (lf 18144022421519) (lf 131954482970668) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 900815594528817196) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 134155989721314) (lf 9127362568) (lf 134155989721314) (lf 134155989721314)) (node (lf 141304358969537) (lf 14898937924) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11745435815) (lf 126458871177318) (lf 11745435815) (lf 11745435815)) (node (lf 106115691323553) (lf 131956832010342) (lf 106115691323553) (lf 106115691323553)) (node (lf 1958123) (lf 103363488743436) (lf 1958123) (lf 1958123)) (node (lf 3408175) (lf 140746078945348) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 1153043558988234832) (lf 1106053)) (node (lf 128104447402121) (lf 139654084452478) (lf 128104447402121) (lf 128104447402121)) (node (lf 581699) (lf 9298194966416557129828) (lf 581699) (lf 581699)) (node (lf 8855504637150434525356) (lf 76971183210508) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 95118293082253) (lf 3178861) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369121227842879528) (lf 1008892088638734360) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 22549241934) (lf 16577200160) (lf 22549241934) (lf 22549241934)) (node (lf 8121131061) (lf 891790796914212878) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 1035935126880305176) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 1008900885134540830) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 1112519965414375528) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768189) (lf 8707655924293503942688) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 999903581619609750) (lf 1135014320561684532) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 7084401006900703232156) (lf 9150422825756193669166) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1908841) (lf 1152996279988027400) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 130857453863016) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1122437) (lf 3227973) (lf 1122437) (lf 1122437)) (node (lf 128655344124066) (lf 1134992877669023772) (lf 128655344124066) (lf 128655344124066)) (node (lf 7896134315035445444742) (lf 74772159815688) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203907735783) (lf 9445777877827245113356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 927837190414786694) (lf 3375481) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030833321) (lf 1117024659184746520) (lf 132503030833321) (lf 132503030833321)) (node (lf 16376307922) (lf 974928) (lf 16376307922) (lf 16376307922)) (node (lf 16443416757) (lf 846764694902669338) (lf 16443416757) (lf 16443416757))) (node (node (lf 17044376608787) (lf 878294296917508126) (lf 17044376608787) (lf 17044376608787)) (node (lf 16711622825) (lf 7084324435803647606824) (lf 16711622825) (lf 16711622825)) (node (lf 141302345490593) (lf 78074452492296) (lf 141302345490593) (lf 141302345490593)) (node (lf 115457138711704186634747966) (lf 9445624766435030515744) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 123705863954585) (lf 131954483134528) (lf 123705863954585) (lf 123705863954585)) (node (lf 8523341855) (lf 1035951072080609338) (lf 8523341855) (lf 8523341855)) (node (lf 136905372803301) (lf 639588117464072204) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 8781650074967428808752) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10134610055) (lf 3244369) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 123157785739322) (lf 130304812884109) (lf 130304812884109)) (node (lf 1679555) (lf 891811141905858572) (lf 1679555) (lf 1679555)) (node (lf 141303419363505) (lf 720654010268516366) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 792721505079378056) (lf 3539327) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 417827) (lf 1080959578549895196) (lf 417827) (lf 417827)) (node (lf 8120885273) (lf 135801497747504) (lf 8120885273) (lf 8120885273)) (node (lf 1153058410315284712) (lf 999895880608120858) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214830093) (lf 123158389915688) (lf 2214830093) (lf 2214830093)) (node (lf 68723570860085) (lf 131954818482216) (lf 68723570860085) (lf 68723570860085)) (node (lf 59930162520133) (lf 1062924286098096136) (lf 59930162520133) (lf 59930162520133)) (node (lf 70927023808577) (lf 130853695766576) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 8265006124671624741008) (lf 131955624009812) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738221944865) (lf 1080989267780206656) (lf 35738221944865) (lf 35738221944865)) (node (lf 7449976939) (lf 1044912086343434252) (lf 7449976939) (lf 7449976939)) (node (lf 3211553) (lf 1153024867290447932) (lf 3211553) (lf 3211553)))) (node (node (node (lf 110512261177481) (lf 3342687) (lf 110512261177481) (lf 110512261177481)) (node (lf 97318524477583) (lf 123159664787542) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465167) (lf 1044933529370951694) (lf 5436465167) (lf 5436465167)) (node (lf 2007219) (lf 792711604306575374) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519223940) (lf 117660831580246) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 1564857) (lf 1117002669220626460) (lf 1564857) (lf 1564857)) (node (lf 8389304349) (lf 129754385449028) (lf 8389304349) (lf 8389304349)) (node (lf 16980598971) (lf 130849266335770) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915351) (lf 878300895061114926) (lf 52228882915351) (lf 52228882915351)) (node (lf 139101174472891) (lf 1026930677746794540) (lf 139101174472891) (lf 139101174472891)) (node (lf 57731273482311) (lf 127552476479496) (lf 57731273482311) (lf 57731273482311)) (node (lf 141304224751841) (lf 17180917828) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503515811) (lf 136354475827320) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 139654084493438) (lf 106115557171361) (lf 106115557171361)) (node (lf 68726792478821) (lf 122055186694156) (lf 68726792478821) (lf 68726792478821)) (node (lf 3178801) (lf 1071984262045827140) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204359) (lf 3506491) (lf 1153051255569743952) (lf 1204359)) (node (lf 128105521160329) (lf 131951597060120) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 1135039062928752742) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1071933684510654476) (lf 1957999) (lf 1957999))) (node (node (lf 918828891648401540) (lf 3309933) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318524526761) (lf 6862999526919656341528) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107603027) (lf 1112518861070893088) (lf 6107603027) (lf 6107603027)) (node (lf 7852564565) (lf 9445624756539425865742) (lf 7852564565) (lf 7852564565))) (node (node (lf 31338296188937) (lf 1144021517937393688) (lf 31338296188937) (lf 31338296188937)) (node (lf 8120705081) (lf 1008908581716049950) (lf 8120705081) (lf 8120705081)) (node (lf 140202699612375) (lf 630578716367486984) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224653501) (lf 8560136014899087638560) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 18144022470681) (lf 123158390063162) (lf 18144022470681) (lf 18144022470681)) (node (lf 9298010295745849426076) (lf 1080966177230372916) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 66527500738601) (lf 9445624753240890982408) (lf 66527500738601) (lf 66527500738601)) (node (lf 3514795) (lf 140753461313646) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1543577607) (lf 3162439) (lf 1543577607) (lf 1543577607)) (node (lf 59926672416781) (lf 837761899331797032) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 135799081484300) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773452463) (lf 9529671694) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 88520417992845) (lf 3473785) (lf 88520417992845) (lf 88520417992845)) (node (lf 106114751733905) (lf 9150296715071022415900) (lf 106114751733905) (lf 106114751733905)) (node (lf 6376054855) (lf 15570722920) (lf 6376054855) (lf 6376054855)) (node (lf 974951) (lf 12616957978) (lf 974951) (lf 974951))) (node (node (lf 85232590831888008332066826) (lf 1035935127282958366) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11585104751533025091634) (lf 6862972514117985091624) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 140752589668512) (lf 7305550239107557474312) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304358887647) (lf 1071944679627030560) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 106113677893785) (lf 116561655914580) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 9150620990736868098106) (lf 17114341567) (lf 17114341567)) (node (lf 136904835899561) (lf 8559928838321111941132) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260687) (lf 1071960072789721148) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13356032135) (lf 3227993) (lf 13356032135) (lf 13356032135)) (node (lf 61026184060967) (lf 1026926277821235264) (lf 61026184060967) (lf 61026184060967)) (node (lf 1794255) (lf 806232303759261710) (lf 1794255) (lf 1794255)) (node (lf 141303419314353) (lf 8707583856803861233678) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1728659) (lf 107212585435160) (lf 1728659) (lf 1728659)) (node (lf 1466531) (lf 7896044218846057807900) (lf 1466531) (lf 1466531)) (node (lf 189124053745688) (lf 1112497972228702268) (lf 189124053745688) (lf 189124053745688)) (node (lf 1153058410315186360) (lf 1044938474622779418) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12684894365) (lf 131954482937896) (lf 12684894365) (lf 12684894365)) (node (lf 35738221977645) (lf 131956429094952) (lf 35738221977645) (lf 35738221977645)) (node (lf 13134604257418583777378) (lf 6936696422425988169736) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 1729453183866961984) (lf 12617121852) (lf 1729453183866961984) (lf 1729453183866961984))) (node (node (lf 1368227) (lf 123159665205334) (lf 1368227) (lf 1368227)) (node (lf 70922862469153) (lf 9298276011418640646208) (lf 70922862469153) (lf 70922862469153)) (node (lf 8255299691) (lf 87970325725196) (lf 8255299691) (lf 8255299691)) (node (lf 3457315) (lf 1044943972181000260) (lf 3457315) (lf 3457315)))) (node (node (node (lf 7379454313395251101828) (lf 3424613) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 16040452263) (lf 16107962512) (lf 16040452263) (lf 16040452263)) (node (lf 7449862223) (lf 1062927585371848718) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 846754799835119630) (lf 2023603) (lf 2023603))) (node (node (lf 5838675991) (lf 16107307019) (lf 5838675991) (lf 5838675991)) (node (lf 1564851) (lf 1035951070067343388) (lf 1564851) (lf 1564851)) (node (lf 1567320846086340636) (lf 1062958375723958342) (lf 1567320846086340636) (lf 1567320846086340636)) (node (lf 16846119099) (lf 96767761055776) (lf 16846119099) (lf 16846119099))) (node (node (lf 86440483642843358226989070) (lf 1026927929101942830) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 103916399599773) (lf 1144024268058640428) (lf 103916399599773) (lf 103916399599773)) (node (lf 61029808136231) (lf 792708305771692040) (lf 61029808136231) (lf 61029808136231)) (node (lf 141304224555201) (lf 129755660517446) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8486285992611741450374) (lf 139653010710654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115288670369) (lf 1144046260975550548) (lf 106115288670369) (lf 106115288670369)) (node (lf 1639378441399517284) (lf 140746884644876) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3375413) (lf 1153052355081388100) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 8707863110767084290118) (lf 155653)) (node (lf 57728186064937) (lf 1144039662764933220) (lf 57728186064937) (lf 57728186064937)) (node (lf 9445602264933595545776) (lf 138554573062268) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 132507057823917) (lf 8707655913298387664908) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 122891) (lf 3457383) (lf 122891) (lf 122891)) (node (lf 131404458745999) (lf 1117018061578109028) (lf 131404458745999) (lf 131404458745999)) (node (lf 13893165199) (lf 2023450) (lf 13893165199) (lf 13893165199)) (node (lf 1859763) (lf 891790796243107854) (lf 1859763) (lf 1859763))) (node (node (lf 10671562903) (lf 139651064135806) (lf 10671562903) (lf 10671562903)) (node (lf 2023615) (lf 1080990364875931676) (lf 2023615) (lf 2023615)) (node (lf 69825364418591) (lf 129749620490291) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658067565) (lf 122056528871456) (lf 8658067565) (lf 8658067565))) (node (node (lf 105014166282383) (lf 878307492533633076) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557073053) (lf 8486529189186280128556) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777063) (lf 846751502105542664) (lf 131407277777063) (lf 131407277777063)) (node (lf 9482770506747171700960) (lf 15838576720) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (node (lf 1044936280432255112) (lf 837755302262030364) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1459221259480481796) (lf 806221308240166920) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13503584176538450182222) (lf 9445624755439914237964) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9961593097067773902854) (lf 3482023) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 97318524493969) (lf 9150422813661565763608) (lf 97318524493969) (lf 97318524493969)) (node (lf 14430134419) (lf 1466436) (lf 14430134419) (lf 14430134419)) (node (lf 16712114389) (lf 8781650056275731136526) (lf 16712114389) (lf 16712114389))) (node (node (lf 10268893321) (lf 954870333855924252) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 1008923974879068190) (lf 12416622761) (lf 12416622761)) (node (lf 140202699514015) (lf 630578719991365640) (lf 140202699514015) (lf 140202699514015)) (node (lf 1153060609606910140) (lf 1044923081460056096) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1297054836638056472) (lf 1144021520219095098) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 4362592287) (lf 1135030263480287284) (lf 4362592287) (lf 4362592287)) (node (lf 136904835916005) (lf 8707863076682223829000) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227913) (lf 1044931877553078320) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3162443) (lf 4764852231) (lf 4764852231)) (node (lf 15906250925) (lf 131952670801960) (lf 15906250925) (lf 15906250925)) (node (lf 15570903176) (lf 9396215820) (lf 15570903176) (lf 15570903176)) (node (lf 9372026984762097385646) (lf 999877188910268430) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520417976457) (lf 3416479) (lf 88520417976457) (lf 88520417976457)) (node (lf 8855301943827497320616) (lf 1080956280014962716) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122609976533143) (lf 15838666860) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023639) (lf 15570108442) (lf 2023639) (lf 2023639))) (node (node (lf 18143888236557) (lf 878296496611885096) (lf 18143888236557) (lf 18143888236557)) (node (lf 1126004373065261234) (lf 8486340035802906968104) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 7181492323) (lf 720650709317664776) (lf 7181492323) (lf 7181492323)) (node (lf 9445881521099734106302) (lf 103365904662576) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 106113677861009) (lf 16107765955) (lf 106113677861009) (lf 106113677861009)) (node (lf 17114325167) (lf 1026930679088971840) (lf 17114325167) (lf 17114325167)) (node (lf 136904835670185) (lf 9395453964) (lf 136904835670185) (lf 136904835670185)) (node (lf 3195163) (lf 8707755018878469062716) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972293469052932) (lf 3293533) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 11142112670088899641358) (lf 1144019868133081152) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1053962173398220994) (lf 16577052686) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 1153054011597586608) (lf 108861181181966) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 12147957893) (lf 107214061830190) (lf 12147957893) (lf 12147957893)) (node (lf 1387172460663054386) (lf 9297996768450533867548) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 6376087579) (lf 135802974158916) (lf 6376087579) (lf 6376087579)) (node (lf 8523833451) (lf 127550328700954) (lf 8523833451) (lf 8523833451))) (node (node (lf 18144022454287) (lf 109964250415148) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 9371981909726180720680) (lf 68723570810925) (lf 68723570810925)) (node (lf 134706081112293) (lf 9445453616455050592264) (lf 134706081112293) (lf 134706081112293)) (node (lf 141304359002305) (lf 140750105870396) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6912548903) (lf 1135024766928781398) (lf 6912548903) (lf 6912548903)) (node (lf 106115691421873) (lf 1035953272043389028) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941739) (lf 8560009903114404757516) (lf 1941739) (lf 1941739)) (node (lf 3375405) (lf 127550328799300) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548871) (lf 3473719) (lf 9445795924111591833670) (lf 548871)) (node (lf 10920940896786378440712) (lf 1144040762276560998) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 9445602263833815416992) (lf 1144052858850623612) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 139104127590573) (lf 846753701128798220) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1206988890263601156) (lf 3391851) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 35737416622125) (lf 136355549151352) (lf 35737416622125) (lf 35737416622125)) (node (lf 22549241934) (lf 10737836064) (lf 22549241934) (lf 22549241934)) (node (lf 8389599349) (lf 1062927584633323534) (lf 8389599349) (lf 8389599349))) (node (node (lf 14429642899) (lf 878307490654584856) (lf 14429642899) (lf 14429642899)) (node (lf 1515577) (lf 9298275991627431346204) (lf 1515577) (lf 1515577)) (node (lf 12913288357382309134366) (lf 140749501890640) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 8389500989) (lf 140748226822176) (lf 8389500989) (lf 8389500989))) (node (node (lf 122608365592719) (lf 1035935128759353396) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 1008908582789791790) (lf 139100905971885) (lf 139100905971885)) (node (lf 9076870068535266394278) (lf 999873890375729160) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 9482770504547611443392) (lf 129757271130206) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 128654538801314) (lf 1026906486611935260) (lf 128654538801314) (lf 128654538801314)) (node (lf 12027664488512300269574) (lf 98415418048520) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132507192090855) (lf 1071933684510752780) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 96217938927759) (lf 3473779) (lf 96217938927759) (lf 96217938927759)) (node (lf 132503030849681) (lf 1117015863091724312) (lf 132503030849681) (lf 132503030849681)) (node (lf 696389) (lf 16577511494) (lf 696389) (lf 696389)) (node (lf 16980549813) (lf 9445795893325266255886) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 1116999920441557020) (lf 12416393353) (lf 12416393353)) (node (lf 12953526425) (lf 1135030262003892254) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 9445363544462503018504) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023824991) (lf 891800692518862880) (lf 70927023824991) (lf 70927023824991))) (node (node (lf 88521357631641) (lf 123158390112320) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341883) (lf 123158725607482) (lf 8523341883) (lf 8523341883)) (node (lf 132506789404873) (lf 9445804897225986129928) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244301) (lf 1044931877553176624) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3342667) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 864790094165835828) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 98415686483980) (lf 876635) (lf 876635)) (node (lf 132507192107185) (lf 1152999578522566670) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 720655664502898824) (lf 3408255) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8855301943827363070096) (lf 8486276978811053899804) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1108007568553853078) (lf 16577839214) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 96761587040282) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1946378253) (lf 109964250382376) (lf 1946378253) (lf 1946378253)) (node (lf 35738222026781) (lf 123158725460008) (lf 35738222026781) (lf 35738222026781)) (node (lf 15504007331) (lf 891787497707880456) (lf 15504007331) (lf 15504007331)) (node (lf 2105473) (lf 122057602613296) (lf 2105473) (lf 2105473))) (node (node (lf 7084274890716363292816) (lf 123159530987604) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738356260897) (lf 1117015865776078912) (lf 35738356260897) (lf 35738356260897)) (node (lf 9150634525732254580904) (lf 891789696731136012) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3440927) (lf 1044938474622943292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 110512261111941) (lf 3244383) (lf 110512261111941) (lf 110512261111941)) (node (lf 12819243183) (lf 16107765904) (lf 12819243183) (lf 12819243183)) (node (lf 5436465223) (lf 78073312083982) (lf 5436465223) (lf 5436465223)) (node (lf 2056437) (lf 129751902421006) (lf 2056437) (lf 2056437))) (node (node (lf 954848893111255172) (lf 107215269789760) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 1098981675520925874) (lf 123158725361692) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 137453853434066) (lf 135804584968260) (lf 137453853434066) (lf 137453853434066)) (node (lf 17114833147) (lf 1062958370958917658) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165839) (lf 1116999921515298860) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557187765) (lf 1080959579623637036) (lf 106115557187765) (lf 106115557187765)) (node (lf 134156258156770) (lf 108860778528776) (lf 134156258156770) (lf 134156258156770)) (node (lf 141304358904033) (lf 15570108484) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11342766215) (lf 16107962379) (lf 11342766215) (lf 11342766215)) (node (lf 141300197744817) (lf 1117019164847833190) (lf 141300197744817) (lf 141300197744817)) (node (lf 1925347) (lf 9395798028) (lf 1925347) (lf 1925347)) (node (lf 3440943) (lf 1044957166320730180) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 1062977062656868432) (lf 1204357)) (node (lf 101716705222793) (lf 1135043458626453624) (lf 101716705222793) (lf 101716705222793)) (node (lf 680003) (lf 9371981942711529554020) (lf 680003) (lf 680003)) (node (lf 9298240007368015970476) (lf 999876089398984716) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 112711552868493) (lf 3195245) (lf 112711552868493) (lf 112711552868493)) (node (lf 1369129474381430828) (lf 9150287705672744402968) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 22549241934) (lf 846775146974248992) (lf 22549241934) (lf 22549241934)) (node (lf 8389566565) (lf 8191246159524894654478) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 131954482806808) (lf 1253401) (lf 1253401)) (node (lf 8120639541) (lf 1080958479172468766) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 1112519965682810988) (lf 123710025162911) (lf 123710025162911)) (node (lf 139105067180221) (lf 8781442900588476366880) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 999903581619609742) (lf 878307492936286266) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 9298023808194401697964) (lf 1026930677881012270) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 66527500755045) (lf 891787498379329544) (lf 66527500755045) (lf 66527500755045)) (node (lf 3252619) (lf 140753058660456) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1155205) (lf 3260741) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 1144000076923781148) (lf 1417261) (lf 1417261)) (node (lf 8486430125394151096454) (lf 74774777298952) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192058031) (lf 9445795892225754628108) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 927837191354318991) (lf 3408249) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 106114751766673) (lf 6862900449926877265948) (lf 106114751766673) (lf 106114751766673)) (node (lf 1761367) (lf 2023504) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 87965493887002) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 878307491057238046) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622809) (lf 8412490009113151242280) (lf 16711622809) (lf 16711622809)) (node (lf 17181712606) (lf 6493893499862860808200) (lf 17181712606) (lf 17181712606)) (node (lf 115457138711704186634616894) (lf 999887084515360800) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 106113677910161) (lf 1116999922857476160) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575611) (lf 1117015865373425722) (lf 12953575611) (lf 12953575611)) (node (lf 132506789388489) (lf 7305550241306580729868) (lf 132506789388489) (lf 132506789388489)) (node (lf 3162383) (lf 891816085010546748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208351879) (lf 3260753) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877965025420) (lf 109964048859200) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1794253) (lf 1112497969007476748) (lf 1794253) (lf 1794253)) (node (lf 141303419347177) (lf 7305631307199385174030) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 792721505079361672) (lf 3309953) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 417811) (lf 1008905283046899740) (lf 417811) (lf 417811)) (node (lf 8120868889) (lf 103358656905267) (lf 8120868889) (lf 8120868889)) (node (lf 9445854497302812360888) (lf 103358656905242) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 4093911069) (lf 1026927928699289640) (lf 4093911069) (lf 4093911069)) (node (lf 33539064438813) (lf 1117002670025932840) (lf 33539064438813) (lf 33539064438813)) (node (lf 59930430971973) (lf 1071931485487054856) (lf 59930430971973) (lf 59930430971973)) (node (lf 70926889590849) (lf 140749300564016) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 8265006124671490523280) (lf 1117009268907638868) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 70922862567473) (lf 1117024661869101120) (lf 70922862567473) (lf 70922862567473)) (node (lf 7315742819) (lf 1062926485121351692) (lf 7315742819) (lf 7315742819)) (node (lf 3277089) (lf 8707908141265799938108) (lf 3277089) (lf 3277089)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 110512261243017) (lf 110512261243017)) (node (lf 105015240155279) (lf 131955757809750) (lf 105015240155279) (lf 105015240155279)) (node (lf 6375989319) (lf 1112516660839645198) (lf 6375989319) (lf 6375989319)) (node (lf 2056439) (lf 7305703364793423233038) (lf 2056439) (lf 2056439))) (node (node (lf 954862087519273092) (lf 15033983120) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1515687) (lf 1135017067730141212) (lf 1515687) (lf 1515687)) (node (lf 191323345469524) (lf 130853897093188) (lf 191323345469524) (lf 191323345469524)) (node (lf 17114816747) (lf 140746078945306) (lf 17114816747) (lf 17114816747))) (node (node (lf 34636696870927) (lf 878307492130979886) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916399665325) (lf 1035937877001551916) (lf 103916399665325) (lf 103916399665325)) (node (lf 61029942616135) (lf 129751499767816) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304224751809) (lf 13288210502) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745419399) (lf 138553498501131) (lf 11745419399) (lf 11745419399)) (node (lf 106115557105825) (lf 1080990368634028116) (lf 106115557105825) (lf 106115557105825)) (node (lf 59930565189677) (lf 127552744914956) (lf 59930565189677) (lf 59930565189677)) (node (lf 3211569) (lf 1153049056546455620) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335431) (lf 3522875) (lf 8707908159957497610334) (lf 1335431)) (node (lf 828759099802173576) (lf 711654512695427100) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1859779) (lf 1135043461646352504) (lf 1859779) (lf 1859779)) (node (lf 69826438324327) (lf 1152998479011282956) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828892453732493) (lf 3342701) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 106114751783085) (lf 1008905282778464280) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107619411) (lf 12013928496) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 999877188910710798) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797321) (lf 878294296783290396) (lf 2214797321) (lf 2214797321)) (node (lf 3825541145) (lf 8486340030305348829214) (lf 3825541145) (lf 3825541145)) (node (lf 122610245099679) (lf 5903588682303826657288) (lf 122610245099679) (lf 122610245099679)) (node (lf 139104664527037) (lf 8707709967489032486944) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 35736342749213) (lf 1035935129162006586) (lf 35736342749213) (lf 35736342749213)) (node (lf 9298023808193998979228) (lf 9150422829054728552500) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1621353597059760168) (lf 999873890375827464) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3547567) (lf 846773491532791856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3211591) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723149) (lf 864783497096069160) (lf 59927477723149) (lf 59927477723149)) (node (lf 15570903238) (lf 806232303625043980) (lf 15570903238) (lf 15570903238)) (node (lf 9372026984762366017742) (lf 846754799297970190) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 97316511015053) (lf 3539321) (lf 97316511015053) (lf 97316511015053)) (node (lf 132504104607913) (lf 6862945485923151052828) (lf 132504104607913) (lf 132504104607913)) (node (lf 5839052823) (lf 15570231400) (lf 5839052823) (lf 5839052823)) (node (lf 974935) (lf 557082) (lf 974935) (lf 974935))) (node (node (lf 85232590957989897477251082) (lf 131954482855966) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 94905178124558541550665754) (lf 1008901985317273640) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 17181712544) (lf 8190993954647226564616) (lf 17181712544) (lf 17181712544)) (node (lf 141304358756543) (lf 1153009474127659040) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 123705863938201) (lf 117661167542358) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 9298194943326812946490) (lf 12819325103) (lf 12819325103)) (node (lf 128108474212521) (lf 8707502790911056789516) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293455) (lf 1153024867290349628) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3178845) (lf 1122313) (lf 1122313)) (node (lf 34637904994319) (lf 1035933477075992640) (lf 34637904994319) (lf 34637904994319)) (node (lf 1925327) (lf 1112477078420455438) (lf 1925327) (lf 1925327)) (node (lf 1153054011731837160) (lf 8781370833098833657870) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10537345171) (lf 107212853870620) (lf 10537345171) (lf 10537345171)) (node (lf 1466515) (lf 1008908581581832220) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 1044938479656304700) (lf 1794139) (lf 1794139)) (node (lf 2056315) (lf 1071960072789655578) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 1116999921246863400) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221977629) (lf 1135030262674980904) (lf 35738221977629) (lf 35738221977629)) (node (lf 13134568226422340206660) (lf 720650711733633032) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 1729453183732744256) (lf 122058407919676) (lf 1729453183732744256) (lf 1729453183732744256))) (node (node (lf 1859747) (lf 1035945575126450262) (lf 1859747) (lf 1859747)) (node (lf 96716463925156082222497824) (lf 123159531028564) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 13355992209000642732130) (lf 6936696424625011425292) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3375401) (lf 1062958370958917700) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7379454317793297612932) (lf 3457381) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12819226767) (lf 136354475409528) (lf 12819226767) (lf 12819226767)) (node (lf 6375989263) (lf 1112518859862933518) (lf 6375989263) (lf 6375989263)) (node (lf 2056419) (lf 7305757407988951777294) (lf 2056419) (lf 2056419))) (node (node (lf 2080563219) (lf 16107307075) (lf 2080563219) (lf 2080563219)) (node (lf 1466535) (lf 131956428996636) (lf 1466535) (lf 1466535)) (node (lf 191323345420316) (lf 1112518863621029958) (lf 191323345420316) (lf 191323345420316)) (node (lf 9372081034554964132026) (lf 103364830920736) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 86441664369572614550798358) (lf 1035935128356700206) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139100906021021) (lf 8412670155297269645356) (lf 139100906021021) (lf 139100906021021)) (node (lf 108203214782563847118798886) (lf 792708306576998408) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141303956250849) (lf 130855172161606) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 1384489) (lf 1035953271707844708) (lf 1384489) (lf 1384489)) (node (lf 141300197695665) (lf 131956697989220) (lf 141300197695665) (lf 141300197695665)) (node (lf 1639370194860933164) (lf 792710504794947596) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3391797) (lf 999907975236288582) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3359031) (lf 8781650087062056714310) (lf 548869)) (node (lf 57727649128457) (lf 131956831969382) (lf 57727649128457) (lf 57727649128457)) (node (lf 9445602264933595545760) (lf 139654084690046) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 139104396091597) (lf 8781442889593360089100) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 221195) (lf 3539303) (lf 221195) (lf 221195)) (node (lf 8781505959783715618958) (lf 1135032460087623780) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040845519) (lf 96760446189594) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 78070694838286) (lf 1728691) (lf 1728691))) (node (node (lf 10268893319) (lf 878287699444989976) (lf 10268893319) (lf 10268893319)) (node (lf 2023591) (lf 1117024659453181980) (lf 2023591) (lf 2023591)) (node (lf 12913288357382577635406) (lf 129754385449040) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 70926889492541) (lf 127554087092256) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 122606352326799) (lf 109964250480692) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472877) (lf 9150611975841031946284) (lf 139101174472877) (lf 139101174472877)) (node (lf 128108608413863) (lf 8191201120230085984264) (lf 128108608413863) (lf 128108608413863)) (node (lf 9482770506747171700928) (lf 15972810832) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 11745468579) (lf 864776900026302492) (lf 11745468579) (lf 11745468579)) (node (lf 11953940565910645915652) (lf 1112466082901360648) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13503516619794991923246) (lf 999876089399083020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 9961593105863866925062) (lf 3359091) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849705) (lf 9298023787849274884120) (lf 132503030849705) (lf 132503030849705)) (node (lf 1744981) (lf 974916) (lf 1744981) (lf 1744981)) (node (lf 16712114357) (lf 8707908115977032499214) (lf 16712114357) (lf 16712114357))) (node (node (lf 88520954929289) (lf 123158389817372) (lf 88520954929289) (lf 88520954929289)) (node (lf 12416622745) (lf 1026943870946803742) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 8190984947447971807240) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1139548161054703804) (lf 1062937480237973536) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1297071879269629980) (lf 109964250579008) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 8523358271) (lf 1135039059573309492) (lf 8523358271) (lf 8523358271)) (node (lf 128108608659657) (lf 8781650052977196253192) (lf 128108608659657) (lf 128108608659657)) (node (lf 3326217) (lf 1062946276330995760) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4764917767) (lf 3195211) (lf 4764917767) (lf 4764917767)) (node (lf 12684992653) (lf 1116985076229275688) (lf 12684992653) (lf 12684992653)) (node (lf 745551) (lf 16577036300) (lf 745551) (lf 745551)) (node (lf 9372022478413690945710) (lf 1044913185855062030) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 97316510998665) (lf 3539325) (lf 97316510998665) (lf 97316510998665)) (node (lf 8855234388183685070992) (lf 9150341751067296202780) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1108007568553951430) (lf 15972810803) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 15838576666) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477275) (lf 878300894658461736) (lf 33537319477275) (lf 33537319477275)) (node (lf 1548349) (lf 9297996775047603634216) (lf 1548349) (lf 1548349)) (node (lf 15504023779) (lf 9127018504) (lf 15504023779) (lf 15504023779)) (node (lf 9445881521099733975230) (lf 11811717168) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 123705863905425) (lf 136352865214584) (lf 123705863905425) (lf 123705863905425)) (node (lf 17114325151) (lf 131954818678848) (lf 17114325151) (lf 17114325151)) (node (lf 9150666052579048063176) (lf 792710503452590092) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3277083) (lf 8781541995173441486908) (lf 3277083) (lf 3277083)))) (node (node (node (lf 84122371432583) (lf 3342685) (lf 84122371432583) (lf 84122371432583)) (node (lf 11142328850567662002214) (lf 15034024080) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15906480269) (lf 846775145766289422) (lf 15906480269) (lf 15906480269)) (node (lf 958563) (lf 9530114062) (lf 958563) (lf 958563))) (node (node (lf 14295670937) (lf 107214464483380) (lf 14295670937) (lf 14295670937)) (node (lf 1387172460931489842) (lf 9371783744745506291740) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 8255135771) (lf 12013142084) (lf 8255135771) (lf 8255135771)) (node (lf 8523833435) (lf 130849266237466) (lf 8523833435) (lf 8523833435))) (node (node (lf 34636831121435) (lf 123158389948460) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810909) (lf 1117024660258488360) (lf 68723570810909) (lf 68723570810909)) (node (lf 1099008067021611234) (lf 96766150443016) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 141304358969585) (lf 13288128580) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6912598055) (lf 1144031966183538774) (lf 6912598055) (lf 6912598055)) (node (lf 106115691421857) (lf 131956697792612) (lf 106115691421857) (lf 106115691421857)) (node (lf 16040943843) (lf 8781370831999322030092) (lf 16040943843) (lf 16040943843)) (node (lf 3440941) (lf 129749620490308) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 548883) (lf 3506487) (lf 1062971565098647632) (lf 548883)) (node (lf 97318121824393) (lf 136355549569144) (lf 97318121824393) (lf 97318121824393)) (node (lf 1597507) (lf 1080990369707769956) (lf 1597507) (lf 1597507)) (node (lf 9298240007368016167116) (lf 8560136003903971360780) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1206988891270258698) (lf 3441003) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 35737416622121) (lf 138554572406908) (lf 35737416622121) (lf 35737416622121)) (node (lf 22549241934) (lf 12013797408) (lf 22549241934) (lf 22549241934)) (node (lf 8121131109) (lf 1071934784022282254) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671546503) (lf 109964250251288) (lf 10671546503) (lf 10671546503)) (node (lf 4362543157) (lf 6862945487022662680606) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 1153043562411065438) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672658419772) (lf 792721499911225376) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 855771900802154638) (lf 131954483036212) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905971869) (lf 8412553062806469427246) (lf 139100905971869) (lf 139100905971869)) (node (lf 9076843046387410583718) (lf 1062924286098440200) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 9482761497348356702400) (lf 130856782774366) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 4630618117) (lf 3178821) (lf 4630618117) (lf 4630618117)) (node (lf 128655344124076) (lf 131951865495580) (lf 128655344124076) (lf 128655344124076)) (node (lf 12027736546106338197510) (lf 135798813392904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140203907735787) (lf 1152998479011381260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 783713206245908614) (lf 3539315) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 106114751766697) (lf 1135030261601239064) (lf 106114751766697) (lf 106114751766697)) (node (lf 958549) (lf 655411) (lf 958549) (lf 958549)) (node (lf 16443547861) (lf 9445804900524521013262) (lf 16443547861) (lf 16443547861))) (node (node (lf 101715631349897) (lf 1135014318951071772) (lf 101715631349897) (lf 101715631349897)) (node (lf 16711688377) (lf 1080989265498505246) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 639585915622244360) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 70927023726687) (lf 8707755003485306273824) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954589) (lf 1026927930309902400) (lf 123705863954589) (lf 123705863954589)) (node (lf 4228243487) (lf 1080980471284400186) (lf 4228243487) (lf 4228243487)) (node (lf 132506789404841) (lf 78074720927756) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260685) (lf 1062946276331094064) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11208302727) (lf 3178833) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 123157383086132) (lf 130304812916909) (lf 130304812916909)) (node (lf 12175328519692063621130) (lf 76973800456204) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363561) (lf 87970459942926) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 792713258540826760) (lf 3441023) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 434227) (lf 9150359765465805717532) (lf 434227) (lf 434227)) (node (lf 8120885333) (lf 17181335680) (lf 8120885333) (lf 8120885333)) (node (lf 141303956283625) (lf 891809487940616218) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 4093878299) (lf 954870334661230632) (lf 4093878299) (lf 4093878299)) (node (lf 68723839311931) (lf 1026930677478359080) (lf 68723839311931) (lf 68723839311931)) (node (lf 8634112179769926238370) (lf 74772159610888) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 70927023841401) (lf 127555160834096) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 8264866511433774596240) (lf 1026937276360065108) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738222010417) (lf 1135030264285593664) (lf 35738222010417) (lf 35738222010417)) (node (lf 9150666052578913616040) (lf 76971182866444) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3490079) (lf 1062952873400860732) (lf 3490079) (lf 3490079)))) (node (node (node (lf 92919001391241) (lf 3277151) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702671) (lf 123159530569812) (lf 11879702671) (lf 11879702671)) (node (lf 6376005711) (lf 135799216046094) (lf 6376005711) (lf 6376005711)) (node (lf 2007267) (lf 130851414065166) (lf 2007267) (lf 2007267))) (node (node (lf 954862087519273106) (lf 13423370384) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 93696104730989123072213014) (lf 1026930676673052700) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6107602973) (lf 127555362160708) (lf 6107602973) (lf 6107602973)) (node (lf 16980599019) (lf 122052099571738) (lf 16980599019) (lf 16980599019))) (node (node (lf 52231030448159) (lf 1135014320024813612) (lf 52231030448159) (lf 52231030448159)) (node (lf 106115557187757) (lf 9150422824656682041388) (lf 106115557187757) (lf 106115557187757)) (node (lf 134156258181349) (lf 9127460872) (lf 134156258181349) (lf 134156258181349)) (node (lf 141304358904001) (lf 15838576708) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 15503532199) (lf 16107962435) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 136355549610104) (lf 141300197744801) (lf 141300197744801)) (node (lf 2056427) (lf 108861046964236) (lf 2056427) (lf 2056427)) (node (lf 3457327) (lf 1062971565098647620) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1335429) (lf 3440955) (lf 1071984262045827152) (lf 1335429)) (node (lf 128105521225897) (lf 1144050657881211000) (lf 128105521225897) (lf 128105521225897)) (node (lf 811075) (lf 1117024664285020260) (lf 811075) (lf 811075)) (node (lf 9298226494919463764140) (lf 1044912086343778316) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 774704907479523460) (lf 3244397) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1369129474381430824) (lf 1008893188150378520) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 2752593) (lf 98417028661280) (lf 2752593) (lf 2752593)) (node (lf 8389566549) (lf 8707754993589701623822) (lf 8389566549) (lf 8389566549))) (node (node (lf 2214797335) (lf 1116999920173121560) (lf 2214797335) (lf 2214797335)) (node (lf 4362543145) (lf 1008901984646184990) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 1153052358504087662) (lf 140202833862863) (lf 140202833862863)) (node (lf 141304224719085) (lf 846764695439769632) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 999903581552427150) (lf 109964250529850) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 9298023808194401697948) (lf 1035951071275302958) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 57731273498665) (lf 8707754990291166740488) (lf 57731273498665) (lf 57731273498665)) (node (lf 3318163) (lf 130857722298476) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1105927) (lf 3293509) (lf 1105927) (lf 1105927)) (node (lf 33538393350157) (lf 123155906691102) (lf 33538393350157) (lf 33538393350157)) (node (lf 8486466154191170060422) (lf 1071955126732570632) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735759) (lf 9445804899425009385484) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927837191354310790) (lf 3424633) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 132504104607917) (lf 900806797361922076) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376054867) (lf 14898937907) (lf 6376054867) (lf 6376054867)) (node (lf 991351) (lf 1044923081459761178) (lf 991351) (lf 991351))) (node (node (lf 50029859676187) (lf 109964250300446) (lf 50029859676187) (lf 50029859676187)) (node (lf 9150449853405299277976) (lf 8486276985408123666472) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101313184) (lf 6936615357632695353352) (lf 15101313184) (lf 15101313184)) (node (lf 141304358985967) (lf 1044923081460154400) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 123705863954577) (lf 1135014321366990912) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953575599) (lf 1135030263882940474) (lf 12953575599) (lf 12953575599)) (node (lf 132506789388457) (lf 639588118269378572) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211535) (lf 1044938474622844988) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355835527) (lf 3293521) (lf 13355835527) (lf 13355835527)) (node (lf 1433647) (lf 963875883037933632) (lf 1433647) (lf 1433647)) (node (lf 1925325) (lf 1071955127001006092) (lf 1925325) (lf 1925325)) (node (lf 132507057856689) (lf 720654011073822734) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1204243) (lf 15033982987) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 9150395794262824747036) (lf 1482931) (lf 1482931)) (node (lf 189124053745748) (lf 103366106054716) (lf 189124053745748) (lf 189124053745748)) (node (lf 1153058410315284664) (lf 891816085010481178) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 4093878285) (lf 1035935127954047016) (lf 4093878285) (lf 4093878285)) (node (lf 68723570860077) (lf 1080980470076440616) (lf 68723570860077) (lf 68723570860077)) (node (lf 64328745918533) (lf 1152996279987683336) (lf 64328745918533) (lf 64328745918533)) (node (lf 1729453183866994808) (lf 12617023548) (lf 1729453183866994808) (lf 1729453183866994808))) (node (node (lf 1335331) (lf 1135023667417153620) (lf 1335331) (lf 1335331)) (node (lf 70922862567457) (lf 1135039060378615872) (lf 70922862567457) (lf 70922862567457)) (node (lf 8255283307) (lf 1071933684510310412) (lf 8255283307) (lf 8255283307)) (node (lf 3293473) (lf 108857020432452) (lf 3293473) (lf 3293473)))) (node (node (node (lf 6198790635083801870468) (lf 3375461) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403519221903) (lf 125359359131748) (lf 131403519221903) (lf 131403519221903)) (node (lf 7449731143) (lf 1062927584633184270) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 8707655914397899292686) (lf 2023651) (lf 2023651))) (node (node (lf 1237015) (lf 125357412974692) (lf 1237015) (lf 1237015)) (node (lf 1515671) (lf 1144024266984898588) (lf 1515671) (lf 1515671)) (node (lf 191321063718940) (lf 135805658841156) (lf 191321063718940) (lf 191321063718940)) (node (lf 17114816731) (lf 1071978764487606298) (lf 17114816731) (lf 17114816731))) (node (node (lf 52228882915343) (lf 109964250431534) (lf 52228882915343) (lf 52228882915343)) (node (lf 103916399665309) (lf 131954818514988) (lf 103916399665309) (lf 103916399665309)) (node (lf 57731273252903) (lf 130851011411976) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304224686305) (lf 122059079008326) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503581351) (lf 138553498501187) (lf 15503581351) (lf 15503581351)) (node (lf 141300197728433) (lf 1117024663211278420) (lf 141300197728433) (lf 141300197728433)) (node (lf 68726792478765) (lf 129751768203276) (lf 68726792478765) (lf 68726792478765)) (node (lf 3309873) (lf 1071986461069115460) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1597575) (lf 3277117) (lf 1597575) (lf 1597575)) (node (lf 1044936280432255142) (lf 756690508969213980) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 55531042021381) (lf 1144050660901109880) (lf 55531042021381) (lf 55531042021381)) (node (lf 61030076833839) (lf 891789697402585100) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918828892453707908) (lf 3162479) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318524526737) (lf 9297969744653746339864) (lf 97318524526737) (lf 97318524526737)) (node (lf 14430150867) (lf 16577331248) (lf 14430150867) (lf 14430150867)) (node (lf 7852433461) (lf 1044913185855504398) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 878300893853155356) (lf 3825410057) (lf 3825410057)) (node (lf 8120639529) (lf 9150422816960100646942) (lf 8120639529) (lf 8120639529)) (node (lf 140202699612319) (lf 76974940848136) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609606975724) (lf 891800691847757856) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 35736342749209) (lf 131954483085370) (lf 35736342749209) (lf 35736342749209)) (node (lf 1564735) (lf 1026930678283665460) (lf 1564735) (lf 1564735)) (node (lf 1621361843598311464) (lf 1044909887320621064) (lf 1621361843598311464) (lf 1621361843598311464)) (node (lf 3383707) (lf 891809487940780080) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 4764803079) (lf 4764803079)) (node (lf 1351139265865973805) (lf 109962438246440) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 13490503816) (lf 1112477078286237708) (lf 13490503816) (lf 13490503816)) (node (lf 9372026984762366017710) (lf 78069889187854) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88520417992841) (lf 3187075) (lf 88520417992841) (lf 88520417992841)) (node (lf 132503030800529) (lf 7084306414808068325404) (lf 132503030800529) (lf 132503030800529)) (node (lf 52232641372183) (lf 16577790056) (lf 52232641372183) (lf 52232641372183)) (node (lf 2040055) (lf 13288128538) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957988797898440714) (lf 1116999920575774750) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11585104751532957909018) (lf 7084360464600666636328) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 8707502788712033533960) (lf 6913040483) (lf 6913040483)) (node (lf 140204578824415) (lf 8707908125872637149216) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 106113677893777) (lf 15034024131) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819325087) (lf 1135039059975962682) (lf 12819325087) (lf 12819325087)) (node (lf 136905372803273) (lf 8781289767206029213708) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326223) (lf 891816085681651772) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1188963496369373188) (lf 3195229) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026184060943) (lf 131954281414720) (lf 61026184060943) (lf 61026184060943)) (node (lf 1794243) (lf 9529876494) (lf 1794243) (lf 1794243)) (node (lf 1085498367919587504) (lf 96766553096206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12147957907) (lf 107212988088350) (lf 12147957907) (lf 12147957907)) (node (lf 1482805) (lf 8412553052910864777244) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 1112516663926652988) (lf 778331) (lf 778331)) (node (lf 8523849851) (lf 108856349327386) (lf 8523849851) (lf 8523849851))) (node (node (lf 12684861581) (lf 1135014319756378152) (lf 12684861581) (lf 12684861581)) (node (lf 68723839311925) (lf 1080989266169593896) (lf 68723839311925) (lf 68723839311925)) (node (lf 13134604255219359170628) (lf 720650712538939400) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 141304359002361) (lf 127555966140476) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 1368103) (lf 131955757334539) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 131955624050772) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16040960235) (lf 720652910756888588) (lf 16040960235) (lf 16040960235)) (node (lf 3408169) (lf 1071965570347876420) (lf 3408169) (lf 3408169)))) (node (node (node (lf 7379454317793767399558) (lf 3539301) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16040583343) (lf 138553498665084) (lf 16040583343) (lf 16040583343)) (node (lf 7449731087) (lf 417818) (lf 7449731087) (lf 7449731087)) (node (lf 2056403) (lf 846754800640425998) (lf 2056403) (lf 2056403))) (node (node (lf 2080563207) (lf 16107724944) (lf 2080563207) (lf 2080563207)) (node (lf 1466519) (lf 1135030261869674524) (lf 1466519) (lf 1466519)) (node (lf 1826911) (lf 1112519963132674118) (lf 1826911) (lf 1826911)) (node (lf 2072701) (lf 10737975328) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550765582) (lf 131954482987054) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115557138605) (lf 1008923975818592300) (lf 106115557138605) (lf 106115557138605)) (node (lf 108203214755541699262988326) (lf 8707655911099364409352) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141303956250817) (lf 140750776959046) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 26940786663433) (lf 131956697751652) (lf 26940786663433) (lf 26940786663433)) (node (lf 141300197695649) (lf 1135032465456332900) (lf 141300197695649) (lf 141300197695649)) (node (lf 1639378441399517228) (lf 7305703363693911605260) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3424565) (lf 1062958370958999622) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p34055 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xac04687ab11821e8c81a9140a2ef112c2249176a313061c882512b8e1a3ffa883ceed230a457c144846b08e6441c1e9815122561ec43d5887111821fdc3e9829504ae461c89c81632305461e3868e96a30b1c34710518387a6069a8c0c233003a02da8bfc32308053ff68be900108f63ff28bec47108de401a8bdc4ad09e944162999104a2f30ce41175177a06a40128bac44b0892389481a900ca2e7112c2248d23206a365a8b8c73b0c8545be20e8688a2db0084075516b865a100a8b4c32b0809456e45f87c322b604f28b3c12900f1459612b83c90529458e00e912ca2c3112c224900b206a388a776ceed1ee9457e11c82371c411ece41187b2a2bb129c076811500bd44ae225912aa2b70ce414085eb046600740595159888e13e23eac8a10fa9455e02580b921f5455645f87c3027a0a0419c91538bd60954117485f9182217a8a8c2950532095c10390090c9e453e2f58642a29b17ac119802508c9452e00e836aa293053c27c514780a6132a8a2c0bb22870a0405a4eed9eb23bb28a0c281016e190c01b864f00c2081c804513f913244f682e84f8a27717ac2325139816a02dc89bc04b01a9441e2258449220d3d667ac82391ef544d602580b9016144ce0aa84f8a263012c05f80b09ddb112477685ff225f2254460911aa23300ac88c436b86d60ce4896c5eb046544ae0a8808e9ddb3f14895814f1dd944ae22384f910c6228442a8496a253023c893c7b3224b208c42c8496a2473f2439d8fc6a24300ac046511f892e0a6488ed0f910ad446e4288496a233112487e51178d8a1b04298511588aa1144889c6c50d82149a888c5551f2d1a1617e86850b19222e4458424a21f022c3d487ab117e23043e187a30276002c030510d8186442e13b80b2a21300ac03051079e5e40d46f0480581da0e0407847c791421f1a07ec13d027e03f4402817ea20b1cec29647138e261c6434450fda1fa023281ac70d047a055c2ff9035011d21962ff852b10c9440e1f783ff0615440622990ff85ba0b6c01350fda06a17fa835c02b040e41aa87dc281016543e643887f6a1ef119c04f50f5843604b403e489b83020614185452f83ca407a295c8711135116e297845b0a5543ce08684c8a12f1b041e090968e8f1b043a347b580be1ed445f87a0a1e30bdc1798196909b213422750ef882200bc247842321db20c442850eb805e43a604690e7891e43963d9882310b1438e1dd8404a1c30dfc07550778d7e41da86fc08d0f5a01843d2c8b10f491b6e35f832f0b7e1b6a855c6bf0db5232685588c8a1bb230444a504f8d7e413a84cd09905c5436e19a904ea1b3170486850d787761dbc205433d85a204d419e50d585a20cf2869c8cb1191434635f83330da9433e272817702754336181840aa197070c20450c9837e1022863d0bd011920c64608830a107420c21250c5a06e1ea2861c411217f00bc85f808aa0ef171483b50c1893e132a85fc423217b1ecc4118838a17720fc45887b8a17321a445f884e8fff22e43ff48139196204a85bc5af216935160a68d44a16b07bc2c750b38ac61a227f6c1771fd9425635f9094a1630b441d581350d6e0c8407c907aa15f0cac1dd82bd0809410610582ef20821f7283dc17d100b0bbc83d87cc8f3b1e7440242e3859e0b8a856c6c10dda1d0a855c8cb11651f8645287e0a153182439248b7917222da853c5b50cc942963f088a5117506563fe88b4832306441818194a1470ae433250a18f5623043e9509f8d5a1c8a415c79d105522164528884a13b1afc351909b05ea1b52453c6bf0d4e0ca436a479f8f3e229c334509b8a8e163a84cc8250ffb23143fe50978df21d1a403c79f100e0bba440c8cb1101425635086d4a1271a041855091829a353a3e0c11306151e6e3cd87c0a11f0b6436086f90d110bb616b82ec96831b8c19dc2d106752cfe44088cb0fb91ca637687448e4b1ca43368724957f2afc59f8351168142363628109093e1322845c6bf0d4641ca844c6bf211141be35587268adf1afc83745698d8607cc2a6858c881b15a4337856e881310341798408a1130ccc35286d8983f0bcc180822297ab2f5460e8751183d421e0ac9085806a02621fec3fd07da0c2a445c8370b3a1e5e3cb888aa107225c840c8b1106541fe1808404a0fb0cbc36d507b9172202a21ac419086941e635f907786661b6a83ac66d0cfe12ca3f7c8a50fdd089608481308443088417a8224a0e70ccc36c5071866a1b6a837c3350db141b635186d2a0d7023414990698f5623043fa5067816202cc03d807902220f0c1989030a0cb09c432050638822155401684248f2b02343d6879510661092830c5550bf9417e3d7905d9142218a82dc5df08c941661258612a0af04a4075505584be4132829c5e504961852046c0830119414601f8060a09f1a8436b504d810a029a825c26f01654126198821ea08f0cb42055045918a22a241dc8bf1075410e17787fb2083232c403503f808a029a81ec7a9207722fc3da5039824e0c2a81bc8bf0f8540d644d88710f61038606e80e1004d40ce2438644a0631b0c0f7830aa05f0f0437c8344a05b122c05b502b865a0714098463b8d8218ec60cc1f70b212d9e60c859716cd40a60f7858ca04f024c12a42e1861e0b3c1ad82e0a04b04242645023842e0844185502180b210e280fc53f0af9) (ReplayFast.packedGroup 6 0x1a163629024898f1b1426344c98d8a1322266c6c509990a0e24582828cf719ec342508b8b76422a8bac0c31143015c242904a90df2284437517390621e8a8b2c48308c945863648a8ca297030c0948875042a083c44d914b0399456e25d844f085a211c460883ca2ab09cc18548a390e2228a8a8c72f0c51442e245910aa297226c06183eb05460c2c02980aea24704a4891514787f644fa053c045010a104c3d187b7107a017c03080a5014e10b407d83af03c644a28a1c6f3046144fe026913e8b9715c42e5510f8106443a89fc04f0615448e89180eca25f174c3145129a212017c18e90408fdb1fb41335123803601da59fcb3f041544660188098a18700bc861510f8056430a3d3c8230f4d430e873808aa0d7095c1164081843201fe03f8013010141a62f582710459418622390458e1a13e2817c03f22113ff608e81aa9fa700fc2254fd185de19a482288088507015414180b29f9f0cb40754fcd864a03aa3cac02f0f293f2e7fe847508ee40422f3c5e70c793f2610d830a9d670c2c10d8fc890230bbc41688108f8b23043e24ddd8aa215c421f85ca9b933acc6ee81491b913ace0a9814d1d653f1611d8dea9f7f1e8c3d5c8c10f553ef611a90609db31c147de4e7f846638a616c902e90c7218c45088349c1b055c0a78dd09b871bdc3a34d858e1a17fa684c02b221d34168348294912b09f41854875809620ce0198076868b0b641df8344903f055440f4821850240b240fc157029e370a3fcc449088e41aa3fbc2d90689132e36284ca8faf0f4c14a444b823a017a07ec7d708ee11e423a846d08d63efc07e8e7f1f963f440c3844b0fee11b40a68ed888971f5c23680fd08d63efc23c8e7f08ea3f2c0c384771fa23f3c22587f7a28a3832225c46d08d611e473f84751f96061c8988d85007e11dc7e8844b047600ac88c808f0dfe1ec43d5887111821fdc3d187051fa614cc39d918900c2118c1038fcd225103f63eb80fd08da11e473340fd9f7e1f5c23a846d0ff203f40c3814f1ddd03f623587d708da3efc07e80bb08ee1fe48a1814f1de51fe67df80fd01761f5c23b847508da11ac2258449088e1fe40b181872022403c777912f0e1a17fc8ad88928ff33efc07e80bb0fae11dc236846b016a0a042248447203208e483540fd9f7e1f5c23a846d224603f40b181871dde44bc713814b0512112c223808f22aa1ea23fac5eb045d03f63eb846d01fa1f0e0ab814f1b9d0dae41187f881fb11ac7df91310fae11b422584490f861f5c236912f08ea03f4713900f0e1a446207ec7d71f7e03f42369123225e11ac22587f51a0e342c715808f0f6221c43fb8821052a095c05b801d00aa014c1b587092036440c86147f58fae03f42369123225e11ac224870d0bfe225444c88c111421fd440f829504ae452c05b40fd88d63efc89887d708da112c22480fd0f87349481a8da081fb1f5c23684750896112443a87d71f7e448c236912f08d60f2c1e783d50792066423c84750896111c86188331a0a3424715802b011e1ea43d58ef1117e23047e287c30f4603f40ff905090673efc3eb846d08d611242ff8897116220cc88c8e2f0a661cec8c484eb227e1c9c3508e290f1944fe3c58e298c9e38a48318e12a18711b422586ff0e1a38ac80d802b0a661cec047878b0f56193c46090150f46430a897c2391f09448e23684771f0d3f2609680769f7f1f5c7df8fc89f9b193c7e650c3840e41427e4c46d1eb522a645486689f7f1f5c7df8fc904721124223815520d71c3489f85fe9f931f5c2368f029f8b0ce47e0c2810bd6460243ace27206a403a3e7c8750f9d3efe2368f849e3300bc2aa87949ddb04740314cdb823a06923ebc7d71f8a3bb47df846f1f821c147e48cdb0a663c648a88fb51f8f111c7e1c4ad092e3d6627b8e7d90be214266dd06b0fae3efc238846f1f823f14776870522463f242398e7d1f8e3d6466d86ff08d63f0c05d8187231202c422d84e9228d3f0e2398e7d08de3f042388fc7051211ac861864f1f8644bc7da515182923b5a897c449225e4182883c89511822142861c78b0f0a0cbc201818d050a14b42318642a0d71f5c7e28eed0e0a3f247df846f1f823d642258e0b20d614cc861506b8fae3efc705847108de3f047e28eed0e0a448c7e484731cfa3f1c7ac86ff08d6441c0c391892262118c6c1802b011a1ec43d5887111821fdc3d191290c9e3f0c103906b00c2095c01b902ca2531e2c8b28642a20f382c22590c39e32054c8944065805e449c046406380ca00040315083895a13da806c4ad2185402e1818402a01341842aa9082a00b20c43e947d78fae3dd267dc01d04551f5e8838eed08d611cc238846f230e40143eb87090dfe02ec0c380b501620154029870d19fa33ec805900d22060a14299873b0f12074c19a830aa00b1c3480247d79dda11cc8c3870908e23d64883846b2012058c3868f2f201640341e981550e760a048c1911f0fae365c43887f722a1447e02580b9016540267768473230e1c242388f59220e11ac89a870d1e5e402c8068d9707a61cec88f90090c9e11ac8afc281229d447e103911ea24b447424b47d9a24a1f628a0c8592257208c3ec50c18d8a43022f3c5e90bce1a22883ceed08d6112c224915f230a44ac239847108de441c8c391610e1245d48bb81870e764624898846322e6)) (q (ReplayFast.packedGroup 6 0x49de0968874a4eb04442665269809649a27e4c2131f9149ce060826f240d49c623d880aa2ab02c48aa80b2912b09e444a526f89a20692936c0b724d7062c0c6830aa2ab0f0c8aa52698182412a933cfd324cb1e8c3d5918ca4c7035c09d5261903a19a292fc16909ca04ea92ec05300aa0c2a8c9c4772325496e0f28b3f0a5d47362718165239a04ea92cc4132481495e096913ea4231064908525582c60292929c47d02da0292928c04508f205940a2924f814a40f404545fd8ba617f2926c3270261492e0178555246348c4045501f8906407a922c4672489492605d9086a48f00d404f52458496027a2a7c1dd0a9d486635392188103032c0405243897648ca920c4ad119548fe23e8177015148f607586b301d948ee3798344a263061c2449130a47302fc2458283113644c291bc0bf246b012c87dc48b21f54436245910ca46711dc2ba842aa46342f4212522f8f6e1eac04645e18bc61784344519781d6465c076522d83ba15aa915c42f04ae48a62b88640a44f04a403b5225907e2182911c28104654886406886aa43f1b243ab521d88fa457a8b9c4ad22e5486e1228612a313177c24186492311483e23e920ea4330ca436b52118bbe459285dd211205d03d621790bb207d03be07a801501dd485e2f2824504594856061917d04ee0a0c0c281811136408c1fd82caa427220c43c855aa4233efc890520f82ee0292906c46700620314905c24b013548262459134a40f091410c8657058d211e4258846a377058c8dd5205817e012c0d681850302480e8068076a4031c5c34451ff807201828fec78f0f1a1bb43a551fb87821be43a550b38aca42ca8fcc5470b1947de2ad887d109147d6228845d0c2547ce12b8292a3e302c4029830aa3df177c3268612a3c7478c30a51ed8cae15aa8dac47f236947ae2ef86490c2545ce103806122e6108a8f1c65723c547a6271813ea07304bc81c51e7898a044a8f2c4df09ed478e2b58616a3c320e48efc7b3011547763d4808aa3b720ec21743bd877a1fda420c50910de21020e9c4010a660b24166826d201a049c0c181d2a3b320f43d5808aa3af1aac39151d5a10246928e9c5fd112e420421251b38c9e22b439d91b2a3a31bec1a251cfa07602928e6c7c70f7602928e5c0c90486471400b8096a393006c03c51c7818a421a8e2c24320d145162459144a387014401351c18e0a17fa8dfc32705d946f62288098a377095c05751b9a27e01da8dbc243012d46d601c9054a367118c31e51b1829a023a8d7c2710595074e20080cb03a546b64488882a35700bc21251a98196086416551a7805e46962568422a347138c09e51a18802194c16548d3903a234a8cfc4a701d946762ff844d09f1466e00b822ca3331cec3c5400fa06e138c007813aa32f1acc1765195a06e138c09f800f801e202a8c9c575085d46460fe8060a31f207419d506ba0d640fa8a3c3eb228d4636015808a906704a4419518b890646262c18640a30f09ac185518580720292091c12302560c2a8c0c483086545f60618277091602d28bbc03900bd457e01c904ca2531174116510f890a015c87d5105890a015c05b50f58b0a07ea879c08d0002413286dc045219f12ec21650bf84be40fa454c177115242de00580a4a16345b489650678ba6097c314501f8b0610d2806c20f042a0c2a7e5c04508593f16242805701613f062458fc09e3300ac894488b8822222a46ac04b20cd232e04190be918b11b488748c388da1242460c2391f8922fe041900c9173104478c48b1833642c2457c03321e922b624391049157122c8c448a9810e433a297c6bb0a5d229635d901e8aff1aec2bf457d8d7615f2211c4110845109e20884268843104421044258822109219fc2d1067d1b3635b86cc8e6b1ae439a47338d721cca0a0c087028104fe043813e827b021c09e442b882610aa217c413085d227e2ca8bee8277021c09d40a9810a02a2173c2cf05cd0b9616782e48147021405140ab810a02aa052c085014910b6209842c8117020c045408f8106023a048c083012120b64168fca90f7122c8af482d88da45f240ec82d10391f8e41687e2909722e442547db91721f6a411c8b910f51e6641187988f7f208c3df480d91822032008c8c10021076645281d890fb229443e4891918a22a2422c8c51089223e46288c290f3231443c4815918a20523f4c8cb0fd11f2646587c890e321c446a48899162222242dc8b110b520fe458883e901722fc4054791917e1e42446c8bf113d21a645f88688cd322bc334484b915619a2424c8ad0cd1177644885dc908f223c2ee4845911a1772227c84b089d203e424844e901b211c227480b908a113a177c80f05dd202640682ee8fb7202c177479390120bba0ecc7db03b100463c980108f331e6400847918f22004281fc479010a40fa85ac6bf21b51b6e3bf86daa15f1b0c85a509d8d8642da252c4a521e51ca636087288b4b169484e509b8d86426a83ec76f215d41c635f9070a0db1afc83650738d7e41f2814c6bf20e510e620c8438a043106481047438d821d0a3a5c6c10e951d1636087448db31afc36c46d58d7e1b52369c6bf0da51d2636087488daf1afc36b458f8d86163a60cc6c31831164636185908b171b0c2c542e18d3a0b82812c6c320511636361858c886f106421b4433883210ca2a7c41d0a9d) (ReplayFast.packedGroup 6 0x4f8608884c8a3bf050c8f2486789f2477c43353df829a22fa9eec14d1f8d4eee08e93baa7b702ec0c38fc490c321849ecd08108414f5e862813ca7ab0fc416253d38e3618429e8c6a706520bb29e7d0e511854f3645487a8a2d30aec8b453cb88ee10b29e4c021002e03c298bc7d5262d4f1e154822ca2cb10648b253c58a7e3f429e1c14526654f0602b848508654efe1968406a77b042426553bb80c61e944298496a77300e423993b7a5d6017a9dad291032a0b929d9c42f25a612429d8c16320594ebe15a8408a75b170c11053ab88f23f2a9d4c17723094e9e28c83c70e914e967318e6b0aaa39b295fc4cb257e13229d1c6b7064203e43ed444380ea170c22153978072473c030538ba72e4e2a414c7ef10514e86016805ea73f00bc046539d88e641323dac0390f6a41329cdcc61007230aa13fc27b04fe0c2a9ccc5551be94e5e11d938c915340dc81d847d11514e5624887c710a94e4e2aa8424a723192c9895231805e48c29c7c23d1e894e367a882371ec14e2e4608df6a713042c0135387844e009a051c03901454e161e183bf22594e0e23980a8a70300cc01a80cea6ff3f8c0bb8e86892b11bc24a537da1da12429bdd0ed08414a463499290a6f3166458250c7805e431c21153778d861b0431e537588e612429b9c03926294b3614a80fd21f24b329b8c55517cd4dbe2e9847110154db6386808f227a1eba9b5d0e71f054da642884971f0522ae4558f6ca6cb4d5c6fa450d82c612d4286531790aa124a455c8ab1f0547560b18528a0c347543d64fc3829a138c09d48ad8062031403c48aba23622ac7ca88ad20c211cc7358ec50892111c3d5885f21ba4cd46fa8467006a3e4438284f90bfe052411a8f070176025a455c8ad08e23e4c2378f8b08e639ac223845511563c1c9b28fc2a0c322b488d81430f56217c9998df508ce057c7c890611ebd22b698b88ad1f154d9e27184f8a62f123c26f8851109e1eac98b8df5266a3b1298bd29b1062217c2338f9122f613cc2118003262d4d960a48ec4a6c7137c237880c915b123c428885f115a3c1c762936189c6052484148ad891e213c81d88ad02c6061c73580a526bf000499c535da1ca4cca9adc045085d4d66087810500f14d5e0a68ec4a6ab00bc977535380f201ec0f59048a51700c494553518e5e142a9a7c33104454d3613783f505914d2e81c9202a693092c9a3c5e504614d1643184faa68704a401983eb07ea0fec8cb913f01b2480a9a0c46721094cfe015803922be0294884805f075e03e414581e31e314cf6096933b85d203aa901c0cb240522b67b68ec5115a21442478f82915b138c043841108aa1eac42f880d266a37d42338f910ba63e4c4568f950e0a45ea258c03f085905c6016841109c6021c428884f10a620c4406903b0f4a108c2ea85d7014a017c03084b1095622440b88175063a078c3c95339895a4cde24790ed08454cd60a69333805e022a998c07900f6041480651bd806246f488f532f9cfa124a945c46725154cb6245911ea65707942cb820ca6531d243a182f3264f19b436b46198b8a40a2308c61108ae1862992c1f70b1907c601390ff03e20c2a377c6ef0de211921d8c3b10e654c8e2ca88a4850b0a140c280b4a64310ec028901ea63f1e343c586a120511e562088794a63b1bb43b1871ea6370ed43fb4bed80ae121405947298ec20f1431c872897cb1ab437987f705e60bb2181c66d0ce2144c26483030e8d2d56319874896a32f945aa8b510b2a2d3a5f2cbed0b3616645f24bed97da165c5f45319891a42e42835317884210442f9880aa62b11cc24892df20994c4e2ef8614a6231bb43a3530f89be13e292dc7ad0f56420492d8424a61b19342458640a61711c4248530991864b7c81f50338e7640ca983c03f260b464c981d2d311854c060a992ffa5a2123a97ec80b112617fa92dc03f0f4620f402f8061085e0c7492d52fb8fc2200297bc20b25ee156a90ac65124294be62318612a5ef21e43ef52f5a5be123a979d0e725e300ac977c15301154bb63d28fd2a5d74b5424751cfa39e1e82227c44f20ba13d2974c489030e02c2973c851091d4b9620082cca5c7473c42752e182ca4b6e23992db091d4b7e3df8858a5bb032484352db909e40ec8c252d982ca029296bc84f09194b563d38858a0a3414421752d3907e214a968d0e501154b3e73e84fca59b215c24852cb80564b2646190e501194b1e271880ca58b061c8be50518b2e4142961d03b0fe54b062c3830aa57f120421a50098822402295ec02d23494aee2ef8642a5730a3c03152b78d620bb295ac5eb244548869108508a417119c90552b3805a4ac625692afa106218c21152a7817a4a9a956c1fd058d4a9e12192a6a5574554954c18b01614a9e137809b0166115c00e822c8a8f151c344528789d64a1a952c04508f20292951c83f101d4576016915d08454a862c48646a53f420c94ec85d10c240dc840813b000a108a94dc85f21054a663df9252a52f44d41e1911ea52b12240c69134a527097c05448d5890a014421a88d508654a0e0189282a0ab11fc82a5291862a1b32947c79d05c54a3637c83c10e89223e447870ea517031c944c25101354a1e2f78464a50b05948c25283818e4a06121809aa4ef012c0609155201a49da93fd19f119549f625d8508a4f7063489c52798616))) (q (q (ReplayFast.packedGroup 6 0x1b0c2b49388aa7b012c019953b887a01eaa7dc45129f554e623b84b0aa6f00fc828553588de54ce272880aaa63138c26f8eeea557122402580c1255554be2728169027954b62f2826f045d54aea5384f8aa530534758552782c61cac28555258aa253caa91c04b2a4302fc8b343bd84620ef4116551f88de4ce2876c42321da125aa8ec4630c2d546e9aa81530f5621447e3848eaa33214424a551788e25302a8ac489030e02d2a89c489016d5446228845d0c2d47c6336867d0ad5479e44d91f0821f09dc24585df23ce442c32182c7059202d408783c7065640c2a87c6c502220c2aa86c71b2621542e0a99230aa131bcc98d550788e24bcaa82c88d109d454623d9150a713012c806806d2711540e354856aaa03049443a54ff8e5e2a42a76c02f29da230a862d0c518fd527ea4f884ea9a31bfc3084621818202ca261c4490c41043608684c2a82302fca0851cd829247328cac0872329003e043800ea92342b4a4850f388e643ca9f5c47527d54a6623c9298a367121c8d95463805a112a81ac0832069065618a8194a71f14cca3150db88f2436a99ec23b271d4c36019933ca3cf09dc986405980b2479a0ecc2d303b1533e12494d0a907119ca6754038066500aa3cc3a728f15036064940ca6b711e49ad5471875a51c29fac59727e946f605c91bc97cb0de45f2428589160a12297c5970a5d17b61c194828a9f17b42a754fd82124302252c6c5094953ee22e8614a9f343b49ba54f788e653caa7ac05122cd53cea768490a9e3032c1fa82cca9df11fc8af54eda1da1092a75c3b7050d53a621290ed261542e626f85088c43137c31084952172142a261c1090986507aa73c6b10acd539613882c8a9c7048c07550c5829a4cd486294dea9c311cc99c54df85aa0b448f454dd88e64bfa3ccc4730822021416a82d3007200b4248879910b1536e01794c5811a1eaca6254d98ee642d2a6bc03f2741535623693e4a9a709041a0826d045553462f28341045d533e129809aa99b057c88c54cb897611d428451678066459aa64c3350dad531e24790e528b1222e2ba888aa98b21449ba54c38066448aa60c02f267152fe012822ca97b00c412180c7012d52ee322850aa97312b48f254b7905e20e481d87a7267d45ce0169172a96b0ebc0f180f91e3152ce06f8026a963408c16654af847622e28b7c41b22dd52b635691bea95700b499c54a9817a442aa53c447091d529650d84d314e9528e35286d2a55b095c95654a18bd61944832549f8826137c23a880aa93b190431f83c70bd2526e28c8746a93300fc867549789ee5256237932ea92717941165485846a08b2948c49f098d49c626f927091a7012c060910a844f137489d40e1844e0382322c3ad0dd20cec46987328c7f191422e863e832b52140ca9290a19f11d486754918e92425c1dd8398a91f1a74171481f903e3722a46c68f0b36522e18f86cca913204c5a054878d320b8a83cc5c120f1521634982e2a9070c8ca40c6ad05d951fe35086d2a8fb1ffc171547b878a1d22a3cc75128ef1b7c39a5203830606249015475a0760034052541d88fe5072a39d2df247d51c63748734a4cb00ac01c926500c10ca63538328a8df010402187da86530ca436c546d88f248aaa35c7650a5951a620c841b2779519e47a8026a1c70cbc3b590e2a6b30f0c03c807b26b204b40f5830aa8cb07dc14354638e7a062429648738f7e21ca198c331061551861c28408a58702a49618294a8bf4f3c047545da23a0a52a2dc3d50e121d62a2cc153011d515e140932ca8ab0a4c18b82949f733ee411b8e18a8a708dc0ab808ea8a340eca27c84f1185513603c85c300ed50562398039040e5052a25d1b520765126427930aa88f02343d588512615511602b8026a75311f49d45443848e027aa20c4610c8d50fe1e98ffca5ab00fc96a88c2948f1654523543d893e03c2a1dc5eb0c8d50e6140865ea7ff015c42b93ff11461134312541da83a4132a1bc05100f550d625a8438a86701148c941ad809646f40d680aea86309dc05e8beca85f115c118542d88e250ae3849429891a39f673e84f8a84f16d4206542588c2009a8cdc2432335473e8e7805ea84704540e85421849a466aa0fd23d096603b2a0ec7bd114618a2a0dc01d0ad210d2a0cc0510869505e239803909224b5696a8060a82b124496a9108a827230c96a902ea823012c10a820f113602baa07c15b03a950360ae824d012d502e005813aa813091c0ae8096a80f05548c1501f80ae407aa02c15b07f20e72a01c0d9024a03c282fd05f011d500624480b0a7ff121442b884f114621a4285850702c612d405b843904ae15c431553fd838206bc7e253fb816e06dc05953f987f20fd433153f788e211bc7f852f988aa4be2408c2d1075620429fac1e50aff14fc2bf5051805a21444278853106220ec3d2905108493f2e23c8fcaa7e704749dc53f18ba6176c8fb5393919e1cd2953d37d272548ae022903b107648ac826519b817a09bc8cd809b0026005c89480b2a33709bc228845723364a9a9f7c46704a602729f6c3d305314a6686d80452532210a9f5c03f0976210421653e989c6052409d504582aa137c82253e7805a108a8eac53f0aaa175c8d688a49f9720ec81d80451f96029425a91d4a7cb00fc21753e384760232933c15324cd218e211886309e9) (ReplayFast.packedGroup 6 0xbe436186c519c2100c1e98a5711d6297c5308a6514aa297432f85b50b86198430e857914b628f43a6880b0d1e523424e86e70f3e22ca432cc4701b9038624586c10d860a04a1d40dd81ba10440708fbd28ae42947818865223e3f1c13c843b1d6620b47c385d31eea3e0425d92209d674a5c01880b900964aa46588eb290cb3c0c01880b908a2122404d8235048e3d6c7c385d310ca3e02852d4570cbe10347c180b90aaa2a0a7e3ccb126b13ef606e8df09567001481b93e881c33e1406ecfbd156603740704a8989c64dba06ec0dd28ae54fc2088f0b149f557c7584a45897627822e2c4d313c1040e2aa8f0681bb037452780dd020602e424492a9223e3274ac441f186be0652081c0dd006202e40258079087a012c05c803100f201dc2e2944d193a040c7d581f11f9229149049558948b04445224a4f9f563d347a48eb9092a12ec42788692aad2916a528a8c83e34a5c2459558820702e4244929525523f2206ec0310172012c8dd8a891f8e125c06e8105020644d4057845108b24e1c04d40dd90b244ac08a85930172037494b8451223214dcac1814301c606ac5278a6681bb21648958115006202e40258a4508a2116488c94cd015e04b406e81f0948b045405c9135223e55ec12b807502c6164c018805d10a2215c42c883121f244aca66958d012e291429b9583046a29dc52085ad0b7e51542ab8a7914fa4cac85286cc949f293c2df83d307b6065453e54cd8286058c0d24fc79512562c8dd4a89a3762a242368ebf02923f1a544c04b017200c494a84892552561c88f82570922215c87c87d7025a22540189101299a3282522c5930aa2169c2dc85b5084229145448a8d03ca0c7c34886cd214a0832ac6c3db0351561e03b944d2b0e3f228ddc0b9087a46eaaacc4111e9a3d4c75c84950ba655627d5c46d08de3eaaac2c2dd05ae03c2ac0c00527d146eeabd8a6d0916197a070cf091ea23ef455995852b0203840fe80310172012c24b885710b243e4895958b022a01d4abd84512232026c0a18235034a46ec149558b806202e4025944d2b0714dc53d40e19566012c05c803100ee045424b88592256560c22884592232026c0a181a502c603840575583809602e40188077252e44d488f81052b0556260968894ab0b5604244957b01724aa494a8031009656147e485c32b0f23fc87f5585809602e401880770912447c95492952b0709e40968cc306155606a2b865f017255fe21e8a6caafb057c04b557b806202e4025935911de43fa559cab31bed55e6019812501b203b2ab9c04b1041532e27294caa70b00042164ab39bd2376cab9846d08222acc140927ba4f637e2559d57315664e146fc5555a6be433a9c2c46d082249eeaaf8dc4956755cc23684912aaa213c0258411091640b4559927b03b655e2559c04b205a058c2f5848b05ee22bc096957b1566008401193850c8e147c234913aa4f7058c62188692aee1134a65927b1be555ee42c912b10ae21c4457812d1566191c320872b0c9e37ec1ed8759034e1c1c0a1930d1bd555deabb80871b8955e610990f4aaef310c6e2953524d637caabac4bb2aad2ace427883b10a220c42b885b10b5a10bc2158001084613442678ab2a4f7062c93d55739f7a37ba3ebc2390fad55567de8df52aaa37bc23688c305024a9c4278df9000220ec8c955559bea37bc23688c3254e213c000883b085a10bc8c985711bf2122c2f586410c8e199439d84bb1be5044e09280d90225042e059845908ba12240138233015e042caaa518382d2559a7ded573090a447c89a81630096106401890ff0172235421d8fbd1e12058c24b88510f8a12b4876800527d23b1a7ded183006202e47a785552ade20dc41a90810a564174429848d088e55d42248fbcaaeb025c0a19082a307460c783855505023c2c238937d895a4df42105183881a02e424b8859225655d44559119299a050c8c18f5eaaeb1554a1c8a82aae737dc24284190096376c01990ff2ae64c8421d88af086610d425a85710b0e125c42b884f114621a46fc84710ba6189c12b9105022249ec6e295571be555ce6fa95718aaa125c42888312adf12b4210556d8ba6474a94fc4ad09c6052494f52c1887622bc9608434aad714dc5f0556986720502ab3c14723055536242954c9b0b08e46c2556589c6559297ec5d325f955960a484f6aac70f6c0d35561802e44b2aafc08709c6123caaed36f109d556e247800f109d5566a99884eaaaf05a42728508a4433b04043816924412196822870d10c9488626f9220a4f70c2c44a927aaa67021ca995139912a44e29c2c28122724e140c95555877e064a9acc04b017200c489a9359223d554e1dc82c88c43012c31052a980a64aa2aa8c4e3029a13e2aa7c419088223baaa6c6c30d8a015c21c554b82ae053476e50bd812242f42115549818609d40c280aeaa8f138c26f8d509b3311c42368d98aa8b0fd42008f64aa870fec10b82ccaa8304a443a410f818609dca8a82850bbe122c3268643021e0b2434084010e8d486e2f2921aaa7f11c42368f30aa1f19ec0608bed04ea09cc7e284850832012c019950110ea43fc09692772a1e4e2636184388cf703045f682751f8a1214469804b043208549c4806d086a10cc33d811120614e2610a821901822fb413a82731f8a121420c88d3009643fc46a950f0872)) (q (ReplayFast.packedGroup 6 0x4540a181fd03a2028c16254b79cce34468d78401005e52dc23992a72b7235cc68886532b6956e6a6d94b69a2300bc23992a726ea1e644288857109e214c41888a320761e94212933f0bea565c68854b7a35e17c401793a5084a420442995af0be246bc9d2840d0ca611145f351afa96e56e4ae1865b043246bc7c3847f2b97174c0178083082212b421195c9905e571e40595c589c63b028d7c401019646baae1ce672b731004a5b80cb0cb6086416682352352095c01795b908e602343d4903b207e413401b80cb04e200bca238f7d2b8310ec8b355bf84e246a2adcd4b7019656ac73294f5887653d2a5bd4b72b7235baadec83b21b556e6adc95bb805e5382adcd4b71a6546b637391aca86f10eca1b50bd805e12b40ab90bca96f196c2c98401005e048cacf82352b6a32bc65995b71f0e11fc25694b7084556de13882c503fa3b040a6926482471044acf8235047a399c73081231cde49fe985884f151238ea091c15b18ca3184208906904e217ac010801703b608bc1a08e3b0246053493f541d8072174ca0e55b5846a00bcad9d37304ae0b140fe94168147058c12b80a284c303e41d782611e31496e017925aab63120c2c194a0ab5f4c2c7375229850248a2ad6c70509f1565e35c86bb0c49014e02995952b2d56ae01795a988da4ce2ad3d3211ea54b460a292d0ab2f565c7a5543d894a50f426455a58226500e2638671093e55e4a01815b05d9568e7c193211ee9565eacb8f8500a6568611d959f895a431a8f9c1fd23e5567603a8a28ab3722e487484711f25566623790eaab2f014cacac02f1f8d222e2aa802f1115564eac78794aa673e1ca998ec0ab230f6c0d5558f8aaa3e0a92fc14524bd5566354856c9da711c4769553588e243aaa90c1452495496e236925aa7e317649f852fd86460c2a8a2c5af0cbd2ac62aa94e889f70b6416d912c80a7014c5588ec080a7548401a80532a4202ec0438ab1082254d427d8fc5228a138c7a594091eb603f4386823925fa3e1a94ec4ad2ab113eea9a80532a4202ec558816309c650247ad814f0e1a12b494e84faab134af46b75559a68a4af2a9acab11f0954ce2e9847b2a6554865588df081b7036c25952358912061c05b4ed38ba6189a558ceb31561354623893389563014c55892352b123b4c6b380352b1248d47699535017654842be841128123542a90d535017612240c393db25d24aa400e94092ab2026c22a845704620ef4714867f099614c2769c411226254842be8ed31f6651265449448aa4300c489880bb281215f4a9055899aea00c489880bb28123e3423792e710be52e4abdcec7029e3d8291ad57b246a15f4ac4558d892a4b4c867558ba20e1232ac4c0bb050254546b85587a0723f2403b557ba46a35d2abbc40d150554d6238846f1b324f6c6d34d8788e2369a6a8cd871b4e354411c9534aab3104411a8d771a8e35a4a9ac08709c630faa93c6c50d82116a9acc23926b1548676184111f1e174c54488931b0a3d7219bc2e9066d533605d82812a2948d605d9234a94b121421a8fc50b0e06149ccc1811f9240e403f4ab19d662ac29bdc18724730a0488251498e1a4522558cab11a3d15f62568411092a2144418857d0846000c9b14ab180a610440259131017e37dc62195412a4204a46238ab1043648e46f98495109e37145448df89563311c6218053081a4e6421e8bed1f8a07ac44d833321f6197c6f98c171562125426a937aa87720c421053b190a612529d0d2370cbd4e1e0f5821ea443441c30040dd876e1012029c0dd00a648829acc70d0c014bb606c80269e7b0f5479e5295822a03ba910cf031d8235bc909c14909c64aca8ddc7830811467625d89bca27312ec26389bc987f1c3497e4b3f87761d22029c0dd187e014a08dc52f03ca046c59f4c3f9d6630fc6b35119a5d63f4a852c589087130fe7598c3e9f8f12b48764a57918611b4428884f10a620c441d87a514ae4f9a7dec44508693ace24b8d1590a233f641892bc99c3122c140887b2a4e02da64fc445169d089625280f301da0c9c1124c9b801249c2642c235052930fe61f8d589513021c5444c3f882235d424b885110be43745248d69187e35dc238955f1a8d30fe3e282810bd6091c116822f1a8e052419c801d2762468a613c5830871298611c870d14bb174c2ff4a4984721c340aa919c8afb1134418885f09b710842f984f480ab14fc909857c80a70374029954d184e30fc24e8c5480a737a46ed80dd1a3e00b452e8df92616214c3d28053090a3f4c6f740539bee037468f8a5d1bf24c2c42888530f4a20c49f384a7109e174c62180d50822136c00d8013006e014c02a93a1022a03c4524957722712926174832304aa23046f583d31491136e6fc930b10a2215c45188530f4a11c40168831084a2164895885b0ba602cc058825702c6189c2b88a611bde10e425a811d00c6563426d93f518475234532c885117529860168fd294bb037468f80d505022fb424e8dee94b74c2c428883127ce214c3d2884f107611c452bc4b109a2535a52ac0872a6923ae2228a6c90cb2244441852e893b00b4070c8c325da214a06ec0dd196a03744328c9f093a03844758471199923ae2088ccd2abe321224ec031017255342088cfd08da038468a930b109e127435ac2472af9127668a8c2319361b0435f86b5060a) (q (ReplayFast.packedGroup 6 0x186c0508199051217c4017840d243a10945b98b9510721ecc048826905660b2c5e28223064a0ccc1d1830d173e2fa41f1869306ba4262159c14307f509a614482b3056e2d3c1348bc48b8f048c4148651221a0074061827717da0a0c8be85f10bd2468410b95d10b8d17a6091882909161944a0e80c304ee5454142867b2b8a17a43a3863f0d86485468695991a1d20a681881230186437c4758bed2a2a20a480b8da32022418c417883b2ad920a609180c311d654545f6882d1b1243aa134c3a303c60c5c134882907c5437e09180c311d617c45f6867b20623e6c66484010cb60b2c10882170b8e02bc01b81fd1b1200bc86f8d768b8f10fc2e3503191d6362409180c317da545441695352b95171e0c28181113640c433586770d7e15b42e351fd85b20b6c1195029a3fa4c7c814866d0e95474e2e9921d23a5362633d8123018608d411e933f11d62fb46c48123018654545f6802f1efa3e3c7c98475254e3e1a99fc123018623ac5f695150cf608d411e8d890ba600bc0418411269a1554212933f24e220ba9a6cf5f1f0635cc7bc8f9507f255fc96a4d89aa8a0b24161865b03fa35e47c494131efd23ae13781228cf752dc33d9593024608d49cb867b047a3d6c1fa8235296e1d3409180c30be2197413782c88cf7019409194b726e21d342f88235047a23ac02e88d30cba19ea475c74d11d64e5c061865d269a3622475c74d018623ac9cb865caaff07f416153718246030ca5b874d0be2186c32e88eb005e511c33dc123018657549b8867b2afd4dc62f8840d1ae611149b848eb80ba23aaaefc72f0ba608d4017849310a2215c41888a310e210948a885f904ae1d641e482c2abbb3b4caedc8a32bb3215c985533f9eee3e046b8933f2baf07f4a0955d5846a030c13782c6a96f048c06195c3296e10fc3a68123018609bca8a853514cd571606182772a2a0a149bb95c50c85574616c912c87f70fd41fd81b1232d571690a86810e8d570e10c9540aadb368ca4c9000aabb030c1379514a96f45d4091541d846a4e5e886801d20d14cfe0618f5d07ea09bc161521d8aaa3e528e7c555115544862aa8f92a21311f44054f198e0a2972424c27104820b123dcc051086d153e1bc823089df16042a740a3807245dc884811503fa073405182c2826700e48e74123826613bc09147b58d8218fa398c4df09e913be01784ef2b1e109441c87b3243913be0178083082211cca62937510a2213c3d588310116109421185f509de202a313c017003a00840948077042a465a130c08303af55749854133a242567ca5b8261026504de09b93748267032cadd8132826f213c429903b0f4a4cfa099c23d046a164c144802f010610446b78caf19663e247ad803907ea189c02f8f870ca256c483482c51eea075c76081fd08f2029c00893970266499202fccb3195e00bc04184110ba611fc02f808b03c220c440684250846126c2ab8553026d07863d187b7267d04de01c8cb3195e203476081370272139c9cb801103b321240f081d88c4f00e46598caf051200bc12b82711f0e174c23f941d0f6a457c39881190f7a1ee445187a50c4e44240f28f18a96f570cab68261296e08f411a802f0432574c1fa94f10586194412b95c526ea573442881630f56022c0a195d0ab8b020c2088f891f0e12b438285d308fe571422755d3805e53847ad55d182520732ae7c2d705b20e4aae6c47326ea4b7c05455c9889a13d2ae1c02f2ada531413094b7043242f47ad83f5025200cc0ad81cd03aa01dc891801b009e013498680eb247a0b5c29a84b3031219e418555b984820b0aadac707151d41868308090a9cb0904a7255af82520202a72c65129c955b6a5b8219025200cc03b801b003a55b411e8c6118ca39840ad930d29a646e2ab6d4b7043200cc0948077003600cc0948261005e469485e88390f6602440a180ed01d648f425982d70cf24d0c0ea81cd0a6a062489f930d1cc152deacf91212b7635bc01c94b703fa44243d188312b1152de11e8f5b07ea32cc65782350b260a2401782cd0ca23e1c02f921da66a3b02890c02f1f8e399a7dfd1211f7e45da8d7c2570585344635f86c10f1909868d7802f0106104413086531a224874ac78f87084a174c23f95c8a43b00bc041841108e64dd49538851109e3e4c3d58831243a4dba688c2610ca646bc2f8802f274a109484088531cde4c2c73345a180a210f2278c5552ad9098613080cb235e100401784f11a2208d416682c903fa095ca5b958f1f06109413888371f0e14ac45187970ba611fc89785fb0b421cac37f86c70f0d52de0178083082211cc95382711f26174c9ba88510f5620c4406921d8116402627784229a23536cac944f184c2032c8d784010be200bc9d284252102214c27882350592399c13895ae89e300bc2f891af274a109441c87b3012213c40a68e4289e300bc2f891af274a109441c87b30122420442982612ada13c48048449091913c606584011d5209c4164824102ae3a02130d1af1a2252dcac782610ca600bc21288370a5620bc041841124623e1c2e9847f101613c42fd42619ade00bcac7842510721e9c3d9882f2076100401c912100c208d47c181fd2b6a0b142998257243a3e0202fc47f00721ea43d6903b0f4a0294826826100bd56d62aa802f084a20e43d3882f207600e402f924b00c2) (ReplayFast.packedGroup 6 0x17940778be50462008404644f1829a38ea0d1c14d1c9104e623f84e502ee4d42046c01701d9004623f802f0822020c11f8cc519823b1c6ba87e700720784411883108461a6c2ad85430bb2004409c880c807b05b4952403b807a17a401d8123005e068c04688d30f623d6c41b84f08f6300ec04688d3034600f43d8408d834600f42f4802f0fd202347ad883782a202443d690812b1e1092046c1a3007a00bc45c808d0f5621449ba8e6a905300cc03d925700fd1fa63f481a3807a17a401d802f047a3d6c0d188d31ebe2ac47b141a3847a00f42f4802f1ebe068c73047e9824617a485e8efc807b00f4acf47b388f2121c915403d807608642f48235047a00f446980c124d209bc7b1846b09120b1c7ad8f5d0cb6577c7b244f19e6e13c479d47b1805e566a3d1d2ab09120bdc17992768bd317a4acf467b87ee0b3232ec0c12a1e54f22f4c03b007a012c06088d3046a048c93488a104de11ac22e8489015e08b411780170682064c082807703fa086432e867b005e4a9c2f4467b9e02222c785465d81063e0c78383e31d890cce13683e5058509a62f59064807b09a42c98333024600f47814269824609a47358f070beb171c7c145ef8ca209c416344e7805e139a2e3d375079b43949aa4269805e048c01d84e70822020c0a9808b24621ea43d585f510a2171c1e693751f0e09a4ad145c7a616399c23f95c689cf3c0ca708e4e879b399c73788c304c34c84732405f85ae4bf201dc1230076017c1308d5f1b3e0cce0178555084a20e43d9935484c30ccc83188390f66017c97882608667017c01d8f8280bf00ec02f81231ab235cc199924a80bf017c03243a38ca60ba639d81a984e2453a02fc03b00be0ba401e823503520e8c834801d20590e8e01783a32a0e44820d4c2e9014200f411a828902c606a424585eb20d208bc01283392a1615548e78ec52276051426e93d7231906a601781a9074710949189081028a214c9858ec8835315548908a5b03510ba601e802f27e639aca908e3a834711cc953413786e203aa02fc03b04ae4dcc13785f1005e4e9413894e91cdd00f611e8235024600bc0818f07191e324c77e842524624a9ca748837028653b4224847308de3c2c2958f011c9e3c1413b90690bf644140ed86ff24d60fc4174839c807704dc6b784e7005e171c04687ad0f4a04dc02f826f007607f41088217205e17bc8828f748077017c09b84e70b8e09bc017808d0f5a1e9401d91051fa63dd201dc16309ce04dc6598caf005e171c04687af0faa1eb43d2859305120e8c7ad8151023a518c77681a3007600f418b83cd20810e8e02f81370b8e09bc65a8cb104820e8c7c4865d09161944a5085eb10f621242c2822f07e249ac84b465d805e02343d8852b1e323e1a2e3c4e7026e017c01785c703fa084410b826f0bde44147ba902f0f461eac0458621828a3b022f7ccb51962020c0b1926b1d823e040a284e51a11171e09b805f09ce08f47ad8235196232d413783a30b8e122c32894a10bd641a443d88490b0a08bc00e83f124da425a2e3c26f047a3d6c11a802f1f0e17a424485c7220a02dc7ba801d29a608b423185ef0e8a3b042988145096a022ca9c883b0f51171e01785c68bd300bc20885e91f010e8e32d83a28bd33b04a99814523b9171e0b18ec1023a05140d290a10115139e09b826087f756c479d435d84de4412130c1231e0504de09b835d04c2020c6b6846d1a8e0f8e0a290c286bb04dc1f195b1005e35dc238835d09210f8e09b82618246356209bc137005e02343d69081257907663b99218826f017c137805f03b204dca83849d1efa08d42f59069045e007475f8339205a05140b1918d0f521eac81b8851294e04f209bc2350b26048c1448f01007e04dc92d8f0b231a122ca509069028615c4010801729aa20f442188310f4e457209bc03f005e020c208826126162314a768851109e214c2ab855310621e9409b842287470fdc16241d983b20ace89392f0835300bc985885110ae214c42c883111461e948958425089600f408e8eed03520c5c10587dd11021fa42bf8ed3074609920ecc123005e1044ad88f0b04c24c2c42887ab106240248c641378936324464680611d6204e427381d90f21017e09b8d6f026e399c02f81230565017e2c98123051200bc781805f1f0e56c47ba8269a4a23b0209bc13704d2048c0178d5926ea0d7642887ab01160cce0a28d4684d334cc09bc26908e643ac1348593024600bc09b937508e6214442788530f5640ec3d2918d230a066c8bb413788e63234648813684d309a40918e4f093a3992134c1231c9e56c41348e6e856700bc7338fbf023a3c0a134d30b10a21eac8c681451c75048e1ae8123018609a402588eb015e0604310845d17da0accaa488d323fa0ccc20080c3009602bc310845d17da552446982c3048254ec00b8233068a19d433e83e30b1607ea1f1d1fd207210f403f435d86ba048c061826911d60acc469867b005e33448e98d17282255021aec123018609a402588eb015e0604310845d17da0accaa488d30be208d48fe83332baa0b0c200865c866707f48068ccd195a222c65f42b3824609a406195c284d3048c414910d003a45f4061827704d2100432982c904ee44b443d82410df20d12134c1230cf620a4a0e85c7018609dc5f68441221a004c00d828322fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1174137804b018202bc228846b16d600ec048821900da01d4085802103ba0ccc8758f85048a54b430b83bf05871bcc16143338ad61ac435793c885872f943fb837d01d502460608875007649a423580c111422dac21e927316f2012c13780af02c611748fe8489005e01ac082810b03b604b418583b90586090419980910f5221a48748ef11ffe532c8074b79a1d6342a5bad26904de44a25b5d52304de2daa33dc6590cf52dce092807896d7012c06080b3091214dc533488b8182012c059848908ba234c122952d23fa222c5b58b7523f619ac33b86bf16f615ac5bc862316e616546894b9f8a2a1322445c04b018202bc122952d29260efc00b93308fcb090411646758cea424a3d0c1531a8917d61c580f0847f1e8411f85f48b4315c4134433782ca42dc9f4433382ae054c78e423f80761e8411f83371e1108fe11f803b0b423d8211fc03b02b60fd411f8033019604a40e6816306663b1a11fc0110f4200ec6ba834700760a247c2888b0fca08fa445ccc5198200e401784730922505c4278853041240ec3d280a5111603e48bb4b958016433a558c69b09564fc2475c14d1151232e8a183bc83570f5c0d584d50eb922e69e880f0911700e48af80a503c60ebc40348498d421c8a421c2450c2920de10c8657049e53c2411c709261d1fa624a8d3c8fcf05a472140118022567a3a5c24f27a5172e2a885ca8c4f076c11945f5805e00eca628f84802300442d0c157117d139e38484fc87f7008400b80ea802300441f2c41102a6490219bc5c71f09078621d843281af00bc980401181ae004401d841103c20cdc78d8fd507ca050c92043e58252032c66e8cdf006608d41f282150c4e465c06c900d04da524a1f2c0cb05990cde11a803b2b7640546808d031e6e056c065812907ea07340ea82cd066e0b241368271201a55e40c1908920ea14d43a5871b0f0d0cde065815b02520fd40ea81cd0cb20a9ca67900d030614d2199c4e3029a104499a88cb0f52129c81b926301d90b36094803300fe168403b41e1aba6086411a803b03c20b3432b94f11e050b360198f391a0e342c0ad80cb02520fd41618077039a006c027804d07864c3418541e183c208d410c865729e2139a0f0c02f29ba050c10c823500760784784812907ea0734161816304ae57320f0c03b01963c2206bc0d703c21fa206bc011059a396474f8e810196056c09483f5039a058c63a8c7300763a9c0198235005e391c0a680d710a2138c19994f1059209b48069579094e4aba199c64d091a11c475440d7805e1f144188423094e03b406b8fc2859b00cc11a803b04320ccc7288c691d06319c06581290cae01dc8a382cc866708d401d83330196395c2fa83fa866708d410c80330666195ca7882cd058e317462d83e507e246e40929186866708d410c803318f2396c63e83332b5e04a41fa94f1237216fc19b43fb807600bc918808b0aa21ebc3d5905d10a20fec32b867887f7396c0ad83fa8beb050c10c8235005e0fec32b94f10fcd0fee10c80331cb6032c89184a721d900461fd80110bea0fec00887e9aa363a7a33cd4d12a550fee00886791eb600bc2a18235007600bc741865702a648c404585510f5e1eac308905d10a20fea33cc0890332033411a803b03c2171c7c286570cf2054c9aa92310f5e154482e86110dfe55446a746798cae08d4017841102a648c404588cb24ca15443d684a703fa18443d282cd22ee0e241c192948a87054ca6e43fb8dfe54aa0f0c03b1cda195c11a802f02a648c404585510f5e1eac308905d10a21bfc41141a38e221a22008c0111eb656ec25684111196028e0a68e3c802300447358f83005e4d5ca6e40118022150c0d180a303c2195c01784252102214c41c87a7105e40ec11a93751abe0fec8ff92ad22bd028e01784252102214c01d80a326ea3ce2051c02f084a20e43d3882f207608d401d815b07ea028ca7c8da0834700bc212908110a648c43f383f529ca068a2a1c089019a150c0f0c02f084a48c40f0865707ea20e43d3882f207608d433c87e903fa47fc84847e9858a212412b814d1a9e53bc7794679805e53da2f4c67909650786418803b1f0a11cc0f0454389e248c20d1c14d0a86392a008c2350aa2068c42180110bd2195c30886ff005e022c3d588510fd24dd478147e987ea20da2f4c03b005e53747c240118346210c00886570bd10fee23c847308fe0fec79645e9aa5217a43f4401180763c241fa803b051253940088f96908713c43d086571c9e056c51747e7829a38e23d0c03b1cd9068e2a88235007600bc3d0846b107a068c3f3808b0f5607866628cc103c235d23f3c2350aa220f401d814d1d8d068e11a8551107a00ec69f81a3231a1eb484087e6907b195c8fa41a38076068a3d0c7a1117d20de017808b0f56214441b93751add20de017808b0f5e41743d4903b24ca07f4162825722b2457a411d52b1ccd1f9e95e8d3e8f4317a411a8089019a0fd42a8803b0fce1e8432b87e98f6208d41fa87e908e656dc7c347e9a18a00bc2568423106207840a68c828f4300ec3d047e782b60fd4ae781a30cae18440a68e4b18b209c483487f5299e008400b81db17ca538a3d0cd751f0a3e5c23986512b6217ac4248f7b245607f43d0902e8f6305346a345e9805e12b4211908110a605349858ec08a8705349858e42811b) (ReplayFast.packedGroup 6 0x32cc06a4a2385b20b5c5268a5106a205845114c25846a28ea531c447255d28e651c8a3d849228ee16d82d9268d28e664a827505fa30f411b81570f7b449c0474681931e0d244cf42fd957e0bf461b8275051228e464b8cf319c611b43408c6b193230940228247014a335c3de90f90fae0b6c16c825704be44b467a4681992e00c414482fb05e2012c05c910121fe026c1238680947309d4144805318c209d417e8c371956011416d82d9262a095c12f912d19911a062018cd707a623b217ec2fd048e1a0217ec2fd0d0309d41448cdf19310bf613a8cf918560a2417d82f108060bf410e86810ce608d41258ca11472081c6478ca519760f4c0298a6318c24e6c52f8721262a193c12f8cc894730b6416b8a3914760d2451e4cf984ea0a240698cdf957e09d41448ccd80a6329264cc2fd05f60b6c16c822b046217ac1434c89840e4b52531c2d905ae2934528835314c52cce12f9314957f0b6c16c9348947b0b6416b8b33157e024c51e4b9b86be0d3c5cd427584ea315e6478c5718c1320601594c498af30a46404c39808a32aa614c473185230b261bc031199930c6052903b185b213c9ba4c29a07640dc19b4c2582ca32225f2c2db05b209149a34b9584ae44b213acc9d04ea2e548cd8c3c972b325c16d803b16ea32625bcc46d17291b6637f84f884eb2f9413a8c9d00da0bf417d82f105fe1b646128c4d24262de236cc6d900da0f946168cf302a64bc464487af09c61f5482e84f909ee1bfc2538c2d05e20bfc16c82d7026203bc7fe81610792093c1ca46d98c4201b433982f1185230b46758c4d19ea4bc40a982770f521ebc644883b20ba138caa895ad0dfe1c3467c8cd70ca60fdc39d863f0f0e15c436c94d50b06338a614c2db05b200ec62b4be5a336327213acc9d08de01b48cd8be5186209d461c92f3185109d620c82db05ba015c013802900da09d466f846f25e509d613a8c2497cb466c03682db05b22f9461b8be508de0b6c16c92f318ad30c62378c3125e6314a66ec2770916177c326864098af337462b4cdf85b60b7420c8057004e00d46214c37986e337613b912c999b0b6c16e8419238532ce20c80511965289e2338a2581724212511c2d905ae28945118349144d331612990f6996700cc87f4caf81da0c9c0794c5d8292556a62cca891a8d18863108c5918ba11c4985884f10a61e946418dcb09c6557c00480070895320e68a930a80130024006936e98b3541c036803b1ad518866398f750c423162060c155018118866f8802b0c42320a656d10502c6336a63cc11d25e2054c63c4c938f1e1e2c368873d061531e63d787d518f1320e04587af0faa047463ccc79034931f6358868898f3058c1ae4c73a33601b45f28d5917ca31e46399529118931e65f28dda98eb05344624c739e062f968cd8be498cf1c241eb875897cb2f940368d6b17ca31640488c6698d3439c0474c6797ca31760368d1e97cb466c62e8c6717ca37b2633cdf10056499a62ed19b093a0f946f8412d806a04b262dd3632a3114ae29595d898b301b46b74c3b8cb218425f4c6ff09f92f9623b8b95805644625c2d30b220e3c6232ec65d29312dce233928891a705a428548a189c60524ad647c78826137c95194988f470c7c10540c18e1a13f2036c0c100da32a21f1c8a11fbd09ce8a081a48183030403688d31ee10306060804b006643fc22c92688183466c06082730f46543c7bb80c104e6543c036847b07c637847098dcd02d2052424a8851109e1f14007952f0ba60ce4710845d848a54b21f1c0c104e6543c1f18f012a1e3afc13a800524be1f1c42a930a87c701b47b440c18f4600cca87804b01825524aa0914b201a085490295a4877f000486742738096030413780af24d2122422e806d04e60efc11782411ed601b423b8eff1d7a051c7ab4275a5a21252139c0c1009609cc0598489015e00cca879331032610f410c950084e700cca87804b018209cc13a83e30432403421e8b729113215424a486d8cb2486a435c00f10b920fe921865d907e4ec22cec00126090f3611e8f5680db466c036412d849a55f2036c8d300da37e40368df1025a197410a81fd2a1e01b41e68c47188637bc6fa92ab0aea15546f9859d092a222442943cd879a01b46fb412d80da37c4060821910ea04b41e6806d1bee311c62192ab0afa37ca0a3c4bb02d2555c272814710d621b43e2883f172a04ea5bdc48925512de661d8c3906152dd613792169117107422984610c2a540c30943cda4d2222c11a928b00da012c06088d308d6121424492730cba37e46f88df3079a125432c82a710ae213c05788a310d2058c5ba43cd8cba083c10a804b08b200cc87f80c1079a09d4aa980ae96eb37d46f78df31bf615d43978625089a142a445c0c111a609bc4509273242e15a421e888a96d711c42378e30966b383c0a38de48fef2e1459a8599170d19de0a9952880db01b406095412a1e19dc5b5467b84de56e233bc21908790f8ea809278879b11648fa94fb0d5215ac33b854b25da0c2a161d2b729021842085c24f0cf502461e688c280db2dac01d804b018249a4137846b08a2117424480af00da08d45ba822f0042005c0ee83bf0122086403a83330586042c0418f8507c63b1a161c26f046a08bc1df803b1e12042e1618616812308d411783bf00ee04140c9406da4d2)) (q (ReplayFast.packedGroup 6 0x4adc307417189be525a04ec7d9013a05c47a783a31cd6030c05e806d1f063c1c6fa8d7300561bbc975844a8ddf05c47a783a31cd61bbc7c8809d018602f478386211f2601b46b98df5007e3de47628145231a428465643a3874630b47c143a3813a05c47a783a31ae6032c78387d9207640dc75443a39f0605c47a7809d0fb2017424783a3109e032481d87d11e0d0e8e6b9803902e21f6465c8cbd1bea00ac9ab808b24ca1ea43d6903b0f4a457c05294b522ed05c676286ef1f2202741d18df51e5a3c1c7c187d9092203146b980bb1cd600e465c8cbd1e7241340b88f6c9ebf121c32386410e76199279ccf830fb24bd2796cf83074637d404e87d9091e214442787c520763cb405c8ea91cd53cb637782890332027479680d28fa34a1476243a38dde3e4411d8f830fb2439c1d146ef9f06449c37787d11bea00bc7b647d19e721bbc01488ab013e1f440ac8f068fa31bbc01488ab1e72027c0028001013a1f6476291cd1cd602f47a787d102be3d7a79cc2350746092c6fa4ea782861f4e01a92448ddf1f4c3778df48fa71f4c65f8f069d3f094c9234cbf806a30fe0ac92448fa7092c61f815f1ebe3e0c04e8ec50fa23d3c05e928b1cd64fcc6b947d18e1e3e0c04e87d907a61f4473580b91ae63ff43ec93168fa30594ab387d30fa232ee3e2903b066d1c3e0aa870f04a63d7a61fc8ab248d1c3e4558143248d0e8e9ab808e813b3b1479c8c3f000e001400083a31ae602746fa808309c61c3c0a6808f226239ac7c1849710a2213c3e28e9f23d11c3e7838c3f000a1f64000809d1bea473473581451f06125c42887c51f8647a40b181670e1d30fe04e8df51f06125c3f9d00910a11bbe6858ec4874702746fa802b0fb23b149b58d0a813b22ac04e815f2109027604e8f9311563d7c84380351e0e026c76286ef1cd605941d146ef91563b142718087006a026c11a8f5f013a3e4c3ec86ef00ae3de4209824b187e3e42377c489115600d404d90851d8a050c8438f071ebe02747c994010166058c12b82350fb2466c1258f4f1f220f4c2e9800f0fe60a521d1c2350fb2090c7a7825f07a64b0a04ec09d26ca050c4559084813b02747c14227806a2dca04ecfd51bea3a9c7a78487115632fc65d82271f22177c5b982510c9a00648f7809d26261bbc23286a90a8e057c39142279d4e3d3c243822707463e52113c5f11faa37d424388ab0e9a1c14113801911ba240c04d83910e49089e3ec88ab0e0a124c428885f044e13e27eacfd51f05404601590098f56342a7eacec51d4e3d3c3ec9127011e022c11a800504e21fd419c939523d13efe32682e9890e0ba2753cea71bea3db476293351e731eac9b44ea79d4e3c1c45590869e6f026c00b83bc9e3b14cc8cc454789d213ac23184870e76192c9c886130c7a1c5c2a34f1988323bce21e88ee9d4f3bcc7358f6d05121f647c18053091e21443d593551bea00d4a418ea69de71f647c1848f10a2213c3e2903b1d530cdc7624ea78fb222ac7af8a491d063e42524c48f10a2217c86e8a488fb31f6473584731f051f667548ea700ae1f647c184711f263bcc7838f1d1ae63c646fa94a91e5b014c7b64f1d98ae3db278cc2b31f0532b613b8cac9de73e0c2388f931d4e015c3ec8f9122624f6c8868d731bea3d3c776c02b224e4f8a3ecc7d91d4f3a9c7bc47d98fb23aa67548f8a8fb31f646fa8f831d8a4f747b647d99f0611ac45584711f26177c908910f017a02e47a78ef308e23e4c7768f071d8a052402b846b0c963e541ed8f190c6a02dc0b187d9034d3c6602b846b1f793bce91c80ad0a3e190a776cf8308da11bc2388f791f164dec7c94ea988de3e0a753c46d1f05231e2a085f30dc247da40ec14d23191c3e7c183391d4e053427188ab011e463411a8d7300da3d3c11b823b2aa213dc7c886ff0dc612bc2f28fc10c2a0cec331881d0e9a231c3874ea7a0ba21547e0930b1f253a7e19c8235207611cc826880b04ae17441174e83849600d404d4e818096544a2a6c1f30a9a163a72cc165254939460368010908311f425d88412755392ea0184cc9c8f1dfc2d986d49c730cbc35187810dad07c63aa81f09c430b8c97d820c9bcb0c4c1724de18b6641b2432c6bb0a7e21926c4cf47046e3d5a6a2d4fb0c8517a633585e88ce71a1c33984b2820f041408380b09a2f0a048c44d15807e11b4689d0510921343e05983c30161145e374833a8a23145c28884649a1b05640694d0b829a022a099c03902ca473400281329a0b1a9436b4d0384ea339a680d30329a933e61da86fc99eb09d46358123194933ce02b84850869338e01a815919bd31ae6358ca499bf19cc34382d705ba12cc0794cd788e6457a661c03320ad32ce243917098d731ac6618c2b005a2afc6218c2521d253142388c6118a63322655c467249132560ae93ee991f0b6c16e8419288931ae01982750ce61a1c09484b32b09315e036805289f72f9466142fd84ae13ea13ac27505120bf46668c5698a70b6c16c92b4987b214442787ab207643ca528c001298929362398a39a5ea439c87942fd947a0bf205ac48b205a44dc05a42fd99420bf4236827514720f4c16d85e505b208cc12b8c251447517424842fd944609d451c83d305b6179416c823304ae309417e8c5302a234140474a2384ea28e41e9828905f60bc420182fd1446) (q (ReplayFast.packedGroup 6 0xc9c95b83ec9053052471e45cf855e050c19382d705760bb4072866b012e291c81143ed87da4f442e443ed855e054453587f7058d0abe19382af056e0fb495b83eb02a20c9c17693d1025219ac0f6805f0b92161c21f43ed8486207a0a8c32702a20bb21aad10f1f6d05460a882bd05560adc1608b6706aa32e4115435582a2039415b82c101c6025c0f4835507da383c76d814d14510fb60a8866b0d4e1ac416082bd064e173409881c907d6017c47a8b3686ab054433586ad0d4e1ac407282b70582038c04b866d0ce20af45b38ac3148e017c40f83ed039206c420086510b9a161c3a28b37277a116c7068b1306aa266a1f6c1e9000505468df86b10d4e07a40a882bb0b9e000a0a8d1bf0d621a9c33581e905ae05441f580032046173a0a8c82901c603948df866b064e0b5c53983ed02a204c2539d3bf14e6090c9df8a4715f920a68df86b101ca038c353866b05ae20a42e782af204629ce04b8a47145120a607180e5236e07a40e480e3028a28a20a8d00d1051052e5408a730a0a28da0a2c145166a374a0a2c1451db6054475b41458296051478d4acd9dca3edc0a58e1695971c2476c8f6095932b2478d81491db52b260aa814f1d6d2b0e57a8ad906ae2b2a0c7c3b9031d2a2e034889e950b1b041dd805e94d70edc36181f700bd291e1f5881e913f072409847f780e240aa2f6cc17141d0a8e560859b15e507b6094844483d30c9c176866f0cd6038c2f693d1256e164c5b382d703d2017c1fe83bb03da08d415187f721e616323fbcb6105821fdc44f8bb9160230446098c1506aa290e3a78f64913f290c54247f795923d943fb8597148d1fde545859b16c61d3c5b242a3864e0bb433793d1256e164c15e82bb04460a8c03a8be7113e29aa0f6c3270b2607b415e82af044601d45bb42a3a04a163c24181a883db038c1dd832705da19bc07285ed27a24adc2c981ed0b1e163424181a9056e43ca0f6c3eb16c20b0415b80970fee2b0c6e48acf0b2a2b320f4c32701be03949e892b716ce0a8c0f48b3716c20adc1558cfb064e4adc9e88b670546076c0f64ac3961a16542cd8ac2961b2e24567835916dd2b26564835706d22af42cd8ae295932d1c1aa8ac90b362c325a3cbbd0b2e2d1a521c59914852cde0f98b36854700942309141054608ca8a0c025003e45040fd82ab16c145060fb913b88c243d60128232982f166c4ad4b67864e0bb4336931a96c32d845b38c16966f07e40f64ac395862cdc1b48b6297d72d4c2cb8bea8b1307ec87a85892a7544de21884ca9f733ee411c823b1c1107b607294b283d307b40f443c383d602b41e15129902a1faa828c8c325a64eaa447c159111d3f3603f80151f9a4142420c4df1081448e2f58f5ea2431c14aa850bd808a42f48c95119805e48bc929510f8022383a883c6d320da1a843074c3188e605946184331806202e404d428382da3e42083c48b00960a0c03c807b1a1e041c198510190262dfa879c2710fe907a60f48026a0b70d44a474a63895a298c99c41a38caa068a513c48b20b522d6967848e911f289c02945e1911e22d22b1c5e5045d068e0d185e10e2e159430841a38c2618542b2856303451bee37d83bc828f11d40a350eda1da3c9279fc51524e9040e08190ed1e7d2186256886109f91f1e23a87c68d071a0c33784b2981f041428c819296c3303c5af859516c1303e2cd8599181d43b678485551dfd3a7e0af8e9e9d07119c74150eb805e4f3c68550e5a8a24a9286fc02b23b24d6a862d1271039430e23794aa8a2f204c28b50bda5a64dd27eac03f1fa942de7e5846328d93a7e2338e9e991f166c0f84bd983c60a2c1054bd5864a52025c1c2d7064a0c2a5bfc3ab16811d9e3b38df496272dfc589850517052f3e6478bd5179e2f6280ac4672029428692992df0929426602b8bed246a0352656c2070005323e3958cac91571d4c45541ad817206b246acc8f11a9419e23f90669c8f0cbc7234de58d3e379228bc3ad0a2d1d2e32c874a822701340895093817e5502683cc6b1a0d029e23c80a6a12317c496650898aae4752684c0871a11421623d93fea0f71bd42324ab382ca12b42719083255e2acc42e4fd1862e3f42832c46d25ea42fa831c0c920c3056401a91b681eb011439d84870c8618f412b857101e9112e239844aa0af11f4042903b101600349295051802a465a142c48b01760a0c14291e6a083014496044f7a65e13da65dc8511976213a818c24b0c2d405e05e8052a02b092c2f2809b08ca005c8e88230a013081c9dd4fd588da4eda7cad1b519fb33f43db4f9387b63d927c8c47f25253e2e1d7907a9f0711cc953800126293de6382870d1ec9005600a91c89edb0b5c192889a9e9f04a40ad81cc9e7348640754f2d846e42f2783c5f308413b161c28ea986e208c2735c02f20c137d631c83c50e8935ce1888e20997b4cf49c64cb9803a005c03d47d18fa23dba656cbd5179e32b21e1c3c3050d2f3e3a98bce995b1d3c5eb4bcf8eaa3082455c74f179d1a1e17f868709911f66151832b01b91c3e3878df48fa308ec7a34427805e4784213470f8aaa37da377c2a7270d000e7c180031ed90276341867d09d9000e04e8f8b09be1f6445584112672123c2568003005e00b44288df51ae6217c4189363238e479427a84211e0e1c3c2f98f908897123c96990da8747) (ReplayFast.packedGroup 6 0xb6e2c980108297052c27d8c9c85b3174c23f884c829732c464e814b2336327428b82748297327413a812318861fdc64e82db05b2090c115825702951fde64e82db05b2220c12187f6910732745f287bd00da08fc62147bd9a061a463488ce318991a466738c9d01121a421f3c5711da50e4e0dc80b082e705cc11a8a3b072605cc11a8ccd19310e4e5f2839307ce32c21c9c1731a0e1ef4658827505b208d416b83f502b60e4a3fbd42f25051ef6621823d19411ba602b84851f791b9e2428057278216b421c452b8b2e000a0b9ccb104ea338c0b9852b0d2333d4626452b98d609d40b985178246310a281c74f13710dae304874f136d02a623885d311262234acb889d06d640ec12f906720aa02a414a9455074e0024281946f0dce4e4a1c0c4710ba6565c81d825f20ce4154054829528aa1b7c1d380090a0651bc9c941f38a7e220c43c855e82e732c464e817318d617c4330827503e60f9c1c0814302b61ef4624438183e60e0466442dd85ae0b74661438198d609d465083810dfe0e0e2958a5c87030b6416b83f9072d07ce0f98cc885fb09541de41f398d6174c2958d8482e705cc1c181f3186e0bf461c9315196107ce1c183e718e20e040f943e799c609d21c1cc5318c232c462182fd14990e062f88c6b196107ce62b8ce682e732c46298c6118560b6c16c8039172a4c520a5d39b262a3182052d31527724b5442781e3063a40ec10580a50fba03961d780f9100d037e1c1902b02e501ae5da81351655009e03583e70362009c1bf838106da039406f81f302950fa620e84610ad615b432a814487070e0c0b9c0e7004e05ca1c1c0e700d6009c038838107061fda193c6fd22dd009e0e480270a7907d68f6856c828b114c30a856c82630edc154840a80d30edc155840a804f145c3b887830e9a039c0fa806b06da0e0c1a38069004e22cc40990d3026213cc6108a6f177d04c65fd8baf0dd251c419e84ff028a2c8a034cc1d09e62fda013c5170f0601ac0738383064e009c03484f316ae227c5ef40698f062da444f8bf0804f01ac1c181c901ce1e0c34885170ee20fa43a683270262522c2cc806909e62f7c0138bf480d31dc43c1806b07d21d340e480e7070601a45fc46918d221a345fc45178ee21e0c03583e90e9a0e041b6834715c22c2c495851715a619143118b050d862cdc02f451780d60d1c1c0874d0f060c9c1c1836d03ea1dc45708b0716162c2428b88b30d1a29ac53f8ac5113e2bc253fd379291529ce1d4833a94df01ac1c183470dd20cf4a3884ff028a2cc2034c06b07060c9c348948b0b322fc460d8131004f01a4013489f80ea227a0fac06b01be039435f837f06da07d490c4a5387761d1a51bc3bb0ed6102a51ac5df1a891fde3fb8aec9463115422883b9077614c20fac3e903e928ae0a48dc4944300c404b4a1f8f061992342c0d518ae03420fac1f300bd05ce0b9806a83e707cc0ed81f50455052e542814b00bd05ce1c0838302e507ce0ed94250461009e03582eb01be03941b6838305ae1b0c02f81f3004e509437e916f166d009e22f80268297549c0a543ed806243da033c0d100ce02da0a5c6c502960fb464545cf8556485a1f6ca3714a604d4515439f88a6118430b433faa221c8ca8e852c82e7173c515406b864e52040354151887e29b2035c173064e01ac0a88301080607140e480e70b9d0cf61d5833c82e701ac0a88327060205cc20142a39246009a135c459288106ee02580ae82a30c9ca40826b00d605442048173839207140dd8a2a82a309ac0a883b901c629bc0b98ab700e228720b9c0e314de0fb41358173144201c45684173950a09ac0a880e3054629bc5b3839f07721d3453986852b3a0b44071874d064e0bb49e8868b1466287c51a8a310dc6078c35c831f291622cc40990d3100e0cfc0b994768d0b2a1413582d702a20c1488180e3054629bc5b3839f07721d34539806f00e2038c19382ed27a219c43458af714fe13fc28285370d0a2be253fd471119e22dc560948b15e529ce55a8ae515ce0c9c95b8adf05da4f443388ae314e651dc46788b7291a2af403a8ad894e713fc282868515b529be16b8151060a440c92642a3864e0b5c0a88305220604c42c9832701c609ac0358329256e087c1518071145a28c42cd8a1e948f07248dd42a385462bba47ac4670c1d09ae13581c911ea290e0a781551d6123d675d81491df909ae13580e7295a49342e780710fef2f742798be28cd7405c069445b88b63b540a48f1688b705540a78eb487df3d140ab814f1b8d09ae5b38a8502a20ee40e283ef01ce19ac22d921914a629f4540826b0a5a13ac84f8a7f06b2290a135c327090209ac9de472388a21154296466b828619ac7ae83fd26821c94529835914fd19ae0a586850ce219fc39185cf94de13cc53f43fd9c1a3d720a8c32702a10fb619383b702a3173c02f414583620ee40c9406b82a21fdc071806b028a28aa135c67105d901ae1f6832702a22a2c06f8b67113e01ac16b82ed0cd609ac1fe43ed839214f2135c26b03b6509411942af80b6120c85241ed9fea394471941e980da36ec7288e8a828b0fb4157814303d2051452381c5159105160f483ed02a207b40a243ed855e050c1f682c111ea291e072809691eb0c9c5b383ed0b9e0aac157881f07d6017c0ed822a8b9f19ac17643ed8b9e)))) (q (q (ReplayFast.packedGroup 6 0x148618994868a2304d429443fb81fe091c160876f03ee03fc068862f0c7202d20fbc1f707761dbc1608bf701fe0dbc1c28a950c72558485841f98d3a38820fbc3bb05821dbc54a80ff070a2fdc3a2867f03ed02560fc8095036a0eec160876f08160bdc54a80ff06de0fec0c9809501fe0dbc28c873f133607da1fdc7470a32148c55184d3176107e61dd82c10ede02540da840b065e03fc1b781f90e8e14645da41f981fe0eec160876f012a06d4205832f06de268417b81f70e7e064a0fbc6f50dee0b043b78b3f0a4a303204ac0ff070e0e141b7834705820eec3b78bf7012a07dc1fd8b9d163e2b8c5e082cf0626066c07c94870ff6200c3cd812100ba148433e86f70dea242c5c98511177618cc5aa8c1105ea07e433090d7246a094c067490b81fe1dbc16086390c5f092433045219bea1d145c986331776144635d890a87f707dc16083bb0ede03fc1b78bf7065e435c0e585110a421a2c33686a31bea1d1430d8b1b17320b0419790d7039603fc1b7834707f618bc4cc87fb110222940f38b8c93330c4c171462f8ede164c83943fb86260b3c35d8b8f05c6079c1fd45218ede0cbc36b4511865e1dbc1dd86d70cda1d143198bb283ef1dbc07f836f05820eec54a8095154a1b6c550409585820eec3b78a9501fe0dbc5fb81f71bea1d14319809503962a8c1a383210a4218ba04ac3bb0ede0b0454a81f70e8a18cc6fa874701fe0dbc1a38bf708160c3419585110c5e2fd404a84d3133118be5cc8693059e1adc17187fb0c5e2d145878b3b1217079c072462f8d260b8c3fd82cf0d6e18bc58e8b9103c60392317c69305c61fec16786b7163607940728b8c8a23242c55180958c5e144404a80b501a12a560e2904683ef03fc1b782c107761dbc5fb81f7062a0c8454d41f78ede07dc31bc1cb0a7907de07f836f058207dc290cbad06a301cc9d641f78dea1bdc33e86b701fe0dbc1a382c107761dbc5fb835117662e6458d8aa318220b3c34981df03ee0b8c5c683fb81ca1fea1a8c0ff06de2c6c37a86f70d6e03fc1c3836f068e0b041dd876f17ee2e645a1899b15462edc16781e5290e134c3fd8bb101ca2e3431c8b3f0cc21484305846481ff0b041dd876f17ee08d41e493af080a41f486481cb038a06d41868e2907f61bb455486bb01fe2c6c5cc8add16862a8c5db82cf03ca0d9ca438f450ff603947ad9125052903fe55483fb0dee0b041dd876f17ee41f486493af038a06d47148405061a072c87180ff06a218dc59f43518dda1b740cc84ff0e7e0d4233fc023003203aa1a8c6bb0cc2198c2f886050b260d445638abb16062b5c54a81e50a7e1a7459e887f0ab50d461a88b2b00d62ab4294c0f916010d461ac8351175103fe55482c107761dbc83e8bf7080a0bd41fd86f70dea1bb436e867f21924ebc0e281b51c520bdc0e58afb167e302c27f81990a521484244828715f22a4c54f8f45152e3d6c09a8b011dba38f407f8b32953f0d641a88a9e95f32ca457c4b3d81f2204257cc4d315f12ca659488b109a62c92594c1e503ce2cf2294c52908ca10642654afb8dee18de31c863717f64532554c2c107761dbc20282f507f619f437b86f518224ebc71481cb155218e431b8bfb13d61192554c2c107761dbc871907d21924ebc0e581c5036a101471482f507f619f437b86f518222ecc59f84ff0cc2182c4f5846509120a1c6008aa916522d645cb8bf915f530463198b550b2210642408c0d88ca302e305866087f70b043b783bb21924ebc0e28df50e8a38a431783bb0ede2fdc1fd823297f70254305915297f3078c4584bf786460dfc2024bf58a26294a5f2c5b50879199e31e81f70c8515862ef86490c7915762ae86670ac1292e5258be38aaa000a5efd47309292f4613887e4977b300c602875517952ee687393e2975f0fe478e400da076174c405800d20a92e566058c0d0eaa2f425c4c64d262517d62fa80ec96ef3aa404f4b6f88c200941da8b67876e08ca5b2c6c90eb52d8e38a861496af11044e2437786ee08c25a3c6ab09652cde388871722dd1c5638a871d22dd2cd622685fa9663137c591c70509e92c4e0ed827929252c3612585e509160a04a49822f003a009405b91d115b12c2e05d8c94960f14749f04b0583ce188c4524b01875643540be881b8f9e206a57bc1e3051e082a315c72f22a218ac22685710a0e12d43dc45418d2a1b842a0866895eb094487b4aef9eb62bbc05e80c70192398457a8d6895df2bbc8308efc95e711cca70848f00024b8a577cf5b15de35a40368e6118523aea577cf5b15e62bba57acefd15e74b8475d4aefa3363982573c2190bdf090c2f74ae58a16095c395864295c3014421d807c95bf0a0484c4adb9196185256cc5e508ce1192568c76b0e892b3e371833c9593081ca0b4ac3a102214c4614ac19e062af6aca8efe918f1a544634ab78496524a55ad30b00aa5352545c46d24f92a06233824b066129fe271814d0106104c24788510f56217c406808f0bee5542537c02f029a138c9574a6b8bbe14dc29e8a4d890e192c8b84a3b810a442244fc2cf074a410c446489d865e1b523c0c32f0f023412033c06701a9223634c835f05c5222635294c89107127c95f484d80621a4610c94368c3b11348bd444989761134224888910de141c30e849525a610aa28bc47308e236fa27dc14b0d21) (ReplayFast.packedGroup 6 0xa243de8422956b284c3a98a0e8847108c557c461004a091411844238cae114c20d86f32166486a1e8ca130ea228421bec14d1da9009e20c8f7f1f12009cad58f72857f009400c801f0046519a013c0271bf509362cc8900817b14f44d64027804e3e22037c37d0461009e013801900de3d541268b73251602f415f8f2b1b262abc74842bf80de3d5400c824d16e602f4945841907a23a6c6a1802d15860afa1e8c06f1eaa0934945841907a2366c01694f9057d0f46239806f1eaa0934945825100322dcc05e8ab515860afc0168d571976230a15fc06f1eaa0934945825100322dcc05e8ab5083217c42308453083a109421185510d3647bc3098657057e0b0474f858b08823d944d3894d13860f440f2853f0b2e4bda55ac419004e11842298f331aca393c0168039156a10942a891ef0c263d0c32b93051e812ad6013841915863cca557d2e11dd109360378f55155e031c1268461004a106456a8ad71fc2364c748803f15692b5e0378f55155e031c56a824d08c2009411682ad055239c46bc802d2b652b5603782431ea90d5e1ab834b069e25ba1abc96306ae26da54ec46115392abe0378aae849b114c00c801f08b202f4059809b053a08a412688ed11d23d941a7872512052ad61168257262901be0138f0d00de3dca14dc4d3135501be20c8f7f156a0a6c14486650cc2186c56b8f6508da1244427883b10ae43e4029846108a6009400c806f15aa2ddc1c582350126016c14a825704d615c42d6935b12460524726438b88a6006404d8385013101be55a829b05121994330861b15ae3d94229801900de026c04c88ef07220e2ca1385c30b7e240c47388f711c2323c480406f85360a24029802701a62b8c56e894d00de243c0cf90e51ce12b762368491109e40ec144805315b92b8e144829b00a6009c55a866508da1244427903b0b8614f44a98add851e40fc7384ad78512009c1a383d308122b564d390a70b8616b42df89af129626c44da8abb984614ba14dc019248a0a6c2368ab50922213c41d802705123a7c2048f6507a6269c476846108a6024c4b18abb136e185c1b285510b6a2614a7988a701c600044da890d09a610b255dc8ed0126118401288ca956b009c7868ab502be114c00c9442956b0a240138f6508120f4c4d941eda8da213a013c1ed1bf6009c0628d7905363dcc52b8f8883db10647bf8f890832009c55a80cb03da02847b980110b26110411f8045260a2aec6d6864d13892aee02284731a252ae693290df0b2e48c255ac29b03da3dcc7c48ab508f243ba55acf7305363e2455c8143156a0064011919e95734f3c9994ab5811207b405080270252033a14dc4191efd07b620c8f7f05363d547b9802f004e39c405f80530be23e246688ccf1af211b40f68235152e1c54a92839e8537009c0618e7083db34549cf8795218e42ec3d487ab0d3607fc41d88511569009e7b980271eaa114c00c92811bf62aec55c80271eaa106414d954f00da07b47389375109e20ec7bf94331f350a6e55d80271eaa007c886823f2a9e1164230864d083a006400f84192a7642bc14d4ac788c2114c1278b629577009c7aa8019003e01d410c92268537190414d888a9573106455c85931de52ae620c9003157238bc0138f550836007c7288011087e4ba489c90129573009c557cf5508a60064940402788a6421c0138dfa955b07f408a8076804f009c03ac419087e23ba013cf1911de009c48085bf11fd009e4778f191ee62ab403a88e1083610649de88f3024e164c557823705220654476802711cd2abe26790c6955b006400f944d11fd2aa620c843c954b26f4a34890e9547006420d80230252507a092c921132a0d644db4059824a0162550c2f72199078602881e0953f40ec8354a9d804a08c206dc0ef01b603aa54dc4df10cd218e26f88628ccf199c84d863c8eeb1dd444e4a979eca08dc7aa45f581e217d49e84a9397d62f9a529d0dd10be1c14ae491c093ef347c01d8d74857b0cac15e90d693eb13ec0a58c96933307148b540a981522972393c6f30e4d242e17982f505e20be417b934a901f260c3aa898090074f64407473f894212ca084c5190a71041608481050a611bde34c82e325f62f6237ac111173d14a6a4488b28a4351f440b444f835e02b406843f38eee42a21a8c38d17a90c4e0198fcc85cf0c8c1bf840283ef1a8c72340ff83961e0c9d74095826a2c02035d25d016d016e16083bb0ede2fdc07f8347070a0e1c04a81f707f6072c54a805b15262ae457f8ad50a4244043fd405b81fe0fec1f981cb03ee025416882c107761dbc54a8387070a0dbc1a38bf70d8205cc07782e7152e2c64596890b062614843718b170ff61ff41d4881321aa341403584d3164a127c22780f70616132c8828b2101de127c265805b06a244dc9c0916d03f5113e35b87931642078c1a88b1085cf0b041dd876f152a2fdc07f838501de129c1fd81cb033202541c38347075604d41738aaf174a27dc4fa80f90a521f3440b817b02fa0cf423e84df0dd6113a294c3130ffe0b8c82d869317fe378460442e7812a04d416083bb0ede2a545fb80ff07f6072c1a38acf102e1ffc2948a9d0d320b9a294c7ff012a1b8c1d582c107761dbc5fb80ff068e0fec1f981cb03320b4407c8b0109fe294c5aa8b3f0cda18e42908ba11716079c9d186d71745)) (q (ReplayFast.packedGroup 6 0x16ec0138603156a16ec3068b250aca118420e802508362dbe84782308b6f16dc592894b1366170c4d34b598c1226ca2ddc5b7164a009c5ac85bb15aa170c5574b63942e1d4450a4b598b6e2c940138ae312b616fc4a64b438b6e2d0c4a58461004a08b4119858916b218244ad4b59804e38a43ba4b43964a118401282330b122d0c2dd88498de621225a1c58908c20094119822d0b6e009c5a18e2906d726d44dc836b13652d0e2308025045a009c5a18b45142e283c3a8860914292d163aa8753143218245094b438b122cf623080251cfd25460138b2d0eaa1d449d38a16929f009c4db89b50e9e26e49d389ac8b77118422985c10b76183a4a4c9091f3a0f6c78b490987aa0f5c7874423819e108a2dbc18f08c20094484832b131a2c9448489490492118422986150b6e0e7a4a4c9090656063c230802516de10141b983870461247606788fe9213063c484891d12b605cc6548715140925166358ce6923b24240c782f905e21c54204891d12b524ce03b843e923b114c00c8609128a2bec04d81cb12a52426592818f004e257c4ad8649129e25743a7896112a60eec3a28749274e1b7437c84ff0a2624cc4a489510202247419684d3121124761dd90d7080a06640e18347012a24724a7cb25031e256c4af846108a616cc1978617140a0cbc1c2891d09e634144a74b3b83822402596c75513e52cae48b875512192ca62ac928f10fd2c961268002940b1184012898d81ba09ec20247e584921012377c01f08b202cc0da80b68b1311840128249045909ee1da8232849b063c20e84190b2609343f2827b0b121824502898d0dde166c4e190af1299281620e8419141225b42c590af0c6a25744c0828b1e8d1bbe3f285890c1205cc1268593031e107420c898d0b361bbc3608715140a2c7e319858a940b114c00c895712d2088457d807301351bbe0b98027163e1d4c5028b2512ae1bbc13586628ddf0cac3774b25883a1064361858f0e2a2c8617a907e963f107420c8a0d215e2582502c41d083226c4857894a931b180c0b98027083a10644fe86c30b16163c319871505ea0c0450284050ea626ba2c4c27b0fca09342c9818f004e107420c898d03fa2c7c2c5858f0c6a18cc59085cf088216242cd8a030e9e28122c4c30105ea009c0128019003e285450b8751136a27cc20581cb0b112c8623080250832164c20e824d0fca09ec4c68b1f0b1618d4302822c963f1064504859b13fa2f944e1498d84f61f941268593031e009c4c68a09158e282c4ab874f065628344f590d7039623e24c6c41d0832162c20e8419215e18cc4ae895f0e9e258213dc593083a106413d858f05ea42aa3bac95f0ea2258213dc593114e1afc3f28173049a263458f86090d421c544b4877504f626c258fc593049a009c5058b1f141a1d4483989b0963f09342c9841b083227ac83894a31226274426889dd1637144c2634b19839203aa3f2c593049a107420c8a070b1e0bd43f28b18947b28f4507424d849a164c2308453220e2c6a58ec59712b52c6e1268b19941e1b240134b178d821bb48b7488d861e2232580c46108a61c541248616849b063c2c98b010442093458b8aff00e623dc2ca890095ff2bfc4e04b17a0f22c06126859308322c0213dc35b1ead09362c9827b1622093413d85931622107400c8023083215ac35886af162e2c3c220807101e12c5e01386c912b92c3e2cc89c696071064039844095f736246f64423920624043aa88ec84f7063c2118593083a15ac35786b10c0a11840128019004608b413d904901e1173e4e389c90e9e272a211c593031e198a1abc41919ca15d467b4309901e25d20c7c02515f62c3c58b8afb1606180c302841908461074184858b031e009c58885cf15c62c647db835716362c744b1875512dd2c7620e841b163e268c4db835b0ea6264c58e8a18963f107420d836506c21d3c4c2899513722c76358908e96372c6c4b64b19953e2c642cc8b1a95c72b8c4af4b1b942a0d844da424d849a23822e7c0250b9d2c6620c8fb50aea3eea58bcafb1606180c20c8423083a0c242c58025162e485a588c41d16212c5e013841d05562b1c588c6a30ad52c0e20c8423083a0c242c58003160610f44e14b0f854e485a581c46108a62c0c12286169607108c57d8461004a1064304822d054e2c06580843d13812c0620c8597087a253257fc595138d2bee211824511152be65078a07147b16644ad47e588c2114c84a86d50d46183a184c4230c9a106421e89c4831f108c013846108b21f94678818f19ee19349bb418f8832339436086bf06121b0c22f84590aea282450687530e5e26c467683f5222e31cc0c747e5884611840128a3d15f20a9c3f24ac7958e282a57cc24f08c2114c51e81730e2a185c20e856b0d461064326858b087a2be254fc96d12d216644a241e988c2009420c8fdb1fca07a49ba8a9f109d2be64a689c7138616640014ae392961d544ae4ac794121d544d84aaf934e271c3aa89c8947b0a243de8ac68847009c32b8423155e28f45634aaf88c2114c12786150d7e1b045578add9426283c3a989b2955f0dcc55744238cae009c230845f08b2108c17c83050d7e1b049bb8cf71426283c397875319da27c44d991170372101a56bc2b511fd2b565088a0f0eaa26ca211c65708c2114c21188429587240c0e089f88847) (q (ReplayFast.packedGroup 6 0x93415a8b210b1e063c15d8a07219224ac2308025159a0b943ec827b22d10b9658e8a3d13fe1a8c44e42bb856a1992126c18f049a0b04332424d88c200949e38131031e114c00c90c912d6027c7dc8dfd1f4e08f47ce413188c200947628130841b27fc2fc8a108263000c0c78019004604c416082bb081a0834453889d0d4a03ca106c5ed13fd04c6126820d0006118401282e505e20c1c098822c860f107420c82f50656163c57c42f1831e1992172c8a7065e42541cd83b50815096e0138461004a08b411881310c720dcc197854e849b063c15a8023070e0dfc00c90a3142203ac0139071152a283c1dd874f1425083600c8023037e0714870801908c20094011851101d507de0a98f24831f063c126820d03ee096c1db82e5152a0bc4183840b064619fc1b88558860f00640df81cb198a385c772814d124d0bc60c7820d04b60edc1728a950032008c06e90c9064603aa172c1f706a207f4172425b841a063c12d824d083207dc7ed820d06a207f422f84590dde3a2c17281cb1dca3f94461884f20763f2c7f692a485cb006400f84192a76553a12dc589081107de106818f0836096c0b9864905ca0bc40fb8393076e0a1c1248559060e17341cf43938b120bc20fbc2f105ca07dc12d8173041a063c013841d083616dc1b783b5073e1594847854f0726102c17c85cd868642ca2dbc2f10ab3118401282490461153e4f989fb0e9e27e21c9c01f08b2072c1c9451186da08c2281c939124e266c288891085e308340c78461004a0bc4191898c86d70a1c11642f185e2159412d85b50c0a0b940fb802708c21074012841b11610bc612d8649083a10640c7820d164216440fb835103fa1734230840902e6009400c801f00460bc411983b5080a0bdc17c832d0696561c86480ea8697106421f42f185ca11842298617046a25441a5825708323d9c7b48295223a230a172c25b02e61184012860919521c5446541f784b605cc23080250d7e07dc3048715109208c20fbc25b041a07dc35f8173031e118422980190046185c172916f0d4a1a9c178946101e50bc612d820d0b7e0bc40e589be85e3096c2df88ee85cb096c10681f708c2114c30b818f04920cbc230845f21c633e4202425b88c2114c12d860f0aca1854106818f08360bc428182e521660c143f242e593e20dac20482ed03920b92281c5f112890dae23084530c2a0dbc1c2837f13e2117c00c80230dfa0eec58c840a85e311842298615041a063c00c8023065a0c8c172838501d50b964f880190046432c075425b841a063c229801904b60b9417c82f10e2a25ac2048afb061b027c0df809a85cb08344a88351031e25ac145897f194a32a438a80dc84b708340c78461004a0e1c12d832f1319096e0c7820d070e2c841a881fd0c1a09342f8841d08b210642e482e50b224aec1db80dd17ee0c344c7825b13fd0b961068387031e006401183bb0dda2fdc202832d23ae03c2106c20d049208344a8834b06a209340c7802712c60a2c4ba89b302e60b946788715073e26dc58889b50e9e16dc4dc42e5936605cc230802504620b946548b00841b114c106834b164a26cc0138461004a08c417288cb0c2d0b9620e841b0b66180c2b289b5136e423c281420d841a0b949e88b2d0696009c4db89b5135a1a341a8831f0d6e153c4d7836b15aa09342f882290aba0f1431c899513621d244a782d103ca14fc28989350ab226ac1d5887d02022022596c34b004e08349e88b3d06d5157620e84190c6a3062172c34b16b108361a58351049a17c44c28311041a18344d7825b8d3a157443f879d05c908361a58985069626dc1a883110496254412685f108c2114c20c854f135e183c0018f671eae37b42ae864906a60d9c43f8f711ed2265446287e30452083412d89748a9f0d2c013841d0c0a2b54351854f0ad52ca609a8ed492a3063c7a348b196de173a2a7c9a70a9e16e456a434b831e0d2c7a3454f8b6a16cc557434b804e0f6c77f854f06a20a441a5802711620f445948b630b7e254255ac9f90ea227ea4a8c9c90ea2272a458c54f06960f24013846108a622c43078ad50b722712458c34b0a9e0d4432488b10b660e7c01383d504923d5a458c02707b60f5414783c9083a1064184863b1bea51ec56386dd0df213fc0f288b1165a1d544a885131202268449f89e30382040404a892c9163285448189a313f207040db81c7125e250445889188a9f009c1a8828f06960f240c7854f156a0c242db8ad496872cb44fc4ab5a0e2229ca5189098032008c07845b78c72198a2a7c02706a20a441a5801900462ca45b188a7294641c4078434b86a2063c01385b712120b5c356854f156a45bc37686f316860a447ce834b13421d4c4d24b43965225b43048a0e96531d4c5a28970956b334c1ea8cd88a9f1184012838d0a9d24264848ca519521c52484cf570b6e063c013890908362d1c00c841b0046106407880f3277a06f44f989cd0b77133c4ed43518b760d442dbc6a10032106c0119219216a12cc07843518b6e16ec5a18b25049a17c42308453083a106c20c8ab517161ca431d83c50c261724988822906a22ca44f8851313c2133c5a389d29653280450489a1132214fc18783490d3a2ca25c5c027164a16dc55a8b8b171a25742e189c6971b1d4c4b085c313952e2e23084530c262d145074ab58b6e) (ReplayFast.packedGroup 6 0x8c79c41f786c6050c00c8023132203ac18794870ff6204c567893f031f0f1c0d98c0e819f0f1ca4d409989a226f2037c0cf013201bc0a18019004603cc44480ea819f486404cc06f019e063c0138241061a0cd4181809906ee2b5450a8f6f03ee0b9450085f912da428c48041f7968626841a6814308320e5c1c98fb51e7e14644f184bb1eb902661bb8303004e1d5419a8241019e106456a82bb158e02642ca8a0317ca2aba04cc30300de0c344d18241004e033c56a8b4301323b9470b813503ee25040db89028607033c1814335819e009c19a89b513721d3c4db85b7004e033c19a89b513721d3c2e689b6813301bc0a1818f08a6006404f90a301310cd601385ed00de0c3419a837b0b1d0cd60c78724861b01bc0a1818f004e0064011830d07160cd42f6438b804e033c186806f0286063c00c8023136a26e43a789b7066b1bcc1c58558861b1be40378143031e00640118e29061a0de42ac430d9c52118401286f907821d145e88241019e063c013866515a9090606782410607009c1bb89b7031e0c32120c18f004e033c1bb8ad500de050c2308453004a00642f68241013e026415c86610c720bae11982471c5109060378143004e0ddc5a185ed0d82033c56a8173083a106c00f82eb066a0f0437c8e29211e0c1c3a28df5073a09041818821101e108c2fa8ae3051e3d1a2fac1131f910cd6175837700de050c06783970be90bae0378143004e0ddc2f680cf15aa063c17585f507320cd42f682eb227517d6037802706ee2d0c2f680cf15aa006400f845907264e9c328863912924fec0d981b7289a108a1c9c5f50eaa26841c9893e8beb268c1c9894085d7107420d8e2905d6423a2f6cb630eaa1d4c50c45cd831e0e2c1bd8724838f071c47645b780de163e0a18019004603cc2c4c6ab072b106c2594393869a2ca21c5c6ad0de60de4390437b88c200941c5437788362d1c0c7872500de118401283770de60dec1c5c38d04610dee0a18019004603ca1bbc18f00de050c00c80230e3e1ab407942e5883a539a170c9c105bf10642df843c80df0b7c1708461019e0b9403789b685c30b9417043438836106458d42e5831e0c3401342e188c20b8416f806f831e1c941c8802500dd0b8617082df004e28543a98a19019e2b54230802505ca0d0c11643738d6215b21a1c461004a37d437c8230866b0a841c440b1803e116405880b30c724e9a172c027019e2b540c78461004a2b0c481809305720954068866106f6488a170c2e505c20d0c19a90ab139216fc508434388360d0c1adc6a509650d0e00c80230be90b8616f818f083a0d0c17086a30ad90d0e230802506ee4f42170c2e5140625bc067802708c200944c9869d06b60b844008f5710fa0e54508822d068615743b38a0b0a7e157c4e4859720ee1dd2172c2df031e118401287250d421c7c379839104610b7e16f891f05ca486449642df924e006401182df01d60b94496818f004e5364497830d8e0a3dba172c0cf1242063c01387550ea624bc4938931263a1aac49284d5120e14f449381c711b906c626889e08263283c509874f1421033e09880cf031e009c3928acb142104c609880cf05ca11840128ea906e604c418683f5019e006400f8459004603ac0e28129036202c448e437388c2009428842e586fe0e14135c019004603ac0e489f082631184012826b045a033c09882a911fd09ae09880cf15ad09360129068826300640118409026251841bf836f049a3f3c205424d88c200945b3413188c20094098840b076e08b2098c40906460cb423080250032008c09b8230819f118422980250032033c1268131058210245bb80cf049a04c4160824708110936067801900460bc41728069065a0c8c126946101d5093606782e500d20c8c196818f04d60bc42048027049a25b41b9896f0e9e25c41c4c6390cc10dce00c802307110b96067818f04d60bc42048019003e116401182e5016602dc1dc840b152a0c8c1b9824d12da0e2c4b78389871203aa1c5c0270e9e259c084897086e71184012836f04650b96067826b05e21024013839b28c20dfc1c380d106e509ee15b82e484d7033c2308025065e01a413582b7045909ae067832f00d21184012827b081504c622980190716026c15b8408819f04c40c78393065e16fc2d585c10b120adc2c780cf0b6e0e2c87180dd04d619822dbc131072616fc2e0858f019e162415b85ab065e063c230845900b61984323824701b9163e00c801f00f6071403e40cf8b120e4c19782b7140a0dbc2308025026208cc2df818f0cc20a0406788ee8b13118401282e5031e04c41c985bf0b120094197846101ba08b22c4c30d07ea09344b245598e3e1aac07943938726118401282e507260c340c7824d11c6072c4b3439b88c252fa186c45300320c321c9c18f07261c941c982b7046a04c40c7802708c20094330839b0a9e18e473f439b9ede114c00c801f0832072c52381c30132513448187071f6a38247ad92cb1b010e4e15b818f1ede009c1c386610726072c382890287270dbc1c38461004a153c31c823286e70064011890112061d3c482835181d60cb486b43078a32425a126c7d11bd904c6098824d05e30adc230802505cb0aac11642bb883a106458f424d831e1994098c8ff031e1064098824d275e0aec17280c516ad0b9620e84190262)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6418882651302078c072840b077224fc290833c81cb0b3c179832d122e521c3fd80e501f6201a132c31106a60b3c1db855d00d2282419681e5122e521c3fd8813100e0cf407dc0fb127e278c28a8192820b0374033802701be1d3c4da872b0262153c23080250646041403481df046507de160890083bf0c8c1da836d080d041619180270e9e11840128199037207240e1893f122e24b407c810513420ed41b6827b0809041636f841b08320d6404a84ff0a0a131c4f140df804e0374395854f00ce26dc50a81df03ee275c06f84d51231037e22f84590392037c082853a83ef037403389b7004e1cac09881f70582240a0fbc72b004e0374098817300ce26dc0ef86b30416153c19181f70815082e230845f060a0ed419341f78396240a0efc0dd004e1cac09881df03ee170c2e741f7804e037439581f683bf0374013872b03be07de55485ce83bf257c06e8a1513261a4c18a8067136e009c39581310832164c0ef8a030b9e16b4505843f0a7e017499587dd0fbe220443c8b050a5e156c4c1861b0be20aac33041df81ba009c39581310b6a173a0c7c30105ea0b040b5c1cb081503760b580dd13e206bc4e9921903be264c34f90731c72164c0c789c883bf03744f881af13a61a5c0b590731c72164c4e2818fa0ee16c40138a110d721b7c4c789ff12b6281c16783110a7e063ca3489e109321e7c3fd887705c61c1c2ad418f894e242206ec16b0db627240ef82e102d61b6c06e817f835e26ea06ec16b065e1ae420d8419137e41cc2c985ab0b82270c4a681e52432261c167831101ba26f426594691e7e03dc48789371bca0ecc82140dd862207944df86950dbe126406e879d0fc61344171820b121e0d1c1448a4681bb14fc35c88870cd22c1416782d112ee261c4cb82ab06da03720b5c06713660b7c4d34067804e019c39587510bda0f4416f89c880cf0f240138067143205fc56a8a15031e280c0b585930b2a0aec563416b80ce2864013817f0792285418d818f14062abc56a841902d618e40fb8309110e1f8c21e85c315ee2b8a0b5c0671432009c0bf8b430792285418d818f14062abc1a189e515aa106494689a309a6133c21f843d1232275c02e85ad0b86039c5638ae302d6264a0fbcad50c3618e43198309158e079c452418f804e0f240bf818f155d06c62d182ba831f05fc01383c915aa10645f2417f80ce05fc4e485b9155105fe0338a1100ce05fc2df89c882ff019c50c817f1416272483b8a030a56257a0bfc5ab057505ae2cb81e5069207e2033c027031e019c0b581b1156a27c46fa866d21b205fa0d8c16b031e019c0d781b103ee0b7c2ae89cb068637d433686dd0df2532486c894d1376270448789bd132e270c18b81e50d2e03ec35e849905a20e849e241f78362009c20e841907a2274c4ff83430c761a5c4e289e1140e41dc35e8499163a14fc90c898f059e22343fd88010f3e21f4380855a8363009c35194c903be0f444e98915068606c20b5c18f00ce009c0b581f7035e099414383d105be272a143c46108b210641a18307274e033c36e82a1050e16940ef86408543116455482df0b625272143c61b138a25344dd89c1137a265c319869709320b4443289c284cb41dc4e580cf0cda43644e241f783ee009a0b5c18f00ce009c0b581f7956a27c483c817f83ee05fc0ef89e883ef27c42df89be82ff254c15d852b13d505ae0c7806702fe41e40c7806702fe05ac0ef836105be07dc2c985ab04ca25ec4aa83170dee48644c542658d2a17e44a6897713860a3418b81e30a7e4bda0fbc18f02fe05ac03381df05be229c4e08361139625344bb898705760c5c37b85971385077e2d98b1082ff019c01383d112fe24f41a189e10d7a04044e2907712b6486418b81e3113e263a0b5c18f00ce0b7c491818f00ce0b7c00f8459016e05ac4b2817f11dd06be20d835a82d7063c03382df038223ba084c41d0832270c84e894c80cf009c3aa83c9003e11644968ad5168617b4084806713421be46fa80b702d625b459d890102ff0ae404980d082d71184012948480cf042401383c90eaa1b8c1a781af1656019c18780e31321019e013828716860b4419c83c90bda07dc49f83a515aa019ca3d851313c604040b5896d05420cec40b87db02fe0f6c3178f4482d7118401282350461019e1438b43037a0b4449f83a507922b5420e845908320c24480806712da0a345398817103220543f7882507ba05ac0ef81e70b222b1a0b5c7db02d60992143cb43037a24fc1d285ed07922b5422c861b0c6618e4563830903ce2404033896d051a29cc894826680cf0ae40498066835f0d3c37182d10792009c3aa8b430bda07dc084893f074a2b5418c819f01f206bc3ed824182fe18cc31c8ac703ce0c220bfc1df004e2b5420e84190b222b1c0f381e506122b8c1e2947b054e13fc14380a102fe206c19d41f7804e2b5420e84190d761af456389e30c66164428983010e9106be0138755021224fc1a783a5102e2d02084c0270bda2d0c0d78108831f00640118143031e48f41ca80ec831f009c1208b430bda0f2456a83630eaa10640c7893f033a0b941d280e729fa26440fb89e3059e0c3ca4389a10d7a04043fd87fd0df2425c40387c9104a37d427f817f07ba096418442e589e62752120c1430032008c1208889243203ca120c1430032) (ReplayFast.packedGroup 6 0xb5c3568688857704442c481b2856f1c9c11842ab920223c426788f2854f1074301856c8543070c4e694690b750a7634785950d99096e17c8305080501a62c4806883631aac58b40e385be23ba03dca130c46281a03aca010b3227f2034c90300d206c400c801f00ea01dc03d805d11fe0a74071877d0efe096c2df83290ade1a2c4a989e9131226b40f2859706be35ca071c0e312010a7647f81b10032007c03a807b11f209ae20c85ad0879039e20c86550879038e15f81b10032007c03a807728d201a403d88ff08321e0c5f2843d0b2609ac4768069120606c400c801f00ea01dc47988f701ce323c46e80e311cd039e1b1874d09e6134c47888db032a039c473429b92ba16544aa428788361acc259427b88c2114c1d1426b836223820e4c1c9208d0996508898f06be26ca12dc6a30032007c03d80770b7215ba0e3c05b0e9a107420c898f141e06542c990af038d09364b58365131d090620e83728417107420d82d718f907ee65e8df683ef1afc360878683c703e44f041df941e071e503859513fd06c60d888fe8387273448884d513e506ce4ed81b3139906f63bf876f022206de48881b713b5044622f841b08b2106426384cb022214b20dcc6990d1a26420dbc4d313e506ce268891083633c642e188ee80cf019c02d89b681bb016c06e8a18833708344b5419785ba4d0a0c9c3bb0415016606c8058831f11d4aba414b8f06063a09bc39107e504d615283c28263052c3de412589462c1a02dc6ff00b5048600b920a814f00ac05341059a22324a07ac47901e903de2e9908881bf11542a340bd82922aca058c1990c4102562a5833280d3240c02dc0bd00b627c403482c1057d01a6034802701be016c4f8854f017a02542308025081202c412d928d046102c602d82be80d302f401380df00b6153c1dd89f1012a006401182b728c22fdc1a8405b81ee02f404a80b1065a01a402d84190886007c012843d0b5a07ec21f80710a76106c9de817301ba241436083bb0a32044c18540b181ee02f404a80dd0032008c0588125081204140ef8136820b037404a80bd020a02c448d80f7024a2a74204946106de24c409089a48163041402d80f7017a02540988409016251841fd836f11b623a409088dc8163025405e80f700b604c4058839a82630af400c801f08320b04499410581ee037c05e809501ba041450b891b12860ee40928aa10326145426989e6824b0b04482410580b603dc05e80950032007c20c82bd024a0414058913a824b0b0403b844111be19449d34121833604d475840f780b6106421f80f7122a016c03888fe81ef03dc06e8a130686171207cc4d3122903de06f8a0e81cb1184012807d856a08b202dc9c501be02f404a802700b60af42e7405b81be02f404a807d01ca25340d889c713860c7c58788ef0582016c86b840901622594191834712ee1bdc4c340b1a1ae0bd423080251bea18e437c94eb04620fec05840e581be173c013407d81ba272c07b8019003e02f404a80e5065a01f403788ef00b603541cf866a81ef0bc405e40df817a025406e832f01be0b7c4e580e5a1ae0b0447740df817a0cbc04a80dd01be101c1dd8a1281bf02f4197809501ba118401286d70cda284c1dd8a3717a22b42067c1771d6102f603380bd012b019c06789ad019e019c04a81af01ba26e41a189ab038e26a4268890c819f025406781c3035e008c00c81c901d9033e06e80cf077627ea067c0cf012a0cbc20280e501be02541b780cf01ba1184012823304921b6c1c489ca81bf037423080250462037c4fd40e5819e0254197840508c20094072823106e21184012851104d503960678095065e10141c28bf704d5033e06e82f114260fac04a832f019e4c9c56840cf88c2093414e90f501ba0bc450983f51c51025609080cf01ee039406e8095057d03de16081cb13e1033e090802701ca1adc06e8067083a007c56a89b9135a03e44868321026226541688125129e0f1c28c80cf036e186c31c86330ca2193488581970cda0c24563856701ee0ea40f389af10122214991412580ce03944d680f9121a0494098c0dd00ce26e484b8513053503e60728067135a03744dc81210332118401281b3037a03e47148bd12519048607280dd00ce04844dc89ad0262425c28989ab09a6071c486413180ce04844d68131036e23b2098c067024203944d68125833203e40e088ec81f3019c49a89950dc62484092833d102e1ffc27989a901f224340738985062a521a07cc3ab05a2037403389b9004e2b5407c82412745048601380e5033203740128019003e008c0908143012a153c4f894670776016c0da8a9512ce24e44888369020a266c16886e307562b3c281881709fe4e8c59f8b550c7227ac0f38978812b04840cc81b90396072447f88df120a236c04a810511d1025607c83bb11fe0b44371835907560cf404a881709fe4e8c59f8b550c7223e40f388e4824304840e181cb11b904860128019003e008c49381bf28cd041606f8e2881f71e6c09040e580ce26d407d89f281bf118401286f906de37d411640dd80ce009c39580dd0a9e04c406f874f136a041407280fb83962402072c0270e9e07dc07283b50032008c204840b06e23f3a072c0270e9e264436f86b908c200944d083ad03ee102454e8385125a03944ae832b00d208ca072caa106a6)) (q (ReplayFast.packedGroup 6 0x4dc11a841b1116309465490b2838b039c30a41bd83c606f40e281e5004e01bc3a6841d0ada09043458a0f291622ec3f081f90f4608e47b741f9804e01bc3a68a0f039306544c741c5838a07240f1d4270131072604c806912b616f458141c5838a08d404c802700de118422981c90c2a256c2de8cef19e22cda0e4c099004e039c03741c5846a0264013806f037a039c0e1c593111506f62c9840c83730a3c4da41938d1a064a0d8c02700de196c3298ff28297009c0378fa50c9e3ea207cc0bf1d1d01ee03d897e81bb03e45074067861e0c444a5405b8e72132c17f916e804f0374013807d00b6019c0a586cf083612cc25689d2835f11b49d9414b81ba009c02d806702961e1a072c27f0c8d037603e80dd0b7e026206ec419013210f406e80e50a6e01a40e0809908322a8c21f40e581ca076206ec0e503b213fc072802700b6019c2c9876d095a0374013805b00ce1d344eb89a9139e27544ec869503270c6c36688c928f1039604c82e10032106c0118419087e12cc83a923d004e016c03386550cb601a4230802501ca03140ad82fc81cb009c02d80670caa196c0348461004a1a14072815f077905ae85092d91d85037603e80dd0b6a026206ec07d01ba06c40a5c02700b6019c04c878f141e0b841a181e281bb01f4013805b00ce06c43c3407d883210f404c405b80fa052c02d809901ba0b840de414588c210741bf814480fb026403e801900460a1c15f845308c2009c03e81930d5e183c06e814b00b605ac3c283bb00d200940d793c7004a06bc03481bf08c23aa4034841913320adc86081b6835f01a415a8385204d064e1ca807c82d706bc03e414b804e03744fc40e38836106429184c681bb01f4143802701321064034843d087e017403980dd131e009c03e878101321064034843d087e017403980dd01c605ac0a582b5049905ae507805b0e9a106421e85930329052e013807d0f02026420c8069087a10fc02e807301ba038c02d874d0372164c0e5836706ca052c18a93b4829701a4013846108a624b44b682a30126183c34240e3883201a421e843f00ba01cc50880dd8b2601a40e582c10f06052c2d685b51542102402d80dd1416280c542834712be07940fc899280fb009c0c983bb00fa038c0b5877103920d0c02d89e5142a134c48c416b80fa070c0718193077601a423080250032008c0e2899902d60a7c28880f2853f01a40e280e308c2064c1dd899902d60094754416b8032008c173838501e501f60c9802700d21184012807d0ed6016c19783bb02d627e20c9c419013210f414f809900d2072c07182e103260edc00c802301e20a848bf4193804e037414f80690326072c071868505761e0c1cd809312550aee04c82e10032008c0a180ec83270a7c034802701ba026417087830396118422980190046183c30a8565056a064c17380f0853f026403482df053e070a15bc2f720150a7e0138019004603c435f846108be0b5c353916f0dfa0db414f42a18032008c402429f8032008c45c41d9854227ca0d8c5b90131039615c80e480eb01d42cd8597141104de35482b681d3354c6b08c291a7d009e04c806908320b4401381b10575009e04c801900460b842c480ed004e0c1c07482d700d20704049813705f20a7c0bf4137860e03a41c69480804f0c1c04c81d901d2162417081b100d20064011802701da070409b830315b90b3e167806881d3008c074809905c200642c480ec859f170c58142b7883a0b3a074c0e90eee0c1c356838f08c2009415b82d708c2114c59b861305f24ada184c9b505222572183c09905c20064011858901e10c160348419087a10fc03985c886070e1c9d740e981d201a217dc41d2ab10bc616090c885cb26144a3828f12e50b8e04c801900460afe17080ea83630afc33981b085c301a416fc41905a10afe04c806908320afc168c071087d0afe01186c10dda05fc00c80f08557056c9e842a788be116439c8526853f01a42308025166e1bcc342829f04650a963c181bc83270bec0c941f9862207e20f8c9390a0a276a0b5c06902d6019a0bfc41d08360afa09ac2a504590426346831b0bc21b32074c1c10a790396049868481c7038c034407d855201f2071c2a901ca01a204cc9bf138a02644a6810902fe271c07187830eee1db44d389c913960a9c09a40e3813225340bf89c702e6009c02d89c901d2269c3a989cb162e1aac071417f8efa41e209ac3a70dbe0c6c02d874d0d8e01a420d841913822bfc14e88b31102434c58294790e6625dc27f861b098e04d44de8505126d03a63bb863700d102660348099138e03a40bf81f113921ddc01382ab0c6e269a155c753051e272c394897683e302644e389c10836106402d874d0f061db4a4689a7139622cc147888121a625dca3c855d09fe270c263919d27e905fe0bf89c900b61e0c4d3828f052225dc4b2855d0c0a270c120859903e2261a074c099138e03a4153c0e30547106c35784b282ff1aa415340e98132271c4e0817f01d216244e440e9863e009400c801f0046016c3a687830eda52344d389cb117a323c1d3882b130e0f7c0748363054505fe04c89c701c726ec26784d51549026620d84190efa05fc02d89c929b2413c48782f709960262034c8ff01c601a447788ff083210f400c801f087e5134a3482aa859f180c2da8566857f) (q (ReplayFast.packedGroup 6 0x19c135802700ce01a400c8419004a25a415c80751f3e3e842368d01092235ec427883b26b610bc739800101724b246fe40758032019c013806f00ea1e0c4f540758032282403a8a0b0d1a01a4033802512d20ae404c82cf12ae009c037874d13620a3c4be8093045218e44ce865f069e0e842c985292915024e00c89b11416282404c82cf12ae0c7c013806f0e9a10645068789074e0b84489809303420d8c1f0882717ca22dca4689fc81270264170891300d225a415c8027083224a404981c1089e24ec0cf8f211e3e517c6ef407580ce0064013806f0eee27aa012c0271ede05cc037806908c21074012841b046a078c4fe85f9045a32a450582ad0e260932033c067004e3da2033c099083210fc033802708323d9a033c46d013201a40388019091e213c41d80dd0855008e20c80271fba01bc0348461018a031c05c8f271f4e3a34022929916663fbc07a8ff68033045c011801901321184229841d00ce06f430a85b50d6215aa033c075004e01bc03386550005019e03a80230032009c037846108a6107420d860f0d62038c10586dd01f209ec1918787211e28444d9899f069e019a07cc01908a61184011860f01c6082c36e8075068e0dfc033c02300ce009c037874d141e284408489b281c7114c230860f0d62009c03782f903ee051413d402380320b5c013806f022e1c6c59b82f92901006618382e3028604d4013806f00d2106407c8093022e01d400c86551fca3f6ca2f8e168033045c04c80190046038c2298461026f0a8c307411780ce077a07cc067004e3dbc04c802700de01a423084530032008c20c81bd0c2a16d4220807107d21abc078407580ea04d42b8809901f20b3c3028a9e81f3164c04c8069038628f415880730441019e04c841900ce2f9403385f1026a009c037874d141e25ac120898f01f228f417d81951422263c034834704ca0d9c15a9027125503e604c85bd0819038e17080f080cf06e404c8419087e06c40338075026a038c7a2821d02961c341c140e3813201a4038802702fe04d407c85d30326038c38689b707060f4c79080c5206a384a071c02700de04dc327809900d201c407c813500ce064c07185d3083217c407e80750d761d347da8cd51eb615ec0e383832122215c42790f9114620eca2a8629070239ec05c80bf1c123c5c96483bf022d038e04c82cf02fe019c013806f003e116412b862304be08343b681c50e1a39ec0db80e3016d07164af828f136d064e01382a500dd03e604c806900e204dc013806f0c9e0b3c0338fbb1fd2071c42b884f21f240ec07c82a5032503e620c80271fbe01a43eb903f01f23ca209bc1b101320b3c034806700ea17c409a8571004e10647ed8fb71f4a04dc7f284410cbe03f430d84910326213c966903b07a640fc79280bf1d1506c604c806900ea009c20c81c50572110406381e882ff01d409a86ff02fe0a240dc821d070606c20e2c1350ae2009c03780690cb625ac15885c882ff019c03a8571004e01bc2308459038a05fc7db8fbb0c9e18f43b189f082ff071437f806700ea17c409a85710132009c037874d083205fc0dc82cf0ec21de40a5819301fa424424883cf0796214442b90dd21f217fc30082930bae14bc44088851166234414e8733142d05fe013806f08c211647f28ce91fd2193c31e87370c8225ac3b2822902fe1a044d941c58dfe04d401383831ed106e62b881c480cf01d403381b90391076633981d883cf009c230845926ee33da0e4c02700de0d1c09a874d141e25ac1c681c88373009c037845f083a103c20d845902e61ddc3898cf119d2444c3278ced19ee137c46b81d6832701d40c981b912b9064e013806f0e9a064c4d78abb1295064e0f3802700de1d34147831b12aa0a7453288a4822f0e9c36f802700de1d3439a8193119e245c08b87da843b009c0378fe50cb63e820e3c02708324c2c248846d1fbd04de013806f0ede01a416083c90be2118422c84191fb6197c7f28fa50c8e11b412b8a2280cf0d1c03a8571013201a4230802500ce066c00185c9056201cc09b832506ea08740f58232826f009c037874d038e28540ca899280cf01d4013806f00ce196c001406781320b3c1a38075026a009c0378461004a106409b80031ece3da47a3864f08da12447b888510af243742fe8a5d045a08cc34a836f06ea157c172887f00ce4a3a106c961051e26e209bc075026a095c35d802700de1d3420c80031ece328c7b48f470c9e11b47b884910af215ec4288857109e437487c88a3107617f452e829528aa44bc34a86df074e157c43b90d3100e1cd402384bf085904d6013806f081e106411a8137037a01d409a81df041a000c3278f671ed23af47b8846d2abd093601382399e8e07e611c8f5683bf009c7b741c5860a026209ac13700ea08d40de8571004e000c0e285c91ede077c034823508c2009409a81f883bf08e4013806f083a106c6528f5719521c4a0e2c13700ea000c04c802700de0b3c3bc865b03be07e41848291038a26ba0fcc0271e8d0716013806f0e9a1a3ca46853f0389077e09b8075004e01bc3a6895512ba252c347853f06361b340e2c8bb10fa157a03ac5710132077c03a82cf053506f6013806f08c2114c2f886170c2625143258655166e0d5c6784137846a0264013806f08c2114c0de81c5037a009c03787110132) (ReplayFast.packedGroup 6 0xa9c247429d88ce179482c410988da04242ef88c3109e20ec14e9339000206bc86780030ae237cc324848728da19041408dae853b3a7c00181d911862144418885f0bbe11b43249339095a1084ab2829d059f055475d4109800604240ec82cf11860b4e428885f095a0b46ab28dc4859f230c428885f04f612b4ab28eb884f72a0413d4109859e3a7c08442cf887e035415dca670a7a1954536410983b2042424e8d668213076421f88c310a2217c15d865502120afe25695651a8d042642987a5007e00b48c88108857714f42048bc305730f4c7c94295806a0a5215bc46d1186214442787c52076065473183371d790ad69308b7e85633dc48328a811cc50aa637f9052854f0764153885110be119c74f8f5702aa179412586151d7a1bfc9b342a783b21954427883b10ae21c4428885f08da35ac7b984b107b63a7c7ab81550e12139c267875c854b1c6c32a8614854736bc02290a1054351b42438df2853f0a7c27c84dd09c607dc243930f1c890a7e0aa8828853b154420f8be911e9041e01880b9020d0a6e0aa81491a910a560ca828781a6482a13dce9f1186214442f826b20ca39840aa8e3b09c6420a135ce6f04cb30a4764425b810e4b1a126c487041507660ec8f00848303345364231a6ea121c0f6422f8e7614f47e5422984be28e200cc01915b1087600c9014841b006487f420b80324a1a0fbc01908c907c61a0827d045d07a600c85df0096122c513828110424744896854d0c82191c32583c70a3e01ba0ecceff2b5607620f3c271003d078e0b180b483bf15c48ed41d98296376a0e4d3450841071e465866d0cfa478a0dec65305d1067e25681b88297067c0a5809f0343091c0af8a20833f3c040d0814b0062482c04fc09f018e052a0cdc49110ae213c073d0f911460e0204fcefb033e039c069819b1e0206f4123803104ea057c04f8451038b17ac022847309224c544278257207620ec3fa822d254a4d6c9d583410042076c0b18571096a4c3408986470d820c2a0cdce9f038a066c7978f311e3e1044a9f8a4e83375144073819a838b54fc0738e551cba396c2098a4e8387463c2ee41bd81ce393a0cdd0bf033506e67ac9374836f22a442740f58bbe03d20cfc19f03423c020d9c555244212420d0ceb109c63c2477e814f0e1a39f4461419f833e039c78080d30342393a07ac64b01e90686018824b248a050c2ef81a0836313a485941a1808a11b47588491035e4c24427857104ae22a43fa8f051c52121c323419b833639720cfcefb1e02039c727819ba0ca3c2a0bfc6fb0461039e8cd80e6828b129c0b840e782fe515c0cd817f01ce35740a28052833705fc07380b91aba014c0cace9f1619064e26f949509f105fe0c985f100a605fc0738f1f1e1e3ca46ae84131d6200c42e98a891126361435a8f168327052c5408c571e4d05fe05c814b81ce35620a2c28102422ada09bc5e515b504d636187b4822f33742a68b74814b00fc23680a526150446328848b0b423402035d26b00d50426016805d10a2213c418883b084a3774a6a40f988da53cc99b88c31a2a340496a853f0d36214c0f287a525ee0c74a6b4055a9e64cdc34d805481cf039c0168efe81cf3bfcad48f0081c71c342ff87f92b1503763889200813331cc780409385a60b543c8407d83de16a484d407b82ee11f40a6924e80eb4b7c141406f8032370c83d874680d32f8c3ca40678826137c8ad405b80364c3489f402780ae2fb4242825707ce10e2012ccad1f62008e1038f4c803f48b4116401980320264013806f08c2114c20d8419004a016c3be843d0b72183c01184ff098e007c5228fdc803f008c013806f0032016c3be84610ed2116404c8419087a16c431e840f003e12ec7ef8fd711b2284c28081d68047009c03780190132106421e86cf083612cc011802700de006402d877d01320b8448a84d113a5008e013806f0032016c3be84610ed2116404c8419087a16c431e8453004a16e4307834b003e3f747f78ff71fce11dc2998023091e3c9c70c8851109e054c3d5883b270a022a00fc02700de006402d877d08c21da422c8099083210f42d8863d0d9e16e401286bf08be106c00f819b00ce3cfc26582ff22de1bf4114807b016e3f7c74790511fd1019e00c805b004e01bc3be89e080b7006404c802700de01f42df86cf00b6019c034405b80321afc013806f08361064263805b022101a600c86bf004e01bc20c86cf22de0a9c7b38a451ed5019e0138ca4804b006404c802700de1dcc3af811100d210642c482d10365006604c846108a6106401280750032019c30785a70879019e00c8025004e01bc20e84190c9619542c5401980ea019c0128099004e01bc00c80e70f1d00660128099004e01bc073801901320b844898a0900ce01d4013806f0f0e0d0c26989dc80eb006403a8a09004a009c03785f10b1225144e88b370d8a133c4ee4075804a009c03785f10d86251459b4067804a009c03780670ef601d4361809280eb009c03780670eca00943bd877900d201d4154807b03b2079c59b4075804e01bc033876500322834012871b0ef601d4049c1d9166d01d6013806908be1164362911304b633b40da81f080cf02641708025004e01bc03380750caa01f203ac32308c2114c30a837f04f5019e012802700de1184229890900fa195409b40258132)))) (q (q (ReplayFast.packedGroup 6 0x20ec952935b2756058c2b882630bd605142258d70828b121c8d98d470c8e05146bc426388da1244427883b26b615c49d5903b254a058c42b887110a2217c022931504ae295c2f5826308963daa131c48723663af43238f73028b138c39587050eae133c27a412b806a0224214859300c2056466f85f100be098c0958d3500a635ea095c46d2956056401a8e7319a602ec14294cd1d9a43eca04812b1f46006c7a280ed029e0512131c035011210a42c9806102b2337c2f8805f08da1244428885f21ba0bac18c826300a615f469e426382b200d46178d3901760a1487d94090256006c6c0826301d90c66a668d32862f12b426d42eb80be0224214859300c2056401a8d010ae2295c73185eb0502122c05d80b30c8e025c00e82ea84c7129c089421ba93e1252109c4e32291044e38695c91b09029627581f680bf0224214859300c2017c08980a5238e119c7cb40a58226017c05283171b51044e04484290b2601840ac8035063e0224214859300c2044c8e3846700be084c10d90651ea1086e8e384671cd9084e233831c8227017c05283171b1e35fc02990651a7d017e02f8035011210a42c9806102b20c7a02fc2630be2029404484290b2601840ac803519be017c05d8053210e364467b845121264a5c10d821323cd017e1318e6f1ea600d404484290b2601840ac8cdf04c60294236849110ae213c87c903b10764a949d58163096a35dc8e38129018a288408981cd039e08d41e4829903fa20cca61801b009e17a4075910300be28c429a4263811210a42c9806102b200d418f80a50be20224214859300c2056401a84132616512442b90f904c60c6405d80531a96025c7669093237a0c6e11a91f284c7174c236930b10ae228cacb884f107640ec4288831082651240cc8085008a4c5485f92a526b64eac938880d0972098c080817d0af213843e68c871d9a12b4425855708410c66209927e85d30314a0440a5811210a42c9806102b200d418f8593062e0c640528a571ee1029620980a500a60ba2052c41328924c2c428883106360c840528ecc86434af4739431b88265124985884f207611b485f94ab1c7d0c6618b83190636466c18ec0531edd0c6e04484290b2601840ac803506360c7418fc0c9236d0c7623694ab1f4d0c6e985884f207642fc52b8e8c86330c5c52b8ff6862f00d404484290b260c5661f806080ab0154680430f8ca640ca183c5df0c921eca0d2c8592256215c87c848b03490796236848f10a2217c9b04055805a11b496a81e500a90c0e0aa943e85f31c3459a82f885730c446b540a5a0ca174c236930b10ae228cacb802d0f320292119c409045f2f0c084c2b91eaa0f5c7a240b5889a56b2030c0b503b204240308045186237120f1c22f0a6102d605a8002831f134421641119b8a0c3c6f940b5821201846d7810900c202d4070cc571bd902d608480611b5e0764181810900c211b418380b51bd2194413b8111091e214442788691a36217c209814909c6096c0c795ad0ba2349c6598d2c816b11b4144849301aa21443e280e10bd60a0487d80b5003a058c11983391a3605248d140e188da124c42887c5051203840028dc50502078c9f4430788da104c93d4303821201846fb40c195de3d12030c30303b201841838315008a30c475e80451862230c428885f1d72031c09680c115dd0c560ec8275038b11b4249884f20760114524906518620114236816b1d763b240af8247090e0712060c4ad01810c46731806d1e8d069601880b90096447c89a825702c60a4c55681a4860f11b41838492861f104c236849310a2137c42c912b109e21a43e28a4902922a240b4952f2ac652ea183c30706110c367b58c571cd10c1e428885f109e104c0a484e3061a2a24183430da106515c73143099c76315c75e43079ee2315c737430383b20c0c182cc291d8d0c0e03082ff9cda315c7b742fd82c63f02153cbe3081a1104534406183b2018415382fd008a30c46a342fda5c23af2153c1d900c20a9c6b542f98e1a44ca153c2a705f20bee8cd8e6285f3230c42887c508da104c7a38e6314923d5c1748f7101c2001475e82810bd6091c0a4917923d10ba6a248ebc854f230c427883b29aa1aec42987a508da12c442c912b10a21f1442f84131982038408e84bd0972001403181e51d8e0524271825b2aca4fa47fe84f90a8a1b8425781671fa103de39295b480c3076417481d900c203da08dd19b1a7d018646188530f4a213c41d885110620a24153861b00c2466c6994061807e00b47ea94d500c2046c21242a7a3360a9a07bc8c310a2213c429883b0f4a03dc174cc29093a351a07bc83100a611b42098e5f1a6639b46318c5f007e00b49f394d500c2109425581ff01ee0b9e12d8e3a854f104c737927f1cd9042608482a703b201b49458daf056f30a46e242a78006042415b82a71bd90a8641d8daf219e0a82153c1090cae0adc23688c3087e0a9c68f42b78006076415b919b05c90ade32b846d03b2230c21f919b056e0a9e42987a5007e00b48c882a685cb398c171cc291d790ade6998c291a8d0a9e428884f106220ec21285cb085d042608482a7056e37b2170c4df0976141c215872b0ae2158216fc1632ae50b5e72c81650f761f54a0342b7856e0762153c1091bda0ac415342d5950239ca158c2b11e8d0a9e0018f4708da) (ReplayFast.packedGroup 6 0x44c41738df2836706dc0af805f00a636bc02f8df71186213c41d93ab26b615c481d92a502c641946fc885710e221440229315000610a4030857d03650ad639592ba836f56ac0afcf4702be06dc7b8930b109e40ec85f8e6310a21eac41d87c510be329c651846d082610a417c8f6b05fa35ac89881d9298e054c97782370002001421793cb056a3af217ec46d050d0ad625c857909c655949f4825b2aa204fc25785db05690bee53f8ec885f31124236848f109e104c64d958c85d351246e242e1a26207620f2c1e51ea10a7e40e8eb8836f057c14f81b70006122c2368429091e214442787ab107621a417482f90bbe19241708f6b226207649778001245210ba17cc46d1ede29fc18442e988da0a1c6b542d5a46e0762158c23b28b10a9e53f8d46853f06dc7314287891e09ee428826b8f56098e40e8ebc83db012c67041e98bd60a0424584ff0c82191c327872b212e0bf428541e594fe3ae20e3c157104506de0db8002838b177c52641b7889606dc0e28f6b1ede121c9ba85df0c9207b20e2c46d14fe3af20dbc05f1bfa017c0db8e1700be112c9ba884f1c320c1c70a41b7800611b4248884f10764d6c2b8903b254a058c9d5885710e2214402293150852018402f90db0367095c6f985eb090e46cc3238dfb0e561c143ab8759099e0a3452941a5847631a20afc05f1bd9051601882e88257153404f412196e6005c12885e5038e3cda08dd19b1a6d03fe19c856281bf06dc24a4063849617940908ada80bf017c06f806305f5017e0a2806301be017c07f811b1e8e11b421488c310ae43e4731812b03b206940af8f6f14923d5a0d2c04b017200d48de843d26a504ae05c803502b2424c8de831b012d046e7a38429088208842068d6b040e34045a98b4d0ae219943be8b5081ff051403180df00be3a7c236842901fe05640ec848f02360b542338e63034a0ac208dc429044211047a3842903b23d5c6b583d3040e2d245a991bb169903fe23380ff144a398a07fd3410852110473180bb03b23d1c236848f10ae43e401a90f7046a3a7c07f8f57040e4fb204fc27121e638a431f406380c6051404f80df00be046c214812a82370114982842921ca4c240d7816304ae15c408d8159238e04a4062845108ae073c0e68a1f0c823dc2031c0df0852018c095d0630235018e0a2809f01be017c7a380450852230c0d7884f10a615c481d87a5254a018c08dc2e303b1018e0b18159044211046b5840d1526081c5a8866500c61df43bf9422813f037c04f811b08ce10a48e3812b03b1027e23380a1006a10a40d98b7325ba0b9404f41b38142052e01a924502b20a1a08dc035011210a418a40df828a052c08d80df00be10a40d981d903ca0c220d9c159018a288411a846d18ae103417f93a5118606cc516885109e650ea0a5c11b01be11b421481450296031c096816b03b2123c428885f21ba0c14577855505f105ae0ac94bc8297051406f811b00be10a40a581d904ea30a418281c51d71052e0ac91c7025203142288457081a0114982846d091e43944278163039e073450f946d22222a0a06fc11b08ce471c214808900c2017c2148467238e4a2c0a5812b01be05ac5408e5e82d7186c23391c7085209ec0a540df8852119c8e3814b02563a7c0b58467238e10a40a5827b08ce471c214814b08da123c428812b10be17c46358e9f0bbe06947308c6505ce39a4243824b03ee0a7c06f87091ce106965128331028608d40d2416ba516119c72f81e91ea504ae236848f109e20eca19846d091e213c41d935b0ae240ec81f8257008a30a4050885710e23a7c13585df02d6121c07a86471d963aec3958c668237098c0448429054e0184095846d091e214441882eb011210a4030846d091e54dc08d846d011210a4030848f2a6e028407442eb8aaa55ba153c1590256017c214844104c6032409682a72af628a2131c1450256098c68a82bf80a634ca131c1450256017c68a80450852110420682211aea359c2aa9315035e2f9c5a7828f0ae219945e2877f16a1051602f8002825702242148cbf00c20764236848f10a254dc42f82be81ff3a7c01a934121ee35a46b3815507a62bb457880ff15d1017e04484290b2601840a291c708ce04ac7b780890852164c0308145238e119c22b8451018a04ac02f8159006a11b42098c5704c63924271848f10a2213c42f883104b620ec62b8c7b18ee164c23684ad2672108427a8001085a12e446342e7892a213c41d846d2aa9098e131944e83bf05648e54145811210a42c9806102b200d492281450256295c6ba4145811210a42c9806102b200d49228f6f0257017c04484290b2601840ac803508da17c40958129018a0514328812d043220cca61801b006e1a0c91e80eb0ada4f4424785c903be213a0a2c0890852164c030812b238e115c22880c502b2017c01a846d028a4b5c131c129207620eca3692a5207e4d6ca26816304ae15c400d804d009e07343238a8501d505162f8846d028a014c248885110be20c41318285889a0c5a131c46d08260b9a0a2c0890852164c030812b238e1144062805f006a11b4a04849110a2217c0a291571cf63a2438684df09f2053c71f4145a26238fc1098e7a8257017c04484290b2601840ac91cb02560224214859300c2017c022846d09224c544288857109e095c42f88712076)) (q (ReplayFast.packedGroup 6 0x137c6208c4508da10a409f81d9007a36bc0368de9040a0804ac684bb0d922a2c023842b0a0e135c0b787930ae61cb425784a911210546049805f092a213c41d81512932347a0a8c09300be047c6fd849510b244ac427903b10ae43e40248429027e076401e8daf00da012c6f483db052e095c81681631456558a09fc09300be012491b844b1b5d047e24a884f10765264049805f1a3e01243258495109e177c049805f023e36bc02282a0823f01243258495109e21a426f846d03d90126214805f012601546fc9305008a36bc9838d1f023e37cc89881d908da4c2c2ba806d1bd2213c41d923310a2011c024800b0002104c0a882051b8a1f1442f8c41188a0524ab284e304b64fa46f6813f09f212aca7488110a81054689881d91bf24c2c42b879710a2217c2cf84cf05a1047e02f809305f237e2053c5e50492533c1168021003a076c053815b26190466243853108c6191a087c705243d0026461884f1076215c451846d0aea174c98292330c4a1404004409380aa054408788c5029a2de4015803f010611b4209865d091e3f54427811f023240ec04994131a024c2495282030d763e2a087c05502a22314965823500563224983842916f205340ec8ec902fa19749e7817b1e9a043c734417d82a2015498388c5029a3b242148b7903b200ac64493cf02fa05ee0bd829e82fb05440158055259632242148b7903b219747a682111f19054610b815102fa43ac0a680df1ed505f60f1815182a205f40e1864d0bbe08c410b41e3842e112c76141c382fa17c402a8217217a11b42098cc719964dd4428884f10be20ec9ad93ab0ae612e4764814d09c6096caa881b90dc212bc423417d80aa085c9ba884f10764d6c2bb8573207640fc95283af10a2217c85e8151051211b420982670fd61fc43e7817d14fe096caa886e1108905f610b9375109e40ec81f92a5075e20ec9d5810110a2217c3d581e504b2070c041846d082605f40cc815328b2078c26e880d09f217dc76341e390764eac25a903b254a058c24381e283cb079412cc44b042d070e02a8217217a070a10bc151051211b424788511062469c15c417ba58a38ea0a8c15108da057e24788511062469c7a3415182be17c402a805f08da230c42b884f10e240ec41d817b014242f49849051254a4d6c0a8825704b2097435e81010ae2112c76485df1d8603d4243946d0c8e1cac10b8199298e0344535828b051a290415e8a58842f05f43e68c7f1d961f6c36483d90eb505ee02a815f0be205ec30d815108da530475e415188da05340a8823718d105ee0bd846d2982015446188510f5611b4214821704d200049828f7084d34c0468581d91c7644c46a3421780aa230c42887ab1f1e4c140008d0b1d8505ee02a88c3109e21a441d88510f56057c2f8808308da137c10d82170c36563425d8a8b0002011c21585072602342c2b986e5076621143e5817a842f21443d580552b1a20fc0008d0b1d91057e02a815f217a01142c99309035e095c2b8844b0386448c0f2c46d1f1a29fc76141c388da0bec7cb415f88da079402a88c310a21eac2c9846d0852057c0e182a704d200040d78571042e39b42f582b185023d7a10bc8c310a21eac236842914fe08eca2c81d9042e44c471d42a79f1a39a46b882b105a9070e02a88c310a21eac2368429038609a400093051f2e35dc73782b105c109a65dc8d0b1d8d070e02a846d1f1a3e3c2ce8bb882bf230c427886908da137c0af958d151600dc000816317722084736415f80aa11b441f958d1f2e00045dc4151918621443e287ab08da104c0a684e304b6342c0008005035e3f0c09f85730dd60eac0e1406181960182048c64b27a501863268271048a41a487982c90a9a0fac20082690c7e121c37c874680ab000c0af803f0122015402f846d0826018405081511bf219442478851109e0a842e8825b1b890546048805f00c2057c2368413091e2144427903b1076371481f815127c90186153805508520244030805f2aba36ba153c05f012237cc32e815e84d714d453d415f8122015402f846d0006347c0368daf008a057c6fb865704d637e42ef82a125ad09ae02a809100be347c0368daf008a11b4209848f10a2213c0d7903b207e05446e2415f80be024402a8d1f000610a403080cb0432311c14484fb08260ba46fc86511066451cadf41518c3e096a07cc24502bd029e81c87c08123029c02a82890076024401780f88123029c2148151012207620a8c00300aa029c728803b1aea195c008842901860542053c055014e0a242368b79091e0ae4427903b1cb23af211ec4e30371085e23682a6842308f4108955d042d084663a8e3a814f000c02a82891946329c10883051ad609ac05343058852076402a800304220c1411a8ca9051227d410c80cb26ea213c419903b228e46bc81f4305a6ea0bf642887ab23623af2108c2890852076473182b9259608d41088f6f0cae057a108c0c304220f3210bc2171eb90b9e3f9848e842f030c108c3f52bae19ea0dbc4890422085c03541b388a206a20afc0c308ba2dd4137801d059202cc05783f5247653ea02ac05f00aa06dc6f4408d811a184202ac15f00be06dc0d985f105ce347c02a805f05ce296c68f42e7800610a4030805f05fa37e42ef864905ce36bc02282a118590b9e02f82e685fb017c8328daf05cf) (q (ReplayFast.packedGroup 6 0x565473140ff803e56ec07f4151829a4f3499a4111855e0c2a07fc01f08e63af49ba814d25fe21444278c69000200143e2903b046a4e748f480e184ae03fa052c15725fd007e0a885f118d60444990801f1bda000c6d78c471bf611cc36484ad09224ce4579884f10a600040b1903b10b64e7426b82570149007e0a881112642177c32580e1003e36bc6f98dc502df05dc579401f8e3636cc6e58e1504922f7c308940504ae1ac400f41519bda36bc0a3cdc51bd604fe2398135829e138c08fc4ad09ed04662b8859e822301247ba80491bde3d9c01794e11cc9043e44888cd07610426428885f0e6104062f480ec81c3192c38d8bae813f4c3410f406b850221ec87d8e2922c5018e27192b080ab119c03140498092015474f8101085201f202ac0550202193408780490b26093c14481310012027c088810904ee122c66e806d026a4aec2c2806b0202193400480e11ed104460248593020200240508110813f04042ef864d0092164c14481310012027c088406b8e8206dc9ea806a81c31cac1278009005e01843d487ad10d21e9484080e1205e07f48d582c50aa20eeca86861081c354c46a78d5f01c2367208bd2a5019e002408c8f34822300447b4410f820210a403e8048813f122c9bb9214810340e4040407d8c9a09c4122809f21e638a40d48a3500fa20f2084cdb700223a1a03ed50900fa0b12080c101197e042414a8100821300247a5810108ce01242ef8109090e07dc274810e821300240808467238e3a7c7ad8009150204247218e57028e3a72087c6490bbe121c9bb8467157e092c087410182020152087c24d216647aa067c16d019d02b60a68ed08123122c0b180ad056a142a030cd0b25de3ac2024c09101420024214804902220184220810f0012045c7b48009023e3d6c0ab8ab91add047e326800902b6024c57841178112193408b406182220124048842900c2047c0048f68823f193402285df0012047c7ad8157266648c43d4855128da121c8fa82351e0644647c0411f8c9a177c127811f207651b424391f50aa248c408c9528823f00243d493551e050446024811100aa119c96e41118852044422080490c9a02442ef811708ce09448f78b890d52079a08cc0450012494c72c8eee822f02841204111809200249458df0821f00447f24049801201247a540918092002408780911ccd043e0048f4a8213002478182d71d8101260018009009201547b4800924b2024e0a68ec0809300247b48049008a002404991731add024e0048e9f0496119c214843d00620fb490580c50126192c9c8829d026e1c5c91640938512432429e8093178501262f880490203002407acf69016b12b45378ec0814f47c404e84ed0ce215aa052c4b5014d012602480a50169038623a88d2816b00247c240a5832a0152049cf5b02123cf478840918852045a02fcd6f195a3d2a02ac0091be101260048e66808f055c1be403f887a548a01ec5e30149002602f846d00aa024c0238df71186214442b884f10be4374438903b107600240248d1f007e4c1c68084b11bf215c425a80911b5e439498a803d02c6095c05a8df28123017c04980491a3e015402388c3001234042b893071bf2214442f80911be637dc0708277061e37ec4508dc481c3347c8048de88123017c04980910093002402a805f0126011c6fb88c3109e20ec42b887110a2437442f804901ea37cc0708daf008a439498a905126b6058c12b84b50ae202d608c872b0e7637ec38287570eb216540ce80b50bf50386049805f008e038207ac09300be011c6fb88c3109e40ec004803d1b5e01b46f484ff0221002602a805f0126011c6fb88c3109e20ec42b887110a211b421481d90012347c01f93071a0212c46fc8571096a03d46f981011b5e439498a816304ae0464395873b021e37ea080c59308da104c9628dc504b6174415840f580be024c00480918cba347a004c05500be024c0238df71186213c41d885710e2214486e8c41188a00246fc813f1be644c46d7804521ca4c54828935b02c60ebc0808257096a15c42bb81190e561cec6fd87050eae1d642ca86cb0c021f6c14687ec8013015402f8093008e37dc461884f10760024a198df3226236ba023c05f012601540238d151bd9011e02f809308da10a468f80f503b2123c0238daf19763712023c05508da10a4049805f1a3e03d40ec848f10b244ac42b90f90092011c6f9859300da37a4048811f1bf637b41ed805508da123c42c912b109e20ec42b887110a220c40a885990b2e1d74212842109e600040c7959082a311b4247884f10762144418842f0002469208fc09300be11b4247884f107601240238df3090e177c325873b0c7a15c42178001267237b2048c06d1bd2121c2ef811f07b60f4c6fd8deb0c96071439d82570cce0a4c11a8090823f01b46f4829704ae3a040b18a2b034d03d6024805f0126011c6f984870bbe311c62191311b5e011407a8dfb092e414498481af10ae213c25a82570ae221c481d946d0c8e4a94326872b02c637a4a2d80a71bd5011e02485df00be024c6208c4500aa11b424a8857109e21c481d883b023e37ec0a880471a3e4f9425882030412081c2b88599097e37a466e864d1b5e0a8c95281790a0a1f6c3ad8757104e1c241ee404782a2024c02f811f1bf6015424a885310b6213c434883b2076) (ReplayFast.packedGroup 6 0x38b439781ae80fb071c7c081c703b601f40e48f5a835f032c0d78a90839300bc0e4422d8e1208b20f2c01f1f0d076e7b481c780f6007c0e381af1be6032ca7f8df8838f01ec00f807d035e071c7ae81db08e23dac052c02f0149076e7f895bb1d49071e06594ff1ee20716017951e835f032c3a68b3f0e8642b4a3d91a90cda071486882ca80fb01ec3a6883703b501ee03d81af00fa007c16d8d251b6e38b47138dcf275221cc09c407b835e384c6c58fe31d0e097401c807b1dc106be03e8593003e06bc20881c708e200446d78d1f1be631146208085005a316c99b8ab129e5078e29a8c06838f00446fc41af803e4fdc24988510f5637b41318d6a80fb1d340ed807d079206bc00f81c70006125c428885710a61eac41888710f4a078c6d78deb1a3e37e46f9802d23fe53a439787090b361d5a0f1d39f266646ac11a85510c221bfc3ac81571eba1cbc7b141af9eb606bc6b78f811be200b40e4c1570e122a6a0d7ce131fc61c2426f825d045901f63a6801f03c601f40e481c480fb078c3a6801f03b601f43a491fb0e8642b418082f3183e19b433e91f1177a163417681c116c206bc1aa407d83c61d3403e41c7a7ee124c428885f1eae3dac0e38dec83c7007c3a6825928fe1d340f141db803e076c85683f500fa076c38e86d283c714d40f141db803e076c13381c5167e07920edc01f04ce092430891f10e862f3c0e581da84cf099c124801f0c221a8c2b586d50a96152417a82f306d5099e00f824f07ea18448f8874320da2f3a0e4d0ad03910976015802f1b1508461088867088e4bfa108c02b005e3604aa3942d1b2101f629a807c835f06bc10842598e921d0c179866d0da9015664a805482ff118c0bf425188f618aa006c0850019093600f8f5e84831d345654231810a0b62081c10321d908b60ab8866842f382c0a68ed684232f5c575835917550826a1a85068407033c3f38e56840308047448f2302ca3b8a100c0cf1ca605a471f41db9806076c60241ed97962e041488b5a83cf36348c68e1483cb2a34548874f151d078e6038c050ea22f2a0edc74f180d072652f8a8d0ea62a420e2ca8f151a1d5452f41c395d62b141478ad283732e544558c090ea22f320dbc6c5271106be5cd8ba706922efa0cac7c31eb500967b281570049050639d85330f1901f66038c030ea62f2a012c14f1bb1007e0128e9f004a007c0ca824b034e050403e414b895a07220a0c0251d3e00940a580251d3e0502095c71d0d110426084849480fb01f401282510c9a04ac834414b832a007c0a541a7806a119c87b8d0d013506565868025804a3da40128df1012600940d341418906065206ac74d0a6902ce2228a3e80df015c88640498282002c0554025803e00946b5801f004a347c0248d6d00de00bc059951f1ae102ce68f802f15be02ca037cd6b1a3e00bc03780b3a9c234ca037cd1f005e02ca012c0251d6637b2012c025009201ba048c221195a2d4a037d0c51d7d00960dc8091004a0354001806f282a070a037ce5f26ea21448088eb8804b0244037801f1a2e2b7c0128281035d02460dc802b003e193404881b708de12548748851109e214c11a87ab20761e948c6881d02ae38ec66b91ff04ae07f416382c5019a0fd47ab41b78372024432684830056007c06a8003036e3efc0e1847326ea43a44288857109e214c11a87ab10e240ec3d2918d19ae47fc0ab825703fa0b1c95d82c5019a1cac1e483f516ca3d920e1c49710a2404471d41b783723daa06ad18904ae4dcc731409180ae4434015912700c101be24a88510f562074427886910ae1e5c23784df00ae06dc0e18281003e08840018bed220a03540488eb91d9632b403741c38c9633820dcc02b1f8d06be8828163035e3b0a059c64d00ae443403086770f5e1eac82e8851016506de23780570906160c2b084390e5612d498c41b58a4610e2059c0b3246106be0a684e31a1106a625a850680df192c02b84830bbe2fb488293fb00de058c0da86070a162d2c3a88b5c832b19340d482451c5243ca0bec4e3029e50aa09dc473207621a457293828233053c45440b3848a05f2037c4ff091602cc81693fb02c606140da850b00de2d2c32387530231018e0bb92da803f007c5408195033204ec0d781b7005e3b0433b8062836f04ec6f841af82763da20cac13b003e48dc781413b803e2a0400f813b2b2a371427192371bb606bc24b413ba46e3bfc6f68ebd092e21443d587c525de001416f8fc2803f065400f813b1d8202f473341a7917e37c20cec5230c8d065609d8f68803f04ec00f8f02831f397c7348e3b1cc211bc0d3413b803e063c0ca813b033a393c2ef846722ca137424b8e3b035f21440a4929a834f05a498b9566833b067409d818f0bbe0654233916509ba11cc248885110be30a474f82cf2105067609d818f0bbe0654233916509ba007c75884ad03723a7c0a78efc8277398c0ca8e9f003e063c0ca8eff0bbe119c8b284dd08b611cc24b8851109e1f1481d8ebd02ca04ec00592d8832b06740ca801f1c9e546c0ca8dae833b398c0cac195033a546c15b419d85c6065600f819d0329042e085908b0f0d0676add8dda832b007c77f418f80923dd4024801f01fe07620bec5510cf105ee6148ece81ff399405acc291d7d007e906801f01fe02d46f840ff9ed2007e00f80ff02f3))))) (q (q (q (ReplayFast.packedGroup 6 0x174c0a780e28233104c24a8851109e217c86e811914c22a2476a42a79cf61254428885f042638fa08ccee704263eea009c02309be045c12c80690232398c05d801311fa23ec0eb8f70853f07949908e8e852f3f7ca2b8e848233045c011800904b201a408c8f670046125442784df08de0034434903b052e3dc4104c4df08de17ac8c585830906095c31e939d0e5600dc1044297892a213c26f846f001a40ec1108f71081a17ac15084831ad632b401c8b5f16b625648268a3b04ae17cc3218f730ec62da208cc031018a502426f8495109e031447e8a3b052e53d424a884f00123ed408c8ede852f29ec24a885110be103454185f3151e1cc43928773151a13540948a1a852b120c613428383b203fe00480fe816b002405a4259852a045a123c725151d01ae2f582812315004e05d806b21f6004ca0441179ed2045c0298e66822f045c0118d6f1d8233f49d44117822e3da2101c4df08221c349ac8893113228ec0d7d05d0c39045e08b805300d2008c733820309be091c99084111e063e1c0d78282848f080c2068be31e0605b40c88b2e8407031402895c10451045e7ba802300a601a412c8e6708220a5c7ad808508ea137c12381910406045c58a87b710be20347818ec10bee052498742598046014c03480c50062096214bc70d00cf0114042847500cd096614b8259095a29d49488a70852f502402288fb08ea3d6c3868067a1b6019c912861c80d30a5c034829f05410a8e0048e10854300247b3429f852a0a5e03480231ed2014c12e8e1f1b6e011423e8085052e20bc42e84ad00ce3c1c30e42979b6e56f470f425dab423da2034c25d00d20a562be802284bb37b4034802304760bf424a419b829a3af2034c25d00463da403493211be2014c0cd939f0f52137c733847d001a3e1a034cdf11ed2066c034425d9be23da412e93e30f5a4204ac4429180123dea146c53713da27bc9b7428b801237ba133c5d318b503ce252826701e5055e0ab936c84e32ce45b6828f16e109a626f870d09e9099e84680ea84b312ec7494079809602fc03c41e7899a0bdc725419b847637c2011cf4d03363e040f38023203a3fbc1348da48047079c0cd80030046099a0f3c2590336079c7c680c504523daa0f3cf8d0336000c0f38df284b309647c6426980a600b45648ea284cf1034110826716bd09660cd8259081a099c29b8bfc84cf15547b542638172560a12cc19b000508c629b8b5a8047008c6b8422997c655da0f3d4af1ed5066e0cd8f4c83b704a4570419b8336079c7c081db042335c424b885110624af47b541f1a9c2078e0008b3283b703140ed81c683373e347c0819b03e2078c70a8eb31a4d07c67c0819b00a638547768d8c83373e347c081e703e208441149321033508a66dc95a11d11084621d8053017e2fb47e2954d19d609f413c9398833711cc6f98f8f047608a2073c85701ce213a054ce691f1e11cc65b819b015107c60e38f8083cf079c1088f8103ce08c40f8425184be3b4a118c43b2ad50846069958283e307640048e9518523baa0f3c0531ed50796018843b01722352073c0e70151078e11d80651d1232046c641db887629b20e4c02f1771071e0048f76837708ec8939458835f1efc11841a99e16054c6fc4185805e11c41734151aa9a33fa052c857109e228c43482508113125c24280570e5e11bc42781a9210a21a412b8571220a143421c407b830a3e040c2807b003e06ec04481af02a23d741fe80a51ba106be6558e30814b138ca1640899eba02241fe80a5046e023c3d588512b3e4fdc24640a59eba071c0d784710149071e04483fd1eba3e8c0368709042106ee0c2807b161637cc03d8b0b030a007c0dd802f039211c40e341c98e9a007c77b814d02b614d457e41bb9fe23b8c985814d10a21eac0ad81e7017e28ba0d7c0f91f6506160e4818503763d6c1ea81db0e5e1d3400f8535035d06ee0ed807b0e9a1cbc0dd41c9830a07247a541bb803e179412481f10e92078a0c2c07b0e9a007c0f28749167e42b4a3d81bb030a4414994843f17de2fc43aa8bc683cb076c397807b180e098c0f2825884c7015c24293fb04ae125c0d4c48500ae11ec3978857109e421445188690ae2454421c844d0351096621f8bf2837702fc0dd41e5817e2a420ddc74928f606140dd41db83ca076c03d801f04b23dc4237826302a237e2131c49310a21eac9cf82371ec5096600f807b08de3dc4585874d2982430c69580bf04d5076e00f8f53039303e403d41518176015203ec01f1ee101ee03d8f81197e01f403d8e671be20544760407d9ed201ee0e48e6903b6007c03d807d03923e3c74f8f5d07aa4834985825f10ae43e464281a683b701ec7a681c9839201f40ed82591d3e1cbc23784670926215c4388e6107aa0aa43ac42598e5e11bc12f8e9f0926215c4278871207648fca2d8eba83b7072403e807b1d3e3d1426f8ea72859072603e801f0392007c73741c9810a3dc4208849518b6214442f8e9f1ec61c2430e41af980e2cfc5e5407d803e01f40d78f8f08e237cc01781c7a5fe053476141af80fa11bc0d78daf005e13c497f41af80f601f40d7846f038e097c249884f207648fc0e28dc4838f11bca608de8835f007caca8df880fb3dac00f93f71ee2124c42788691cc604e475e407b80f6032402a407b80f601f40e3801f1c4e) (ReplayFast.packedGroup 6 0x1060208023004a007c07991311bd201ac238815e80d70a9c7d4404181e6008c01285f118d6007c0358093011614cc89881990252028c70d8e171b66372c6258c4f00ba4c2c599884f0086010453d8be1155640ec0398f9116b605d410280fb05dd028e6fc81f11b5d024e0288481036e14cc049408b80d603cc0118025003e04a4240913101160374238930b10a21eac731802f29e64e7c9998551046a08dc9e980a281bb5654747408b8a66037412f930b1666573461e88510002058c11a87ab0116050c0e883f9008e53a42a892f928d6184206ecf71005e11cc9ba94c529e6214411a85510f561844045871b2a9501ae0118009004a007c079913100d6145c6da8e2303c63842035c023001203cc2998025003e44c409480dd08e603bc12f930b166657344288c3d0002058c3d582370116050c03581d081df0024a608fde81bb00247428e99030a3902035c3f9042d009607980251eaa008c03581290a66056c1fc81d10312060c0b18d11193a00cc89881c5001239d45798f9e80d7009401180f3226201ac7028fa72b7639da035c02501e6008c1f7913100d637f46d88dc7011f12b411e406b9e8a4cf404787af20ba567c1098ecc804b008c0799131004a01ac06e81cf2262037400481e700a2070c8b38e1d087608a206ec533043501ae01180f301ba3e648988dfb0012079c11d80ef1d2200bca57944700d503be23980ee83cf389474d8fe108e607220e7ce351d5a56ec7fc41c3847603bc239959f1d2103bea608ee9029a069206ec0f3004a008c06e81290a66056c1fc81d10312058c68882dd006644c40e18051090203bc3c7878d0e32148c06d8433071a01cc0f641c380123f745798e9681bb03cc0948533004a056c1fc81d10312060c0b18d1105ba00cc011913101ba070c0e2c051090203bc820878f0f1a050438c852301b610e41c683790ad2519411541c3801236d45798e1081bb03cc0948533004a056c1fc81d10312344416e8033226208ec06e8051090203bc3c7878d02821c6429180db086610e41c6807328ca09c206ec23b004603cc299802502b6002489881c3029a2bf2012c0dd1eca03cc8988023038a00943868246838b38d47568ff9152e536a012c0dd004a38d47fc8a972b3d009601287251eca1c3458481c11809070e7208edf29b63732082d59f033e36f206ec0f30a66095406e81fb170103764608b8080ab14cc062812902b207541fc80dc8047008c06280550046041480d80c50062056477a94091eb61c947bc814f1465041601180c500625024079802301bb14cc0628031210e04a40ac8ce3052e114422a8457222a07540e7938f07fe060c18591b9227e3f240f581ef087a10e4291862724764c6c3c2866d0c31008e0118f4a812710ec0f080dd2831008e6f88093004503be2408033025207440c19041065203bc35280da80473e24079826b03ce1c6c29983f90f161cf400f91310252056c0e281d102c6148c292802300a210cc21c807328ca070a011c2af0f5240ec0828f910046496474942afa6663da2082d00124b23fa206ec4c5098216042c3910301ba0412135cf5b1ed208dc73541e783ce3d2a12ec41309c6202c42e821283cf079c6f8414b8e1a138c0a5421b87f20712011cfe900463f5a0f3c25d1de24f7c7f341c58252503a079c01301e605be062805481e7004c00f81c501e6079c7008e071c0632740b78db1056237fc224821b010e371a0b7cdfd02de371a0f3c1c50026007c13585f118d603cc1578e1b1c2a0ae41588e1103ce12ec22489df04350abe0e28df3038a004c13580f3003e2dac2f88c6b055e0ac4246884f10764ce400090cf1bdd0abe15a8df881e707146f481c50026007c13582af1c3a386c70a80f3057336cc24b825f109e40ec91f8dca855f0714009801f055e03cc6fd42af838a09ac009801f16d60abc71881e31b710abe00981c504d6007c5b582af056b4ce40008b331b5d078e0f19338855f36fc57981771bad09ae6f881c5802617c407a8c6b038a09ac15880091ece03d400981c504d600bc2f88c6b0562007c15742b1809602fc21d954d29490abe416933884d7071400980bf003e03cc13541c581ea004c00f81c51ed600bc6a894e11d49071607a81c5092a213c731820d91d63af20e2c1c501e903ce02580bf006604a4a918875041a10f4aa6848517da3f1468781eb03022e0c881902927fa03bc0798683204a10e2154d35d26150a9e01794e11cf1008e7d090bf1d0d004e0098f510046004c7a5857d1e8d0a5e062815902520c4a146c6c3086d055e26f81568507460c75e4263aa9a339212cc23b1bd908c669881691a5d08260048e6480d73aac9908eae8027004c0358f6e80eb01d424b413b80024152035c02300d6004c09d849510a220c495e8d748277008c035801305fe2bcc0bb8ec6822f56ec6fb406b80263e12034cc291dbd004e011811704b201a40098495109e04ec10482a1046201ac7b8423189be0a32104c283092a213c434903b09be11bc731820904c504ee09d82211ad632b4118413b82761254427800909be0a9c05080b903ca23f447d936f052d0a9e24a884f09be11bc14193211cc6098e0068f2918523b9a09dc2631cc61254427840d09be11bc00682831ee217ac241813b02da14dc0818bfc823300c4a0482a728ae046414b8fb51dbe)) (q (ReplayFast.packedGroup 6 0x217c7a882691e9900de012807f1e8a008c039864f1eaa1c243928049018a00c4843812902b20a5c2288457289a16b401b80dd079207540e685350a32058c32382571cbe11cc97a80aa80ff00946f49595009101ce0128f4700fe483403980251bd101fe03f80250006022c1758f5080ff01cc0128e0100620314905802500e638047d681451e8a3ebc2aa8ed1029e052a039c02500e63d1a03cc0251e8d01ce0128093009300947a5403f89ca05dc0244025807e0314018920b0049019e025944d087a01e2012c02300e63dbc01291310096028401f80c50062019c0b990fb2812197c0fc81e5289a04640978127035a33b444a4073807e223c012c03f018a00c4905802500fe398a012c03f00e6014406295c1007e01fc0628031281239b473080250006225c84082ea80ff00fc0398051018a5704033803f00e6008c032865f08e617ac248885721f200c4062848300a204a40ac8833012e07f411a82930532095c1e481cd03aa14cc3b690f1015901ce01f80c50062482c039803f00ce008c03f80c5006204a40ac944d003603b404e846d1cc9027601880c52812129c246885110be437473681131cc101fe0338073007e008c0048473018a00c40948159289a025c00d8037046a03b42538491166621447be8f7b14a6193c7bf4073807e03140948159087a22b414b801500fe013c04f403f80e602fc0118173007e2fb41588fc5013a007c03d409d890a012c234865f0c6a18c421c812522c902360048fd880f702fc7e28181009612140b982b117da553489880330252424c0f58f6d00f650f421c407b8bca15a42c6866f0cfa027406d81f702b6182c1de403f80e6008c03d803f00e50036239849509be0034427407380e637b40398e63015201cc033808d1ee102a60398e6300e6007c0338f6f08e6066c0d240a5895a2f72051d03d1f2101ce051815b025200cc033802301520a2c02880a500e610ec2d780fa814b019c0548023014603d400f85171b5e056c03293f909224b7c0948af302c607442998dc5014a48fc6f940f58152028c0ad81290066019c01180f701ea0a2c02880730876451407dd4190f72120408684a5110603b207bc70f26fa11cc6d740f5801203ce9908dee8147028c00f8067015203be28b80e39bd604d46e240a9ab2a019a052cdf904be36ba051d38b00ce567c05181171b79028e0118129014a00cc0518051289a09542068a4a814b0294094803300ce008c0518051264210ec0398661115e4e2c2d7874d28321ee42358481094a465c0a1959f01523d842be8f5c815302a409a8dd481531c340c980a88147028c03340a5a716103412a80230cbe17ac0328469025200cc03380a322ca13740bf8021014a050c0e081bf01c603c4155810517c62e1c5be84d51531038e83a84a120de13b4259873b0d4a1e22052d23d0e7e03b2051c0fd0516072414840678146019c0118cab02b201eca1c91bc80cf028c062803124163da405180c5006250240338f5b0e120f543a68725014a008c33093210146037606280310252056414b944d0b8616fc00d804d2986465c07590c106462f2455384d317b5019e7c480a50146008c062803102e604a40ac944d00360144027804d01da17a488181d5039a14cc0b18031018a50247ad80671d423ffc420900e80cf1c347338f7500ce3e02056d2a1043d02960518031018a5024011865f0bd601940b990870252056414b845108aa10f402881b7014a14cc39d87230a4e07540c1843107fe09fc12640a59eb6399c7c28f8117c6080a03dc04b017e00cc094944c80e700cc0ed40658cca007c331402597c64d62011c02502de01946f480651e8e56540118065004a3e842568e01015a109c99985510f5e417403984fd04925342032c02502de008c052802500f6007c06e913100ca36bc0f88dec80cb44c40bc8065011b4c2c428884f1d7a1eac81d813b1a150196238802f21de0194a7992ff094e08d42a881430252023206ed1311ee20374aca8dbe81bb56ec6fc40a5804a05bc051c0f51be101ce7ad819509cd015607187f9089a50a2012c02300e6028c02a8025004601cc062874d052253d42568a710006528c8b0405580e6015401140a3818a00c4a04874d0482091a02ac0c5006250243a6872500a901ce0398f4700e637a462b802500e6024eadd8e5e8117420442993751cbd01ce03980251ede045c17f4073811601cc6f6408b804a08ec03982fd092d01ce012802318ae022c14580731b5e4c8428b843b01261204a0c8571091a215c6fc88a304a1024e990843b012501ce045802518ae2f8c20680031b5e08a45f38f8300e62ff45af81cb051e2f4a049cb6b1be637e412f80a50925022e012804184760192012cf4b004a010401880c5004650240ac874d1eb61c943848b09029e3bc2020c025018a0104035c0312811010601280c500461d3407b8f5a804b3e146f880230e0a008c11d80251dc2053482f9120804b08ec017939f21fa06bc3d7402381e6010401191311ce1008e020802500460314018908702b2119c0358ee9145e053ca048f6480d750243928f6508e6015409a8ef880ab3de4547404181e60154012c02301e6009402091311eaa007c0358e1d1b8207c471b406b803e44c40358e912a2e3aba035c4731eaa01ac9ba8b3310a200043d594c11a163ba2035d4c11ff5) (q (ReplayFast.packedGroup 6 0x2fe00f8f6e816f00446f6408f80223dc203fc4870275004603f801108e61244428883110be3acc208828504b6351a03fceb3019a35d2008c011019a3acc06740119d66057403f80110012023ca108d3a811f3acc0ae808f00fe004405b94311a6502dea108d4080230024759815d0022033405f401b803612948c082950889023e04780b6819f0a2415f408f83e2023a05bc08f019a0a240298c831a65023e047930b109e320c2088c58811f0334641808f01d2033c05b404384be3e0c042800908e210449858b3303ae577442b80010086228ca79933720ce155c2a9857f093646b2051d3c302ca028a066c0d31d3e0332069c00901a63acc6c18d4d029e138c00f8d99023d034e069801f1d6635da069c0dd019a03d406f80d281eb11c424280cd00321f4c26e8143023d03b6aa6825308ce120401e801f0092006458984e9216647e437440d38512034c74140df997e033206ec0cd1d3e01fa067d19b02b9033600f8eb3019d02dea8b8eb31a3d02962f2903080df137436c40498bca0924242954d08ce012400c829d0c2e13bc37386f1094604aa008c06f011e01fc0ae812f00d627dc00f80a5019a004468e8d191a4e05b405b40118a6e004453385930889029629b80a5095a349c00f8d2b049e022408481711a5a1bfc0a183f70cb20432052c02f003e0294017930102a611c40b740a59aa2358a037c12f011e01ac0ae813100fe029423480dd00de08fc68e8d19017a346a037c48102ba015c13b902d00de111437493c10a3a130437a81f70c5a2f8206ec0df01ba02847e280f502c600ec6b0929f1aa5037e06680a101ea00bc3d08a62816f02dc5798d18816f00bc05b815329c234c2052c0df003e02946a384e301da05243d08d1c81db02dc0cf8d18814b093c00f84812a9a015c5f68fc516f6343c8aa83f1024a11143748433264a130437a86830149037e06f87a11a3a052468d40df803e05bc23880cd06ba11740b1833925ce1eac3e293332346346a06dc24f01f61c6c32c810b0e95023e03f815d00f60574097806b011e036a06ec411047e351c06e8d2a81b704bc03580cf9a3e351c0c28d76817f348c01d8d96811f007c4fb407f825e01fc0ae806b011e033c8cd80db027e03a4aa380bf0e1a13e482e885526ea1fa206dc0cf0486466c09f8467044e04dc0ee85e5003e551c076885110be13e437f80db0c2e195c32c82c103ea47c429c874302361a8c0dc40cf827e058406f80cd0322033c50e40df827e27dc00f845d0672037c42880ed892a361c24740df8f561f149998d1b1a4e54bc68e408f825e01fc0ae806b011e037c8cd80e901da04fc08d8705092e02fc428885710b2217c438912b09fa084c0d58eb081db04fc0de80ec827f290c14d8d5a81db466c0768471017e1c3425688b481bf0574047807f025e01ac1218467044e04dc00b8af50286179400f919b01be04fa09bd217055a04da09fc009023604fc0af80ed81da35020afd42d017d04fe26e84e303ee12046a6411b9aca350c6148d5681bf119c121865910da036c09b85510dfe005c57a814310c1023e03f815d025e01ac0478d1f005e00ec7b08d531ac2138c980822d08e236ac0de8da8811f207c0b0801f011e351c05b8d191852347205bc2a91a82171c6b1408f848a1224137845d16ea2c4c010801d002e02dc0c6818b068a19d483a8cae80ff0574831807f00d604bc4fb815c80ff057404780c900fd023e035812f02ba023c08d801f01be027e122845d16ea03e404f801d0cae48ec1a2904b23e2544208dc15f1a42346c08d813f1a31057e3d888be81bf351c0af81731a32037c6934173a6660aa43d48d4111d6369a047c15d025e01ac6a3801f02be023c0b7cd2b005e298a047c0c30552023c68c415f829a053c690415d825e359a0a5c4870982160c2f3414581762c2c242821d1f8904ee39d864f0c7904be759806a824f030ca8a41258cae52c2090c467007a0a740d8801880df122c13b805700de441208dc187013d0466222941a822f2944850411382ee13942398085092a075ca3a884e81eb346407a8d2a819f033c6b8410d81f61e2a082c0b11ef5009eaed802681fb1b1414640fba3f6524438d8398815f0524057406b80d63d1a06ac0d514f5022e81d808a81ef1eac3e2958125dd03d669480b11a3903b66b18c291aa902fe08d8d5b18523522045c16d017e022a067c0cf04610376a248d2881b7179442140bf89864e0a057cc5d02ce024a056c0870f8d02a63828192813f09bc5ba801d015d027672d801f1cb901ae6b5806b20c601ac8cd80788127174c27184712616075c428884f082e105442f919509f22d04385870324c1022e26f905680ff119c090407b819204b203cce631d7a4b8477f407382ba472a035c06b1bd901be3288583036a18fa035cd6b00d609ec9ba8e6280d701ac23892f300123bfc8ba8f6680d70acc77f800900d601bc7b3406b8012030c1f1406784921794152404988ce09242f2829d0c2e1c6c03240378e9a193c00940258902082a011c049003e0094011807b006d012601b8025004605cc15893a0806f009405f8023006604a4033402580f201fc906807f018a01ac03f80c500e653d4024807f00e600dc0118661004a3d14062803102e604a40ac8297289a170c027804d2986129c2f4910303aa14cc7d5848d10a2) (ReplayFast.packedGroup 6 0xc32021c0111cc607947b3403980220c4462b8e5e801b010c0018039001a011403a801104ca4c8405a406b801200447b393211ee101160068495109e0024008808b00890036042801100460764990806b001a3c2a035c01100463c3c78a841104cd0116ad38f488073003c021803900ed010e00180130086004406380310d2201aa021c0130006003c021857d008a004406380310d22086400485ef200d01160218411010a174c62d8011018e00c434881c68087004406380310d22021c04681d921420114021408d8022031c0188691281a112c7da80a904263b7a043c011018e00c4348808c8097008c6ed4013802237b462b8daf0096000c6f680850822099c008828b264237e2001c003002501de00880231e0901a616680108097003c6f94043802201b403481d88027003c0218ded00220a24011827500123dac2378493109e21a403b804b0172098c009865f09164824083932d09be058c21e8635286a142203bc0110512008c29b8055081a00441448023032208045938ebd18524e9202ac01100930a240484043801e37b47a390630a6e0044063806d0086103453b81031ed6124c428885f208a029a021c46f08e63a22007c08700aa003c0298043009203fc24080110876014421a93210822125c42b88a300ee39bca24830880ef15c461482511d910126021808700aa003c029804900224c842088f5328923ae2024c00902f639d2021c08700aa003c02980110046076499080790092010c72e404983b21204008843b00a210d42b8932108e6124c42b88a304a23c2a007c011004609d4007804b091201240048263012600c40f29297017244d476f8b7b02c605247e48077092e045413940938012098c24480111c220784013c4c5004d01260088ddf03ca0762007c01100463d1c0248097012601442409321087610d42b880b3053e11c4524930b10a21f144278c6d001e38fa059c4731852124c42b88a304a23b9a04bc01103b2394c0288481264210ec23984351e52124c2b88096809300446258db3054611cc99082590926012470d4097aa0a0942049c00900d301a4742405580aa000eab8800280ab021c6f6801100aa02e4172809280ab004404981a1047201547ab4093802202460118efe80ab1c340aa8054810f004404380c70062025c34880930122076400880c7016600440368011016a3994184846d026902460488086812f024c04380970022031c059c289025a030204bc011018e00c41218097028602be3868be310c102a600880c700621a4482e885511863d9a049c0870122024c053c011018e04b4008806d1e2e39ec6148ed48127446c42f82131d7902460b58010811f12b426c40879bda021c008806d1b5e376c05e8dc4810f021c04980110432032c0488009002203cc0474093810e0044065870f081a29a421e8051090206dc02d80110196021c387840d011e06f43928f79150d0246008815b00b617a4a614015802200cc094815b00b60054080408f802201b40774087810e02260088c5100b70a243fb803300b5021e044808710a10226008806d26ea36ca043ce0910be084c6e540439c9e3244646804280ff008c78440798022008c77d405b81960fd47a7815b0252062402d920280d701b4104406382925594aab816924dd015e92a8f4e80932e14073403998523b0a013d041031a09f488240118022009c6b5400f829211c42e9808729be024c0b3800e804f0124008806b1dda009c05b401381aa004a013c07f007200440358027195a01e41448221088a015c75e8065169a018c299821080ff00e400880271d1601ac1038049051217c4110840d274a327a01cc07f002201ac1038027051200e405d8221016500e60088eff007201fe013800280af0a240484039802240240354027814e009c01c821108de124c427903b0422004473193a91d79009e044801100d60a2402485f10072009c01b8535203e160c2c9800900ae02ec53c8a7b284e16fc2e18a7714fa290434780be80af00440358289009217c401c8027092e214c42d884f10d2015c14a8583006e01fc01c80111e46137c23781e880ff12d40088049023a13647b58f73094e02a40a180350449009e00880091ece004400482630072012404780af01763f145f68027030209e425286870992226c24f8067806a05646574039814e033403380890b061204008806b0092398c01c84971d7a4c54428885710a6138c12b885f10e21e942f5807f0c8e3dcc39587050eae1d6427a84d5257101e6008807880cf0334008806700d50336044848100ae03342c182950bd60a040ce8820819b02249ed808f015f11c402485d3002201ac77f8ca3194e292475e8087015d02fe0ff81f30afd029e008806b00923bb46f6408980220a82024c01100123d9c02480111ad5012606780bf002201ac144824b0092069a033c0cd1cc5012605f8c6b00ce004403582890112034c2428019014e0122069c4850032092c00f811902fd0226233824b0bca007c008806b05121ba401280ed0ad20ef2033c467028a034c00f801100d63dac7b88eff2616022442c8f732256019c1418f5681a7121400c84dd2a9a119c125801f002201ac14493db01da13a422d81a300223d5c7b8942d1ee50336a258f70817f004405f80cc819f00447b740cd802237b400880cd08e23dc2066c011050d)))) (q (q (ReplayFast.packedGroup 6 0x7c00880130012001c00a81e5095a003c71881a902e1003e000801f000a004c00a800902a2003a00ac0090022004c0028001003e011a001c0050006000400f85f1002200946df920d0139004e0018001003e00147374007800a002c0018001003e004470d829f1fbd00160038471000a00bc98080070022004c03680148027001c23894c10081001e0038043000e11c400980190516002c008848503c201b4011853708762f8467985af096a124c429885b00662b8408a808e8033001c2388013003200740048039001d0076249885110be002425695651b990066008800700da012a009c011000e00045408dec801f002c008848503c200042f88c6b004d001e003800f002600a40cc853700160004008803d08762f8432a8e9f0465003e003800f005200440cc800b000200f4028843b01fa120400e81e109823a7c0008467002200c400585f118d6092c92281210032068c178850f045d00f600480031cc900a600180070332002c00880d10012007421d8db4801f000c007847100160004008928b0432002424793391b6a214c014848115c2216c0f08115096a023a003c0070027000c0008011251636ba007c471000600040088db32516008c729848f10a2213c42c885f10d244ac0078e8900c638fa007c47100060044000848f10a2217c00580091d0a119c0188c6f0be231ac240803d03c213048599245003202940a1806e80170114009800b002201b4a8d80150021002e005800e808f2a0471140458016004c000801f008637e2012c01100da008c000801f1502379a009c00b0002007c0018e6e801711c40058005002600bc9808011051200560118ac0802700440098025000a000454082d32615004e0058025000a0a24238801300023a7c001848d10a2217c0048045002a063a022d3611c8100e6aa68c54804b002c14480078022008c0008ddb1502000c7274005804a00e40058471092621443d587c510be328c65381532602514c00280071d7a03dcab2955123d2096c0b384af09522d0437585d924c100e600880490015009600880011bda2a04020400b88e200e400580d7000200440228a81004a37a2022c0250006397a021c00115020042020c0031cc500e603c802580160044000928b00da11c4a608013800636ba005c0110622000e00580030002007c132400b801611cc249884f2076004c9af9054803b0aec00040138026000c6148eb8802b0004240801909d2119c01280110062482c1258051036e17c4635801f02fe07742b4941b0d1210e4038850f0a3a146c04a833f053a1c5c03240138006004c23980d70015004e008800125160adc001400b85c6000e00195bb00163bfa007c07d0001002e0018473001653047b58495041a213a005c0032b76002c2398011004632a47b98ebd00b605f47ab400b8022008c0008659080214cc68880010022008c12280cb0be231ac0e94003801e000c00580131dfd003e001800b002200049458dda801700440008023048a004400080232516002c239848d10a220c46f9885f0822032c0428c4726c604a4a5c84ad0c3a050c21086ff032e07542a88c3b0a69002e008800100464a2c00f8e1b2616213c4348e150016387409c8dca801700040088023048a4a2c70a8c51019617c4635801f0cb2100497282c9042a083c136900d2072002c0ad80da8017000400f8e1b2616214442f8011058600cc06c80f101d6129c8ef40038022000c0288481036e002c21d81e1086a13042c0800f003a376c00880150001007600085f118d6007c0088f291bbe00c4233824b248a0064090803d0346050c26e85a30d123cac052942d0e3a3c5a007c4810022014421d84350b0e06dc00085f118d6008c06582190cae02041f5826d0595002e00880030002002c0078ddb002b4a2c009c001003e3bec0f88f0a801f000c77f800b8022014424081b70046016c239800b00220004011928b01c5002e008800100464a2c00580891c11002e008800100464a2c23980cb00a212040db85f118d60914019812900d2480c485820f1b960164185817d07d609b470e86590591000e0ec80030022008c10c80cb10660074027804d0022008c0008657106e032c2f28245240e550c1de826d0ce9000e0088023019610f400a80010022008c945814700220004011928b05450006000801105fe000c000801100160a2403f400b8016004400082ff0007000c000800d817a3b1a005c0110006315c006823f00160036000801100463c4a005c00100223c240b58df680073dbc000c0010006010400540018006002c000803b0071002e0058055000606ec005c00106220042000c003000211cc0e4801100020a240118473000608eca638efe8003000cadd8f470006028411f800b001a000c00081171ed50006001800d0016004477f80cb001e0fd423980111ed61254a62884f000240ec02b400f9eae055c7b5400b801a08d47b5849510a2213c3e2903b1d7a13940bb8113241e3dc4005956921e50036006801300050036021800d1dfe003c0018473008e31a2021c00d00060f340078eff002711cc9ba884f2076150c00092d91d79003e0088051090206dc02d400d80123d2400180a1047e0a82001c0030026003402180110012315c0078495109e011400884110ba6295418440438012010a022c2611cdd003e008800f001a) (ReplayFast.packedGroup 5 0x60c0c4803302960442014c07b088a00a2012c4e3029e4a72011c00d00460a2404a4023801a003c0ef802e8037008c02e800f001a028401f8041006e0094026804f00aa011c048805108fa13949d493eb0f6e1eec02b885f10de120c00d85830bd62cc485c850b094e12d4395806720420392012c03f001e008c0208037004a0064382802d095a218a020c00d0ca2032402091c5048643cc00b809b1c5206ca020c073001900fe011805d088a00a400781df001900a6206822100be2d3c5f180268047003c0148005001a008c0628ae68053002404280a300b6018c014808f00860104256847d09be05dc1758555015220bc41a85d50bae40ec81b886920ba1424285861d1662084c25b86450e16043c01f40a3801e00340ef8022805f008c017400f801e009a03bc15b2675003e03a8003001e568400e400f8006028411f8026801b001c02280bd004d0026004800708fe01dc01384ad001a092c3e98143001e0112006c027001a000c0518044801f05942719565014a2172006c027001a0f94007407780ea009c2e9847f095a01dc022409787ca009a006c09d001a11fc04b811d0266011204bc009000d00360068003000a02ac063812d01164a2c23f808500ea00cc2e98096814b40dca0580a6801b009c002800900064a2c063812d0116001c0aa80af001901de0a4816510d65592035c07700fd00260048cbf01490026013800900d63e54002406b814a02cc831806a8167009c23f80850822174c05992bd105e202c271804481670014004c009014900de00f8036807f11f401f40ab818e2132054c4111005029e81d90370156038409e40a580060276022814d117e009a04bc25d00890256011800480ef01dc091805a800300040ca405f8002017a049c0012a610246000937e811f0004619408d80024062045c0011eb502260008e2c810f0004715408180023cea03fc0011a4901f60008de280f300046e740778002368203ac0011f0901c60008ffe80df0004807406b80023eba034c0011f4101960008e2680c700046ce405b8002362a02cc0011fcd015e0008fd680ab00047f1405180023faa027c00119cd01360008ce8809700047f440498002368a023c0011dc101160008ec0808700046a740418002367a01ec001200100e60008d94806700047ba40318002387a017c0011af900a60008c34804f00047b4402580023e0200ec0011e9500660008f88802b00047c34013800232d2008c0011c25003e0008e0080170004733400982d6008a003c0011e0500160008d6e800737c4000c0010006546c005800500d5000e008801300da008c55e800180060664002800b0002)) (q (ReplayFast.packedGroup 4 0x52007c00100da003c00d807c801f00040368677001e00440098015809231cc01c401380564bc43d688bf0f4a3f4c02b401181320202007c00f000b01b4002400f800200ac33b845d06ba0ce40b180610f521ebc81b87d52346336c7584001800201b4035800f00b2012c00885d3010609bc8ba812700ae1f1c02a400f80da01ac95e882f04de45d40938093001e021c04485d30031003e20880830076003c04640018002093c1fa80c300da03e45ba8b130cf6195c0108017269e01dc111400180da004c035826f22ea049c416808b0002024c95980590096004402380570ba6020c12e40138186027a006c013002a003400380971d3e000a00dc07f002212b495e883520ba0b42006c015003a003400d8a810005006e00380270116001418190052579006603c8031015a0192009c0130029003e41d882d1016174c007806e802b014c01340138026027458580028027004c0458053009601a402c8a610e1a011c44c84e3029e44f2009c00d1956000a006c08b003a3cb401340098012005400f800c801f5264038400d80ea008c006808b004e1c340128044801b009c011805d001a003c00d8159006a337c243802d095a4af40148013008a20bc41a883909c641743d38b2322ee006408a85330e760fe43278f1d0282074485b87190da2) (q (ReplayFast.packedGroup 1 0x2400f800b001a466c0068001001e001c0028011002600ac97887ad0f4a3f4c082803c800f01f404380b101110016006800518f20004003401380da) (ReplayFast.packedGroup 0 0x9c000800500a6000400180750076009a001c00323360016004800a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34055 : (runProg 6 (evenMask 217) (s34055,get4 s34055 0) p34055).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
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
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3946 := (m.poolC true [47] [4, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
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
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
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
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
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
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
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
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [58] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 53] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 53] [58] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6239 := (m.poolC false [12, 17] [58] 0 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 54] [58] 0 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h18 h36 h38 h44 h46 h48 h56 h74 h77 h82 h85 h98 h104 h108 h110
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s34055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,(R Z7774 u104 104),(R u1 Z3 1)⟩,⟨Z996,Z4684,Z996,Z996⟩,⟨Z1652,(R Z5844 u48 48),Z1652,Z1652⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6974 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨Z193,Z3784,Z193,Z193⟩,⟨(R u85 Z1190 85),(R (R Z4888 u8 8) u48 48),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u101 Z1995 101),(R (R (R Z6238 u18 18) u77 77) u82 82),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2941 121),Z7124,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4040 u8 8),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z5178,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2394,(R Z6614 u104 104),Z2394,Z2394⟩,⟨Z3160,(R (R Z7402 u18 18) u82 82),Z3160,Z3160⟩⟩,⟨⟨Z755,Z4412,Z755,Z755⟩,⟨Z1538,(R (R Z5490 u48 48) u56 56),Z1538,Z1538⟩,⟨Z2623,(R Z6829 u98 98),Z2623,Z2623⟩,⟨Z3309,(R (R (R Z7541 u18 18) u82 82) u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1038 u82 82),(R Z4754 u8 8),(R Z1038 u82 82),(R Z1038 u82 82)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5871 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2821,Z7006,Z2821,Z2821⟩⟩,⟨⟨Z300,Z3823,Z300,Z300⟩,⟨Z1231,(R Z4992 u36 36),Z1231,Z1231⟩,⟨(R u121 Z2096 121),(R (R Z6358 u18 18) u82 82),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2973 121),(R Z7149 u104 104),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R Z586 u10 10),Z4148,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u27 Z1404 27),(R (R Z5270 u36 36) u48 48),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2425,Z6720,Z2425,Z2425⟩,⟨Z3206,(R (R Z7445 u98 98) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z789,Z4504,Z789,Z789⟩,⟨(R u27 Z1554 27),(R Z5633 u48 48),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R Z2673 u36 36) u56 56),(R Z6860 u104 104),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3351,(R (R Z7644 u98 98) u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3647,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1123 85),(R (R Z4792 u8 8) u48 48),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z6045 u18 18) u82 82),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2855,(R Z7059 u77 77),Z2855,Z2855⟩⟩,⟨⟨Z385,Z3868,Z385,Z385⟩,⟨Z1247,(R Z5078 u36 36),Z1247,Z1247⟩,⟨Z2207,(R (R Z6389 u18 18) u82 82),Z2207,Z2207⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R (R Z7312 u18 18) u77 77) u82 82) u104 104),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z644,Z4248,Z644,Z644⟩,⟨(R u85 Z1475 85),Z5352,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u57 Z2493 57),Z6746,(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3257,Z7485,Z3257,Z3257⟩⟩,⟨⟨Z818,(R Z4568 u36 36),Z818,Z818⟩,⟨(R u91 Z1592 91),Z5705,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2691,Z6900,Z2691,Z2691⟩,⟨Z3437,Z7700,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3745,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1167,(R Z4856 u8 8),Z1167,Z1167⟩,⟨(R u101 Z1899 101),(R (R Z6114 u18 18) u82 82),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2909 u104 104),(R (R Z7084 u18 18) u82 82),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u74 Z496 74),(R Z3988 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1329 u18 18),(R Z5134 u56 56),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u46 (R u37 Z2284 37) 46),Z6524,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,⟨(R u57 Z3110 57),(R (R (R Z7354 u77 77) u98 98) u104 104),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R (R Z721 u77 77) u110 110),Z4312,(R (R Z721 u77 77) u110 110),(R (R Z721 u77 77) u110 110)⟩,⟨Z1515,(R Z5408 u56 56),Z1515,Z1515⟩,⟨(R Z2567 u18 18),Z6790,(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3292,(R (R Z7519 u18 18) u82 82),Z3292,Z3292⟩⟩,⟨⟨(R u27 Z938 27),(R Z4636 u56 56),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1629,(R (R (R Z5770 u36 36) u48 48) u56 56),Z1629,Z1629⟩,⟨(R u101 Z2732 101),Z6937,(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3512,(R Z7740 u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3574,Z7791,(R u1 Z8 1)⟩,⟨Z1009,Z4700,Z1009,Z1009⟩,⟨Z1656,(R Z5850 u48 48),Z1656,Z1656⟩,⟨Z2794,(R Z6982 u98 98),Z2794,Z2794⟩⟩,⟨⟨Z247,Z3795,Z247,Z247⟩,⟨Z1201,(R (R Z4894 u8 8) u56 56),Z1201,Z1201⟩,⟨(R u101 Z1999 101),(R (R Z6254 u77 77) u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2945 121),(R Z7132 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4060,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1392 91),(R Z5188 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2404 u48 48),(R Z6619 u104 104),(R Z2404 u48 48),(R Z2404 u48 48)⟩,⟨(R u46 Z3174 46),(R (R Z7408 u18 18) u82 82),(R u46 Z3174 46),(R u46 Z3174 46)⟩⟩,⟨⟨Z760,(R Z4444 u48 48),Z760,Z760⟩,⟨Z1542,Z5506,Z1542,Z1542⟩,⟨Z2639,Z6837,Z2639,Z2639⟩,⟨Z3313,(R (R (R Z7545 u18 18) u82 82) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,⟨(R u85 Z1070 85),(R (R Z4758 u8 8) u36 36),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1765,(R Z5966 u77 77),Z1765,Z1765⟩,⟨(R Z2830 u56 56),(R Z7012 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z324 u8 8),Z3835,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1235,(R Z5037 u48 48),Z1235,Z1235⟩,⟨(R u46 (R u44 Z2118 44) 46),(R (R (R Z6364 u18 18) u82 82) u98 98),(R u46 (R u44 Z2118 44) 46),(R u46 (R u44 Z2118 44) 46)⟩,⟨(R u121 Z2977 121),Z7168,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z602 74),Z4172,(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u91 Z1424 91),(R Z5293 u48 48),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z6728,Z2430,Z2430⟩,⟨(R Z3210 u110 110),(R Z7451 u98 98),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R (R Z802 u8 8) u48 48),Z4520,(R (R Z802 u8 8) u48 48),(R (R Z802 u8 8) u48 48)⟩,⟨(R u27 Z1564 27),Z5650,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2677,Z6881,Z2677,Z2677⟩,⟨Z3372,(R Z7650 u98 98),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3665,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u85 Z1130 85),(R Z4802 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u37 Z1880 37),Z6058,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2886,(R Z7065 u77 77),Z2886,Z2886⟩⟩,⟨⟨Z393,Z3880,Z393,Z393⟩,⟨Z1251,Z5086,Z1251,Z1251⟩,⟨(R Z2219 u108 108),(R (R Z6394 u18 18) u82 82),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u44 Z3069 44),(R (R (R Z7318 u18 18) u77 77) u82 82),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u46 Z675 46),Z4268,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1501,(R Z5363 u36 36),Z1501,Z1501⟩,⟨(R u121 Z2519 121),(R Z6768 u77 77),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3262,(R (R Z7503 u18 18) u82 82),Z3262,Z3262⟩⟩,⟨⟨Z822,(R Z4584 u36 36),Z822,Z822⟩,⟨Z1606,Z5730,Z1606,Z1606⟩,⟨Z2695,(R Z6921 u77 77),Z2695,Z2695⟩,⟨Z3460,Z7704,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z176,Z3750,Z176,Z176⟩,⟨Z1173,(R (R Z4862 u8 8) u36 36),Z1173,Z1173⟩,⟨(R (R (R Z1957 u98 98) u104 104) u110 110),Z6128,(R (R (R Z1957 u98 98) u104 104) u110 110),(R (R (R Z1957 u98 98) u104 104) u110 110)⟩,⟨(R u57 Z2929 57),(R (R Z7090 u18 18) u82 82),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4004 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u74 Z1345 74),(R Z5138 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R u101 Z2313 101),(R (R Z6540 u98 98) u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z3118 57),(R (R Z7361 u77 77) u98 98),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z728,Z4352,Z728,Z728⟩,⟨Z1520,(R Z5413 u56 56),Z1520,Z1520⟩,⟨(R (R Z2590 u82 82) u98 98),(R (R Z6795 u18 18) u82 82),(R (R Z2590 u82 82) u98 98),(R (R Z2590 u82 82) u98 98)⟩,⟨Z3296,(R (R (R (R Z7523 u18 18) u82 82) u98 98) u104 104),Z3296,Z3296⟩⟩,⟨⟨(R u91 Z964 91),(R Z4652 u48 48),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1636,(R Z5776 u36 36),Z1636,Z1636⟩,⟨(R u101 Z2740 101),(R (R Z6947 u18 18) u82 82),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3536,(R (R Z7746 u98 98) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7810 u104 104),(R u1 Z18 1)⟩,⟨Z1022,(R Z4716 u56 56),Z1022,Z1022⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5854,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2801,(R Z6992 u98 98),Z2801,Z2801⟩⟩,⟨⟨(R Z272 u38 38),Z3809,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1212,(R (R Z4900 u8 8) u56 56),Z1212,Z1212⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R Z6295 u18 18) u82 82),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),(R Z7136 u98 98),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4096 u48 48),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1396 27),(R Z5201 u48 48),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z6695,Z2411,Z2411⟩,⟨Z3186,(R Z7426 u104 104),Z3186,Z3186⟩⟩,⟨⟨(R Z772 u77 77),Z4460,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨Z1546,Z5527,Z1546,Z1546⟩,⟨Z2646,(R Z6846 u98 98),Z2646,Z2646⟩,⟨Z3317,(R (R Z7561 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3633,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4765 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨Z1799,Z5994,Z1799,Z1799⟩,⟨Z2836,Z7029,Z2836,Z2836⟩⟩,⟨⟨(R Z348 u69 69),Z3854,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1239,(R Z5043 u56 56),Z1239,Z1239⟩,⟨(R u46 Z2134 46),(R (R (R Z6370 u18 18) u82 82) u104 104),(R u46 Z2134 46),(R u46 Z2134 46)⟩,⟨(R u121 Z2981 121),(R (R (R Z7293 u18 18) u77 77) u82 82),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4188,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1428 91),(R Z5308 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,Z6733,Z2434,Z2434⟩,⟨Z3220,Z7459,Z3220,Z3220⟩⟩,⟨⟨Z809,Z4536,Z809,Z809⟩,⟨(R u27 Z1571 27),(R Z5680 u48 48),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2681,Z6889,Z2681,Z2681⟩,⟨Z3378,Z7678,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3690,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,(R Z4838 u8 8),Z1137,Z1137⟩,⟨(R u101 Z1889 101),(R Z6064 u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2892,Z7071,Z2892,Z2892⟩⟩,⟨⟨(R Z403 u104 104),Z3884,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5105 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u44 Z2227 44),(R (R Z6400 u18 18) u82 82),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z3096,(R (R Z7335 u77 77) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z685,Z4284,Z685,Z685⟩,⟨Z1506,(R Z5377 u36 36),Z1506,Z1506⟩,⟨Z2541,(R Z6774 u77 77),Z2541,Z2541⟩,⟨Z3268,(R (R Z7509 u18 18) u82 82),Z3268,Z3268⟩⟩,⟨⟨Z826,Z4604,Z826,Z826⟩,⟨Z1618,(R Z5737 u48 48),Z1618,Z1618⟩,⟨Z2700,(R Z6927 u77 77),Z2700,Z2700⟩,⟨Z3469,(R Z7710 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z185,Z3756,Z185,Z185⟩,⟨(R u85 Z1178 85),(R (R Z4872 u8 8) u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u37 Z1961 37),(R Z6138 u104 104),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2933 121),(R (R Z7094 u18 18) u82 82),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4016 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨(R u91 Z1378 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 Z2339 46),(R Z6556 u98 98),(R u46 Z2339 46),(R u46 Z2339 46)⟩,⟨(R u121 Z3137 121),(R (R Z7374 u77 77) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z735,Z4368,Z735,Z735⟩,⟨Z1529,(R Z5460 u56 56),Z1529,Z1529⟩,⟨Z2594,(R (R Z6801 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3300,(R (R (R Z7529 u18 18) u82 82) u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z973 91),(R (R Z4660 u48 48) u56 56),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,(R (R Z5784 u36 36) u56 56),Z1643,Z1643⟩,⟨Z2753,(R (R (R Z6951 u18 18) u82 82) u104 104),Z2753,Z2753⟩,⟨Z3542,(R Z7761 u98 98),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3594,(R Z7815 u104 104),(R u65 Z23 65)⟩,⟨Z1034,Z4732,Z1034,Z1034⟩,⟨(R u101 (R u65 Z1698 65) 101),(R Z5863 u56 56),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2805,(R Z6998 u98 98),Z2805,Z2805⟩⟩,⟨⟨(R Z295 u69 69),Z3814,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1227 u8 8) u56 56),Z4960,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u57 Z2067 57),Z6338,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2953 57),Z7143,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4116,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u27 Z1400 27),(R Z5240 u48 48),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2418,Z6713,Z2418,Z2418⟩,⟨Z3197,Z7435,Z3197,Z3197⟩⟩,⟨⟨Z777,Z4484,Z777,Z777⟩,⟨Z1550,(R Z5591 u48 48),Z1550,Z1550⟩,⟨Z2656,Z6854,Z2656,Z2656⟩,⟨Z3327,(R (R Z7565 u18 18) u82 82),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3641,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1110,(R Z4786 u8 8),Z1110,Z1110⟩,⟨Z1817,(R Z6038 u77 77),Z1817,Z1817⟩,⟨Z2841,(R Z7053 u77 77),Z2841,Z2841⟩⟩,⟨⟨Z380,Z3861,Z380,Z380⟩,⟨Z1243,(R Z5066 u48 48),Z1243,Z1243⟩,⟨(R u44 Z2172 44),(R (R Z6385 u18 18) u82 82),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7308 u18 18) u77 77) u82 82),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z625,(R Z4228 u48 48),Z625,Z625⟩,⟨Z1447,(R Z5323 u56 56),Z1447,Z1447⟩,⟨(R (R Z2485 u104 104) u110 110),(R Z6738 u98 98),(R (R Z2485 u104 104) u110 110),(R (R Z2485 u104 104) u110 110)⟩,⟨Z3240,(R Z7465 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z813,Z4552,Z813,Z813⟩,⟨(R u91 Z1585 91),Z5693,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2687,Z6896,Z2687,Z2687⟩,⟨Z3385,(R Z7694 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3696,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1154,(R (R Z4852 u8 8) u48 48),Z1154,Z1154⟩,⟨(R u101 Z1894 101),(R Z6108 u77 77),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2900,Z7078,Z2900,Z2900⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z3958 u56 56),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5128 u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R u44 (R Z2245 u36 36) 44) u48 48),(R Z6496 u98 98),(R (R u44 (R Z2245 u36 36) 44) u48 48),(R (R u44 (R Z2245 u36 36) 44) u48 48)⟩,⟨(R Z3102 u108 108),(R (R Z7345 u77 77) u104 104),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z708 74),(R Z4299 u56 56),(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1510,(R Z5398 u48 48),Z1510,Z1510⟩,⟨Z2562,(R (R Z6779 u18 18) u82 82),Z2562,Z2562⟩,⟨(R (R Z3288 u48 48) u56 56),(R (R Z7513 u18 18) u82 82),(R (R Z3288 u48 48) u56 56),(R (R Z3288 u48 48) u56 56)⟩⟩,⟨⟨(R (R Z852 u18 18) u21 21),Z4620,(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨Z1624,(R Z5749 u56 56),Z1624,Z1624⟩,⟨(R u37 Z2712 37),(R Z6931 u77 77),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3475,(R Z7736 u98 98),Z3475,Z3475⟩⟩⟩,⟨⟨⟨Z189,Z3776,Z189,Z189⟩,⟨(R u85 Z1186 85),(R (R Z4884 u8 8) u48 48),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u37 Z1971 37),Z6158,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2937 121),Z7116,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4032 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1382 91),(R Z5165 u48 48),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R (R u46 (R Z2353 u38 38) 46) u48 48),(R Z6566 u98 98),(R (R u46 (R Z2353 u38 38) 46) u48 48),(R (R u46 (R Z2353 u38 38) 46) u48 48)⟩,⟨(R u121 Z3144 121),(R Z7396 u77 77),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,(R Z4396 u48 48),Z744,Z744⟩,⟨Z1533,(R Z5470 u36 36),Z1533,Z1533⟩,⟨Z2606,(R (R Z6805 u18 18) u82 82),Z2606,Z2606⟩,⟨Z3305,(R (R Z7535 u18 18) u82 82),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z982 91),(R Z4668 u48 48),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1648,(R Z5812 u56 56),Z1648,Z1648⟩,⟨Z2771,(R (R Z6957 u18 18) u82 82),Z2771,Z2771⟩,⟨Z3551,(R Z7767 u98 98),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R Z7775 u104 104),(R u1 Z4 1)⟩,⟨Z999,Z4688,Z999,Z999⟩,⟨Z1653,(R (R Z5847 u48 48) u56 56),Z1653,Z1653⟩,⟨Z2790,Z6977,Z2790,Z2790⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3786,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1193,(R (R Z4890 u8 8) u56 56),Z1193,Z1193⟩,⟨(R u101 Z1996 101),(R (R (R Z6239 u18 18) u77 77) u82 82),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2942 121),Z7125,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4044 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u91 Z1388 91),Z5180,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2398,(R Z6616 u104 104),Z2398,Z2398⟩,⟨(R u46 Z3166 46),(R (R (R Z7403 u18 18) u82 82) u104 104),(R u46 Z3166 46),(R u46 Z3166 46)⟩⟩,⟨⟨Z757,Z4416,Z757,Z757⟩,⟨Z1539,(R Z5493 u48 48),Z1539,Z1539⟩,⟨Z2626,Z6830,Z2626,Z2626⟩,⟨Z3310,(R (R (R Z7542 u18 18) u82 82) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u82 82),(R Z4755 u8 8),(R Z1039 u82 82),(R Z1039 u82 82)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5942,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2824,Z7007,Z2824,Z2824⟩⟩,⟨⟨(R Z321 u8 8),Z3824,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1232,(R Z4995 u48 48),Z1232,Z1232⟩,⟨(R u121 Z2102 121),(R (R (R Z6361 u18 18) u82 82) u98 98),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2974 121),Z7164,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z592 74),(R Z4152 u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u91 Z1421 91),(R Z5281 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2427,Z6722,Z2427,Z2427⟩,⟨(R Z3207 u110 110),(R Z7448 u98 98),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z798 u8 8),Z4508,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1558 27),(R Z5635 u48 48),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2674,(R Z6861 u104 104),Z2674,Z2674⟩,⟨Z3352,(R Z7647 u98 98),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3651,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u85 Z1124 85),(R Z4793 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R Z6046 u18 18) u82 82),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2856,(R (R Z7060 u77 77) u104 104),Z2856,Z2856⟩⟩,⟨⟨Z387,Z3874,Z387,Z387⟩,⟨Z1248,Z5083,Z1248,Z1248⟩,⟨Z2211,(R (R Z6390 u18 18) u82 82),Z2211,Z2211⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7315 u18 18) u77 77) u82 82),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z671,Z4252,Z671,Z671⟩,⟨(R u85 Z1482 85),(R Z5356 u48 48),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u57 Z2497 57),Z6747,(R u57 Z2497 57),(R u57 Z2497 57)⟩,⟨Z3258,Z7488,Z3258,Z3258⟩⟩,⟨⟨Z819,(R Z4572 u36 36),Z819,Z819⟩,⟨(R u91 Z1596 91),(R (R Z5710 u36 36) u48 48),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2692,(R Z6917 u77 77),Z2692,Z2692⟩,⟨Z3441,Z7701,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3746,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1168,(R Z4857 u8 8),Z1168,Z1168⟩,⟨(R u101 Z1901 101),(R (R Z6115 u18 18) u82 82),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2910 u104 104),(R (R (R Z7085 u18 18) u82 82) u98 98),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u74 Z497 74),(R Z3992 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1330 u10 10),Z5135,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6534 u98 98),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,⟨(R u57 Z3112 57),(R (R Z7357 u77 77) u98 98),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z724,Z4328,Z724,Z724⟩,⟨Z1516,Z5410,Z1516,Z1516⟩,⟨Z2568,Z6791,Z2568,Z2568⟩,⟨Z3293,(R (R Z7520 u18 18) u82 82),Z3293,Z3293⟩⟩,⟨⟨(R u27 Z941 27),Z4640,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1631,(R (R Z5772 u36 36) u48 48),Z1631,Z1631⟩,⟨(R u101 Z2734 101),(R Z6938 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3515,(R (R Z7743 u98 98) u104 104),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3575,Z7794,(R u1 Z9 1)⟩,⟨(R Z1011 u18 18),Z4704,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨Z1657,(R Z5851 u48 48),Z1657,Z1657⟩,⟨Z2795,Z6983,Z2795,Z2795⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3799,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1202,(R Z4895 u8 8),Z1202,Z1202⟩,⟨(R u101 Z2000 101),(R Z6276 u77 77),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2946,(R Z7133 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u91 Z550 91),Z4076,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1393 91),(R Z5189 u56 56),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2406 u48 48),(R Z6620 u104 104),(R Z2406 u48 48),(R Z2406 u48 48)⟩,⟨(R u46 Z3175 46),(R (R Z7409 u18 18) u82 82),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨Z768,Z4448,Z768,Z768⟩,⟨Z1543,(R Z5514 u48 48),Z1543,Z1543⟩,⟨Z2641,(R (R Z6840 u98 98) u104 104),Z2641,Z2641⟩,⟨Z3314,(R (R Z7557 u18 18) u82 82),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R (R Z4761 u8 8) u48 48),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1786 u36 36),(R (R Z5974 u18 18) u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2831 u56 56),(R Z7013 u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z326,Z3837,Z326,Z326⟩,⟨Z1236,(R (R Z5038 u48 48) u56 56),Z1236,Z1236⟩,⟨(R u46 Z2122 46),(R (R Z6366 u18 18) u82 82),(R u46 Z2122 46),(R u46 Z2122 46)⟩,⟨(R u121 Z2978 121),Z7169,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4176 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u91 Z1425 91),(R Z5295 u48 48),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z6729,Z2431,Z2431⟩,⟨Z3211,(R Z7452 u98 98),Z3211,Z3211⟩⟩,⟨⟨(R (R Z803 u8 8) u48 48),Z4524,(R (R Z803 u8 8) u48 48),(R (R Z803 u8 8) u48 48)⟩,⟨(R u27 Z1565 27),(R Z5659 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2678,Z6882,Z2678,Z2678⟩,⟨Z3373,Z7655,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3666,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1131 85),(R Z4807 u8 8),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u37 Z1881 37),(R Z6061 u98 98),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨Z2887,(R Z7066 u77 77),Z2887,Z2887⟩⟩,⟨⟨Z396,Z3881,Z396,Z396⟩,⟨Z1252,(R Z5092 u36 36),Z1252,Z1252⟩,⟨(R Z2220 u108 108),(R (R Z6395 u18 18) u82 82),(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3070,(R (R (R Z7319 u18 18) u77 77) u82 82),Z3070,Z3070⟩⟩,⟨⟨Z679,Z4272,Z679,Z679⟩,⟨Z1502,(R Z5366 u48 48),Z1502,Z1502⟩,⟨(R u121 Z2523 121),(R (R Z6769 u77 77) u98 98),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3263,(R (R (R Z7504 u18 18) u82 82) u104 104),Z3263,Z3263⟩⟩,⟨⟨Z823,(R Z4588 u36 36),Z823,Z823⟩,⟨Z1608,(R (R Z5734 u48 48) u56 56),Z1608,Z1608⟩,⟨Z2696,(R (R Z6922 u77 77) u98 98),Z2696,Z2696⟩,⟨Z3462,(R Z7707 u104 104),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z182,Z3752,Z182,Z182⟩,⟨(R u85 Z1175 85),(R (R Z4863 u8 8) u36 36),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1958,(R Z6130 u98 98),Z1958,Z1958⟩,⟨(R u121 Z2930 121),(R (R Z7091 u18 18) u82 82),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4005 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨(R u74 Z1352 74),(R Z5144 u56 56),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u101 Z2316 101),(R Z6550 u98 98),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z3123 57),(R Z7365 u77 77),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z729,(R Z4356 u56 56),Z729,Z729⟩,⟨Z1524,(R Z5421 u36 36),Z1524,Z1524⟩,⟨(R (R Z2591 u82 82) u98 98),(R (R (R Z6796 u18 18) u82 82) u98 98),(R (R Z2591 u82 82) u98 98),(R (R Z2591 u82 82) u98 98)⟩,⟨Z3297,(R (R (R Z7526 u18 18) u82 82) u98 98),Z3297,Z3297⟩⟩,⟨⟨(R u91 Z967 91),(R Z4656 u48 48),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1640,(R (R Z5779 u36 36) u56 56),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2742 85) 101),(R (R Z6948 u18 18) u82 82),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3538,(R (R Z7747 u98 98) u104 104),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R Z7811 u104 104),(R u65 Z19 65)⟩,⟨Z1025,(R Z4720 u56 56),Z1025,Z1025⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5855,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2802,(R (R Z6993 u98 98) u104 104),Z2802,Z2802⟩⟩,⟨⟨Z287,Z3810,Z287,Z287⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4914 u48 48),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R Z6296 u18 18) u82 82),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56),(R (R (R (R Z2035 u8 8) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z2950 57),(R Z7137 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z560,Z4104,Z560,Z560⟩,⟨(R u27 Z1397 27),(R Z5215 u48 48),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z6696,Z2414,Z2414⟩,⟨Z3188,Z7431,Z3188,Z3188⟩⟩,⟨⟨(R Z773 u77 77),Z4464,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1547,Z5529,Z1547,Z1547⟩,⟨Z2647,(R Z6847 u98 98),Z2647,Z2647⟩,⟨Z3319,(R (R Z7562 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3635,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4766 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z1813,(R Z5997 u104 104),Z1813,Z1813⟩,⟨Z2837,Z7033,Z2837,Z2837⟩⟩,⟨⟨(R Z349 u69 69),Z3858,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1240,(R Z5051 u56 56),Z1240,Z1240⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z6371 u18 18) u82 82) u104 104),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u121 Z2982 121),(R Z7296 u77 77),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z619,Z4192,Z619,Z619⟩,⟨(R u91 Z1429 91),Z5316,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2471,(R (R Z6734 u18 18) u82 82),Z2471,Z2471⟩,⟨Z3233,Z7460,Z3233,Z3233⟩⟩,⟨⟨Z810,(R Z4540 u56 56),Z810,Z810⟩,⟨(R u27 Z1572 27),(R Z5688 u48 48),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2684,(R Z6891 u98 98),Z2684,Z2684⟩,⟨Z3380,Z7680,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3691,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R (R Z4842 u8 8) u48 48),Z1141,Z1141⟩,⟨(R u101 Z1890 101),Z6066,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2894,(R Z7072 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R Z404 u104 104),Z3886,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5111 u56 56),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u44 Z2233 44),(R Z6456 u98 98),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z3099 u108 108),(R Z7338 u77 77),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u46 Z686 46),(R Z4288 u48 48),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1507,(R (R Z5378 u36 36) u56 56),Z1507,Z1507⟩,⟨Z2547,(R Z6776 u77 77),Z2547,Z2547⟩,⟨Z3271,(R (R Z7510 u18 18) u82 82),Z3271,Z3271⟩⟩,⟨⟨Z828,(R Z4608 u56 56),Z828,Z828⟩,⟨Z1620,(R Z5739 u56 56),Z1620,Z1620⟩,⟨(R u37 Z2703 37),(R Z6928 u77 77),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3470,(R Z7711 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z186,Z3757,Z186,Z186⟩,⟨Z1180,(R (R Z4876 u8 8) u48 48),Z1180,Z1180⟩,⟨(R u37 Z1962 37),Z6154,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2934 121),(R Z7108 u98 98),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4020 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨(R u91 Z1379 91),(R Z5154 u36 36),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2348 46),(R Z6558 u98 98),(R u46 Z2348 46),(R u46 Z2348 46)⟩,⟨(R u121 Z3138 121),(R (R Z7375 u77 77) u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z737,Z4372,Z737,Z737⟩,⟨Z1530,(R Z5467 u36 36),Z1530,Z1530⟩,⟨Z2597,(R (R Z6802 u18 18) u82 82),Z2597,Z2597⟩,⟨Z3302,(R (R (R Z7530 u18 18) u82 82) u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z977 91),(R Z4664 u48 48),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,(R (R Z5785 u36 36) u56 56),Z1644,Z1644⟩,⟨Z2758,(R (R Z6954 u18 18) u82 82),Z2758,Z2758⟩,⟨Z3545,(R Z7764 u98 98),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3595,(R Z7816 u104 104),(R u65 Z25 65)⟩,⟨Z1035,(R (R Z4747 u8 8) u56 56),Z1035,Z1035⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5864 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2806,(R Z6999 u98 98),Z2806,Z2806⟩⟩,⟨⟨(R Z296 u69 69),Z3816,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1228,Z4979,Z1228,Z1228⟩,⟨(R u57 Z2070 57),Z6340,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2954 57),Z7144,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z582,Z4120,Z582,Z582⟩,⟨(R u27 Z1401 27),(R Z5251 u48 48),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2420,(R Z6715 u77 77),Z2420,Z2420⟩,⟨Z3199,Z7440,Z3199,Z3199⟩⟩,⟨⟨Z778,(R Z4488 u48 48),Z778,Z778⟩,⟨Z1551,(R Z5594 u56 56),Z1551,Z1551⟩,⟨Z2662,Z6855,Z2662,Z2662⟩,⟨Z3337,(R (R Z7566 u18 18) u82 82),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3642,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1111,(R Z4787 u8 8),Z1111,Z1111⟩,⟨Z1854,(R Z6040 u77 77),Z1854,Z1854⟩,⟨Z2850,(R (R (R Z7054 u18 18) u77 77) u82 82),Z2850,Z2850⟩⟩,⟨⟨Z381,Z3862,Z381,Z381⟩,⟨Z1244,Z5070,Z1244,Z1244⟩,⟨(R u44 Z2175 44),(R (R Z6386 u18 18) u82 82),(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R (R Z7309 u18 18) u77 77) u82 82),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z640,Z4236,Z640,Z640⟩,⟨(R Z1469 u21 21),Z5328,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R (R Z2486 u104 104) u108 108),Z6739,(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨Z3245,(R Z7466 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z815,(R Z4556 u36 36),Z815,Z815⟩,⟨(R u91 Z1586 91),Z5699,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2688,Z6897,Z2688,Z2688⟩,⟨Z3386,(R Z7695 u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3727,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1155,(R Z4853 u8 8),Z1155,Z1155⟩,⟨(R u101 Z1895 101),Z6110,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2903,Z7079,Z2903,Z2903⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z3976 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5130,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R u44 (R Z2248 u36 36) 44) u48 48),Z6500,(R (R u44 (R Z2248 u36 36) 44) u48 48),(R (R u44 (R Z2248 u36 36) 44) u48 48)⟩,⟨(R Z3103 u108 108),(R Z7349 u77 77),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4300 u56 56),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨Z1511,(R (R Z5399 u48 48) u56 56),Z1511,Z1511⟩,⟨(R Z2563 u18 18),Z6782,(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨(R (R Z3289 u48 48) u56 56),(R (R (R Z7514 u18 18) u82 82) u104 104),(R (R Z3289 u48 48) u56 56),(R (R Z3289 u48 48) u56 56)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4624 u48 48),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1626,Z5750,Z1626,Z1626⟩,⟨(R u37 Z2714 37),(R (R Z6932 u18 18) u82 82),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3483,(R Z7737 u98 98),Z3483,Z3483⟩⟩⟩,⟨⟨⟨Z190,Z3778,Z190,Z190⟩,⟨(R u85 Z1187 85),(R (R (R Z4885 u8 8) u48 48) u56 56),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u37 Z1972 37),Z6159,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2938 121),(R Z7118 u98 98),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4033 u8 8) u56 56),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1383 91),(R Z5173 u48 48),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6590,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,⟨(R u121 Z3150 121),(R (R Z7399 u18 18) u82 82),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z745,Z4400,Z745,Z745⟩,⟨Z1534,(R Z5472 u36 36),Z1534,Z1534⟩,⟨Z2613,(R Z6819 u98 98),Z2613,Z2613⟩,⟨Z3306,(R (R Z7536 u18 18) u82 82),Z3306,Z3306⟩⟩,⟨⟨Z985,(R Z4672 u48 48),Z985,Z985⟩,⟨Z1649,(R Z5813 u56 56),Z1649,Z1649⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6958 u18 18) u82 82),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3563,(R Z7768 u98 98),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,Z7788,(R u1 Z5 1)⟩,⟨Z1007,Z4692,Z1007,Z1007⟩,⟨Z1654,(R (R Z5848 u48 48) u56 56),Z1654,Z1654⟩,⟨Z2792,Z6979,Z2792,Z2792⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3789,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1194,(R Z4891 u8 8),Z1194,Z1194⟩,⟨(R u101 Z1997 101),(R (R (R Z6240 u18 18) u77 77) u82 82),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2943 121),(R Z7128 u98 98),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4048 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1389 91),(R Z5183 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2401,(R Z6617 u104 104),Z2401,Z2401⟩,⟨(R u46 Z3172 46),(R (R Z7406 u18 18) u82 82),(R u46 Z3172 46),(R u46 Z3172 46)⟩⟩,⟨⟨Z758,Z4428,Z758,Z758⟩,⟨Z1540,Z5494,Z1540,Z1540⟩,⟨Z2627,(R Z6831 u104 104),Z2627,Z2627⟩,⟨Z3311,(R (R (R Z7543 u18 18) u82 82) u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1041 u82 82),(R Z4756 u8 8),(R Z1041 u82 82),(R Z1041 u82 82)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5954,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R Z2827 u56 56),Z7008,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3830,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1233,Z4999,Z1233,Z1233⟩,⟨(R u121 Z2106 121),(R (R (R Z6362 u18 18) u82 82) u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2975 121),Z7165,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u74 Z593 74),Z4156,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u91 Z1422 91),(R Z5285 u48 48),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2428,(R Z6723 u104 104),Z2428,Z2428⟩,⟨(R Z3208 u110 110),(R Z7449 u98 98),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R Z799 u8 8) u48 48),Z4512,(R (R Z799 u8 8) u48 48),(R (R Z799 u8 8) u48 48)⟩,⟨(R u27 Z1559 27),(R Z5636 u48 48),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2675,Z6875,Z2675,Z2675⟩,⟨Z3353,(R Z7648 u98 98),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3661,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u85 Z1125 85),(R (R Z4795 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R Z6047 u18 18) u82 82),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2857,(R Z7063 u77 77),Z2857,Z2857⟩⟩,⟨⟨Z390,Z3875,Z390,Z390⟩,⟨Z1249,(R Z5084 u56 56),Z1249,Z1249⟩,⟨Z2214,(R (R Z6391 u18 18) u82 82),Z2214,Z2214⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7316 u18 18) u77 77) u82 82),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z673,Z4256,Z673,Z673⟩,⟨(R Z1496 u77 77),Z5358,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u57 Z2499 57),(R Z6764 u77 77),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3259,(R (R Z7501 u18 18) u82 82),Z3259,Z3259⟩⟩,⟨⟨Z820,(R (R Z4576 u36 36) u56 56),Z820,Z820⟩,⟨(R u91 Z1597 91),(R Z5711 u36 36),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2693,(R (R (R Z6918 u18 18) u77 77) u82 82),Z2693,Z2693⟩,⟨Z3443,Z7702,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3747,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1169 u21 21),(R Z4858 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6116 u18 18) u82 82),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2911 u104 104),(R (R Z7086 u18 18) u82 82),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u74 Z499 74),(R Z3996 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R (R Z1331 u10 10) u18 18),Z5136,(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨(R u37 Z2291 37),(R Z6536 u98 98),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z3116 57),(R (R Z7358 u77 77) u98 98),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨Z726,(R Z4332 u36 36),Z726,Z726⟩,⟨Z1518,Z5411,Z1518,Z1518⟩,⟨Z2578,Z6792,Z2578,Z2578⟩,⟨Z3294,(R (R Z7521 u18 18) u82 82),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z945 27),Z4644,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1634,(R Z5774 u36 36),Z1634,Z1634⟩,⟨(R u101 (R u85 Z2736 85) 101),Z6942,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3527,(R (R Z7744 u98 98) u104 104),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3577,Z7795,(R u1 Z11 1)⟩,⟨(R Z1013 u18 18),Z4708,(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z1658,(R Z5852 u48 48),Z1658,Z1658⟩,⟨Z2797,(R Z6984 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3803,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1203,(R (R Z4898 u8 8) u56 56),Z1203,Z1203⟩,⟨(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R Z6293 u18 18) u82 82),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56),(R (R (R (R Z2032 u36 36) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z2947 57),(R Z7134 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4080,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1394,Z5190,Z1394,Z1394⟩,⟨(R Z2407 u48 48),(R Z6626 u104 104),(R Z2407 u48 48),(R Z2407 u48 48)⟩,⟨(R u46 Z3178 46),(R (R Z7410 u18 18) u82 82),(R u46 Z3178 46),(R u46 Z3178 46)⟩⟩,⟨⟨Z770,Z4452,Z770,Z770⟩,⟨Z1544,(R Z5525 u48 48),Z1544,Z1544⟩,⟨Z2642,(R Z6843 u98 98),Z2642,Z2642⟩,⟨Z3315,(R (R Z7558 u18 18) u82 82),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4762 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R Z1787 u36 36),(R Z5990 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2833,(R Z7014 u104 104),Z2833,Z2833⟩⟩,⟨⟨Z334,Z3839,Z334,Z334⟩,⟨Z1237,(R Z5039 u48 48),Z1237,Z1237⟩,⟨(R u46 (R u44 Z2128 44) 46),(R (R Z6368 u18 18) u82 82),(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,⟨(R u121 Z2979 121),Z7171,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4180,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u91 Z1426 91),(R Z5296 u48 48),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,Z6730,Z2432,Z2432⟩,⟨Z3214,(R Z7453 u104 104),Z3214,Z3214⟩⟩,⟨⟨Z804,(R Z4528 u48 48),Z804,Z804⟩,⟨(R u27 Z1566 27),(R (R Z5665 u36 36) u48 48),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2679,Z6883,Z2679,Z2679⟩,⟨Z3375,(R Z7663 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3670,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,(R Z4827 u8 8),Z1135,Z1135⟩,⟨(R u37 Z1885 37),(R Z6062 u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2889,(R Z7067 u77 77),Z2889,Z2889⟩⟩,⟨⟨(R Z401 u104 104),Z3882,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1253,Z5097,Z1253,Z1253⟩,⟨(R Z2221 u108 108),(R (R Z6396 u18 18) u82 82),(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3074,(R (R Z7333 u77 77) u98 98),Z3074,Z3074⟩⟩,⟨⟨(R u46 Z680 46),(R Z4276 u36 36),(R u46 Z680 46),(R u46 Z680 46)⟩,⟨Z1503,(R (R Z5375 u36 36) u48 48),Z1503,Z1503⟩,⟨(R u121 Z2529 121),(R Z6770 u77 77),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3264,(R (R Z7507 u18 18) u82 82),Z3264,Z3264⟩⟩,⟨⟨Z824,(R Z4596 u48 48),Z824,Z824⟩,⟨Z1609,(R Z5735 u48 48),Z1609,Z1609⟩,⟨Z2697,(R Z6923 u77 77),Z2697,Z2697⟩,⟨Z3463,(R Z7708 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z183,Z3753,Z183,Z183⟩,⟨(R u85 Z1176 85),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u37 Z1959 37),(R Z6131 u98 98),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2931 121),(R (R Z7092 u18 18) u82 82),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4008 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨(R Z1355 u82 82),(R (R Z5150 u36 36) u48 48),(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨(R (R Z2325 u77 77) u110 110),(R Z6552 u98 98),(R (R Z2325 u77 77) u110 110),(R (R Z2325 u77 77) u110 110)⟩,⟨(R u121 Z3132 121),(R Z7367 u77 77),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z733,Z4360,Z733,Z733⟩,⟨Z1527,(R Z5427 u56 56),Z1527,Z1527⟩,⟨(R (R Z2592 u82 82) u98 98),(R (R Z6797 u18 18) u82 82),(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3298,(R (R (R Z7527 u18 18) u82 82) u98 98),Z3298,Z3298⟩⟩,⟨⟨(R u91 Z970 91),(R (R Z4657 u48 48) u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1641,(R Z5780 u36 36),Z1641,Z1641⟩,⟨(R u101 (R u85 Z2745 85) 101),(R (R (R Z6949 u18 18) u82 82) u98 98),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3539,(R Z7759 u98 98),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R Z7812 u104 104),(R u65 Z21 65)⟩,⟨Z1032,Z4724,Z1032,Z1032⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5856,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨Z2803,(R Z6996 u98 98),Z2803,Z2803⟩⟩,⟨⟨Z289,Z3811,Z289,Z289⟩,⟨(R (R Z1225 u8 8) u56 56),Z4918,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),Z6306,(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2036 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R u57 Z2951 57),Z7140,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,(R Z4108 u56 56),Z565,Z565⟩,⟨(R u27 Z1398 27),(R Z5218 u56 56),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,Z6704,Z2415,Z2415⟩,⟨Z3193,Z7432,Z3193,Z3193⟩⟩,⟨⟨(R Z774 u77 77),Z4472,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1548,(R Z5545 u36 36),Z1548,Z1548⟩,⟨Z2649,(R Z6848 u104 104),Z2649,Z2649⟩,⟨Z3322,(R (R Z7563 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3637,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1095,(R Z4767 u8 8),Z1095,Z1095⟩,⟨Z1814,(R Z5999 u104 104),Z1814,Z1814⟩,⟨Z2839,Z7035,Z2839,Z2839⟩⟩,⟨⟨(R Z350 u69 69),Z3859,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1241,Z5061,Z1241,Z1241⟩,⟨Z2170,(R (R (R Z6372 u18 18) u82 82) u104 104),Z2170,Z2170⟩,⟨Z2999,(R (R Z7297 u77 77) u98 98),Z2999,Z2999⟩⟩,⟨⟨Z621,Z4212,Z621,Z621⟩,⟨(R u91 Z1430 91),Z5321,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R (R Z2482 u104 104) u108 108) u110 110),Z6736,(R (R (R Z2482 u104 104) u108 108) u110 110),(R (R (R Z2482 u104 104) u108 108) u110 110)⟩,⟨Z3234,(R Z7463 u104 104),Z3234,Z3234⟩⟩,⟨⟨Z811,Z4544,Z811,Z811⟩,⟨(R u91 Z1580 91),(R Z5690 u48 48),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2685,Z6892,Z2685,Z2685⟩,⟨Z3382,(R Z7688 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3692,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1147 u82 82),(R (R Z4849 u8 8) u36 36),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1891 101),Z6068,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2896,Z7073,Z2896,Z2896⟩⟩,⟨⟨(R Z405 u104 104),Z3891,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5120 u48 48),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u44 Z2239 44),(R Z6493 u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3100,(R (R Z7343 u77 77) u98 98),Z3100,Z3100⟩⟩,⟨⟨(R u46 Z687 46),Z4292,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1508,(R Z5379 u36 36),Z1508,Z1508⟩,⟨Z2553,(R Z6777 u77 77),Z2553,Z2553⟩,⟨Z3277,(R (R Z7511 u18 18) u82 82),Z3277,Z3277⟩⟩,⟨⟨Z829,Z4612,Z829,Z829⟩,⟨Z1621,(R Z5747 u56 56),Z1621,Z1621⟩,⟨(R u37 Z2706 37),(R Z6929 u77 77),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3472,Z7727,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z187,Z187⟩,⟨Z1182,(R (R Z4879 u8 8) u56 56),Z1182,Z1182⟩,⟨(R u37 Z1969 37),Z6156,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2935 121),Z7109,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z511 74),(R (R Z4024 u8 8) u48 48),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨(R u91 Z1380 91),(R Z5155 u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R (R u46 (R Z2350 u38 38) 46) u48 48),(R Z6562 u98 98),(R (R u46 (R Z2350 u38 38) 46) u48 48),(R (R u46 (R Z2350 u38 38) 46) u48 48)⟩,⟨(R u121 Z3142 121),(R (R Z7376 u77 77) u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z738,Z4380,Z738,Z738⟩,⟨Z1531,(R Z5468 u36 36),Z1531,Z1531⟩,⟨Z2600,(R (R Z6803 u18 18) u82 82),Z2600,Z2600⟩,⟨Z3303,(R (R (R Z7531 u18 18) u82 82) u104 104),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z979 91),(R Z4665 u48 48),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1646,(R Z5807 u56 56),Z1646,Z1646⟩,⟨Z2760,(R (R Z6955 u18 18) u82 82),Z2760,Z2760⟩,⟨Z3546,(R Z7765 u98 98),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3596,Z7843,(R u65 Z26 65)⟩,⟨(R Z1036 u82 82),(R Z4751 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5869 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2817,(R Z7000 u98 98),Z2817,Z2817⟩⟩,⟨⟨(R Z297 u69 69),Z3817,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1229,(R Z4984 u48 48),Z1229,Z1229⟩,⟨(R u57 Z2076 57),(R (R Z6354 u18 18) u82 82),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2955 57),(R Z7147 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4128,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u27 Z1402 27),Z5253,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2421,Z6716,Z2421,Z2421⟩,⟨Z3202,Z7441,Z3202,Z3202⟩⟩,⟨⟨Z780,Z4496,Z780,Z780⟩,⟨Z1552,Z5595,Z1552,Z1552⟩,⟨(R (R Z2670 u36 36) u56 56),(R Z6858 u104 104),(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,⟨Z3339,(R Z7633 u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3644,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1115,(R Z4788 u8 8),Z1115,Z1115⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),Z6042,(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2853,(R Z7057 u77 77),Z2853,Z2853⟩⟩,⟨⟨Z382,Z3864,Z382,Z382⟩,⟨Z1245,Z5076,Z1245,Z1245⟩,⟨(R u44 Z2179 44),(R (R Z6387 u18 18) u82 82),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R (R (R Z7310 u18 18) u77 77) u82 82) u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z642,(R Z4240 u56 56),Z642,Z642⟩,⟨Z1470,(R Z5333 u48 48),Z1470,Z1470⟩,⟨(R (R (R Z2487 u104 104) u108 108) u110 110),Z6743,(R (R (R Z2487 u104 104) u108 108) u110 110),(R (R (R Z2487 u104 104) u108 108) u110 110)⟩,⟨Z3247,(R Z7467 u104 104),Z3247,Z3247⟩⟩,⟨⟨Z816,(R Z4560 u36 36),Z816,Z816⟩,⟨(R u91 Z1590 91),Z5700,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2689,Z6898,Z2689,Z2689⟩,⟨Z3388,(R Z7696 u98 98),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3742,Z141,Z141⟩,⟨Z1156,(R Z4854 u8 8),Z1156,Z1156⟩,⟨(R u101 Z1896 101),Z6112,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2906 u104 104),Z7080,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 Z486 74),(R Z3980 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5131 u48 48),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z6518,Z2276,Z2276⟩,⟨Z3105,(R Z7351 u77 77),Z3105,Z3105⟩⟩,⟨⟨Z711,Z4304,Z711,Z711⟩,⟨Z1512,(R Z5401 u48 48),Z1512,Z1512⟩,⟨(R Z2564 u18 18),(R Z6783 u98 98),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨(R (R Z3290 u48 48) u56 56),(R (R Z7517 u18 18) u82 82),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4632,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1627,(R (R Z5754 u36 36) u48 48),Z1627,Z1627⟩,⟨(R Z2722 u21 21),Z6935,(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3508,(R Z7738 u98 98),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z191,Z3780,Z191,Z191⟩,⟨(R u85 Z1188 85),(R (R Z4886 u8 8) u48 48),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u37 Z1973 37),Z6160,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2939 121),Z7119,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z524 27),(R (R Z4035 u8 8) u56 56),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1384 91),(R (R Z5174 u48 48) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R u46 (R Z2355 u38 38) 46) u48 48),Z6592,(R (R u46 (R Z2355 u38 38) 46) u48 48),(R (R u46 (R Z2355 u38 38) 46) u48 48)⟩,⟨Z3155,(R (R Z7400 u18 18) u82 82),Z3155,Z3155⟩⟩,⟨⟨Z747,Z4404,Z747,Z747⟩,⟨Z1536,Z5475,Z1536,Z1536⟩,⟨Z2616,(R Z6821 u104 104),Z2616,Z2616⟩,⟨Z3307,(R (R Z7537 u18 18) u82 82),Z3307,Z3307⟩⟩,⟨⟨Z989,Z4676,Z989,Z989⟩,⟨Z1650,(R (R Z5839 u48 48) u56 56),Z1650,Z1650⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6972 u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3564,(R Z7771 u104 104),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3572,Z7789,(R u1 Z7 1)⟩,⟨Z1008,(R Z4696 u56 56),Z1008,Z1008⟩,⟨Z1655,(R (R Z5849 u48 48) u56 56),Z1655,Z1655⟩,⟨Z2793,Z6980,Z2793,Z2793⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3792,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1199,(R Z4892 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1998 101),(R Z6245 u77 77),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2944 121),(R (R Z7129 u98 98) u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4052,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1391 91),(R Z5187 u56 56),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R Z2403 u48 48),(R Z6618 u104 104),(R Z2403 u48 48),(R Z2403 u48 48)⟩,⟨Z3173,(R (R Z7407 u18 18) u82 82),Z3173,Z3173⟩⟩,⟨⟨Z759,(R Z4432 u36 36),Z759,Z759⟩,⟨Z1541,Z5496,Z1541,Z1541⟩,⟨Z2630,Z6834,Z2630,Z2630⟩,⟨Z3312,(R (R (R Z7544 u18 18) u82 82) u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1069 85),(R Z4757 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1737 u38 38),Z5956,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R Z2829 u56 56),(R Z7011 u104 104),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z323 u8 8),Z3833,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1234,Z5010,Z1234,Z1234⟩,⟨Z2117,(R (R (R Z6363 u18 18) u82 82) u98 98),Z2117,Z2117⟩,⟨(R u121 Z2976 121),Z7167,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z596,(R Z4164 u48 48),Z596,Z596⟩,⟨(R u91 Z1423 91),(R Z5292 u48 48),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,Z6726,Z2429,Z2429⟩,⟨(R Z3209 u110 110),(R Z7450 u98 98),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R Z801 u8 8) u48 48),(R Z4516 u36 36),(R (R Z801 u8 8) u48 48),(R (R Z801 u8 8) u48 48)⟩,⟨(R u27 Z1560 27),(R Z5648 u56 56),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2676,Z6876,Z2676,Z2676⟩,⟨Z3359,(R Z7649 u98 98),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3663,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u85 Z1129 85),(R Z4796 u8 8),(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u37 Z1879 37),(R (R Z6048 u18 18) u82 82),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2858,(R Z7064 u77 77),Z2858,Z2858⟩⟩,⟨⟨Z391,Z3879,Z391,Z391⟩,⟨Z1250,Z5085,Z1250,Z1250⟩,⟨(R Z2217 u108 108),(R (R Z6393 u18 18) u82 82),(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨Z3052,(R (R (R Z7317 u18 18) u77 77) u82 82),Z3052,Z3052⟩⟩,⟨⟨Z674,Z4264,Z674,Z674⟩,⟨Z1500,Z5361,Z1500,Z1500⟩,⟨(R u121 Z2516 121),(R (R (R Z6765 u18 18) u77 77) u82 82),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3260,(R (R (R Z7502 u18 18) u82 82) u98 98),Z3260,Z3260⟩⟩,⟨⟨Z821,(R Z4580 u36 36),Z821,Z821⟩,⟨(R u91 Z1598 91),(R (R Z5713 u36 36) u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2694,(R Z6920 u77 77),Z2694,Z2694⟩,⟨Z3446,Z7703,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z172,Z3749,Z172,Z172⟩,⟨(R Z1170 u21 21),(R (R (R Z4861 u8 8) u36 36) u48 48),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u101 Z1941 101),Z6126,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u57 Z2916 57),(R (R (R Z7087 u18 18) u82 82) u104 104),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4000 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R Z1332 u10 10) u18 18),Z5137,(R (R Z1332 u10 10) u18 18),(R (R Z1332 u10 10) u18 18)⟩,⟨(R u37 Z2296 37),(R (R Z6538 u98 98) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u57 Z3117 57),(R (R Z7360 u77 77) u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z727,(R Z4344 u48 48),Z727,Z727⟩,⟨Z1519,(R Z5412 u56 56),Z1519,Z1519⟩,⟨(R Z2588 u98 98),(R (R Z6794 u18 18) u82 82),(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3295,(R (R (R Z7522 u18 18) u82 82) u98 98),Z3295,Z3295⟩⟩,⟨⟨(R u27 Z954 27),Z4648,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1635,(R (R Z5775 u36 36) u56 56),Z1635,Z1635⟩,⟨(R u101 Z2738 101),Z6944,(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3530,(R (R Z7745 u98 98) u104 104),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3578,(R Z7809 u104 104),(R u1 Z16 1)⟩,⟨Z1021,(R Z4712 u56 56),Z1021,Z1021⟩,⟨Z1659,(R Z5853 u56 56),Z1659,Z1659⟩,⟨Z2800,Z6988,Z2800,Z2800⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3805,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1206,(R (R Z4899 u8 8) u56 56),Z1206,Z1206⟩,⟨(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R Z6294 u18 18) u82 82),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48),(R (R (R (R Z2033 u8 8) u36 36) u38 38) u48 48)⟩,⟨(R u57 Z2948 57),(R Z7135 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4084 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1395 27),Z5196,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,Z6686,Z2409,Z2409⟩,⟨Z3180,(R Z7424 u98 98),Z3180,Z3180⟩⟩,⟨⟨(R Z771 u77 77),(R Z4456 u56 56),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨Z1545,Z5526,Z1545,Z1545⟩,⟨Z2644,(R Z6845 u98 98),Z2644,Z2644⟩,⟨Z3316,(R (R Z7559 u18 18) u82 82),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3632,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R (R Z4764 u8 8) u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1788 u36 36),(R Z5992 u98 98),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2834,(R Z7015 u104 104),Z2834,Z2834⟩⟩,⟨⟨(R Z347 u69 69),Z3841,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1238,(R Z5040 u48 48),Z1238,Z1238⟩,⟨(R u46 (R u44 Z2129 44) 46),(R (R (R Z6369 u18 18) u82 82) u104 104),(R u46 (R u44 Z2129 44) 46),(R u46 (R u44 Z2129 44) 46)⟩,⟨(R u121 Z2980 121),Z7172,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z608,Z4184,Z608,Z608⟩,⟨(R u91 Z1427 91),(R Z5299 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z6732 u77 77),Z2433,Z2433⟩,⟨Z3219,Z7458,Z3219,Z3219⟩⟩,⟨⟨Z807,Z4532,Z807,Z807⟩,⟨(R u27 Z1570 27),(R Z5676 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2680,(R (R Z6887 u18 18) u82 82),Z2680,Z2680⟩,⟨Z3376,(R Z7664 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3689,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,(R (R Z4831 u8 8) u48 48),Z1136,Z1136⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6063 u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2890,(R (R Z7068 u18 18) u82 82),Z2890,Z2890⟩⟩,⟨⟨(R Z402 u104 104),Z3883,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5099,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u44 Z2226 44),(R (R Z6398 u18 18) u82 82),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3089,(R Z7334 u77 77),Z3089,Z3089⟩⟩,⟨⟨(R u46 Z681 46),Z4280,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1504,(R Z5376 u36 36),Z1504,Z1504⟩,⟨Z2537,(R (R Z6771 u77 77) u104 104),Z2537,Z2537⟩,⟨Z3265,(R (R Z7508 u18 18) u82 82),Z3265,Z3265⟩⟩,⟨⟨Z825,Z4600,Z825,Z825⟩,⟨Z1617,(R Z5736 u48 48),Z1617,Z1617⟩,⟨Z2699,(R (R Z6924 u77 77) u104 104),Z2699,Z2699⟩,⟨Z3465,(R Z7709 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z184,Z3754,Z184,Z184⟩,⟨(R u85 Z1177 85),(R (R Z4869 u8 8) u48 48),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u37 Z1960 37),(R Z6132 u98 98),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2932 121),(R (R Z7093 u18 18) u82 82),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z508 74),(R (R Z4012 u8 8) u36 36),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨(R u27 Z1377 27),(R Z5151 u36 36),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 Z2336 46),(R Z6554 u98 98),(R u46 Z2336 46),(R u46 Z2336 46)⟩,⟨(R u121 Z3136 121),(R (R Z7372 u77 77) u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z734,Z4364,Z734,Z734⟩,⟨Z1528,Z5451,Z1528,Z1528⟩,⟨(R (R Z2593 u82 82) u98 98),(R (R (R Z6798 u18 18) u82 82) u104 104),(R (R Z2593 u82 82) u98 98),(R (R Z2593 u82 82) u98 98)⟩,⟨Z3299,(R (R (R Z7528 u18 18) u82 82) u98 98),Z3299,Z3299⟩⟩,⟨⟨(R u91 Z971 91),(R (R Z4659 u48 48) u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,(R (R Z5783 u36 36) u56 56),Z1642,Z1642⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R Z6950 u18 18) u82 82),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3540,(R Z7760 u98 98),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3593,(R Z7813 u104 104),(R u65 Z22 65)⟩,⟨Z1033,Z4728,Z1033,Z1033⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5857 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2804,(R Z6997 u98 98),Z2804,Z2804⟩⟩,⟨⟨(R Z294 u69 69),Z3813,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4930 u48 48),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R Z6310 u98 98),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56),(R (R (R (R (R Z2037 u8 8) u36 36) u38 38) u48 48) u56 56)⟩,⟨(R u57 Z2952 57),Z7142,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u44 Z572 44),Z4112,(R u44 Z572 44),(R u44 Z572 44)⟩,⟨(R u27 Z1399 27),(R Z5228 u48 48),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,Z6710,Z2416,Z2416⟩,⟨Z3195,(R Z7434 u98 98),Z3195,Z3195⟩⟩,⟨⟨(R Z776 u77 77),(R Z4476 u36 36),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨Z1549,(R Z5567 u48 48),Z1549,Z1549⟩,⟨Z2651,Z6853,Z2651,Z2651⟩,⟨Z3326,(R (R Z7564 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z88,Z3639,Z88,Z88⟩,⟨Z1109,(R (R Z4777 u8 8) u48 48),Z1109,Z1109⟩,⟨Z1815,Z6022,Z1815,Z1815⟩,⟨Z2840,Z7036,Z2840,Z2840⟩⟩,⟨⟨(R Z352 u69 69),Z3860,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1242,(R Z5063 u36 36),Z1242,Z1242⟩,⟨(R u44 Z2171 44),(R (R Z6381 u18 18) u82 82),(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7303 u77 77),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z622,(R Z4216 u36 36),Z622,Z622⟩,⟨Z1446,Z5322,Z1446,Z1446⟩,⟨(R (R (R Z2483 u104 104) u108 108) u110 110),Z6737,(R (R (R Z2483 u104 104) u108 108) u110 110),(R (R (R Z2483 u104 104) u108 108) u110 110)⟩,⟨Z3239,(R Z7464 u104 104),Z3239,Z3239⟩⟩,⟨⟨Z812,Z4548,Z812,Z812⟩,⟨(R u91 Z1584 91),(R Z5691 u48 48),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2686,(R Z6893 u104 104),Z2686,Z2686⟩,⟨Z3384,(R Z7693 u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3694,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1148,(R Z4851 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1892 101),Z6094,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2898,(R Z7074 u104 104),Z2898,Z2898⟩⟩,⟨⟨Z406,(R Z3946 u48 48),Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5124,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R u44 (R Z2244 u36 36) 44) u48 48),(R Z6494 u98 98),(R (R u44 (R Z2244 u36 36) 44) u48 48),(R (R u44 (R Z2244 u36 36) 44) u48 48)⟩,⟨(R Z3101 u108 108),(R Z7344 u77 77),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u46 Z691 46),Z4296,(R u46 Z691 46),(R u46 Z691 46)⟩,⟨Z1509,(R Z5386 u56 56),Z1509,Z1509⟩,⟨Z2558,(R Z6778 u77 77),Z2558,Z2558⟩,⟨(R (R Z3285 u48 48) u56 56),(R (R (R Z7512 u18 18) u82 82) u98 98),(R (R Z3285 u48 48) u56 56),(R (R Z3285 u48 48) u56 56)⟩⟩,⟨⟨Z830,Z4616,Z830,Z830⟩,⟨Z1622,(R Z5748 u56 56),Z1622,Z1622⟩,⟨(R u37 Z2708 37),(R Z6930 u77 77),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3473,(R (R Z7733 u98 98) u104 104),Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z188,Z3775,Z188,Z188⟩,⟨Z1184,(R (R Z4883 u8 8) u48 48),Z1184,Z1184⟩,⟨(R u37 Z1970 37),Z6157,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2936 121),Z7115,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z512,(R Z4028 u8 8),Z512,Z512⟩,⟨(R u91 Z1381 91),(R Z5156 u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R (R u46 (R Z2351 u38 38) 46) u48 48),(R Z6564 u98 98),(R (R u46 (R Z2351 u38 38) 46) u48 48),(R (R u46 (R Z2351 u38 38) 46) u48 48)⟩,⟨(R u121 Z3143 121),(R Z7390 u77 77),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z739,(R Z4384 u36 36),Z739,Z739⟩,⟨Z1532,(R (R Z5469 u36 36) u56 56),Z1532,Z1532⟩,⟨Z2604,(R (R Z6804 u18 18) u82 82),Z2604,Z2604⟩,⟨Z3304,(R (R Z7534 u18 18) u82 82),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z980 91),(R Z4667 u48 48),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1647,(R Z5811 u56 56),Z1647,Z1647⟩,⟨Z2762,(R (R Z6956 u18 18) u82 82),Z2762,Z2762⟩,⟨Z3550,(R Z7766 u98 98),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3602,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1037 u82 82),(R Z4752 u8 8),(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z1732,(R Z5870 u56 56),Z1732,Z1732⟩,⟨Z2819,(R Z7001 u104 104),Z2819,Z2819⟩⟩,⟨⟨(R Z298 u69 69),Z3818,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1230,Z4989,Z1230,Z1230⟩,⟨(R u121 Z2093 121),(R (R Z6356 u18 18) u82 82),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u57 Z2956 57),(R Z7148 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u44 Z585 44),Z4140,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u27 Z1403 27),Z5255,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2424,(R (R Z6717 u18 18) u82 82),Z2424,Z2424⟩,⟨(R Z3205 u110 110),(R Z7444 u98 98),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z783,(R Z4500 u56 56),Z783,Z783⟩,⟨Z1553,(R Z5611 u36 36),Z1553,Z1553⟩,⟨(R (R Z2672 u36 36) u56 56),(R Z6859 u104 104),(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,⟨Z3341,(R Z7643 u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1117 u18 18) u21 21),(R (R Z4789 u8 8) u36 36),(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z6044,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2854,(R (R Z7058 u77 77) u98 98),Z2854,Z2854⟩⟩,⟨⟨Z384,Z3866,Z384,Z384⟩,⟨Z1246,Z5077,Z1246,Z1246⟩,⟨Z2188,(R (R Z6388 u18 18) u82 82),Z2188,Z2188⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R (R Z7311 u18 18) u77 77) u82 82),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z643,Z4244,Z643,Z643⟩,⟨(R Z1473 u21 21),Z5341,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u57 Z2490 57),Z6745,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3251,Z7483,Z3251,Z3251⟩⟩,⟨⟨Z817,(R (R Z4564 u36 36) u48 48),Z817,Z817⟩,⟨(R u91 Z1591 91),(R Z5703 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2690,Z6899,Z2690,Z2690⟩,⟨Z3390,(R Z7697 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3743,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1158,(R (R Z4855 u8 8) u56 56),Z1158,Z1158⟩,⟨(R u101 Z1898 101),(R (R Z6113 u18 18) u82 82),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2908 u104 104),(R (R Z7083 u18 18) u82 82),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 Z488 74),(R Z3984 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1307,Z5132,Z1307,Z1307⟩,⟨(R u46 (R u37 Z2278 37) 46),Z6520,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,⟨(R u57 Z3106 57),(R (R Z7353 u77 77) u98 98),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u74 Z714 74),Z4308,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1513,(R Z5404 u56 56),Z1513,Z1513⟩,⟨(R Z2565 u18 18),(R Z6785 u104 104),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3291,(R (R Z7518 u18 18) u82 82),Z3291,Z3291⟩⟩,⟨⟨Z936,(R Z4633 u56 56),Z936,Z936⟩,⟨Z1628,(R (R Z5757 u36 36) u56 56),Z1628,Z1628⟩,⟨(R u101 Z2729 101),(R Z6936 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3509,(R Z7739 u98 98),Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z192,Z3783,Z192,Z192⟩,⟨(R u85 Z1189 85),(R (R Z4887 u8 8) u48 48),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1974 37),(R (R (R Z6237 u18 18) u77 77) u82 82),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2940 121),(R Z7120 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u27 Z529 27),(R (R Z4036 u8 8) u56 56),(R u27 Z529 27),(R u27 Z529 27)⟩,⟨(R u91 Z1385 91),(R Z5176 u48 48),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2382,Z6596,Z2382,Z2382⟩,⟨Z3158,(R (R (R Z7401 u18 18) u82 82) u98 98),Z3158,Z3158⟩⟩,⟨⟨Z749,(R Z4408 u56 56),Z749,Z749⟩,⟨Z1537,(R Z5481 u48 48),Z1537,Z1537⟩,⟨Z2618,Z6826,Z2618,Z2618⟩,⟨Z3308,(R (R Z7538 u18 18) u82 82),Z3308,Z3308⟩⟩,⟨⟨Z995,(R Z4680 u56 56),Z995,Z995⟩,⟨Z1651,(R Z5841 u48 48),Z1651,Z1651⟩,⟨(R (R Z2777 u38 38) u56 56),Z6973,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3566,(R Z7773 u104 104),Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34055 ok34055)
