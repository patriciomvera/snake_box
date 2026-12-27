import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s35539 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473717) (lf 8781532972581023940640) (lf 57349)) (node (lf 15772115117) (lf 1035951072684589152) (lf 15772115117) (lf 15772115117)) (node (lf 16040845519) (lf 9371810779537410097204) (lf 16040845519) (lf 16040845519)) (node (lf 132507057627309) (lf 8707493781512778776584) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 918828892453732493) (lf 3539303) (lf 8560280149878373056580) (lf 918828892453732493)) (node (lf 8855301943827497320616) (lf 131954281414720) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846119067) (lf 1080981572540874836) (lf 16846119067) (lf 16846119067)) (node (lf 1859795) (lf 120955675049996) (lf 1859795) (lf 1859795))) (node (node (lf 33537051025421) (lf 878307490654584856) (lf 33537051025421) (lf 33537051025421)) (node (lf 1126004372998078618) (lf 1080987066072563736) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838173) (lf 1112511163147206668) (lf 8657838173) (lf 8657838173)) (node (lf 70926889361469) (lf 9445723834631716569100) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 106113677893777) (lf 878307492130979886) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933327044768) (lf 8412724190796216795166) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1908841) (lf 135801497763888) (lf 1908841) (lf 1908841)) (node (lf 141304224555201) (lf 15972810822) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8707863089876363362336) (lf 9463472261)) (node (lf 15906218125) (lf 138554572824700) (lf 15906218125) (lf 15906218125)) (node (lf 1744981) (lf 1080987068354265146) (lf 1744981) (lf 1744981)) (node (lf 13503584176538449985582) (lf 6493947543058389352456) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1204243) (lf 3473779) (lf 999920069864292422) (lf 1204243)) (node (lf 1387172460663054386) (lf 1117009265485086804) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 139103322218709) (lf 9298276029010826690656) (lf 139103322218709) (lf 139103322218709)) (node (lf 16712114405) (lf 6493974566855176880140) (lf 16712114405) (lf 16712114405))) (node (node (lf 120957017759884) (lf 954870333855924252) (lf 120957017759884) (lf 120957017759884)) (node (lf 68723839311901) (lf 7084360458003596869660) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589652128) (lf 974908) (lf 140752589652128) (lf 140752589652128)) (node (lf 1153060609606975708) (lf 10335420442) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 15369412777) (lf 1116999922052169780) (lf 15369412777) (lf 15369412777)) (node (lf 7822338331541218279556) (lf 7822257249148155150376) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108608430249) (lf 135802840023108) (lf 128108608430249) (lf 128108608430249)) (node (lf 3514795) (lf 140752387571806) (lf 3514795) (lf 3514795)))) (node (node (node (lf 22541666164741) (lf 3342663) (lf 1044931877553094704) (lf 22541666164741)) (node (lf 131404458762415) (lf 1134992877669023772) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376054855) (lf 9298167925027583557696) (lf 6376054855) (lf 6376054855)) (node (lf 8855513644349823500462) (lf 1044909887320457224) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10671546503) (lf 3539325) (lf 1071977664975962192) (lf 10671546503)) (node (lf 2023615) (lf 5829873772398985314328) (lf 2023615) (lf 2023615)) (node (lf 69825364451415) (lf 74770817638408) (lf 69825364451415) (lf 69825364451415)) (node (lf 2023655) (lf 8707655913298387664908) (lf 2023655) (lf 2023655))) (node (node (lf 855771900802187414) (lf 1116999920575774750) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 8523341871) (lf 8486511165991677591580) (lf 8523341871) (lf 8523341871)) (node (lf 13134604257418583777348) (lf 15570231400) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 9445881521099733975230) (lf 11811651632) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 15503532199) (lf 1026927930309902400) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 9297969755648862617644) (lf 745551) (lf 745551)) (node (lf 1925227) (lf 135805524607046) (lf 1925227) (lf 1925227)) (node (lf 3260687) (lf 1071941381091983386) (lf 3260687) (lf 3260687)))) (node (node (node (lf 7379454313395251101828) (lf 3277149) (lf 1153029265336860732) (lf 7379454313395251101828)) (node (lf 97318524493969) (lf 131953073455150) (lf 97318524493969) (lf 97318524493969)) (node (lf 8120868889) (lf 1135030264822464608) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011731837104) (lf 1071931485487497224) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1269787) (lf 107214867136570) (lf 1269787) (lf 1269787)) (node (lf 12953526453) (lf 9297996766251510611992) (lf 12953526453) (lf 12953526453)) (node (lf 8265145767599913156766) (lf 16577036300) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 8523833435) (lf 990868890010042380) (lf 8523833435) (lf 8523833435))) (node (node (lf 10625756950164884652056) (lf 1135014319756378152) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 70922862567473) (lf 7084360459103108497438) (lf 70922862567473) (lf 70922862567473)) (node (lf 16443547845) (lf 1071955127940530202) (lf 16443547845) (lf 16443547845)) (node (lf 14167680481138641207360) (lf 15838576700) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 11342766217) (lf 963886881576763476) (lf 11342766217) (lf 11342766217)) (node (lf 15906480325) (lf 9150620983040286703660) (lf 15906480325) (lf 15906480325)) (node (lf 68726792478821) (lf 140746079264848) (lf 68726792478821) (lf 68726792478821)) (node (lf 3424553) (lf 792721500045443104) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 9518817198302440767492) (lf 3408183) (lf 999887084515278880) (lf 9518817198302440767492)) (node (lf 15704998062) (lf 1135030264486920288) (lf 15704998062) (lf 15704998062)) (node (lf 22549241934) (lf 1144024268595511348) (lf 22549241934) (lf 22549241934)) (node (lf 9298240007368016167116) (lf 87970057289736) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 148439304617990) (lf 3244397) (lf 8707863109667572662340) (lf 148439304617990)) (node (lf 8855301943827363070096) (lf 116561655496788) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 68725987057693) (lf 1117024663211278420) (lf 68725987057693) (lf 68725987057693)) (node (lf 2007157) (lf 130851279847436) (lf 2007157) (lf 2007157))) (node (node (lf 51129505521677) (lf 1008913529116033048) (lf 51129505521677) (lf 51129505521677)) (node (lf 68723839311931) (lf 1135039057694261272) (lf 68723839311931) (lf 68723839311931)) (node (lf 70925010313249) (lf 1153057303689166860) (lf 70925010313249) (lf 70925010313249)) (node (lf 114852675792889672658419772) (lf 9445732841830971326476) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 123705863905425) (lf 1035935128356700206) (lf 123705863905425) (lf 123705863905425)) (node (lf 581699) (lf 9371954882630858309662) (lf 581699) (lf 581699)) (node (lf 66527500738601) (lf 135802839924796) (lf 66527500738601) (lf 66527500738601)) (node (lf 141303419248833) (lf 15570108496) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 9445804910420125663264) (lf 13221601413)) (node (lf 15906218125) (lf 1144052856904466556) (lf 15906218125) (lf 15906218125)) (node (lf 7852433477) (lf 9298185936127558189114) (lf 7852433477) (lf 7852433477)) (node (lf 140203907735783) (lf 720650711196762120) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 945853788618670227) (lf 3375481) (lf 1153042459476590662) (lf 945853788618670227)) (node (lf 516119) (lf 1026943870007279712) (lf 516119) (lf 516119)) (node (lf 139103322218653) (lf 1135043461646352504) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980549845) (lf 8117288045344570212364) (lf 16980549845) (lf 16980549845))) (node (node (lf 52229017165851) (lf 131954482839580) (lf 52229017165851) (lf 52229017165851)) (node (lf 68723570745373) (lf 9150395794262824747036) (lf 68723570745373) (lf 68723570745373)) (node (lf 15772459235) (lf 1466438) (lf 15772459235) (lf 15772459235)) (node (lf 2089087) (lf 129752707727386) (lf 2089087) (lf 2089087))) (node (node (lf 15369347205) (lf 109964250529850) (lf 15369347205) (lf 15369347205)) (node (lf 12027736550504854511682) (lf 1026930677478359080) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899593) (lf 1071964475467087940) (lf 136904835899593) (lf 136904835899593)) (node (lf 3211529) (lf 130857722298476) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1188972293469052932) (lf 3260747) (lf 1044931877553176624) (lf 1188972293469052932)) (node (lf 1450033) (lf 131951999713310) (lf 1450033) (lf 1450033)) (node (lf 135254830145746) (lf 1144046259633373248) (lf 135254830145746) (lf 135254830145746)) (node (lf 132507192107241) (lf 8117450172732132589576) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1253401) (lf 3441023) (lf 1153043558988234832) (lf 1253401)) (node (lf 9076653869361316282518) (lf 9150287705672744402968) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105785658228184424664186958) (lf 74772159815688) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 113643749955258445950943288) (lf 990868890009960460) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 999903581619609750) (lf 878297596123529256) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12953575583) (lf 9298185919634883772444) (lf 12953575583) (lf 12953575583)) (node (lf 130307497681093) (lf 15838666860) (lf 130307497681093) (lf 130307497681093)) (node (lf 70927023841401) (lf 120958090969136) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 1035923583082487942) (lf 1116999922857476160) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1695949) (lf 954873083708735532) (lf 1695949) (lf 1695949)) (node (lf 7449960547) (lf 120952453726259) (lf 7449960547) (lf 7449960547)) (node (lf 3162395) (lf 84667764621338) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1155085) (lf 3277151) (lf 107757508804676) (lf 1155085)) (node (lf 132503030849681) (lf 131953476108340) (lf 132503030849681) (lf 132503030849681)) (node (lf 6376104027) (lf 1117018065336205412) (lf 6376104027) (lf 6376104027)) (node (lf 1007715) (lf 8781641045777941495816) (lf 1007715) (lf 1007715))) (node (node (lf 10404369013426501156891) (lf 117660831580246) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12953526441) (lf 131954818351128) (lf 12953526441) (lf 12953526441)) (node (lf 9371950412022486253726) (lf 1112485874379390988) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 16980598971) (lf 1071933684510670860) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357631633) (lf 878307491996762156) (lf 88521357631633) (lf 88521357631633)) (node (lf 96718788228421268288241712) (lf 9150395795362336374814) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029942616135) (lf 135800424022048) (lf 61029942616135) (lf 61029942616135)) (node (lf 141304359002305) (lf 13153992772) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 11879653513) (lf 131955624009812) (lf 11879653513) (lf 11879653513)) (node (lf 15906480269) (lf 9150422825756193669166) (lf 15906480269) (lf 15906480269)) (node (lf 1639378441399517284) (lf 1071986465699643500) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3359023) (lf 8560081971703559094304) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204359) (lf 3359035) (lf 1153009474127577120) (lf 1204359)) (node (lf 59926672416781) (lf 1117018065000661092) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 1135039059573309492) (lf 5839167571) (lf 5839167571)) (node (lf 9298226494919463764140) (lf 9127378952) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 97316510998665) (lf 3162479) (lf 9445777908613570691140) (lf 97316510998665)) (node (lf 417827) (lf 126457260146790) (lf 417827) (lf 417827)) (node (lf 12839492374438441861148) (lf 1080989269256601686) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 8121131061) (lf 693631312455745548) (lf 8121131061) (lf 8121131061))) (node (node (lf 10478164998020239958042) (lf 1116999920173121560) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33539064438813) (lf 1080956280014962716) (lf 33539064438813) (lf 33539064438813)) (node (lf 141302345490653) (lf 12013797408) (lf 141302345490653) (lf 141302345490653)) (node (lf 141304224768221) (lf 8781713105571002810380) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 8264866511433774596240) (lf 878304193998700596) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1859779) (lf 1117024659587399710) (lf 1859779) (lf 1859779)) (node (lf 136904835916005) (lf 122057803939900) (lf 136904835916005) (lf 136904835916005)) (node (lf 9482770506746634698944) (lf 122060555403356) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 4764803079) (lf 3260741) (lf 8117450194722365145136) (lf 4764803079)) (node (lf 7449485359) (lf 954846693550620696) (lf 7449485359) (lf 7449485359)) (node (lf 1098999269653364932) (lf 1008916280579457088) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203907735727) (lf 7231916385199915925512) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 2080563207) (lf 3473785) (lf 1062977062656868422) (lf 2080563207)) (node (lf 1515687) (lf 1144037460319125600) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 806221308240166920) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16443416757) (lf 8781370831999322030092) (lf 16443416757) (lf 16443416757))) (node (node (lf 6375596059) (lf 1144021518205829148) (lf 6375596059) (lf 6375596059)) (node (lf 95509714830349899516968988) (lf 8412553052910864777244) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 59930162520133) (lf 974928) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358985967) (lf 107762877497376) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 125355869667460) (lf 131954483085370) (lf 125355869667460) (lf 125355869667460)) (node (lf 98531217821735768159698950) (lf 1144024267790204968) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136905372803241) (lf 5369282611) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195149) (lf 8117288053041151606810) (lf 3195149) (lf 3195149)))) (node (node (node (lf 92919001325703) (lf 3260753) (lf 8707854091473201627184) (lf 92919001325703)) (node (lf 35737416605737) (lf 1008898685172187176) (lf 35737416605737) (lf 35737416605737)) (node (lf 6510272597) (lf 1008923977697722454) (lf 6510272597) (lf 6510272597)) (node (lf 132507192074417) (lf 999873890375745544) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10330428900450345598984) (lf 3309953) (lf 1153051255569743952) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 1080958478769815576) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 1112510063367127048) (lf 140202833862871) (lf 140202833862871)) (node (lf 1153058410315284712) (lf 882782498147827724) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 35736342749213) (lf 109964250382376) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325179) (lf 8264898036627138740254) (lf 17114325179) (lf 17114325179)) (node (lf 130307766132933) (lf 16577839214) (lf 130307766132933) (lf 130307766132933)) (node (lf 70927023808577) (lf 130853695766576) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 57727649128457) (lf 117661167542358) (lf 57727649128457) (lf 57727649128457)) (node (lf 1695939) (lf 1144024268058640428) (lf 1695939) (lf 1695939)) (node (lf 16846266603) (lf 135804584968272) (lf 16846266603) (lf 16846266603)) (node (lf 3440927) (lf 990876586591518746) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1206988891270258692) (lf 3391845) (lf 1071964470836248644) (lf 1206988891270258692)) (node (lf 106114751766673) (lf 954865385248292922) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967087323) (lf 1144040762612105318) (lf 14967087323) (lf 14967087323)) (node (lf 2007267) (lf 9445804897225986129928) (lf 2007267) (lf 2007267))) (node (node (lf 981871590655615122) (lf 16107307075) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622825) (lf 7896161310237346398232) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329693) (lf 98415686500364) (lf 70925010329693) (lf 70925010329693)) (node (lf 16846119099) (lf 1044912086343876620) (lf 16846119099) (lf 16846119099))) (node (node (lf 106113677910169) (lf 1008913530458210348) (lf 106113677910169) (lf 106113677910169)) (node (lf 141300197744801) (lf 1080966175753977886) (lf 141300197744801) (lf 141300197744801)) (node (lf 108203214755541699262988326) (lf 999887084515123232) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 141304358904033) (lf 129755526299716) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15637749897) (lf 1008923977362178134) (lf 15637749897) (lf 15637749897)) (node (lf 7449747535) (lf 1080987067548958766) (lf 7449747535) (lf 7449747535)) (node (lf 132507057873125) (lf 5903588682303826657288) (lf 132507057873125) (lf 132507057873125)) (node (lf 3506479) (lf 87965628334112) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1089541) (lf 3522875) (lf 8191345248612301635616) (lf 1089541)) (node (lf 11879686285) (lf 1117019164512288870) (lf 11879686285) (lf 11879686285)) (node (lf 14698586323) (lf 1144024268998164538) (lf 14698586323) (lf 14698586323)) (node (lf 69826438324271) (lf 127552476479496) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 96766755176584) (lf 3482023) (lf 127550328799302) (lf 96766755176584)) (node (lf 1466515) (lf 139651399680126) (lf 1466515) (lf 1466515)) (node (lf 139103053766869) (lf 9150621011627589025888) (lf 139103053766869) (lf 139103053766869)) (node (lf 7852564565) (lf 8117261023746805940236) (lf 7852564565) (lf 7852564565))) (node (node (lf 121506572230797) (lf 878300893853155356) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738221977629) (lf 7084324429206577840156) (lf 35738221977629) (lf 35738221977629)) (node (lf 140752589668572) (lf 11812134960) (lf 140752589668572) (lf 140752589668572)) (node (lf 141304224653533) (lf 96767358402586) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8265006124671490523280) (lf 1008913530995081268) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1459221259480481796) (lf 8486276985408123666472) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 132506789404873) (lf 135802839941188) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227907) (lf 140752253354076) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10134560903) (lf 3211591) (lf 8781532981377116962864) (lf 10134560903)) (node (lf 11879702695) (lf 954848892573876252) (lf 11879702695) (lf 11879702695)) (node (lf 1098999269653364932) (lf 8265096213702441074752) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773452463) (lf 8707655911099364409352) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10268893319) (lf 3375485) (lf 1153051255569743942) (lf 10268893319)) (node (lf 1466535) (lf 139654084034686) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 806229004821676040) (lf 1826911) (lf 1826911)) (node (lf 974951) (lf 792710505600253964) (lf 974951) (lf 974951))) (node (node (lf 122606352326811) (lf 1008913529518686238) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523358271) (lf 1117002669220626460) (lf 8523358271) (lf 8523358271)) (node (lf 107598678076773038304280644) (lf 14899634270) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 140204578824415) (lf 122056528871456) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 3154452519) (lf 109964250579008) (lf 3154452519) (lf 3154452519)) (node (lf 127556839309448) (lf 1117024660258488360) (lf 127556839309448) (lf 127556839309448)) (node (lf 9150666052579048063144) (lf 120952453644339) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3326221) (lf 8707655920994969059354) (lf 3326221) (lf 3326221)))) (node (node (node (lf 110512261177481) (lf 3227993) (lf 999906875724562492) (lf 110512261177481)) (node (lf 106114751783085) (lf 864785696119324716) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510272537) (lf 1144031966519083094) (lf 6510272537) (lf 6510272537)) (node (lf 141303419347121) (lf 1152996279988043784) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 87971199107208) (lf 107213659177000) (lf 9445732885811436437596) (lf 87971199107208)) (node (lf 8120705081) (lf 9297969744653746339864) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 1071955126732570632) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153058410315186360) (lf 8707745985290935238668) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 53330676293663) (lf 1026927928699289640) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 8264916051025648255006) (lf 1581121) (lf 1581121)) (node (lf 15638241477) (lf 135800021368858) (lf 15638241477) (lf 15638241477)) (node (lf 70926889394241) (lf 655420) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 10920940892388331929608) (lf 16107765955) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1925315) (lf 1080981569856520236) (lf 1925315) (lf 1925315)) (node (lf 1958123) (lf 130853897093200) (lf 1958123) (lf 1958123)) (node (lf 3277089) (lf 8191345245313766752282) (lf 3277089) (lf 3277089)))) (node (node (node (lf 112711552868493) (lf 3408231) (lf 1044942872669454404) (lf 112711552868493)) (node (lf 132504104607913) (lf 1135009370343440442) (lf 132504104607913) (lf 132504104607913)) (node (lf 14967070931) (lf 1144050658216755320) (lf 14967070931) (lf 14967070931)) (node (lf 2023635) (lf 9395732492) (lf 2023635) (lf 2023635))) (node (node (lf 1286173) (lf 139651064135806) (lf 1286173) (lf 1286173)) (node (lf 94905178124558541550665754) (lf 8265105198911463276568) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329681) (lf 990890333708189708) (lf 70925010329681) (lf 70925010329681)) (node (lf 68727732019293) (lf 8191345237617185357836) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 123708011454623) (lf 1116999921515298860) (lf 123708011454623) (lf 123708011454623)) (node (lf 869299194036617376) (lf 131954818400286) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 9076870068535266394278) (lf 1071955128343183392) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 141304224751841) (lf 14764703814) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 128105521160329) (lf 1117010368419266646) (lf 128105521160329) (lf 128105521160329)) (node (lf 647239) (lf 1080966177230372916) (lf 647239) (lf 647239)) (node (lf 132507057823949) (lf 630578719991365640) (lf 132507057823949) (lf 132507057823949)) (node (lf 3309873) (lf 8117450185926272122912) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3506485) (lf 9445615759235775758368) (lf 155653)) (node (lf 12483674284) (lf 131956428505155) (lf 12483674284) (lf 12483674284)) (node (lf 15973728463) (lf 954873084245606452) (lf 15973728463) (lf 15973728463)) (node (lf 139104127590605) (lf 8781280757807751200776) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918828892453707908) (lf 3309929) (lf 8707854102468317904964) (lf 918828892453707908)) (node (lf 8855234388183685070992) (lf 1116998270368809024) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1810525) (lf 9150548947436481200212) (lf 1810525) (lf 1810525)) (node (lf 1859763) (lf 122055186694156) (lf 1859763) (lf 1859763))) (node (node (lf 51129237069837) (lf 109964250251288) (lf 51129237069837) (lf 51129237069837)) (node (lf 35738222026805) (lf 9150593950447406153752) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321697) (lf 1112516660705427468) (lf 6510321697) (lf 6510321697)) (node (lf 68727329366109) (lf 8560289126291302236172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 123705863938193) (lf 109964250431534) (lf 123705863938193) (lf 123705863938193)) (node (lf 1153027619828400288) (lf 8486511167091189219358) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66527500755045) (lf 98418102501424) (lf 66527500755045) (lf 66527500755045)) (node (lf 141303956250849) (lf 17180917830) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1122437) (lf 3408193) (lf 8781650066171335786528) (lf 1122437)) (node (lf 11879686285) (lf 139654084452478) (lf 11879686285) (lf 11879686285)) (node (lf 5704933445) (lf 9150593969139103825978) (lf 5704933445) (lf 5704933445)) (node (lf 13503584176538181550126) (lf 8117261021547782684680) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10403111059) (lf 3506547) (lf 1044956066809086022) (lf 10403111059)) (node (lf 134152768102578) (lf 1135023663994601556) (lf 134152768102578) (lf 134152768102578)) (node (lf 123709890928797) (lf 9372063005305799114848) (lf 123709890928797) (lf 123709890928797)) (node (lf 16712114389) (lf 720652910220017676) (lf 16712114389) (lf 16712114389))) (node (node (lf 1302559) (lf 963877533110681628) (lf 1302559) (lf 1302559)) (node (lf 33538661785629) (lf 900818891990007836) (lf 33538661785629) (lf 33538661785629)) (node (lf 6913040483) (lf 2023484) (lf 6913040483) (lf 6913040483)) (node (lf 1153060609606910172) (lf 120956614574106) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15369314437) (lf 1135014320561684532) (lf 15369314437) (lf 15369314437)) (node (lf 8412634141899923931268) (lf 8264979106917989695528) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803301) (lf 1112511166905303108) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 129757942218856) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1188963496369373188) (lf 3162443) (lf 1062946276331012144) (lf 1188963496369373188)) (node (lf 16040452263) (lf 774706006990356510) (lf 16040452263) (lf 16040452263)) (node (lf 5839052823) (lf 9371954901322555981888) (lf 5839052823) (lf 5839052823)) (node (lf 9372026984762365821102) (lf 1071931485487333384) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 14429708439) (lf 3359103) (lf 1153042459476590672) (lf 14429708439)) (node (lf 1368215) (lf 6862891440528599253016) (lf 1368215) (lf 1368215)) (node (lf 52232909938719) (lf 74774777135112) (lf 52232909938719) (lf 52232909938719)) (node (lf 2023639) (lf 9445525676248111906828) (lf 2023639) (lf 2023639))) (node (node (lf 999887088878043286) (lf 1135014319085289502) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 8523341855) (lf 1080987066340999196) (lf 8523341855) (lf 8523341855)) (node (lf 130307766132963) (lf 16577790056) (lf 130307766132963) (lf 130307766132963)) (node (lf 9445881518900173848766) (lf 107763951239216) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 11745419399) (lf 1035935129564659776) (lf 11745419399) (lf 11745419399)) (node (lf 876623) (lf 7084387488397454164012) (lf 876623) (lf 876623)) (node (lf 7449976939) (lf 135805658841158) (lf 7449976939) (lf 7449976939)) (node (lf 3293455) (lf 882790194729222170) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7379454317793297612932) (lf 3293533) (lf 120952453644348) (lf 7379454317793297612932)) (node (lf 132503030849705) (lf 837768496401563700) (lf 132503030849705) (lf 132503030849705)) (node (lf 8120967193) (lf 1144037464077221984) (lf 8120967193) (lf 8120967193)) (node (lf 1153054011731804336) (lf 1152996279988125704) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 32437673631771) (lf 107215269789760) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416622761) (lf 963880281621315608) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918371161194654) (lf 806229005090111500) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 17114833147) (lf 999876089399001100) (lf 17114833147) (lf 17114833147))) (node (node (lf 10625756967207516225564) (lf 1144021519011135528) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 70922862567457) (lf 8412526032412612132894) (lf 70922862567457) (lf 70922862567457)) (node (lf 9003074085041039229124) (lf 882793492458659872) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 141304359002361) (lf 15972810812) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 97318121824393) (lf 1008922877850550356) (lf 97318121824393) (lf 97318121824393)) (node (lf 13758931085) (lf 1135039059036438572) (lf 13758931085) (lf 13758931085)) (node (lf 59930565189677) (lf 140754065293392) (lf 59930565189677) (lf 59930565189677)) (node (lf 3457321) (lf 792721500716531744) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 1044923081460072480) (lf 1106053)) (node (lf 1417261) (lf 1144037463741677664) (lf 1417261) (lf 1417261)) (node (lf 184724396580942) (lf 1080981570393391156) (lf 184724396580942) (lf 184724396580942)) (node (lf 9298240007368016167084) (lf 96766150443016) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 148439304618014) (lf 3260781) (lf 9445732872617296904260) (lf 148439304618014)) (node (lf 1466419) (lf 117661167124566) (lf 1466419) (lf 1466419)) (node (lf 68725718556701) (lf 1135039061720793172) (lf 68725718556701) (lf 68725718556701)) (node (lf 8389599349) (lf 140746884644876) (lf 8389599349) (lf 8389599349))) (node (node (lf 51131384602653) (lf 1026927927625547800) (lf 51131384602653) (lf 51131384602653)) (node (lf 33539064504365) (lf 8264852999531353325596) (lf 33539064504365) (lf 33539064504365)) (node (lf 8657838161) (lf 12013748250) (lf 8657838161) (lf 8657838161)) (node (lf 114852675792889672658288700) (lf 8707908114877520871436) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 123708011454617) (lf 131954482987054) (lf 123708011454617) (lf 123708011454617)) (node (lf 680003) (lf 1080989265498505246) (lf 680003) (lf 680003)) (node (lf 1621361843598311524) (lf 4698112051) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 9482770506747171700960) (lf 15838576720) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 1613957) (lf 3178821) (lf 882802288551755824) (lf 1613957)) (node (lf 1433647) (lf 783709907710230552) (lf 1433647) (lf 1433647)) (node (lf 64327672045637) (lf 9150620990736868098106) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507192058063) (lf 8117288043145546956808) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1237015) (lf 3408249) (lf 1044957166320730182) (lf 1237015)) (node (lf 93696104730989123072213014) (lf 131956428898400) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 1144050660901109880) (lf 139103053717661) (lf 139103053717661)) (node (lf 16980549813) (lf 8191075021639542636556) (lf 16980549813) (lf 16980549813))) (node (node (lf 2214846487) (lf 1116999920441557020) (lf 2214846487) (lf 2214846487)) (node (lf 95507501207548606221221916) (lf 7084387479601361141788) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15772475619) (lf 2023494) (lf 15772475619) (lf 15772475619)) (node (lf 70927023726687) (lf 130852219371546) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 15369412741) (lf 954870335869190202) (lf 15369412741) (lf 15369412741)) (node (lf 12027664488512300269574) (lf 1035937876733116456) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136904835899561) (lf 1112519962998456388) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227913) (lf 140753327095916) (lf 3227913) (lf 3227913)))) (node (node (node (lf 84122371432583) (lf 3178833) (lf 1062946276331094064) (lf 84122371432583)) (node (lf 26941189365801) (lf 1116979578671136798) (lf 26941189365801) (lf 26941189365801)) (node (lf 1108007568553951382) (lf 131955624050772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141303419363565) (lf 8191237149027105013768) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910025) (lf 3473791) (lf 1062977062656868432) (lf 1677910025)) (node (lf 1515577) (lf 6862900447727854010392) (lf 1515577) (lf 1515577)) (node (lf 105784551419033653416149022) (lf 98415418146824) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 141303956283625) (lf 1044912086343712780) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 999903581552459926) (lf 878300894658461736) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114341567) (lf 9298194926834138529820) (lf 17114341567) (lf 17114341567)) (node (lf 15906676963) (lf 16577822828) (lf 15906676963) (lf 15906676963)) (node (lf 70927023841377) (lf 122057602613296) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 1384489) (lf 1135014321366990912) (lf 1384489) (lf 1384489)) (node (lf 1679555) (lf 963880282963492908) (lf 1679555) (lf 1679555)) (node (lf 8255299691) (lf 120954265763920) (lf 8255299691) (lf 8255299691)) (node (lf 3195163) (lf 1044919782925189146) (lf 3195163) (lf 3195163)))) (node (node (node (lf 147336437276676) (lf 3318163) (lf 990899676335620164) (lf 147336437276676)) (node (lf 106114751766697) (lf 1135006071808557108) (lf 106114751766697) (lf 106114751766697)) (node (lf 6241869907) (lf 1144039663100477540) (lf 6241869907) (lf 6241869907)) (node (lf 111830139851395718072385586) (lf 8707863076682223829000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 102814874558611) (lf 123158389719136) (lf 102814874558611) (lf 102814874558611)) (node (lf 12953526425) (lf 1117002668952191000) (lf 12953526425) (lf 12953526425)) (node (lf 1843297) (lf 98415686418444) (lf 1843297) (lf 1843297)) (node (lf 17114816747) (lf 1152998479011299340) (lf 17114816747) (lf 17114816747))) (node (node (lf 106113677910173) (lf 109964250415148) (lf 106113677910173) (lf 106113677910173)) (node (lf 96718788228421268288241696) (lf 7084387480700872769566) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731273252903) (lf 87966299349024) (lf 57731273252903) (lf 57731273252903)) (node (lf 141304358969585) (lf 120959433146436) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 15637815465) (lf 1117009268907638868) (lf 15637815465) (lf 15637815465)) (node (lf 1062970472097415308) (lf 1008916279371497518) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1639370194860933164) (lf 1153057310265835630) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3408175) (lf 8707655924293503942688) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597575) (lf 3391803) (lf 990879885126402080) (lf 1597575)) (node (lf 59927477723149) (lf 1135032463510175844) (lf 59927477723149) (lf 59927477723149)) (node (lf 6107603027) (lf 9298276004821570879540) (lf 6107603027) (lf 6107603027)) (node (lf 9298240007367613317292) (lf 9127460872) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 97317584773261) (lf 3285391) (lf 8781713136357328388164) (lf 97317584773261)) (node (lf 417811) (lf 16107765904) (lf 417811) (lf 417811)) (node (lf 12839492372788973043740) (lf 9150621006130030886998) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 8389566565) (lf 7231817308207136849932) (lf 8389566565) (lf 8389566565))) (node (node (lf 10478164998020239958028) (lf 1135014318682636312) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 68723570860077) (lf 9150341751067296202780) (lf 68723570860077) (lf 68723570860077)) (node (lf 123710025212065) (lf 16577200160) (lf 123710025212065) (lf 123710025212065)) (node (lf 139105067180253) (lf 9445795892225754628108) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8265006124671624773784) (lf 878307492533633076) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1613893) (lf 1135039058096914462) (lf 1613893) (lf 1613893)) (node (lf 128108608659657) (lf 130849870561340) (lf 128108608659657) (lf 128108608659657)) (node (lf 9482770504547611443392) (lf 127558113624156) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 188423) (lf 3293509) (lf 8191237171017337569328) (lf 188423)) (node (lf 7449468967) (lf 1008889889079164952) (lf 7449468967) (lf 7449468967)) (node (lf 120960574963908) (lf 131954818678848) (lf 120960574963908) (lf 120960574963908)) (node (lf 132507191861423) (lf 792708306576998408) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5838725143) (lf 3539321) (lf 1071984262045827142) (lf 5838725143)) (node (lf 1515671) (lf 131956831551590) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 9127223304) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9298276040562678857908) (lf 9445453618654073847820) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 6375858207) (lf 878307491057238046) (lf 6375858207) (lf 6375858207)) (node (lf 4362592315) (lf 9150422815860589019164) (lf 4362592315) (lf 4362592315)) (node (lf 64328745951333) (lf 2023504) (lf 64328745951333) (lf 64328745951333)) (node (lf 141304358985951) (lf 10737991712) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 125356406538372) (lf 1116999922454822970) (lf 125356406538372) (lf 125356406538372)) (node (lf 128106595131529) (lf 1080981569588084776) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789159081) (lf 12013142086) (lf 132506789159081) (lf 132506789159081)) (node (lf 3244301) (lf 7231916395095520575514) (lf 3244301) (lf 3244301)))) (node (node (node (lf 110511187370119) (lf 3293521) (lf 8781650074967428808752) (lf 110511187370119)) (node (lf 1369121227842879528) (lf 131952670801960) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 8120885333) (lf 1035945575461994582) (lf 8120885333) (lf 8120885333)) (node (lf 141303419363505) (lf 1044909887320539144) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954929289) (lf 107212585435160) (lf 1153052355081388112) (lf 88520954929289)) (node (lf 8120639541) (lf 6862999526919656341528) (lf 8120639541) (lf 8120639541)) (node (lf 123710025162911) (lf 999873890375589896) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445854497302812360888) (lf 8117450174931155845132) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 53328528793629) (lf 954870334661230632) (lf 53328528793629) (lf 53328528793629)) (node (lf 12819226783) (lf 1080956280149180446) (lf 12819226783) (lf 12819226783)) (node (lf 15906709733) (lf 17181892736) (lf 15906709733) (lf 15906709733)) (node (lf 70927023611969) (lf 140749300564016) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 57728185999369) (lf 123158725681248) (lf 57728185999369) (lf 57728185999369)) (node (lf 1794255) (lf 1080980470344876076) (lf 1794255) (lf 1794255)) (node (lf 1941739) (lf 127555362160720) (lf 1941739) (lf 1941739)) (node (lf 3490079) (lf 999883785980477466) (lf 3490079) (lf 3490079)))) (node (node (node (lf 86321394720901) (lf 3457381) (lf 1153029265336877124) (lf 86321394720901)) (node (lf 132504104607917) (lf 1008908580776837178) (lf 132504104607917) (lf 132504104607917)) (node (lf 14832853203) (lf 136355549610104) (lf 14832853203) (lf 14832853203)) (node (lf 2007251) (lf 84671790792716) (lf 2007251) (lf 2007251))) (node (node (lf 981886983952629915) (lf 16107724944) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 16711622809) (lf 8265096191712208519192) (lf 16711622809) (lf 16711622809)) (node (lf 53332690051105) (lf 76973800472588) (lf 53332690051105) (lf 53332690051105)) (node (lf 9372081034554964132026) (lf 1062926485121794060) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 123705863954585) (lf 1035935128222482476) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115288670369) (lf 9150422816960100646942) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407277777123) (lf 999887086193197088) (lf 131407277777123) (lf 131407277777123)) (node (lf 141304358904001) (lf 130855037943876) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 101716705222793) (lf 1026938375871692886) (lf 101716705222793) (lf 101716705222793)) (node (lf 663631) (lf 7084387492795500675124) (lf 663631) (lf 663631)) (node (lf 139104396091627) (lf 6493884492663606050824) (lf 139104396091627) (lf 139104396091627)) (node (lf 3522863) (lf 990879885126238240) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 872488965) (lf 3195197) (lf 8707854082677108604960) (lf 872488965)) (node (lf 15906250925) (lf 1135033563021803622) (lf 15906250925) (lf 15906250925)) (node (lf 14295916691) (lf 8412670162993851039802) (lf 14295916691) (lf 14295916691)) (node (lf 69826438291503) (lf 129751499767816) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 96767761850508) (lf 3359091) (lf 129749620490310) (lf 96767761850508)) (node (lf 1482805) (lf 963886878154211412) (lf 1482805) (lf 1482805)) (node (lf 121510733455517) (lf 1117024664016584800) (lf 121510733455517) (lf 121510733455517)) (node (lf 7852564533) (lf 8191048000041778364428) (lf 7852564533) (lf 7852564533))) (node (node (lf 121506840682637) (lf 878304192388087836) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311925) (lf 900814493943431196) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709958095008) (lf 16577331248) (lf 123709958095008) (lf 123709958095008)) (node (lf 139104664527069) (lf 10335256602) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12148121769) (lf 1026927929504596020) (lf 12148121769) (lf 12148121769)) (node (lf 11953940565910645915652) (lf 8264925063722461151272) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132506789404841) (lf 107757508788275) (lf 132506789404841) (lf 132506789404841)) (node (lf 3252619) (lf 127558247841886) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3227975) (lf 96762392526896) (lf 11208302727)) (node (lf 12819243183) (lf 1008892088102420508) (lf 12819243183) (lf 12819243183)) (node (lf 134155184283844) (lf 1080981571198697536) (lf 134155184283844) (lf 134155184283844)) (node (lf 140203773255855) (lf 882780298319200264) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 14429659287) (lf 3391869) (lf 999920069864292432) (lf 14429659287)) (node (lf 1466519) (lf 1135043455203901560) (lf 1466519) (lf 1466519)) (node (lf 69825498701911) (lf 1112473779482869768) (lf 69825498701911) (lf 69825498701911)) (node (lf 974935) (lf 8117360102938608271372) (lf 974935) (lf 974935))) (node (node (lf 122606352326807) (lf 1035935127282958366) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228341807) (lf 1135017067730141212) (lf 4228341807) (lf 4228341807)) (node (lf 13134604257418583777378) (lf 16577708126) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 140203773386943) (lf 127554087092256) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6912548903) (lf 954870336271843392) (lf 6912548903) (lf 6912548903)) (node (lf 127556839309448) (lf 1135039058768003112) (lf 127556839309448) (lf 127556839309448)) (node (lf 9150634525732254580904) (lf 120954265763910) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3162383) (lf 882790193923850266) (lf 3162383) (lf 3162383)))) (node (node (node (lf 110512261243017) (lf 3178845) (lf 1044942872669356092) (lf 110512261243017)) (node (lf 97318524526737) (lf 109962706681900) (lf 97318524526737) (lf 97318524526737)) (node (lf 8120885273) (lf 1035951073020133472) (lf 8120885273) (lf 8120885273)) (node (lf 141303419314353) (lf 990866690986868744) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 101165808427158) (lf 107213927612460) (lf 8707908158857985982556) (lf 101165808427158)) (node (lf 3825541145) (lf 8264979098121896673304) (lf 3825541145) (lf 3825541145)) (node (lf 140202699579599) (lf 1153019920025387016) (lf 140202699579599) (lf 140202699579599)) (node (lf 2056315) (lf 8781532961585907662860) (lf 2056315) (lf 2056315))) (node (node (lf 35736342732825) (lf 1035935127954047016) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356260913) (lf 1080958479172468766) (lf 35738356260913) (lf 35738356260913)) (node (lf 134706081079493) (lf 98416626106394) (lf 134706081079493) (lf 134706081079493)) (node (lf 70926620958785) (lf 14764703804) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 10920940896786378440712) (lf 136352865214584) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1925339) (lf 9371909854331165917228) (lf 1925339) (lf 1925339)) (node (lf 1925347) (lf 135805658841168) (lf 1925347) (lf 1925347)) (node (lf 3326241) (lf 8707863086577828479002) (lf 3326241) (lf 3326241)))) (node (node (node (lf 774704907479523460) (lf 3424615) (lf 1062957271447371844) (lf 774704907479523460)) (node (lf 132503030800529) (lf 109964048859200) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846151899) (lf 1144052857240010876) (lf 16846151899) (lf 16846151899)) (node (lf 2056419) (lf 107761535320076) (lf 2056419) (lf 2056419))) (node (node (lf 18143888236557) (lf 878287699444989976) (lf 18143888236557) (lf 18143888236557)) (node (lf 11585104750433446281242) (lf 1080981568514342936) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332689952801) (lf 1112510063635562508) (lf 53332689952801) (lf 53332689952801)) (node (lf 68727732019261) (lf 8560280119092047478796) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88521223381137) (lf 1135014320024813612) (lf 88521223381137) (lf 88521223381137)) (node (lf 1153027620231119024) (lf 1144024267119116318) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1108013067185963174) (lf 1153057305031344160) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 141304224751809) (lf 14898937926) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8560118009301034123400) (lf 1135024766928781398) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 7449862223) (lf 9150422829054728552500) (lf 7449862223) (lf 7449862223)) (node (lf 132507057823917) (lf 8117197971152999383048) (lf 132507057823917) (lf 132507057823917)) (node (lf 3326257) (lf 8191237162221244547104) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 155655) (lf 3522869) (lf 87966299504672) (lf 155655)) (node (lf 15704899756) (lf 131956429316192) (lf 15704899756) (lf 15704899756)) (node (lf 184724396580942) (lf 1008916279774150708) (lf 184724396580942) (lf 184724396580942)) (node (lf 139104127590573) (lf 9445363544462503018504) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 148437157003270) (lf 3178861) (lf 8781641078763290329156) (lf 148437157003270)) (node (lf 8855301943827497320592) (lf 1135012668878323776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 68725987057749) (lf 9150593983432754987092) (lf 68725987057749) (lf 68725987057749)) (node (lf 1728691) (lf 127552744914956) (lf 1728691) (lf 1728691))) (node (node (lf 51131384569883) (lf 954870333587488792) (lf 51131384569883) (lf 51131384569883)) (node (lf 35738222026797) (lf 9298194924635115274264) (lf 35738222026797) (lf 35738222026797)) (node (lf 70925010313297) (lf 1071955127001006092) (lf 70925010313297) (lf 70925010313297)) (node (lf 68726792364093) (lf 8707863078881247084556) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 123708011454621) (lf 1008913530592428078) (lf 123708011454621) (lf 123708011454621)) (node (lf 1597507) (lf 1080987066475216926) (lf 1597507) (lf 1597507)) (node (lf 57731273498665) (lf 107756703416371) (lf 57731273498665) (lf 57731273498665)) (node (lf 141303956250817) (lf 14764703824) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 13221568645) (lf 3440961) (lf 9445732852826087604256) (lf 13221568645)) (node (lf 15906250925) (lf 1135043458626453624) (lf 15906250925) (lf 15906250925)) (node (lf 6241820741) (lf 9298167921729048674362) (lf 6241820741) (lf 6241820741)) (node (lf 110621361574202983892762670) (lf 8191047997842755108872) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 14161207443) (lf 3539315) (lf 1062970465587003462) (lf 14161207443)) (node (lf 466983) (lf 1008923973939626070) (lf 466983) (lf 466983)) (node (lf 139103322218701) (lf 9372081019704308629600) (lf 139103322218701) (lf 139103322218701)) (node (lf 16712114357) (lf 7231844329804901122060) (lf 16712114357) (lf 16712114357))) (node (node (lf 18144022454295) (lf 1008913529384468508) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570810925) (lf 8412526031313100505116) (lf 68723570810925) (lf 68723570810925)) (node (lf 7181475939) (lf 13154803780) (lf 7181475939) (lf 7181475939)) (node (lf 1139548161054703836) (lf 122056126218266) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 12148121733) (lf 1144021519816441908) (lf 12148121733) (lf 12148121733)) (node (lf 8412670170696942895236) (lf 1080966176425066536) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 132506789388489) (lf 1044942877702815812) (lf 132506789388489) (lf 132506789388489)) (node (lf 3383707) (lf 130857453863016) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1188972292462395396) (lf 3195211) (lf 1071953475719970864) (lf 1188972292462395396)) (node (lf 16040583343) (lf 810734804009386014) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470535) (lf 1117024661869101120) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372026984762097385646) (lf 882780298453483528) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 14429642887) (lf 3383707) (lf 1044957166320730192) (lf 14429642887)) (node (lf 2023591) (lf 7895909108658213191704) (lf 2023591) (lf 2023591)) (node (lf 69825364451359) (lf 882803942382665736) (lf 69825364451359) (lf 69825364451359)) (node (lf 2039929) (lf 882782497342455820) (lf 2039929) (lf 2039929))) (node (node (lf 8191210140627843104918) (lf 1144021518340046878) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575611) (lf 1080989265364287516) (lf 12953575611) (lf 12953575611)) (node (lf 128108474425541) (lf 15838576691) (lf 128108474425541) (lf 128108474425541)) (node (lf 9408965512754617893054) (lf 11811733552) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 15503581351) (lf 131954280783936) (lf 15503581351) (lf 15503581351)) (node (lf 876635) (lf 1080969475228434476) (lf 876635) (lf 876635)) (node (lf 7315742819) (lf 140749501890630) (lf 7315742819) (lf 7315742819)) (node (lf 3326223) (lf 8191237158922709663770) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7379454317793767399558) (lf 3342685) (lf 127550328717372) (lf 7379454317793767399558)) (node (lf 106114751783057) (lf 864790094165835828) (lf 106114751783057) (lf 106114751783057)) (node (lf 1549304248956256280) (lf 1035953272043389028) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 1153054011597586608) (lf 8560280116893024223240) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10404224882845128286226) (lf 13423370384) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 12416622745) (lf 1008916277895102488) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161129118) (lf 806232303625043980) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 16980599019) (lf 1044912086343794700) (lf 16980599019) (lf 16980599019))) (node (node (lf 10625756967207516209176) (lf 878300894926897196) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 70922862469153) (lf 8486313008707584557086) (lf 70922862469153) (lf 70922862469153)) (node (lf 1892455) (lf 882793495881351200) (lf 1892455) (lf 1892455)) (node (lf 141304359002353) (lf 17180917820) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 128104447402121) (lf 1026937276360065108) (lf 128104447402121) (lf 128104447402121)) (node (lf 15906611405) (lf 1144046258291195948) (lf 15906611405) (lf 15906611405)) (node (lf 68726792478765) (lf 999920075568562268) (lf 68726792478765) (lf 68726792478765)) (node (lf 3522857) (lf 8117360113933724549152) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3473719) (lf 1062937480237989920) (lf 1204357)) (node (lf 33538393350157) (lf 1035953271707844708) (lf 33538393350157) (lf 33538393350157)) (node (lf 184724396580942) (lf 1080987067951611956) (lf 184724396580942) (lf 184724396580942)) (node (lf 8855504637150434525356) (lf 9127297032) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1216014783430770694) (lf 3309933) (lf 8707908145663846449220) (lf 1216014783430770694)) (node (lf 434227) (lf 123158725263456) (lf 434227) (lf 434227)) (node (lf 12839492374438441861204) (lf 1080987070233313366) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 8121131109) (lf 5903651734897633214476) (lf 8121131109) (lf 8121131109))) (node (node (lf 51131384569869) (lf 1035935126880305176) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504349) (lf 9150296715071022415900) (lf 33539064504349) (lf 33539064504349)) (node (lf 6510223393) (lf 16577151002) (lf 6510223393) (lf 6510223393)) (node (lf 114852565098911132447113276) (lf 8781695091172493295628) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 123708011454609) (lf 1116999921649516590) (lf 123708011454609) (lf 123708011454609)) (node (lf 1614019) (lf 9150611968144450551838) (lf 1614019) (lf 1614019)) (node (lf 1621361843598295080) (lf 12013060156) (lf 1621361843598295080) (lf 1621361843598295080)) (node (lf 9482770506747171700928) (lf 15972810832) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1105927) (lf 3195205) (lf 882802288686039088) (lf 1105927)) (node (lf 3288719399) (lf 864774701003046936) (lf 3288719399) (lf 3288719399)) (node (lf 121510330785989) (lf 9298276008120105762874) (lf 121510330785989) (lf 121510330785989)) (node (lf 132507192058031) (lf 8191075019440519381000) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 2080579607) (lf 3424633) (lf 1071978764487606342) (lf 2080579607)) (node (lf 1515699) (lf 1117015862554853472) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 1144052859924365436) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 16443547861) (lf 8560009903114404757516) (lf 16443547861) (lf 16443547861))) (node (node (lf 4228128799) (lf 1134992876326379548) (lf 4228128799) (lf 4228128799)) (node (lf 95509714830349899919687724) (lf 900822190524940316) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 1053968771944571074) (lf 655411) (lf 1053968771944571074) (lf 1053968771944571074)) (node (lf 115457138711704186634747966) (lf 96767761055776) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 98967590600836) (lf 1008913531397734458) (lf 98967590600836) (lf 98967590600836)) (node (lf 12027736546106338197510) (lf 131954818482216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 128108474212521) (lf 1153029268759904324) (lf 128108474212521) (lf 128108474212521)) (node (lf 3326217) (lf 140753461313646) (lf 3326217) (lf 3326217)))) (node (node (node (lf 92918464454791) (lf 3211601) (lf 8191345257408394657840) (lf 92918464454791)) (node (lf 35737416622125) (lf 109962438246440) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254360342678) (lf 1117009269243183188) (lf 135254360342678) (lf 135254360342678)) (node (lf 132507192107185) (lf 74772159971336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 31338296188937) (lf 3539327) (lf 1153049056546455632) (lf 31338296188937)) (node (lf 4362543157) (lf 8264852997332330070040) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 74774777298952) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141303956283577) (lf 1071933684510588940) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1318945) (lf 878304193193394216) (lf 1318945) (lf 1318945)) (node (lf 12819325103) (lf 1135039057962696732) (lf 12819325103) (lf 12819325103)) (node (lf 15369789637) (lf 15972810803) (lf 15369789637) (lf 15369789637)) (node (lf 70927023841345) (lf 127555160834096) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 26940786663433) (lf 1144021520621748288) (lf 26940786663433) (lf 26940786663433)) (node (lf 1794253) (lf 1008916279237279788) (lf 1794253) (lf 1794253)) (node (lf 16040960235) (lf 122052099571763) (lf 16040960235) (lf 16040960235)) (node (lf 3277083) (lf 1062934181703106586) (lf 3277083) (lf 3277083)))) (node (node (node (lf 147337511018500) (lf 3514795) (lf 1044942872669372484) (lf 147337511018500)) (node (lf 97318390276241) (lf 864793392700719162) (lf 97318390276241) (lf 97318390276241)) (node (lf 6241869851) (lf 131956832010342) (lf 6241869851) (lf 6241869851)) (node (lf 2023669) (lf 8781695088973470040072) (lf 2023669) (lf 2023669))) (node (node (lf 120409073885339) (lf 125357412974692) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 1135017067461705752) (lf 16711688377) (lf 16711688377)) (node (lf 6510338141) (lf 882803942651101196) (lf 6510338141) (lf 6510338141)) (node (lf 17114816731) (lf 990868890010124300) (lf 17114816731) (lf 17114816731))) (node (node (lf 123705863954589) (lf 954870334929666092) (lf 123705863954589) (lf 123705863954589)) (node (lf 96718788228421268019740704) (lf 8264979101420431556638) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 61029808365639) (lf 87968916832288) (lf 61029808365639) (lf 61029808365639)) (node (lf 141304358969569) (lf 122058944790596) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 12416524425) (lf 1135023667417153620) (lf 12416524425) (lf 12416524425)) (node (lf 5436465223) (lf 1144024268192858158) (lf 5436465223) (lf 5436465223)) (node (lf 1639378441399517228) (lf 76974940848136) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3440943) (lf 8781442900588476366880) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597587) (lf 3440955) (lf 999887084515360800) (lf 1597587)) (node (lf 1351139265865973805) (lf 1144039662764933220) (lf 1351139265865973805) (lf 1351139265865973805)) (node (lf 102157552558725185994768402) (lf 1008916280176803898) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 97317584773257) (lf 3309935) (lf 120952453726278) (lf 97317584773257)) (node (lf 1482931) (lf 136352864796792) (lf 1482931) (lf 1482931)) (node (lf 12839492374438441811996) (lf 1117024663345496150) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8389566549) (lf 693631313126834188) (lf 8389566549) (lf 8389566549))) (node (node (lf 88521223397517) (lf 1144021517937393688) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860061) (lf 6641602571436743295004) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490593) (lf 11811577904) (lf 141302345490593) (lf 141302345490593)) (node (lf 141304224719085) (lf 9445804899425009385484) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8265006124671624773776) (lf 109964250480692) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1459221260487139394) (lf 1144046257351671838) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 128108608659625) (lf 135805658841148) (lf 128108608659625) (lf 128108608659625)) (node (lf 9482761497348356702400) (lf 129757136912476) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 319495) (lf 3342661) (lf 8560172052492199690288) (lf 319495)) (node (lf 7449600047) (lf 131951597060120) (lf 7449600047) (lf 7449600047)) (node (lf 134155184283858) (lf 1117002671636545600) (lf 134155184283858) (lf 134155184283858)) (node (lf 140203773485231) (lf 8117360100739585015816) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 10268893331) (lf 3187075) (lf 1153049056546455622) (lf 10268893331)) (node (lf 2023609) (lf 136355549151352) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 12013600776) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 991351) (lf 7231916387398939181068) (lf 991351) (lf 991351))) (node (node (lf 86441664369572614550798358) (lf 109964250300446) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 4362592303) (lf 900825489059872796) (lf 4362592303) (lf 4362592303)) (node (lf 59930430971973) (lf 14765416540) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304358887647) (lf 10738073632) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 125356406571140) (lf 1135014320964337722) (lf 125356406571140) (lf 125356406571140)) (node (lf 15570903236) (lf 8486511172588747358248) (lf 15570903236) (lf 15570903236)) (node (lf 136904835670185) (lf 7986610246) (lf 136904835670185) (lf 136904835670185)) (node (lf 3260685) (lf 792718202181648410) (lf 3260685) (lf 3260685)))) (node (node (node (lf 92919001391241) (lf 3342673) (lf 107756837699644) (lf 92919001391241)) (node (lf 1369129474381430828) (lf 810742500590780460) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 5839167513) (lf 131955758268502) (lf 5839167513) (lf 5839167513)) (node (lf 141303419347177) (lf 1062924286098456584) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 101715631349897) (lf 107212853870620) (lf 8560289170271767347292) (lf 101715631349897)) (node (lf 4362543145) (lf 8486313005409049673752) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862863) (lf 1112516660436992008) (lf 140202833862863) (lf 140202833862863)) (node (lf 1153058410315284664) (lf 8191237151226128269324) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342749209) (lf 963877533915988008) (lf 35736342749209) (lf 35736342749209)) (node (lf 17114325167) (lf 7084324430306089467934) (lf 17114325167) (lf 17114325167)) (node (lf 134705812644037) (lf 98416625942554) (lf 134705812644037) (lf 134705812644037)) (node (lf 70926889590881) (lf 13153894460) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 10920724719606218145800) (lf 125357748936804) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1925327) (lf 9298113870836938735660) (lf 1925327) (lf 1925327)) (node (lf 16040943843) (lf 135805256138832) (lf 16040943843) (lf 16040943843)) (node (lf 3178785) (lf 1062934181703188506) (lf 3178785) (lf 3178785)))) (node (node (node (lf 95117487743109) (lf 3539301) (lf 990899676335702084) (lf 95117487743109)) (node (lf 132503030833297) (lf 131953878761530) (lf 132503030833297) (lf 132503030833297)) (node (lf 16846135515) (lf 138554572865660) (lf 16846135515) (lf 16846135515)) (node (lf 2007219) (lf 87970325725196) (lf 2007219) (lf 2007219))) (node (node (lf 981886983818403986) (lf 136352529252472) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 8412670144302153367576) (lf 1531963) (lf 1531963)) (node (lf 6510338129) (lf 135799081844748) (lf 6510338129) (lf 6510338129)) (node (lf 2072701) (lf 1071933684510752780) (lf 2072701) (lf 2072701))) (node (node (lf 106113677910161) (lf 131952938606636) (lf 106113677910161) (lf 106113677910161)) (node (lf 141300197695649) (lf 1080969474288910366) (lf 141300197695649) (lf 141300197695649)) (node (lf 131407277777063) (lf 1044923081459916832) (lf 131407277777063) (lf 131407277777063)) (node (lf 141304358772929) (lf 140750642741316) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 128105521225897) (lf 1035945575126450262) (lf 128105521225897) (lf 128105521225897)) (node (lf 6375989319) (lf 8264979113515059462196) (lf 6375989319) (lf 6375989319)) (node (lf 139104127639781) (lf 630578718649188360) (lf 139104127639781) (lf 139104127639781)) (node (lf 3178801) (lf 882793492593016864) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 4630585349) (lf 3277117) (lf 8781641058972081029152) (lf 4630585349)) (node (lf 1417357) (lf 1144040762276560998) (lf 1417357) (lf 1417357)) (node (lf 14430134419) (lf 9150539925943575281722) (lf 14430134419) (lf 14430134419)) (node (lf 13503584176538450182222) (lf 130851011411976) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 96767761850504) (lf 3391859) (lf 130849266335814) (lf 96767761850504)) (node (lf 11363716799950966136882) (lf 1008922874427998292) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 139103053766813) (lf 1135039062526099552) (lf 139103053766813) (lf 139103053766813)) (node (lf 7852433461) (lf 8559982881516640485388) (lf 7852433461) (lf 7852433461))) (node (node (lf 120957017759898) (lf 878307490923020316) (lf 120957017759898) (lf 120957017759898)) (node (lf 35738221912093) (lf 900815593455075356) (lf 35738221912093) (lf 35738221912093)) (node (lf 1153045214564941984) (lf 491571) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 9445872513900345131228) (lf 107762474844186) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 11611218053) (lf 1035935128759353396) (lf 11611218053) (lf 11611218053)) (node (lf 125908377215173) (lf 8486313014205142695976) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 107764152664132) (lf 136904835915977) (lf 136904835915977)) (node (lf 3318163) (lf 129757271130206) (lf 3318163) (lf 3318163)))) (node (node (node (lf 91269532549255) (lf 3260743) (lf 990888681219342384) (lf 91269532549255)) (node (lf 16040468655) (lf 131951865495580) (lf 16040468655) (lf 16040468655)) (node (lf 1761367) (lf 1080987068756918336) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017742) (lf 74771488800776) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10671546515) (lf 3416479) (lf 1044956066809086032) (lf 10671546515)) (node (lf 1564839) (lf 1144050654458658936) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 720650710592782344) (lf 53332690001951) (lf 53332690001951)) (node (lf 2040055) (lf 8191147079233580695564) (lf 2040055) (lf 2040055))) (node (node (lf 122608365609119) (lf 131951999082526) (lf 122608365609119) (lf 122608365609119)) (node (lf 4228341791) (lf 1144024266984898588) (lf 4228341791) (lf 4228341791)) (node (lf 13134568226422340206660) (lf 15570108467) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 9445881521099734106334) (lf 129753110380576) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 6912598055) (lf 963877535526600768) (lf 6912598055) (lf 6912598055)) (node (lf 15570903176) (lf 6862999537914772619308) (lf 15570903176) (lf 15570903176)) (node (lf 9150666052579047833768) (lf 135804450734150) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3211535) (lf 84667093450778) (lf 3211535) (lf 3211535)))) (node (node (node (lf 6198790635083801870468) (lf 3195229) (lf 1062957271447273532) (lf 6198790635083801870468)) (node (lf 132503030849709) (lf 131952939237420) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120967253) (lf 131956429357152) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731837160) (lf 999873890375827464) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 101165338640520) (lf 107214061830190) (lf 8781695135152958406748) (lf 101165338640520)) (node (lf 8120639529) (lf 8486340027006813945880) (lf 8120639529) (lf 8120639529)) (node (lf 140202699579551) (lf 1153057303420731400) (lf 140202699579551) (lf 140202699579551)) (node (lf 8523849851) (lf 9445615748240659480588) (lf 8523849851) (lf 8523849851))) (node (node (lf 53330676293661) (lf 131954482937896) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738222010417) (lf 9371720695450234617886) (lf 35738222010417) (lf 35738222010417)) (node (lf 16443613413) (lf 990890334647713818) (lf 16443613413) (lf 16443613413)) (node (lf 14167680482238421467232) (lf 14898937916) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 10920940896786848227336) (lf 138551888470140) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 1053962173398220994) (lf 1080987067414741036) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 2056427) (lf 140746078945331) (lf 2056427) (lf 2056427)) (node (lf 3375401) (lf 8781695098869074690074) (lf 3375401) (lf 3375401)))) (node (node (node (lf 918820095555379332) (lf 3457383) (lf 1071964470836330564) (lf 918820095555379332)) (node (lf 132504104607889) (lf 954868683783176256) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967070875) (lf 8265105231896812109908) (lf 14967070875) (lf 14967070875)) (node (lf 2056403) (lf 9395814412) (lf 2056403) (lf 2056403))) (node (node (lf 33537319477275) (lf 878294296514854936) (lf 33537319477275) (lf 33537319477275)) (node (lf 12819325083) (lf 9150548914451132366872) (lf 12819325083) (lf 12819325083)) (node (lf 70925010329633) (lf 999876089398845452) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889492573) (lf 8707854071681992327180) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 106113677893785) (lf 878300895061114926) (lf 106113677893785) (lf 106113677893785)) (node (lf 1153027620231119008) (lf 9150539910550412492830) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1108016365787996326) (lf 882803945067020336) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 141304224686305) (lf 15570108486) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 12550791341) (lf 1144031966183538774) (lf 12550791341) (lf 12550791341)) (node (lf 778319) (lf 7896071253637961613364) (lf 778319) (lf 778319)) (node (lf 139104396091597) (lf 8190984947447971807240) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375413) (lf 8560172043696106668064) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 548871) (lf 3359031) (lf 990879885126320160) (lf 548871)) (node (lf 15704998060) (lf 1117015865977405536) (lf 15704998060) (lf 15704998060)) (node (lf 184724396580942) (lf 131954818580532) (lf 184724396580942) (lf 184724396580942)) (node (lf 130307497500845) (lf 84671522357256) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 148439304486918) (lf 3195245) (lf 8560289157077627813956) (lf 148439304486918)) (node (lf 8855301943827497287824) (lf 1144019868133081152) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 53332555767837) (lf 1080989269122383956) (lf 53332555767837) (lf 53332555767837)) (node (lf 9224480056518695862450) (lf 129751768203276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 33537319477261) (lf 963877532842246168) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738222026781) (lf 1117024659184746520) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 1153019920293822476) (lf 53332555735073) (lf 53332555735073)) (node (lf 114852675792889672658419804) (lf 8781650055176219508748) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 106113677861009) (lf 1026927929101942830) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 9150593953745941037086) (lf 565315) (lf 565315)) (node (lf 66527500754985) (lf 107764152565820) (lf 66527500754985) (lf 66527500754985)) (node (lf 141303956119745) (lf 14898937936) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1155205) (lf 3522881) (lf 8781713116566119088160) (lf 1155205)) (node (lf 130304007577741) (lf 1144050657881211000) (lf 130304007577741) (lf 130304007577741)) (node (lf 7852499029) (lf 1080989267377553466) (lf 7852499029) (lf 7852499029)) (node (lf 140203907735787) (lf 8781343808202534502408) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 3252619) (lf 1071977664975962182) (lf 14161240211)) (node (lf 466967) (lf 131955757809750) (lf 466967) (lf 466967)) (node (lf 123709890863261) (lf 1117024664419237990) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980549861) (lf 720652911562194956) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214846491) (lf 1035935127148740636) (lf 2214846491) (lf 2214846491)) (node (lf 68723570810909) (lf 8486313007608072929308) (lf 68723570810909) (lf 68723570810909)) (node (lf 15504023779) (lf 16577495108) (lf 15504023779) (lf 15504023779)) (node (lf 1153060609204256988) (lf 127553684439066) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 15369412781) (lf 878307492936286266) (lf 15369412781) (lf 15369412781)) (node (lf 8412670172895966150788) (lf 9150422822457658785832) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132506789388457) (lf 1112516664463523908) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178761) (lf 140753058660456) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1188972293469052934) (lf 3244363) (lf 999895880608383024) (lf 1188972293469052934)) (node (lf 1071961176731410598) (lf 837756401773658142) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 122609976631447) (lf 1135039060378615872) (lf 122609976631447) (lf 122609976631447)) (node (lf 9372022478413690945710) (lf 882780299124572168) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7895918115861830975622) (lf 3408255) (lf 1062971565098647632) (lf 7895918115861830975622)) (node (lf 2023575) (lf 8264843990133075312664) (lf 2023575) (lf 2023575)) (node (lf 69825364418591) (lf 98415418064904) (lf 69825364418591) (lf 69825364418591)) (node (lf 8658034793) (lf 76970512056332) (lf 8658034793) (lf 8658034793))) (node (node (lf 999903581619609754) (lf 878296496611885096) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 12953575599) (lf 9150611967044938924060) (lf 12953575599) (lf 12953575599)) (node (lf 15638241507) (lf 15839158380) (lf 15638241507) (lf 15638241507)) (node (lf 2105473) (lf 11811815472) (lf 2105473) (lf 2105473))) (node (node (lf 15503515783) (lf 131954483134528) (lf 15503515783) (lf 15503515783)) (node (lf 1486246157188972610) (lf 9298023798844391161900) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8255283307) (lf 140754065293382) (lf 8255283307) (lf 8255283307)) (node (lf 3490073) (lf 8560172040397571784730) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454317793767399556) (lf 3162463) (lf 130849266253884) (lf 7379454317793767399556)) (node (lf 132504104607919) (lf 109963243552820) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 131956697792612) (lf 1794139) (lf 1794139)) (node (lf 958563) (lf 8707854069482969071624) (lf 958563) (lf 958563))) (node (node (lf 10404368998033204142098) (lf 116561319952468) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 16711622837) (lf 1035937875659374616) (lf 16711622837) (lf 16711622837)) (node (lf 9371954918370892693662) (lf 806241099718197260) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 16980599003) (lf 1062926485121712140) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521357631641) (lf 878304193461829676) (lf 88521357631641) (lf 88521357631641)) (node (lf 96716463925156082222497824) (lf 1080962877219045406) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 61029942616163) (lf 87965628260384) (lf 61029942616163) (lf 61029942616163)) (node (lf 141304359002337) (lf 13153910852) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 12416589993) (lf 1035944475614822484) (lf 12416589993) (lf 12416589993)) (node (lf 14832738445) (lf 8486313017503677579310) (lf 14832738445) (lf 14832738445)) (node (lf 68726792429613) (lf 1071984262649856104) (lf 68726792429613) (lf 68726792429613)) (node (lf 3457325) (lf 8191147090228696973344) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597573) (lf 3522871) (lf 1071944679626948640) (lf 1597573)) (node (lf 59927477755949) (lf 131956697751652) (lf 59927477755949) (lf 59927477755949)) (node (lf 22549364817) (lf 9150620987438333214772) (lf 22549364817) (lf 22549364817)) (node (lf 9298240007368015970476) (lf 107761266884616) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 88520417976457) (lf 3342701) (lf 8781695121958818873412) (lf 88520417976457)) (node (lf 483379) (lf 125357748519012) (lf 483379) (lf 483379)) (node (lf 12839366271999406669852) (lf 9150593984532266614870) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8121131093) (lf 6493947545257412608012) (lf 8121131093) (lf 8121131093))) (node (node (lf 10478020867438799962124) (lf 131954482806808) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 68723570860085) (lf 900812294920142876) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010214945) (lf 10737836064) (lf 70925010214945) (lf 70925010214945)) (node (lf 141304224768237) (lf 9445777877827245113356) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 7084274890716363292816) (lf 1135014320159031342) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1728707) (lf 9298185920734395400222) (lf 1728707) (lf 1728707)) (node (lf 132506789404901) (lf 16576462908) (lf 132506789404901) (lf 132506789404901)) (node (lf 9482770506747171569856) (lf 17180917840) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 73735) (lf 3227973) (lf 882802289357127728) (lf 73735)) (node (lf 4228259887) (lf 109961364504600) (lf 4228259887) (lf 4228259887)) (node (lf 134705007206597) (lf 954873085050912832) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735759) (lf 8781370829800298774536) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5838675991) (lf 3449251) (lf 1153043558988234822) (lf 5838675991)) (node (lf 1564857) (lf 1135030261064368224) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 2023475) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16443547829) (lf 8707583855704349605900) (lf 16443547829) (lf 16443547829))) (node (node (lf 6375612447) (lf 1135014318951071772) (lf 6375612447) (lf 6375612447)) (node (lf 95509714830349899919622172) (lf 8264979100320919928860) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1876069) (lf 1466448) (lf 1876069) (lf 1876069)) (node (lf 115457138711704186634616894) (lf 10737909792) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 125356406571176) (lf 1035935129162006586) (lf 125356406571176) (lf 125356406571176)) (node (lf 12027736550504384708614) (lf 1117002670025932840) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136905372803273) (lf 1153057307447263300) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178765) (lf 720660606801412122) (lf 3178765) (lf 3178765)))) (node (node (node (lf 110510650499207) (lf 3244369) (lf 8560280138883256778800) (lf 110510650499207)) (node (lf 35737416622121) (lf 954855489643642920) (lf 35737416622121) (lf 35737416622121)) (node (lf 135254830145686) (lf 1144030867007455316) (lf 135254830145686) (lf 135254830145686)) (node (lf 141303419363561) (lf 990866690986786824) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214797321) (lf 3277185) (lf 1071986461069115472) (lf 2214797321)) (node (lf 3825639465) (lf 9297870665461944008728) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 990866690986631176) (lf 140202833862875) (lf 140202833862875)) (node (lf 141303956185273) (lf 882782497476739084) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 18144022470681) (lf 878307491728326696) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819325087) (lf 7822176178857304195102) (lf 12819325087) (lf 12819325087)) (node (lf 134706081112293) (lf 15973376110) (lf 134706081112293) (lf 134706081112293)) (node (lf 70927023808609) (lf 129754184122416) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 57727112241161) (lf 116561655914580) (lf 57727112241161) (lf 57727112241161)) (node (lf 1925325) (lf 131954818514988) (lf 1925325) (lf 1925325)) (node (lf 15906726115) (lf 122057803939920) (lf 15906726115) (lf 15906726115)) (node (lf 3490077) (lf 1153006175592693786) (lf 3490077) (lf 3490077)))) (node (node (node (lf 147337511141389) (lf 3375461) (lf 1062957271447289924) (lf 147337511141389)) (node (lf 132503030833321) (lf 109963646206010) (lf 132503030833321) (lf 132503030833321)) (node (lf 6376087579) (lf 1117019164847833190) (lf 6376087579) (lf 6376087579)) (node (lf 2056437) (lf 9445795890026731372552) (lf 2056437) (lf 2056437))) (node (node (lf 837756402579759250) (lf 126456924602470) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12416524441) (lf 1144024266716463128) (lf 12416524441) (lf 12416524441)) (node (lf 53332690051153) (lf 76970511982604) (lf 53332690051153) (lf 53332690051153)) (node (lf 17114816699) (lf 999876089399083020) (lf 17114816699) (lf 17114816699))) (node (node (lf 88521357598865) (lf 963877534184423468) (lf 88521357598865) (lf 88521357598865)) (node (lf 106115691323553) (lf 8412553054010376405022) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214782563847118798886) (lf 135800424103968) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 141304358969537) (lf 127556503011396) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15637881001) (lf 1144030866671910996) (lf 15637881001) (lf 15637881001)) (node (lf 6376005711) (lf 8486511175887282241582) (lf 6376005711) (lf 6376005711)) (node (lf 1639378441399468076) (lf 5682227753418909384712) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3457327) (lf 882793492458733600) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 106662426886276) (lf 3506491) (lf 1153009474127659040) (lf 106662426886276)) (node (lf 1450157) (lf 131956831969382) (lf 1450157) (lf 1450157)) (node (lf 14430150867) (lf 131954818629690) (lf 14430150867) (lf 14430150867)) (node (lf 61030076833839) (lf 122054918258696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 87970662154376) (lf 3342703) (lf 122052099571782) (lf 87970662154376)) (node (lf 1532083) (lf 138551888052348) (lf 1532083) (lf 1532083)) (node (lf 139103322218715) (lf 1135039061855010902) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389566517) (lf 693631313797922828) (lf 8389566517) (lf 8389566517))) (node (node (lf 121506840682651) (lf 878288799225069596) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977645) (lf 6862963500321660567580) (lf 35738221977645) (lf 35738221977645)) (node (lf 141302345474209) (lf 12013928496) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304224719069) (lf 87971265249306) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 8265006124671624741008) (lf 954870335466537012) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1459212463387459588) (lf 9298275992726942973982) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 136905372803303) (lf 107756837699635) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162371) (lf 130856648556636) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3162439) (lf 8707746005082144538672) (lf 581639)) (node (lf 11142328850567662002214) (lf 864776900026302492) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 134154714497220) (lf 1144024269400817728) (lf 134154714497220) (lf 134154714497220)) (node (lf 140203773452495) (lf 8191147077034557440008) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671562903) (lf 3219847) (lf 1071986461069115462) (lf 10671562903)) (node (lf 1564851) (lf 138554572406908) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 693629112828510216) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 1040503) (lf 792710504929165324) (lf 1040503) (lf 1040503))) (node (node (lf 88521357615255) (lf 963877533244899358) (lf 88521357615255) (lf 88521357615255)) (node (lf 4362592287) (lf 131954818383900) (lf 4362592287) (lf 4362592287)) (node (lf 64328745918533) (lf 14764925020) (lf 64328745918533) (lf 64328745918533)) (node (lf 141304358887615) (lf 120957017227296) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1368103) (lf 1144021520219095098) (lf 1368103) (lf 1368103)) (node (lf 13490487432) (lf 1080990365681238056) (lf 13490487432) (lf 13490487432)) (node (lf 9150666052579048063176) (lf 16576544838) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3293453) (lf 8560081968405024210970) (lf 3293453) (lf 3293453)))) (node (node (node (lf 110511187435657) (lf 3195219) (lf 990899676335603772) (lf 110511187435657)) (node (lf 1369129474381414440) (lf 837764098355052588) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 8120967255) (lf 1117010368754810966) (lf 8120967255) (lf 8120967255)) (node (lf 132507057856689) (lf 1071931485487415304) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 828750302635278472) (lf 107212988088350) (lf 8781650099156684619868) (lf 828750302635278472)) (node (lf 4362543129) (lf 9150395792063801491480) (lf 4362543129) (lf 4362543129)) (node (lf 123710025097375) (lf 1062947927477813256) (lf 123710025097375) (lf 123710025097375)) (node (lf 1121531563521933496) (lf 8560172032700990390284) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 53328528793625) (lf 1008913530189774888) (lf 53328528793625) (lf 53328528793625)) (node (lf 17114325151) (lf 7895981169550786134046) (lf 17114325151) (lf 17114325151)) (node (lf 16443580645) (lf 98416626024474) (lf 16443580645) (lf 16443580645)) (node (lf 70926889590849) (lf 573500) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 10920940896786848227366) (lf 126457260564582) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1794243) (lf 8265105209906579554348) (lf 1794243) (lf 1794243)) (node (lf 16846282987) (lf 135805524607056) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 1153006175592775706) (lf 3211553) (lf 3211553)))) (node (node (node (lf 95118293082253) (lf 3359079) (lf 999906875724660804) (lf 95118293082253)) (node (lf 106114751733905) (lf 1116994971833925690) (lf 106114751733905) (lf 106114751733905)) (node (lf 14832853147) (lf 139654084493438) (lf 14832853147) (lf 14832853147)) (node (lf 2056439) (lf 96766418878476) (lf 2056439) (lf 2056439))) (node (node (lf 981886983952621714) (lf 138551552508028) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11585104751533025091634) (lf 9150539907251877609496) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 8657838175) (lf 98415686582284) (lf 8657838175) (lf 8657838175)) (node (lf 70926889607277) (lf 1152998479011381260) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 123705863954577) (lf 131954482970668) (lf 123705863954577) (lf 123705863954577)) (node (lf 141300197630113) (lf 1008916278297755678) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365787996386) (lf 1071944679626792992) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 141304224751857) (lf 655430) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 128104984289417) (lf 131955758227542) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449731143) (lf 8412553066105004310580) (lf 7449731143) (lf 7449731143)) (node (lf 139104396091621) (lf 630578719320277000) (lf 139104396091621) (lf 139104396091621)) (node (lf 3211569) (lf 882793493264105504) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 4630618117) (lf 3309885) (lf 9445723845626832846880) (lf 4630618117)) (node (lf 1941677) (lf 136355549569144) (lf 1941677) (lf 1941677)) (node (lf 8043744303020015894674) (lf 8486511182484352008250) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 13503516619794991923246) (lf 140746616209416) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 792721505079361672) (lf 3424627) (lf 140746078945350) (lf 792721505079361672)) (node (lf 11363716799950966136882) (lf 131955623592020) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 123709890928845) (lf 1144046261780856928) (lf 123709890928845) (lf 123709890928845)) (node (lf 16980582645) (lf 8707556834106585333772) (lf 16980582645) (lf 16980582645))) (node (node (lf 120956816408716) (lf 109964250284060) (lf 120956816408716) (lf 120956816408716)) (node (lf 68723839311917) (lf 6862999529118679597084) (lf 68723839311917) (lf 68723839311917)) (node (lf 140752589668512) (lf 1466428) (lf 140752589668512) (lf 140752589668512)) (node (lf 1153060609606975724) (lf 10335338522) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 15369347241) (lf 131954483036212) (lf 15369347241) (lf 15369347241)) (node (lf 125908377182341) (lf 1080962877890134056) (lf 125908377182341) (lf 125908377182341)) (node (lf 136904835915945) (lf 107760126132292) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326211) (lf 130856782774366) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1122313) (lf 3293511) (lf 999895880608301104) (lf 1122313)) (node (lf 131403519221927) (lf 1116978479159509020) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839151175) (lf 9150593972437638709312) (lf 5839151175) (lf 5839151175)) (node (lf 9372026984762366017710) (lf 990866690986704904) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 14429642899) (lf 3441021) (lf 1062970465587003472) (lf 14429642899)) (node (lf 1564823) (lf 1144052853481914492) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 806241099449761800) (lf 69825498701855) (lf 69825498701855)) (node (lf 2089207) (lf 8560081960708442816524) (lf 2089207) (lf 2089207))) (node (node (lf 122606218076311) (lf 131954482855966) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228243487) (lf 8265105201110486532124) (lf 4228243487) (lf 4228243487)) (node (lf 13134604255219359170628) (lf 15570722920) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 9445881521099734106302) (lf 130852622024736) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 11745435815) (lf 1008913531800387648) (lf 11745435815) (lf 11745435815)) (node (lf 127556839309448) (lf 7084360466799689891884) (lf 127556839309448) (lf 127556839309448)) (node (lf 9150666052578913616040) (lf 135804584968262) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3244303) (lf 990876586591354906) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7379382255801213173892) (lf 3244381) (lf 1071964470836232252) (lf 7379382255801213173892)) (node (lf 106114751783081) (lf 109962840899630) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510256153) (lf 1117015866312949856) (lf 6510256153) (lf 6510256153)) (node (lf 1085498367919587504) (lf 1062924286098538504) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 101165808427144) (lf 107214464483380) (lf 8781713149551467921500) (lf 101165808427144)) (node (lf 8120639513) (lf 9150422813661565763608) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194702) (lf 12013633548) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 8389615675) (lf 76971183226892) (lf 8389615675) (lf 8389615675))) (node (node (lf 53330676293657) (lf 1116999921246863400) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221944865) (lf 1080959578684112926) (lf 35738221944865) (lf 35738221944865)) (node (lf 15906676933) (lf 999897533902471194) (lf 15906676933) (lf 15906676933)) (node (lf 14167680482238421270592) (lf 15570108476) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 11879653543) (lf 139651400097918) (lf 11879653543) (lf 11879653543)) (node (lf 14832738501) (lf 9371954890327439704108) (lf 14832738501) (lf 14832738501)) (node (lf 1941613) (lf 140749501890640) (lf 1941613) (lf 1941613)) (node (lf 3408169) (lf 7231916398394055458848) (lf 3408169) (lf 3408169)))) (node (node (node (lf 918828891648401540) (lf 3506535) (lf 1153029265336959044) (lf 918828891648401540)) (node (lf 7084346957107568115856) (lf 1008911879311720512) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14698569883) (lf 8412679184486756958292) (lf 14698569883) (lf 14698569883)) (node (lf 2056371) (lf 9395896332) (lf 2056371) (lf 2056371))) (node (node (lf 51129505521691) (lf 878296495538143256) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845856923) (lf 8486511163792654336024) (lf 16845856923) (lf 16845856923)) (node (lf 6510321745) (lf 999897532962947084) (lf 6510321745) (lf 6510321745)) (node (lf 70926889492541) (lf 8781641047976964751372) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 123705863938201) (lf 878304193596047406) (lf 123705863938201) (lf 123705863938201)) (node (lf 1153027620231053472) (lf 8265105202209998159902) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1108016365720846502) (lf 98418102419504) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 141304224686273) (lf 15838576710) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15772016813) (lf 1026943873429831776) (lf 15772016813) (lf 15772016813)) (node (lf 909391) (lf 9298023803242437673012) (lf 909391) (lf 909391)) (node (lf 139104396091565) (lf 8559919828922833928200) (lf 139104396091565) (lf 139104396091565)) (node (lf 3391797) (lf 8707745996286051516448) (lf 3391797) (lf 3391797)))))))
set_option maxRecDepth 524288 in
private def p35539 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22dc4265213803e0126909806c808f01240008046a4d310948d95267857e0de2932c42f085a49828d8c6c32361498e2ee85db0d0d476e23891da8fb720843ed51af8d8646ba930c5d70baa1a1a92fc701214949761af8162a4b70b841bc52598272485292bc47d01e547fe28a91fea4ab1cec27252538e6a190a91bc027246d49461c88686a49f1764926c21d0409206e45b881aa4970bac1bc524989e21242923c2e906f549161ac8254a4870f6c104524187e63dda91fc027245148f623e80f6903b224c40e523b841e0834773523990421ee291bc21d010548d632787310c851f6644987d8a4671fdc12a485d916e2172918c87b115e2322917c50d081d48b6445911b092148ae2ec83dca45308740d6522588e21cd4912522788e2489628884e4a447176410252218a1e103a90fc6a90e3d48760858490a4370e341f180290ab20e8a90cc5d90411485e285840ea42b11f407852138f72208442a840ea423046c03e520f803601b2906c40f04ae482e3fc8852a4130f0c8fd52078d861afc2745205879a0f24901c6c30d7e137a900c01b00891f3644987cca3ff1cd427251fd804a018a8fdd1f300d947e63828213021a17b4154806e90c7223443151f786e20dd416451f58532005a8f9c2a90bd947c627f850d203144ae00d81d1225543263ca86310f1d1fe643587f889ef13dc86484f509fe4362864c4f7218613b486444f789ee142c28090baa3df00348f6c3e9010544661f29118a3d706ec87051e98a0e103a446c86b1119139e1f1808289c7139c1e984e28c5f0f541ed84e08c4f18bc31383dca3cf02fc22551698d7e0d448b447418d7e1d028f2c6e90e3d478e17881faa3c30a5417282a2a3bf010c3ddc7bb116a1e9a8eec2b3055e052a8edc513096547661c3801f080e0e5c8ebc82d1099475600f91d380da474620391cf8f72208442a51cd86960dea21dc6bd08751eae45387aa8db31af417685af0db1472e35e86d8a313108425648c3a312230a8e4c7bd238f22dc443510b8d7a442a8b5d16b053d4716179910aa37b16c48de51c386961dcc1c042f9851e038c17c51c1851e0be28dfc8c5118546f635e82f10da511be237813101cd46ee0c2837ea37306041bf51b7a35601b2416c8b7105946d641b8884a3670e1c8d6c01f235a01aa21dc5b5087546c606191af882e11328d6c39723571ee44108834a35320ec45387bea34f219c45a884a904f209c41488c09023231440851a582063c722cdc59b234707042bd51a190460d9a8cfcf311cf603ec78e45438a861a1a8cec147053d1f1e35e82f10f8d466e35e85ab0da5466635e87c6a2730a3c19e80e30d6a0b7c0569138a32f1af4178869f0b621b4a8cac3550c8145ee353917aa3270ba41a5827906f546460eb91038556440c3ee5139826a0aac89c87d0900b04347af47a38f46201214fc28d053d463e35f86e30e79463614a82e10d560a8a8c5c1311e2d462646288a88fc722643f151878bfe1c8a456c8af115946163538720a307169433251818dc61c7a8bfc29505c20a8a8bec5fb03653c6e07d8f1aa2f717dc38f41478ffe22aa0a1c143057e051a8bcc2750cc945de3d888b70fad45d678d81031eb545ce3558720a2e31e8c413487d913221f28b7c6bd0d4245b415886d291371af435282e70da51e963d2889b0cd545b6293857aa2d7208c3ffc8bd0ffd45a63778740900f1e9440382aa8fc322bc3f04877918a21da8b3c1c50c5a15f23e3c69f0da51e863d087c6a2cb0a5c35f86ef0d0d458e19d91618dbe0bde14782f6a2bf21dc46287dca2bb1b8c39f515b8ba608128acc2ef22a9455e05a80dca2ab02ec06e472788ee03c2391c7270cde1c8a8a9c6bd0d422bda8a8c6bd22a12be6354872487071af457c40df8cde19f421a40d981be0acc06c437f87060abc1bf515185e21a8c36b514f988a32a43a68caaa29b046c8a5c02900f945263568562a28f1dd41a5874091070bbc0fd479d8f3a220a8a2c22907d2009c03f5143a242448c8a0c889105f229c417513f85d207ec89ec2bd06f544ee17686d8a1d300a48745139915e202a89bc6bd087544d601483e300fd10ee17886d8886710cc339843aa267088c03f47ef91321fba57ec1c10af92bde17886d695e72bcc57b8afd08a22c0a898c2f30db12be617986d695e72bc457c845315e52bc622b845d15e144be0e285270af144b635086d0a25701b4894c253224f1ec445b87f6a24b08f43205123870e14d400e83988f3701b43d9879b105e0e62890c5350bd5447e170837ca23b1ed488dc89310c1106620c8686a233174c1ee51178442183288ac4790d0d444e01b911184620222887c47d07b944360188044a2171a7c36a510985d60e02883c8bd113920de45a8836a20b0aac3fe9103918a201a880c037011143fe0f88060a1e30d5c37190f0a1fb1ebc87dc8b50f7543e606982c88f9322d43e450f78f9622dc3de42a9911a21ac3db42a7854e0aa41b550f5890a1a5438550f386660a3c18282f6a1e31afc26c87670e8143be36081c1059143b61a886ef060143ae0d18016a1d30f8c1d150e78d7e18e4872c1c50afd329e6538c7f8b0a2ee257ac45d08c6115c57a429d859a0a3418b829c95eb2bd463f90e38176112a649c6b90d76324a5f4c333066a2fa2870c5230add2b5e16682d715ad2f8635a86b917c1) (ReplayFast.packedGroup 6 0xf8432b85510c194ca60139328911317ac444882f07314cf60f8805ca647193c453873526454cee39a84de81831bc418040bd817a030400b5339a1f6021a3e6c7cd0f82021a99bc43709694cd637e85eea667086495a510f8802443a998c4ed091d4cbe37e85eca5e74bcc1cc407b804e01ea996c093264d4cae966805c80f7087403d5329843201ea8a5c3e322954c9e10c9134a64b00bc888532387b618f20c7c09506ee063a990c89d10f10a1e04a81f7050d4c7e32384e3263b15941d8c43d07614c6e2128396a63308ac97a40e988da03a298bc5ed078a124298ac54d0ac21a1a989c47d114d4c462768490a61f15a41d6530d912a20fa985c02303d20172984d2b722014c1e00d806aa60b16941445303803e0e5a980c02f010d4b6e96d805ca5ff084490752fd8a8e4b1e2b9852ca52f00bc0215277805e0222938c8270e1515d62ba81c8a4ab01b491ac0010111489601b91ff88820eaa8f5c231220144e6098846f21c3001404341f38b8608c431041e383c607cc1644c7f806e0eaa578c02f0f5e43ec04448d187be4bea467c01b258d231633b9296917b13fc93848bb87da102245bc38724ed22d60a79138915f175c91a48a7880247fa452c40124a9228e35c91ea91431ac421b489f88c62bc244cc6b921c115c635c85708adf1ae42b74397870e0e5a1cdc38707350e561c3839487330e1c1cc46c98d6a1b22397c6b70e5d1cb635b872c87630e241d842fb851e0bea1d4c38907510ebe1c483ae875b0e241d6486d8b0631fa423c58318e50a8614682a087570e241d548298802489240cc82910311fce41487f28fcb20a43f24821915e211a3cfc8af0f3d002641080088f8b20843e24415916e1052406c8b710191f3e43687ce90e7226443947e791321f9a44ec8bd1139224e45e88ba90e322f44384813917a204a3f4c8c50fd121ae43588d0903f21ac40f48919126233a3ccc8a70f31216645388589077229c41d480b916a202a3cbc8b50f2d219e45a889090af22d4433466b914a19aa424c8a30cd5211e44f866a908b2284335441590ae10521e3c849078d210e42383c6901b21141e3480b90860f1a155c80d05551e7e40582aa80131e7c00447998f3200223cbc797001144061fc9100a5f700941d151c58d7a471236cc7850db1468e36091a28b371b042cd51e7883a479a8aec6bf22b9466e178919aa2cf1b048b3516f8b2245ba8b6c6c122d9464e3b99192a28f1afc8a351318d7a44c2896c6bd225944ee35e913a95ef1af457b512f8d8244ba57ec6c115f91cf635f873c95af0b6456b47458d7e1d1239fc6bf0e7d107e1c7841e8daf1af436b46d38d7a1b4a368c6bd0da10e861c683a08e871afc3a140a9853202a236ac6bd0da90a8e14a82a28af71b042bd50e58d8243922bfc6c10afd15de3608576853b1a6c14e45798d8215e22bec6c10af914b61c8852c874f0e341d343a5871a0e921d1c38d0745438e36190e288931b0c224444b8d86112a227c6c3089d4bb61c692eca32f1ddc8cb52f9843e456a8a9c5ab22a5324e35a8c92a1d30e3487452f7884212ba434c89310d14bd610b8204a5e720b43d452f1842e06c2977c1ad0d5e45fa94cc1eb03611ec603687b1116e4a62976c02b07be10bc2b083a6a55b11d495652eb83964ba629781b0a5cf008c00b52e588820f1c1d58845116e20e2971c3c907a612ba44ac86b11294b8610b81aea5bf15142aa8686a5bb0f7c1c683bd07454b6e1b992cca5b31ba410352d78f521ef402180870192048c0c852cd80724b3296ac36f04820a1a969c09307ce046c10c8080a5a3008c967c1e903614afe04792bea59b00ec16452cb812648461f39210a593170c31052c7a402010c16d9190a58b14bc2f7458b8ad2162a8a6c3df01264532961c2ab101622bc3f68236a5831004238851309c1457e8af81d6a57f0f9c08d92bd804201f295dc45500851eb641087ac8f731ee4410885508114ae608b8726a56f08ac102406783ee0196032800b00cd4ad62ec823d04094ace3828490a56300c490052af819e140c0b2510780624a22404c2ab0cd6441c40452ad88e61a1a3cdc01f0f3507e60fc82c8901f0aac414880e8f9722dc3e552ab8bb60822954c6cb0f293ebe7d78ea31d2203fc7644faf9f5e03ec0848fbe9f5f3fcc0818faea54f1ea4952c8b70f614a8e1c783dca5430d947b2529f871a00ac1d15279803649e2830d0570dfa4182876c2091fb30a5c8764861937e27343a789c89063218444988309d373f6477c81051d353f66080810d1fb14a763768740a5371c142f65127a24e095294cc7a900854a3e0838e829f630d249478148946f0dfc51b4301852e0d3c1804e8d9d1a041c07e810b1d313a367d8810d020a3a327d8cea902023ec2916c3c307821c1491652978cf6175c2bd8646a52b2a1c53f874f15054a4e2848490a5230a5c180528f85660de2226c6c308994a3637f8705203d4a2e1af8254a513033c02152878bba1a1a920c3f924814a1610e9134865f0d841975283843a081a940c6cf0f2521ee457887aa4ff39fc0868f848ff720843fd527d832a064493dc2eb06f548b691685eca4f30744886523380ee292244ec89d0cd51f4e43687d2910f221c45b9232a4ef007c29a879aa4eb140c24752738e721a1a938c3c1084a49be207848f24db2174426526b910e)) (q (ReplayFast.packedGroup 6 0x536688e848ea9af213420454d588d20fbc40654d38f664a94417884d072e101c21084eb09611fa60eb82370fd21f72a68c037075912dea60920e896312c41e684b6a99f13fc20354cd81f6084403754cb85fa0bfc39f54bfa54a43eca5f806aa8cb007ca32455b8042156a8f9d1f300e1532623e813909c1078e87c81e2a98f174c10354c5884a530e1cb8831091d530600d802f24ee021c9008043067e02b412581b9119d078e04a81e2a97f000404354bd884a1232a5dc031075552e627f8425080e52de8eb8396a96b007c035455b87d2156aa59c1bb0b0a076aa58c1ad0362168c44d54af8e861cf415786138cde1b522dac5b515ed182e30583cf0c2552b6161857aa28f1b8c26891468dcf1b9437383dc86830d0439654ab8b062262a54c38d07be0f72a53c3e7023612baa52d15322a20e923cdc3870f35528e2ec92f4a9430d14948549f8d2a122c385549d86360a7aa4dc76506aa18c48ae54998dd24a441a692f898df1d34634c33906d531963148742975f0cdc1b54bab8cda19e421b4ba998ca2ebc5d585831751319663485890b0e3192634cc6f0b0a31a2a4bc3ef080a469c264549587e61024a258088a927173430754918dc61d02924c46924914f9e3d992a5105e4f9c1cc548f88e2523620083dca91700ac2ac9298a5bb00ac96e548987e21022a20c3892881521e45d9485a8964402a41c031290351f4987547f8f3a20faa3ed439117551ee10b83db08ee11d4102820704764a42a3cc72b193d51de1ab8744a8eb14142025473901622142f65471804e44ca9f3c0310f5220e40218045075a0b6c9f353db8b9a4f6c1ee546f8fc62002a34c1d728d214eaa36c3db0c1951ae08b8477095d51a643887dea8cf144499d5465821201aaa31c7ab220d5186a1e8406a8bf1cd4290862ea677100499d545da6721e9aa2dc3c722361232a2cc7990f65514e9529453109a101aa2bc5d10b9e10bca2ac42d0d0d514e01887af0f6620dc3d583ab08b2010aa28c3770511513e283944d824e0fcca238406a8971f1442a54499016212aa23c84b21f64c02a22c127010d510e2838406a8834c3c2e18842a87f212c202543d8f5a2152886d10d075950ee38c84aca5bb157c96e54399076213aa1bd1cf00d550d69368494a86749ac45d5431911a50be4298408a85b006c2f582a900d950ae00d94299176473c036542788da2032886c5852219509687d87f4a84743eca0754218022018aa0fc47d029150760489328a637007498d541b8b9a190aa0cc0f9246d505e1de90e8a82b1ba4948537587d24dd2a09c7ad00894ffe23d93fe8a9311ec23c8548a8231784406540f806e0fe404348439076210aa06c82d0731502e3e293dea7770ecc9dd54098462022aa03c0f100ee08129f7c02127dd44461ff9110a80b1bf42848494a8070b4c36443518dde0d4439f540191261c222adc091044e01fa2a4c5490ab61a1a9ffc5dd07b94ff622883aaa7f7049c98053f987c648da9fbc55903654fd610c8082a7e7110462a53f180520f8c9f7c091226549d62129274a7db0f9430653eb8186113a0fcc1e503f146b608491ac82c311540b053e9883a11329e9c3e127a54c3e1fb930ea7cf06ec8af88a2a35b0e248d653e5a4c2443a9f1c4e909c21cd429047ef8fde08da9f0c123010d1f660b087c18fb21f029efc3fd025e021a9eec5d30436195c30653db87224dfa9ecc03707f2049c07d808721fa01aa9ebc5c30bd54f562e6910ea7a7157c9ac53d1819e4a5a9e7c01f0a6a4f369d6806aa797176488753c9840a081c0df93c7869a091a9e0c3e927814f16010808f00f94f0e1f48229004e020a9e0c22101054efe3dd8044a77b08c49d853978d4a4e5a9ddc3e10aa24bea9dcd3ab2201019e04a8066a67b008c99e53b78d4a0a8a9dac56918a54ece11c8204a35b10948d653b187fa04c404553af8a2e12ca9d6d1ab07314eae3de92a500d94e7e1f2939ea75306b40d8855d05454e9e1d6822b0aca1902967c0250abe0894967485f9076217a9d2c79d0b194e8e95686870ba20f729d0c38d07c20f729cfc60d0c221c64331539da2da19029cdc3fd24ed4e6610d860ca53f0f8494f537b87fa4dea9cbc2e70da94e561ff937da692022294fc55f253d4ac69be92b0a7270b9c1515391a1f64d24880538f875a4e368d49100a717087c0d8538988ea11dc94853878ba6086c1025385841601b29c1c47f0d0d4e0643c88710a754dfe1f2860925471c6c38992ad25461a1a93cd37d24f14d662e6822526b14df6953920ea6f704c4043533f8ba6086c99f5379843e18329bbc3e90042023c9bac22100fd4d1610f9344a6e74a9403841e383c601729b8c7150d0d4dbe1f287190c114b6e11292daa6db1ef4952806ea6d7024c1139134a6d300bc02253678056157c1d3536586a21bbc3a245438a9e150a9b1c5270af1211629d887310894d863b18720a6bf0f241ea860ca6bb21f4155535b8b9a4d66326860ca64b0ffc99253578b9a192430653458056157c2e99345036a06c49aac2e305454b6e011864d012a07a414192d5051208fc96d90f981aa43e2998c46926614d4e41a9351a47201aa9a7c397106e20aa9a6c6c719094d2e32b85530c194d2611592f8a68f0d3494844cb899621a441e534587c2156c30886a9074d4d0e41c92a500d54d063548720a67f) (q (ReplayFast.packedGroup 6 0x28415980a9002e00b45bb924116de000c04494950f7a50347684b7780de1ebc87d9241011102861eb92cd002e02845b7924100de1ebc95290fb109a44042048f7696e3007c9e64b6f88ee11c45b7846f1d2e521c74a4b6f9dde521c7714b4987b64bf42ac92ad19be2d165a2801f1a492bae1ed80bd0322081c90c819d0352067c121849b15d64bf49568fb907b64bf495682bb08e611c4032844b0b52227a575c3db08ea02f40c88207243206740d48aeb032e0dd40cf8245093611cc2388b49262a0aec22586d7113d2d261ba85630d06149c6ab932b16912d8e05f801696930ee42248ae295ef2a445268587152906760c89219017a0f6c103820b093a2c9457b819d036600640158b4925fa14b431c862d0f2206041dc8a92969308ac08d80f9255a337c5a2c0710f5e43eca77419d84860f6c0ce8b451f724ab25a2c23d04864bf429691e318f92bde0c89219017a12745928af71663008c0d94b25a2fe0a8c17390c895ef07c41ed80bd00460644575849b24321274592852d15ee31f2592c47308e20f5c95691a3057647d4225804d032e355c44f419188ee11d405e849d1fb24a44a5087910f1e0abc32786d6817b11dc0c880c1285e11dc0c880c1017a2baa572d0c9243102f60ce819108ee11c41eb8ae5164a0d3c05e4b2595ca0644575c47708e20f5c57980bd817a052a572c47703220f6c57280c1040d2b960d48b25032211c423b8aeb0296030c16382bb07b6030457292190c7214b4011802b255a1c5c25886a30b720ee45714b2583520644238847715d6052c06182c705760f6c1e98ae50c8608f45988499164a06643bd889e96630f6c1e9863d08e211dc8ee84b10f161a8c64192ac95d70d4c1a7921895cb193c329819108ee11c41ed80c1164a48640cc82450c5a1dfc3c2814b0a5a12c415d82c7255a10bc1da8ae395c62cc4572845715d52cc622d845918bd2b8e6288ae308c6315a592c07500460262579c353243124f61f9808a85f70ab436b419188ea11dc23883cd03260ddca508af309621084647842f0d5a1a8c3588bbb0322193c17d893d16622c947ac8f611eba14d409884f517012cc67b48b451ed92c965988b250a6a2d247a7820d1f992cc60808b491662038c614832717ed2d2629a92371d0d2cc65c78b6f061e2d8a592cb49164a0c3c5984b45a9d6212c87d921904564ec2588c4f516170fbc206493d88ee11c449e8f249583475c204493d88ee3ca47908f1d0a6a0fbc204886da3ae0e5217dc47708e23e6c79382fb02623d7c0808e851f124afc27a83bf16ed0bee0988b0d1616118c560419195e612c464786a3032611dc23a94a10f16064431c921883230f3491b83db07a619041218af30962323c35686b10d4610bc210819308ee11d4a50837706ea0d640c8820704160beca08893d03f630444368b45184e2c445c542fb83260ddc5798c8f09621ab4351819128222edc0c9847708ea52841ed837506ee2bcc64784b10d5a1ac45dd820704160f4c320824306b206442418fa316e2305c0fd82fb03a2386a60bc02300b206ca5b8c3db07a61904115847716e2305a5dbc19308ee11d4a5083db06ee2bcc64784b1085e081c10584211cee3f347a1486d90da329c2c48bb6927b0f6c103820b07a6190411580230366016449e4c119e9a3a147b782111f992eee1ed83cd0c9618225d2c69128052e7e3d188c09623038c5888315061a3042588cfbb1f9a3a4217dcbbb16a62c445cf8ba50dbe1a5c18a80e30e1a0beca78c811117153961938f549f9b007c8db83969f970f6c1e98d1b8d821afc31e4c8f95e6064c1bb83db07a6323c7e687730c8e08ac258819308ee11d4a50835903220f347e594e51a3648dc04c542f87b6081a68dc3cd278a11cc23a847107b653c4a178d019a3609543fb87f5254a43ec68094f31a4534069d88d00a9e7040403754f187b6082c1034d5f9abe09547a654eb87e61022a72c47308ea11dc1ed8d0d285f4ab42969315086d43de01794949f97064c23b8475294206441ed83d7040e43dc03a8fcaa1ef02640118fca9f9b064c6478d5715e612c423b847529420ddc1ba819108e60f6c1e683d30f16190435f8243040e4a0c7e6852d255a43dca08d4eb0b7143de14a8437005606cc1d1805903f53f360c98d570f161afc23a847303523f3498a84b108e610da82cc79b1e853f361ed83d30c8208ac1eb8fcba3ea00b4a4a8d2e9f730f5c15d803d23e93ede12a8d5fa4821fe4a174d5787b60f4c3b787850c79323e23984710892064c1ba8af308ee11d4a5086c1243231f47db862d08e2323c9568b711abe356c6ab844109ea31427dbc59d0dad323e90c8c7d190715cc36b4c179f722de47e6493d88ee24f45b88fb71f962de612a942522012dc660b8b3701c62de249ec477127a320c78e493d88e224f45b8813119063db25b8cb9316ce0c3c5b8493d88e2119c7ac83f3191e4ec409887bd17262e2c49e9410991f4164641c53518cd11be9d890f708dd31f631c862d0f152bce0c984990ef6539444fcaf3113e31f422c8455190931f6641845f191d227e230889f08b631f2a77d1011a5153b69668062a9d707c404c54e9975a319c2c48c72a9cf003400580c6a9cb11cc2388448a9c71ebc03654e18b860fc44055339a6721ebaa6fc5e52893512420554dd842217b2a6dc12309c1) (ReplayFast.packedGroup 6 0xf941ed85f30969432601883aca0b308440364fb981f24bda771c21124113a561f98f8c90630e5c418848c9d23154c3054e6b8b1e44ba71bc49126a22192710c0a7083d373e238851128753646a6c806e9abf0fc47cf4d5b87c60e826abd1cf11751036285840c989b1b1c6264d3f830e015c06c4d0d84ee491a680c101184d329e01483a6991f51bc1504c8390a2101a63ed2a52709314613282049013148c4044c298176113260bc02f07e63046a30804297ef002c0d94371805e0dc25f9ca3f08ba28ea5e1c3df074d2ef61d6943908112eee138837e976f0fb45c7c50d080d2dde1828a64964b0f7c58cc025074d2c5e21e8b1587f231fa57bc3f3080d2bce098930095cb009c51ac21d00fd220e1f3811b01011ec625086a90e3915ce26c83570e85127635a82df015a1e7a24dc05b0b660ef224cc3d7004600ec00b439fa62a06a2188ca6915020c0c53a41a980560e9a060c31d06460c445f940a1814202e458a8303163102e60508307061a2efa050cb17177a0c645e140758e2e4aa2028d055041e40b2025c3db00a206a438b804b0c9e4bf451a404b8352126405c805100ea02841ed83d30096061c1ba87690efe3f2c321849b017a0ee405d8a89152a114c545404b814206a40608573073e12742398477032a012c04c437180361ec2060c47708e2030457983708097034c02580a9176d15ce23b83db07a608f432992191fb2190a1cfc3cd0352127491b4371816e052a0d4c0a100ea11dc23a8b8f15ca061c2b980b900a248641b881a91f96126c1db8a9286e31ac459241a98c9e01d423b8475171e2ddc90c8c7d01422b940c3837106b215cc0d480b900a24864121839f175643e21cfd2190486220c1df8af708e60f6c21b86ad243208ac7c48c111abd06a603a80a108ea11dc17590c917ed02e6028807501420f6c5dd8499085e02e41cf81a9056a0bac95687950f1e18a429641a9977602e41cf8075093210bc0d48051014211d423b83db01ba0b1c956852d18fa2fda05ccbbb093206a403a80a1182e43241ba80b901b9305e5dd8075093211d423b8bf7971e48623f9c7f311012eee2b983cd093a48dc5dd40b987ae02d605c80b5002d2eee028849d035211cc23a847708e20f3401583a728f64c5416382c11f961dfc04c814b032928d67e592ac835302842398477079a034c01280a903520e840298bb68ae701d4050847508ee12c45c7817d15c906a624c807516ee028495f805108ea11dc23883db171e4864115849b21920d64103820b1a023432028c07501420f341eb8299052e48642b981a9004a005c025805300a20e8497d849918fa156457b8d3e8ae70a5c90c822b0142032423b8471146a43dc6ce8dcf1ab6007401785729693475c2034b45803a010a51ac3db052e081c1059219045611dc2388cb5257e342c5a28a351a492d166858cff1b2204045a24a35a7621ef49528cdf0f77007c03646cd87e60222359c02f23be02220d4c1a90141164632785be8ae7010c3dd93b083530ab415d80dc817b090c12282c880eb02f405082f30dae1af423a847707ae06a408d92bf01ba455c15d82bf016e02e49569291002e15cca178d5700ea06520d4c2f30dae193c35e847707b60f4c0d485910c7a3f64103820b0c9e0f6c1e985910c7a1d8c320822b0d7a11cc2ac8b49086e03e425841a985460f6c96392ad05320aec0d480dc817b0284179847708e21c5c35186cb0d4a1a842588bbb01f2046c976947b07b602f224dc243048a43e20d4cbb700a22cc205ecbf704161b346148f71296a1ebc7ce8c271e510286050867107a60f6c23b8475017a127464180bd01f231440d4849b042201bc3db87f9014211dc24e8471045628d4359821100de4a9442686cb182d28d697680a08d674914864449b81424bb405e847708ea323c122929101420f6c24e849b146a193c3658c7d0aae081c2dc819b0d6528d6628847707b611d405e8a35191e08ac2388f7101f252d4952884d0f6e1fe412292910352028424e8fa3040e082c12a825322560d640e590c90d4a1a845988e5f162239aa647c0a10ce20f4c1ed847708ea02f424e8c83a4323f649488b8f0c8e0af4365857a98a311dc05e811b01f211c43664bb787ae4b9a5c5c84b08111b3673f8e831ce60fcc61384f5287d06a605083db017a046c07c8b8b03521b2c36686a528f62eda614c06f254a213460bd4eb00de1ebc7c48c17184e4f3c83b4c278f9243ec1fe9138982f4f3c7e14bb79e8e39dc5db8c1184162fde10281b5035e090c01181fa976f0fcc17d47b98f7201b20d4cb8b014219d433683db08ee11d405e811b093a126c07c84710d662ddc5c79219045609148648e7703020dd497682071e86082c0cd81a5296a4cac3d790fb176e0fcc93b8e37035238825dbd04703523ed25c5c0bd0236127405086a116ee28d45c54b8f9fb252843c74b8b9cee3d047a7852f04264bb482c4b7786ee194c3ca4a35814202f424e849b0c962eec3508795030228d454f846115692dbe1ba932a833b14d41cc41918c96524a050c3db017a126c0c8819d01422bae10f8206913f14bc5b8446f87fa0bee3dc806e83534ec423787bd00064dca0cec6c30d7a227a050c191243208f405e811b07b6081c0ce81a90a5e082c122822b07ae11dc23a849d01f211cc5758181013243245a482fb262a)))) (q (q (ReplayFast.packedGroup 6 0x11b40818490ab97396427c8e50ab930ee447255c7879a0f6c30755c587ca182c89c8610ab87041c7ad55c19e6e043479755bf87e210328d5c07123560e5a0fac37303ea0a22adec01f0f714e662e99398ab770fc41f6900eab7313bc2829024ab6f0ed403053a387ca4e8aac6c3c92b1956d6018910cab07560caa955b38cae3a42ad8c3f107da429aad7c46d08d23f4aad6c299052e03d2ad5c3f11d29436627d850f21b150ee0f6805ca70715a4a1d448189024e0aad4c207268e0812a4cd4990c21569e1f794b8a3af475c207546587b6184245ed46502124a9442688bd288556964268b0aab470fc4ab855a1a3a201aaacfc00f03590f561e483d50c21567636180c30591039608080e4ab3714bc9685599803e560c45d5597873256568eb8b0aaa9702dc06d51a78786469aa20c3f728814e9e10993a6a4ab1a4caa5524587e64952413c757104d03061fc92448173030405c559387da510aa3ac3f128e94c8e2009322a9e700749444d1d844a34720a3c2d3028d48961fc9224a697084ca79404b8a2e012a20ac22526950e2e1c58414aaf3087cabc541180465042a99c3392a6553461fc94d0a6e716149b953b18d224ec2a45c21729154c4e09c9312914716144514aeb8ba62baa6adc0291ab5329e1f18ca6ab231aac8f0558f817646ba97ec5d525f9479e36191e6a3371a848cd558d87aa183a55fd1d729d52a1e55e8a870eae2afaac5d5830811562615181aeab07475c1cc52e9856a4ea268ec1f7004655da68ac20b0a5e1842687c477022e12ca659c6f509690a2e1458d2c8f330d1c123428b8516343c3cc8caf909a48ba3ccd2a5296a041c68e428b8f3232ccac18023195e007c1458d2d2b1234540f4822525b63534a44884d105a4ba41cc55899a5a007ca75884d254a01b41068d1cab073514ac1801f00da4a9442694eb1a5951661cc91d729114e562e9860e8f33516468a8387003e0a4c148802f0f2e1ebc90787990f7e4e546a29583842634729cad395294635329cac02f272951661c3801f05260a4401787970f5e483c10587990f7e560ca2c8d4d1a8a1734102822b24ee0fcc696558783e20192ac2c5c30c3d469e23484ef0c322c2c8d384ccab070a4c148802f264a1e643df55818d5e158aabfc3f3297146568ca863caafb11c47dc557ba59a017a7dcd3031f7252d2004c3f3070e0a4c148802f003a1024004885489cf00a4273545985260a44a2c9058a38b1de48e24b4580622d12a8ec3ed2191444e01b83f92a3a444aabcc02303e255de2a981b0aaeb0bcc36a51cfa886473ca89557387e6533a559c569156555c600f94b8a5774aec1d55331884a4cc296bc02f25ad55be021833f037202b4467556d892e0f729f6c5d327d9554e1f79552aad700bc9ef5569842222daab3c3dd24a30e3c9285565906a1eb4883541383a2504c8915563803a52e2ab0c2290c212a963328a92946728cc22d8aa4aabf1a8c368555d8bb2194489245d78c8218fc1ab85d72ab713643a05559909e2e3aaabc03123fd555601887af106e47fa641c48f07de446c641536787c24d9aa23c3f3288e510aaa9c4fb080d55461fe8086a827504c41a5441806e5102a9dc4170891191620085768c7f19141ea863e828f54ec0a38ba4a3ff0fd48ff554f8126451231dc0bb01b518d631a863b07b9528e11e94a28e171b7c3854faf8d360a7a746ce8d1f5d553635891e0aa970c7c2f38708aa931a342c4954785ba1b22aa2c0c30295550e4089160aa8320443fe553f8d2e0a7a413c2d90d160c2436f836b104e1c22a9ec5b1226d54ee348829eaa731dec176910aaa6f12a4290553586aa1d0aa99c74d0e5f1b74397408581fe0212a30c3ff28c154ae352952aaa6300cc01a879eaa5f0d241be552d81be2be2a95c2e70dad54a61fc92c6903b20743da55278d6245faa92c38f1851548e4758016aa430bb43b791ccaa3f1a8c1c1551da3524c3aa8dc85d09215466045942504a9545e6ab806eaa2b482c12a475f86c21c043af5513821201baa88c25305aa095282ed05d041a3b62a87c11901055436106810d00dd542e02f85b300b954261f9802f03a2039aa83d32521f6212ca4455058036540e0369501a54a2134a4453bfa77e4c92a7fc22b249d53f6992823129f52bce1fe8af2a9f7509412954f987b2191a1e0c031078222eaa7bc20b04095186a308088a9eb0bf410154ef806e4c3a936d26d0921536e1ec8016a9b300cc0958086a8db1a948f0545da8ba010a61ac7531869002e00581b0a8c31f0c44a8620a8770fdc86447d780464bc2293c5270aed1f563638a948f970fcc0178409078350f402240e7881250f49004085824e058c3eb87d50f9643ec045808507820014073542f814604dc078541183c206b2a06d11d00dd502e0f480950511500e2ae854b0d0d2c2e2778b0aa79f0f34a3653cd804a0e929d8c2d305414e9e38285c323e54e16147833d101d4dce0dd93518a4615c2886c01d109a212c427882d106e1eac8868398a6570fc420552fba28a060c9e14c7f87f231fa97bc50d019e305a2e5c5c30b962112560c8c90e5d0676560819ca5cf154c1f4822926ad4b1e01b90fb106e4e9c04452a986be095a922d225006e502c42051e388da03fc07351dfa4d617aa8eec01d072d455e1d992fa98ff20dc87d803718fe021c21e94daa273) (ReplayFast.packedGroup 6 0x84c00f8535073220bc42794eb1eb159f61098f5eabbf170c2f44805900a3e4aa2ec02f28b93486234848c81ab577ca44407580ea348406a4de19096213c87d87ab298137763d487bd2981348604a956f0bc70fcc109858129d6212c42790fb0f5638340048d21298101d606a801f00da4a9442680950b0201d412485e3294653ac6ee45e381aa025400f96771bc1035606a85e29bb70fcca75944b011503566ed80d4aceb04347cc559b878a123298cc6ff156d06662128f7881ab007cb3b80751f1e007c0cc967701aa4c647ac53e78b4a019a98cc01f2cee194400f8f8d274e3e1206ac5e30332194406a5213842e081a445c01f242506660f585e30046085c0d692d103ea590206ac01f2cee3d6437f80d510662234b108f8c81ab007cb3b8f590dfe0e641cb852f1f1a3ddc2e183ff006e17b40cc888511163c8441b8891162a48949fe84531f0e1d84289835901a94a9e03683f3006e1ebc8ea8fcd106e4ff28f9d4910c8510161f684049b2714bc97845e3a3e6084c7ac81eb042638341f982130416160400f90f704560a0c32894eb00122134429884b109e20b444a90fb0f560e64a6085e32576364a909c3f927cd47ce03a967923e5482690792a7252d47ce6f08f8e9cdb1bfc7ac4de19c263d6437f801f241e48243db87af111a43ec98c85ec9bbb398c6ee8de121a6233e467920e83331bfc08091f2811b142c90940758332194c7368075011a376e1098f591113082c00f818fa9d62134416959b0731023604a801f2cee540c29a8399111220ac41a83c30b82170c87d923900e2085c102823b01f208ac6ed930b031e00b4091808caa07007cb3b8f88833339b41bb967481ab07a40118095022e066406a963f0365233e1ff802f0f5e1ecc87d87ab010e022446780429cdb01d47369502acf755bc45b5503aa0655be1098f58aa0722dc7c451438b86450a736c075294639b4109801f07e606747208de7803e0fcc0ce94eb00122134429884b109e20b444a90fb0f560e64a6085e32576379a736c0752946007c1f9819d049201b43d987ab0f5e43ec1f995031a9a39b46f3802f24ee021cab780449bb737646ed823921f159be39487909c8720dc9124cc1803e55fa240c48101ed01d60f5966f0cb616041bb80750416084ca0582810456528c6608f5899870f242704cc187e6007c1c38cc31982390c2e18409292a21344298035006e20b44068895072e0e642099665259214dc2988571296f1b8499046cf88421896a5b840880eb01d41bb865b2ce901d6b37967b2946145c32d837700ea07ac00f879b00da14bc3db8895042e0a040d7822b05461b3c3c985b90e521594b3e8e610b860ffc312567d80da1ebc87d91012a06395ab3dd66f0cb60ddc00f967b0416502c70a957f1c2559eeb37865b06ee59d4b3c96711cb559e600f967787e61ee29d3c10d274d59d610b940aace7155c35581aeace310947e6566facde084c32d83771eb2082c00f90f704560a040e587caa633170498c9276acdf007c0368fcd2946196c1bb966e919f02b419f8233119d59be00f87b30f5600bc02281cb00864a9442687af2cde117c57b566fa1f63e341ff9277045659b610b82809f734a944168fb8a527042437e9292a357007c25684b3084203e48d552bb8d6e1ae430e52ab80624aea943c20925564a1aafbd5f723a905862288160acd70fbc27a91d4acd3045caee566788ee03da894d12920b159961f89584acc70fc4ade45cb803e06722e4c5c90b9517762ee8204acc30b84164565f8a5e1e6a63ec01f2b3222ec297884d18fa06c2b2ec297243143fe01190fe914b144c23888a4acb718c431c85b8acb30fc4a5c5657889a13a2b2ac4ff2c0650fe1f8943eaca72c44a1c91feaca349ac20241f9a1f207e402e564f8d861afc271564d841e1c142f7564b8cbe2a4ab24c569142d591e0fc90f900c94a0628a873523ee4a02b22c705020a1242b0bc42509fe0e1c588884d2c2e5352b21c84f1621590635782a2ac7f553415186ab096150ee01180d5287558f693585eeac770d1c1bd5639906e555ab1bc361202d58d62e183f7101958ce3c4837eac6311044e8562f841e1c14a39515f86961d0a066c8a3037603348af562d845618faaacc82f2ab158ae45d960b87da2134425884f105a20dc3d5960b23b958a6416931aac3b14bcb0e5627879e4932954c20f255158960e69380ac47083c38296218b8617b2b0fc52f2c3558760e5961b804e08740d856198b82493298bc20f0e0a042c98b5617878a20b442e9615872a178424656138a5e0e52b08c5852703148c9c0856eac1f5524b06c87d1161582ea5d84551689582644e88791145518e00e88bb28c6213ab03c22b2515581600187c923c5580e23694e0ac03243c50f95ff88b627daafec88d0bdd57ee18d81468147028c00b55f9852a06caafbc3ed07de40faafac507209957ce1da8a92abe30a5433a86830ac606caaf7c001075557b60f681e105910cb61b086ff06594a2e107928aabd7176cac055e9954e015c57d55e7841e4a6aaf0c46d2bc151ce2e19472abcb0f9caf1c119246d578607f848eaa1f0f9ca8755dfa9c2212aaeec47701e5477e8ef9552abb7219c44255d986c6058aaebc1071e6957560d58016aba706bc8c68288aba300340d855cf852a06d278dc1071e35447688e8070ab9b)) (q (ReplayFast.packedGroup 6 0x48bc66bc84d297e212a65cccaf00dd055e5218d29006e335c6aa815716ce32e26aaccd7148632bc6aa806f01f2507a5b3c3f3283e03e403787af254a43ec426808727be048c5b394431ab9335e521820b2cce5ba4b618cd6add3082cb6182b905760a6401e85e3198a00ac1c68016accf006c97b41578036055a6aad6c304163554083806e96cf0a5c14c96669487337c52182232d85290e5b383f314865ba40178cb4add343ec14b8299010e0224091822b248603da521ca431a152d9e5b38cdf14865ba468556f987ce4fba67fccff2def212c8f44b67909647a469a4a47a1f6212c9174a45a1f6212ca214a43856e0aec07081412dee049c5218297052a0864101826504d2347c5ad8b75062e2d9a521c297052a291c5228d1f0616086452156f7824e08f468296f7281e33c2b7bd0fb0a1a50fa11ec29704794386b788d1699ff43ec3e490e099c7048c14b829919c604bc07b847d19fd507e15b82bb052e0a64077941f2b59508e11296c2a47b508c3d74de5852a157c0da4d5d852e0a646ae923d1bc95bd60f5967aade70074abf56f1852e086ca6356ef842e5b0ab76c22b24314fde14a93f6ad8707a4b6156eb8e0a2a5ab74c1192dc95b9e0168016adcb11dcad656e380ee0482154c2a927ad5b8600394e0ad9f042cb6754798a3e51e2b6fc52f0bd15a9e2ac96d8a86750ccb104afd820e5a9c037489195fa149c0d848518ec2224442856b383d6154cb5955a5a9aa5692b6ed3d72d072234b41563f85ca58fab6dc3bd2db300ac1ef83a2adaf0ef494f56d58a2210ca41dc83b2aad514ea29806c90870e2423488432aad5b4e37e95dea36b4c3c8da85eaada30b740eb56cf8e0a1252b66c8511615590e287840a9933142c64c483b9076590ab65c3df09655b2633e871ead8f02ec22756c58a3e327a935d26b27ad352e6a58d4705915b0e011967aad83048407856bf884a3a028bac3f107de3c1a69bd175020204347914397803e4a94416806b07320e5c07c8d36ab870424ae156bd82123e4286cc50721b15aee28490baad7304247c252e387a60f24971921f09655a3e6398c6d0b0e2eb2b2fd0fb171553d6a778fa89a8b351400f85e32cee3e2a9f0d41f01e94bbe0f4802325de1f5a6a2d4f527c23514b2f568d884a3e526a2c5e31a8a3cf29f0d4f527c2597eb2f8b70a7c353d42f18f8b03d2008c04a820b0bc635249f0802d26161f5cae9d503035953d62f18f8b0bc653d470d968d1e7953d600f95d300d64a9442694eb29e9574e2f18e1b29ea00bc2f18d4927c30fcc07c820b003e352c6a38f6102023ca4a51947b23c63ea4a1794f328b25224297884b2ba243ec9f08726a9eb178c7c554f383ce077c16451e3847653d2870c12721c2478a6a0c5d9291d10566a08415003e53cc7c44d41882a3e241f9828b003e59dca758e191a82378269bc52f08425712444c2251a6d10564448d1d08294f7600b81c3059137760848f5a882b377400f841500da1ecc41783990a5e3f3444493dd07ca49a62128f849bbb1054444968f2412007cabf8e149a6f195c0f585532ba656ca20ac889082a34dc7ac8f85021a49a269bc3f30516007cabf8e151a6e378457b8ddd25f220b4115839708be1aca20ac5d30829227e1f2860b2b8e227c259441587ca10526a2c1071ec122266a285e31f1622249538f7e919f233c9124d459a8a178c7c585e32412386a6a4cf61021a3e526a2c5e31f160fcca75884b109e43ec3d58e1b1a8a3524a6056b7a5b256a2b5ac31b16455ace32b860b0c1a4d6c14482830b9e54e487285b8ad631a7c39056a38436183a88ec01f021a4474924c7012491514e1f69452945f2a542308a2ead1f007c03687b3105e5a8c1cc52a7803e4a9a904cfcd003e48241f9968ead5f1c0424a56ad83d64bc2b52c1eb2d49227e07c889ead57042493456a98a5e4e62b53d2a5109a2e3a8ebd1d707314a263d69288ad1b007cb4656a58aa64bc2b51c52f0cae0f949cc56a18cae4d7ab4fd0fb24ed5a76427840cad3704bca07565f8a5e1f5a2f1d65f0426178c7ac5699ad0e49acadf562d8aca58b2b4bc4511629178eb2f82130bc6528c3eb852f003e0e64417884f29123d8ab4ac34b0c85597eb2f85e2abaf575c7ac52c787f21004963554b85e6552ab2fd65f0fad5a4e36086bd0b7932be9528caeacf70a540d651258bb24492b30c4a3086555be210841ea9e71f5c802c52f157f2afc1cc4e958456022a714c10d1c51379e88586d50d4612d26b6c2952cc135ae3d594f2847b08f490c45e38bc635acb3d45e39ad6178c7c44d6b8bc635b470c94a31ad535b62f18d6d116e598ca518fa482af01b4952884d0f5e43ec1f992092602055c57b4d6d8bc6528c6f34d6b803e14d40ce94591d29233e41b87ae91171de49cb45e38bc6384c2f18581003e55bc90480cf241e01d4124801f1ad635b480288cf1115178e00f85e32ced5a467e6968f88be4752b46d4eb2d170fcc426884b109e4a9487d87ab260e4c040a7929686ef1ca494a87510ea62ab2143c3770cb60a1ab44c29704113f4608681011fa15a1e37f9620ad0b599444a968390a652228a0d1412bbd5a06b059488a3431ffc8d0567f87fa202ab3ec89b036557f6afe87b6aa071abc8f043c7878e446c2494075acfa22dc03a47d783d21f5a03ad67d00ea540ab3ec0752cfa) (q (ReplayFast.packedGroup 6 0xdca4053ab803e4eac9ef576f8ba6087c575860d0c1e15742a596b70dd24944343847f07b95db600e93ad241d4e3e01b83f9271d1b46368912d0d3e1822b7bc3f3024e021c87d96f6adfb04bca04569787e620ac41790fb106e213ca078b15097a101a987cf592d2e5bf4bb6803729d6212c41b930f2946417abb6c5e31cf15bf682a85e31d8d5a5e82d85e31d95582625084329f5f0c347d75567843a5bf2375c6eb0e794e861f284710e32373c2598421274150d60df82468bb700ac97a82170bba0f3c2ed9315073e1a1c35881b4a803141ca1a944285530aa403753eb8d222e94a0088aa8de31bc4ad443bb871a0eea269c4d327d5210e1fa8842a87f13640a25413803a504a67fc3f319fd46ce8e385ee864746cc9528323287d53c6a07944b080950fe42684048be71c4c2f9871b2acd4e8607c91b2827b04ec09e95eca687006c9a194d0a50f173420093a0a4d71764b8b514f80020672634d4e1287d304608a923697ff14845464bc7a4d64caa5e0c03118212efe63f83db2a510c8eb4b87ae863b0c745df832906462ffa5dfc31d178e0c9c5df431d863a0c8418c8bc0980353c48e04bfd8b122caa5efc1b90496075a5edc763231d2f5e166916b18d12d866008bfd098e2d825aec2ff250d2d6625c84f696af2d5c5eb8b59098e2f7a5abcbdb16ae12ec5ae4bdb897a12fc5ed4cadac12453c6568c48aed34514bb493c2aed744d4bb4c11b01395d9e9ef944b2aa55cd6210848cac131ca4b9a4c418ea231029d7c3e5275d56e628395b8904f0ccc41341f387fe07caa53c513294d56ce17696089a97023c6a553f780564fda6aed1451ab92c7e34e8b1e914b04f445253e9844a56ca05fc0bf27d14c7e200931ea7b70f949ed4bf197e254d464f56058fea094a93ac1270a06109423692752986581442d5177a2ee52d21d2c0250ab207c41d281af2a9a47f2522c3ed148a47aaa53c471294d5a5e41b9696aecb048c95c5763897a3d72bb0c0370e6a10049c7c6430c7a08ac2b2938eae630fccb98575f87fa43ec405800727bd5d761f9937caeb753fca43521b8766486abacc3e7287b046c91b5297881250f494b5757a92a5d56115924c98230fb46085753a7ae47268e491eaac534c94b1487bca9bb170ca6e57518d0219c421a540987fe5022735c62d1cd55d3e00e83ed29715d361f9819d00025252ba5c6fd0e0a3d92574cc7308b62ba2ba4c6c718e55d1e8d48b14ae8b4a9482c530da9de4c342b485c307ee187aba1c46d09da04c426545e18bc20e52ba0c83716295cfe31883550e7d46968d28f6aae7b0b3c590573bad7e39eab9cc46115d15cd68a78cad2e695cde1a98246995b1d4465657358e92311a656c757195931063a4874f18815cce12f82e92c754d4e00f9353073553eea7d80889ad735ac3df573189ea101ca1c9224a75f1c649d74c8389de11a464156cda2365b32b97c11527895cb62978ca6a5ef007497b572b8802191c32087350cc95ca623e8139022a03c400693c0ae4f43ec888572582724ae2944d31b003a00bc9448834a4cb4994b8b57238a0e510c426885d238e4c5a949c2112a261edc3da888d22364cbc1e29292ae43040c983571f87e2533a6e7c3e51b9d5c76093940e89970ff422084cb16295c6e047914aae330a7c08887cf100558263c285a30da557ee17686a10f0e1b52595c7572bf52c8614f946f03b52c7e16882a08d0b1ae4291960881731a1433a84308143028405c8b2b163e0c145904b2b862e0c2c5954a858e922a12558c3771561173e2e7852ca6770b0c15880dca21b00c41f6910d081146c6238933b236220a2b8bc38d07be523ab8ad1112e27512c20744d589aa133c1ee5711804606c417195ed259a028ab87c3e50e320642b73c41d017e02a29fac02727e955460179550ad871a8c36a547da8fa5472662d4eb109643ec1f981571a8e01d4b7382172e125b0c115927719895b9eb73970d84565c2614b9701842e080ab73c02b071a53ac42590fb07e60a64b738088acbb00ac0f593f680e70ae41568de900e6154c0fd52bd87e649da07bc47d052e0a6407b52458802494a039c295228a08a49e18073036937a614a8027045206b26bcc1172dc935862e683e5291d351e6888d469a970f8c08a92bc9a230a5c5754b8f85720adc15682bb1a9503de09c80f696cf08acb2e4157ae02055c14b8b8f04562d9c11892191a092d9e5c7822b1a22055c14b82311bd2084490c8d79195e01b4a66800116ce35826f4c297243237a25c7c15704925bec1058ce3171d3396426884b254a43ec9224ce3a92a0004b3b4b8fae0233941f98ce3011643ec4258b8e99c7049c671520ba416103aa69c01f16e201b407c94d28aa30f842a886089a23347cb8683ed02ae34441af85d3052e082411597092a2b5454204570d82ae34441af85d3052e082411597092e0233c4083912700dd5c2e3fc8254ae13082cb83c297298d5c164cf830313615c0e1af8968ae03055c12496ff843a5beab7ec07f079e4a0ab7dc2b9056e0a5c10182070bb2091ab7ac1d1078129965328a6d061e2a12b74c231292952fe1159494a84b5094945541f813a4a126f2c02904523792870c3c5092535763418675052a088c01393271aaa158c0da41579a2e344487081569aab088c01396f49487006c3dc415787e6290c0ab812701f6) (ReplayFast.packedGroup 6 0x72c5be92a5238e1fe45c78255004606cc0378f590a5e0c842f74ba197422d3e67b8b67290e33c2443c297110e33dc5a78cb0910f08f44438ba11ba62d9c8958cca97432d9c671423d847a0a5c6c18d7f2dda521a5c0c02b2bf12df614a81cb004645f40d64a79804e57e2443c6510c92193c44396ff14f12d3e01796ed292929e65c78a791b0633dc6ef8ccb0036483c01787af21f62d3c7368ee2969f0a5cb76808894f329e46838cb1005e2d3c87d884b242d2d3e14b8b4e96a30fcc5214b4fadda1b3253cc297243208ac53c8cdb07e633942064a79a41e1ebc87d92bc910f19245c7864f0ca229e401181f12bf214bc9fb8297169e5bb44434b4f99ce35fc6c195991af9221e5a78b51110e33ac6c695991b0d2d466e28d07254e36b2443c6ff06c2221c2f74b4f9b66377c7ac91010dfe46cc3de4a7980460a540f8922894d729ac1818a78965b13741ab80c30e8219f42254b1d867e02b44034b1b9846038c5c34af580760182279cfe709e63f921cdc01f236e0e6a551c6f324a12a7619d82f694ef0d2c3a04a738dda4452538cec30dfa3b0233cc679086922fe01188be94973dac0848f30947f07a440c4a3b87e64a5a0e1ca3b0386080a51dd4db040d22fe0f081b0917300848f648198046002c030470b84ce4e1a1ead6b91e690e7e1e583d90c2108061ea8fc728ca139206ec18b0f120e02016c02d073e03740df8b2c81bb463406e417188ba23d206ec2e5276e08040b882e501ba0e7c15e8379030e00b453b82e501ba0e7c15e8379030e062c016845d14e505c610082e501ba0e7c15e8379031628ec1bd874702e220642458695062a1b7c38588bf117222b440882a30d5e0be451f845d16a255245c04a3f81ba0b941cf82bd06f205c40c38a4a85f30cf417c481985ca03741cf82bd06f2061c0c58aaf04020374172839f057a0de40c3909084030b9406e839f057a0de40c3954d15460b9406e839f057a0de40be818b2a9a12c40c38a9d14760b9406e839f057a0dec3a3837902e200b4aa6848904022df460e833d01c60c5436f91c11032230415186890e15080651d848905ca03741cf82bd06f61d1c1bc817103160b14016954d052a1a2c51f8a710b122c6c18a8f4103a238fc9668023054619cc3578af5190e1dcc1004b1baa9a0b94b208c1a94e3061c5384b0f897e0d0c3974a718e8e122434595471156224c538870b862a1c2a51fcb4f17420cf407183150dbe30043854a3ba8da03741cf82e5057a0de40c3817d0316553451f8a3a89332c3c24c8b1d1636092c7a05257923e005a725c0571c9547de1e894f89c97061c04f4a3f947e28e2636c2dd0372076a5f9c2dd17bd0e7e63680dd2a9a0e7c1bf818b030e05f451c939717e528fe22e8a3e965b066c101439f852a2cb416091f7073d13ce27984ef1fc5319e0c5963287a70f4c6334c6d85ca31b4725524389ea47c2725ce4b073d080607c92570402005c1e883d709c9392e07c8b2d0692392c01681872942490c07954a181f258fc19593e1804e559a93ecf59020a3c82848c45d15753f1e1e483cd09c93a6e74d8f5c965b0b945964e4b85ca0d1c596cb2d1ad938c61a381c31ad9080617282009a6f424420a8f0e81bb0b9406e82e505461abc3eb4c6d8316036a596c66d05452a861e583d7095d2a6e3529588865734dc1958e7894833f1c82d81011dad211e35e86bf0f15207640e90611ec1207638086ff2105126659d8b2d06262c6a0a0c6bf069635b2077c0ef02810f4e4238c6c873f0b9406d432b9a6e39cc0828e8084030a8c33980a881df4f8407740d7891612244f1402d85ca0d140168379042e035a0d2c6e925f21c92029c45111d100b60be8171030e062c172834505ea55341ac829b054658fc8c6866d0cde35b4a50807b0932082c0cd821f03fa00b41e680f1002207242b28053034a3d64a75884b106e53447ab41a5834a04347c294eb109620dca688f78834b0cac40e806e80a7014c2b28f5907e61024425883729a23b1a029ce811d0e1c145208aa3090e2aba016c18702e20d1417282a30cda35b4337849903fa062c0be821724fa069410f82010336082c03d94a10d5e1a94339918d2c7e553414a839f153600b43c583d300a64d9423e88f307ba136cb9b43d38022071c07883d308fa19049b2402d830e05c41a2818b02fa49f43b98aa10022071c07883d30c8e00b2550c02d00a715d406e402d8cbe2a842cc81c9002200b402980f108fa38c476a8ed11d6a3b4cb5f8eda9c6338c47b995051c8e392472596bf89de5c52a82d5051ed138c681c902f2a0a38c2550c5bb038e018406e4a9baa9a0b94151866f0cda19cc14a839f068a062c0c3817d0932085c0fe81a5043e066c105807b1ada1a94b1f80dd259a113403081c90aea5df4bbd96bf153a2a6c22b8aa08aeb15d4adb577d8b32197ab9bd737153d5dee7e69737954e114c55a4499868a0b94151866f0cda5284357829509320054b8880dca0bb417410782111d8912660b8817d05ca0a8c1a2866d1ada19bca5080f10932037206bc2e50546035c35792d0a66306fcb9b47eb90261faa8ffd33110be47fabbcc8bb287350e458a4c538ad211042be96c718a55a2e00d968a899704bc279846909955dde2ec972aaeeb55fcbb9c0012ecd573628086fd2b9935061c683e71a815dc6b988f5ca7bf))))) (q (q (q (ReplayFast.packedGroup 6 0x22d658288b508c6116c5bf4b05837606f42318b9a95ff11342704ad584fa0d2c3b9919329b646e45dd818702ea01e456a8add8c62486256ac27d06961dcca6d9521232646e45dd818d030e05d41bd807905622f9c33d8c2b15ba1b8c8af84b9048e2b545938aff1eca32647ac4ad596ca2b545ce4aff964e3d945a08aff0eaa2c125a0c46317062ed45f78c1f16814ec6231890c985718a42bf4b6d8c0219825a5c0e32e312c9e186830f16952b865938ae095972dcc5b684631595303e3ff93b097cf09f43b9834b29b6464c8dc8bbb030e5cfc39f817500f24862593c755064e3d9256acbe7181e2c9c56a8c1f837222d256ecadd1856118c60f40798dde45a47ec873f242a11f40068011002a189c03c86010366199404c85a500c5536e170837aa97b16941da54a18c7a0714321549d87c2157c3065499821639e2a32c57b0722005a333c5cd0c9218f2284c5092d5d15060cf82048a7b14f43338540a66b1414b289334a8b7007c82c5457993632743ab8c3ca85b13d49df541384221ee29fbd12d2abe2f0a9dfd1d120b14ede87d85c31016001c88853a19516115c54a4ca5909a082c1cb4ca3994632943ab8c42a4c34ab4216926129514e4e41692a507ca144cabe536f85660abc0a445498a924a1a813c21d204e586a9aac345068e4862979c2e105d206ca96ac01d2b154ade8b981b4a53b1c3c38a9250a52f0f142f4521f8dce487a938c2bd055e07ea929c1bd0c362262914c33d238204d43e98816a42706e412781d6980b2f3460283171861474e23483fb28b528fe0f48a3f2ba601928dbc65103ee025496a805ea36b082c95b51b381e20caa8bec47d2d81221610893d7110a223c87d92392222000482c515bad6e183a8a5d40f289622ea8a1c5d307d20f728a0c76f0e7d44ae36f82f89ba706fc6e981fa880b20ac4178c7f109e13ac20250fd8462521a797c20d1e5d424635582a2a04f4d540da4ee38a224e82761c5d315d64be41f48553069a50543084e3f8ba60f84575855f293136b600f8dac9bb300746ec4ddf805e504a6ecd2f326d1374e1578246975b2f3c0cf8bac9b8b08ac110915a9b5b54a4a714da98a5e4dba6c6c02f277d360e1188885111e223456088670ff6214c0f982550ea64caa6bfc4ff23a535760488d5c816b02d406d4d7d87665a9a6aec11d229535562e191b49a735b7cb0d4d35a946409a694c4010c96494a68fc2252d653416013807c99ef0a3419b910519bd1296252956c99e30bb43694ced85da1e1cb614ceb86964a72673c15d091249c46374cdf8d2e527254dc2e71535336e351957499b3060cb7142a785ae200c3ff87a110460a9c0684b638d4a4e4a062c0c516c5332e05a802c991f1a6c64781da8dd71bac8c7860e998f4f0c1f3855f26ce515c255956098371084b9641e5878a13b4a5e405f80be00ec01c964680bf017c03081e521f119d633a8d25171f345cb788c1b171d33162c08414997f128c2184cb1894210c260dcd2f1a2e055c03a8cb5183632c4017970d2929306e0ab8c1b1a2d32d6b778d16990f43f4aa84c1d8302311a33acd170cea33146974b81877a2a4a33acd2f02ae4cb466f40f781ee19d410596fa8d07024c89a467581ee082c14a86750ca2196c32b8d552cba07ac5c781ad035e00642978683198a34146768d0719d60e6437f91408d0733dc2f18d9c8ceb5bc407b820b0d0619d414b82951702158c60e81ae970303dc105829717013006b419620970300ac6434af19a8a3dc207bccb501ed08f6578920e81ef2e0411e8cf7199603dc14b8295042e5c24b78921304c62e3c2e08c01035d321eb3d8c1d84c6080a11ec23d01ee086407b8297226a09a4101423d970203dc6aa8d9d183a03dc11e865d228a09ec6f44c1d983a03dc32c8ccb1ba6450c5c74b8181ee055c60d8c87183a351c07b8b810a5e5b725c0c02b170209bcae74cb5adde03da643c0f7190e33146764c879a8e055c07b807519bd307611e8dd901ee30746628d04983b08f407b8dd902ae306e0498d5c980314bca164b7d8d1631b43a487e51166551a5a7c23107fe53ea07bc0f71a5d0e8e2ff8749139503de07b81cb047a351c2ef865f0b4e16cc0f882b9056e091c5a78ba1180200ac5be83a2980335f46d483f1046200bca7d4b4f99b232fc1188b4f2c092e8600e87ca96fb0f3cb444ac187e2170c44288672576223c3fd90fb046207cc888808b04aa544419c96e1098a54c43708ac096cf0fc42e192bb21f608c40f9911101160954a8886dd06725b84262953115812d3e87d91eb198d29e6291892d90f221c429f488786c2095233fc0372e4d03de6978d17047a055c6a380f71af219fc08d8d4f1a3e342c66f9501269519fe0ab823d1a8e177c3308d170cbe03dc28b81571af2351c14a8d4f1a3e342c2e1867f0bda17ac37a852f0962108453c8cdf26964fdc59887b31a4a32d441791dc8cff055c6bc8d0b1a8e221444790fb24724d2c66f92bf264a32d207bcd4f2b56221c68f8d470b8634d42ef81570cfe19d438295e70e4a22144468853125a041468580f7161634e2496cd47125a580ca708d0b08ce56b2443cd471a6a055c4438cdf022a342c68f846d0e0a51cc1c48d28910f03e403792a5109a5c7a11ec23d052e1764941423d847a221c5a78ba116ce36cc14a803707f24404a7d87bd0f86) (ReplayFast.packedGroup 6 0x135c26d46458d82003c2a585530bea180c32283dd0dce11e4a0144db9ed613fc62e44d7804611fc00c852f073220ac41b84251c2a54747bc44a588f6500a24bc4331ed249a4625447f8c0a17dc0d1847f09b6135cb4786c10a961a9c30185532e0e4ab42fa800f07ba191425285f7034611fc26d84d72d1e125c011854b0aa615ec99d8ae289af136c24b847f0e32047c01180270abe154c7b78e85082a02647d38a8d15321d3c54a44a5a95a113a24bc4a9001e17d4252800d0c0a125c26b87272d6d125e2fa86052d6e1284254849708fe1c64006855301e21d140bb8173225a28be5178a888e8b18142fa84970952081407a834d01e212843a281490186107a3a2c4a9092e1c4c2fa86052dca03d40789403040a0d3431bc2c7029115f67b2820d1ea515e601183be89b71c642a985f50c0617dc368411f823e11fe011855f034b154c1dc411f8c0a5c1c30181a50dc61afc0d581a30a96154c2fa86050d4e17dc08f9402834b1b8c2a585f50c06181435381a50e761cd4b83857c834b17d4301800f09aa1afc01181a3004e152c2a986050d4e17dc23f81a522ba0adc1a5835514e60a041ee809909b64e84546447f8ec64664157915c834b1c6430186bf001a152c2af86a70bee069414b916514e65dbc26d8433083d069630294c6823f1b8c35f8027001a06945ed918f28ee1d149b287470e321da42408579023e0cacb478b22834b008c013800f16821d1c38c87690ec6069431b83dd08fe047c1958b36834b5a3c0d2863508fe047c7ec832b16472ce4050814716450696b4781a5050202645338a6f152a296c185814696831b8c2be8a7706aa0a0439fc099152515f6a48800f0d7e1cfc539948c8a5715ec2be852b0e7610043214579857a1cdc2bc4b3f838e15ea59ec211169e08c400091289667471c42e85050dfa566c9974b2f8dc61a7c3b1871e96530d240b58378964f0ba413c91c296431d2436e949e963716245f94b138efe0b84586c2672c75097612e8f409157179c34985892a9222c44558873112614ec3349254960b061c9254b03ab8239d257fc6e90e492bbe183831917f12b86047943a83c70abc15882ad056a0acc0f1498d931e1d5c4c64adf83da008c03282e503592b7656e8ddd29323b2256ed5c11d45028e01c80a295b70e3c4e59403256d2b562c98526817702ec05b84e8959b1a5c14f946f17bd1f9eaa188a88c7712a40ff421582da026a0ffc77d230d057663c815d1812318c5668c6308ba5534627415d98f2318c61b875b15b6115c62c846315de2b540ae81ff1762456402a8a9883ff31e45d2869105360b640ff858718d631dc6388e6b17da45ac10a415d98f230dc631875b15aa1a4416c829f0ffe208c31d815d167a1f9c3c78f648c7730dc2318aef15aa1d6c16c8baf06d62dec19a833317da306454c816f0c760bbc5d881fd04a22f4256dcc79186e318c56a869105b2467256cc07701352b5618c831b167a1f9c63d4ad389562be23f3c45d189e115c25586a90fcd2b3e174826b06f52b362318aee95930ba413583788fcf10d420b8c588c77118c22b8aef0c76316210ac33506d107fe6048c790b121a3416e8bfd18f62b3414f814710021d1c3f18c771592484c6388bed0c5a07fc5e8825d0bfe19820ffcc790b1230240a38c7717fa2b2463882dd0d1a0a7c40087e324262fb431687e70e8e09440ff82150bbe19820ffc1ff186e302463c85890d1a0b74566829f10021f8c63b921317da09a454c4acd97fa31ec2c482dd06320c0c18b8b3d18322f440fe8bed24261f9445995490e8e1d6c6318c770952461a0ffcc0918f2162416e81ff17da06e456681d683ff14bc0e581af04b20d1c6048c7903fe2b4c57782eb159d2b4e54c818d08c6318a567c37b0e8e552460788aa83ff14bc0e5825916622a640fe81ff2506027a566cc0f0fbd2b2e35095b295930b5429181bb0d360a7c3fe880110ee21cc3f188a30ae214ec0eb92130b860fdc12892c92bb617b2563c18d0f122eea562c0e32451037e33e866f01be5b2c21b4ac3aa820a7a460c0e3158d22d634d8b208e1b0b4414f40b185da1b5203cc1872211010613e834b0ee6536c105835917760deca909193237205340c6818702ea0b2c03c8be70db61b8c56a86b901620104565870d17ea2cbc5d18adb184a0a340dd83272a7e3d043fe8b1d1eb2482c12a470d8e1a118c561470d88c62b8456940418d722fec56f8ba718462dcc5998c2d051a06ec056869709120c9ca9f8f410ffa200c3d18b1d0f421f3c460825501a2044c38687f700825d12058cad517ce09f41a5877329b6464c8dc8bbb030e05d403c837b05960634a9080b1116a2b748af48b58dda1b8c36d814d09721ce435c80f30cc2198c2ef85fb0c02160425988b516262c345a38b29159206ec291869b164e21d429d48b5958a22d45c38b1b16062b1e0569228958b0c541868c12916b3d947ac8ac70a0a038c5c68b69172e1a6c7d78b9f0e1902c656a827d06961dcc8c994db06f60ac45f386ed0dc61b6c33e91b91776061c0ba80790566063456e915f16da12e403c80f3029a12cc57f84db048e22d45628ad91eca3d040588acd0eaa2b3a058cf5901c648a47e08ac701625c5256cc315061a2b62563cf651eb214147df4ac5958a115c56348b5916a118c5824b27815a4e12582c45b167d)) (q (ReplayFast.packedGroup 6 0x2d1c042838d001e3b745ed852f0a6a4a647874bdb871a021476e84051c0a00741cc88350f5a0e340428edd1f061014702801d00b6441c7594bb19f061014042805b071a2ec476e8eb31c0a00745ed852f2aca0e625edc08517623e0c2028e05071a3b74018801d168e003c0d881cb008a1eac42788bb1ded2ec67a98211168e1014042805b013e236a202c4051f052e5e2be8f53168e016c5ed8f64880b3e3c5cb8b39168e0fb4202857d12d6236cb48805711fd10161f68b3900b62e5c00f94b902ae0e341eb83d1082a35142c083b51762276c5f38d7b203e00dc2029481073240a4297864d27b52f9e1f6801f176e1434426884b23b220b441b84530732160c1d44bdb86fe5c0a5e8c9db1793115c4e84bb59206118c4ed4bb1801e004c898913700c52ebe1c788f508c6115c4698c2911d12e9e0078013002a548a5d1d1a92e392e6e1eb83d12a4a13a2359c01b0d652d1e7c7820b17362d1c10b8f52973b1aac0d94b9b810a016c1c68eb320224a9c8014b97810a3a2a5a3cf65010a016c124835f06fe026c4714085810a3e3a56dc25113b216b44ae440580b640441eb83d12d2e10148124085871a3dd40428f53079651c40488adb1f06518c70f4305968e0c14184897a968f25a418989ca92cb25944b4830b13252596182830312c92b6e02d9011006e02147a983d9043252fc102408580b609245a3808520222b6cbad866096e753fca4a4adb80b6021480883ed0812212c87d80371b8a1b322f9c45b137902161c68f75168e092404286650cc218547b2824900b60d7c1bf89b9230616cc2cc85af1382253c4e189c90757583c4514085801e4f042f9808507da2d1c204884b106e016c124837f1eca0d7c4dc88e307b20f2c03b896915b6272c30883250a5e16944c9958b11361abc8f080011392240422d83aa95b7238c03b86f500b6055c1ec800f023a354c10382ff15b517ce0428b4700b609241bf8f6506be238c1ec85f300ee0464b5b896907da1024425883713720f641e589cb0c220c9429785a51326562c44d81a1000227244a783ad0b0e3e9a2f9c00f2781021602d8249168e0dfc7b2835f11c6055c1eb83cb07a2371c04285f32786272c1ec83cb00ee25a430883251326154c926889b034242d48b389c9129e161c4e140859b8e016c124837f1eca0d7c471815707b242a4283810b123a01dc941924d04562dcc17f80851f9d2dce1ec83cb001e0e3ca018adb0dea55825a3cb4700b640441f683d907a2102442590fb2a5247ac8144b478492016c7b2837f06be271a5a0d52910951efe306860f25b2150a02dcb4116e63bac01b8b471e2a016c3df83f307ae0f4400a8409292a212c11590fb106e4864a0783ad024615948fb91691fb231fc0c180f096e73e0c01b87bf07b25d5a3dfcb3900b62d0477b808f1cc6007484f83d9171a1ef43df882d0f560e649b4852f03962dca5c6d75522012dce5a0961b1ded2d1e5a38f531672016c1e58b73007e4c9404c87bd21f620b44259489263650f48614b7387fe2d1c7a98b4100b63e0c8f590fb10961024731808f1ded2d1e5a08b3900b60f2c0078093012a3bdc7758e05171a00741cc852f168e5ab47874b1d963a1f740eb4b478a5e00dc29a94811e264d6478a4b419f062ce47c78b4107f2007c3124b4196723e0c7c7832301f20f5c1e5842116825cc425785131f410c8e19194b480b72ce45a3805b1ea60e34007801316e607a4adb4b4780b63d4c1e5800f22662d1a5c6ceeb07ae0f44b4b84051e112d1e2c0805b1ea61054745464587ae0e34337864480b70e347ba838d001e016c9088b4680b73a2c02d8b87871a237e1db88e480b72e0c472805b11ea16bc479405b91ca2e0c59c8b8700b623641c78c2911d2034c2c08b8d041a09440a388e3005a237a5c6c4531f992e1e00780132a1623ca5c1c8e516ff0e341da4b7ba692521a5b9c38d2b912db60e88d8c96d32744a92890296cb278c4f58b4f871e118c22b8905185227825a4c38d08652d1e21988e7168310947cc417182e2548a59cc38d1ee92c8e2298461120d2c0e00f820d267201b256ec91d134e0c544e540d1815a05540684831a1f64c223a2c6732d911c9e2a98e848c8b0f9433e8713266d15e61fa8037025e021c3e0925c89b7042c924447f803a565a14cc299014e500a0d5c2b10546504208fc5530abe15e408f41a388d213c4418411f8bee068c08f81ab09b61de423f968e8beb2c0c56e810702163a0226dc11f0346154c2fa86030bee11fc368968e88ff11fc97c44d7a94245b431e447f8aa607148b6411f835613ac23f80190abe154c29784db023e135c84090d507320fbc5a4411f8bbe136c6a3847f004e00642af85530a5e047a26dc5531f1106ae2a981ab1f1206ac23f80270032157c2a9852f0bbe351c26d811f823e3e4c3228ed72cb23c32322cf6f100a2dc226dcf9309af3dbc1cc95951f35047e08f85f50bee1914200863c892f1dec67841ab88fe06ac2af86050866125ca9c84d71eb2136c373d2691ed1136e5e48c03062e30ba26bc5f70bea154c30184970da254e42af847f086606ac01180270032181429784d7073220d44179239109e136c7ad8e151d02301427a850d260e52247c88f3706564c4c7cb44db884a312a26bcf6b1eaa13fc60244978abe11fc21981a30bee5a3c2b284971896) (q (ReplayFast.packedGroup 6 0x18347388a1e880b23f4604805b0bee101460486051aa6153c1ec8391071e37768b2820691fb23f46a9894f138e16cc4dc4cb18d5232c2604c8fd1aa6016c6048ddd1d672d1c2d98bda9d47289c3a68a24981323f46a9805b17da25742d78950874723f46a983a3129e0f641028209181217fc4ae4c0980b630247ec895d0c92532a737c6bd07b20f2c1c883d10dd24a8cb5843a39aa60f641c883d12d1208241d186bd0b6216ac6ee937f0dd25ac21d1c3d90412081447e8d5300b639bc1d18fd9299619244e343a3939227341d189c69cdf354c1ec820500b639bc7388a27143e1d342ff8a249ce31d5c3a88a290bfe288a737c3d904120f447ec94cb0c9219042d089d89cd7016c63c87570e9a15cc5134e6380b6272c4e487490eaa27342b989be9bbb0f641e585b10b5618226e2cdc520560d947f74dc586c20d8c7ef4c0f8132303a4aac75711e923f604283d911fa0ba450a48fd810a2b2c47e82e112aa25726c6c05d076d25562ff959e91fb354c042805b12c225743248d7b12be1d243aa896312ae0d2c3a184d112aa4734175845b11f935ee04282ed1595354e1cf8cdf871a3dba662c453137532660c188f498f71d544df4c798eae1d64503453992221d5c480429f8a7221d43d1829e989f1ba48b94bef93762c4e22989bc95970f6450ad63b06f615d61a28208873f16041cf8bef159615d42ff85f7142a0e440078a19234606c250acbef0aea17dc2ff80f7073e160404283d907960e4400783d1142a162458986bf0dc64a8c95b4c378c5215da589c5f70bfe016c6278751186e31e458991f70cc52c4e0078b13036931e61c8857b18e30ac489e4c4f872228748d18962986f0e444e191a3129d28562fb805b072228342bb857b0c520ac415e8a1506f61d444e0457595962fbc1cf8581010a016c1c8838d186e072c62785770af618b43148c7118060ee42ba858914261d2450a4575857a0ac402d838d001e004c5128a270e9a1d2c4e48a07070206342ba4c7187b216041c8839f17de2b2c61b8c4f0aee18b42fd8204989f0e3450c8589141a52f44eb4c3795962fbc1cf8581010a016c61b8a1917ce286c4ad87490eaa0ba450e8a01238606344774c37872215dc1c891a30c52257c4b0874912c52b2e2c08391159615ec15891ca981325843a68962959716045f7800f159617fc2fb87c703612b2e2c0839f00b6286c5658a1d0e9a44ec4e14acb873e286c5f7858107b20f2c60489c31596184402088ee9813016c1c78759140244c4aaf890d13ce11544fa8bf589a211225f7c581073e0e4450b857b05622fd45f74bf9831a23ca368cbf9143d0e7e1cf858107b20f2c3688c08984b16144ae4c09873e2fbe50f86c700b50e7e2c0805b001e03dc5f78c09186e0e7c0da87c70d56313c62c8c250b061d4450a8c6b8d7e1b8c9284c599392160c4e04c4f981216042b28085185a198a61bcc0917de15942c0808500b617fc612858314261d5c3318c2d138130966048bef0b0230946028c1911e930be1668cde985b5ccc8c991f6980b30144ea4c25aa7a30265f78581071a30225f7c581010a2fbc3314bf38b0e276a5f7cbef25f11216242892497df2fcc2fd959f183e17dc042805b0c622fbc170963a97df2fb42c38a2517de289a5f9cbf3233617dc02d8c25185a23e447b874911e930b62c0805b1832300a612c63125f130661c68c1380b20ee2607c8f711ea1d5c4714c0393b627743a489de97e716040428662928f0e346cc85691b551c2e4c68980810b300c6078c191806304c2fb85fb010a0e445f9857700b60e3460f870b17da251c82d8305184a30ac4b4875712f530ae1c8838f185a26d44e583170ea2268c6158a28985b0e441c78325063e1d244c989a7139a30ae3579164984b30944bc4947928e308c2c38c2497db2fb44b04c25944a0c7c4e44c23871a41542b4905e9833300c60985f70bf602141c88bf30aee30649c34c1f801e52c260cc05b001e098c13394b117cd304e6018c0f001e4bc2607c263270d302660483b513a930261c68585076a2542602c58313b5300e1248675079602145f98c0307a25dba601c3910aee0e346cc8da72c9236aa5fdca1f142e2fe62c3895c97eb0f641e591990da61a843044bf3810a19341c683b513b12f9e5f38a1a928f25e44b98587128d20c61ec838d20da41e4a75883110952fbe3a689c897db253c3ab895e97cf28643ab89c297b726e44ed875713b92ec65118a1f0ea2271a042c65700b60f641eb838d07a2021415a82c10d7a1afc68d8dab1446287c395874f0ea2368c50289c7240e05e41be4b9784e223ca5a3ca21143e1d5c4e347bf8f7e281259cc8f7030628223dfca210eaa287a202ca230ea2287a042d6f10cae086c04243bb94461d34510408587b20f2c1c787be80b72ce45d88fab00b6007c1dd80850cae2e5a042c05b003e2d1c1ec83cb0c1a14bc9d6805b17b60eec662805b87762ec45a3808507b20f2c1c78d071a123c4c3df8405010a2ec4789805b07762d1c0078657013e23942d985a503610eee2028085077638147878f83221a3bda1ddc01f07762e5e02d8f830afa2e5ca14901697b715f43dd43bb97b60eec4ec4bdb877610542028bb11f060e445ed864d0aee275c2b490d3221a39c25edd0d1221a39ba1ddc40507752ec61c68f7517b6178c5d84bdb9762) (ReplayFast.packedGroup 6 0x3d526a9d39703652fd65fa894d1bba05ac25484ab137e26ec4e3816b001e354c22e89c90f8e59f26a9c16b1aa611744e44d538b5e26e25fac94d1bba05ac042805b07220e345fa84a90d4e1c7c4df85630dc627343a789c70b4627225fac16b010a016c73789cb071a3dc437f839120b6158c35086c7139125364a6816b1ce23c4c4e5494d871a016c042881d12992ce621d89d892f70e3c5fa494d9e26354c59c8ddc860b016c5128751145205ac5a383d91f3104964bd805b144a1d4451486bf05b21ad40b58b4701ee2534504808507220e34007838f12c206c40d682510d5e158c92891650b02163c36d89b517ce0a3c19983050376075c3ee87e11022201c41291c1153a0d9c38581250c6215cc4a14b3980b628943a88a2902d62d1c1ec8b391f3308141ec973f0dde081a59cc05b02d62d1c59c88f71e6f01dc13a809a9673253459c4d539e26354a78ac6a30861354e0428391071a3c543508d530ac53c560079397036610ec4ee4f13810a1c8a2d5c391071a158c2d5959e9bbb37740428f130e4624ba789cddd1ce3021402d838d11bd38ee37e8f6a9bbb05ac48e805b07ae0e3400a8b971bba24ac3ad8751124a24c449484a10d7e43c437180f7124203c448b92511fb21aac48d891906063eec230812711f623540c48fee9bbb05ac48e8b97010a016c6ee89250ea62cbc4984ddd82d624745cb91c511f6128449083d707960e3c6f382b3089a2fe622a8922972f016c1eb83cb071a0e3c49784b50eae24ac1cfc6a3086d05ae1cf8b9717f205aa6bdc45513ed343650f8a230e9228820b5cb971a1a05ac1eb83d11bba35ec272839f071a281449f8a23097e3db26eec39f1a1a021402d87bf0e4612ac5028a1f08ba27a26bdcb97010a2cbc17683cb1a1a060402d83d7071a5b0c256881d11ed343604283d707960e341c78d0d0e4612bc688c6a9086d34361cf805b0f7e2d8c1c68929144253944cf4b9787b22e5c102839f06fe09944794b9786fe0e7c5cb4b9d801e1a9c5ce4c3787b20f44615c3472d29237e7b586fd1ee119161e5800f00fa09c4041439f873e1a6c1bf439f873e021446f82ed0b2e191413995212c7647dc3304a15830e018a322c3d90c8a237c17683d92c76081246fc8df07b2191446f800f142a5cccb1d8ac785c206b250ac8df12d30f64102462d8796003c31648df84e602141cf89690e46237c105835907b20f5c1e58a15030212bc35491e5041208ac1c68a411f6e3d0a520c38d1ed1285613980850cc20e7c4b488df00b6003c009801526aa23d4a91837b0e9e4bcc47c86e322f5237e139838d001e004c0c68c672a16237a4b4c27304160e7c042805b0cc225a40fc834b232618c4a6d83d90722003c1c781b30412155c8b24969871a3dc41e5800f00260634633818500fa542c47b86ff20aa3b147ac942b1c75230631882088a8713648b4439f873e150c34dc27307b2191613382048aeb0e4461b4543810a19941cfc8f3010a0e342a18bbb0c8a15d4047839e8aeb0e442a1827118e215ec042838d0c8a285c8dc8929002a0f5c5dd817501e20f64520869b2e6615d4686469b984a1b4450786a119e1191613886648a8702142a1827d0cc9150e1ec8c51010a0f2c1c6800f237225dc041905d1d6a40dc109902a89bf25dc202ca0f0bce28821cfc3b913b10a7e8d28e7a810b0e7c1c680851edd07e60fc829f14161d24504429f8e9e1d5451441f9944a289c3a58a06816324e449289ad11822422042c0850a9e02c42d285fb0c8a150c02d83d907220e3c6ee4085816219241c88085080a31c42bf8543053e072c2dd864507b20f2c308837f01ee0f5c007838f00260f4400a82210d3608241a2837b05660ad443a81f9089a46e40208ac702ea12cc26f80f109ee0cac4924875871a0eda34dc0b10c9202142028c710f3119160588649080a02141ec85ff18e21e6410245439af61012150c5af11c902c620283d907960a84304854f01620f641e582a10c12153c2028085071e1a6c68886450a860b041bd47a3943e243c23089e88d37101404282b5055a4944322c05b0f7e0f5c1e5800f002a0dfc8dd818d02f203c403e86450a7b0cac49442a1853e072c150853c8c5b020c0c0807e8543101404283d905420bb450a42a1810a1014638829f039618141cf85df07220f442dc862d0afe506c1a3963b29b60b2c4cf82a1141d18b614f81cb080a02141a594db0745101610f829f0396101429ec00f2aed1016202829f043e25a44e381cb073e016c1ec838d001e416ca5881b1040e27242fb82f518550a961c8862d21c90a8634d853d10ea1e8c15041dd81c63eea0ecc1dd054a07626eecddd180539be4dc8c790b522d1a6a9c5a913b9258e4b18c798b4a168c5ed4c09981228a43a98a0898131d643a68a0a92c72d1c2d489d8929b1d643ad8a24929731e4512875b14111016178808500b60d8420248fd88a627c2202c38d1e850e8e007855303650bc61c68f54853f302414f88fd071a442c9cb82ad05e2252c737894d06063d5214fc8fd18120e8c6a9839f0bbe016c1ec83cb07220e341c7840512c6526c87383550c1a16e4a4881fd03360a7c3ad8a0509a227dc2298cb113d10a7e5088a191366268429182cd06061a6c14f496380b6354c47e84051ce2258c4af85b313b5258e3a889630b66277a738c3d90796)))) (q (q (ReplayFast.packedGroup 6 0x7542228085071a0c147b8444587ae0f2c1c6838f073e12d2182c12506420e348304301824a07741c682f1860a268a137ca210eb228120eed39703ab049402d81d505e20774180826f129626cc183801501f20f5c07a838d0b1e415426984d913f211047ae430183ba0bc41808811052a1aac635430183ba016c3ab82f1118205ac1c68b470aea2f9c1808583142652f45ed43019182337a0eec2f1002a049407c83d703aa03d4460816b010a016c1c8838d1392269c35a828f06022d1c4e58add1ee215d434586f70eaa2f9c4df81dd1266398c1ab8b2d09b2185431889bd0e821c2c33781bd0ac6270462c8523113241b48438879088a2272180c16b13920bc44b18c6b0d562532178c015024a03e41eb81d501ea23040b5838d05e2271c255829f02d60bc44a189931392016c4e687490602272a4a1c8c100b605ac17889c7095627244e6874917ea272a255c12501f202141e5800f010645e403e42f180b604940ea88c1071a0bc43a889b7060e1b1c82d42f1824a07544d9830705e10756092808500b60e344a18c0f1aa6075440884aa981f016c0b58943010a27244e68749139607544c983010e4521867d78860928705ac02d8391071e45944a18c0f1296272463d89ca981f049407c808507ae0f2c35484af0e45250e09280f91bba3f62460c12501f205ac02d826f128627244e587490eaa27344df8ddd1fb2049407c816b1286016c13789cb13921d544df8749139a3774042838d168e3dc437f83d903ba24cc4608e6283bb269c1c681dc9287021402d816b04de2d1c09280f907b20f2c007894b1aa637744a1808300fa09d4330863121d9250e09280f900b609bc4a58d531bba3f6409280f900b609bc4a58d531bba05ac5a3838d001e004c2c785730ca237140b981772a16303a2c7c38d12861d5c4d9858f1281250e1c689b50b1e250a6eec3d7002a03d42a180f09aa73a8c3ab8751145131e645084b484df049407c808500b60f5c1c6801504de253414a86ab03aa03d46358c790ea23ebc4db8a231aa60a7cac884a1122a11844f74d53852a1aac63580f907960e34007808300fa09d42c78dc502ee251263cc2950d5631ac0b5808500b627343a789bf0e464784250890108c226ea5fac16b00b60a543558c6b139a1d3c4df8015024a03e41eb808503aa03d41c6838f053e467cac884a10a2624044dd844908aa26f25f9c18911c52ce635f86e301ee4942597c6a9131b0e341c78430929b05ac408899306020e3421989bb08c2114c480952513790c0602d816b024a258c07c83cb071a25344e6874f137e12844dd8f55061a269c3748301131a3cc408392371cf5263600a83d701e20e3c0b9942f089a2c8a180c38d1eaa3c7418080fd12663cc428981311ed9258e1c68d24929b1b8c35f80f907ae0f2c1c6801524a21aa425790f11eaa03c41868fd9134d204602d838d071e1d446888f13024a03e402d83d707960e342578f5506c60c641838f31134a264428991688b1f0c1c0ee4541927e038c4d8426f824a05ac1c689c904de12ae4d0830586323d52137c12502d62724042838d03aa26cc1838f5483ab1aac8f2412582d6016c1ec83cb071a37744a68bf512c604940ea826f095212ac7d786bf0dc60c145038fbf01ee526c9288b9d03d62cba182c05b02d637744a68bf512c604940ea826f09523ebc37186bf0eb6281407b9251173a16cc4e9426f801e2d1c7598c7903650756092896317ea05ac042805b07b20e441c6826f0ac619bc3538b47060a26845128ea3059a30bc2ba973f10022f9c4c687e303aa15045f641d5837a0e34127921303aa2fcc01f83b8860b02141c6805b12c605ac13783910ac61a9c5a38bf50eae0c148bc88f684df04944b18bf5129a37740b5808500b6003c0d981b51022163c3ad839123460e342548fa1140a280413785831f76416a408c125001e06d40d9896317ea25346ee805b07b20f2c1c68811095212ac7d78a070dc63efcb9f826f165f3714a3590ec9023003c09281b312c606d40b5808500b6163e5a3826f0cc904964b18bf5129a37740b5808500b60e348018b471ee220445f6858f024a1d5c37f8ea30aea2f9c4aa8a110b0a416a4aac391071a5602092c05b12c605ac0428ddd129a2fd4801881112962d1c1c68125167223da2c7c81100b62fd44b180851bba2534801894b02d62d1c1c6800f0b1e1abc0d88b3911ee0e3402d8ddd17ea258c0b58085129a400c5a3894b1022163c00786af03622ce44aa4811810a0e3402d89631bba25345fa90031ee206840cd83050eae28442f389788b1f1604042838d00b6258c0b58ddd129a2fd48018b471ee20e441c78bed05aa2cbc0d3858f024a2f9c3ab86f703763a8c4bc916504a226cc0eb87dd102243ca597c94b168e0e3400780130362478459c933d165d2ce60c182751b892cbe1c683b717b5258e042800f1672258c6a985a387220e3435085a30ac5258e5fa894d1bba021402d896309522cbc7d34963967205ac042805b07220e340078b6312c606ca59cd53d1671258e35089630ac5400e02d84a90d5646047d74fcf84d208127e0ca051f7f1d6c50f4fbb86c240d27d7cfaf14161d445034faf8eb61d4c5134fa794461d4c5024fa193fe1d6c5084f9993aa39c61c685af076939be230890097eb0e3402d816b17ea272c0428f710dfe) (ReplayFast.packedGroup 6 0x21c492988a30a76263c30a85df04ce19821cfc30100b61ca468685a518050d9e0c6838086034e5c02d830106ce09bc00795fb13b210ec0d9436794421d2c502430184de1b644ee82ef1f3209bc36c8301066f0bdc4e7430180b61d2c13782ed0d6e0e3c4e9913b0b02165c2d889d712a206ec9cb8995051a0b3c18089d1089a549426980ab120624d458f834322090c0616781bb00b61d2c4e983010fca11540eb89030492319a180c88124a62c344c1426f815e271c73889b8815f016c05787290e9a354c1dd8e7113b902be1ac805b015e28a41378b47144a0c0450983370b02160c2ba8be6866f02bc514805b04de0d6451282d90602284c5ed8b47071a0d9c31883370e1622043f283b50b66484c5f64367815e28a402d826f12960d6451282d90602284c5ed897b13f62d1c1c6838f06a226d422983b7076a27b401f85990b6622845f38bed016e268a19bcb470c2a18c4314870b17ce06f444c430180b60d641378bdb04de016c1ac8b47071a52f2137c0af04de27742d48b7e84df02bc1378a2085ef0e341c7839e84df02bc13785af13b909be057889b13ba10ec0dbc00f0365036e2d7955e816f16140dd8303116902be02d875901b602dc0db80af181209bcb9f866f237a0bda057c1b701b602dc2228301066e39c415289df12f65cfc33786db0dde55d48de8951139e275448189d11352275c16a81bb0d2a02bc35d8411051e0ccc40443378602016c1c883bb13d2283c4bd90e70d2a27644fb8a1708761aec2088c250a464e5c4cf828d185e1ff440087a510e61bdc29d430180b61a84aba82ef077627a4487897b1af506de06d80b700b606dc1808445066e0d9c1dd8e7113bd0d9e1ec83d112f6150c2b981130db614e41b3916f05de190229cc3d116fe39c42ce85d686cf18544ec8951139e27544e889a90c521a54208828f0d0a275a19bc43b13be044c33791bd13b10c0602d875906010bde19b82f6836f036c05b805b0eb206dc180c26f2a7a0d9c17bc2f713fe0bbe177830086cf016c13783378b5e274a17bc52f001e59f20dbc0db016e0bdca9e80db016e0bdc0db820b06020c7c73883370b02165c1b3898712b20b54566939713350d9e34985e706cd11161c6838f0d4607545cb843086cf25444c189d7049a0b540dc852328d10cde06d82f7036e082c05b83011ce2226c4ea831f13be25444c189950aea0b54566858513ad0c068cd8c1e85ef02dc02d83bb131624fc4bd89f70d7602cc4ec843b12ba4e5c16a81b919ee267a0dbc0db016e39c448f80db016e39c40db896b1e6e2392177c5fb0b4507561c6838f09463c520dbc0db016e39c40c188e482d70e444eb859b12a104ae3e987f0816f016c3ab835912562d1c4a58d53016e26cc377973f025625e464c8f3711e904ae1ec94f6816f02dc02d83590eae0f6417a86df061205ac29c812b05aa0b345f689a10336081a095c05b0602252c14783591aa607544a08337025654d426889f901660bdc40a82ef0f3d04ae180894b02fe0a3c4a0833706b22d1c1c8870b11ea3cdc4bc824d153a2054409882306ce04ac0db81bd0afe2f9a095c12b0f3d0c064a5817f12820cdc6a98359168e1854314863117ce1c2c0de88f51e6e25e41268a9d0fd608da0b5c28f06b2016c3ab894b1aa6075405b8941066e2d1c16b80ad02d61e7c17786290c622f9c0de870a85df06dc02d8b47072215fc5f381bd03761c2c5f6835504c6091a0eac05b168e0e4435c86bb17ce27e4314857f09a20af43a1416b80b61d5c05b894106120cdc40a9160816f016c6a9894b06b22d1c3ab835702da39ac2a184d9165a319431889b313f22f9c649870b17d20a3c18481bd02d6016c4a58d5309b20d5c05b814882d7244416b80af0f3e20548b1411386ae556a06dc301088a016c3ab8b4901b607544d040db81f2016c4a58d531bba0d645a383210eae0e441c6838f051a0b34a9f87fd022614e4ac789f9086e1aec337973f0e160cd40b58bed0b360bbc5f380db037a201a089c321059a54fc3ff882310061f3c02d8b49090610846a98359168e02141c6838f02b6044c21b866f2e7e1c2c19a8367049a3f32222c0f900b60c843ab83d7079612d44f5848b1eb50c0607c844516920e3418083b500b61d644e989cf13be44c44bd8903060b11544e8430181f211145a483210602122c4f485af139d0c0607c84451eb50bc69538f8483bb1ac421c41d581f20f5c1e5838d071e31e206dc0ab0166036c0b9894082d70cd435d82cd051a06e41278c2f0ffa1ffc4038823015602cc1b38941029a0d5ca1f4125886627aa042c05b071a021409280f903aa0c0418284451ee205ac71d8a2882d7016c182816b071a04940ee874d05e105ae09280f903aa0c14222816b010a016c1c688df13950c160ee830103aa05ac042805b001e0c142c791970b4606ca2c7cfa7138d0c1618281d50d3e049407c808507ae0e3400a871f0dd203d47aa8f1d01fa3cc2182cf1303aa1a7c35e812501f20f5c1e5838d001e00541828de700fa0ab492886e901ea12ae7aa8f1d020239ea182cf13024a03e41eb83cb071a0054289817701e23d9c7aa8f1d1ed23db4080883b1cf64f14707430182d60c1418089cb03aa049407c808500b60e34222881c860b075409280f9010a0f5c1e5869f0dc631ac38e82ad1bcd0c06180812501f2)) (q (ReplayFast.packedGroup 6 0x52c4fb45398a72287a29dca111216116c4f94539942e160c507433b867623ca22cc2b3058607ea178cb6505e2118422f8a0685e324241788910874b116448383a51209116629c83a508b2278a29cc9f108be278226cc7850ee61346061844589a211144f8846313f11346484891108ae241a061c3d7071e0f44224844d0186139224bc38f0186112a222c45b08b2281a1d2c45508a2242219dc33b17050e7e1a68aea8683186c1a0436f837e1e6219ec00f00260054194433b8b662392194cbaf2a4502be0578041139500b6020802d14510b3e1678c8e862b0d2c22242f38d4216aa178c45d169d0bae10e8ec285bf3794663428f84fa392a146c6bf14e509be1f4956084d71d2c5874259843e38fa0fcc2612661077634f849680831bd40204185852a5c420bcc3f92ec105ce1d983a482db03fc93a41258a2246c206ec21725dd036e1c496348163508c96d40ab91ee0106055805b0162036c3df804104fa0372020c0ab00820dfa06ec00f0026005447a87552a45036e0558041024a05b4175851f01b609cc8e180dd06922e6a06dc12502da036c24d838d297a003c0d8416d824a02ac020802d02e605b41bf417381b60494055804106fe2c9c1c6800f002609f46c6416d84fa23e2092c0db071a0edc092890f01b6015c4794125824a00b4511897b2bfd052e22d890e824b02c450f411387b20446138820481b7276405880ab0082016c06d8b271805036e01689df0222003c00980ab0082036c1758063013a2392088c69b015502c60558041005a0bb40588e7113be036e8e1827d11c902c605582ed008200b41be834b144502ae137805b015e01044e48755137e147c057805b13921d544df80ab13260b4c146802d139a134426c89bd1266036c4d386df061e02c206dc0b3015e272435a805b168e00b44e68391071e1bbc8b283512e7e1854314870b17ce0cfc0de82ab10fa52ac22989c10d5a26ea058c0af005a273402d89c90eaa26fc26889bd09b20e340589661198902c60578933139202ac4c982d30d2e0eec48e40ab815e4e5c4e480ab137a104466240ab871e0e4401680af139a036c8b293971392016c3aa89bf015624742688b2d21c624cc058814f1201036e0578041272e272402d8755137e02ac1eb83cb0d6212d429040ab815e00b44e6807d137627244bd8b1280fb0e341c784a303b90106057804100fa02ac4df89c701b60bcc4dc85af2395036e4e3890101b6117c4dd40db81b626e2055c07d015e010417b802d139a25ec4de8bf313761154480407d80820f5c1e580ab05ee061425a8185002a003c1e5818d00fa0f5c0bc80f109d60cac18040ab808200b41eb838f07a202ac15f82b706960d241a28445141626dc4a284e50d4a112c4d289fd061e5d8a055c0ab00820bb41bd40e39ef20bc474040ab805a1a6c511836f00820bb40558613228102ae1ec92b504b20824016869b144601041eb838d001e004c1e880151fb245a41a88139224a4ad4078827104d605f402e89d90b3a0ee2020c05b008202ac07181250eaa00b418a8ba681c709f40c687be8157010402d81250eaa1ad401680af07220e345a389cd137e044448082df02e6269c14780e31cc605b41ab84d90226185431886290ca219346ee814b0cde1c2c5f3856301560cec0de89c1055621f4a5540e3815e049402d8755137e044448080e302e700b405789cd22d213442f9411180b604943aa80af137e00b44e6814d02e605fc6ee8fd90161010602d81250eaa00b40578041139a26fc088916909a226f422d8bf31201044602d81250eaa02bc02089bf022205dc4714111815e010402d81250eaa26fc071c14d0162060c47140b1815e24cc4d386df071a247456e82f901c6205c3e781110906122c21989ba8083016c0928755029a00b41eb800f0026005418080f9062a07e43df9523069601040ba807912e224e4078890906523f644d6828f0dbe0cf489580b1102a12e424e915f18ca18c450081bd13090c5602d8755060203e40a683d7002a05e40c6818b01e2235c47c88d3062a3f644704315815a0d2c479828f0dbe0c5419e82f9158a205425c849d22be319431888ef037a2372180c301030a063446a4301801e004c00a89250302548a168c34529b5049601680af1392289c1a5812505c20dec05789c900b60e7c29d87be824b02bc4e489a10d2e0494180892b0c8a0c9c1cf892b134200b451380af1392053402d87bf02f2062c6ee894112223f6419582d11366120c5a54301830223d2092c0af139200b4513834b024a49ec4884125815e272429d8a0707ae0f2c1c688f5030212cc22f8124805b02bc02d8729060207e4686802d0e92272429c853b831a23d229cc05b0e920e7c1bf43bb95860be21cfc27d11e90e06170834506f900b602d83010e5207e405789cb144a0e7c1c089ed005a02ee2308912805b0f5c1e8818b005a02ec28f4381860202bc4e5805b0e5234341c0827d11ed0e06394805b0602343407b80af13960e7c358844503f20b841dd8380888b0f641eb82c1068a2a8a208c38d071e22821ddc18d11ed0e7e180805b0e5234341cf83bb0b66300a1ddc05b06021ca41dd439f8602016c394839f07772dfc601439f92c20c0451289a30d220b4c05789cb00b61ca4686838d0b020e7c5098c030b32286c1db8523007e52cc3ee87df10ee) (q (ReplayFast.packedGroup 6 0x17fc8bc459b80fa014c60c859b0d7e1b8c2d8cb9d24a1166e1c6800f1a8e177caf844c78d2e30bc5cf8708892f2554acf445d8f12136218ac96f11fe11544b642b7856e0c521b6c3d7071e0f44b2b436997de27221b3c38d17550cde498892b0ea22472194c231060b007c9dc42d7806e08449d542d58dee1e4c02d42a5854a24e425d8936854b12fc26389f0853b014c1b380ae84d70e441c7875482d709348d0829c82bf060ca9b41598d4e31aa03ec07d13a605ac4ec815f05ae26e418289df0ea60ce40ac805b0eee2774135831f063623344b5899522e2066c152895105aa0db2182c0f70651057e4ec80f702d601f40af830506531dac34d80ae860b01f416b89d282bf26e44e989df02be0b5e4ed8bb513a611744e7958f1791057e3a9805b0eee27740ac831f06360c244b589951352066c4a8824f03fa260a0acc75300b61ddc4ee826b119a45c446388930dba43d44e782d718de05340ac815f126a552c48142d785aa0b5c4a889030b62547a135d53304d612e425d8935092e2742152c15f28da240a0fcc303028d05ae03e805302d6044c0fc834b0ed201e44ec80f70d4a31aa0fcc16b00fa274c4ef89d90efe016c3a7953913b5044e089805282230994088411384ca044a0b5c9dd008205ac3b989d88227044c029416b93ba010403e89d301862f443c289d880fb276403e895102d60da44ed82a50e8e1e243be8771137227744ef86dd060a169c194834103f2260a152c07d12a20da44ed80f700b601044ee82a513721d444ef8c6b0d520cda1b4c7832a790ca602087470d160e441c6838f118e224c19489cf0d5a10c48a484830bbe1c1a0fcc3390dba01043a38053071e54cc0fc872c860b0ce436e82d900821d1c3628053071e275460286a3115221dc8df92532a661cb44c181f98972185422481f913a2131c49a42a58efa014c13d859a80fb014c18289db00fa09241b482a513ba1df402d86910b3626e2348c751049e277ca4d8982854b0c144ed89d5071e01043a387890ee255244dc89df1152093c43b91bf130654cc15284b913ae1124b18937286d31a444ee80410f1226e41278251130625ac15289d7034e161c595899480fb0c144ed82dd001e004c00a807d0d22277402087890ee226e44ef836924ae0cdc1c6838f0d5a32fa1b4c3390dba01043a3868b07220e341908369104a208c45688930d922c843848581139e177c8a4469180a603dc3be86a700b631ac4ef8751137209f42cdc18d06fd01f618289db13aa166c03e85d713b901f616e800f0026005402087470f121dc4aa489b913be22cc5fe833922e226541b4807d0642495a2cdc30513b60cde4e7832988a611845b44305871e1e0c19b804113ba4714885890305661134182405391e6166c029832911c9014e3488052865323cc1c683b5001e004c1db950b2a4a0ca23cfc5f70b4a158a3aac2950d561a1a3a0c31712cd1c7615a90908e171b8c34f93608d43030c59783a4867b2bfc103417183fa26c2029c8f302e2016c029877706790ca647a88e708a623a20b8c1710d42238c19488ea8def3f044e346a180a61a7c35088ea8db3083c79e46b585e22d94a92845d11f91a96354869f05e109e61c8838f04f21a1a351c68d0b061b22350c17111c6014c3a988f3167223e2194c75b11e909ce195892082e3014c0b888e70d5209cc0078013002a2634250952306521a841578aca8653005400780130652014a350c05302e2239c354827300b60dec15682ed18d623d43a788f885430ad4160837884e7014c139877f11e509e61eb80150dd21c4407a8e8c84e709240298085171e09cc3548c6b11f20a8413c88ea8d371a7c635469180a6175e1c6838f196109e6029838d071e32c4139c17111cd099e1c885750aed05c60078013002a05c4133952311e6014c37186bf07220e3c07b86870d3e2eba133c05302e2451c47488f30b36114c47a417191f223cc0298391071a05c435385f70ac61694472417182e20a84475859b11ea09e41c688ed11ca162413388dd04e6494c34888ee84e7099c46e859b11ea09e447688810fca2c6c23088db11a609cc633426782e2166c47a8267068e062c23088d28b3739c447242a180b6014c3a788f511e60a840ee417180a6003c00980150f021dec0b8427991b2166c13c88f286531e043bd832884f3014c13c877f11ca16cc331459b91b2014c1c885d70b361dfc61645d791b20f641e8869b0aea175c31e469b986e1a6c17480530ed20dea34dc3d907220f4413c825f0c82468c2ebc5a111c9165e511861b142d0cee16282b9253902ae50885871419014e47b80ab0676003c0098b8700ba018401f88f32a4a1a6c2eb87830f0a165c2d7952b07061a24351805312ae27fc4cc89bf0376161435046a38676003c0098b8700ba018447985d70b5e547c47346a186365cf22ebc5d711e91a6e479833b001e004c5c3806111de1a561c686918b320ed2342c38d0caa0ed22ebc33b001e004c5c3806111e60e34a5e83b50b0216642eb80ab0e8e23dc345954711621f8c16e8b87007e23b4a5988ee8c8b257c2c189588c27473401645f387b20f2c30481a70c1d175e19d88d88317062c88445ab83765b422d1ca21133e0c6c4e345978d42003c009806100ba16a41c1457587b2003c00983d1002a5284a32863c8ae725dc192899e8a87) (ReplayFast.packedGroup 6 0xf641e5800f04e2183c17981b484bb014c1eb8015011e06040ba80f1065609cc180845f11f503d61c786b516ca0bc45038451185227e205bc5a900f9020e02c827703f5016e007807d0746020c13d80b700b621842c791970b5e0bbcb3e40b781060e8c03e805310ea015c05b87190d4102de03e83a3010603d413d82d500a621d402c800f0d3e0864afc87090e2202da10cc391071a16a42b141ff852e1ba438440f580fa07fc02983d9043203d412e8077057f0454b5b40ab815616242c28a1881df1a9c077421980fa020c02980570eee086213dc1ff00a60afc13d877f0b610afe0ff8053030201f402c8277013909ee0ff80530302020c1d1807d001e044c1bf877b0136027403b827b158e0de213dc05300ae0b541eb838f07a20afc1a484e50896111213cc0fd1e490976029838d0772196c04e41ff81060e341c781ff1a222a8210cc3a309a107fe03e8053071a1a5c04183a30d4103d6029838d0772196c04c40d188b6248a05bc0570d41020e1d1807d07ae0e441c68013002a02dc35585d71116020c068877d03fe0a8c15a82b1034e09ac374871101ea08641db863715c215fc1b38272843307fc1e5923707ae00540ff80b700fa222c35585d70d4a0a8c15a826b0dd203d40688711052a09e410c827283ff014c05b888b010601dc0c1819b001e069c978809a81a302dc848805b016e01f444580830416175c35284eb0746014c1ec83d707960e3c1e8801505660ad4170826b06da2ec4374863b0d2209d42ff80f5066e16643308647246e1134068924103fe0d8459189c883ff3d648ea8e7881a3097473b81011e31020e03e83a3016e03440ff80150d4a003c2eb918d0796020c35583d71762016c15182b504d61ba438880f504e60cac10cc8fb08c224aa0ffc00f0d5603bc0fcc1b102bf014c2d98c1881df0e441c6879e81a3057c05b86ab09520f6419e82950e3a4a7205bc07d071a0edc05b84a900a601f402c8cd92b3d02de03e86a5071a166c07780b70dd258244908919123a23ec34e8319059a1c3440187a110ea00fc0688455122e134c49140b781de07fc1e5800f03f202dc02d87110656020c10c825b9e323d040828f48816f07e41c6807d2c1203bc37486db0cde166c27583a3016e096c738836d05f209eca788f4484f7014c13a827b2b3d096e1c6960906d102de3a3805307b20e341e88f47060e09d4136825b1762190c5bf85a91f1a16741db86d50b2e00fc16589811292261c4bf897d016e2622183c7411eb107e61c6807d2c1203bc37486db03fe166c1d18053060e0eec02d83691ce20db417c81f90a7a0d940bb8f3487771c4493e8f84860f0e3403e960901de1ba42cd83a306d20e3403e960901de1ba436d859b09d60e8c029877d1ce2016c1b682f90a7a05dc0fc836529e23cca17cc3071392264c4d389010d1e0c3417c95410e190c1e1838ad707761d442308914877726844d9869d077514f64a089330ea225121b4c00f1446267c4e38707121e27a434e815b17ae1d1c5d8843b16fe0d3e2d481b281df07fc029834f01de03dc1b48d2f1a16055c0bb854086d303dc49440ef80fa0e341db870901de0e8c2cd805b00fa2ec41c694bd06d10db64f789eb0ea226ea1b4c07d00a601640db41f99cde2722077c709069e166c1d183d907a21d1c3be80ef1a3615d492885810d521c5c0fc836787b20f449c7819881df0d3c03e838d06ce0b0c16282bd24a21c5c1db877d03fe0e8c00a836901de0db428d436980a6023c29e4367872215fc384876b0d4e49441b386c30a5e1c241a781ff0b3613ac3df820b0c0a0da41838f591b2a2f1c7b047bf87b256a23b5c77d0eab18dc03e434f83fe0e8c03e83d907220f4414b8709069e016c3be93470c864a4416082bd24a215fc353863780a60e341da83b700b216e21a7c2970e12166c1d1805307b22ec41a782751f9d0d3e1d182970e12166c5d8874703fe01f41a7934712d10d3e02981fd0bfe1f720ffc59b074601f402983d7002a56b407a80f10dd20d3c0bb87090eaa07f43df876b044207fc31b805b17621f7634886610b3247da31bc05302ee1c5c288863724a107fe00a807d00a60f5c07881772b5a03d4374875503fa1efc384809d00ae07fc26996008f7f0f6497a475587ae56b400a80f50dd2003c3aa92510d4e06d23aac05307ae005407881770eaa1efc3be83cb001e020cad680f50dd21c2403e86c1012e01645fd841519c11efe1e5800f01061dae04d80528eab166c1d1805b07ae56b400a80f50dd21c245d8805301e205dc1e5800f0106014c1ec820504d2026a384c6bd0d3e49422cdc05307b206343c08bbb040a09941bf415f82be014a1d1c00f07461afc371826b0b3601f438485ad03691d064b289a70e822642384c3a30d7e1b8c135959e8b6309f48dc43a38d7e1b8c029875500ee0e8c04c824904da2e3c2d843a380a61d541d186e315a61c243b187670ed601f23aac7090ec61d9c03e8053071a1d5435483b70ed7015c178430786322464183899086330c64181891a83f3265c4f589ab03f226ea3aac76707461b8c1eb83cb071a0e3c3928437095d1c261d1807d00a61bdc02c86bf0dc609ac007871f0d4e06ca383caef138d0e8e03e8053071a0e8c02c83b68def21d403e46a580a61a6e1c6869780ae0eda1d1c6bf0dc609ac1d1859a8d23)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb4042838d20ea145c7fb4325805a0e344e489011f6e095422d90692e821fd218cc02d010a0564327827301061d1c1c68d851eb2075c180cc0110a6212c3fc889516cd09f6016845d010909ce03e805300ae056401680850c9e057c1c6907d03ae212c87d827308ba09f2139c38d005a4404838415984da01f40af82f90bbe020c2b2802d071a41b481a815920f2197c9208615081209f4a42426d80a60be4016826d04ea20c2129c2f901061bd4129824905b207e4600827284db020c2b2802d010a014c32d897704da16e2129c2f90aca00b404283d9071a0f4418082531b0e416c82f864f0c7a1cd43b38c6b1eba281438b8f5909de415a129c3010dea0be4041856500fa00b4042874706320b640af87650efe062c13e92411f6e10241ae835b109a214c8e387f90bda17bc12985c7114621dc43e88a911961a8c3968a26863300b404283d9071a0f4483c8da120fa193c31e87310c8225dc3b481fd04d65c144e343018dea020c60082f285b315943aa40b9817203d215bc02d07b20e341e88d1b1b5509f617c827d056e257a13ec02d010a1d1c13e89c10756253a13ec1bd005a02143a3824f05b22564351960d113107e60168085071a41e432d902e83af00b41c6948908120fb48384159805a02143b9805304fa0d642ef83d9071a0f44836865f20f240d432383ed04565452041c07d001e082c041815903ae0c040fc840486030e340168f7083af020c17c820b02b215940eb83010b72082c00781b503de4242180c083041601f400781f885f3159403e85390156057c32241d7841601f4016838d211a416c107903525a20ee20acc02d010a0f641e5838d0bbe18443068d470c96195494e89471b4d020e105807d005a02141ec83cb02b2075c0ac80830396082c03e802d010a0e34007838f01de1c3c368967b0aa6369ca0141d78d0a183a0acc15904160c5450f41598416020c0e5959f06020c5417c81bb005a02143a382dd03ae1f9445986c90d1e1a2c510815913d255342eb84d083af082c0e58497062a00b41c681d717be092456d905d1316271c316834724b50c06007967a8107082c0418301062b01f40af85a5092d0c0603e805312ba16b460c40838106082c03e802d010a0f641e5838d0602183c4ae85ad1b4a369c94e4307805a02141c68d871b124a72180c07d005a1a140424083841601f4016808505f21a142c0802d010a0f641e58391071a0e3c1e886d10c1e1a9c0d080831a3615d494e876922ca1d046c34083805a021419d858100fa014c4a38c23253a0a5c15680830e810be62c0820b00fa014c1c68c13092d0bde10f861085e700b452042f1820e084c03742ef80a60f641eb801501364404a07822b0246501a15bc24f13910a762e18d830bd509ee1f68c7f171509ce0168085071a196c329908e831700b4042838d206a193c81c41118222271a0a5c5971315044e0168085071a0e3c35484390e22494205dc14b143d00b601680b780a61bdc02c807c815f13bca78405b8e66113415d9250805b02dc016800f16c606ca016c0bb00b600b405781130f190446127898a81c70c8467340bb808202ec2d7807c81770e3403e83b500a601f40af80b700b600b4057874707ae0f2c1c7865b0caa04440c582730d4a112405d809b0a3612d403b831501c614ec13d89ed137627ac455895284f72c8c22a89f8817701f4352805b005a02bc02981830a2e02ec071c9051222114c48340bb81762fe449040bb80b602ec1c6807d076e02dc29d8053011e038c4f5845b13c1038eb46848b0bce038a139c11101e909c600e8a3a8317044407a84b90222016c01680af0cb6193c2c084eb0ee214440c58425016e016c01680af0e8e27b44dd89e513d627bc34982d90d92230ca99418b9f0a103c42590fb1ef23e5c8f58f48822301f41c6815f071e10dc35881b7016f010405b85a500f902de0208111016e044e02d802d015e01f43ca8a1f0d4a25ec2a141118082016c01680af016e1e32068c95d0b56285a020c38d076a01f2016c11101a2010403e802d0d4a1362088c05b005a04441eb83cb071a044c259843282270f6402d811103161ab4016952701a20104089878b0696014c1388c5100a606040298b0504f646bc222427180a606040078ac90365062e088838d071e10da089c2f70221034602d80d1144a288402d82ed00a609f43c2861281a3016c0168a09071e044c4fd8c2901a1044e016805b08ae2822068c463122500b608884110226267c02d811119da01f40298113005a062c06882710ae5062e50f80410e8e0e341da8581028d034602d811119da01f4029802d0d4a0634193832504f646bc068805312562b644bc40d1871a10cc25180d111f500b61c686a519da0e3c512891308b627ec4bd84492daa00b2089c053031a09f4b19411180b609cc1a5811102260a743ba818b12f601044fd8a2508b6244a14ec11105e201f469f8052822309cc02d805307b204443b7804113da0bb41a58053053a01e415b40bb8176289216ac1bf0c81035e06b89ed125e121c50440d781ae121449042b79226117c504427384e6016c03e86a5005a1e243c387a2817702ec4f6427380fa014c34d805b07ae0f2c256827305e109ee159926684e7016c016838d10ea097413986cb076909ce02d802d0f0a2d8c13982ed056e0de2139c05b00a6) (ReplayFast.packedGroup 6 0x14e07d936d2e39010601d81c8805b0fe4a6c940f220204b49614015a2965de4a4380b3067e4b0a009c31b098d003e009807d005a02141ec83cb071a0e3c00a800f0f060ed42d4860900b612e4224804100a641ba020c05b005a0214009800f0f060f643b683d100fa0e341da859d0c7a13ac1c28041088241c48348a23098231a202dc02d010a004c007878300fa0e341da86cb0f0e1a941c7890f00b6075421885110a2e3fec4e3815b1251016e02d802d010a004c007878300fa1a94487845513d1016e01680850026003c3c183d90eda0f4403e838d076a167431e83cb002a16a4304887509d601048379089212641ec1fb85110a2a044420390831ffe3b64426884b02124a9441b95ef00d5010601680850026003c3c183d90eda0f4403e838d076a167431e86cb0b52005435e83d7071e137c02084d30892113491385150576494437981fd029641c4800907d210a50e48f440418026003c01680850f0627da007c0b7002601f40168085008216bc365805b001e27dc502838d071e114445089e880b7004c35e802d010a0e3c224805b0185003e009807d001e0d3a029c44113ed0056009807d005a0214007877b0d3e00542da95f9002601f401680850ef21d8c06186bd00a60e34089869707490056009869f03fe1af403e802d010a086438783070c0a09ac3a0401380fa0f641e5838d0176005400980830c12164c1da4083802602ec01680850722192c32a85768027005400980bb00fa00b404280830d0a1e52041c0bb00fa00b40428685010601f4352890d1432004c00a802d010a1e344bd845b13e9005600980bb01060c1c00a89c3013e0a5414b899d060626ba04fc083002a027c50080bb005a021438a83d7071a0f4494e8c6b0d86480c50e89f50976368a04fc083002a286405d802d010a177c2eb8d4713ce4a74361845313e9005605d802d010a177c3608d472539004e05d802d010a004c3c08719002a1b0404f4015805a0214009876901761c643c0877f00a60054132814b01720adc94e4015805a021400987690106287405d87190f02005404fc0b925390056016805307ae0e341e886c324060a846d181750549004e05d802d010a0f641e580ab0ee6183c30480ef0026067c5fd401381560f2c1ec80bb005a02143b986090be6034430787750d7e0f5c1c8838d001e004c00a857728ca1cc415c9251013e12b407a80d71ed503d607a805281df02ac1e583d9017600b404287730c1217cc068860f0eea1afc02983d707220e346d280ef0aee1cc4928809f095a420406b80f58302062a077c083005a02140558773142d034605d85df010601f401680850e8e0e441c785810a9e164c8b28a19143626744d786df061e4faa055c07d0d4a02ec0168085071a0e3c05580410caa0342055c0bb010601f4016808507b20f2c1c8838d01de18240af864b0caa15dc7b780ab12b503be041807d028e03bc2c980f51431051e05d807d071a0692077c02d071a3dbc03e808500a60164077878904ce2fea077c0bb010601f4016808507ae0f2c1c6878b095a192c12e8f6b1ed22b547988507140102ee03e80bb0d2a00b41c680bb00a6020c0a3897304ea03bc816902f07da1024425883729a103be04180ef143602ec03e802d071a014c04283d7079605543c48a0102b2249c259848920d641d4a3e8e4900ae13620acc02d010a1e24029814712e601f403b828f09b105560418a1901de286c34580530176051c4b9827500fa057c4ad802d010a1d1c4e1824f131205540fe8631135e197c18483330b021f9caa341558106270c50d8a1900fa057c4ad82dd005a02143a3838d143a1e3c19c86a5121a05540ad832106d62094a5e88ad2a9228320aac07d0d4a2434029897304ea00b41c6892700ee060c10a893b02aa3fdc7fa95171d4903be05d8083143201f40af802d010a03bc3be8a01036e56449d8414780fa057c007820b062a06c207ac90d08c2279a05dc07d071a0edc05d807d00a60164041838d076a285c2c981b681770bcc03e838d076e02ec016838d1ecd02ee1f6807d00a6015c04180f509d6101c425883701760ea207ac38d071e228407a4111871a00b4837808500a60f6404780911ffe40dc286803701825c548448179212502e61c680b88107020c016838d00823dc4016838d07960f6404286551a4a349c94e85530c11034621b809f87b20f2c35486ad0c11020e03e838d02b252f42b28159143e020c4bb81a7033e1b444ae81bb133e00b40428747174a22c43f188a9237e21dc169852f028e03440ed8249007e027c37a85ef111e1fec0eb89c702220c0c0b841d78aca00b4042874706b21da412a8a230b2e0d04334856e813f267c0298a210b460c9c494818100ee027a0c5c05307ae0f2c25696e282b30b641c6807d076e00b404281590c9e09b417c8083071a094c7a0902d03f2062c0eb8c0110961c1487d8837206209cc7ef82ef2e3a3eca139c02d071a40b403e805300ae021428b8b170889094e03e805300ae056401680850c9e094c041838d248209cc2e1827d04620c6419d86210e521e3c19289cb18020d7c7fb8337011e47e4768433b805a0e3444b88950f8a214ca4491eb20d10c96382807d00a6490402b802d071a0c941af8321066e075c17d884b21f60cec8f58ff4867700b40428053071a023c28b8ed2866f)) (q (ReplayFast.packedGroup 6 0xdb6b2990188147075c7968f3f1e5e0fb41188ce50811003e00780a286d7003c90f4369801e4f721b3c00f1995031600780c4816b003c05a435b801e450a1aac00f27a90d3e00784d4830b003c0c24349801e57521a0c00f27450cf600786348677003c9154339801e4f2a19bc00f23e90cce007948e864f003c9ff4325801e4f9218cc00f221d0c560078626860f003c87542e5801e0f7200bc00f002d075e0d28215002a37c418383150136075a147c00f004a0ecc2ac81f1061e561c5fb82e50169075e00785d9051e0f7ca4781d6851f176401b85df0632521c041822b0aca0a3a18ccea9076613fc549864f17fd0c5610a8ea121fa3ac2187c3b321fd0c1e10a8eaf001e0c1c10a81a507c200dcb298eab27aa0962183c2151d423ac400a8df1034a4eec8898eac85df084c7a0429381ba09fa147d72b03ad09ceadc901e834b0694798426780de4e443d741a584ce06946a294a304e607a420a8023044a160444895990a5e06bc5b183b5175109cea5180151c5e4f7c20a41a5803e06947964267842a39d2132c00f1ac1094ea688fd90aca191a10ac25307ce0a3c10a80211469094e1478273264e099c7f08273042a094c13282ef052509ce10a82731e6600dc17cd3ef079e0bcea5f92f4852b589c9f7427385de0fcc10a82671fc23fd47f89007201a1b64382827284cf5d6c129c25305de08541338f411fd61c1414a425384a63f92177c21500420a3c9ba42d9885e1554653428f851e024410a428f851e3cb2169c5d92e2e5cc479c42bb80b2586a15bc6ff09f259442f7428f9e665d6c14742a5a722212a150c1ab048d057e01b815e852f1924a9442959fc200dc7f694812912170c7f4884d238e07c469c429385260a5414b8ff10db2003c38283f307c61024426885d238e4f2c2f795e7201214bc1e284ef2e6a329a14bc00f07e60f8c204884d10ba471c14b86d90e0a579c2f783c50b8214bc8878ca70842123427791f0852f003c1f193cb2ee10a56806800f07c64f2cb9890208527401c00783f307c61024425883727962c54220901884cf094c1478d67201e099c7f8428f9176212c87d91eb1e7d094eadd8253200d099612c8f17051e11b4bad8ff1201a041438283f304c90a4627f926e84fb08ac13e428f84b23c5c803901b006e0a3c8a59487010604c411585652eee4062147cff3041e0f8c78b91570a5e176401b83ed0812213442591c721f617bc9bd928d203205e6327817884fb1594b95426b8b9a09aa13ac7010a0a49b457b427384e609b480542739fe2083c38283f3081221340f891c7258a586a136c5352c7a1022135c64b02f102be09880ae80ef2f3c03b8b3684cf4034b11820f1b050996204884d09fe546a12ec6f1040d03a63e680e884a74074b2f91ea843311a427796cd0921085600a8e0883ff14bc81341f98ba6456a0ebd7311d55075639a81c682e30ef46ad415588da04d200ac1711e66075400a8155294600c4a408f3e82ab22ec42787ab109643eca3e86b907da3ab46ba801b298250a200ac17129463ccc0b881d5049200c479d94811aee055429790f722960cfca3e856b0062520445d884f0f56214c3ce86b9002a08dc0e987ed008e12742c6415583aa055401f941683ab0554a458170838f00c487d88370d9a58b4a8e418ba8fa06f41e08a3b05b62c720aac1711e6600c40ea81c703aa05540c581711e660fb40eb8d451d5e067475641d782aa062c0b882491e66177c0eb41db8e6a135a0eac1d502aa3a946b18d650b02062c79983ed11763784a1441d59e665a040aa81d502e234d42f194a31d6107560aa818b02e23ccc0ea800f0aa605c41128657279e5a8488c41d58b020fb420a94b91d5105560b88f33006207540aa81c707da007479e819d1e750556798817103d6055479941c7838e3ff20aac3ed003a05520eac1710bbe092479981d51e62075e1f6958b0c4a22ec886947d0782148c34c884f03761eaca3482db1689071ea4094a320010706013822703d655da0b8c1711e5906de238946682e33ccc0db8e751e6605c40e381c08393156481341c1838200c41f681c92c563ffc6b28d631176170ca3e9481109a212c7f7856d238e20dc10785eb297650cc34986fb0a7e21bc21f87a48393075cb15900082e33cb40b881c91e6605c40d28e748383062c45d81a52c163a920b8c1711e66070468982de8383075445d96f5004e08a4a8782eb2c163ff20b8cf3302e207047968f3d1176213495292ff1ce9070679981710382071e01f941e838307041f681c72ac63f7a0e3c1c703af00c45b941c7838e075600e8f30838f07041e088bb039621348e3882d2c3614bc1cc8fff2002588c7f741c187da3fe400e83c12c3a562a0b8cf2d1e6605c40e081c70393006c73a41c787da39d47978d7e83833aa47f281b780363cbca2941a59e5e50a20c5c01b003a3a920b8c03f013a45120afcf3f29023cea0adc10d25650566b54958a82ab587cac5414b8b825d520a3c29105261e5a089c1c10b2a45b2088c71907ca227c10591ab29a60f6c6d440fb96ea2d4c1278b5e81eb146c55540ef88424f3206bd09509da425a068c74d0ea22aea061d44b2df902eea1b922081731fcc11b40b7ac760822055c00f038e005a04fc00f06aa4f72042d68f225e53a2041c3ed177901f6a74916d2d1d016e1c4846925c9) (q (ReplayFast.packedGroup 6 0x3c0c74e90fb106e11f488094d1250e0e320ffd4a3038f026c14740f5819a00540b2815f2eb603d4ac9884b21f600dc67f976722023a74781822b25f20c3a07ad5732946026c42590fb220208ac41b850729a215940e380f50a422a342d28aaa81eb193c31f873501e9071e425883729a2159404d90fb220208ac0f88507038e193c31f85b90eda2aaa0e3c52106fe0b4c53f40cd802a05940af975b006e03346ff9593289e5d9c4258e9d1e0643ec41b847d22025474115856528c63b5c94394a32eed03360af975b002a059406681ff038e528c1ee41c7802a0594ac9884b106e5474a23812302be5d6c06685590726025c2838615038e146c1e88aaa838f0fb441b94bb087a54742008405038d07fe1f681ff1c0217349b38421071d07fe01b83ed2b26511ca2797671096048c41b94bb087a4e4474f8f0508020a52066c037019a177cb7b83eb03fe37bcbb383391bf907fe01b976728c63a4c19c8ed4819b00dc0668e0119fe5d9c2e686491bde37f40ff8318819b00dc30a9593019a5d9c4258ed9088a17341b644058ab20e4c30a864f0a420f465468aa90b5e16cc2918aad14a21a3449688a2861f0fac19c429588fa4f8a0b2c15f2eb63a020a0c1e91096215487d87db220208ac13f835902ca032498580390076002c0d6916d0282191a0ffc3cf07922d04ac940cdab26213c3d5884b106e213441685070062033400e91dd2a3a0e64022842b2c49057e00a815702be07fc14a803707a2141cb7b8e89148a5d9c995884d109621748e390fb281e048c202830f29161f5c29783ad1d950c3e04d8ebf1d7a3a3c187801122f91016283932b109643ec880822b109a036c233883710ba00dc52296f702ae39dca458e9d092237fa1e8c157052a3bec77f8037292a08c4a458eba852b0a547448e85092e07c401183d10a0e4cac426882d238e217420284890fad0f46283932b109a21745228eb507a23d0224bcded031639ea202cec51b260eb214ac0371df633ec77f8ed321fa062c45d94951d7637ec426884b045620b406d90fb106e085c3eb84672e3a2c542ee852f0aae151c74c843d072a070434341ff802a055c202829507c600dc7c985072dee3e94522932b109a212c42e91c701b643ec41b8467220208ac0ff82f927de3d020ffc507004e3d34793849119aa39042ed83ad0ce607fa248c50707da52ec6a18f5f087a176c0e096ce85f30eb460d96ce852b0be42838fa5148a4cac42590fb220208ac24882951e9912467b7818b1c31122e04e964a85f300dc84090dd21fa062c82782f91cc910161f68015080a0f8c2ac81a90842122c2839443109a2174b678f63148a522c7a0448b806e3e5ca4a823129163d22202c4050a0e1244522932b109a212c42e91c721f64404115848b0a0e3d0c0f5961b247e14bc2ab96d3075a45fc7b2865b2cd9122e283932b109a20b4522818b092e07c424544979c1610940f596132c351246202845103e2564c42590fb220208ac2428f5104460244149448587da5c8c7b144519ee6518c70e440582ae3e5c2028037292a08ac14a845c880b3dac01b90fd031622eca4a8e3519a22134425822b044607ac41680db21f620dcb0d820508ce5c7458a852f0aae498c711843d072a0706053956e82bf0fb400a81c1080a057c78584311df5057e00a815f1e223bf4522948b1d81057e1f680152776025c444815f08630a94a21415f9dfe057c75d4405838200547438727080a3bec7868ed7148a3afca3187d71bfd10160e08015080a55e404b8431148a22246f994631d6910c676d94631c05101600a84311da5070600a81c1080a11447d183ed2786157c9b380f90842500437a85d304dd114690d948b283d10160e0801508a2436c86e8037253e0ef42ad8405209d11467ca921b228a4cfc04e41c188a212140e08fa3002a3e9470c855b148a3d320e0c0150382386c7b881f12b262134416848bac3612262978487884a0e52242c451090a436c86e8e650ab643f48274485802a070486f8e6721fa41440488bb728e2212c1e790fb17190706abc81c088bb43f47a44451802a00fca318f711ede07068a281c101391116a318ed4886f0074ac14431a8c655e46fd43ad8e0a4a5c1d6441987be11c419d44118bb20cca0c5d0fd0b860fb4a448853112a4aec00e800903151016286971487ef512cb8e42d385a63d4c1b18f4087bb0fb46f997231be90f66b76910087af0ce47ae43d1884a5b3a0b9c401064e05ca1e5c40106760c9c20c43c1948e5c721ddc50d178d071e0e3945f2a510eb6382921c87531ae435d83a8875710047e59202874b47ac1189424819b00c400e8bc12a3a01140668398831700dca44884b292a43ec0c5940e87230034a10438f9bea510c426885d02161424a008e050dea19542a8415f82be48ba1b6c649258d0b4e1af92a082e7100468d911505c9057e33f884a8147002c0b940159e66028c00a94a302bd085604b8a9283af0ecc0fb80250ab24f340d2d54d0365028e0d2948b002b3cb40eb82150146069400a838f07220b4c1b643a3ae563d721b6cf2f285200042ef83ed19c6102417d822b109620dc1d685650bb25cacbb8810d06d90e46797942900022deca4380832e6208ac2b2977720410e3e04d828f1e5e0fb42ec973105f638b4b8b8e291c550e3611585652eed0e16091822b263d) (ReplayFast.packedGroup 6 0x1cd4457863f075a15941d884e8888b1734694442b99ca55ca1e8c83729a2159458a843d08020ecc9dd95290c8e1ca439c875d075a116c63f83d10f622bb21fbc0a927763a1a1c2c03721f620dc0448385281d03be282840b109a4cd4599852f01dd0e3e1f68409109620dc91294d10aca43eca07812301520e3c76a93231db90e3e1f68409109620dc27f8b1529a2159401b9495045602a41d9838f1d150f461d993cd25be169c1c8841e875b0f3423c92df22ad0e3e3278a930c7e31743b6818915d10b9e1f6824384220bea101d7311bf907fe0548dec83ab087401081f1036248fc2ab82a303560abc12385dd2522080a0b2c09d010103ae08c93c2815302a4af28164819b4be457580eb05fa005c01d8246815f009c9e19145045216049278aeb048603ac076801706b6013c026863300fa48fc17393a8815301a405780cd028203d445d884b106e02a4a7784c68283024c08a9328819b1174054c0a9019a50740ea80690282045407a858103d2156c01b83f729290336066806907da111400a849d01e903360ea806907da111400a80f511760504426885d238e0eb424283cf2eaa521a054c1d500d20fb41c780a903fe00540668507080e050442590fb106e10ac1e895b507d25a6ca778e1706aa1142215c3ed0a0e101c425883721f65a6ca7784511ee212247b641ff81264ca408a81fe81530e3c0ea80690152033445d884b106e43ec054801507da00dc04494ef0456493c22840a98bbe024c994811501510e3e034848f019a122c0ea809d228a0e3c215448f828204549e1848b03aa3dc4ba78e1a891707540348445091603321d6c5072e460eb429a8f42891716041dc85df006e5254a7f848a888b050401b8115292a08ac14741d580d20754222848f01ea00541f6849d8a0e101c425883721f600dc04494ef04564be49278fa8891f352c0ff444583aa01a424e82230d0603341f682230d0600542838407109620dca51934529e907561f181d527de01a40ea825b01ea050412d801507c622ec426885d238e1114242cf411176212c41b90fb2d3653bc1eb848483ab0f8c034848f002a03342c088bb109a212c42e91c721f620dc222849d27ea0ef407c8d5b2d3653bc2108f5d280a3d947068f630ca6075224ed41f091f0f8c608814089130fa41aa43d98b025dda17fc2ff07b10f0618c95e685e743f47d4416585e600dc2448165290212e487b4165804e02bc1e092cb091200fc179848f02ca3c9a247d4a3078112261e082f3015e0f9c9f78e06880b074495443f784560874b0d923f2bd608121e0c4c105e70bcc1e0801485e75d6405741f588223e72057c0af002a050417940af815e096c0fa41ff815e07d40478029028212220fac0af265a05047a48e1500625254b74822b249e3e5a0b8c4010676176412e40af828202bc7b5414180d205040fa83f7002a03d46ae817107da510c42590fb1c0e520ca5181fe82e305040fa83f707da0054a21884d10ba01a407a85810a0e35740b843f783ea4cb40a041f5815e07d400a8cff1e3907d60a083f70153024ca3883cf0446009c97a95a9047219f4337867b204e158c0f5923f23c20a8c15981f50152169400b958700790fde0a080af00d20fb41fb8f1d26d6005407a9443109643ec41b848f0062520c0ff97670809123e9b58015044e177c6a3855b07d232ec01b976729de1274713854926b50fde0a0954f19fe005213ac5070029096e0479284828305042568f188283050445d884b21f6444c880822b04b6493c795425b909643ec880822b109a0fb41c48274828302bc1f681411e863c647a683e308da15640d484ff299e1084426885d04b6123a0a0c0372dd212b425d40af828202bc00a82f387da3c8c1fb8408828301a405780f5002a0fb4a2195b505e6088c1f69443109620dc87d8507004e160401b976719fe53bc0ff8f251c0e1004048941d28e203e41e7814085e702bc00a8cff098102be17980ae898f528c7cb40af815e117601b845d16e63e5a057c0af09820bce0499471079e00dc17944c19e3243f401b84bba92a12e6a7f8f2a86db52fc13f40af88da02bc1f683891176213442e882d06d912b601b838907da22eca4a84bb109909d6b0c9426815f02bc13a954f1f2909d605782751f2a44347c9845d25ce3e5a13ac0af1f2a4ddc70a40af895a024ca3883cd07924ca407c954f1ec23ca42368275015e3eac7ce851504f512b6ba784b91e523d84b4684ac8977052ca1344b9a786451407c808f1c16381c2368e0d015e43f413a8e171c3a09ac70f44b387722932256c46d020a0a4224ece250ab63f6a248d7311c2d12269ba8f94890f023c9ba447b844207e2222c50705f105c6af0842102e110ae01b94812eb6424a202c5cd0c9a4f4ca9484011f890f461f6806901ea0f4400a43dd8a6a121a1c7c3ed00d203d400a838f07a3510cada8e1a871f443471a90fd2eb639a20edc40103b50c661e28318871b13fc187436da84e0c6627f84252c290c3e382959b2bcd0a5623d82e4851f589c91b41c986fe0b4c53d4165804e059497681c883ff5c74795416582ca0f9c01382232a1e51c40f592f1247e155c2a38b6305460acc15882af007a15fc00b80a90cfa4a44b808269076e16f20b2c02707ce057e04e8a3481eb00540af975b02ca033407a94a303fe55cc0608cff1096)))) (q (q (ReplayFast.packedGroup 6 0xdca4a822b0712035423381c9029a055c7398ce10fae4bd42978557072a0704931427b891e03d2135c1c9015209ac68e8e8684d7072407a80370152520478587270fad072629d80f5890a00640548037052e020c07a92ed005600640a6815708e2072497e8559178610b4200803707da1024a4a884b045643ec41b940f162a5344091843d0aca481c93984d8839309ac0548d03010603d49768019029a055c1f684d51e1e590c42590fb106e5c7458a8e9d087a0a9207ac4c129460fb407a840101061354204884b106e2c54238801904f60534054809b0632176419d9529093e0b4c1bf81c914fa16bc2298a8286331994af9426b803202a401b8297010649ac13542a588e20f7c19292651c4109ae01b8019015209ac14bd7671d0509ae2c080f5010600640a680a909aa0ed4a51809b154903d601b8083003202a4bb382651d05020e00c814d01ea00dc054808329023a22041d4a3006e02a41358019029a03d414b80830aca5254115976707b23be214bd4a30032053407a83ed2886212c41b94d10aca43ec880822b006e02a413597670b020a5cbbb8ebc852f00640a680f507da510c425883721f6440411594d1109a471c42e80370a0e02a41359767052e3c1498b8f5c852f15941ec426b806e006405482972ece3be41358f01054a488214bc01907da10c2143c5cd0c9618f2141c6b70d76525a0c2c1850369094e112864d0b9a02c404a81e90cda19dc68d94510e425632059ca750306308200cc0b3294600620ffc21f26ad02ceb9880b3003200541f68409109643ec41b940f162a048c21e92c107610766976802b178614b4a2a41558cd6095c1ae880e8167006405481ff006e02cc2ef83eb2e62055477c840111765254425822b0bb2486419c883704a505560ff97310166006430a83ed071255cc426884b10ba20b487d88372202503c58a94d1067e110c0de8155084a0c641ca94270a6a12220aad573109620dca688565162a10f487d940f0246440411580a90bbe0fac25d840109b20c9c39d921906724a42059c0a91d0202cc2c081d8816755cc4258837162a43eca0780b322020cfca6881bd04562134416885d09fe07fcb9880190c2a0a0c212839511324e0443f86930fa60554246428381524be476c41d983b20062101c535084a21b20ffc0a9040607fc1438e8101520fb4ab9884b106e4324a5d843d087e39dcab9884b21f644040de885310d621348e3885d09fe5cc400c858101520a5c00c90fb220208ac2b2940f0246136400a932301521ca41418e8a852f1ae430a8cfd1eba579cb26830f0b8a171c44c842726410a1e10180a9050e137c77e4287aae65cc4425801901520a1c2008e870b9a0a5a143c4df1e090a0e3af8e7883ff080c2ac801901520a0c2ef81ff1a2e33a475d8df309fe55cc0f883b322ae4f34b98885310960f241e78ebd10d643ec41b952922025344327822b0aca3d4c53885bb19b60f420ffc283006e080c2ac802b003202a41f69731292a1024115884b21f620dca0794d1024615940ff8cfb19f237ec77c83ad03e20ecc0d993970b7507fe1f68409109620dca688565162a10f487d940f0246214c4358037292a08ac2ac83930032005427f81ff03e20ecc1c785bb0dfa03bc362824d0ec107fe00c8015015207fc26c93230e5238143af8df48507080c05482831bf64eec77e4283815255cc42590fb22020fdc11592f91c0109f61f0835504b1080e00c81d907da1024425883729a2159401b94950456177c00c85d92e5613020ffc0a90405076601b80a90bb22decb989487010609f478241d789de34820c5c46d2c89006605480191d1104d6062844e80332dec00a848f0a760064a44884b106e04d404a8037292a5344115861b050e07ac3eb82172e020a0c1a885a5153104d62569489109620dc87d858101520fb4a4581d7006252ec21e9495281e062c261822b024604d476a41d7a912212c41b90fb01525cc401b9495281e2c546fe822b024610f409ac5130c5e4bd200cc48f0a7600545bd80a9003207ac2c09489109a471c0eb81ff006e52541158287026a3c0476487d70dfe14bcaef4135871252244258837162a43eca0780b3006e525411a9731002a025401f82490152595409a87d10fc210ccb9d81d9149d07fea4480a903fe582c73d41d7891e522c29d40678766075c0334019815207ac77e948b1db255ccabf8425109a00644168d93072914ee05490fd1ced14e604c8b80891f4f7c2474293842e0a4a288c42d26cd142697c8aeb117e4f1a282c6e915d5139600681b2852b174414a44dfa53e00ac2a9821f0ba606c42d9949c893702aca32443b893610ec5198aac89b3100427483db0c8d135641481b7024610f4ba3940e846f083417d412b846e04ac09a44d3821a0bea268c21b2569131e2008bbe89870fb41c4947d1176212c87d88372202503ca5d8617097a130ca24415987ca0562260d731076112ee05497311da907de32882490cea07dc0129693236d12e618d8a66895b02a474340e38e1e1e3206dc5c304220fb401b91eb04625d4c3de87c328c2339495291c701b61fe4205806f2c421b8412a95110e961a4c071449d8e0a43848fc448f81523a12245c441154d122609a889910f61f42242c0a91d11117600d941288a35cc47b641f5ae620f7c0fa43b181523a0a1d6c4010c9e) (ReplayFast.packedGroup 6 0x183213dc3e5043e4be4b7d81f9045618cc04494fb06761ef40e5847308ea4a940d887bb1b42500a133c0ed02a1090e9a493b881db09940d24031830a004401881a507ca17341998e5d25f24894115938c8063004407680311f1200440e39278839b110409a8a8a806300c400885df0c2a16047ac820d0f764ac4bb68fcd0f5e1ecc0e68699106e1eac9c08b4508aa0eba076c1a501da4b7400885cd0c921544389871b0a224bf46998d2f0d0d08de87d937c834b02bc0d2801109be3da20d2c0111e8e069405786490b9a00442a9821f26be36b40e3c20d1eb1069605792e70085065620a9078815f134405740e9824e03a2057c0af030b00447a3415387c217342af936715d6087c30686110dd2192c9a0415180223cd40608f86829f040c79040af80223e140088f89015e010c008814e81db00447b440af815e4f0c11485cd249e4a0c319835b01da09720a7cf59041a043413340af845245149e183e9049202bc0a3c09d022a07e2057c22907d2524c2e6924f25060914057941481eb18cc12e82e481b7226c0d640b9a2d22baa054c0250abe096410f8aeb05fa0612041cf5905a658dc7f14043802239fa016c2bd22da4652008c01107da355c02140198ba65272008c083003200b40088e1d27be522c70c4083a94600660418019005a00441ef85d906661242041c03700223874b748e0a803322ec42692a50152004400c83ed0172020a054c0a9002255cc70a40b99c1a043470a40a9909643ec880822b00224be470d40a3842608447a0408384860bbc037402d9aae00b41f6804388120064907801b00620fb41c4884b109e43ec41b81470f564404a0783a92402010c12581b9015a0cfca6082db0556520c3f740678aa64fb2016c02d16f6019c00c92a71a8a00dc00880832dd20bbc71c40838032007c1f688bb0c4a5664425869921f620dc880940f29a20cfc0de93811132504c05c406780322dec6a2801107da172c0418e38805b383c008c01101b607a400c80a9005a35f405180670bea082c65c8014805b036c0168015012a006407a85e301525cc47b6814f01f212ac13d8139032a3daa0a7c01901ea036c2f181511ea900b600c80f501b6178c0a78f548023036c00c802d0022054c00a8095100a03e47af973102023e6c7938139032b144c06e819482a7041c7af4011806e00b400880db049232d40f4801927be5de4a43843d0456054c00a80950525054e08395c31e365d9c1798d2325da0a947ae402d81b607a40168095006e085c06e836c805b004406d81e9049203d40118019002a054ca5182170fae06b4448852f0ac22d8c15182cb1ebe084c17882a917c21ebc6a690fb005a44040de81b91731054e06d80f500320fb49ef82fb0426528c7b14011803203d406d85e303d2008c0548153034a0254adb930f095600440868f6b2eca452a0d2c153003203d406d85e3071d054e06d801901ea02a498781518426545a0a7ccaf05e1036e0a782371afa036c173801906ba3d220a7c0db01ea177c7a688bb109643ec41b910127be5344b98822b1ea21594bbb8f4a81b708dc0a783b30ab24f340f88d7d05ce03e401180a9038e036cb9881a51f220cac1c8925881b70fb400c80f501b615640f883b3042204340778b311ec63d945b18590829f22ec07a8019046e0b9c0a780db042203e4426884b19ca4a9487d88370456503c0919731162a534421e856502a605447cb8d4f1f3e35441ef851308e2476c271862f095e1b8c21681d882a3503c09185df003217640a8972b2d124d2c69d8f911e4a4ae417f80a703b34c540ec41538032036c2ef810d1ec605462ec83a2829f006407a821105ce03e411b8023007e02a41f6801502ae48bc42688531096213c8e387f921f620dc42c8ce5281e5a6ca6c822f045a054c0a8814f04ae17d497683df0752534416e846508422f0c297854d0bde0e5465942dd8b0e0b746368d3d22050e562388d3b25590b9e1ca82370ab2455c1e78d7d05ce3d24ab98019109a212c95290fb00de46d4880439585ce22ec00c884d10964a9487d806f2202082c1158f4d040a4f7c2ec8f5085cf03d41738018852f0f6c1c24237852e3d0c14b823701ea006406d8019071e3dcc00c88bb109643ec41b8f55281e2c540868123087a3dac9608450871f00540838f54852f03d400c83ed003e172ca0982971e9908de11b80f4865f1bfc19743239fb20e1211bc01906460fb41218f428147156405140f5846e0e3ca4580f4846f006411b8af101eb08dc07a80372dd23d3a1c7c23701ea4f7c7d1429783e20a5a1aec10d1e810c9e29793ec846f08dc96780f5046e55e400c93df064b10547b7423781ea08dcabc90fd1e9908de9ef80f581ea08dc7d494a301e908de9678236863345fca0542f3820e3d8a11bd4a31ee607a414b41f5844a07a401192e9016103d617980f516f607d411b8b7b1a92006211bcb7b1e9e2dec00c83ed046e3d82179cb7b1f510a5e0118c7d003109ee0868f5484d7083457e41c9ab7a07061068f6081eb03d45bd8f7081eb2dec7a7808385e600641f695bd290e08ac1059222803300640e4948b04f5006605480f5038200649ef8496803302a400c814d0382025c0e4808304f609ac700962b1db109ae1f28d1e838302a473d827b015203d41359489109620dc58a843d21f60064b8e884d105a)) (q (ReplayFast.packedGroup 6 0xe41849145011e09cc2e6826f0abe08a42958431076a3184618875718bd10c601184aa86bb3adc1ae903c87b340ec75b95f7205900e601c830929460f6405c8430837b160c0de44318046126421883ae893300c40118f83092e03421ecc0b90062528c184803901363e0c01183d9031a4e2c02c83af113614f21ecc309004600e424b83d8890319bc33680232bda003cad443d98a3213dc1ec4039817200c401c855f0b9a0fdc8968043076a0faa01cc0b900710fb60118ac729d90c7681d8eb7207a40b445e8fe08073157c1da80388087427c775824320e500e6a518031225a00e42af820b0bf6067c2a484b9195a31c403e4039a946026c896855f0a5e00c401c81a10086063427b85411f05010e278854f063a12b40c183ec807300c4297855f2946026c29f8309225a15742a5802308ca13440c08175031a061c168839100c6120401c8e310932153c0218e9b09f215022a7ceeb0afa10f2268d12d00623e0c28c84ac8897107422543f78b9a0f242fc84d68613173418494a32ed20fdc2684549a13e3bac839966b215d0fde2ae854b06124b741dc83e5294600c42ef83130d7e4ab418a873e862702642a3889b19e2004a184c30902a60ee2184c0b907ee0c242e6831304de528c018854787d6150e84f8eeb1cb242d4a848f528a7b13dc2a044b99dca428c855906d223a4192248ce4520da074481642e385c61242237cf591d8e3d74b359054887b427c8548eeb215e10f47b24309877a226c2e6831304de528c018929f07ee11bc8b4952106123d64763906320aa0b2c71e446f87ee4a7c18994a30bbe185423782ed19e21a24338913f18e258ec2bd8a8f0966297c0dc9611152111be1fb889b0bbe004e54b8a67153229ec36e874d002510f6086846e87ef528c2e6831304de0262189d4a307ee45149e1831303020272189c3f70a560fa411494930062528c297855f08fe12e41dc84ad0c6245a4189843c8a574bec28e44ad82ba15046208c3487ef00c4297855f08fe12e41dc853d0bf20fdc25683eb19d60c521f5c3eb152d12b61fb84b90abe0ee4a5185df0a8645a4256814d0a55150e1fb80310a5e157c23f84b901a115066318c610e92317a189c4f718c230541898bcc88ff427c8548e5920e611fc857453f99ea36646db8dbd09ca36fa29ed4a30a77157c296c3b90e7d12e644d919b247e528c2ae8cf11136157c1dc852f0062026454b8a7b097213c2295c51d04e62a32288ccf123360a22225c0c5089513ce772841520d913c67ac8ec720c63d7482a84e5803e565a26ec64909b3087c74844d187ca0bda256c09914de29ec54b88271529125e44d83ae84e709cc24b84ad2d764052261c0ed1ff6049c7e244a588f21292260c89b226e06ba25dc01d003e37b225ac1d11f110dde94a837715621d6c55e44ad89fa13c480944ab9136466c0d6449f952e2a343ac8a7a892f143cadc84f920311246938845903f643bc0df8646891f13cc27d95f489132ad455c8749156d121627b8c5c88f745cc1d7443d9eb23d047b2850b087a2f32139c2731f1d119e05382990e62038a232c02303590d6e1ad8f8e801b00340d642d5a4e20ba416a4317862e29a2229c36d15010f4693f8f5886db2ad43a88ab886070db47b240f181e203cc16884e485df0f4417740b3816630f41818c0c88a3007c71b444f83da42441d7443d986209345f5443185a22baa217c0232715109e10f860a87ef528c04c43ed96765ad459a41bd837a4e02068ca8701a22a1454143eb952a1d2454c43d999463104650874d187d038e07193710f190f461e8830b16ed0f46531831714d90ec6ace954509ba5282184ca6514d60c2418d8a62875f087c0da404380863d6216ac45903f643bc16a40439fa2010c7764195832a3bc21d6c09705110e8e39a85150f250e560c18c5c871f327c64d875118790db6b3a8e8a86b70d6c5b88f7486b73c2476e8f0108fe3812139d0d904e50d067a986c7209d0cde1b0920c830b0614585432b805e5d9a17fc50b1ea50bf61ab949085df295452b830314b10b9e3d987ab26d10b76097810701050b2e00d957e858f0d64b3742c19de21b1c77b42ab885e498213dd36f2a5d099e6de8cff1ab1090e00f83f32cf23454ac541d7841a59da0d2d16d0c7d0616426885d03ad051618d8c7482531004120852b232903a696680a5002d02061f4822101d2045404040e987d211ea018d4a3006102be72d84692621020e27e95d880e70fe401b80e8806300442e6803127864b9c1f48229004e03e4057950f02360cccb878f5900e63ed47e98f171fae13f42bc4073806201cc9e192e7015e046c01382292e1e0dfc00880830b9a0fa4199950f02520612039c027228a37a4039804d066d04a67ac86c3058e0ad4160866d0cee1afc6b78dd1028a0a8c948812916c22d541858b6a830b00c497380af004e08a4a8783e90b9a49340fc95a90c6619f4337867b0681041610f96b70c15010e0828e96806300c402140ed825e462a018c031034a061413380ed04f611dc08b942f275e113cabc85cd07ca11dc17280110596071c008824305550b2e1f2855f05490aae1f283b520ee41e483f84410d8e2f2c62a8c570bfe557c25a4243803e090a13dc1850022071c01881a5030a00dc1fc8023002209ea154c1011e4109ee12c827a854b173410f92f90c66) (q (ReplayFast.packedGroup 6 0x320c831405580aa02942e6815d0612029402a85df1a8e00e4013819280ab177c6a380390162029402a802b0166113c96e40b380aa4a7c9b385df0062351c01c80b10f8e02cc10585ff26821b8cb6b843d00b2114a059c05501621734a4e929f26ce5b5c02c953b0a3213dc21d4055814a031c1f293590bbe00c46a38039016207b410585ff0a9211bc296805509d606fa02ac20b0a92066c3e3805501360ddc8b4831080ab082c2a4819b00aa05ac1a240558a921f1c1c7805522d202ca0f6c0a5018e0f942e683090c1906fe1ec816b86c22a0402c8c32818f031c2ef80311a8e00e405880a502d606f6011819395d6313c1d7416b8f8e072c1dc92710132524454a8a7b15321d4484f90731742396202ac38f15560bf402a8192818f02c40f483b90c9a146424240b1814a05ac052961b014a177c0188d470072031c2ff80b1085e05c61dc8099149a0c4c53d40c78b9a02940ae81710162031a0b8c0a502d700ac9c5415d87d2445a063c42f0a5902c605285df1a8e00e42e6864d27a608949ac828126be06bcae8800b07d2090468d889b292202c431e83ad0046126a052c5df1a8e00e42e6854b0aba17dc3018173014902c60188281016208fc1dc80c6814b177c0188d47007217dc08f855f0a5e528c0b581710f8e05740df91452786013402c8055060e029422584a915c505760b881130bbe00c46a3803902d617dca51855f0a5e4ddc0de8713034a03a45759169069a18fa09ec15d027a0e3a0d2cd991b02363c0d28cf481d303a4a0141bf8172026c22990731eca3d4c0d28eea82e3157c1da8170837b15740d5c5050e4105c62ef80311a8e00e4302811f0bee528c06d816b0aba05c485a904120ca0d8461941a5841a1e6a0b8c1ab00f905ae2ef8d47007217dca5186050b9a05ac93884590226524431f81bf03f600f415a8aeb060e1ba414c95a882d7157c1dc85df1a8e00e42fb94a302d60274549416b8bbe00c46a380390c0a047ca5180db0abe17dc29780b907721cfc8a293c325f6046c0ae847f072a04f63a98c32814b14741398c5c8087426472990ab20da10dc80540398b9a00e420080a50b9a010c17b8043027a05ac01c404387c20ed40218171034a0dfc0b8813d0072010c01184270c0222fc133803107d20f941f081bd03da080412183eb0d7e1cec87c957a8487427c7759073198242a2100c175031a464c10041bd8046002c50a881882e30f8409e804300720fdc30386bf0e761ce4a0180e908ca03a40118367076a0fb209ec5cd02e204f417b41a58c9a08943054171827a0fa41de8043227600e420080310bbe18540b8873f01322a5454785470d1a18c43148a5f037a2a420b8d29f0c9a13cc0b894e8827b528c01c854b0abe15741dc81a5027a1cfa0b8c5cd05aa089412f81df273a182a021c0390802173402180a58c961cd426b84268087173405282f7048602940b880430c0207b42e6802325f20ebc12284810545099e011849684870294217804282e3109c052c55f076a010c01c80a50bf205ae0b58355080200c42e6914504ca0b9404784a51b6e099c6b4416b8abe00e420080310b9a0b9412184a4814b15742a58043007210042e68d1b09ae00b439c9403027a03a4052413d8b9a0fa40b940a5814a00e420085cd005a346c021813d0136087c030413d8abe00c41128281047e44b4063c07d09e5029601c84010b9a346c26b8739280600b4021816b03da0784af6813d259a43e422380a5018d05ae0188043007210042e68d1b094a05ac30382e482d710042e68d1b09ae1ce4a0184a5005a1194030889b02d60ac403e8f7c82d7008c96694ed069206240b7841d09c1010e02183b925ba054a021c5cd008605c432681a504de0264547816b043e296a0b5c03904ca2a5c53d864d253e100401885cd0bbe0a34009816b0c62053452f824d06390a3644d82e3152a18c43ab8a5f049a3d4a0b5ca9714f60c7c5338013059a18c452f833502d506963268039080217342fc81a5228a4f0c172809d030605a4b2784a4834b17e42ae854b0c9a00e401885df051905c62e6817104de0af20b8c043033e0692021d29f0072100401885cd02e209bc15e864d013212cc53d8a970626180402182e5093e1d342678a9886272a3c0d78a5b1136094454a858920810af630582250e7d0a36189828d062905c601c82bd0bf20d542fd8170857b15742a580390b9a06943038172834b524c1f494a30e7d064615e834b068e069201cc21f0072192c2e6860b0322563468d802d093212ac1fb8731280603a42ae917f08c912ae01c864b0c1606442e6958d1a3600b41fb873128061264074949d095a0ed425544ad8072192c30581910b9a563468d802d07ee1cc4a01849901d20fa4297949d2e1e00c4256846516c61e541da802300c201f40c482b129d912b684c8ee5214642ac272906c81d3008c0f680e92bd912ae24c94a30072192c2e6958d1a36182c0c8802d07d2026c030c02300c22b7c96644998072528c32585cd293a0ee40c883e90e7d08561dc82148073087c01c4345a07613e481f40f186fe03c4b348345159d10c60808f1e807300e41f2949306130f942e68aeb25f20914319938905c9090e67a8d99048636da01cc309294600c42e68039228a09bc047852f0abe12641bf8430893309cc84f9073215e4044bb991d68863) (ReplayFast.packedGroup 6 0x341448285034254d4009400d8c16157ca0583b9001a00c429380552d1e098497c405589e600440ca400d8c1615742af852f2b8e226c8cd8055001a144202ac0310c16157436982af05620152006c00d28160ee409b8191030605dc8d98b3683233174619875918e906161f48229272904fe6d78dd919b904de181835a820b14ec3054055848e4be201ccaab156a1d3c55c403180724b9ca5180310bbe351c97e86490aa6173402a8aeb020a04fc10f92f92af24d543748d1b279e02640c287690e2a1dec1438687032207bc87785a106f204dca17917f02fa06d4a738417145d064610f917f035d06161689733035d03fe107832e80e703fc03941058ba604120b9c21f03f105c61f281f880fb160403e40858b0202120b5c20f0659029633e80a482a744b4260414787b61bc209fc3c9054904f61d981f682530f6c12e40e984be0dba071c69d0e19031e2a585ce817b185462940b9804628fa052c67716b9028601c939e80f3009c813404dae12176a018c03909be00e4abc80308087060c0bf8064806300e432485cd0086100468d92fd0aa6177c6a38031088a1cd41db804d0b7e1e3407181ef08f2087cb5b80bd027e111c274403180721924021840125ce528c04c80310aa6028403c80b9009a029497c40b98c92199c2cf8452814300e42a980a1009a596c97c40a180724b9ca51809900621924026845300f3427c77590731cb215f490440438072154c02183e503fd010e02a8043009a00e497394a3013201e42ef8d47007207bc97c86490b9a154c10f935f1a3602f4b5b80a1014b18e41db85b6814300e4324855326be4f3c33387930b42146c219942f02fe28ba03cc04d0072154c32483b70b7d010e018803925ce528c02680990c92010a02ac4dd0071013610f80390aa61924748935726be0f9438586670b3e2a6c0d74043808602e42294043a13e42a477590730596396201cc04d0086177c6a380390e32054a026c0430c96177c6a3803929460ed402685cd02ba028439f404d80620ed402185df1a8e00e402681dd29461c3c38c864b0dea1734302811f03b6064402a80790252426483690a3215610940c240a1814210ba03cc52f0bbe351c17480e906f24ddc0d240558c06181409e80a4809b177c6a380390086192c026807900aa028601185cd043e4be4b5b935f048a003c68d95ec80f30134217805580861734325804d02ba528c29c404da946177c0188d470072010c38c864b0dea1734302860303b601548a293c301f201e405080c7027a4ddc02683070a96192c233811c827b4f0c0a391448143454c03cc0430c96177c6a38039023e18142af807901420ed409440c79b6e36fc10c8dbc8143015401885df1a8e00e4021864b0e3217340ed93c301f21bd484c90ab0432428a02ac055022606842e680430c96076c2ef80311a8e00e4302855f0a5e528c38787190a7e13c48a980a501d21cdc3c9863f069a0bbc0508183013502962af809902d501562af83b50062177c6a380390dea010c38c855f0b9a192c0ed852f09e2015408f8605025201e62ef8d470072047c3028b630359015684c90ab20da3b948518469003e13bc0868e368087177c0188d47007201540ee807907d245149e18181237216c49e9855b26b209dc1dc852f032202941be8043056201f203cc0790abe00ac2ef8d47007201548c683ae80f301e41328079061201e41f280c70b9a4de2063c5df1a8e00e402a8605023e17dc0c880c706f60b8417481ac818f177c0188d47007201e4389805514ee17dc08f860503ba031c0b881f5027905c61dc84f3025301f4059c2b1275101e602a85df1a8e00e403c8401016605c401180a502e6078409497332326231423d4173814a10ba0b8c031016601e42ef8d47007201540ee83b901322a540b880a58b9a152c2ae85f7014902ce03c840100aa17343268225185605cc01181e904a602ca0b9c64d00f2177c0188d47007201540ee83b909e605cca748277152505ce2e6854b0aba0296301817280f3177c0188d4700720154052819b004601e40c9412985d206f4b998acf069604a431f41bd8b9a4d7c615837a80f3177c6a3803900aa02942fb8191248e177c0188d47007217dc02a8191014a14bc29f860503360ed4030807907d9066e0ee83b901322a540b58171951e05c489f84b282e312442c490991ca63b9416590a282d70ee42fb8a92814b01542e6864d044a02940f48253027a4d7c0d78c2b223d04f60f48023044a193402a81910167447c0d640a5844a193402a85df0062351c01c85cd077213cc052935f016630ac12f91f2814b193402a85df1a8e00e40c89491014a031e089825f0c7d029632685df1a8e00e402a811f044a08541b993a880ab015406383e90802177c6a38039052a099401380a508f5031e063827d00a9031e02a82650bbe351c01c80a5037a031a094d1a30ce219ec39040c7818e015405285df0062351c01c85cd0772026453d85430a5a17fc2fe817102521f1c54a41298eb61d44546834f1531031e052822525a200c47c180a50c9a08941dc803109e602cc2ef8d4700721f1c1e991a30ce21a0421c80550802173468d81df025253cc9e780c71526025c0c18b37285e0a7c0cc8c4c818f0f4c0f38401027a18e41428097027613848aa8c4b2e7231ca059c1af113653a2058cf5d1eb2))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac1f181e1034207b4a1e8f7707c615640d4842103da07e47ac9557107221740f78f8483f33d641f18e4d03ee50f472d41f788d213b4382848d1c86216a0f6c55903da07d616c807883db384c28d81ec83df11a42768705091907b67c280d91e6a033c2768b0083d707840d08e131cfe3ddcaaa92fe83cf083c7ac41e1876615640f885bf16c62cc20efc51719190776912909483b70fcc2e541bfa3f204341e182fa837b007c1089676837708445a841b5805e2dca0d7d57f00022dca0d5d57f034b0004b7441a19f0e00447bd4195909643ec88880012afd064e11896648317007ca0940338422170c11883ff110a2cf488881f323d65024a88861f03764dcc019834326b90606108967082cb062c9fe84928097012c19d4163803e0844afe905881e71c9457c8561074d02ee656818d0911020e0418f8701e602ec3a3819302b3143c0ca40db81063e1c05d80db03261d1c1bf82d301362a0206dc1930176020c0188eab20463f9c7fd8f2f2cc502ee0418f870176036c1f2808301e605640aec11927e905662ad8f5d06c609e4287922110aa1f6c0b18159024e38920acd44d1e4903ce04181931e7102ee0418f87010603cc7ae928f010603cc7b680bb1d0503ce06d8083032600c475590231ff6007c1f881588177007c05d40db8106064c3a382730a3a03cc2ad815d044e0fa43a38f5d06c630f406d8c9d0e023e4206dcbdd231a036c3749185273105760c980830062408c80a90191ff638b409fc3f12ac503ce0418f8701063a0c04180f31eda007cb5e80ba81e7064c04180311d56408c80a90192b463fea052c11907ca22e40b24083814a064c0798083027e1d1c169872b09fa00c428f8180810700c405280f30106064c7ac8f8d0e560d8c3a3821b07ca00c4375812f02b9020e07984fd03261d1c28e815701e602947ac836303261d1c28e84fd006206841f482270dd6020c860872b188604bc13d8b8881071d1c0188f5906c613f40d2810b0ab600c40418e60834306ac07980a51eb206bc0d08eec835f06bc1fd872b09fa11a4085924910b6215c09784cc835f13f401890c11dea11a4085870108a106ae07980a51eb2064c3a3851d006241d40d5810b035e156c7238083825e55ac3e08082835f41d40858ed1249221943ed82dc835713f43a3902f20fa0d940d2c72b030103ce0c98f35014b0294079824909f2064c3a381958a3e055a079c0f30e56064c05284f90e8e00c428f874704622fc2079c19300623cfa052c1930e8e00c405280f300623d42079c72b0a3e0652052c0a507ca13e40c98747006203cc11386eb28f2156c1f784f91e7e102c42590fb2ad63872079c0a501e6064c0d2419589f21d1c0ca41a584361d1c27c80311d121cac1f281ae82bb2e5413d8c48814b03cc0c9874700621474052415786fe0b4c61e40a589f21d1c05281570e5606520abcf5109f2280c0ab84f902ba156c0d28e1c82bb0fbc27c840b109a21740d541579d6240742ad8e2f003a569455f85c10a5e0572052c4f902ae1d1c7b9872b193e1d0c39e953506ae19bc5c280a5098506ae77f84db1d9906961f78407109643ecab540f381e6064c0d281ab0e560f941f784f90e8e00c4205884d254a1eec10581af8dd65b120d5c3ef09f2064c00a840b10aa1f6c16e8f54834b00c47b983ef09f2007c024820b064e562a0d0c2dd020e45da079c4f903261d1c018851d03421cac64f874326ca1cf427c872b193e0d5c5c286ed00d203b409080f28343064c01881a100623cfc45e8f9683430fbc8009085161604bc0848cd68337309c7ee41958302327c1ac918f295e515a0c2c20d030905de0bb92b883271d1c0c8c5df1a8e00320c2d1270f75060664f915f187905ceabf8efe82e3321c907413f80623e3208fc01f2b4d003600683e9278604540b940e995d6087c97c834d286a02ce059824681b730841858c0c810b2d0c610830d1819019e1c780670eb61d4c6554067871e31243a78c44801b019c018800d15d6087c97c86e9069a50d412382c3058a0ac404293ed02e2047c14c8368810b2bac374821f230a42440d74067810a036c112806681b702140f5800d044a59cc0d54085844a06049f6800d0302061407483e5044a00c4297811f25f208e411d947b02e6036c08b942f010a0dcc1648daf1a12378c6f5801f28b1021608b947b285e08ec297940b1a6e02140e5813f29e502161df8084830b4b3c96e40e9801a06041128031231e4be49f6811f01b606141b980e927510616112940b077e061206dc7c701b506166198c730ea231da0c0c225001a06047b28aeb25f21ba48b99185035e5ccc1308a5d062e2a020c0c225006200348c78aeb25f21ba40c080e922e646140d7418195d61ba497c91730e42461434f92e104c2114a006c4d9001905165298a81049e2982006c00d07ca00e202ac3e507b611d423994030c1100e62e9821f0c1d00360068039228a06049e14039801a00e463880310f324be201cc031001a457c112860b0abe15742938cf100aa00c4112860b0a4e157c2978039028a427c8698ab32199051600890a91dd641cc27290ae8073146401c405584ee02541dc968f00a900360c2800c826f30cc0a28c06801b087c0064105a5f2004e1cf9434801b003408280310c16157457592f9069a0a82006c60b0abe00c42ef940b0772) (ReplayFast.packedGroup 6 0x7b604d95f283d707ac7d88f59147a2a04aeb835f1d4d07ae51e8a492bae04bc75340ed823203b40a1923303dd07867c780072eb2068400381e1013239fc1fe85170422007c03687af254a43ec0f58af325ae045c79041eb803e084403687af106e489472641e1800e06840a5801f042201b43d7883703bf48947bb414ba57e39fa003c02d000e052c7b841a7ae264c920a5c0071f2a069c0d0814b000e5dd479e40c38186103a0d3c1a10296001c0d381df070e2c2c426884b29aa43ec2e0957f00025d5436641df83422c2c426882d2afe4c6c00f8e00834f06840a581a7011e11a4212829101f201ea0d3c1a10296001c1f795711d0d0546212934f2449052e7c58007805a06840a581a702a2001c0ef8ff92aa6212c87d83ef2dfa04bc84294ff0115077e10e81df1c9200bc0da96e92109077e0478a5d041e415a003c151034e00b40d0800700220fbc0f040078342069c0a8802d0296077c585884b043a43ec27781eb000e23c45018975031a271412686cc83d70874585884b21f611a4b3f85c1040a08ac366802f1c1d077e04788f103bd078600a972320a905460d381a1029605440f0801107de401caa9812f109643ecb7e808b29fe429a0f0c151034e06840a581e107de38540f2c01d25aa58743e541e1811e087452e820f1eb5077ead2821d00f6297407c85e5043107768a7976682a305440d341c58e462ada0d3c02d034e3da20e1c21d00f60afc5f141a79f0a3ddc0d381a0830300dc1fa8180834f00dc1fa8f590e0a0606912805b10be07920a5c181005a052c0cfc0111ecd052e0c081a102960044b0b8ee0830306840b081811dbe00dc1fe8eed033e20ac42d842500b617840f2419f9c863b7a0c0c21102c206843dd87af106e07740c08161805a3da20a8d6170341052e1f7801f285902c60a893b6807b22dc85e402d807a00b402bc0111efd00f601681a1007a015c05892bf002a554c42a87db109643ec00884fb07c60fbc09796fd011648dc11580f9249e497483340b180ae0684016803d00520f8c12d80150a36490caa9801110aa1f6c91b821d01f22f7409a820f191a02c40978160815719b433c403d80ae00b40d0803d015615640fa40aba82e14bc05580152aa6004442987f9033e38f4107928b0296477a0cfd55310a61fe40088f7d080a3d5a0bdc0111ead05be0088f78807b00b40d08057283e0fbc008803d0416083c89a84e720c603e40c184ef08d2086450194de82b703b40a18a4882a307cc26294088263593460d830e80af00b409b802d00ae06841f7801509f65dcc9df4057834200b4098813703c20fbc27a840b109a0844952806f02a20f7c00880251f06145c7ab813515563174646843100ae51ac580839d08b6035c64d415187de13d4205884d254a00447bc950d1ead04c601681a1002204c473e4137802239f2098c01107de117470840e38a2e13d40714113841e39e2071c0991555031637a82c6805b00b47c540ab87c650f2016c1510156079c01681a1007b0f8c015821d246e02bc89a8bdd022a05a45ad84bd097e2f645f291e7018a3f640e1803d002d02be1f1821d246e060c89a40ab83d600b4057802b034202ac7ac820f077a5b6425a8bac815f00b40d08f59041e038c6fc8e5b0e0a043403787b5223602ba071ce7f03d63e24064c1d100360b9c97f40ab9c9a0ef4220813518a9018e08680e2805b054412d8f77034207ac0a8802d02260324055806281af54ac8a88b3081572c940f68f8880c7068408980631eee11040b78bd880c7068410580631dbe425406b84691eb20434098406383d606840a8802d0226018c2108f59015607dc77640ab8842082c0f690bd08d213b40868d9080c7018c0558f7682633b7c071d40d02b502ae01f814d088202ac57d8c812a56117c6058c8d0a321e1c3bc80e318760c6c64b40c9873a1584098839d1eee110409b80c92bd104de22080ab15f63204896845f03bd04c6098813702df084473f413797b22f4c22a8ad100ae2972098c063034e14bc09b912d0dae0dd409840e395f632046058c3b054e038a098cf590262110457d8c81181630ec22f831b191a1de464b41379eb202ac098cedf212a035c234964d10c6056a089c0250269018e02b806281bf4264055c44115f632542308c8080c7122c7bb402d83d606840cf802d279a54ec598952b03fd00b60d081eb02a2067c012856100c65b1c1c1802d015615841c1854d004a10b410086c1022645b40bd8187031205bc15c81c50d0e4ab407d80df02621c4437496691fad02ae21a8f8908365a3c055807c805b15842a6802507420f241e783831f125a3c293916d167e126c01684d7038a08248b286ef014e4a42031c5610a9a14bc0128063072207ec01d813504021af4a95912d0dae0bb40d682ad055e04dc10a81f9047d085621692ad0a2e1a1c38892630f2252a4398840283f3082c7ac83d100de1edc446964d217a07b484a4137804a04d42a6856107420f241e683cf083e3d6434381f9048e08243748136833f0094a528215033e04d411f8211179d08fe9f98ede83ff53a40ff4215a79a54ec46881ff07a65d448d14201ad1e07fe9f9909883f72cfc8d191fc83f31cc426b41efaa1e03b40a18b5a82a305447bb41ed804a110462a8aa7073a01646488bb30b123254a9581b2822745b40898af483d7)) (q (ReplayFast.packedGroup 6 0x1d1c7ac87232631045e91290c681e33e2c0788e7e817f045c09c95dd2e4a11dc28981f5017e1ba497184e081e300e47ac86ff041e0d8407882a900de1edc44687f9103e17bc12b83310a5e072c14d8b3081e33d6401c86ff06c206647b480391eb21bfc10783610e8e058c29780f10e8a045c23b942f1eb21d1c22681c90272144ca6495dd09c61bbc97141c9841e05d63dd87af106e077c7c340f1822e11dc5f18ab7188e05d4078419980721d1c39183d100be2ada0c1d21905ea03fa076cf871cfe03b4790415b969a060c64e405f983a2d3201cc03904b6017a09dd74b156d017e02f8039257e023c21980111ece00440cc8a9e8073017c09d803902b600446e380a882b73a2c0089073003e0fcc2be87b88073017c089805f027600440ad8038837f00447c041a5834a189201cc05f026e017c09d8039006200441f994eb037e08c40e1cce5041a3d5a0dfc01120e2007ca5c8ee3214d04ee09d811300bd04ee02f813b00ad06f60eb8f608277017c09b805f027600e40888011037a06fa019cdbb006506fe1088f7907be06fc040c0811f0106fe200804a837b00440628f568277017c09d8e871ee20fcc0e4413b80be04dc02f8011037a3d9a062c20f037d02061188ce2806700cc853405f9e8e031404780811f1e031412d8039018a4afc7c281f9257e10cc7ac8515011e00840f7927d03f6070c83d8da11b3a3f0c834820f0e0a0fe401b846d071251cc09d907d0b82100439a92450c7a528412290f900bd070e28a81ef24fa3d640ff86f51eee14540f7808f1f163c84107846d07f205942e081c283ff3d647c58705191507ee04783b5151107be08a972f08fa04e40f79214818b3d1c73f80c5023e07020fcc4251ed107067ac820d00620702062c0c51e8d05961c38425078d04ee382838908da509c405883910b60592062c0c51cfd017e02f859d0b422dbc1d140c59f1e3e2c01c813b04223d640628f8d0b8608c41ff81eb0112000482c91fb0f6e0c84b8540c58422145403787b7111a1fe444a8f8d046253740f980c504a907d623881392e4a343c0f7c0bf198507763d790fb0f6e22543fc909d1b6236d401941b79eb20434108806f03ba427401b83f9029f043403787b522361ebc41b91f9093a0f149fe806282773e2c0a78039036e04ec0f741b79eb24c4c154413b84224c4c39a8515075610040f68db3212a20a40db88a502761764a509281076107be7ac8211262614540fa81ef055207de108840103da106484a41ef84224c4c83481ef1f8507d63dd87af116e131c84c41ef820207b20a7c0392626053c84d8fd50206071c0f6414f9eee0844989814f03db1cd428a83f9029201bc09187af052e229a0f5c231041a1ef43e191c70ff25374190825483cf077403741e1a392588a0eec7af21f61edc446962323d6426a0e0cf8d1eee0ca47b4419ba0fe427c1828ef68073001c01c8191811e02020abc0111dd100e601c800702ae0586008815b9a5602a20abcf47000e00e408fd3bb006201560ad8f8c807300e473b80391cf600e408f8007006245d42ef8d4702ae05841f285170e32211c0c88f072dd2000431280552311064638c83e50a2e343c27a8407109643ec74493bd1ce5058601c811f000e00c48ba81911e0e058477c4191800e00e408f803122ea3a2474084f529720004b8a4161834a52e208fc0391cfd04460088f828073001c0b0811f00723d4c7a1803102220fbc0e0403982c2001c08f83e50322066c01c908a8337177c6a38b11109a4a94006819b01f201bc1068f548337177c6a385170e324ebc42380548323001c018819b0322044628b8d5f0221070628b81108337001c1f784f52cd6101c105884d072e1c642be411f82c2001c018819b023e414c81995a32099066e0b080070062066c7b6801f03820fc4a5c8f90838355fc86b419b82c2066c588884d254a3daca868f548337007c0b083ef000e00c4b3594b91f2e082ca2c852f0a1105860038f8f1e8e05841f280398e3200e20b0c0310046058483a85d3043e4f249c5852f038e1e6a0b0cf69038e59c20adcf8922263dda0abcd0700190416082938a829348f4037411f9e86047c7a44007800e050e7a3811380223d1207dc3ef03b9038e3fc889521f600ca016c2f11ea9001e0168007033e038a076cd010f5e4d2a071c161000f044c00380ed01f6068470d802f2ece3cf2003c0072eb2068400380ed01f6044c00880e32171044e0d0800701da03ec089814309ea3d841f383ef081621543ed8f3d025e506492e414387de3cf4743826b1ec1044e95f84f51d0e007c024c1c10091030e27d80c281f703ec003811307ce0684a1e809d2bca056a07dc113000e4afc07681a101f6147c0a484fb02ad03ee0d0800701da044c95f803f07de052427d812f2aa6030cbb3884b000243ec0ce893d0456066c0f895e502862e145a980fb0f0e1dd43c08b91172a2df45c9419baaa6212c1f395e5246e493c07c819a82e3493c8594149a57e0f9c1f784f50816212caf28f172832309a089c0ed034205241088112829359ac09b414584da3a12076cf8b03c203b404e8007028a0f9c572414583ce06840f080ed1e6a04bc70981711cfd03b60d0802d000e07840a2802107ce079c0769236828b026c0ad809b03d6008c0f681f11e6a04bc524800f26de2ca40a483530289) (q (ReplayFast.packedGroup 6 0x6402c800500be49fc84a8031217e01bc0fb87af1c8642ea02fc0311eb202dc00c8059021a01bc3d7883700be47e41e2806309da3e1c0f68f7680bf00c484d81ed022d00e60088eeb01be3b9a002c0b3000a023c02f808d0031001602f9579000a00e473b80790022410a03cc01f014659da02fc00500be02a475a808f00424dd4002805f015201e475a405f80be4ddc00280a91ced017e054800500be4afc73b405f8072001400c865f0152017c75f8ec11d760fcc1018408815302a4059c0051e8502a601c8011000a3d04011801f015259e41099042815300c42e9821f279240140d840399e8e0016002819f1ed200160028039257e04dc01c8005029500f61f78d5e800b00140118019016602a4abc803c816f08341088f60816700c4002803d803e0fcca0981bc800b00e40029579007a08447c5403d816600e400295790f7600f41948f8c8167071c3dd87b70ff2006401c80050c9e4afc7ac80b30456221c0cd40b380720014abc92410f761ebc2ec8209016e426c05d90c70a2602cc19140bb919e1eea05bc5d904120bd47ac8039000a55e400c92410f761edc40f87af0c9e05d428980b31fb20e147e4909f020203fa059c0190c9e02fa002c0230032016400280a981d2197a042c39f016500160e380310f761ebc87d80050456440484c9569213500163dd87af0f9217640188517041249047ac82f5010a02a498988290e6a048c1c28b031f92001407240a98f761ebc41b88b7022e426a042c83721f64264a0781231052489486240798032017c32f403980f2067c01c407980f2023c0109375007202140b7408d83e2586c91f85a52a06561a042d24100720044204884d10ba471c4168f7f07823d5a03cc03900f2067a03dd0a520b200ce3d790fb0f6e22543fc8db90066429203cc03902de01e409b803880db0844024806c80f3330401c4067a4763d841088ec6807300e4047802126ea3e147c580670072023c7ac81f1041e1c1437384332c364f8410e855715fe2f52033c0190cbe00e402fc08f0bb24f84926807b069a0454948866f0cf6158c03c40598cca00c433140498f6e038c3d740399ed239fc01c8049042255e47c54049ace23e1201ec1dd213500e673f81c70dce00e401180190cbe0e6c2978104807300c47c5821100623f34212803d217d006600c81131e8e0066024805f006200e402c80110322142c0df801919ea02a200cc231081e3394105801880bf012408f8059809200c401c805f00b24afc0338137046200447ab8361030a3d9a033c011257e3ba48339071041a59e202fc049006200e402c80110322017c7708ee91d9e0654a3a405f802206fc7bc82310022070ca3a405980b239fc0e0804880b30644024c05f1e9e017c024802500721d1c0338085257e35f49fb808d0e8e004477390b10a161b1c90b974902d6326c6728059031a2ee41278c44810b00e4033805f027600e4033805f00921d1c09c8084811b2ad400886c721610216285874700223b9c85290b107e61b1c0b582fb021a3d82033cf8b00bf012412d806700be044a033cf4700bf019c01c80850dfe1bd4024805f004a1d1c6be93f700221d1c9208ec7011a142c20482111936339428980bb045608c48b4921920cd021604280670072012402f80250e8e35f49fb92ed156e1d1c38f86e50dd21b8c10482070456082c1b68fb6810b019c01c804900be00943a38d7d27ee4bb492080b70e3e1ba40a2850b1afa00943a393f7016e0044205884d238e02120a2c0111d8e3b941b08144810b0f7c3a382110bde14bc58c84a11eae0d8404240b7802232a404683610a16056a046c6c720c9019e03380390092017c3a38d7d004a4fdc05b8ab480cf00e473680390092017c01287471afa4fdc03392ed0e8e3d641b0815b0e8a1c7c37480850a260624250808c810b30f48c691b90109056e0b18c9c80cf00e4024805f004a1d1c6be93f700cd02de3638f8880cf3d641b084eb25da0f7c3a3815b0e3e11d437286e90dc6019c0c391b9016e12bc15992f3235e0e74571415b9952311c23181871611017e024802500721d1c02f813902b603c40cc86fd06822ad20ccc0390e8e07140adc05f00720664008815b0dfa40f20adc1990022017c01c874705fe00e43a3872306ba056a0cccf4700bf00e402f81990dfe1bf4008906282730ecc09c419980721d1c3918ab70072017c00887470e46142c64e818d188e0d847ab40f1a72e44dc89681b280bf03c402f8038827307c42ac85bf272e2cc202fc7470e463d6437f836107a2017a078c1390071037e0088ee107e603ba046c449011a1b1c5838c8908aa3252046c0df2189012604680f10072012495f813b811e1d1c3918f610022497c55b408d809200e407892bf011e00443a3872302762adc37f90628093012408980f0809302340248f7082d7082c0a98c73193605ac55a4049811a03c47438039003e142c024416b80b206345dc825118890236078808d033d051628586c710a2485a046c0f1028a023410780a31cf1023601c808d00223b1c01c808d0b0200fc37f836100220fcc7db850b2d321034115822d066e3ba44269219238e206c17a85ef059e05aa0a2c0f10072051410780a31d96485cba685350d8e214c12593a4828b023473c83f30dfe05120b1c18d188d03c67a38f8b01e2023c01c92bf0273) (ReplayFast.packedGroup 6 0xcc02380c501b6025c00e803101960e4c7a980830c4a108496a852f07ca046c89c80df0bfe220c8f796b702ee51aa06fc11b01c5036e0668033008e00f401880c50196037c04bc0c50066011c00e809701b6305a06fc719003a046c28b80de81c70884ae240db89ea3d2a066c03300620314065803d008e0e4c06680e701ca3d4c06d86630b02038a073cebd06563a82072c719003a10246529676819b00c40658393019a3d4c06d86630b0239dc071c409109e1eac42590fb003a0a2cb3b8d192981037e36784b0819b00c4065801d0d9e1c6428b84b101f200c4065801d1cee3d2c27a95a0818b03140238033007a033404e83f3012e036400a80df06fe0b4c51640df9b9e1084aac91dc819b11c408d94a7275e10841f98f5323ba20bcb4e40c5818a00f4019804700223adc00a8ee32d1648847a940c5806200cc7a8803d0a2611c41f280110066011c75b8ee31f723d4c42695be807b031401e40cb87e20fbc82940b3ab5652e201ecf490067011c019803d25a64bdc00a40a987ce046c8ed94a7080204941b5403d808e02a409b8d45006200f405940ad87ca0202054c033008e02a40569667002902b61f98d4507ca11c42898fb929ad02a605680a8817700c474440a9805e0fcc05d80a8815b011c05685e329463a22056c0470013170c1f8948910a6225495d884b21f600740ce802f174209c40049495260202b416d823504664642019c047006602fe1f981e48067011c05f80311a8a00cc062d6f3008d02fe02380bf1a8a0fcc059d65f016502fe05f8047003a05ca05fc047017e522442590fb0166351205fc047027e3a0205dd65f2eb9028610f80a080f70f8c91b821d2ed5011e089808d00f6011c0cf816f229a00541f1815d00223c7c7ab80fd07e6004478f850d019e049c3ec93fa80f7528c03d40818e32196404040b3a6924af2055d2f12b0206b203dc07b033d02a60088ee680f7011c054948b0056004401783df077a0e8421694951a5601ea054c0332b6200440548079214902a60088a430426418a023c0470225025e0678f2c811f00ac97c855f043e374c0d84047808e0232031d0fb00c502360088e1080c704bc031805e8103174cb514063a34e24f2023c19f00c6011a03dc22b009901e610d85d30056157c97c949d04c64bc2031c06300f201eca4583f1002a510c42691c710ba004413a8081005e0fc400a9443109643ec366822b0022177c24180970056085c10285dd1d8e0f3c07983bd2dd5020617c8f5680f74cb409b407980c6004400d93a71ead018e03183bd253e015a031d33f00ad01661098058808f067c023806329463534744814d29163e9400d802f07e653ac87b80791096039c51d84ef08d243ec0e781d301960a0c0438133258501e600d802f07e653ac87b884d109628ec3e592a521f6073cb908087067e02b40954063808e528c79f96671d11011e9968063008e3cfc0188f3c808f01e4017802923d2212c427885521f61eac3ed86cd04563ea411391ed1ec603e406792af008e0d641b181cb050219647d6407980623d84085802f23d2212c427885521f61eac3ed86cd0456088c06792af008e0d641b181cb0502194c7d5406380c643dc115924f1e7d018e03193331ec5018e28391e9109a21748e382f880bf11a4baf40558b8647e2025d6230462223c3fd928a80871d1c327800680734f0c01180cd023900ce0088ee08033050c002801900964eec01c866100861d1c1d993bb002200cc95f88d100ce14bc7bf805500223ba46778ac127ad01564428f8080671d1c9dd92412436004403380550066419c6c590630602533a02ac011216e3b9c8528231085500ce00880331dd233bc77083012e3d00ce00880c500f6429c019800100de07ac8884043809600e4021800527760ecc46892bf1cfe3e2c29788851f19010e002804b243600e4002804b2776015400280430095015684d9095036e3b7a021c03927763d640218ef51dda078477940439eb202dc02190bf219e04340f34043816e3d640db8dcb1b9243048f5804903d601ba01cc043009600146be80111eae0064327800527761c8c07b924100220ecc02a80392172370477390a50a16023c1f190e91ab61c0455785550a8a0f2c28c403980220ecc9dd820f00720f8c8748d5b022214bc2aa854501560f2c07782b72141015600880791efd010e002804b1afa012c02a80190c9e00141d980f71cfe023cb8d83e321d2356c2d385550a8a02ac02183cb09ee2a3202ac0051eb2017c00c804b27763ddc05b806f0f5e43ec3db881f1eb2193c9208037220208ac02a8f59029e3e2a02cd1f9078a018a02ad0bf0306430a025c019000a012c32f805500223d5c0128487026e0044106808080ab0154025c0050096016412d813680bf03e4b8d927e80b30014025825b1cfd012e00c80312482016400280b700be00440468f570a2e0f7c00880f705f610c4695804a811b00447ab8011016e01e426990a480f300440628f7880bf006402c800500be00c47c5851707be3d6401880b7248203dc03c82a91a66012ea358d0f0bb2012c21687110c56076203cc06f0a2e0f7c241806903ee01e437a8d0f01d901e63db888d0bde17b429285c71eee1ebc41b90fb0f6e1fe488092250752534458a822f045a37348628585087e110c299815480bf3d6401880b700d2)))) (q (q (ReplayFast.packedGroup 6 0x2e2028c50700a101de06980a500ee141c8f4884d10ba471c98b817a80ef01dc0b740a5814a044a069c0a5019b023400440b5800e002400c8f30814b04dc05280b3801202ae04880aa8163002400383b5013d017604894710792088ca0e81e90042050405c80b1261601740bf9204816307a400581ad0aae169418c409f844607a4048802115be02d4032405d879a078c1248cb500ba034c0bf817d02ce09fc7e384e12dce027a052c0090122088c00383b5017101fe003819e80ef11c403b8401019a04da03bc0b10166044c05283e700120084003821d246e01fc07c80cb0cbe0ed403b40a580220292065c021043a543c0ea40b38162001c0ab80111d6e3b3c6778cf3017502c600496f9026d02ae0f487d7042e019c06e93052b0d028610b87d701ba019c9f3940a810b00240f48023000e1f5c10b80ab0cf614a4ad4406783d2008c3eb82172ba501560038e7a804b00647964007810a0fcc050800700ce1434012805480cf019c05840558022418c8e882f0804b0284286800700220fcc033805507be00949df840b00022134bb392a505e25334065402581462bf47a0400787e604dc20480a10a1a0fcc02a884d109621748e390fb0166001c17c8f5d0bb249340978e94800f015403388530ff202840088f45000e418cb03924e800f028402a803100ce02cc0038009004a176410e924d2a1e04a431994a881670f8c059805481970f5c7de40a18012019c046c0190029021602a803100ad019ea518055837e004402a400780120064003405f83d20a4a02ac05f00ce00249dd80550abe174c050406780f2017e7bf800900be006400a80670a5e3d1405283ba80cf019c06a800880cf017c0338f452dba084473e406780be01540048d7d0cbe0e4c2978b25291221348e38f4501ae019cb10869329123d1442988950012006404d8ab52dd2064c01a85830109001e003874702b1017e004808d002a025402f8055004a07a43eb8217035a0374a05827f2a0619741158517032e048c6ed408d9efe00249f88e7d00121f5c29783bb04263d5a02fc0551afa002202ac16f00aa05840044055837e015c27f85c30022015400a800900324cac42691c70fae14bc2f487051ead015602a801100be411485b83f32e46419a02fc0111efe01540468507265621348e3885d05f2170c1f88853112a4aec42590fb0022002402f80cb01aa14bcb6985e90df21c0c7a090651b16064c9db81f32812159c235812d1042232439740d5843a44d415d90e88197486c004408d80aa0fc404680b1a39e0844089408d87e2004475b97231d8d01560df805527e2002202ac011026e3d5c02a8f7e81074ecc9b1400980120232023cb110067214c425889521f602c2004c009008e020ca848032810704dc0178b73010501461078050814b083c7ab4033802200cc7be408381aa029404185df0066002402382490cbe032c87b809d0456046c14740d581aa0292065c0270492087403f8a5d079e083c9e48a5303a2416a052c0cb0012011c05283f30812212c87d93251f2d02960528009008e020c27f9573109a21748e381311ec5032e0178009008e5ba47b940a58012011c27f81a680a35c8c085922c8067029400480470022032c07180cb0012004401990710012011c0088d97010609240138051053a53f410e92ea806700cc06ac009008e092403d40338196002402380110066032c1f18009008e00442ac81a908424904204884d109621748e390fb264a020c0048047214e0e3483340cb814a00440da8e7c817f0f8c059c401043a0cec19c8128814b020c00481bb008d021653c93508093012497f40838022384402b80db01bd00cea83907080274be40098084801302940598009002200cc72b8e551ca6076cba694ff1bed00ce00880091c7a0fcc04180cb002200cc12480bf014a010c00495cb0816214c3fc8e591ca203541078361056e587412b4033806603541f38411017d035604180cb07e60024204884d254a516c6f640cb814a002470d4033801200cc0088e4e806702fc0d78032817f02cc0048e1c8067020c05f83f3001200cc0c58dfa817f00240528e011982399a004c0bf0012032c09b40cd87ce0cea059c083046202cc06680db070e522406a968510a6212c35c889521f602ec0f99409098a334a059c083049202cc072809d01ce0f9c07681191a0903b6041823101ca033406d94892d0a212c35c90fb0176502465e8127196d039604180b301ca039e0418231019a036cb4286b9017606ac66740e5a94e10841f881a4819b029406d8e1a817708c4ba6801107e20e1ca4496e901aa5a144298001006a2254ac5862503e614dc2989351082652da059c0832a0e37b41f8801f014a504c70d40a58022384406f80bb0012033405980e504920fc405292d481cb039408d93c281cb00c400880e3aa0e3ba206fc01100623e02052c52f07ca174c11080df014a5ada06fc5d32ac102ee06d80cd017502ce066803101b602cc1f981e51dfd036ea838008819b0024065d20907e653ac5d0884b04965a7a059c01d006202ca062c0c50b922034310861f0dc2148c42240c58d6e1ae43114097a8624482041c009011900f632b93e90e320032019c4bb2afd00260238033007a0fcc00e8f4f033a102442590fb005e00245d08271260252540dc82db067e1fa201ec03d019a) (q (ReplayFast.packedGroup 6 0x19c070972901650386070825901a503ce073936b00a9031606280f3029a019c034813f000b58a400240f381fe019c0798141028503ce0a6806700d204fc06283ff070e170c002931b1056202c23680b2818b031408f8067029a01a409f800501e34c943de91c72c4603fa002c005002503160a18067265a034a048c0e7265a0152046c01f070e08c41ff932516da1ef43e1882d112a0e64062930280cf001c0338231000a0ffc08f820d047a004a036c01f00d9019e019800500ba001c0338425260620ac87d808d07fe4be411592770025023602e8007000a3514046805480bb00cc0694005800a0064048805d27e20ed2021c031008502f601180f08143160405e405b87ea016a033c0d3028635141ff92f90456004c93b801127261ef2002c03300ce0284002402d8b0200b2033c033000a07a404a83b500ce0192051c0252c52045a047c0a3241d00ce003803301e6137c00c8615011d03ce043808d8036050c036c0ff0172032c03640878032004a019c081291601e4003803302260ffca77883d108221a43e2808d010e049c085810127361104421846909da1864264408781fe53bc42087c5107e22542b4803707fe170ca20861d02ae03cc262808682af00dcb6d852f02a735540a2c213023d023604680ff024f53bc41c91c7024e047a046c0110ad20ef4015861507be5b6c28983a10a5e149c0a28c5b011a115cac793b4806700cc08941278b86084c94d403381fe0254019930c818b108c21480c480eb042c03a80e6821b35140694071842601c204bc0cf002501ee04b807b004e0f9c0a6815f014b0f9c9fa811907fe034c00980b3019e00740a9409782260f9c9f78143010b444c040407b8226021403d8085029a0f9c9fa80d90446009c30a83bd282e22446ad852f09460204046c569028a316c2318ae6810b025c0468085023e01f416f83a5021902361f393ef0119025e04b911304620ffc1f3811f00c60d7c16f8105041e546409395e30149025e1f393ef07ce48dc08c806b012e05565d194ee82a7049ca2e414f805e35ac992414baa56454c0d641458b1651fca77413f80220024bac800680030004373413b80020f4209cc001055104de00095ae82670004160413180020f52095c0012bad04a60008cc8824b00046eb411f80023d6208dc0011de5045e0008df8822700047c4411180023742086c0012195042e0008e5e820b000484d41018002431a07fc0011f1503f6000904a81f7000485f40f7800242f207ac001218503ce00090ba81df000477740ed80023972073c0011c8d03960008d9a81c700046cf40df800241ea06ec00120d1036e000907481af000483b40d5800241e2069c0011ed103360008da08197000469840c380023e3205dc0011f1d02e60008d2c816b000482340b380023c82058c0011fa902960008fc8812f00047da408d80024122045c001218902160008dd4810300047bb407f8002393203ec001213101de000909480d7000481d4063800236da02fc001213d015e0008e5a80ab0004719404780023332012c0011da100860008eb8802b000495f8e1280270004709401180023e12004c0011e69001e73f800180420024abc807f0002002405c8006800348bc42680130002008401892a505e652d2003c007004200c4000801300220fcc8388dc3208a42cc00f8055008d004e0528249004204dc11480128003005400080138012008c01080310025005610f802080030024010957900020054010802500ae018c1f994892692017a031c14d000e292a02fc84d10964a9487d923500d5015e02b8007002241b202bc011000e366402a4025804a0006a44884b21f60fcc010800925f21f5c115852f01120004a2c4055800e0ed401083e5044a00240f485df1a8e4be43eb8081047608e4896806104d201f200ac01501a6015400f8021000e00240028225031d01560038009000a02540109579044a07a402881530022001c1da906d0faa41ca028c65928a1011e0088021006252e4853402580120094010402d882a0012012c55b00a9008602b802107e600940c58025016a143401083f3000e102c42692a5005900ce115805e804b044c0108d4500fd0086004808d003201dc06b8025004200cc00a8047025e554c42590fb127a08ac008924f00a1011e0238014806700cc0618047802202c4850403387e6011c0048019000e3fec6b98d71017500860128077011a002406b808500c60334010812f2aa6212c87d893d0456493c0654021819a004400481f100423d74107835f215a0874b0d923f01aa155c8bf8bc4804b0fcc03b808d004a002400c8097091e102c42590fb002200cc81f812f011500ce1f980090032123c2058033002240fa04bc02500220fcc03b808d00c640fc0979553109643ec045c08b0456023406b924f2089018e04680d70012021430a80ca804b0024046802480a3002400c8015214e419c02890448067212c0048019002a00441f9803300c640f2046c0d701660216046807700fe035c04b80fb010a025caa9884b21f604bc49e822b00223d340618170811b035c00480850119025e04b80112155025e04283f32e9a08ac7ae8f4b041e586404b40b180a23d72042c0b10282021206bc0d72e6239f206bc0771d0502d612480b481ab0f9c10e924f0bb2543c07a40b984920232048c0910446) (ReplayFast.packedGroup 6 0x2e005800f810e0012005c10d000d002623b82e4800b00240068031000a030c00780d30016005c6a0801107c602041c483f9006e0ce4059807300420bd42e09282801703fc00780d30016001c108801f24d6004409892932a2602ec3d7873521f620dc040840104220fe401b8053029244040598123045611f42ec84e9263a191a00fc00b01fe001c1088081034204bc0958148801f0e4c00784330016092400880ff0002140c0b680b3003e0204089803306720f3c0bc852101760d941bf8c38803f14d41ee8833111a593408f400f801e0f9c2ec8333002f06840608080801f002c0078007002e3e548d68f7e802f0844b388010801f005c200847100160924040809b000e03fc00f905909aa003c3d780bb067231fc1b284a7025628da00bc00b000e03fc0d082d70101003e04093d90165003600280c28017050c00294a30185001601280050022002c006802305d601ea005c00d00d2002c0028010801b005c003800d023e083419480808017001c0758022800b00b4002800b001a10941c984830866003c0118615007100b6006800b000a0e4c2418433084a001c0848121013628e2011c0ff002e0034011802d00f6160408f85c304620ffc1af820f074a4a2ca8c87f70fea04bc09691c721f6219c2f6968727ae4444ac281f30a6200d439792310ae100b6008802d002d003e04e80d9012e28c2006c0d3002e003c00b803b046200340058005013a036404b9135145607f49f0403ba4360032019c1a109960042006c00d002e008c00793bb0025008e00b80070462047c05b835f16f20202007c08502250036005800500463cb4007800507fe08c4b14800d027d008e007800b029e050a007c00f0046034a016c04b023d008e01f800b000a02749428006802f002c0a1400f800a002400d800b07fe033c9e886b30f5208ac11892a5011e4be407e400d9e5e08f2005c00d0016009400b811300364f443d3883727060202006c01300160034a45802d0b0255e4011400d8016009400781090fae14bc019802d001a03542129352801b002c00780252d562bc49a4800d01b900ce03c802d01fd003e00b800e8047105406f40178b02002c20a948b01a5003e3eb852f00160014007801701b604c45b84017801e03dc3eb852f00f203ec03b800b006e054a007c1130fae085c011814b03d206b400580050c2a003c00b8af10ba602b49c38aeb01060d441c0822b001a017c01983b52d1d00ce2fb826901a1005e00585df0219003e01181e9042e06b4012861500f20f7c448802d024a04140aa800d016208ac8f1800f009a01046b6842d014e09fc1d0804f002d00b63eb852f0016009401d802d006500ee3db888d028a4f5a019c14500dd00b6083811e801b4e34a77400b800e0034013802d00160094b52803300f60042016c079001b002c012800d005a00ce94480d2805b002c012800d000e00fc0528010801b03fc0058025019e001c01f800501b20034241811f0e0a522c1de8d5b2a5a2bb2006c3e3000a4fd40068119002100361f193f5001a0472005c00b000e004c0558005013e0e4c1da4025800a0022010d4270f7a5112006d48b00f5002e00980d327e2001a002c00b0092003414580050bbe0064016400b80ba0032002c049001a01a4019800b000a0ffc97c822b004249dc3de882d2636034a010c02509da11a403484830276008400f94c480434be411d82490cea089407380cd0041009697c823b049219d411280ed0222008604a81e92af20ed4030400d801a008401380490c2a03a2010c00d0032002c01980a300410036006802f001601241ff954f0066009498d8237105500360058483009200140068393084a00ec0778117044a13b404a81e92af2014409980bd0a3210cc642403b8492156c02a400d809200340198024801b09242ad80f28017053409f800b001a0124033828b0bbe00b6009808d028500360088049000a00b4124867525f202b4134800c805b01240a6813f00d2002c03582490cea001401e8033077e185457580ad26ca2a6439580ba8017019c0a6813f00d200cc0248005005a0064112809503d2014405e806b001603dc5ac851901ea0004219934c801701ac0a6813f00d200cc033802d009200141f280192846025411281e900a200340118615080656dc19283b5112200ec0058065018e15742f880a105ca018c956406b800a0682033c14d027e0176034805c809305340248069027e019c036806b00ea042cb1480fc80eb0534034813f000a01d42768425070e0312035c04900da0534034813f00ce1094002809302824ca409b80f9023e01ac080810b09da0074a614075816a58a4076406d80ce05340248069027e001400c811f283a050407c813701fe01ae1ff85c30e0a0592033c067029a0124034813f000a01ac08f80f101da042c23483ff2c5e0e2403f406b809201b4033814d00d204fc0028091016a03f42e1884300d501b6069932d0091019e024825b01a501260a6803300ce092400c804900da028c09f404981be009407180e50092039a033c05d0286019c1c3814d0066001403a8d4501de04fc08d84692636170cb3f882a80eb01d408b4067870e0534002806701de04fc08d84ed084a03162e191d30e0a047a033cd4500310016070814d00ce01a409f800500ce0314aa7814280ab553c02a40e1818a))) (q (ReplayFast.packedGroup 4 0x2ca51800907fa00bc927822b01121ef441680d322464c6c07b400b800e5d64002400981ae022c6ef80b48007000c009800704b60012001c009000e01a4002800b01ce03b4023812900ae01fc01b800280174ccc00c4009800e0054002400781fe005c00580250012001c935800f003600440a1808125fe1ed4059911b0bb205e400f401b800a4c4c00880bb0a02016408f4009804a005c005802b000e002400d802d002e100404080b32aba040c2b29342805b0024008401b80360014989811f027601c43d787b30f6a20dc3d5911b00221c1405d80810a020fe495584948013006c002840108e2144c9018009023e04e403887af18fe0202015c005027a004a012c0212946001c08980c90285007eae680ba802f03fc0108007003e160400b4021a946003a00fc007294600947a580212946009400f8004804b001ca51800b0046001400c8099077a00ac01292ff01921ebcb1c807c804b073403f4023a946050a010c0c91f35007e00c8e16801335e40044017819602e40d0808107fa555c41c8841254a1eb43e284b680130f7ca3580090baa0aaa001c425000a05342348151030247fc02d9743244a110400187050e061be408785c510720e2c3e788488017034c07f800b000e528c00d8143042241647e683710f5e115441b8b150101) (q (ReplayFast.packedGroup 2 0x20d43d680450396176410e9283035a586c5ea86e90d5e1c92001c1a1000e000c004811f00520f8c002800b022a050c10785d9015e08749279283226a051c19e8169026a2d5a005c00727f2000a004c00700064cb4002400381a6002c004800700064ccc021801d000200440d080bb0dfa068a004c003000e) (ReplayFast.packedGroup 1 0x6803101fe001c00180bf01a60084011802f000a001c00180a90022047c382820f0866009c00e80012636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35539 : (runProg 6 (evenMask 217) (s35539,get4 s35539 0) p35539).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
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
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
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
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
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
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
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
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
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
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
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
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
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
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [9] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [58] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [58] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 46] [58] 0 1 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 54] [58] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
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
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h7 h8 h10 h18 h36 h38 h44 h56 h71 h74 h82 h85 h94 h99 h104 h108
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s35539 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3568,Z7451,(R u1 Z3 1)⟩,⟨(R u85 Z1077 85),Z4656,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 Z1998 101),Z5607,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2795,Z6728,Z2795,Z2795⟩⟩,⟨⟨(R Z297 u69 69),Z3792,Z7755,(R Z297 u69 69)⟩,⟨Z1249,(R (R Z4855 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u101 Z2322 101),(R Z5792 u56 56),(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2942 121),(R (R Z6911 u10 10) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z679,Z4080,Z679,Z679⟩,⟨(R Z1496 u94 94),(R Z5038 u56 56),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u44 Z2447 44),Z6084,(R u44 Z2447 44),(R u44 Z2447 44)⟩,⟨Z3174,Z7026,Z3174,Z3174⟩⟩,⟨⟨Z817,Z4380,Z817,Z817⟩,⟨Z1657,Z5292,Z1657,Z1657⟩,⟨Z2647,(R Z6460 u99 99),Z2647,Z2647⟩,⟨Z3306,(R (R (R Z7263 u10 10) u74 74) u99 99),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7480,(R u65 Z62 65)⟩,⟨(R u85 Z1131 85),(R Z4716 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2117,(R Z5689 u56 56),Z2117,Z2117⟩,⟨(R Z2830 u56 56),Z6767,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z406,Z3839,(R Z7782 u99 99),Z406⟩,⟨(R (R Z1331 u10 10) u18 18),(R Z4873 u8 8),(R (R Z1331 u10 10) u18 18),(R (R Z1331 u10 10) u18 18)⟩,⟨Z2367,Z5850,Z2367,Z2367⟩,⟨(R u121 Z2974 121),Z6934,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4156,(R (R Z723 u74 74) u94 94),(R (R Z723 u74 74) u94 94)⟩,⟨Z1516,Z5116,Z1516,Z1516⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R (R Z6191 u10 10) u74 74) u94 94),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,⟨(R Z3207 u94 94),(R (R (R Z7180 u10 10) u74 74) u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u82 Z924 82),Z4460,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1760,Z5354,Z1760,Z1760⟩,⟨Z2683,(R Z6540 u104 104),Z2683,Z2683⟩,⟨Z3337,(R (R Z7286 u10 10) u74 74),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z155,Z3651,(R Z7656 u99 99),Z155⟩,⟨Z1183,(R Z4766 u8 8),Z1183,Z1183⟩,⟨(R u44 Z2175 44),Z5736,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2855,(R Z6835 u94 94),Z2855,Z2855⟩⟩,⟨⟨(R u91 Z555 91),Z3879,(R Z7806 u104 104),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z4904,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2394,(R Z5985 u94 94),Z2394,Z2394⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6979,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z771 u71 71),Z4244,(R Z771 u71 71),(R Z771 u71 71)⟩,⟨(R u27 Z1571 27),Z5173,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2567 u18 18),(R (R Z6219 u10 10) u74 74),(R Z2567 u18 18),(R Z2567 u18 18)⟩,⟨Z3260,(R (R (R Z7227 u10 10) u74 74) u94 94),Z3260,Z3260⟩⟩,⟨⟨(R u91 Z971 91),Z4532,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z5441,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2700,(R Z6592 u99 99),Z2700,Z2700⟩,⟨Z3386,(R Z7351 u94 94),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z190,Z3746,(R Z7696 u94 94),Z190⟩,⟨Z1233,(R (R Z4822 u8 8) u56 56),Z1233,Z1233⟩,⟨(R u44 Z2239 44),(R Z5772 u36 36),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2909 u104 104),(R Z6861 u104 104),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z618,(R Z4004 u8 8),Z618,Z618⟩,⟨(R u91 Z1421 91),Z5000,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2430,(R (R Z6036 u10 10) u74 74),Z2430,Z2430⟩,⟨(R u57 Z3117 57),(R Z7003 u99 99),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R Z799 u8 8),Z4308,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1621,Z5236,Z1621,Z1621⟩,⟨(R u82 Z2587 82),Z6286,(R u82 Z2587 82),(R u82 Z2587 82)⟩,⟨(R Z3290 u56 56),(R (R (R Z7245 u10 10) u74 74) u94 94),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R u82 Z1018 82),Z4592,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u101 Z1937 101),Z5500,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨Z2758,(R Z6627 u104 104),Z2758,Z2758⟩,⟨Z3510,(R Z7425 u99 99),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3574,(R Z7456 u99 99),(R (R u1 Z18 1) u5 5)⟩,⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z4668,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5616 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2800,(R (R Z6749 u10 10) u74 74),Z2800,Z2800⟩⟩,⟨⟨(R (R u7 (R Z323 u5 5) 7) u8 8),Z3813,Z7760,(R (R u7 (R Z323 u5 5) 7) u8 8)⟩,⟨Z1253,(R (R Z4859 u8 8) u36 36),Z1253,Z1253⟩,⟨Z2345,(R Z5811 u56 56),Z2345,Z2345⟩,⟨Z2946,(R (R Z6915 u10 10) u74 74),Z2946,Z2946⟩⟩,⟨⟨Z686,Z4096,Z686,Z686⟩,⟨Z1504,(R Z5052 u56 56),Z1504,Z1504⟩,⟨Z2451,Z6100,Z2451,Z2451⟩,⟨Z3180,Z7030,Z3180,Z3180⟩⟩,⟨⟨Z821,Z4404,Z821,Z821⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5297,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2662,(R Z6496 u94 94),Z2662,Z2662⟩,⟨Z3310,(R (R (R Z7268 u10 10) u74 74) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,Z7488,(R u65 Z68 65)⟩,⟨(R u82 Z1140 82),Z4732,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2131 44),Z5696,(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨Z2837,(R Z6782 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R Z455 u74 74),Z3858,(R Z7786 u99 99),(R Z455 u74 74)⟩,⟨(R u27 Z1372 27),(R Z4883 u8 8),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2371,(R Z5869 u56 56),Z2371,Z2371⟩,⟨(R u121 Z2978 121),Z6940,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z728,(R Z4176 u56 56),Z728,Z728⟩,⟨Z1520,Z5124,Z1520,Z1520⟩,⟨(R u121 Z2519 121),(R (R (R Z6198 u10 10) u74 74) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3211,(R (R Z7185 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u82 Z928 82),(R Z4476 u36 36),(R u82 Z928 82),(R u82 Z928 82)⟩,⟨(R Z1786 u36 36),(R Z5376 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2687,Z6562,Z2687,Z2687⟩,⟨Z3352,(R (R Z7290 u10 10) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3666,(R Z7663 u104 104),(R (R Z167 u8 8) u36 36)⟩,⟨Z1201,(R (R Z4780 u8 8) u56 56),Z1201,Z1201⟩,⟨(R (R Z2217 u99 99) u108 108),(R Z5749 u56 56),(R (R Z2217 u99 99) u108 108),(R (R Z2217 u99 99) u108 108)⟩,⟨Z2886,Z6842,Z2886,Z2886⟩⟩,⟨⟨Z565,Z3883,(R Z7811 u104 104),Z565⟩,⟨(R u91 Z1393 91),Z4918,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2403,(R Z5997 u104 104),Z2403,Z2403⟩,⟨Z3074,(R Z6986 u94 94),Z3074,Z3074⟩⟩,⟨⟨(R Z775 u71 71),Z4260,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R u91 Z1585 91),Z5181,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2573,(R (R Z6223 u10 10) u74 74),Z2573,Z2573⟩,⟨Z3265,(R (R Z7232 u10 10) u74 74),Z3265,Z3265⟩⟩,⟨⟨(R Z985 u81 81),Z4544,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u101 Z1889 101),(R Z5464 u36 36),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u37 Z2712 37),(R Z6605 u104 104),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3441,(R (R Z7362 u99 99) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z247,Z3754,(R (R Z7733 u99 99) u104 104),Z247⟩,⟨Z1237,(R (R Z4834 u8 8) u56 56),Z1237,Z1237⟩,⟨(R u37 Z2278 37),(R Z5776 u36 36),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2923 57),Z6872,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R Z642 u5 5),(R Z4020 u8 8),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1425 91),(R (R Z5017 u36 36) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2434,Z6056,Z2434,Z2434⟩,⟨(R u121 Z3138 121),(R Z7007 u99 99),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z805,Z4328,Z805,Z805⟩,⟨Z1628,Z5244,Z1628,Z1628⟩,⟨Z2600,(R Z6316 u99 99),Z2600,Z2600⟩,⟨Z3294,(R (R (R Z7249 u10 10) u74 74) u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u82 Z1027 82),(R Z4608 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u101 Z1941 101),Z5529,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6702,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3536,Z7430,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3589,(R Z7460 u99 99),(R u65 Z25 65)⟩,⟨Z1111,Z4684,Z1111,Z1111⟩,⟨(R u57 Z2067 57),(R Z5648 u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2804,(R (R (R Z6755 u10 10) u74 74) u99 99),Z2804,Z2804⟩⟩,⟨⟨Z391,Z3818,Z7765,Z391⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4863 u8 8) u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R Z2353 u38 38),(R Z5824 u56 56),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u57 Z2950 57),(R Z6921 u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z694 u10 10),Z4112,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1508,(R Z5084 u56 56),Z1508,Z1508⟩,⟨Z2464,(R (R Z6174 u10 10) u74 74),Z2464,Z2464⟩,⟨Z3187,Z7034,Z3187,Z3187⟩⟩,⟨⟨Z825,Z4424,Z825,Z825⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5307 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2675,(R Z6514 u94 94),Z2675,Z2675⟩,⟨Z3314,(R (R Z7278 u10 10) u74 74),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3637,Z7646,(R u1 Z92 1)⟩,⟨(R u7 Z1158 7),(R Z4742 u8 8),(R u7 Z1158 7),(R u7 Z1158 7)⟩,⟨(R Z2164 u108 108),(R Z5710 u36 36),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2841,Z6819,Z2841,Z2841⟩⟩,⟨⟨(R u27 Z529 27),Z3862,(R Z7791 u99 99),(R u27 Z529 27)⟩,⟨(R u91 Z1380 91),(R Z4888 u8 8),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,Z5954,Z2378,Z2378⟩,⟨(R u121 Z2982 121),Z6944,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u7 Z739 7),Z4188,(R u7 Z739 7),(R u7 Z739 7)⟩,⟨Z1526,Z5132,Z1526,Z1526⟩,⟨Z2547,(R (R (R Z6203 u10 10) u74 74) u104 104),Z2547,Z2547⟩,⟨Z3239,(R (R Z7192 u10 10) u74 74),Z3239,Z3239⟩⟩,⟨⟨(R u82 (R Z932 u81 81) 82),(R Z4500 u56 56),(R u82 (R Z932 u81 81) 82),(R u82 (R Z932 u81 81) 82)⟩,⟨Z1791,(R Z5381 u36 36),Z1791,Z1791⟩,⟨Z2691,(R (R Z6569 u99 99) u104 104),Z2691,Z2691⟩,⟨Z3373,Z7301,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z175,Z3692,Z7675,Z175⟩,⟨Z1212,(R Z4792 u8 8),Z1212,Z1212⟩,⟨(R u44 Z2224 44),(R Z5761 u36 36),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2892,(R Z6851 u99 99),Z2892,Z2892⟩⟩,⟨⟨(R Z586 u10 10),Z3891,(R Z7816 u104 104),(R Z586 u10 10)⟩,⟨(R u27 Z1397 27),(R Z4962 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z6008,Z2414,Z2414⟩,⟨(R Z3099 u108 108),(R Z6993 u104 104),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z780,(R Z4276 u36 36),Z780,Z780⟩,⟨(R u91 Z1592 91),Z5201,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2579,(R (R Z6228 u10 10) u74 74),Z2579,Z2579⟩,⟨Z3271,(R (R Z7236 u10 10) u74 74),Z3271,Z3271⟩⟩,⟨⟨Z1008,(R Z4560 u36 36),Z1008,Z1008⟩,⟨(R u101 Z1894 101),(R Z5472 u36 36),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u101 Z2734 101),(R Z6612 u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3463,(R Z7371 u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),Z3776,(R Z7739 u99 99),(R (R Z272 u5 5) u38 38)⟩,⟨Z1241,(R Z4840 u8 8),Z1241,Z1241⟩,⟨(R u101 Z2304 101),(R Z5782 u36 36),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2932 121),Z6883,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4035 u8 8) u56 56),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u91 Z1429 91),Z5021,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2438,(R Z6066 u99 99),Z2438,Z2438⟩,⟨(R u121 Z3150 121),(R Z7012 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z809,Z4344,Z809,Z809⟩,⟨Z1642,(R Z5254 u56 56),Z1642,Z1642⟩,⟨Z2618,Z6329,Z2618,Z2618⟩,⟨Z3298,(R (R Z7254 u10 10) u74 74),Z3298,Z3298⟩⟩,⟨⟨(R u82 Z1031 82),Z4624,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u37 Z1961 37),(R Z5568 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2780,Z6716,Z2780,Z2780⟩,⟨Z3542,(R (R Z7435 u94 94) u99 99),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3596,Z7474,Z35⟩,⟨(R u85 Z1124 85),Z4700,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2096 121),(R Z5671 u36 36),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2821,(R (R Z6760 u10 10) u74 74),Z2821,Z2821⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),Z3830,(R (R Z7772 u99 99) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4867 u8 8) u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2361,Z5844,Z2361,Z2361⟩,⟨(R u57 Z2954 57),Z6926,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z706,Z4140,Z706,Z706⟩,⟨Z1512,Z5091,Z1512,Z1512⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6187 u10 10) u74 74),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨Z3198,(R (R Z7176 u10 10) u74 74),Z3198,Z3198⟩⟩,⟨⟨Z829,Z4444,Z829,Z829⟩,⟨(R (R Z1735 u36 36) u38 38),Z5322,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2679,(R Z6536 u99 99),Z2679,Z2679⟩,⟨Z3321,(R (R Z7282 u10 10) u74 74),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,Z7650,(R u65 Z116 65)⟩,⟨(R u85 Z1175 85),(R Z4759 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2168 u74 74),Z5718,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2850,Z6826,Z2850,Z2850⟩⟩,⟨⟨(R u91 Z546 91),Z3873,(R Z7795 u99 99),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z5966,Z2382,Z2382⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z6974 u104 104),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z754,Z4228,Z754,Z754⟩,⟨(R u27 Z1560 27),(R Z5154 u36 36),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2562,(R (R Z6214 u10 10) u74 74),Z2562,Z2562⟩,⟨Z3251,(R (R Z7197 u10 10) u74 74),Z3251,Z3251⟩⟩,⟨⟨(R u27 Z941 27),(R Z4516 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z5412 u56 56),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨Z2695,(R Z6577 u99 99),Z2695,Z2695⟩,⟨Z3380,Z7340,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z186,Z3727,(R Z7692 u94 94),Z186⟩,⟨Z1229,(R Z4802 u8 8),Z1229,Z1229⟩,⟨(R u44 Z2230 44),(R Z5767 u36 36),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨Z2900,(R Z6855 u99 99),Z2900,Z2900⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),(R Z3988 u8 8),Z7836,(R (R Z613 u74 74) u108 108)⟩,⟨(R u27 Z1401 27),Z4989,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,Z6022,Z2418,Z2418⟩,⟨(R Z3103 u108 108),Z6998,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z787,Z4292,Z787,Z787⟩,⟨Z1606,Z5215,Z1606,Z1606⟩,⟨(R u82 Z2583 82),(R Z6260 u99 99),(R u82 Z2583 82),(R u82 Z2583 82)⟩,⟨Z3280,(R (R (R (R Z7240 u10 10) u74 74) u94 94) u104 104),Z3280,Z3280⟩⟩,⟨⟨(R Z1012 u18 18),(R (R Z4576 u36 36) u56 56),(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨(R u101 Z1899 101),(R Z5484 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6622 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3472,Z7383,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z289,Z3786,(R Z7744 u104 104),Z289⟩,⟨Z1245,(R Z4847 u8 8),Z1245,Z1245⟩,⟨(R u101 Z2313 101),(R Z5787 u36 36),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2937 121),(R (R (R Z6906 u10 10) u74 74) u94 94),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z671,(R Z4048 u8 8),Z671,Z671⟩,⟨Z1470,Z5029,Z1470,Z1470⟩,⟨Z2443,Z6078,Z2443,Z2443⟩,⟨Z3166,Z7022,Z3166,Z3166⟩⟩,⟨⟨Z813,Z4360,Z813,Z813⟩,⟨(R Z1653 u94 94),(R (R Z5273 u36 36) u56 56),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2642,Z6342,Z2642,Z2642⟩,⟨Z3302,(R (R (R Z7259 u10 10) u74 74) u99 99),Z3302,Z3302⟩⟩,⟨⟨Z1035,Z4640,Z1035,Z1035⟩,⟨(R u37 (R u7 Z1971 7) 37),(R Z5594 u56 56),(R u37 (R u7 Z1971 7) 37),(R u37 (R u7 Z1971 7) 37)⟩,⟨Z2791,(R Z6723 u104 104),Z2791,Z2791⟩,⟨Z3550,Z7447,Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,Z7452,(R u1 Z5 1)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),(R Z4659 u56 56),(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),(R Z5608 u36 36),(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,⟨Z2796,Z6729,Z2796,Z2796⟩⟩,⟨⟨(R Z298 u69 69),Z3799,Z7756,(R Z298 u69 69)⟩,⟨Z1250,(R Z4856 u8 8),Z1250,Z1250⟩,⟨Z2329,Z5793,Z2329,Z2329⟩,⟨(R u121 Z2943 121),(R (R Z6912 u10 10) u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z680,(R Z4084 u36 36),Z680,Z680⟩,⟨Z1501,Z5039,Z1501,Z1501⟩,⟨(R u44 Z2448 44),Z6088,(R u44 Z2448 44),(R u44 Z2448 44)⟩,⟨Z3175,Z7027,Z3175,Z3175⟩⟩,⟨⟨Z818,(R Z4384 u36 36),Z818,Z818⟩,⟨(R Z1658 u94 94),Z5293,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2649,(R Z6462 u104 104),Z2649,Z2649⟩,⟨Z3307,(R (R (R Z7264 u10 10) u74 74) u99 99),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3615,Z7481,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1133 82),(R Z4720 u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R u44 Z2119 44),Z5690,(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2831 u56 56),Z6773,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3840,(R Z7783 u99 99),(R u65 Z443 65)⟩,⟨(R (R Z1356 u74 74) u94 94),(R Z4874 u8 8),(R (R Z1356 u74 74) u94 94),(R (R Z1356 u74 74) u94 94)⟩,⟨Z2368,Z5851,Z2368,Z2368⟩,⟨(R u121 Z2975 121),(R Z6935 u94 94),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,⟨Z1517,(R Z5117 u36 36),Z1517,Z1517⟩,⟨(R u57 Z2490 57),(R (R (R Z6192 u10 10) u74 74) u94 94),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R Z3208 u94 94),(R (R Z7182 u10 10) u74 74),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u82 Z925 82),Z4464,(R u82 Z925 82),(R u82 Z925 82)⟩,⟨Z1761,Z5356,Z1761,Z1761⟩,⟨Z2684,Z6552,Z2684,Z2684⟩,⟨Z3339,(R (R Z7287 u10 10) u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3661,(R Z7657 u99 99),(R (R Z163 u8 8) u36 36)⟩,⟨(R u85 Z1187 85),(R Z4769 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u44 Z2179 44),Z5737,(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2856,(R Z6837 u94 94),Z2856,Z2856⟩⟩,⟨⟨(R u91 Z557 91),Z3880,(R Z7807 u104 104),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z4909,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2395,(R Z5987 u94 94),Z2395,Z2395⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6981,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z772 u71 71),Z4248,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨(R u27 Z1572 27),(R Z5174 u56 56),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2568,(R (R Z6220 u10 10) u74 74),Z2568,Z2568⟩,⟨Z3262,(R (R Z7228 u10 10) u74 74),Z3262,Z3262⟩⟩,⟨⟨(R u91 Z979 91),Z4536,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1880 37),Z5443,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u37 Z2703 37),(R Z6596 u99 99),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3388,(R Z7354 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z191,Z3747,(R (R Z7699 u94 94) u99 99),Z191⟩,⟨Z1234,(R Z4826 u8 8),Z1234,Z1234⟩,⟨(R u44 Z2242 44),(R Z5773 u36 36),(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R Z2910 u104 104),(R Z6862 u104 104),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z621,(R Z4008 u8 8),Z621,Z621⟩,⟨(R u91 Z1422 91),(R Z5013 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2431,Z6038,Z2431,Z2431⟩,⟨(R u121 Z3132 121),(R Z7004 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R Z801 u8 8),Z4312,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1622,Z5241,Z1622,Z1622⟩,⟨Z2588,Z6309,Z2588,Z2588⟩,⟨Z3291,(R (R (R Z7246 u10 10) u74 74) u94 94),Z3291,Z3291⟩⟩,⟨⟨Z1021,Z4596,Z1021,Z1021⟩,⟨(R u101 Z1938 101),(R Z5504 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨Z2760,(R Z6628 u104 104),Z2760,Z2760⟩,⟨Z3512,(R Z7426 u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7457 u99 99),(R u65 Z19 65)⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5628 u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2801,(R (R Z6752 u10 10) u74 74),Z2801,Z2801⟩⟩,⟨⟨(R (R u7 (R Z324 u5 5) 7) u8 8),Z3814,Z7762,(R (R u7 (R Z324 u5 5) 7) u8 8)⟩,⟨Z1254,(R (R Z4860 u8 8) u36 36),Z1254,Z1254⟩,⟨Z2348,(R Z5812 u56 56),Z2348,Z2348⟩,⟨(R u57 Z2947 57),(R (R Z6916 u10 10) u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z687,Z4100,Z687,Z687⟩,⟨Z1505,Z5066,Z1505,Z1505⟩,⟨(R u44 Z2452 44),(R (R Z6170 u10 10) u74 74),(R u44 Z2452 44),(R u44 Z2452 44)⟩,⟨Z3181,Z7031,Z3181,Z3181⟩⟩,⟨⟨Z822,(R Z4408 u56 56),Z822,Z822⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z5299 u56 56),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R Z2668 u36 36) u56 56),(R (R Z6497 u94 94) u99 99),(R (R Z2668 u36 36) u56 56),(R (R Z2668 u36 36) u56 56)⟩,⟨Z3311,(R (R (R Z7269 u10 10) u74 74) u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3632,(R Z7633 u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1148,(R Z4737 u8 8),Z1148,Z1148⟩,⟨Z2134,Z5699,Z2134,Z2134⟩,⟨Z2838,Z6787,Z2838,Z2838⟩⟩,⟨⟨Z512,Z3859,(R Z7787 u99 99),Z512⟩,⟨(R u27 Z1377 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,(R Z5870 u56 56),Z2374,Z2374⟩,⟨(R u121 Z2979 121),Z6941,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u7 Z729 7),Z4180,(R u7 Z729 7),(R u7 Z729 7)⟩,⟨Z1521,Z5127,Z1521,Z1521⟩,⟨(R u121 Z2525 121),(R (R (R Z6200 u10 10) u74 74) u99 99),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3219,(R (R Z7186 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨(R u82 Z929 82),Z4480,(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R Z1787 u36 36),(R Z5377 u36 36),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2688,Z6564,Z2688,Z2688⟩,⟨Z3353,(R (R Z7291 u10 10) u74 74),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z172,Z3689,(R Z7664 u104 104),Z172⟩,⟨Z1202,(R Z4781 u8 8),Z1202,Z1202⟩,⟨(R Z2219 u108 108),(R (R Z5757 u36 36) u56 56),(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z2887,Z6843,Z2887,Z2887⟩⟩,⟨⟨(R u44 Z574 44),Z3884,(R Z7812 u104 104),(R u44 Z574 44)⟩,⟨Z1394,Z4925,Z1394,Z1394⟩,⟨Z2404,(R Z5998 u104 104),Z2404,Z2404⟩,⟨Z3089,(R Z6988 u94 94),Z3089,Z3089⟩⟩,⟨⟨(R Z776 u71 71),Z4264,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u91 Z1586 91),Z5185,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u82 Z2574 82),(R (R Z6224 u10 10) u74 74),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3267,(R (R Z7233 u10 10) u74 74),Z3267,Z3267⟩⟩,⟨⟨Z989,Z4548,Z989,Z989⟩,⟨(R u101 Z1890 101),(R Z5465 u36 36),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u37 Z2714 37),(R Z6607 u104 104),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3443,(R Z7366 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3756,(R Z7735 u99 99),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1238,(R Z4836 u8 8),Z1238,Z1238⟩,⟨(R u37 Z2281 37),(R Z5778 u36 36),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2929 57),Z6875,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z650,(R Z4024 u8 8),Z650,Z650⟩,⟨(R u91 Z1426 91),(R Z5018 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2435,(R Z6058 u94 94),Z2435,Z2435⟩,⟨(R u121 Z3142 121),(R Z7008 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z806,(R Z4332 u36 36),Z806,Z806⟩,⟨Z1629,Z5247,Z1629,Z1629⟩,⟨Z2604,(R Z6317 u104 104),Z2604,Z2604⟩,⟨Z3295,(R (R Z7251 u10 10) u74 74),Z3295,Z3295⟩⟩,⟨⟨(R u82 Z1028 82),Z4612,(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨(R Z1957 u104 104),(R Z5544 u36 36),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R (R Z2776 u38 38) u56 56),Z6712,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3538,Z7431,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3591,(R Z7462 u104 104),(R u65 Z27 65)⟩,⟨Z1115,Z4688,Z1115,Z1115⟩,⟨(R u57 Z2070 57),Z5650,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2805,(R (R (R Z6756 u10 10) u74 74) u104 104),Z2805,Z2805⟩⟩,⟨⟨Z393,Z3823,Z7766,Z393⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R Z2354 u38 38),Z5829,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u57 Z2951 57),Z6922,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z697 u10 10),Z4116,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1509,Z5085,Z1509,Z1509⟩,⟨Z2465,(R (R Z6176 u10 10) u74 74),Z2465,Z2465⟩,⟨Z3192,Z7035,Z3192,Z3192⟩⟩,⟨⟨Z826,Z4428,Z826,Z826⟩,⟨Z1712,(R Z5308 u56 56),Z1712,Z1712⟩,⟨Z2676,(R Z6527 u94 94),Z2676,Z2676⟩,⟨Z3315,(R (R Z7279 u10 10) u74 74),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3639,Z7647,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1167 7),(R Z4744 u8 8),(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨(R (R Z2165 u74 74) u108 108),(R (R Z5713 u36 36) u56 56),(R (R Z2165 u74 74) u108 108),(R (R Z2165 u74 74) u108 108)⟩,⟨Z2842,(R Z6821 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u27 Z531 27),Z3864,(R Z7792 u99 99),(R u27 Z531 27)⟩,⟨(R u91 Z1381 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,(R (R Z5961 u10 10) u74 74),Z2379,Z2379⟩,⟨Z2998,Z6945,Z2998,Z2998⟩⟩,⟨⟨(R u7 Z744 7),Z4212,(R u7 Z744 7),(R u7 Z744 7)⟩,⟨(R u27 Z1554 27),Z5135,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2552,(R (R (R Z6204 u10 10) u74 74) u104 104),Z2552,Z2552⟩,⟨Z3240,(R (R (R Z7193 u10 10) u74 74) u99 99),Z3240,Z3240⟩⟩,⟨⟨(R u82 (R Z933 u81 81) 82),Z4504,(R u82 (R Z933 u81 81) 82),(R u82 (R Z933 u81 81) 82)⟩,⟨Z1860,(R Z5393 u56 56),Z1860,Z1860⟩,⟨Z2692,(R (R Z6570 u99 99) u104 104),Z2692,Z2692⟩,⟨Z3375,Z7333,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z176,Z3694,Z7680,Z176⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4795 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u44 Z2226 44),(R Z5763 u36 36),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2894,(R Z6852 u99 99),Z2894,Z2894⟩⟩,⟨⟨Z596,(R Z3976 u8 8),(R Z7817 u104 104),Z596⟩,⟨(R u27 Z1398 27),Z4979,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2415,Z6009,Z2415,Z2415⟩,⟨Z3100,Z6995,Z3100,Z3100⟩⟩,⟨⟨Z781,Z4280,Z781,Z781⟩,⟨(R u91 Z1596 91),(R Z5204 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u82 Z2580 82),(R (R Z6232 u10 10) u74 74),(R u82 Z2580 82),(R u82 Z2580 82)⟩,⟨Z3274,(R (R Z7237 u10 10) u74 74),Z3274,Z3274⟩⟩,⟨⟨Z1009,(R Z4564 u36 36),Z1009,Z1009⟩,⟨(R u101 Z1895 101),(R Z5477 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6614 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3465,(R Z7372 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z284,Z3780,(R Z7740 u99 99),Z284⟩,⟨Z1242,(R Z4842 u8 8),Z1242,Z1242⟩,⟨(R u101 Z2307 101),(R (R Z5783 u36 36) u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2933 121),(R (R Z6901 u10 10) u74 74),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4036 u8 8) u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u91 Z1430 91),Z5022,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2439,(R Z6067 u99 99),Z2439,Z2439⟩,⟨Z3155,(R Z7013 u104 104),Z3155,Z3155⟩⟩,⟨⟨Z810,Z4352,Z810,Z810⟩,⟨Z1649,Z5255,Z1649,Z1649⟩,⟨Z2621,Z6331,Z2621,Z2621⟩,⟨Z3299,(R (R Z7255 u10 10) u74 74),Z3299,Z3299⟩⟩,⟨⟨Z1032,Z4628,Z1032,Z1032⟩,⟨(R u37 (R u7 Z1962 7) 37),Z5587,(R u37 (R u7 Z1962 7) 37),(R u37 (R u7 Z1962 7) 37)⟩,⟨Z2781,Z6719,Z2781,Z2781⟩,⟨Z3543,(R Z7438 u94 94),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3599,Z7476,(R u1 Z36 1)⟩,⟨(R u85 Z1125 85),Z4704,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2100 121),Z5674,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2824,(R (R Z6761 u10 10) u74 74),Z2824,Z2824⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),Z3833,(R (R Z7773 u99 99) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1307,(R Z4868 u8 8),Z1307,Z1307⟩,⟨Z2362,(R Z5847 u56 56),Z2362,Z2362⟩,⟨(R u57 Z2955 57),Z6927,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z712,Z4144,Z712,Z712⟩,⟨Z1513,(R Z5092 u36 36),Z1513,Z1513⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6188 u10 10) u74 74),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,⟨Z3201,(R (R (R Z7177 u10 10) u74 74) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u82 Z920 82),Z4448,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R Z1737 u38 38),Z5333,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2680,(R Z6537 u104 104),Z2680,Z2680⟩,⟨Z3322,(R (R Z7283 u10 10) u74 74),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R (R Z7652 u99 99) u104 104),(R u65 Z117 65)⟩,⟨(R u85 Z1176 85),(R Z4761 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R (R Z2169 u74 74) u108 108),(R Z5728 u56 56),(R (R Z2169 u74 74) u108 108),(R (R Z2169 u74 74) u108 108)⟩,⟨Z2852,(R Z6829 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u91 Z548 91),Z3874,(R Z7803 u104 104),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),(R Z4901 u8 8),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2388,Z5968,Z2388,Z2388⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6976,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z757,Z4236,Z757,Z757⟩,⟨(R u27 Z1564 27),(R Z5155 u36 36),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2563 u18 18),(R (R Z6216 u10 10) u74 74),(R Z2563 u18 18),(R Z2563 u18 18)⟩,⟨Z3257,(R (R Z7198 u10 10) u74 74),Z3257,Z3257⟩⟩,⟨⟨(R u27 Z945 27),Z4520,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R (R Z1868 u99 99) u108 108),(R Z5413 u56 56),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨Z2697,(R Z6579 u99 99),Z2697,Z2697⟩,⟨Z3382,(R Z7343 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z187,Z3742,(R Z7693 u94 94),Z187⟩,⟨Z1230,(R (R Z4803 u8 8) u36 36),Z1230,Z1230⟩,⟨(R u44 Z2233 44),(R Z5769 u36 36),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨Z2903,(R Z6857 u104 104),Z2903,Z2903⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),(R Z3992 u8 8),Z7837,(R (R Z614 u74 74) u108 108)⟩,⟨(R u27 Z1402 27),Z4995,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2425,Z6026,Z2425,Z2425⟩,⟨Z3105,Z6999,Z3105,Z3105⟩⟩,⟨⟨Z789,Z4296,Z789,Z789⟩,⟨Z1608,(R Z5218 u56 56),Z1608,Z1608⟩,⟨Z2584,(R Z6262 u104 104),Z2584,Z2584⟩,⟨Z3283,(R (R (R Z7242 u10 10) u74 74) u94 94),Z3283,Z3283⟩⟩,⟨⟨(R Z1013 u18 18),(R Z4580 u36 36),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨(R u101 Z1901 101),Z5487,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6624 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,⟨Z3475,Z7389,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3787,(R Z7745 u104 104),(R Z294 u69 69)⟩,⟨Z1246,(R (R Z4849 u8 8) u36 36),Z1246,Z1246⟩,⟨(R u101 Z2316 101),(R Z5788 u36 36),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2939 121),(R (R Z6907 u10 10) u74 74),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z673,Z4052,Z673,Z673⟩,⟨(R Z1472 u21 21),(R Z5032 u56 56),(R Z1472 u21 21),(R Z1472 u21 21)⟩,⟨Z2444,Z6080,Z2444,Z2444⟩,⟨Z3167,Z7023,Z3167,Z3167⟩⟩,⟨⟨Z814,Z4364,Z814,Z814⟩,⟨(R Z1654 u94 94),(R Z5276 u36 36),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2644 u99 99),Z6348,(R Z2644 u99 99),(R Z2644 u99 99)⟩,⟨Z3303,(R (R (R Z7260 u10 10) u74 74) u99 99),Z3303,Z3303⟩⟩,⟨⟨Z1040,Z4644,Z1040,Z1040⟩,⟨(R u37 Z1972 37),Z5595,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2792,Z6725,Z2792,Z2792⟩,⟨Z3551,Z7448,Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3570,(R (R Z7453 u99 99) u104 104),(R u1 Z9 1)⟩,⟨(R u85 (R (R Z1091 u69 69) u81 81) 85),(R Z4660 u56 56),(R u85 (R (R Z1091 u69 69) u81 81) 85),(R u85 (R (R Z1091 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5610 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨Z2797,Z6730,Z2797,Z2797⟩⟩,⟨⟨(R (R u7 (R Z321 u5 5) 7) u8 8),Z3810,Z7757,(R (R u7 (R Z321 u5 5) 7) u8 8)⟩,⟨Z1251,(R Z4857 u8 8),Z1251,Z1251⟩,⟨Z2341,Z5799,Z2341,Z2341⟩,⟨(R u121 Z2944 121),(R (R Z6913 u10 10) u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z681,Z4088,Z681,Z681⟩,⟨Z1502,Z5049,Z1502,Z1502⟩,⟨Z2449,Z6094,Z2449,Z2449⟩,⟨Z3178,Z7028,Z3178,Z3178⟩⟩,⟨⟨Z819,Z4396,Z819,Z819⟩,⟨Z1659,(R Z5294 u56 56),Z1659,Z1659⟩,⟨Z2651,(R Z6493 u94 94),Z2651,Z2651⟩,⟨Z3308,(R (R (R Z7266 u10 10) u74 74) u104 104),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3616,Z7482,(R u65 Z65 65)⟩,⟨(R u82 Z1134 82),Z4724,(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u44 Z2128 44),Z5691,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨Z2832,Z6774,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z447 65),Z3841,(R Z7784 u99 99),(R u65 Z447 65)⟩,⟨(R u27 Z1364 27),(R Z4876 u8 8),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2369,Z5852,Z2369,Z2369⟩,⟨(R u121 Z2976 121),Z6936,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z725,Z4164,Z725,Z725⟩,⟨Z1518,Z5121,Z1518,Z1518⟩,⟨(R u57 Z2493 57),(R (R Z6194 u10 10) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨(R Z3209 u94 94),(R (R Z7183 u10 10) u74 74),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u82 Z926 82),Z4468,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨Z1762,(R Z5359 u56 56),Z1762,Z1762⟩,⟨Z2685,Z6554,Z2685,Z2685⟩,⟨Z3341,(R (R Z7288 u10 10) u74 74),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3663,(R Z7658 u99 99),(R (R Z164 u8 8) u36 36)⟩,⟨(R u85 Z1189 85),(R Z4771 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨Z2181,(R Z5747 u56 56),Z2181,Z2181⟩,⟨Z2857,(R Z6839 u99 99),Z2857,Z2857⟩⟩,⟨⟨(R u91 Z558 91),Z3881,(R Z7808 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1391 91),Z4913,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2398,Z5990,Z2398,Z2398⟩,⟨Z3052,(R Z6982 u94 94),Z3052,Z3052⟩⟩,⟨⟨Z773,Z4252,Z773,Z773⟩,⟨(R u91 Z1580 91),(R Z5179 u56 56),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2570,(R (R Z6221 u10 10) u74 74),Z2570,Z2570⟩,⟨Z3263,(R (R (R Z7229 u10 10) u74 74) u99 99),Z3263,Z3263⟩⟩,⟨⟨(R u91 Z980 91),(R Z4539 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1885 37),(R Z5460 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u37 Z2706 37),(R Z6598 u99 99),(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3390,Z7357,Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z192,Z3749,(R (R Z7701 u94 94) u99 99),Z192⟩,⟨Z1235,(R Z4827 u8 8),Z1235,Z1235⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z5774 u36 36),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R Z2911 u104 104),Z6870,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4012 u8 8) u36 36),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1423 91),(R Z5014 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2432,Z6042,Z2432,Z2432⟩,⟨(R u121 Z3136 121),(R Z7005 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R Z803 u8 8),Z4320,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1626,Z5242,Z1626,Z1626⟩,⟨Z2594,Z6311,Z2594,Z2594⟩,⟨Z3292,(R (R (R Z7247 u10 10) u74 74) u94 94),Z3292,Z3292⟩⟩,⟨⟨Z1025,Z4600,Z1025,Z1025⟩,⟨(R u101 Z1939 101),(R Z5505 u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2762,Z6654,Z2762,Z2762⟩,⟨Z3515,Z7428,Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3577,(R Z7458 u99 99),(R u65 Z21 65)⟩,⟨Z1109,Z4676,Z1109,Z1109⟩,⟨(R (R (R Z2036 u8 8) u36 36) u56 56),(R Z5634 u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56),(R (R (R Z2036 u8 8) u36 36) u56 56)⟩,⟨Z2802,(R (R (R Z6753 u10 10) u74 74) u94 94),Z2802,Z2802⟩⟩,⟨⟨(R u7 (R Z326 u5 5) 7),Z3816,Z7763,(R u7 (R Z326 u5 5) 7)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4861 u8 8) u36 36),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2350 u38 38),(R Z5819 u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u57 Z2948 57),Z6917,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z691,Z4104,Z691,Z691⟩,⟨Z1506,Z5070,Z1506,Z1506⟩,⟨(R u44 Z2453 44),(R (R Z6172 u10 10) u74 74),(R u44 Z2453 44),(R u44 Z2453 44)⟩,⟨Z3183,Z7032,Z3183,Z3183⟩⟩,⟨⟨Z823,Z4412,Z823,Z823⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5300,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R (R Z2673 u36 36) u56 56),(R (R Z6498 u94 94) u99 99),(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,⟨Z3312,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z88,Z3633,(R Z7643 u99 99),Z88⟩,⟨(R u7 Z1154 7),(R Z4740 u8 8),(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨Z2148,Z5705,Z2148,Z2148⟩,⟨Z2839,Z6788,Z2839,Z2839⟩⟩,⟨⟨(R u27 Z518 27),Z3860,(R Z7789 u99 99),(R u27 Z518 27)⟩,⟨(R u91 Z1378 91),(R Z4886 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,(R Z5871 u56 56),Z2376,Z2376⟩,⟨(R u121 Z2980 121),Z6942,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u7 Z732 7),Z4183,(R u7 Z732 7),(R u7 Z732 7)⟩,⟨Z1522,(R Z5128 u36 36),Z1522,Z1522⟩,⟨(R Z2537 u81 81),(R (R (R Z6201 u10 10) u74 74) u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,⟨Z3233,(R (R Z7190 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨(R u82 (R Z930 u81 81) 82),Z4488,(R u82 (R Z930 u81 81) 82),(R u82 (R Z930 u81 81) 82)⟩,⟨(R Z1788 u36 36),(R (R Z5378 u36 36) u56 56),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2689,Z6566,Z2689,Z2689⟩,⟨Z3359,(R (R Z7292 u10 10) u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z173,Z3690,Z7673,Z173⟩,⟨Z1203,(R (R Z4789 u8 8) u36 36),Z1203,Z1203⟩,⟨(R (R Z2220 u99 99) u108 108),(R Z5758 u36 36),(R (R Z2220 u99 99) u108 108),(R (R Z2220 u99 99) u108 108)⟩,⟨Z2889,(R (R Z6848 u99 99) u104 104),Z2889,Z2889⟩⟩,⟨⟨Z582,Z3886,(R Z7814 u104 104),Z582⟩,⟨(R u27 Z1395 27),Z4930,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,(R Z5999 u104 104),Z2406,Z2406⟩,⟨Z3091,(R Z6990 u94 94),Z3091,Z3091⟩⟩,⟨⟨Z777,Z4268,Z777,Z777⟩,⟨(R u91 Z1590 91),(R Z5188 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u82 Z2577 82),(R (R Z6225 u10 10) u74 74),(R u82 Z2577 82),(R u82 Z2577 82)⟩,⟨Z3268,(R (R Z7234 u10 10) u74 74),Z3268,Z3268⟩⟩,⟨⟨Z995,Z4552,Z995,Z995⟩,⟨(R u101 Z1891 101),(R Z5466 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u101 Z2729 101),(R Z6609 u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3446,(R Z7367 u99 99),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3763,(R Z7737 u99 99),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1239,(R Z4838 u8 8),Z1239,Z1239⟩,⟨(R u37 Z2285 37),(R (R Z5779 u36 36) u56 56),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u121 Z2930 121),Z6879,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z654,(R Z4028 u8 8),Z654,Z654⟩,⟨(R u91 Z1427 91),(R Z5019 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u44 Z2436 44),Z6062,(R u44 Z2436 44),(R u44 Z2436 44)⟩,⟨(R u121 Z3143 121),(R Z7010 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z807,Z4336,Z807,Z807⟩,⟨Z1631,Z5251,Z1631,Z1631⟩,⟨Z2606,(R Z6319 u104 104),Z2606,Z2606⟩,⟨Z3296,(R (R Z7252 u10 10) u74 74),Z3296,Z3296⟩⟩,⟨⟨(R u82 Z1029 82),Z4616,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u37 Z1959 37),(R Z5550 u36 36),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z6714 u10 10) u74 74),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3539,Z7432,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3593,(R Z7463 u104 104),(R u65 Z32 65)⟩,⟨(R (R Z1117 u18 18) u21 21),Z4692,(R (R Z1117 u18 18) u21 21),(R (R Z1117 u18 18) u21 21)⟩,⟨Z2086,(R Z5665 u36 36),Z2086,Z2086⟩,⟨Z2806,(R (R Z6758 u10 10) u74 74),Z2806,Z2806⟩⟩,⟨⟨Z396,Z3824,(R (R Z7770 u99 99) u104 104),Z396⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4865 u8 8) u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2355 u38 38),(R Z5832 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u57 Z2952 57),(R Z6923 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z699,Z4120,Z699,Z699⟩,⟨Z1510,Z5089,Z1510,Z1510⟩,⟨Z2471,(R (R Z6185 u10 10) u74 74),Z2471,Z2471⟩,⟨Z3195,Z7036,Z3195,Z3195⟩⟩,⟨⟨Z827,(R Z4432 u36 36),Z827,Z827⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5309 u56 56),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2677,(R Z6528 u94 94),Z2677,Z2677⟩,⟨Z3316,(R (R Z7280 u10 10) u74 74),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3641,Z7648,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1168 7),(R (R Z4747 u8 8) u56 56),(R u7 Z1168 7),(R u7 Z1168 7)⟩,⟨(R (R Z2166 u74 74) u108 108),(R Z5714 u36 36),(R (R Z2166 u74 74) u108 108),(R (R Z2166 u74 74) u108 108)⟩,⟨Z2847,Z6823,Z2847,Z2847⟩⟩,⟨⟨(R u91 Z541 91),Z3866,(R Z7793 u99 99),(R u91 Z541 91)⟩,⟨(R u91 Z1382 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,(R (R Z5962 u10 10) u74 74),Z2380,Z2380⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6972,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z747,(R Z4216 u36 36),Z747,Z747⟩,⟨(R u27 Z1558 27),(R Z5138 u36 36),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2553,(R (R Z6210 u10 10) u74 74),Z2553,Z2553⟩,⟨Z3245,(R (R (R Z7194 u10 10) u74 74) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u82 (R Z934 u81 81) 82),Z4508,(R u82 (R Z934 u81 81) 82),(R u82 (R Z934 u81 81) 82)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u108 108),Z5398,(R (R (R Z1865 u99 99) u104 104) u108 108),(R (R (R Z1865 u99 99) u104 104) u108 108)⟩,⟨Z2693,(R (R Z6571 u99 99) u104 104),Z2693,Z2693⟩,⟨Z3376,(R Z7335 u104 104),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z184,Z3696,(R (R Z7688 u94 94) u99 99),Z184⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4800 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u44 Z2227 44),(R (R Z5764 u36 36) u56 56),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2896,(R Z6853 u99 99),Z2896,Z2896⟩⟩,⟨⟨Z608,(R Z3980 u8 8),Z7833,Z608⟩,⟨(R u27 Z1399 27),Z4986,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2416,Z6016,Z2416,Z2416⟩,⟨(R Z3101 u108 108),Z6996,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z783,Z4284,Z783,Z783⟩,⟨(R u91 Z1597 91),Z5211,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,(R Z6250 u94 94),Z2581,Z2581⟩,⟨Z3276,(R (R (R Z7238 u10 10) u74 74) u94 94),Z3276,Z3276⟩⟩,⟨⟨(R Z1010 u18 18),(R Z4568 u36 36),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z1896 101),Z5479,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u101 Z2738 101),(R Z6616 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3469,(R Z7374 u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z285,Z3783,(R Z7742 u104 104),Z285⟩,⟨Z1243,(R (R Z4845 u8 8) u56 56),Z1243,Z1243⟩,⟨(R u101 Z2310 101),(R (R Z5784 u36 36) u56 56),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2934 121),(R (R Z6902 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z669 u69 69),(R Z4040 u8 8),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1447,Z5023,Z1447,Z1447⟩,⟨(R u44 Z2440 44),(R Z6068 u99 99),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3158,(R Z7014 u104 104),Z3158,Z3158⟩⟩,⟨⟨Z811,(R Z4355 u56 56),Z811,Z811⟩,⟨Z1651,(R Z5264 u56 56),Z1651,Z1651⟩,⟨Z2627,Z6333,Z2627,Z2627⟩,⟨Z3300,(R (R Z7256 u10 10) u74 74),Z3300,Z3300⟩⟩,⟨⟨Z1033,Z4632,Z1033,Z1033⟩,⟨(R u37 Z1969 37),Z5591,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2784,(R Z6720 u94 94),Z2784,Z2784⟩,⟨Z3545,(R Z7444 u99 99),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3602,Z7477,(R u1 Z39 1)⟩,⟨(R u85 (R u82 Z1127 82) 85),Z4708,(R u85 (R u82 Z1127 82) 85),(R u85 (R u82 Z1127 82) 85)⟩,⟨(R u121 Z2106 121),Z5677,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z2827 u56 56),(R (R Z6762 u10 10) u74 74),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),Z3835,(R (R Z7774 u99 99) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨(R Z1329 u18 18),(R Z4869 u8 8),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨Z2365,(R Z5848 u56 56),Z2365,Z2365⟩,⟨(R u57 Z2956 57),Z6928,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4148,(R (R Z720 u74 74) u94 94),(R (R Z720 u74 74) u94 94)⟩,⟨Z1514,(R Z5105 u36 36),Z1514,Z1514⟩,⟨(R Z2485 u104 104),(R (R (R Z6189 u10 10) u74 74) u94 94),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3205,(R (R Z7178 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨(R u82 Z921 82),Z4452,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1752,Z5347,Z1752,Z1752⟩,⟨Z2681,(R Z6538 u104 104),Z2681,Z2681⟩,⟨Z3326,(R (R Z7284 u10 10) u74 74),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),Z3647,(R Z7654 u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u85 Z1178 85),(R (R Z4764 u8 8) u56 56),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2170,(R Z5734 u56 56),Z2170,Z2170⟩,⟨Z2853,(R (R Z6830 u94 94) u99 99),Z2853,Z2853⟩⟩,⟨⟨(R u91 Z550 91),Z3875,(R Z7804 u104 104),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z4902 u8 8),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,Z5969,Z2389,Z2389⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6977,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z760,(R Z4239 u56 56),Z760,Z760⟩,⟨(R u27 Z1565 27),(R Z5156 u36 36),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R Z2564 u18 18),(R (R Z6217 u10 10) u74 74),(R Z2564 u18 18),(R Z2564 u18 18)⟩,⟨Z3258,(R (R Z7199 u10 10) u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u27 Z954 27),Z4524,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u108 108),Z5431,(R (R (R Z1869 u99 99) u104 104) u108 108),(R (R (R Z1869 u99 99) u104 104) u108 108)⟩,⟨Z2698,(R Z6580 u99 99),Z2698,Z2698⟩,⟨Z3384,(R (R Z7344 u94 94) u99 99),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z188,Z3743,(R Z7694 u94 94),Z188⟩,⟨Z1231,(R (R Z4809 u8 8) u56 56),Z1231,Z1231⟩,⟨(R u44 Z2235 44),(R (R Z5770 u36 36) u56 56),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2906 u104 104),(R Z6858 u104 104),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),(R Z3996 u8 8),Z7838,(R (R Z615 u74 74) u108 108)⟩,⟨(R u27 Z1403 27),Z4997,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2427,Z6028,Z2427,Z2427⟩,⟨(R u57 Z3106 57),Z7000,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z793,(R Z4300 u56 56),Z793,Z793⟩,⟨Z1617,Z5221,Z1617,Z1617⟩,⟨(R u82 Z2585 82),Z6270,(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨(R Z3285 u56 56),(R (R (R Z7243 u10 10) u74 74) u94 94),(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨(R Z1015 u18 18),(R Z4584 u36 36),(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5490 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z6625 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨Z3508,Z7393,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3789,(R Z7746 u104 104),(R Z295 u69 69)⟩,⟨Z1247,(R Z4850 u8 8),Z1247,Z1247⟩,⟨(R u101 Z2317 101),Z5789,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2940 121),(R (R (R Z6908 u10 10) u74 74) u99 99),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z674,Z4060,Z674,Z674⟩,⟨(R u85 Z1487 85),Z5033,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2445,Z6081,Z2445,Z2445⟩,⟨Z3172,Z7024,Z3172,Z3172⟩⟩,⟨⟨Z815,Z4372,Z815,Z815⟩,⟨(R Z1655 u94 94),Z5282,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R Z2645 u99 99),Z6454,(R Z2645 u99 99),(R Z2645 u99 99)⟩,⟨Z3304,(R (R (R Z7261 u10 10) u74 74) u99 99),Z3304,Z3304⟩⟩,⟨⟨(R u85 Z1070 85),Z4648,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 (R u7 Z1973 7) 37),Z5600,(R u37 (R u7 Z1973 7) 37),(R u37 (R u7 Z1973 7) 37)⟩,⟨Z2793,Z6726,Z2793,Z2793⟩,⟨Z3563,Z7449,Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3572,(R Z7455 u99 99),(R u1 Z11 1)⟩,⟨(R u85 (R (R Z1093 u69 69) u81 81) 85),Z4664,(R u85 (R (R Z1093 u69 69) u81 81) 85),(R u85 (R (R Z1093 u69 69) u81 81) 85)⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R Z5613 u36 36) u56 56),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨Z2798,(R (R Z6748 u10 10) u74 74),Z2798,Z2798⟩⟩,⟨⟨(R (R u7 (R Z322 u5 5) 7) u8 8),Z3811,Z7759,(R (R u7 (R Z322 u5 5) 7) u8 8)⟩,⟨Z1252,(R Z4858 u8 8),Z1252,Z1252⟩,⟨Z2342,(R Z5803 u56 56),Z2342,Z2342⟩,⟨(R u121 Z2945 121),(R (R Z6914 u10 10) u74 74),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z685,Z4092,Z685,Z685⟩,⟨Z1503,(R Z5051 u56 56),Z1503,Z1503⟩,⟨Z2450,Z6098,Z2450,Z2450⟩,⟨Z3179,Z7029,Z3179,Z3179⟩⟩,⟨⟨Z820,Z4400,Z820,Z820⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5295,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2656,(R Z6494 u94 94),Z2656,Z2656⟩,⟨Z3309,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3619,Z7486,(R u82 (R u65 Z67 65) 82)⟩,⟨Z1137,Z4728,Z1137,Z1137⟩,⟨(R u44 Z2129 44),(R Z5694 u56 56),(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨Z2834,Z6777,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R Z7785 u99 99),(R u65 Z450 65)⟩,⟨(R u27 Z1365 27),(R (R Z4879 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2370,(R Z5863 u56 56),Z2370,Z2370⟩,⟨(R u121 Z2977 121),(R Z6938 u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u7 Z726 7),Z4172,(R u7 Z726 7),(R u7 Z726 7)⟩,⟨Z1519,Z5122,Z1519,Z1519⟩,⟨(R u121 Z2516 121),(R (R Z6196 u10 10) u74 74),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R Z3210 u94 94),(R (R Z7184 u10 10) u74 74),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u82 Z927 82),Z4472,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨Z1763,Z5360,Z1763,Z1763⟩,⟨Z2686,Z6556,Z2686,Z2686⟩,⟨Z3351,(R (R Z7289 u10 10) u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3665,(R Z7662 u104 104),(R (R Z166 u8 8) u36 36)⟩,⟨(R Z1199 u71 71),(R Z4772 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2209,(R Z5748 u56 56),Z2209,Z2209⟩,⟨Z2858,(R Z6840 u104 104),Z2858,Z2858⟩⟩,⟨⟨Z560,Z3882,(R Z7809 u104 104),Z560⟩,⟨(R u91 Z1392 91),Z4914,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2401,(R Z5994 u99 99),Z2401,Z2401⟩,⟨(R u44 Z3069 44),(R (R Z6983 u94 94) u99 99),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R Z774 u71 71),Z4256,(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R u91 Z1584 91),Z5180,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u82 Z2571 82),(R (R Z6222 u10 10) u74 74),(R u82 Z2571 82),(R u82 Z2571 82)⟩,⟨Z3264,(R (R (R Z7230 u10 10) u74 74) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u91 Z982 91),(R Z4540 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5462,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u37 Z2708 37),(R Z6600 u99 99),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3437,Z7358,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z193,Z3750,(R (R Z7703 u94 94) u99 99),Z193⟩,⟨Z1236,(R (R Z4828 u8 8) u36 36),Z1236,Z1236⟩,⟨Z2276,(R (R Z5775 u36 36) u56 56),Z2276,Z2276⟩,⟨(R u57 Z2916 57),Z6871,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z640 u5 5),(R Z4016 u8 8),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1424 91),(R Z5016 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2433,Z6054,Z2433,Z2433⟩,⟨(R u121 Z3137 121),(R Z7006 u99 99),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z804,Z4324,Z804,Z804⟩,⟨Z1627,(R Z5243 u56 56),Z1627,Z1627⟩,⟨Z2595,(R Z6313 u99 99),Z2595,Z2595⟩,⟨Z3293,(R (R (R Z7248 u10 10) u74 74) u99 99),Z3293,Z3293⟩⟩,⟨⟨(R u82 Z1026 82),Z4604,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u101 Z1940 101),Z5516,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2771,Z6695,Z2771,Z2771⟩,⟨Z3531,Z7429,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3579,(R Z7459 u99 99),(R u65 Z23 65)⟩,⟨Z1110,(R Z4680 u56 56),Z1110,Z1110⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z5644,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨Z2803,(R (R Z6754 u10 10) u74 74),Z2803,Z2803⟩⟩,⟨⟨Z390,Z3817,Z7764,Z390⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z4862 u8 8) u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2351 u38 38),Z5820,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z2949 57),Z6920,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z692 u10 10),(R Z4108 u56 56),(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1507,(R Z5078 u36 36),Z1507,Z1507⟩,⟨Z2455,(R (R Z6173 u10 10) u74 74),Z2455,Z2455⟩,⟨Z3186,Z7033,Z3186,Z3186⟩⟩,⟨⟨Z824,Z4416,Z824,Z824⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5301,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2674,(R (R Z6500 u94 94) u99 99),Z2674,Z2674⟩,⟨Z3313,(R (R (R Z7271 u10 10) u74 74) u104 104),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3635,(R Z7644 u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1156 7),(R (R Z4741 u8 8) u36 36),(R u7 Z1156 7),(R u7 Z1156 7)⟩,⟨Z2160,(R Z5708 u36 36),Z2160,Z2160⟩,⟨Z2840,Z6791,Z2840,Z2840⟩⟩,⟨⟨(R u27 Z522 27),Z3861,(R Z7790 u99 99),(R u27 Z522 27)⟩,⟨(R u91 Z1379 91),(R Z4887 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,(R (R Z5886 u10 10) u74 74),Z2377,Z2377⟩,⟨(R u121 Z2981 121),Z6943,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u7 Z733 7),Z4184,(R u7 Z733 7),(R u7 Z733 7)⟩,⟨Z1524,Z5131,Z1524,Z1524⟩,⟨Z2541,(R (R (R Z6202 u10 10) u74 74) u104 104),Z2541,Z2541⟩,⟨Z3234,(R (R (R Z7191 u10 10) u74 74) u94 94),Z3234,Z3234⟩⟩,⟨⟨(R u82 (R Z931 u81 81) 82),Z4496,(R u82 (R Z931 u81 81) 82),(R u82 (R Z931 u81 81) 82)⟩,⟨(R Z1789 u36 36),(R Z5379 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2690,Z6568,Z2690,Z2690⟩,⟨Z3372,(R Z7296 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z174,Z3691,Z7674,Z174⟩,⟨Z1206,(R Z4790 u8 8),Z1206,Z1206⟩,⟨(R (R Z2221 u99 99) u108 108),(R Z5760 u36 36),(R (R Z2221 u99 99) u108 108),(R (R Z2221 u99 99) u108 108)⟩,⟨Z2890,(R Z6850 u99 99),Z2890,Z2890⟩⟩,⟨⟨(R u44 Z583 44),Z3890,(R Z7815 u104 104),(R u44 Z583 44)⟩,⟨(R u27 Z1396 27),Z4935,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z6005,Z2411,Z2411⟩,⟨Z3096,(R Z6992 u99 99),Z3096,Z3096⟩⟩,⟨⟨Z778,Z4272,Z778,Z778⟩,⟨(R u91 Z1591 91),Z5199,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2578,(R (R Z6226 u10 10) u74 74),Z2578,Z2578⟩,⟨Z3270,(R (R Z7235 u10 10) u74 74),Z3270,Z3270⟩⟩,⟨⟨Z999,(R Z4556 u36 36),Z999,Z999⟩,⟨(R u101 Z1892 101),(R (R Z5469 u36 36) u56 56),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u101 Z2732 101),(R Z6610 u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3456,(R Z7369 u99 99),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3775,(R Z7738 u99 99),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1240,(R (R Z4839 u8 8) u36 36),Z1240,Z1240⟩,⟨(R u37 Z2291 37),(R Z5780 u36 36),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 Z2931 121),Z6882,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4032 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1428 91),(R Z5020 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2437,(R Z6065 u99 99),Z2437,Z2437⟩,⟨(R u121 Z3144 121),(R Z7011 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z808,Z4340,Z808,Z808⟩,⟨Z1640,Z5252,Z1640,Z1640⟩,⟨Z2616,(R Z6320 u104 104),Z2616,Z2616⟩,⟨Z3297,(R (R Z7253 u10 10) u74 74),Z3297,Z3297⟩⟩,⟨⟨(R u82 Z1030 82),Z4620,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u37 Z1960 37),Z5567,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R (R Z2779 u38 38) u56 56),Z6715,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3540,(R Z7434 u94 94),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3595,(R Z7467 u104 104),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R u85 (R u82 Z1122 82) 85),(R Z4696 u56 56),(R u85 (R u82 Z1122 82) 85),(R u85 (R u82 Z1122 82) 85)⟩,⟨(R u121 Z2093 121),(R (R Z5668 u36 36) u56 56),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2819,(R (R Z6759 u10 10) u74 74),Z2819,Z2819⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),Z3825,(R (R Z7771 u99 99) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4866 u8 8) u36 36),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2358,(R Z5833 u56 56),Z2358,Z2358⟩,⟨(R u57 Z2953 57),(R Z6924 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z701,Z4124,Z701,Z701⟩,⟨Z1511,Z5090,Z1511,Z1511⟩,⟨Z2477,(R (R Z6186 u10 10) u74 74),Z2477,Z2477⟩,⟨Z3196,(R (R Z7173 u10 10) u74 74),Z3196,Z3196⟩⟩,⟨⟨Z828,Z4436,Z828,Z828⟩,⟨(R (R Z1734 u36 36) u38 38),Z5310,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2678,(R Z6533 u99 99),Z2678,Z2678⟩,⟨Z3317,(R (R Z7281 u10 10) u74 74),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3642,Z7649,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1170 u21 21),(R Z4757 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R (R Z2167 u74 74) u108 108),(R Z5716 u36 36),(R (R Z2167 u74 74) u108 108),(R (R Z2167 u74 74) u108 108)⟩,⟨Z2849,Z6824,Z2849,Z2849⟩⟩,⟨⟨(R u91 Z544 91),Z3868,(R Z7794 u99 99),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,Z5965,Z2381,Z2381⟩,⟨(R u57 (R u27 Z3012 27) 57),(R Z6973 u99 99),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z751,Z4224,Z751,Z751⟩,⟨(R u27 Z1559 27),(R (R Z5153 u36 36) u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2558,(R (R Z6211 u10 10) u74 74),Z2558,Z2558⟩,⟨Z3246,(R (R Z7196 u10 10) u74 74),Z3246,Z3246⟩⟩,⟨⟨Z936,Z4512,Z936,Z936⟩,⟨(R (R (R Z1866 u99 99) u104 104) u108 108),(R Z5408 u56 56),(R (R (R Z1866 u99 99) u104 104) u108 108),(R (R (R Z1866 u99 99) u104 104) u108 108)⟩,⟨Z2694,(R (R Z6572 u99 99) u104 104),Z2694,Z2694⟩,⟨Z3378,Z7339,Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z185,Z3699,(R Z7691 u94 94),Z185⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4801 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u44 Z2229 44),(R Z5765 u36 36),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2898,(R Z6854 u99 99),Z2898,Z2898⟩⟩,⟨⟨(R Z612 u74 74),(R Z3984 u8 8),Z7835,(R Z612 u74 74)⟩,⟨(R u27 Z1400 27),Z4988,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2417,Z6018,Z2417,Z2417⟩,⟨(R Z3102 u108 108),Z6997,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z784,Z4288,Z784,Z784⟩,⟨(R u91 Z1598 91),Z5214,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u82 Z2582 82),(R Z6258 u99 99),(R u82 Z2582 82),(R u82 Z2582 82)⟩,⟨Z3277,(R (R (R (R Z7239 u10 10) u74 74) u94 94) u99 99),Z3277,Z3277⟩⟩,⟨⟨(R Z1011 u18 18),(R Z4572 u36 36),(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u101 Z1898 101),Z5481,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u101 Z2740 101),(R Z6620 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,(R Z7376 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z287,Z3784,(R Z7743 u104 104),Z287⟩,⟨Z1244,(R Z4846 u8 8),Z1244,Z1244⟩,⟨(R u101 Z2311 101),(R (R Z5785 u36 36) u56 56),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2935 121),(R (R Z6905 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4044 u8 8),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1469 u21 21),Z5026,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u44 Z2441 44),(R Z6070 u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3160,(R Z7015 u104 104),Z3160,Z3160⟩⟩,⟨⟨Z812,(R Z4356 u56 56),Z812,Z812⟩,⟨Z1652,(R Z5270 u36 36),Z1652,Z1652⟩,⟨(R Z2641 u99 99),Z6341,(R Z2641 u99 99),(R Z2641 u99 99)⟩,⟨Z3301,(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),Z3301,Z3301⟩⟩,⟨⟨Z1034,(R Z4636 u56 56),Z1034,Z1034⟩,⟨(R u37 Z1970 37),Z5592,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2790,(R Z6722 u99 99),Z2790,Z2790⟩,⟨Z3546,(R Z7445 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3603,Z7478,(R u1 Z42 1)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R Z4712 u56 56),(R u85 (R u82 Z1128 82) 85),(R u85 (R u82 Z1128 82) 85)⟩,⟨Z2112,Z5688,Z2112,Z2112⟩,⟨(R Z2829 u56 56),(R (R Z6763 u10 10) u74 74),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R Z405 u104 104),Z3837,(R (R Z7775 u99 99) u104 104),(R Z405 u104 104)⟩,⟨(R Z1330 u10 10),(R (R Z4872 u8 8) u56 56),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2366,(R Z5849 u56 56),Z2366,Z2366⟩,⟨(R u121 Z2973 121),Z6929,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),(R Z4152 u36 36),(R (R Z722 u74 74) u94 94),(R (R Z722 u74 74) u94 94)⟩,⟨Z1515,Z5115,Z1515,Z1515⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z6190 u10 10) u74 74) u94 94),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,⟨(R Z3206 u94 94),(R (R (R Z7179 u10 10) u74 74) u99 99),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u82 Z922 82),(R Z4456 u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨Z1758,(R Z5348 u56 56),Z1758,Z1758⟩,⟨Z2682,(R Z6539 u104 104),Z2682,Z2682⟩,⟨Z3327,(R (R Z7285 u10 10) u74 74),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z141,Z3649,(R Z7655 u99 99),Z141⟩,⟨Z1181,(R Z4765 u8 8),Z1181,Z1181⟩,⟨(R u44 Z2172 44),Z5735,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2854,(R Z6833 u94 94),Z2854,Z2854⟩⟩,⟨⟨(R u91 Z554 91),Z3876,(R Z7805 u104 104),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),(R Z4903 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,Z5982,Z2392,Z2392⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6978,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z763,(R Z4240 u56 56),Z763,Z763⟩,⟨(R u27 Z1570 27),Z5165,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R Z2565 u18 18),(R (R Z6218 u10 10) u74 74),(R Z2565 u18 18),(R Z2565 u18 18)⟩,⟨Z3259,(R (R Z7200 u10 10) u74 74),Z3259,Z3259⟩⟩,⟨⟨(R u91 Z967 91),Z4528,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5432,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2699,(R Z6584 u99 99),Z2699,Z2699⟩,⟨Z3385,(R Z7347 u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z189,Z3745,(R Z7695 u94 94),Z189⟩,⟨Z1232,(R (R Z4816 u8 8) u36 36),Z1232,Z1232⟩,⟨(R u44 Z2236 44),(R Z5771 u36 36),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2908 u104 104),(R Z6860 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z4000 u8 8),Z7840,(R (R Z617 u74 74) u108 108)⟩,⟨(R u27 Z1404 27),Z4999,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2429,(R (R Z6034 u10 10) u74 74),Z2429,Z2429⟩,⟨(R u57 Z3112 57),(R (R Z7001 u99 99) u104 104),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z796,Z4304,Z796,Z796⟩,⟨Z1620,(R Z5231 u56 56),Z1620,Z1620⟩,⟨(R u82 Z2586 82),Z6274,(R u82 Z2586 82),(R u82 Z2586 82)⟩,⟨(R Z3288 u56 56),(R (R (R Z7244 u10 10) u74 74) u94 94),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R u82 Z1016 82),(R Z4588 u36 36),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u101 Z1936 101),Z5493,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨Z2753,(R Z6626 u104 104),Z2753,Z2753⟩,⟨Z3509,Z7424,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3791,(R Z7747 u104 104),(R Z296 u69 69)⟩,⟨Z1248,(R Z4852 u8 8),Z1248,Z1248⟩,⟨(R u101 Z2320 101),Z5790,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2941 121),(R (R (R Z6909 u10 10) u74 74) u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z675,Z4064,Z675,Z675⟩,⟨(R u85 Z1493 85),Z5037,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u44 Z2446 44),Z6082,(R u44 Z2446 44),(R u44 Z2446 44)⟩,⟨Z3173,Z7025,Z3173,Z3173⟩⟩,⟨⟨Z816,Z4376,Z816,Z816⟩,⟨(R Z1656 u94 94),Z5285,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2646 u99 99),(R Z6458 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3305,(R (R (R Z7262 u10 10) u74 74) u99 99),Z3305,Z3305⟩⟩,⟨⟨(R u85 Z1072 85),Z4652,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u37 (R u7 Z1974 7) 37),Z5606,(R u37 (R u7 Z1974 7) 37),(R u37 (R u7 Z1974 7) 37)⟩,⟨Z2794,Z6727,Z2794,Z2794⟩,⟨Z3564,Z7450,Z3564,Z3564⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35539 ok35539)
