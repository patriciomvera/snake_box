import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s31057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195229) (lf 57349) (lf 57349)) (node (lf 10920940896786848227366) (lf 1135032463510175844) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 14698569875) (lf 9150620975343705309214) (lf 14698569875) (lf 14698569875)) (node (lf 9298226494919463764140) (lf 130857453863016) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 918828891648401546) (lf 107214464483380) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751766673) (lf 1116988374764159022) (lf 106114751766673) (lf 106114751766673)) (node (lf 68725987057693) (lf 9150620987438333214772) (lf 68725987057693) (lf 68725987057693)) (node (lf 16443547861) (lf 9445777908613570691140) (lf 16443547861) (lf 16443547861))) (node (node (lf 50031738740763) (lf 963857191004717086) (lf 50031738740763) (lf 50031738740763)) (node (lf 8523341871) (lf 1080956279746527256) (lf 8523341871) (lf 8523341871)) (node (lf 141302345474209) (lf 107761266884616) (lf 141302345474209) (lf 141302345474209)) (lf 141304358756543)) (node (node (lf 88521357631633) (lf 1026926277485690944) (lf 88521357631633) (lf 88521357631633)) (node (lf 8486466154191170060422) (lf 8264952078723155656732) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1621353597059760168) (lf 8560289126291302236172) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3162395))) (node (node (node (lf 1335443) (lf 3178861) (lf 1335443) (lf 1335443)) (node (lf 8560118009301034123400) (lf 1144052856904466556) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839151175) (lf 1144024267790204968) (lf 5839151175) (lf 5839151175)) (node (lf 9372026984762366017710) (lf 8117360113933724549152) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10403111059) (lf 16107307147) (lf 10403111059) (lf 10403111059)) (node (lf 16443187381) (lf 117661167124566) (lf 16443187381) (lf 16443187381)) (node (lf 9298167940976811344028) (lf 1080987068756918336) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 8523849851)) (node (node (lf 51129237069837) (lf 954870334661230632) (lf 51129237069837) (lf 51129237069837)) (node (lf 11806492703664705568816) (lf 1008916277895102488) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (lf 70926889590881)) (node (node (lf 123705863905425) (lf 123158725681248) (lf 123705863905425) (lf 123705863905425)) (node (lf 1695949) (lf 8412670146501176623132) (lf 1695949) (lf 1695949)) (node (lf 136904835899593) (lf 107762877497376) (lf 136904835899593) (lf 136904835899593)) (lf 3309867))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 3288719399) (lf 1026906486611935260) (lf 3288719399) (lf 3288719399)) (node (lf 8120885273) (lf 9298023798844391161900) (lf 8120885273) (lf 8120885273)) (node (lf 1085498367919587504) (lf 9445732852826087604256) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 116560313417880) (lf 963877532842246168) (lf 116560313417880) (lf 116560313417880)) (node (lf 4362543145) (lf 1026943870007279712) (lf 4362543145) (lf 4362543145)) (node (lf 123710025162911) (lf 131956697792612) (lf 123710025162911) (lf 123710025162911)) (lf 9372081034554964132026)) (node (node (lf 34636831121435) (lf 1116999921515298860) (lf 34636831121435) (lf 34636831121435)) (node (lf 565315) (lf 7895918118056491204636) (lf 565315) (lf 565315)) (node (lf 15369789637) (lf 130851279847436) (lf 15369789637) (lf 15369789637)) (lf 141304224751857)) (node (node (lf 15369314467) (lf 1117009268907638868) (lf 15369314467) (lf 15369314467)) (node (lf 15906480325) (lf 9371972895929856196636) (lf 15906480325) (lf 15906480325)) (node (lf 909419) (lf 140749300564016) (lf 909419) (lf 909419)) (lf 3522871))) (node (node (node (lf 756688309946753158) (lf 3277185) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 35737416605737) (lf 1035920282936459304) (lf 35737416605737) (lf 35737416605737)) (node (lf 6376087579) (lf 8264979110216524578862) (lf 6376087579) (lf 6376087579)) (node (lf 8121131109) (lf 130855037943876) (lf 8121131109) (lf 8121131109))) (node (node (lf 1677910025) (lf 954848892238331932) (lf 1677910025) (lf 1677910025)) (node (lf 9150449853405299277976) (lf 7084252369413516525592) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010329693) (lf 9372081019704308629600) (lf 70925010329693) (lf 70925010329693)) (lf 141304224653533)) (node (node (lf 999903581619609754) (lf 131954483036212) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 1026932878649893058) (lf 6862963500321660567580) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 131407277777123) (lf 107761535320076) (lf 131407277777123) (lf 131407277777123)) (lf 3195139)) (node (node (lf 6912598055) (lf 1035951072684589152) (lf 6912598055) (lf 6912598055)) (node (lf 130856783569094) (lf 8264952079822667284510) (lf 130856783569094) (lf 130856783569094)) (node (lf 132507057873069) (lf 120959567364166) (lf 132507057873069) (lf 132507057873069)) (lf 3342661)))) (node (node (node (node (lf 155655) (lf 3318163) (lf 155655) (lf 155655)) (node (lf 11879653543) (lf 1135033563021803622) (lf 11879653543) (lf 11879653543)) (node (lf 5704933445) (lf 900815594260381736) (lf 5704933445) (lf 5704933445)) (node (lf 13503584176538450182222) (lf 140753461313646) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 97317584773261) (lf 107215269789760) (lf 97317584773261) (lf 97317584773261)) (node (lf 132504104607913) (lf 109963646206010) (lf 132504104607913) (lf 132504104607913)) (node (lf 12839492374438441861148) (lf 9150539925943575281722) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2039929) (lf 8781650099156684619868) (lf 2039929) (lf 2039929))) (node (node (lf 120407194837147) (lf 131954482855966) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953575583) (lf 7896017195049270280216) (lf 12953575583) (lf 12953575583)) (node (lf 140752589668512) (lf 127552476479496) (lf 140752589668512) (lf 140752589668512)) (lf 1153061709118554334)) (node (node (lf 106113677910169) (lf 131954280783936) (lf 106113677910169) (lf 106113677910169)) (node (lf 128106595147913) (lf 7822257242551085383708) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835916005) (lf 87971265249306) (lf 136904835916005) (lf 136904835916005)) (lf 3359007))) (node (node (node (lf 872488965) (lf 3211631) (lf 872488965) (lf 872488965)) (node (lf 1342130966965354530) (lf 1008889889079164952) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 118211661586583) (lf 9298167911833444024360) (lf 118211661586583) (lf 118211661586583)) (node (lf 9372022478413690945710) (lf 8781442900588476366880) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14295441555) (lf 136352529252472) (lf 14295441555) (lf 14295441555)) (node (lf 1564857) (lf 16107765904) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 1117024661869101120) (lf 1826911) (lf 1826911)) (lf 8523833435)) (node (node (lf 10805813403) (lf 131954482937896) (lf 10805813403) (lf 10805813403)) (node (lf 141300197744817) (lf 8265096191712208519192) (lf 141300197744817) (lf 141300197744817)) (node (lf 59930430971973) (lf 9445723832432693313544) (lf 59930430971973) (lf 59930430971973)) (lf 14167680482238421467232)) (node (node (lf 8264866511433774596240) (lf 16107765899) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1679499) (lf 9371900838335818137628) (lf 1679499) (lf 1679499)) (node (lf 136905372803241) (lf 127554087092256) (lf 136905372803241) (lf 136905372803241)) (lf 3309873))) (node (node (node (lf 1188963496369373188) (lf 3187075) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 131403519221927) (lf 1134992877669023772) (lf 131403519221927) (lf 131403519221927)) (node (lf 8120967193) (lf 9371909854331165917228) (lf 8120967193) (lf 8120967193)) (node (lf 958563) (lf 129754184122416) (lf 958563) (lf 958563))) (node (node (lf 5838725143) (lf 1026927927625547800) (lf 5838725143) (lf 5838725143)) (node (lf 8120639529) (lf 1135030261064368224) (lf 8120639529) (lf 8120639529)) (node (lf 122610245099679) (lf 1135043458961997944) (lf 122610245099679) (lf 122610245099679)) (lf 70926889492573)) (node (node (lf 86441664369572614550798358) (lf 109964250431534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1614019) (lf 9150296715071022415900) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 8117261023746805940236) (lf 15638241477) (lf 15638241477)) (lf 141304224686273)) (node (node (lf 12148121769) (lf 1008923977362178134) (lf 12148121769) (lf 12148121769)) (node (lf 15906480269) (lf 1117024659453181980) (lf 15906480269) (lf 15906480269)) (node (lf 16846266603) (lf 1818718) (lf 16846266603) (lf 16846266603)) (lf 3506491))) (node (node (node (lf 900812294652559497) (lf 85771571781660) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1369129474381414440) (lf 1144006673993547816) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14832853147) (lf 1144024268192858158) (lf 14832853147) (lf 14832853147)) (node (lf 8389566549) (lf 130855172161606) (lf 8389566549) (lf 8389566549))) (node (node (lf 10805780631) (lf 1008892087766876188) (lf 10805780631) (lf 10805780631)) (node (lf 12752216218) (lf 9150287705672744402968) (lf 12752216218) (lf 12752216218)) (node (lf 6510338081) (lf 1117024664419237990) (lf 6510338081) (lf 6510338081)) (lf 1153060609606910172)) (node (node (lf 18144022470681) (lf 109964250529850) (lf 18144022470681) (lf 18144022470681)) (node (lf 12027736550504854511682) (lf 8412490002516081475612) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131407143526599) (lf 127552744914956) (lf 131407143526599) (lf 131407143526599)) (lf 3547567)) (node (node (lf 15503532199) (lf 1117015862219309152) (lf 15503532199) (lf 15503532199)) (node (lf 22549364814) (lf 8264979101420431556638) (lf 22549364814) (lf 22549364814)) (node (lf 132507057823949) (lf 130855172161606) (lf 132507057823949) (lf 132507057823949)) (lf 3162443)))) (node (node (node (node (lf 9518817198302440767492) (lf 3457381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12416589993) (lf 138554572824700) (lf 12416589993) (lf 12416589993)) (node (lf 14832804051) (lf 7822257249148155150376) (lf 14832804051) (lf 14832804051)) (node (lf 132507192090855) (lf 8117360110635189665818) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 96766755176584) (lf 116561319952468) (lf 96766755176584) (lf 96766755176584)) (node (lf 8855234388183685070992) (lf 1116994971833925690) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709890928845) (lf 9150593969139103825978) (lf 123709890928845) (lf 123709890928845)) (node (lf 141303956283625) (lf 8781713149551467921500) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 6862900449933387776138) (lf 1144001176099864606) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325179) (lf 7896044216647034552344) (lf 17114325179) (lf 17114325179)) (node (lf 7181475939) (lf 84671522357256) (lf 7181475939) (lf 7181475939)) (lf 1148555359906676926)) (node (node (lf 123708011454623) (lf 1135012668542779456) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044945627757707400) (lf 8265006121918684200988) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404873) (lf 120956614574106) (lf 132506789404873) (lf 132506789404873)) (lf 3326241))) (node (node (node (lf 1543577607) (lf 3359091) (lf 1543577607) (lf 1543577607)) (node (lf 7315234829) (lf 783712106733486108) (lf 7315234829) (lf 7315234829)) (node (lf 118211594469526) (lf 1080990365681238056) (lf 118211594469526) (lf 118211594469526)) (node (lf 141303419363561) (lf 122056528871456) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12147990681) (lf 139651064135806) (lf 12147990681) (lf 12147990681)) (node (lf 1564823) (lf 1008922874427998292) (lf 1564823) (lf 1564823)) (node (lf 69825498701855) (lf 131955624050772) (lf 69825498701855) (lf 69825498701855)) (lf 16980599019)) (node (node (lf 121506572230797) (lf 878297596391964716) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197695649) (lf 8412724187497681911832) (lf 141300197695649) (lf 141300197695649)) (node (lf 13134568226422340206660) (lf 96766418878476) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 141304359002337)) (node (node (lf 8265006124671490523280) (lf 138551888011388) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1695883) (lf 8412724189696705167388) (lf 1695883) (lf 1695883)) (node (lf 8855486620552901755048) (lf 1441840) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3473717))) (node (node (node (lf 84122371432583) (lf 3416479) (lf 84122371432583) (lf 84122371432583)) (node (lf 130853696299174) (lf 1008893187614048286) (lf 130853696299174) (lf 130853696299174)) (node (lf 1549304248956256280) (lf 9371954890327439704108) (lf 1549304248956256280) (lf 1549304248956256280)) (node (lf 2007267) (lf 8707755012281399296048) (lf 2007267) (lf 2007267))) (node (node (lf 14429659287) (lf 131954482806808) (lf 14429659287) (lf 14429659287)) (node (lf 12416622745) (lf 131956831551590) (lf 12416622745) (lf 12416622745)) (node (lf 9371954918371161194702) (lf 9150593983432754987092) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 14020102025499227619420)) (node (node (lf 122606352326811) (lf 131954482987054) (lf 122606352326811) (lf 122606352326811)) (node (lf 1613893) (lf 900812294920142876) (lf 1613893) (lf 1613893)) (node (lf 16443547845) (lf 7231844329804901122060) (lf 16443547845) (lf 16443547845)) (lf 141303956119745)) (node (node (lf 98967590600866) (lf 1117010368419266646) (lf 98967590600866) (lf 98967590600866)) (node (lf 778319) (lf 9372062967922403770396) (lf 778319) (lf 778319)) (node (lf 1941613) (lf 2097280) (lf 1941613) (lf 1941613)) (lf 3440961))) (node (node (node (lf 147336437276676) (lf 92368641548328) (lf 147336437276676) (lf 147336437276676)) (node (lf 106114751783081) (lf 131952939237420) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698569883) (lf 9298167915131978907694) (lf 14698569883) (lf 14698569883)) (node (lf 7852433461) (lf 129757942218856) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416458905) (lf 131954482839580) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 8264852997332330070040) (lf 1564735) (lf 1564735)) (node (lf 6510321697) (lf 1144052859924365436) (lf 6510321697) (lf 6510321697)) (lf 70927023726687)) (node (node (lf 53328528793625) (lf 1116999922454822970) (lf 53328528793625) (lf 53328528793625)) (node (lf 127007486189767) (lf 9371720694350722990108) (lf 127007486189767) (lf 127007486189767)) (node (lf 1044962122311188646) (lf 8560172032700990390284) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 3326217)) (node (node (lf 15503581351) (lf 1135030264486920288) (lf 15503581351) (lf 15503581351)) (node (lf 6107603027) (lf 9150539910550412492830) (lf 6107603027) (lf 6107603027)) (node (lf 132507057627309) (lf 129757136912476) (lf 132507057627309) (lf 132507057627309)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3457383) (lf 1597575) (lf 1597575)) (node (lf 15637881001) (lf 1135043458626453624) (lf 15637881001) (lf 15637881001)) (node (lf 16443482325) (lf 954873083440300072) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735759) (lf 127553684439066) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1234031379621265427) (lf 123158389719136) (lf 1234031379621265427) (lf 1234031379621265427)) (node (lf 20669988917) (lf 1116998270368809024) (lf 20669988917) (lf 20669988917)) (node (lf 139103322218653) (lf 9298276008120105762874) (lf 139103322218653) (lf 139103322218653)) (lf 140754200461496)) (node (node (lf 8043618172539877081226) (lf 783718703467708456) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751483038) (lf 9150422813661565763608) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15369789603) (lf 108860778528776) (lf 15369789603) (lf 15369789603)) (lf 70927023841345)) (node (node (lf 106113677893777) (lf 116561655455828) (lf 106113677893777) (lf 106113677893777)) (node (lf 745551) (lf 1026930676673052700) (lf 745551) (lf 745551)) (node (lf 128108608430249) (lf 130852219371546) (lf 128108608430249) (lf 128108608430249)) (lf 3457321))) (node (node (node (lf 10134560903) (lf 3539315) (lf 10134560903) (lf 10134560903)) (node (lf 130304007577741) (lf 109961632940060) (lf 130304007577741) (lf 130304007577741)) (node (lf 8120885333) (lf 9372080988917983051816) (lf 8120885333) (lf 8120885333)) (node (lf 132507057856689) (lf 8191345248612301635616) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 98966516727954) (lf 878307490654584856) (lf 98966516727954) (lf 98966516727954)) (node (lf 4362543157) (lf 1008923973939626070) (lf 4362543157) (lf 4362543157)) (node (lf 123710025195735) (lf 1117010368754810966) (lf 123710025195735) (lf 123710025195735)) (lf 17114816731)) (node (node (lf 14832345229) (lf 954870334929666092) (lf 14832345229) (lf 14832345229)) (node (lf 1153027620231119008) (lf 9150611964845915668504) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 128108474425541) (lf 120955675049996) (lf 128108474425541) (lf 128108474425541)) (lf 141304358969537)) (node (node (lf 1368227) (lf 1008922874092453972) (lf 1368227) (lf 1368227)) (node (lf 1794187) (lf 9298167905236374257692) (lf 1794187) (lf 1794187)) (node (lf 7449976939) (lf 122057602613296) (lf 7449976939) (lf 7449976939)) (lf 3408183))) (node (node (node (lf 92919001391241) (lf 3408255) (lf 92919001391241) (lf 92919001391241)) (node (lf 1450033) (lf 783718703803252776) (lf 1450033) (lf 1450033)) (node (lf 8255152219) (lf 9298276000423524368428) (lf 8255152219) (lf 8255152219)) (node (lf 1859795) (lf 8781713125362212110384) (lf 1859795) (lf 1859795))) (node (node (lf 14429708439) (lf 756690508633669660) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 1135043455203901560) (lf 16711688377) (lf 16711688377)) (node (lf 9371954918370892693662) (lf 1135039062526099552) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224768221)) (node (node (lf 122608365592731) (lf 878307492533633076) (lf 122608365592731) (lf 122608365592731)) (node (lf 117111747322053) (lf 8486258964412544385052) (lf 117111747322053) (lf 117111747322053)) (node (lf 61029808365639) (lf 7231916387398939181068) (lf 61029808365639) (lf 61029808365639)) (lf 9482770506747171569856)) (node (node (lf 125356406571176) (lf 1026943869671735392) (lf 125356406571176) (lf 125356406571176)) (node (lf 7449862223) (lf 7895981169550786134046) (lf 7449862223) (lf 7449862223)) (node (lf 1639370194860933164) (lf 127556503011396) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3195205))) (node (node (node (lf 95118293082253) (lf 95667176431662) (lf 95118293082253) (lf 95118293082253)) (node (lf 132504104607919) (lf 1008901983707070510) (lf 132504104607919) (lf 132504104607919)) (node (lf 68725718605909) (lf 9298194936729743179822) (lf 68725718605909) (lf 68725718605909)) (node (lf 16712114357) (lf 8560280149878373056580) (lf 16712114357) (lf 16712114357))) (node (node (lf 1269787) (lf 1135014318951071772) (lf 1269787) (lf 1269787)) (node (lf 8523358271) (lf 6641584554839210524696) (lf 8523358271) (lf 8523358271)) (node (lf 8657838113) (lf 84671522357256) (lf 8657838113) (lf 8657838113)) (lf 141304358985967)) (node (node (lf 53330676293657) (lf 954870336271843392) (lf 53330676293657) (lf 53330676293657)) (node (lf 127008023044231) (lf 8412499009715336232988) (lf 127008023044231) (lf 127008023044231)) (node (lf 66527500755045) (lf 8707754992490189996044) (lf 66527500755045) (lf 66527500755045)) (lf 3293453)) (node (node (lf 57727112241161) (lf 131956697751652) (lf 57727112241161) (lf 57727112241161)) (node (lf 14698586323) (lf 1080987066475216926) (lf 14698586323) (lf 14698586323)) (node (lf 9298240007368016167116) (lf 129757271130206) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342673))))) (node (node (node (node (node (lf 155653) (lf 3244381) (lf 155653) (lf 155653)) (node (lf 10920940892388331929608) (lf 1144039659006836836) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 8043744303020015894674) (lf 9298194927933650157598) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 9298240007367613317292) (lf 140753058660456) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828892453707914) (lf 102264246198330) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 132504104607917) (lf 109963243552820) (lf 132504104607917) (lf 132504104607917)) (node (lf 68725718556701) (lf 1008916280176803898) (lf 68725718556701) (lf 68725718556701)) (node (lf 16443547829) (lf 9445804930211334963268) (lf 16443547829) (lf 16443547829))) (node (node (lf 10404368998033204142098) (lf 1008893187278503966) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8523341855) (lf 9150341748868272947224) (lf 8523341855) (lf 8523341855)) (node (lf 140752589668572) (lf 108860778528776) (lf 140752589668572) (lf 140752589668572)) (lf 140204578824415)) (node (node (lf 106113677910173) (lf 1026927930309902400) (lf 106113677910173) (lf 106113677910173)) (node (lf 8486466157489704943750) (lf 8486313007608072929308) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1621361843598311464) (lf 8781650055176219508748) (lf 1621361843598311464) (lf 1621361843598311464)) (lf 3375389))) (node (node (node (lf 1597587) (lf 3195245) (lf 1597587) (lf 1597587)) (node (lf 3959808045) (lf 702645114417414168) (lf 3959808045) (lf 3959808045)) (node (lf 6376054855) (lf 8486511172588747358248) (lf 6376054855) (lf 6376054855)) (node (lf 8855513644349823500462) (lf 8191147090228696973344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14161240211) (lf 16107307075) (lf 14161240211) (lf 14161240211)) (node (lf 2007221) (lf 123158725263456) (lf 2007221) (lf 2007221)) (node (lf 9298167940976811278492) (lf 9150593972437638709312) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 8389615723)) (node (node (lf 51129505521677) (lf 1008913530189774888) (lf 51129505521677) (lf 51129505521677)) (node (lf 11806492703664705568800) (lf 131954818351128) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 59930430972003) (lf 8117450172732132589576) (lf 59930430972003) (lf 59930430972003)) (lf 70926889590849)) (node (node (lf 123708011454617) (lf 125357748478052) (lf 123708011454617) (lf 123708011454617)) (node (lf 1679555) (lf 1080980469271134236) (lf 1679555) (lf 1679555)) (node (lf 136904835899561) (lf 108862389141536) (lf 136904835899561) (lf 136904835899561)) (lf 3457327))) (node (node (node (lf 891803995751907463) (lf 3449251) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 4228259887) (lf 1035913685866692636) (lf 4228259887) (lf 4228259887)) (node (lf 8120967253) (lf 9371810775139363586092) (lf 8120967253) (lf 8120967253)) (node (lf 1153054011731837104) (lf 8781713116566119088160) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1237015) (lf 1008889888743620632) (lf 1237015) (lf 1237015)) (node (lf 4362543129) (lf 1035951069262037088) (lf 4362543129) (lf 4362543129)) (node (lf 123710025097375) (lf 131956832010342) (lf 123710025097375) (lf 123710025097375)) (lf 2072701)) (node (node (lf 52229017165851) (lf 1144008872681259052) (lf 52229017165851) (lf 52229017165851)) (node (lf 581699) (lf 8264852999531353325596) (lf 581699) (lf 581699)) (node (lf 130307766132933) (lf 140746884644876) (lf 130307766132933) (lf 130307766132933)) (lf 141304224751841)) (node (node (lf 12148121763) (lf 1135023663659057236) (lf 12148121763) (lf 12148121763)) (node (lf 13758931085) (lf 1080990364875931676) (lf 13758931085) (lf 13758931085)) (node (lf 1007723) (lf 1605700) (lf 1007723) (lf 1007723)) (lf 3359035))) (node (node (node (lf 900803498022609030) (lf 3309953) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1369121227842879528) (lf 131952670801960) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14967087323) (lf 9150422825756193669166) (lf 14967087323) (lf 14967087323)) (node (lf 8121131093) (lf 120959567364166) (lf 8121131093) (lf 8121131093))) (node (node (lf 31338296188937) (lf 954870333855924252) (lf 31338296188937) (lf 31338296188937)) (node (lf 1531963) (lf 900805697581842456) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 1080990369707769956) (lf 794719) (lf 794719)) (lf 139104664527069)) (node (node (lf 999903581619609750) (lf 1116999922052169780) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1026937276696404162) (lf 900814493943431196) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608643271) (lf 108861046964236) (lf 128108608643271) (lf 128108608643271)) (lf 3252619)) (node (node (lf 11342766243) (lf 131956428857440) (lf 11342766243) (lf 11342766243)) (node (lf 22549364814) (lf 8412526032412612132894) (lf 22549364814) (lf 22549364814)) (node (lf 139104127639781) (lf 122059079008326) (lf 139104127639781) (lf 139104127639781)) (lf 3162439)))) (node (node (node (node (lf 286727) (lf 3514795) (lf 286727) (lf 286727)) (node (lf 11342766217) (lf 136355549110392) (lf 11342766217) (lf 11342766217)) (node (lf 6241820741) (lf 8264925063722461151272) (lf 6241820741) (lf 6241820741)) (node (lf 13503516619794991923246) (lf 6493974574551758274586) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 97317584773257) (lf 13422952587) (lf 97317584773257) (lf 97317584773257)) (node (lf 132503030800529) (lf 954865385248292922) (lf 132503030800529) (lf 132503030800529)) (node (lf 12839492374438441811996) (lf 8412724206189379584058) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 8658034805) (lf 9445732885811436437596) (lf 8658034805) (lf 8658034805))) (node (node (lf 120409073885339) (lf 1116979578335592478) (lf 120409073885339) (lf 120409073885339)) (node (lf 17114341567) (lf 8412526029114077249560) (lf 17114341567) (lf 17114341567)) (node (lf 140752589652128) (lf 129751499767816) (lf 140752589652128) (lf 140752589652128)) (lf 1153061709118554302)) (node (node (lf 123705863954585) (lf 131954483134528) (lf 123705863954585) (lf 123705863954585)) (node (lf 128106595131529) (lf 8264979100320919928860) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108608659657) (lf 96767358402586) (lf 128108608659657) (lf 128108608659657)) (lf 3440927))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 131951597060120) (lf 1417261) (lf 1417261)) (node (lf 122609976533143) (lf 9371954888128416448552) (lf 122609976533143) (lf 122609976533143)) (node (lf 132507192107241) (lf 107762877497376) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12147990675) (lf 138548129915004) (lf 12147990675) (lf 12147990675)) (node (lf 1515687) (lf 136352864796792) (lf 1515687) (lf 1515687)) (node (lf 69825498701915) (lf 1135039060378615872) (lf 69825498701915) (lf 69825498701915)) (lf 8523833403)) (node (node (lf 88521223397517) (lf 1116999921246863400) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744801) (lf 9150539907251877609496) (lf 141300197744801) (lf 141300197744801)) (node (lf 64328745918533) (lf 9445732839631948070920) (lf 64328745918533) (lf 64328745918533)) (lf 14167680482238421467200)) (node (node (lf 8265006124671624773784) (lf 16107765955) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1695939) (lf 8265105201110486532124) (lf 1695939) (lf 1695939)) (node (lf 132506789159081) (lf 129753110380576) (lf 132506789159081) (lf 132506789159081)) (lf 3375413))) (node (node (node (lf 1188972292462395396) (lf 3219847) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 131404458762415) (lf 1144000076923781148) (lf 131404458762415) (lf 131404458762415)) (node (lf 1549304248956272724) (lf 1080987067414741036) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 1007715) (lf 7305793455477668479024) (lf 1007715) (lf 1007715))) (node (node (lf 10268893331) (lf 1035911486507892760) (lf 10268893331) (lf 10268893331)) (node (lf 8120639513) (lf 1144037460319125600) (lf 8120639513) (lf 8120639513)) (node (lf 140202699612319) (lf 1144050658216755320) (lf 140202699612319) (lf 140202699612319)) (lf 68727329366109)) (node (node (lf 10551960982613844549654) (lf 1008913530592428078) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 1630403) (lf 9371657643955939688476) (lf 1630403) (lf 1630403)) (node (lf 134706081079493) (lf 8559982881516640485388) (lf 134706081079493) (lf 134706081079493)) (lf 141304224555201)) (node (node (lf 15369347241) (lf 1026938372113596502) (lf 15369347241) (lf 15369347241)) (node (lf 1062970472097415308) (lf 1135039057962696732) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16040943843) (lf 1900648) (lf 16040943843) (lf 16040943843)) (lf 3350935))) (node (node (node (lf 1155211) (lf 107212853870620) (lf 1155211) (lf 1155211)) (node (lf 97318524526761) (lf 783720902826508332) (lf 97318524526761) (lf 97318524526761)) (node (lf 14967070931) (lf 8486511175887282241582) (lf 14967070931) (lf 14967070931)) (node (lf 8389566517) (lf 127558113624156) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893321) (lf 1008913529384468508) (lf 10268893321) (lf 10268893321)) (node (lf 16778772667) (lf 6198817661073102192664) (lf 16778772667) (lf 16778772667)) (node (lf 794717) (lf 9298276032309361573990) (lf 794717) (lf 794717)) (lf 1139548161054703836)) (node (node (lf 35736342749213) (lf 1008913531397734458) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027664488512300269574) (lf 1080958479038251036) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 131407143297191) (lf 129751768203276) (lf 131407143297191) (lf 131407143297191)) (lf 3383707)) (node (node (lf 11745419427) (lf 1117015860944044099) (lf 11745419427) (lf 11745419427)) (node (lf 22549364814) (lf 8412553054010376405022) (lf 22549364814) (lf 22549364814)) (node (lf 132507057823917) (lf 140750776959046) (lf 132507057823917) (lf 132507057823917)) (lf 3195211)))) (node (node (node (node (lf 1138823) (lf 3539301) (lf 1138823) (lf 1138823)) (node (lf 11879653513) (lf 139654083993726) (lf 11879653513) (lf 11879653513)) (node (lf 14295916741) (lf 8264979106917989695528) (lf 14295916741) (lf 14295916741)) (node (lf 140203907735787) (lf 107762474844186) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96767761850508) (lf 117657408987222) (lf 96767761850508) (lf 96767761850508)) (node (lf 8855301943827497320592) (lf 109964048859200) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 139103322218709) (lf 9298167921729048674362) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905641238713) (lf 9445777922907221852254) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 8043492070650799079562) (lf 1144021518340046878) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819226783) (lf 8264979098121896673304) (lf 12819226783) (lf 12819226783)) (node (lf 7181492323) (lf 87970057289736) (lf 7181492323) (lf 7181492323)) (lf 2105473)) (node (node (lf 88521223381137) (lf 1135014321366990912) (lf 88521223381137) (lf 88521223381137)) (node (lf 1044945627757707400) (lf 954873082634993692) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132506789404841) (lf 122056126218266) (lf 132506789404841) (lf 132506789404841)) (lf 3375401))) (node (node (node (lf 2617319431) (lf 3391859) (lf 2617319431) (lf 2617319431)) (node (lf 59926672416781) (lf 810733704497758236) (lf 59926672416781) (lf 59926672416781)) (node (lf 122060220711062) (lf 9150620980841263448104) (lf 122060220711062) (lf 122060220711062)) (node (lf 132507192074417) (lf 127554087092256) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295474329) (lf 702645114081869848) (lf 14295474329) (lf 14295474329)) (node (lf 1368215) (lf 131955623592020) (lf 1368215) (lf 1368215)) (node (lf 69825364418591) (lf 1117009269243183188) (lf 69825364418591) (lf 69825364418591)) (lf 16980599003)) (node (node (lf 10805813389) (lf 864785695783780396) (lf 10805813389) (lf 10805813389)) (node (lf 141300197630113) (lf 8486511163792654336024) (lf 141300197630113) (lf 141300197630113)) (node (lf 13134604255219359170628) (lf 1146892) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 141304359002305)) (node (node (lf 1335331) (lf 138551888470140) (lf 1335331) (lf 1335331)) (node (lf 1794243) (lf 8486511165991677591580) (lf 1794243) (lf 1794243)) (node (lf 9150666052579047833768) (lf 107763951239216) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3506485))) (node (node (node (lf 110510650499207) (lf 3539325) (lf 110510650499207) (lf 110510650499207)) (node (lf 130854635831471) (lf 131951999713310) (lf 130854635831471) (lf 130854635831471)) (node (lf 1794139) (lf 1117024660526923820) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 8191345257408394657840) (lf 2007251) (lf 2007251))) (node (node (lf 10671546515) (lf 1116999920173121560) (lf 10671546515) (lf 10671546515)) (node (lf 16711622837) (lf 136355549151352) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 9150593984532266614870) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 14020088513050675347548)) (node (node (lf 122606352326807) (lf 1116999921649516590) (lf 122606352326807) (lf 122606352326807)) (node (lf 1459221260487139394) (lf 7822176177757792567324) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 9003074085041039229124) (lf 8117288045344570212364) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 141303419248833)) (node (node (lf 125355869667490) (lf 1135024766928781398) (lf 125355869667490) (lf 125355869667490)) (node (lf 909391) (lf 7822176178857304195102) (lf 909391) (lf 909391)) (node (lf 68726792478821) (lf 108864805060676) (lf 68726792478821) (lf 68726792478821)) (lf 3522881))) (node (node (node (lf 147337511018500) (lf 107213659177000) (lf 147337511018500) (lf 147337511018500)) (node (lf 97318524493969) (lf 1116987275252531244) (lf 97318524493969) (lf 97318524493969)) (node (lf 16846119067) (lf 9371954891426951331886) (lf 16846119067) (lf 16846119067)) (node (lf 16980582645) (lf 8560181070686570725444) (lf 16980582645) (lf 16980582645))) (node (node (lf 12416393353) (lf 1116978478823964700) (lf 12416393353) (lf 12416393353)) (node (lf 4362592315) (lf 8412426949922274918424) (lf 4362592315) (lf 4362592315)) (node (lf 70925010313249) (lf 76974940848136) (lf 70925010313249) (lf 70925010313249)) (lf 14093889002893577404478)) (node (node (lf 53330676293663) (lf 1144016569262653498) (lf 53330676293663) (lf 53330676293663)) (node (lf 127008023060679) (lf 900815593455075356) (lf 127008023060679) (lf 127008023060679)) (node (lf 1071984270166769830) (lf 9445615748240659480588) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3178765)) (node (node (lf 15503515783) (lf 1144037459983581280) (lf 15503515783) (lf 15503515783)) (node (lf 6107619411) (lf 8265105202209998159902) (lf 6107619411) (lf 6107619411)) (node (lf 139104127590605) (lf 130856648556636) (lf 139104127590605) (lf 139104127590605)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3539303) (lf 1204363) (lf 1204363)) (node (lf 15637749897) (lf 1144050654123114616) (lf 15637749897) (lf 15637749897)) (node (lf 16443416773) (lf 1008916278968844328) (lf 16443416773) (lf 16443416773)) (node (lf 140203907735727) (lf 129752707727386) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1237139) (lf 125353990381668) (lf 1237139) (lf 1237139)) (node (lf 169332575764533) (lf 1135012668878323776) (lf 169332575764533) (lf 169332575764533)) (node (lf 139103053717661) (lf 131954818678848) (lf 139103053717661) (lf 139103053717661)) (lf 136905574121656)) (node (node (lf 1286173) (lf 864783496760524840) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 9297996766251510611992) (lf 1581121) (lf 1581121)) (node (lf 15772475619) (lf 120955406614536) (lf 15772475619) (lf 15772475619)) (lf 70927023808609)) (node (node (lf 123705863938193) (lf 116561655914580) (lf 123705863938193) (lf 123705863938193)) (node (lf 876623) (lf 1035937875927810076) (lf 876623) (lf 876623)) (node (lf 136905372803301) (lf 140747824168986) (lf 136905372803301) (lf 136905372803301)) (lf 3522857))) (node (node (node (lf 11208302727) (lf 3252619) (lf 11208302727) (lf 11208302727)) (node (lf 15906218125) (lf 954848892573876252) (lf 15906218125) (lf 15906218125)) (node (lf 5839167513) (lf 1080959579623637036) (lf 5839167513) (lf 5839167513)) (node (lf 141303419347121) (lf 8707854082677108604960) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 116558702772370) (lf 109961364463640) (lf 116558702772370) (lf 116558702772370)) (node (lf 3825639465) (lf 131955757809750) (lf 3825639465) (lf 3825639465)) (node (lf 123710025195679) (lf 131956429357152) (lf 123710025195679) (lf 123710025195679)) (lf 17114816699)) (node (node (lf 990879889489084556) (lf 963877534184423468) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1153027620231053472) (lf 9298185917435860516888) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15638241507) (lf 122055186694156) (lf 15638241507) (lf 15638241507)) (lf 141304358904033)) (node (node (lf 1859747) (lf 1008922877850550356) (lf 1859747) (lf 1859747)) (node (lf 1925259) (lf 9371954881531346681884) (lf 1925259) (lf 1925259)) (node (lf 893035) (lf 127555160834096) (lf 893035) (lf 893035)) (lf 3424567))) (node (node (node (lf 110511187435657) (lf 3441023) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941189365801) (lf 109962438246440) (lf 26941189365801) (lf 26941189365801)) (node (lf 6241869851) (lf 9372062976718496792620) (lf 6241869851) (lf 6241869851)) (node (lf 137455329886418) (lf 108864805060676) (lf 137455329886418) (lf 137455329886418))) (node (node (lf 14429642887) (lf 878307490923020316) (lf 14429642887) (lf 14429642887)) (node (lf 12416524441) (lf 1144050654458658936) (lf 12416524441) (lf 12416524441)) (node (lf 9371950412022486253726) (lf 1144046261780856928) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 139105067180253)) (node (node (lf 855771900802187414) (lf 109964250480692) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125907840344261) (lf 1080956280014962716) (lf 125907840344261) (lf 125907840344261)) (node (lf 13208364209916567371846) (lf 7305703363693911605260) (lf 13208364209916567371846) (lf 13208364209916567371846)) (lf 9482770506746634698944)) (node (node (lf 1368103) (lf 1026943867054456899) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 8264916051025648255006) (lf 14966972615) (lf 14966972615)) (node (lf 1639378441399517228) (lf 129755526299716) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3227973))) (node (node (node (lf 112711552868493) (lf 95667175841838) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849681) (lf 1026916382216585262) (lf 132503030849681) (lf 132503030849681)) (node (lf 68725718605853) (lf 1117024660661141550) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980549861) (lf 8781641078763290329156) (lf 16980549861) (lf 16980549861))) (node (node (lf 32437673631771) (lf 864777999202385950) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228341807) (lf 6862945483724127797272) (lf 4228341807) (lf 4228341807)) (node (lf 141302345490653) (lf 87970057289736) (lf 141302345490653) (lf 141302345490653)) (lf 141304358985951)) (node (node (lf 10625756950164884652056) (lf 963877535526600768) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8486466157489772093634) (lf 1080959578549895196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 57731273498665) (lf 9445624755439914237964) (lf 57731273498665) (lf 57731273498665)) (lf 3326221)) (node (node (lf 57727649128457) (lf 1117018061242564708) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 9150593953745941037086) (lf 14295916691) (lf 14295916691)) (node (lf 9298240007368016167084) (lf 130856782774366) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3227993))))) (node (node (node (node (node (lf 286725) (lf 3342685) (lf 286725) (lf 286725)) (node (lf 10920940896786378440712) (lf 131956831969382) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1744981) (lf 9298275992726942973982) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 130857722298476) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 107214867136570) (lf 88520417976457) (lf 88520417976457)) (node (lf 132503030833297) (lf 1008905282241953844) (lf 132503030833297) (lf 132503030833297)) (node (lf 12839492374438441861204) (lf 131954818629690) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16443416757) (lf 8781650087062056714310) (lf 16443416757) (lf 16443416757))) (node (node (lf 87421711769747) (lf 1008913529518686238) (lf 87421711769747) (lf 87421711769747)) (node (lf 12953575611) (lf 6862972505321892069400) (lf 12953575611) (lf 12953575611)) (node (lf 123709958095008) (lf 120955406614536) (lf 123709958095008) (lf 123709958095008)) (lf 140204578824383)) (node (node (lf 123705863954589) (lf 1035935129564659776) (lf 123705863954589) (lf 123705863954589)) (node (lf 128106595147973) (lf 9150395794262824747036) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621361843598295080) (lf 9445777877827245113356) (lf 1621361843598295080) (lf 1621361843598295080)) (lf 3490077))) (node (node (node (lf 1597603) (lf 3244397) (lf 1597603) (lf 1597603)) (node (lf 1342130966160048162) (lf 783709907710230552) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 5839052823) (lf 1080987067146305576) (lf 5839052823) (lf 5839052823)) (node (lf 9372026984762365821102) (lf 8560081971703559094304) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10537345171) (lf 16107724944) (lf 10537345171) (lf 10537345171)) (node (lf 466983) (lf 125357748519012) (lf 466983) (lf 466983)) (node (lf 9298154428528259072156) (lf 9298167925027583557696) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 8389615707)) (node (node (lf 1279072873855819802) (lf 1026913083346157608) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 96718788228421268019740704) (lf 1117002668952191000) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 59930162520133) (lf 8191345235418162102280) (lf 59930162520133) (lf 59930162520133)) (lf 70926889394241)) (node (node (lf 123708011454609) (lf 125357748936804) (lf 123708011454609) (lf 123708011454609)) (node (lf 1794253) (lf 9150539909450900865052) (lf 1794253) (lf 1794253)) (node (lf 128108474212521) (lf 120957017227296) (lf 128108474212521) (lf 128108474212521)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3473785) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 131951865495580) (lf 7449485359) (lf 7449485359)) (node (lf 6510256153) (lf 131954818514988) (lf 6510256153) (lf 6510256153)) (node (lf 1153054011731804336) (lf 108863462883376) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 2080579607) (lf 1008913529116033048) (lf 2080579607) (lf 2080579607)) (node (lf 8120705081) (lf 131956428898400) (lf 8120705081) (lf 8120705081)) (node (lf 140202833862815) (lf 136355549610104) (lf 140202833862815) (lf 140202833862815)) (lf 70926889607277)) (node (node (lf 52229017165847) (lf 864786795295408174) (lf 52229017165847) (lf 52229017165847)) (node (lf 680003) (lf 8412426952121298173980) (lf 680003) (lf 680003)) (node (lf 15906709733) (lf 6493947545257412608012) (lf 15906709733) (lf 15906709733)) (lf 141304224751809)) (node (node (lf 15369347235) (lf 1135023667417153620) (lf 15369347235) (lf 15369347235)) (node (lf 15906611405) (lf 9150620974244193681436) (lf 15906611405) (lf 15906611405)) (node (lf 16040960235) (lf 1622086) (lf 16040960235) (lf 16040960235)) (lf 3391803))) (node (node (node (lf 900812294115631238) (lf 83572548526104) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1369129474381430828) (lf 1116985076229275688) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14832853203) (lf 8265006131814288850990) (lf 14832853203) (lf 14832853203)) (node (lf 8121131061) (lf 122059079008326) (lf 8121131061) (lf 8121131061))) (node (node (lf 2214797321) (lf 963856091493089308) (lf 2214797321) (lf 2214797321)) (node (lf 1414197357364863002) (lf 7895909108658213191704) (lf 1414197357364863002) (lf 1414197357364863002)) (node (lf 8657838175) (lf 9150621013826612281444) (lf 8657838175) (lf 8657838175)) (lf 1153060609606975724)) (node (node (lf 999903581552459926) (lf 1135014320561684532) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1026937276964839618) (lf 7822194192156302082076) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 131407277777095) (lf 120955675049996) (lf 131407277777095) (lf 131407277777095)) (lf 3318163)) (node (node (lf 11745435815) (lf 131956428505155) (lf 11745435815) (lf 11745435815)) (node (lf 22549364814) (lf 9150395795362336374814) (lf 22549364814) (lf 22549364814)) (node (lf 139104127639725) (lf 127556637229126) (lf 139104127639725) (lf 139104127639725)) (lf 3211591)))) (node (node (node (node (lf 548871) (lf 3375461) (lf 548871) (lf 548871)) (node (lf 15637749927) (lf 136355549569144) (lf 15637749927) (lf 15637749927)) (node (lf 7852499029) (lf 9150368779262130241576) (lf 7852499029) (lf 7852499029)) (node (lf 13503584176538449985582) (lf 87971265249306) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 792721505079361672) (lf 13423370384) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 132504104607889) (lf 1008908580776837178) (lf 132504104607889) (lf 132504104607889)) (node (lf 123709890978005) (lf 8486511182484352008250) (lf 123709890978005) (lf 123709890978005)) (node (lf 8658034793) (lf 8781695135152958406748) (lf 8658034793) (lf 8658034793))) (node (node (lf 102815008776339) (lf 1116999920575774750) (lf 102815008776339) (lf 102815008776339)) (node (lf 12819325103) (lf 8486313005409049673752) (lf 12819325103) (lf 12819325103)) (node (lf 1859683) (lf 130851011411976) (lf 1859683) (lf 1859683)) (lf 1153061709118423230)) (node (node (lf 106113677910161) (lf 1116998270033264704) (lf 106113677910161) (lf 106113677910161)) (node (lf 127556839325892) (lf 8412553052910864777244) (lf 127556839325892) (lf 127556839325892)) (node (lf 128108608659625) (lf 1261594) (lf 128108608659625) (lf 128108608659625)) (lf 3490079))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 3288702989) (lf 756690508969213980) (lf 3288702989) (lf 3288702989)) (node (lf 122060220809414) (lf 1080989266169593896) (lf 122060220809414) (lf 122060220809414)) (node (lf 141303419363565) (lf 108862389141536) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295474323) (lf 138551552508028) (lf 14295474323) (lf 14295474323)) (node (lf 1515671) (lf 138551888052348) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 1144046259633373248) (lf 69825498701911) (lf 69825498701911)) (lf 8255135803)) (node (node (lf 10537361549) (lf 1135014319756378152) (lf 10537361549) (lf 10537361549)) (node (lf 106115288670369) (lf 8265105198911463276568) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076773038304280644) (lf 84671790792716) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304359002361)) (node (node (lf 8265006124671624773776) (lf 136352864755832) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1794255) (lf 8412679153700431380508) (lf 1794255) (lf 1794255)) (node (lf 136904835670185) (lf 130852622024736) (lf 136904835670185) (lf 136904835670185)) (lf 3391797))) (node (node (node (lf 1188972293469052934) (lf 3375485) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 104465417232550) (lf 954849992085504030) (lf 104465417232550) (lf 104465417232550)) (node (lf 1549291054145634328) (lf 9150593961442522431532) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 1666398940121808978) (lf 8117450194722365145136) (lf 1666398940121808978) (lf 1666398940121808978))) (node (node (lf 10671562903) (lf 1035935126880305176) (lf 10671562903) (lf 10671562903)) (node (lf 12953526453) (lf 131956697333860) (lf 12953526453) (lf 12953526453)) (node (lf 140202699579599) (lf 8265105231896812109908) (lf 140202699579599) (lf 140202699579599)) (lf 114852675792889672658419804)) (node (node (lf 88521357615255) (lf 1026916381881040942) (lf 88521357615255) (lf 88521357615255)) (node (lf 1728707) (lf 6346436651858344083484) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 6493974566855176880140) (lf 16443613413) (lf 16443613413)) (lf 141303956250849)) (node (node (lf 15369412777) (lf 1026938375871692886) (lf 15369412777) (lf 15369412777)) (node (lf 1695823) (lf 1144046257217454108) (lf 1695823) (lf 1695823)) (node (lf 16846282987) (lf 1933420) (lf 16846282987) (lf 16846282987)) (lf 3375425))) (node (node (node (lf 1269899) (lf 86871083409438) (lf 1269899) (lf 1269899)) (node (lf 106114751783085) (lf 109962706681900) (lf 106114751783085) (lf 106114751783085)) (node (lf 16846151899) (lf 1080987067548958766) (lf 16846151899) (lf 16846151899)) (node (lf 7852564565) (lf 129757136912476) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520954929289) (lf 1035913685531148316) (lf 88520954929289) (lf 88520954929289)) (node (lf 137451705688218) (lf 6641539518842936737816) (lf 137451705688218) (lf 137451705688218)) (node (lf 6510321697) (lf 1135043461646352504) (lf 6510321697) (lf 6510321697)) (lf 1153060609204256988)) (node (node (lf 53328528793629) (lf 1026922978950807610) (lf 53328528793629) (lf 53328528793629)) (node (lf 12027736546106338197510) (lf 9150359765465805717532) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1071984270166999238) (lf 130851279847436) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 3211529)) (node (node (lf 15503515811) (lf 1117015865977405536) (lf 15503515811) (lf 15503515811)) (node (lf 2752608) (lf 9150422816960100646942) (lf 2752608) (lf 2752608)) (node (lf 139104396091597) (lf 122060555403356) (lf 139104396091597) (lf 139104396091597)) (lf 3342667)))) (node (node (node (node (lf 1204359) (lf 3359079) (lf 1204359) (lf 1204359)) (node (lf 15637815465) (lf 139654084452478) (lf 15637815465) (lf 15637815465)) (node (lf 134705007206597) (lf 9150422822457658785832) (lf 134705007206597) (lf 134705007206597)) (node (lf 140203907735783) (lf 108861986488346) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 96767761850504) (lf 117660831580246) (lf 96767761850504) (lf 96767761850504)) (node (lf 8855301943827497287824) (lf 1008911879311720512) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123709890928797) (lf 9150611983537613340730) (lf 123709890928797) (lf 123709890928797)) (lf 140754200461544)) (node (node (lf 8043618172539944263818) (lf 774711504212951080) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325167) (lf 8412553050711841521688) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 96766150443016) (lf 15504023779) (lf 15504023779)) (lf 70927023841401)) (node (node (lf 106113677893785) (lf 1144019867797536832) (lf 106113677893785) (lf 106113677893785)) (node (lf 127556839325832) (lf 963880281889751068) (lf 127556839325832) (lf 127556839325832)) (node (lf 136904835915977) (lf 127553684439066) (lf 136904835915977) (lf 136904835915977)) (lf 3408169))) (node (node (node (lf 4764803079) (lf 3424627) (lf 4764803079) (lf 4764803079)) (node (lf 11879686285) (lf 837755302262030364) (lf 11879686285) (lf 11879686285)) (node (lf 999917328870719638) (lf 1117024660258488360) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303419363505) (lf 129753110380576) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295670937) (lf 878296495538143256) (lf 14295670937) (lf 14295670937)) (node (lf 104465954029718) (lf 1135023663994601556) (lf 104465954029718) (lf 104465954029718)) (node (lf 105785658228184424664186958) (lf 1135023667752697940) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 16980598971)) (node (node (lf 14832378013) (lf 878307491996762156) (lf 14832378013) (lf 14832378013)) (node (lf 869299194036617376) (lf 9150593950447406153752) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 13134604257418382426180) (lf 107761535320076) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 141304358969585)) (node (node (lf 319523) (lf 139651400097918) (lf 319523) (lf 319523)) (node (lf 1925315) (lf 1080987066340999196) (lf 1925315) (lf 1925315)) (node (lf 9150666052578913616040) (lf 108863462883376) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3522869))) (node (node (node (lf 92919001325703) (lf 3359103) (lf 92919001325703) (lf 92919001325703)) (node (lf 1071961176731410598) (lf 1116979578671136798) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 6376104027) (lf 1135039059036438572) (lf 6376104027) (lf 6376104027)) (node (lf 2056419) (lf 8707854091473201627184) (lf 2056419) (lf 2056419))) (node (node (lf 14429642899) (lf 1134990678310223896) (lf 14429642899) (lf 14429642899)) (node (lf 12953526441) (lf 138554572406908) (lf 12953526441) (lf 12953526441)) (node (lf 9371954918371161194654) (lf 9150621011627589025888) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 14020102025498824900700)) (node (node (lf 122608365609119) (lf 1135014320159031342) (lf 122608365609119) (lf 122608365609119)) (node (lf 1459212463387459588) (lf 8264898035527627112476) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 1892455) (lf 8707583855704349605900) (lf 1892455) (lf 1892455)) (lf 9482770506747171700960)) (node (node (lf 125356406538402) (lf 1144031962425442390) (lf 125356406538402) (lf 125356406538402)) (node (lf 6375989319) (lf 8264898036627138740254) (lf 6375989319) (lf 6375989319)) (node (lf 68726792429613) (lf 120959433146436) (lf 68726792429613) (lf 68726792429613)) (lf 3547567))) (node (node (node (lf 147337511141389) (lf 94567664803884) (lf 147337511141389) (lf 147337511141389)) (node (lf 132503030849705) (lf 810743600102408238) (lf 132503030849705) (lf 132503030849705)) (node (lf 9224371956933029675162) (lf 8486529190285791756334) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712114405) (lf 9445624786226239815748) (lf 16712114405) (lf 16712114405))) (node (node (lf 101715631349897) (lf 1116999920441557020) (lf 101715631349897) (lf 101715631349897)) (node (lf 4362592303) (lf 8486213926217247342616) (lf 4362592303) (lf 4362592303)) (node (lf 1056865) (lf 76974940848136) (lf 1056865) (lf 1056865)) (lf 14093889002893577273406)) (node (node (lf 35736342732825) (lf 1144021520219095098) (lf 35736342732825) (lf 35736342732825)) (node (lf 118210990497927) (lf 7822203199355556839452) (lf 118210990497927) (lf 118210990497927)) (node (lf 1071983720075411622) (lf 8117459182130410602508) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3195149)) (node (node (lf 8486285992611741450374) (lf 1144037463741677664) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5839151123) (lf 8412724190796216795166) (lf 5839151123) (lf 5839151123)) (node (lf 139104127590573) (lf 140752253354076) (lf 139104127590573) (lf 139104127590573)) (lf 3260753)))) (node (node (node (node (lf 1335435) (lf 3228009) (lf 1335435) (lf 1335435)) (node (lf 128104984289417) (lf 1144050657881211000) (lf 128104984289417) (lf 128104984289417)) (node (lf 1098999269653364932) (lf 131954818482216) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140203773452463) (lf 130852219371546) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269907) (lf 125357412974692) (lf 1269907) (lf 1269907)) (node (lf 169332575764533) (lf 1144019868133081152) (lf 169332575764533) (lf 169332575764533)) (node (lf 9298167940976811344076) (lf 1135017070146060352) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 140754200363192)) (node (node (lf 18143888236557) (lf 878307491728326696) (lf 18143888236557) (lf 18143888236557)) (node (lf 70922862534705) (lf 8265006119719660945432) (lf 70922862534705) (lf 70922862534705)) (node (lf 15504007331) (lf 122054918258696) (lf 15504007331) (lf 15504007331)) (lf 70927023808577)) (node (node (lf 123708011454621) (lf 117661167542358) (lf 123708011454621) (lf 123708011454621)) (node (lf 876635) (lf 131954818383900) (lf 876635) (lf 876635)) (node (lf 132506789388489) (lf 96767761055776) (lf 132506789388489) (lf 132506789388489)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3375481) (lf 13355786375) (lf 13355786375)) (node (lf 129754184654988) (lf 963856091828633628) (lf 129754184654988) (lf 129754184654988)) (node (lf 8120967255) (lf 8265006130714777223212) (lf 8120967255) (lf 8120967255)) (node (lf 141303419314353) (lf 9445723845626832846880) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 116560313385106) (lf 109964250251288) (lf 116560313385106) (lf 116560313385106)) (node (lf 3825639449) (lf 1117010364996714582) (lf 3825639449) (lf 3825639449)) (node (lf 123710025162959) (lf 1117015866312949856) (lf 123710025162959) (lf 123710025162959)) (lf 16846250171)) (node (node (lf 1302559) (lf 1026915282369413164) (lf 1302559) (lf 1302559)) (node (lf 9445602264933327044768) (lf 9150620972045170425880) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 130307497681093) (lf 127552744914956) (lf 130307497681093) (lf 130307497681093)) (lf 141304358904001)) (node (node (lf 11611218083) (lf 1026937272601968724) (lf 11611218083) (lf 11611218083)) (node (lf 8634058124478226382986) (lf 8486529180390187106332) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 7449960547) (lf 129754184122416) (lf 7449960547) (lf 7449960547)) (lf 3473719))) (node (node (node (lf 110512261177481) (lf 3473791) (lf 110512261177481) (lf 110512261177481)) (node (lf 35737416622125) (lf 1008898685172187176) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376087635) (lf 9372080991117006307372) (lf 6376087635) (lf 6376087635)) (node (lf 2007157) (lf 120959433146436) (lf 2007157) (lf 2007157))) (node (node (lf 7895918115861830975622) (lf 109961632899100) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16711622825) (lf 1144052853481914492) (lf 16711622825) (lf 16711622825)) (node (lf 1843297) (lf 9298276029010826690656) (lf 1843297) (lf 1843297)) (lf 141304224719085)) (node (node (lf 999887088878043286) (lf 1008913530995081268) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 125908377215173) (lf 9150341751067296202780) (lf 125908377215173) (lf 125908377215173)) (node (lf 13208364209916567371814) (lf 8117360102938608271372) (lf 13208364209916567371814) (lf 13208364209916567371814)) (lf 9482770504547611443392)) (node (node (lf 3154452519) (lf 1026943873429831776) (lf 3154452519) (lf 3154452519)) (node (lf 16040714439) (lf 9371720695450234617886) (lf 16040714439) (lf 16040714439)) (node (lf 1639378441399468076) (lf 130855037943876) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3260741))) (node (node (node (lf 774704907479523466) (lf 107214061830190) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 106114751766697) (lf 1035923581471342638) (lf 106114751766697) (lf 106114751766697)) (node (lf 68725987057749) (lf 8264979113515059462196) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549845) (lf 8560289157077627813956) (lf 16980549845) (lf 16980549845))) (node (node (lf 50029725442067) (lf 878307491057238046) (lf 50029725442067) (lf 50029725442067)) (node (lf 4228341791) (lf 8264898033328603856920) (lf 4228341791) (lf 4228341791)) (node (lf 123710025212065) (lf 96766150443016) (lf 123710025212065) (lf 123710025212065)) (lf 141304358887647)) (node (node (lf 10625756967207516209176) (lf 1008911878976176192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 7896134315035445444742) (lf 9150368772665060474908) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 66527500754985) (lf 8560280119092047478796) (lf 66527500754985) (lf 66527500754985)) (lf 3358995)) (node (node (lf 57728185999369) (lf 1117018065000661092) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698602707) (lf 9298167906335885885470) (lf 14698602707) (lf 14698602707)) (node (lf 8855504637150434525356) (lf 140752387571806) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3277145))))) (node (node (node (node (node (lf 548869) (lf 3162463) (lf 548869) (lf 548869)) (node (lf 10920940896786848227336) (lf 1117019164512288870) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 6241820755) (lf 6641611585233067819048) (lf 6241820755) (lf 6241820755)) (node (lf 69826438291503) (lf 140753327095916) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 97316510998665) (lf 105562781081664) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751733905) (lf 131953476108340) (lf 106114751733905) (lf 106114751733905)) (node (lf 12839366271999406669852) (lf 1117002671233892410) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298276040562678857908) (lf 9445732873716808532038) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008792731) (lf 131951999082526) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953575599) (lf 6862999526919656341528) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214564941984) (lf 122054918258696) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 140203773386943)) (node (node (lf 88521357598865) (lf 131954281373760) (lf 88521357598865) (lf 88521357598865)) (node (lf 110514274869385) (lf 900822190524940316) (lf 110514274869385) (lf 110514274869385)) (node (lf 132506789404901) (lf 8781713105571002810380) (lf 132506789404901) (lf 132506789404901)) (lf 3522845))) (node (node (node (lf 873787397950750854) (lf 3309933) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 1342130966965370924) (lf 109961364504600) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 122609976631495) (lf 9150593959243499175976) (lf 122609976631495) (lf 122609976631495)) (node (lf 9372026984762097385646) (lf 8707655924293503942688) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 12147957907) (lf 136349106659448) (lf 12147957907) (lf 12147957907)) (node (lf 1396149973103722518) (lf 126457260146790) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 9298167940976408625308) (lf 9371954901322555981888) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 8389615675)) (node (node (lf 1279072873855819788) (lf 1026927928699289640) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 106115691323553) (lf 7896161310237346398232) (lf 106115691323553) (lf 106115691323553)) (node (lf 64328745951333) (lf 8707854069482969071624) (lf 64328745951333) (lf 64328745951333)) (lf 70926620958785)) (node (node (lf 7084274890716363292816) (lf 126457260564582) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1925325) (lf 9298113862040845713436) (lf 1925325) (lf 1925325)) (node (lf 136905372803273) (lf 122056528871456) (lf 136905372803273) (lf 136905372803273)) (lf 3260721))) (node (node (node (lf 22541666164741) (lf 3539321) (lf 22541666164741) (lf 22541666164741)) (node (lf 11142328850567662002214) (lf 1116978479159509020) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8120868889) (lf 8265105209906579554348) (lf 8120868889) (lf 8120868889)) (node (lf 1153054011597586608) (lf 120958090969136) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 5838675991) (lf 1026904287253135384) (lf 5838675991) (lf 5838675991)) (node (lf 3825541145) (lf 1117015862554853472) (lf 3825541145) (lf 3825541145)) (node (lf 140202699612375) (lf 139654084493438) (lf 140202699612375) (lf 140202699612375)) (lf 68727732019293)) (node (node (lf 52228882915351) (lf 878307492130979886) (lf 52228882915351) (lf 52228882915351)) (node (lf 811075) (lf 1080950782456741916) (lf 811075) (lf 811075)) (node (lf 16443580645) (lf 84671790792716) (lf 16443580645) (lf 16443580645)) (lf 141304224686305)) (node (node (lf 15369412771) (lf 1008923973604081750) (lf 15369412771) (lf 15369412771)) (node (lf 14832738445) (lf 9298194926834138529820) (lf 14832738445) (lf 14832738445)) (node (lf 15906726115) (lf 1802332) (lf 15906726115) (lf 15906726115)) (lf 3440955))) (node (node (node (lf 900812294652502150) (lf 107212585435160) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1369129474381430824) (lf 1134999474738790440) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16846135515) (lf 1117002670428586030) (lf 16846135515) (lf 16846135515)) (node (lf 8389566565) (lf 129755660517446) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330428900450345598984) (lf 963877533110681628) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001528610971) (lf 8264843990133075312664) (lf 138001528610971) (lf 138001528610971)) (node (lf 8657838175) (lf 1117024664285020260) (lf 8657838175) (lf 8657838175)) (lf 1153060609606975708)) (node (node (lf 1318945) (lf 878307492936286266) (lf 1318945) (lf 1318945)) (node (lf 1630279) (lf 8264916049926136627228) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 122055186694156) (lf 128108608413863) (lf 128108608413863)) (lf 3514795)) (node (node (lf 11342766215) (lf 131956429316192) (lf 11342766215) (lf 11342766215)) (node (lf 2752590) (lf 9297969747952281223198) (lf 2752590) (lf 2752590)) (node (lf 139104396091621) (lf 129755660517446) (lf 139104396091621) (lf 139104396091621)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3391845) (lf 548899) (lf 548899)) (node (lf 128104447402121) (lf 138554572365948) (lf 128104447402121) (lf 128104447402121)) (node (lf 121510330785989) (lf 9150395800859894513704) (lf 121510330785989) (lf 121510330785989)) (node (lf 13503584176538181550126) (lf 96767358402586) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 87970662154376) (lf 116557897359444) (lf 87970662154376) (lf 87970662154376)) (node (lf 8855301943827497320616) (lf 131953878761530) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 139103322218715) (lf 1080987068354265146) (lf 139103322218715) (lf 139103322218715)) (node (lf 13872528070710125199416) (lf 9445777921807710224476) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 120409073901723) (lf 1134993976845107230) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819325087) (lf 9150395792063801491480) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 140746616209416) (lf 6913040483) (lf 6913040483)) (lf 1153061708313116862)) (node (node (lf 123705863954577) (lf 1116999922857476160) (lf 123705863954577) (lf 123705863954577)) (node (lf 110514207752328) (lf 9150422815860589019164) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905372803303) (lf 107762474844186) (lf 136905372803303) (lf 136905372803303)) (lf 3277089))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 7315267629) (lf 774704907478728732) (lf 7315267629) (lf 7315267629)) (node (lf 122060220809366) (lf 9298185926231953539112) (lf 122060220809366) (lf 122060220809366)) (node (lf 132507192107185) (lf 120957017227296) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295670931) (lf 139647641542782) (lf 14295670931) (lf 14295670931)) (node (lf 1564839) (lf 139651399680126) (lf 1564839) (lf 1564839)) (node (lf 53332690001951) (lf 1008922878186094676) (lf 53332690001951) (lf 53332690001951)) (lf 17114833147)) (node (node (lf 14832345243) (lf 783720902490964012) (lf 14832345243) (lf 14832345243)) (node (lf 141300197695665) (lf 9150548914451132366872) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418583777378) (lf 87970325725196) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 141304359002353)) (node (node (lf 8265006124671624741008) (lf 136352865214584) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1925327) (lf 9371909845535072895004) (lf 1925327) (lf 1925327)) (node (lf 9150666052579048063144) (lf 140748226822176) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3424565))) (node (node (node (lf 1188972293469052932) (lf 3391869) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 1071961176731410598) (lf 963857191340261406) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12691900407449786155032) (lf 9298167914032467279916) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 2056437) (lf 8781532981377116962864) (lf 2056437) (lf 2056437))) (node (node (lf 10268893319) (lf 131951596429336) (lf 10268893319) (lf 10268893319)) (node (lf 12416622761) (lf 1144039659342381156) (lf 12416622761) (lf 12416622761)) (node (lf 140202699579551) (lf 9150548947436481200212) (lf 140202699579551) (lf 140202699579551)) (lf 14020102025499227619436)) (node (node (lf 105014166282395) (lf 1026927929101942830) (lf 105014166282395) (lf 105014166282395)) (node (lf 1859779) (lf 6641584557038233780252) (lf 1859779) (lf 1859779)) (node (lf 15906676933) (lf 87970325725196) (lf 15906676933) (lf 15906676933)) (lf 141303956250817)) (node (node (lf 15369412781) (lf 131955758227542) (lf 15369412781) (lf 15369412781)) (node (lf 647239) (lf 9298275991627431346204) (lf 647239) (lf 647239)) (node (lf 1126030764565946594) (lf 1949806) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 3408193))) (node (node (node (lf 1155085) (lf 107212988088350) (lf 1155085) (lf 1155085)) (node (lf 97318524526737) (lf 1008900884195442732) (lf 97318524526737) (lf 97318524526737)) (node (lf 14967070875) (lf 9150593962542034059310) (lf 14967070875) (lf 14967070875)) (node (lf 7852564533) (lf 130856648556636) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780617) (lf 131951865454620) (lf 10805780617) (lf 10805780617)) (node (lf 16778748058) (lf 6862900447727854010392) (lf 16778748058) (lf 16778748058)) (node (lf 8657838173) (lf 1144050660901109880) (lf 8657838173) (lf 8657838173)) (lf 2089087)) (node (node (lf 35736342749209) (lf 131954483085370) (lf 35736342749209) (lf 35736342749209)) (node (lf 118211393167559) (lf 9297933718055750565916) (lf 118211393167559) (lf 118211393167559)) (node (lf 1071984270166999206) (lf 140746884644876) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3227913)) (node (node (lf 11745419399) (lf 1135030260728823904) (lf 11745419399) (lf 11745419399)) (node (lf 5839167571) (lf 131954818400286) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 127558113624156) (lf 139104396091565) (lf 139104396091565)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3408231) (lf 1335431) (lf 1335431)) (node (lf 12416524425) (lf 1135043454868357240) (lf 12416524425) (lf 12416524425)) (node (lf 14832804037) (lf 8265006128515753967656) (lf 14832804037) (lf 14832804037)) (node (lf 132507192058031) (lf 120956614574106) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 792721505079361672) (lf 123154967126112) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8855301943827363070096) (lf 131954281414720) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 139103322218701) (lf 9150620990736868098106) (lf 139103322218701) (lf 139103322218701)) (lf 1153058410180968632)) (node (node (lf 8043618171440365453450) (lf 878296496611885096) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17114325151) (lf 8486340027006813945880) (lf 17114325151) (lf 17114325151)) (node (lf 15772459235) (lf 107761266884616) (lf 15772459235) (lf 15772459235)) (lf 70927023841377)) (node (node (lf 123705863938201) (lf 1144021520621748288) (lf 123705863938201) (lf 123705863938201)) (node (lf 127556839309448) (lf 1008916278163537948) (lf 127556839309448) (lf 127556839309448)) (node (lf 136904835915945) (lf 129752707727386) (lf 136904835915945) (lf 136904835915945)) (lf 3424553))) (node (node (node (lf 4765048839) (lf 3473779) (lf 4765048839) (lf 4765048839)) (node (lf 15906250925) (lf 864776900026302492) (lf 15906250925) (lf 15906250925)) (node (lf 6510272597) (lf 9298275998224501112872) (lf 6510272597) (lf 6510272597)) (node (lf 141303419347177) (lf 130852622024736) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295670941) (lf 878304192119652376) (lf 14295670941) (lf 14295670941)) (node (lf 1515577) (lf 1144030863249358932) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664121374) (lf 1008923977697722454) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 17114816747)) (node (node (lf 121506840682637) (lf 109964250415148) (lf 121506840682637) (lf 121506840682637)) (node (lf 1153027620231119024) (lf 8486529178191163850776) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13134604257418583777348) (lf 108861046964236) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 141304358969569)) (node (node (lf 811043) (lf 963886881576763476) (lf 811043) (lf 811043)) (node (lf 1925339) (lf 9150593952646429409308) (lf 1925339) (lf 1925339)) (node (lf 1925227) (lf 120958090969136) (lf 1925227) (lf 1925227)) (lf 3359031))) (node (node (node (lf 110511187370119) (lf 3383707) (lf 110511187370119) (lf 110511187370119)) (node (lf 130854635823270) (lf 1144001176435408926) (lf 130854635823270) (lf 130854635823270)) (node (lf 6241869907) (lf 1144046258291195948) (lf 6241869907) (lf 6241869907)) (node (lf 2056403) (lf 8781650074967428808752) (lf 2056403) (lf 2056403))) (node (node (lf 10671546503) (lf 1135014318682636312) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 139654084034686) (lf 12953526425) (lf 12953526425)) (node (lf 9371954918371161129118) (lf 1117024664016584800) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224768237)) (node (node (lf 122606218076311) (lf 1144009972192886830) (lf 122606218076311) (lf 122606218076311)) (node (lf 1459221259480481796) (lf 8412471988117571960860) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 61029942616135) (lf 96766418878476) (lf 61029942616135) (lf 61029942616135)) (lf 9482770506747171700928)) (node (node (lf 125356406571170) (lf 1144031966183538774) (lf 125356406571170) (lf 125356406571170)) (node (lf 7449731143) (lf 9150341752166807830558) (lf 7449731143) (lf 7449731143)) (node (lf 1639378441399517284) (lf 122058944790596) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3178821))) (node (node (node (lf 1206988891270258692) (lf 107213927612460) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 106114751783057) (lf 109962840899630) (lf 106114751783057) (lf 106114751783057)) (node (lf 1810525) (lf 9150620984139798331438) (lf 1810525) (lf 1810525)) (node (lf 16712114389) (lf 8191345268403510935620) (lf 16712114389) (lf 16712114389))) (node (node (lf 828750302635278472) (lf 1134992877333479452) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 4362592287) (lf 9297870665461944008728) (lf 4362592287) (lf 4362592287)) (node (lf 794657) (lf 8117197971152999383048) (lf 794657) (lf 794657)) (lf 14093889002892771967038)) (node (node (lf 53330676293661) (lf 109964250579008) (lf 53330676293661) (lf 53330676293661)) (node (lf 127007083520135) (lf 8264925057125391384604) (lf 127007083520135) (lf 127007083520135)) (node (lf 1908841) (lf 8560181039900245147660) (lf 1908841) (lf 1908841)) (lf 3244301)) (node (node (lf 1384489) (lf 131956697292900) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 8486511167091189219358) (lf 14430150867) (lf 14430150867)) (node (lf 130307497500845) (lf 127558247841886) (lf 130307497500845) (lf 130307497500845)) (lf 3293521)))) (node (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 128105521160329) (lf 1144052853146370172) (lf 128105521160329) (lf 128105521160329)) (node (lf 1761367) (lf 1135017068535447592) (lf 1761367) (lf 1761367)) (node (lf 9372026984762366017742) (lf 8117450182627737239578) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1728659) (lf 126456924602470) (lf 1728659) (lf 1728659)) (node (lf 1515701) (lf 116561655496788) (lf 1515701) (lf 1515701)) (node (lf 8265136760400524181660) (lf 1144024269400817728) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 2056315)) (node (node (lf 51129505521691) (lf 109964250382376) (lf 51129505521691) (lf 51129505521691)) (node (lf 70922862469153) (lf 963880281621315608) (lf 70922862469153) (lf 70922862469153)) (node (lf 8634112179769926238370) (lf 127552476479496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 70927023611969)) (node (node (lf 106113677861009) (lf 123158724870211) (lf 106113677861009) (lf 106113677861009)) (node (lf 1486246157188972610) (lf 1117002669220626460) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132506789388457) (lf 1310752) (lf 132506789388457) (lf 132506789388457)) (lf 3195179))) (node (node (node (lf 13355901063) (lf 3408249) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 1008892088102420508) (lf 1433647) (lf 1433647)) (node (lf 6510272537) (lf 9150449846254446313516) (lf 6510272537) (lf 6510272537)) (node (lf 1153054011731837160) (lf 8781650066171335786528) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 116560313417874) (lf 954870333587488792) (lf 116560313417874) (lf 116560313417874)) (node (lf 8120639541) (lf 1144031962760986710) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862871) (lf 1135030264822464608) (lf 140202833862871) (lf 140202833862871)) (lf 16846119099)) (node (node (lf 18144022454295) (lf 131954482970668) (lf 18144022454295) (lf 18144022454295)) (node (lf 1153027619828400288) (lf 9298194924635115274264) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15906676963) (lf 129751768203276) (lf 15906676963) (lf 15906676963)) (lf 141304358772929)) (node (node (lf 12148088995) (lf 131955624009812) (lf 12148088995) (lf 12148088995)) (node (lf 14832738501) (lf 9150611967044938924060) (lf 14832738501) (lf 14832738501)) (node (lf 8255299691) (lf 130853695766576) (lf 8255299691) (lf 8255299691)) (lf 3506487))) (node (node (node (lf 110512261243017) (lf 3539327) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416622121) (lf 1026913083681701928) (lf 35737416622121) (lf 35737416622121)) (node (lf 8255168603) (lf 8486313017503677579310) (lf 8255168603) (lf 8255168603)) (node (lf 8389599349) (lf 127556503011396) (lf 8389599349) (lf 8389599349))) (node (node (lf 1253401) (lf 109964250284060) (lf 1253401) (lf 1253401)) (node (lf 16711622809) (lf 6198808653873847435288) (lf 16711622809) (lf 16711622809)) (node (lf 6510338141) (lf 9372063005305799114848) (lf 6510338141) (lf 6510338141)) (lf 141304224719069)) (node (node (lf 8191210140627843104918) (lf 1026927929504596020) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 954875284611965122) (lf 6420241642551826022428) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 13208337187768711561254) (lf 8707655913298387664908) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 9482761497348356702400)) (node (node (lf 6912548903) (lf 1035951068926492768) (lf 6912548903) (lf 6912548903)) (node (lf 16040845519) (lf 6862999530218191224862) (lf 16040845519) (lf 16040845519)) (node (lf 139104396091627) (lf 140750642741316) (lf 139104396091627) (lf 139104396091627)) (lf 3293509))) (node (node (node (lf 918820095555379338) (lf 98965711314996) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 132503030833321) (lf 131953073455150) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332555767837) (lf 9150422829054728552500) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549813) (lf 8781650085962545086532) (lf 16980549813) (lf 16980549813))) (node (node (lf 50031738724379) (lf 109964250300446) (lf 50031738724379) (lf 50031738724379)) (node (lf 4228243487) (lf 8486258962213521129496) (lf 4228243487) (lf 4228243487)) (node (lf 141302345490593) (lf 1114120) (lf 141302345490593) (lf 141302345490593)) (lf 141304358887615)) (node (node (lf 88521357631641) (lf 1008913531800387648) (lf 88521357631641) (lf 88521357631641)) (node (lf 8486430125394151096454) (lf 7896017197248293535772) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500738601) (lf 8707854071681992327180) (lf 66527500738601) (lf 66527500738601)) (lf 3490073)) (node (node (lf 10920724719606218145800) (lf 1135032459752079460) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14430134419) (lf 9150611968144450551838) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368015970476) (lf 129757942218856) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3178845))))))
set_option maxRecDepth 524288 in
private def p31057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37047c481671ebe3ddc4574f5f82ce1c747bb8f73114e3eac4554f599e6e37044d883b90762135c7c9890311f61c7c4884f3793620ee41d88f3709ae3e5279bc16700da01ac0498f951ebe13ec09d4b2b9e6e0a6a46ac8d5132126c67c4816700d62cac7ac809311561cc47b5408d915602344d84b2b82ce01ac0498b2a9ed7059c03580931ed6142a7d5c2df1d9d0236035805b01193ea603683091f4f03640ad4fa38b523e3a595cb2b110d3e76185873d06793e560b3806d02ba3e527c4cf8900d6059c04984f7112d3e260b3806b1f123e747d1816706753e960498868912711044494fa39f12059c0358fa31f393576036806b1aba3514708c1231c213e8e3a9816700d63e8604988a09f3f03ec1724f9d8126221a7cbc06d1f230ab4154815a9f0f01b47c34f8982ce01ac7c88dc10e323e247ac8093115d3e267cb8f889f231c4c7cb8f9102ce01b403580931f123d647ce886502ea04ec4344f9d915e1a84036816702ba12a403580cd02b60bc418788831f3a1bd4434885910a21f141728d5d823a047c6ae4f9d80da03340ad82f102ba12a4457887f0d421bd47cdc7cd1f33215c42a4f979f220c6c0b3806d00d604f4049813b1ebd3e460b3806b1f223e5c27d80931b823dcc39188a1114e3bb42d3888a9f2f3e447cacf931f13059c0358f889f2736e403681431b153e460b3806d00d63d640ae84fb0126370438c88ae931b05844c64f8f85ba1a5a7c6c19d06753a660cc833a90ff01b406680b102b621fc1848e99110d1f6642587d89f1701ac0484f89812621b27c3c309067a0ab40ad4f859d761dca7c1c3411ef700b47bd80709f0316b477e4f7f87ee10c27bec34100e63dee1aa8f798ef61f2c3f04f7780d6024a7bac80710921fba3e9c7d30faa214a595c16700da007c00e801307623dd40ae84cf062e056c595889702f221927bac86d02e6225a7b9c86d02de21927b8c06b00ba02423d7c8430f5d3dbe42b87c291ab27bc0bc88d49edb0c4c1264f6b89323d7e4348f5f10d93da62c98f649ecf221c453871d115d3d960f485709eaf0c1c7ab4f6385ba255a7abc1e504e209327a9c5a30d2d1e2e17e80fb059603143c54f498cae1b9a4f1c3150c45261e4f18a0b0e4e261a780c67b1e913bee16a830b05120cda4bec97d1df5284e4f1871b14251e2e0a482a71e021e2a4bec97d1ea51ed61888f568ed31da43da4f618d5e1c227afc16b110d3d7624c819d00da01ac09d4a0f941e1c8c4c34f5b91561c8c4434799905e1e627acc06d098a05727abc06d1d593d2e0358283047a00747a54f558bde1ba27a9c9950e4e27ca420c84310813d4633d86e692fb1c6c38e897c9e9f16743234f4d8c36094279ec06d1e793d2e2f581d49e93179c3724f478f5a20fa0b0c16113de1c8c4be41618e421c9c4c8415d82ba0ac40b04f458cfe1b9a7a1c67f0d5e1b9a7a0c7690fa53cfe28a85529e7b0c141744819905e206279dc6751e720aac34b48318cf20b4c34b476b8ed620c43264f398a2a15c279bc7cf0f5b21443d64f358d761c32799cec705391ede3b587b7054d25ce3e8879790861e5a40ac8571029255e33986969287255c4a1822312e53cc6357865a8eff037415a47678ece1dfa797c6bb0cb5286e035801d047a074a50bca1714361c644c64f2d8e4a285a795c81510ae1e4a794c2310b76176a129c6af0e15094612882af04a53c9e0dc81f49e4b11a408946ed829e053415a46e98dda193c3744f238d6a0bba790c0d11e3f0fdc2174f1d8cea2cba762c2a71d8a1f3219fc1ed0a3a15ba19dc33f05520cea78dc2dd0cee1a6a676cca919da1c646774f19826a105c24f407f826e01fa78bc6810aa53c5639f8f1386161c32788c2db04413c3e0998f0d80d601fa40fc2d7031203da197c32f06520ad23efcedf0a521f7c2c087658eca207a785c06b04760f240404825904a1f6e41d87da9e130b541108f07855e0cda782c3c7027201fa781c2d90d393c0642187ba86ff0d2c1bf4eff80d60f0c0404efd85ba1a7277dca1b13d21c7c4c64ef19de20ac43874ef985aa0b6c0d74ef78c260ef41fe84c70d723bd621782b10e192176327865708391e8e11a8080848f0c0437b824710ba20bc3d14ef381a63ac2778c42f0cae1c22777c1e90ae52cbe16e869a9657033406584d30772009a594cb2916562cbc21b8b349ddb0b7c34e4b2d85be1a6a594cb27165a10e45944b27887a110c5934eeb83e23ba628a856e9dcf19d434a4ee581b2133c18b842f0cae1c32771c07304c63b863ba884b0f491e76424879c9dbf0d04294802b06ad1d8e03987770ec61f6c1ab4edd8a52176276dc3f90cb51e863b287a09db303bc05c4ed788d6196a3cfc84b0f3d3b5623783bc9da700d40254ed18b8209141124ecf8ce61a62766c2d706793b2e42888328fc721243f14ec98b761762763c2a70f563b1642b87b69d870c1c12b4ec18426019275fc21b00c93ad618b86af1d693af607682b49d7721243c04eb9904e20243bc4eb788fa19a43684eb5898a1cc43864eb3814a009a758c1e905693abe1888ead8d760bb2755c1c1004d3aa61e183609d4f0b5c0cf80f69d4b1874751c1f10ae933a6674857b18693a860f4856e9d3f07a42cc83730ae13a76068842e9d370bcc17a8c629d330ae41904e978a1e157274ac1bd004d2c3e15c82c3161d) (ReplayFast.packedGroup 6 0x3cb216ec2dd1ea53c962c48f3a9df71cf477d4f1d80da3c9208ac06d022904460368110822f01b408b411980da04621c1c34b07050dee1a5837a961f0b14587411380da044a201c34d0805020e035808280fb01ac03e435f86920d7a1c0c34b07010df61a5837c8a3f0d3c28f436386920d8a040c06b01010d961a483648b47168c78e4ea986923aa2843c405093d42162b581f4a1070ad40789081853e02e21b2c3bf082a15441b2507f87ba0ef282cc46720b141f63468ad2a0f703bc83cc21300c141de2308423073e0dac3f5884b0fc941d61d083ad093d20b6404882c86c30d241ca8360a0e71bc43065071826a03bc0d8477590961dd2831c0ef20c541be19690688eeb1dd48365069807241a2836c23100e541ae193824b0529402e042900aa0d300ec15a5063a0c602ea804c06b01124022833c3df08c613f426950658fe2212c3ba823100e9418e00a80609e573cac1005061805a41827d7c02920c11f2e1a48fae8ee31f2c3b8407f877e01ac03f50619f2601c282fc0351f9513b607284ed02f93b2e01a89308f730a9c3268ecb0f71417610c82b4a0b70b5c05c505988ca196a3b1c02d0ec5415e09d8a2e843f087c15a47c1854e1f543e05055804202f2706ce0d1a9e351c08f8d649c1b383408e81231c2d383671781211c19414e4258774a0a30d341de504f86920d8249ac93500e141364bf89970e36263a770c6b90e1930e601481fb00e63b84134478180521e0261bcc3718521c6c61c4c55847a3152176c30f05d924d63ba884b0eda24c60728048922f245c49a825f1261412e54e8a950e362a62279c4f309113e9e1898fa6a093196c80c834f0779411e1e78dc49fc33f947f05045835a06a416b8336a0870a7c0e8504187ee196a419c8330c9940fe096809d017d40f600b81d2a077005c0e850398ea62daa3c6c80b0f1940de0028228a06b0d241c58faea0530d248145033805a14a43b1503189da121a817c7030cb540b61cc840b07da121c815c8010fe1208e411884b0fe13f5e27881231fad408e0168fd500e5013e1df9022809b013c000804c9e0b01ac7825029882e0d92811c34920461272813c415081e4062812c34906c9207e066881ea0471054207901ca0430364218424f83ca093a80bc463202d407e16f82b49f2f118c7cb47918f961e4280ed0190779406e17486c0a03317342e5865aa02f04e4251501587a2378a809c3d307a23a12808c22f0bb5403e09a849ea01b07ec025500b80d640261e3807ea00f037c05d4fc589fe3f12802c70709ad400e37e8624a00313f478cc3bf1e313ffe35a82ea9ffb0d3c32d4ffb85ae0cd27fcc2d5066d3fde07982b49feb03bc031477b8f961dea7f9c0ef01751e3e415878e9fe31e941324801909620027f7c7f11fdb13dc1f64feb89ba0fb27f4c46309ad3f9623186fd1fc93f9e2318fe589f6135a7f0c4fd1fc13f8e27c83ec9fc30f1c09b846309ae127c25187030cfa1b927efc349078615241b04fdd80da02747924fdb80523f327ecc4f507d93f5e03a8fd58ef61f2c3fc83ec9fa700a40394fd187da09a47e7c7a90fed3f361cd8eb88f0301c43b987751092212c3c0876d0206002402546938d26196a7e5c02900953f266e183bf09d6371a7e3c6350c49354627b8d509f8b1bf426b4fc389d634e27e0c03d070e0dfa7dfc2df00c13ef61d383a10c62159430f4eb99d7201ca7ddc32b06620ad275cceb90bb53ee627584f71c713b8e01481fb1dc53ede1e88dd69f6b1b0c2ed47a990121ea2402c7f9100a0f941cc84869f6713d427184eb1d153ec61a58eb1056a0dfc1c081e307620f6c01383ff085d3ebe1df841706bd3eb60ef8e969f5313c41f648279012209a79ac3c30105136616d80f689ab13641d684d48c27186430983bc9e5b03542174a1f86223cd250bc2e90386283e04e8026932b0b741104991942e283c4c887151329283e38e8723143d26365078a0a91f723ec0b0c98d02c23cb44f44d4d9a9a0484710490f855a0aa40b248fb91f6063c485cf5b114d23ee47d890f0e46242a7cbc4fd09453e560398f938ef61f2c3fc83e68fdb1fb41cf4f89868200b41f283551f0f1f643f84f77805a01cc7b9c3e51ed71dec3e587f89ebf0b4c05c4f5d861e0ba23e1c6a705fa03ec17287838f86215c3c181249eb30c2c19b4f3780e61ddc025876f90761dba6aec8a70e42225a4d8c2d911ab169c34e487f849a07c430f408d9f1221fc455808d02ce0cec46a808d02ce1ccc42a8f9491ab21fc7c488ab11aa21fc04681670e963e1c43648d590fe02340b38f93136223540b68d5d112e13ec19d49b19f2621fc0468f891362059c42a88ab0e660cea4d8c87f011a3e247ae88aa91ab21a443fc1671eed21561dc83b109ae3ea4268408d9f12059c42a887f011a2352449c84b104521fe4d881671e6e3e5c42a889300d6024c0b3806d077205741d884d101b2056c18782f10952225c44388af110605dc0bc86ab10d2219437a885f1e8221fa449c7131d9e25f242ac16700d6024c7c488ab10aa3cdc036816702ba13047cb89b11eb237043a188a7112621927acc7131d9e3d9a42ac9b1115e3cdc0b3806d019a056c18788830d563e2445582f102ba12a47ac8dc10dea13ec42a8d5d10ae21a43e6887e9eb31c4c7d58f669e6f26c47c48f371eb23d7c7b589909ebf)) (q (ReplayFast.packedGroup 6 0x446630185fd0d6244628ead1571cd943f610a90fca3a71b8428084a323a30edc2fc51cda0a647343f883e4a39f17242e38415081e196a8e6c0350ee61ddc3f1876f009210fc1b551cb904e17628e4c7bb0fdd471e0448f0ea38b13c41f251c38fde0f8a3b8c7710ff13b4e769836ca3831b8424e51518a9e45428dfcfff023146f63f387f2a3773dac03851b9a056122a8dbc5d9236b208c42151b3904e1fdc1f351b1805246be4218f6b00e546b622d839e9da715ec76951ab846235a228cc34b0a321454013838106fe0f6c796501d869640728d4c3db06fd469e00a8066a34b11bc0b151a3810e42928d0c1cf01814276015909ca33f1714312519984564662818c7cb2062404a8cec21704163a548cdc09b056946667da84a4a32f08fc3115195870a3f7a8c9c2eb0d7a0ef28c8c6c30c01443601380ab03ad3b761178edc87af0f5c886518f8ee2012a8c4c5150cb540c62a48394a00f11b4235853c9d7716ec11791888fff116c81841038056401a001d0310ffe200c75d87db0206000c1aa518d810608d404a518b8b760e7a883c38b220d46160969184a3131eec41085d8a30f04e48c2c2351e6940761ee901ca30716ec1178224a30316ec112517f822e44cc089517d857e1a3a188c6bb06221c2a8bdc30f022d45e60438239010145de04387a2a2eb11cc238853d8a7a152c32d5173886e0daa818c40b206145c61c387caa2df016c05d421f81b210ca107c20f043d420607990809dbb16ec76e516d88c245ae1ec87baa2d3104488d516787fe10c28b2c12f22c7027408b5161877a045c35e82eaa2bf027c8aec4270805456e11885d8a2b3118c1de51578a92404a8aac1c7004d454e0a18461020544c61e09130a12b0e942398471212a40922abc3d70aad454611b81d8a29f446c1de514d83be3cac7d6514b81e641a28a4c01703a9451e80c8ed4a2570d2c8954b27825e2c9a8a2c06300ce084c049514381d60ad28a0c041056944fe18782eaa27b0d3c879513b8b72176289cc3c50dc6106425251378b8a3b560368ed4a26b129408b9133861e3ffa898c54f219d44be16880f6a23b4474038485187ba2142270c4e1090944b61e4823b010544ae2e2907ea253016451d51038cf2440a893c117031e4496251814f1ffd448e036809d017206fc013512181721a1405d511f8a02128a88ecf7906ad446e2e491198b8e196a885c3c52215445e045854f046e084c0e9801720514456211836aa22708b42e08fd30ef61fb2888d0590cb617241de50ff8c5617142a290fea21f0d241e083bca21b17041cf510b8bfa18043708644a2131bc4394c68d0e51401e1aa8049080a401a883c3c10a86413a86fc3c121bd3f162e283dd0c563f12882c1bb0ac6147a881c2d30d31440601081d2a1ff158487950fd846e0a5a87dd05321f308b403950f788e2196a87ac817101e14ba879c3c50bf2414637186db20b2414432d50f1846e0854877c1d3004202ea867c5c5046e433a876c54f202543ae236865aa1d3085c03050e78dba196a872c3c521c71b842fc50e187820e1c86fc54f209d437604580ef21753ebe11b8faea1b7153c81250d986221aec38847bd8a5e20443de50d787420ebc2fe50d590321df2869c0b703b143462e290cf8c5e17f2835c5c50c5617f27d7c62f0116084c148906b052e09247d78ebd81ea3af2866c42b01b9432e3f1836ca19318e42a285fca18f084c0e981d9002e02c403050c58782152c300867d2049430e33e86e6a1830f0431c85430bf942fe37e8fbca17b086c03050bb870e00f403150b98dfa1342176c6bf05d942de06980d7004d42d61e18f0ea1671b242ee50b1802a018a1bdc56506f542be0428f0e9dab0f7c76a50ad8a42101481250ab8d92176a854cf2106f93f861ef8fe0a14f41a403050a5846a01f2851c3c31e1915860dd8560a14320ac40b509f825241ba227c68901be113a848c2c3212142762058354a13706e401350998826196a84bc129164d42562a085510cb5424e2378836a1233b14191508f9e821932846c6fd0eb5422e01e838700c9155e2ab836ca1130b8c114506f813a044a819c32720dd40b60148070a05303bc0305013877e40a2802c02d06a93f961c287ca9f8b15943114fafa0de01827b8c2331fa53d4e07480f105693bde1ee837c8ac314ec2b0851e9877091461d4b27813a02ea431c417077e3c641b2902508ca119c2a0865a90c3086c03348578d760c4417548518aca0dfa427c6191ded212e275902c90930f3c7d74843879e0f9a41dc341206520e61198fda8f1705a43c5483787be3f1241ac3df20091e8e03587a290671124593435586820d521a9c34106a50d5e1a0835686d30d0c1b4436d86860db2417c57919890dae1a1836a90170f3c80947d587be3f923cdc7d50f351e1e3ea87868f7f210c3df476190861d821cfc84b073d004642580108f0b202c3c24811905e2042415c85110652076428884e901f214440747c590a21f1204cc85701311e2642b8788901320244314807905621823fec82b0ff91fee41d881c8fd720ec3fd47e790761f9a3ddc8490f751fa642488068c9b20e432647bf906a19323dec8370c990e7e3f5839e8f771fa41cf42a78f7e0a9a3bec7bd054d1d863dd82a681331df404c40118ec2004279ac06b1e6926c63a789b09e770a2c7b84f2d87fe) (ReplayFast.packedGroup 6 0x49d61e983e8a4e73c2c0cd912c8b7f16e42df87bca42b485490d506b8a8a0f2411d906aa4e308bc2dd83e90bb3208c2ec526f80560d52936c38b209d1f963f28e96a4d70f141db85df094949a601a836ca4cf1b0c2eb5265846601ca843c11b210d498e1198fcca4c30364217525f8a8a17ea775c5871dd548fe27b80e5247d49761c28549209d200e40187db06a53e167c28070a383118c27d91c0a4b70e1486f5141807e450292cc3c306bd495e7b5884287d713d41f55255810e0e3a7fcc2871ff1494e1169022a4a341540eb524f80f208f2926c05b01ed492e1758116a4933dcc038507f869641fa3dcc50f0f71491e08e91f886f70f741bd524585ae0ce2921c0d10861490615882a901ed48fe026876f0fe60fb291ec80f107d48ee5238a3b087228f2689cd13009148e65238443147d48de140833aa27f045c89f8112a46b02f4919c02103a948c627483e4a45f0efc812522d898a0c5c387522b851a0cea8d4c431235210ba3b0c2cb018a1d82914c0a9004d489e02f85ab072948962178832a44706e41d983b90076009a738c2372299033e1188e708197033c0658026a44300ac024521f805a01ca90ec1c90d0d486e2948356a23b18b48a64cb9805a447265bc0d5004d2c96350872f0da22c8640e8858963f2c7c65b8b21087a2c9265bc441087e32f258fccb7163e112465c521989c6485e1e883eaa42b3e1c1f3517d9f0e0d4a7bec66522f9334e3b48852978715f45e14cd19ede2132667c02d1ef9333601f837e973b165434d4b29990a2e7407d8bee90672ca44198ccd087e10ec6684ccd999e11146694833888e20cc2208ccca337466c05d521384360242908cc1d198215fc662520f8b720f4c3dd4fc78dfa3f1a8e4d1c907d148363f883e6a4170f44904d205240f1fc4901520588aa0f441cf44a78eee414c3ed87f106aa0f9420284dd094312841d284a6a40713ac1f24d1d805a3472900c5bb045147fe01a836aa3fb13ac20583e523f73e1c1aa51f9805a01c2815d02b07d145e61e49178a3ef077c2bd8204a3eb07440e9859b1061180e38787090552193c34c45ad8b5a2cba2fdc5fb074e180a8f9c1f10add47c61b98f7f056615c278ac6af097e3c528f7c46f022907ae01381eb056925ce4b98324a3db1ac435983bca3d70c0437951e98af23a5a8f3c01703ad089e122822690a30e2401e8850a3cb0d241df83bca3c70f1c09b849ea3c3168c78d8362a3bb1d743ad8673165d1d8e1a08762a3b719a424186d08e5f1a8437942538e5e0c5430d8252a3b31c648ebc2f906453bd63278653097e3bd28eac6150e1d45ee17b8322a2af0f441f18f75096945362e285fea27b1abc386476d8eee414c3ed876d06ad430623183df077942e61f3839b0bb142261e983e6a06f155c78cd1bd108504060808351071d399e11a80829ccb048c8dd91c49c8f13bc1f14e458d861272716c49f094e114c36187bb1042176a3f2c1b503c208923b6c0350eda1f94024804b06da0b1c8a64e0f8b8a44f41de4d6f8f321ec26b5d17b20dd34861008d210a5d359e1db85fc9a43203c3ca4b07876e127a080c10119fd156627d8d10820304041c745438272020a228c41b213104061ca85590a8604044028e44884b116c8c5410182ce15dc1e78035100a13dc07283e50fe21fbc3f987f910021f8c3b787eb0f220dac1b6804d084a077c2a49013204a391c2028451059208043c987950f6e1eb41788299020202548514101880a046c09680b7016605ec2438e0f05d204045834d19825a41ba402c549042a409411a81d9016e020a345c4f71a2624c22acc559071d19366908f6b238915662a183950ab239146ab83cf23a915662ac8d6309ee152480990251cc610140918d210ef620122acc3490aee0f3c01a91571a3213c48e287f10fde1fcc82987e30ede1fac1b5836d0aaa34840728423084201346b381f703be152481284050836104c8ee845108b6116434482c91a8e16bc10091470c7a1e6c6b68d6f0ab21a2c3264d218052347609180709a330f3c8ea8d649a2b0f3c27b8ecb1a271dc41f245438a86367c8e38db09a230f7c85c4543a08e0e546b58cf51a32345468b8d13068634741f287f11c5a3444094809d1cca34842a18639204a106c2098237223139963cf90530b7608c41cf807308a6001484481169c5b200407f8d210a86404c8128d1b080a048422d848681ff1e7c82985bb04620e7c03a807301fe40da68ec4dd09d6138c68d8f191a3935ae1ca90471ad6358c7228e5b1c5a00a473283e50fe2414c039822b0462399c2a186392182180c10a81d9204a1ac42e382a32131399626e84eb09c6398c78c8e649ad700d4823839523ae35846a791d907ca0d0c3f787e306d6108c6b391db0f7647742dd84051ad6150c81251db88a6476c6a391df8252054483751dd8fe220043f783430f760f5c2db85bb1ada35ac31585430bf2404c36184851ac9476e229845b200235928ecc4dd09d6138c6b28d671e33118c78c51d7a08e0e548ea838ea1e3151487851d5805200d41a18577239a01c4039811b045608c48ea84eb02420f943f887ef0fe61f8c3b7836b06da417c0248425084207dc0ef80df058e08043c991d7013a02ec890835d0826373488c86391b61475e70d854303a602640d98010a3ab47542a19013204a391c20d84130c72))) (q (q (ReplayFast.packedGroup 6 0xf447444d2b89be13bc695532b89be13bc7205111878a4442994c3c50bf20edc24e4add87422b72993c3cf1da700d476952ffa5fe48c2992c3d1264711843dd516b88aa17048b553218c72497a069c0d3019a02e2745c4e909f23a2a98fc02d1f2943de23990f69f0f0d547c383eca63b0e9498dc3b70c01212e68e812320a61fc442591c4a633102c2455317829e27dc84153158d6a19fc7918fdd0dcd4c4e0dc81d2a6230e5c1bf530f87420ebc300530d81b20ad2839c3d920e54c2e01692ff10854c261ab8f87242d4bd606a92f4a51f04a4947496d8cce25b23e9c7230fa54c1e1e791c4a3a70f148e94e4787a6391a97ec23725f9280e15f8a0291ef046c47b4a139dce284a954c4ff255143f631c90fc900b0f0c40250cd807e4332864c2372191189e1848626a57b0be495e52798af649e293ec66524f92e7633b8b9ca12705448494fad8af63eb22a1c3c70a854c163a18faaa6070f0c81245cb81a23dfa2b0c5cb0ac10b7633a82dc95bb0ebc2ff4a9d95b62a743918adca6030f9c97fcf8706ad4bf61e2821d0c7215140ec90cf03a606e40dd85fb0dc24bfc00b92fca5ff0e242ba91030b5d4bf60338fab0b694bee3298698a5f30d5c7c39088a5ef086c0344f7588f2175a25bcf75096d4bd606884292519448e07781292246019a84bc0ef212d278e4f1861e8b1b14542c68ea0a5e713f424f52f19ea602e28fcc54906c5421e802908723f14bbe04392ca9fbb04bc7ee52ed870e413a910c035244149a61e79268a5d70b7c34c52e9a38a3dac91e5191a2364642973c3db07794b968c587f0a5c7029c01352e1891e0ef2918c3d124614b7e22e86d18ed621343684ffd846620ea76fc34d1ff91f860fd87e11dbd44d61e38139013a11a489a8d18a5bb00ac8fe52db825a027408152d98476180296bc52124e14b5600392d1801a012a965c3c30f454ace2bc8ad106e607a455d8f11088228aa514ca2908822ae2909c6770d29481e1e991df87ce1dd63ba87f0a36308c48d8518f8c46188418b85cd222b131438650db870a040284dc46f23bd3e6e1e090249f1700d41ea4f4d890e0f448154f47a05a414c9034d578782436a176c38706bd043e08782ec9643027408c47e1a31e1f8250dc5212025189e0c492448c43189c1d7862094074b447a38f7c93ff0f2404149fb813a04424fbc34b0082426a1eac3d5222927660448f0a93971a9c36849a38cde0a6a4c0c06d00d638324b6c5d50d9d21561dc83b110aa062426b494d8cc215fc49ec2c90d1d21fe1dd83b110fe0942492c0d902c9231e7cd86f691373dbc3d547b59136231c3da92b312491ed63da801d03ee074a463c7b51f16226a3dac93d12da1ed449e89cb13f6231c4c089d913fe1c8c6e0865f11360eec1d485d10bf227dc4a6825f134527de1288f4d0c0a280c17c86a10e5e2c8436749d993b217bc4fb49d993ee1ed449e89d9113601ac909864693b327dc2f78a1a93971ed449e9103113601ac00e81d52426284a463c93d0f6a0eec1d4806b003a272c46389fb259e3c0c11e85f90b520752463c7b5118e226a4e5c7b51136440c4fd88c7918e48da49ec9d911351ed644d87b5139624f24ecc28513ed25b6035823c927b27644b687b500d624f479e89c31302253412e92cb1aae08c472452cb803a074c44d92b3851627da7c5c01d03a64acc7c549a3924a3cec4d149d993b200740e992b3127a226c7c5827304462532959c89b00ba268a4ecc7b51136272e03589f7050a08f24dec66b05351ed64fb8713113601ac31d862d012609440b3894d137a27ec3da896d13962604463c1a5033e276422488c693970bec2e887d313fe17bc96547d3858a197c35383230fa61b3a3dac9fb113601b43da8f3d05d20bbc79187590562195c0d084ff118e10bc22089ca937b18ec44d806b012218dc3a6801d137a4acc59781d4937b276400e8679137a0752969c5a91df94b46332829aa59f1d1416c8ecea59b126428552cb844624f24dec9a300be231c224844513f63c6c4de52c9803a4b1e10981d2a58b19cc34a52c38f5e0a6a4e1c06d13854b0635382e4a57f0c5438752bd8e324aee35086f4a5730c343124a13803a440c77e81d491db15f44764a0b9426282a738c62f1ce14ade2908cb8a56b19e49594973858225cc10052b385a61a6a4f7c3bb075208dc2ff48f791ee27bc24189b893870c3417448f791ee11fc24089c291ef238423e88f6920312b42588900a5630d2c1a69242a55f226444b8026a55b036c1ba8f7e9eb30b6439c8f58a55719dc59652a98e02055426b52a7856210ba92bd25700e94a963f88842a47b048c03a452d8a5a48f434752a380c616ac03052a1908643ee87d87f0a53f08342b38f26a53b00a494dc07320a61fc48445299825a3c3294bc3b50c51089e2e08226a52b1fcc7f64771806a1dc44215293807a0192948c3b5004d4a3e04e909f08e23c74946d121083a02ea945c017067e0dfa944c03d06fd4a1e28a856c8ee31dc40254fcb87ce1dc47e5505f90861dc482f414d814205340895285841606e40e85283813603ac05e52818426022c14b527f8a9a14fc32d521789be485a7e4cfc907d939fe1e983d11cfd359e1d28d66a4fb0afc14e527b85fa1f0293cc1df0abd49de0dc90828abf143c2af4ed380561fc43f787f30fb21f8c3b78ed306ad) (ReplayFast.packedGroup 6 0x33fc6e686390a8a4c8487e8291266a074c18383390372095c3708733219e371c7de90470c990fae6e58d9f068233fc1f5811b026a20ee9e68f7a87d7085411580371b9a4c849e585450fae18e41f58dc7279a20ea1f5c22b0a8a074c0dd8025003a44040ec8d6721fe474c8888dcf1ba2440c208840307d648842da85af06e6371241dc02d06820d547bd87db02421fcc6c69217262d1f5e31c90d68aaf155c3eb4037846220ec01b8dca8fdb01948a580688ef70a4414b8307065e49123b1d1030d3219d40ea4295856a3dac14a82478616189201bc231276a091c9e2823110a218142bb8f29005a01cc3bb87db0ee61f8c3bc87a10ec614943bd8ccf0682368c1e785bb1eee1fb421b9173006e002c3568228a78b08c4794802d253636b27b5c2491ed54eae07590a69ed7092c15a4d1d9ed6347299dd21305c144ce76786990cee129279bcfdd22ca44cc99d4d03a75e0752123c247046220ec6e54cfb89f642322dfc7432205091e79485bf1a0601bc0478259005a0d4467d821504624a6c3b180731a1a148482986330fe20a547f192311a1e341c9d582468b7f340c0378f29011e15dc12c802d06a208c494d807320a616fc3f88f371b4637a410a92311fc6378c6f582478dfa0e3c52d8a77155e07741234f37805a08c43b185212536085479b863d052a373c9d5c5650c421ce42d74f37846200b403990530fe23ca479b8fe31ba13cde7ec8dae9a073cdc9d593c51a05501627b8f76a78b0f3c01691dea7573cdc2bb8259005a08c494d80730b7e371279bccff00de3ca404793ab047e18f42bb8259005a08c494d876300e61de43bb87a10ede4f142b29181001606d40248f37058e08043c988151d2e2b429f9c3ed09ea38229d5d3ab04624fca9d5c23f1e5208c49f5802d00e61ddc3b787790f424eac6d7504b8dde412c38e871f158d4fbe09493eea64f4c9c4215403a74620b43fb9088a8031b249b553ff906207521c0c03d07014ff60458ec0a7f745042158382a0f7022c83d53f9a06641e29fbc5b90bad4fd622a8484a67b4cf484453f3a7d6343a9f8c39d09094fbe04e9082a7db04d483153e9853e45029f3c3cf07c54c5e84d8dc89e5308c4794509f88d2053409a806d08d2427c04e93169e533ca466793e7080a102c9f493eb89ea408a9f4c02d1bea4c7c8a986c31f994f9e26e9022a7cb0dcc41945db8736176a9f1c5670b5d4f8601e8ec0a7bf00f41c653dd8d861d7a9edc9f705694f661cb8aa8a7af0e2401e8ff4a7ab43dc08c53d3880a47ee8fd83e6a7a30aac12b529387124a4a794c2311e524f3e66793cd8816371a9e5c5470cfe07629e4cccf081637ca794c2311e514f1e10a85b48b7f00b42df4f29999e101401680730ef2209c2808f2922a54f16016807320a61fc48448dcea10f414c3ec908683d707bc0f544f38d9213ca03bc02d093a128c202811b00ed4cee097933aa78700b48d753bf8d864efa9e0c405277f13f48a953aba75624c29dec3b7080640629ddc4f524a54ee61e884e3045a3dda85fd0bf09394ede1e884e31eed4ed60168fef80e6414c7f74e35823a38d29d9c3051ffd454e09a84a09f0b04747c29152a7630d3c0dd8026a2a704748a94f298d863ca29d1c3d327451db61e9931e8b7f0f3c3b645bd8b7a16fa87dd0fb21114ebe16682b4a75b164c32053ab801646029d4c09f08394e9e27e846310694e9630d861d0b5d4e8e2dc860aa74316ec992539f853e03029cec4eb26ba470e1e991c2a73748648de83d4a733208c1f1539783920302349c2b520ba1a4c2d7539588c2462a9b4c40b09d60d0490c87f126d248129c9d21925cb118497253918fe648629c7c67f09414e367968382a71703d48745389860e0cda961d2c30f8d4e1e3a9833aa70b108c4ce538386161c3a8ccd2050fe104c61e3813108d2466404153818b723ed290ac02b24293cae22a918a81c73eb40ef80e31e554dfe0e18026a6fb15ac1c1537b881613ac7c35379908648863f887d924de1fcc3b787ef0fc60f3c8ff843b24414dde9b687f126eb1f6484e4fb58a864d941158fb4820704b404e803502054dce0dd851e904b2094808c5bb20214dc62aa837ea6df08ac2a150a187e642829b6c4eb07d94dae2dc85daa6d30e743ec880106a6174c24253678e061b029b2c3c7027212929b1c021017d4d8601081d6a2c704b48b150f58a1e43d42ae482b9056205c7d6535f805634529aec45b241d4d6e22089cea6b3091453f4e5389e2394a9abcfcf04c510261c68aa886d303ac04d80ba806f0da41b58001006e0d5c1aa8e970cda10248505355842e082c15a535384c2097460550cb8fde000486545578fc6155a9a8c0eb013603728d9d1b31db94d3e1f990a10fc94d363fb882d266d4d2e2948fed0fe2224c7645349a03218a2001c40b08b6047c001534789d23ee294ac40506a5486e90d87db25294d162828cbaa66f170499b5043842e410a9a1c02103a13b261178ec89e3b116c78e5341848a183278ec11f090d028606680a11e394cfe22d91c5267b483c3f7505d841a417299dc46909494ce62378b20a66f091430545d98bb248c28b2c46922c94cd6108829f03b14cce590813aa6630d2c1c8888ca65f0e941db85fea65b38740908e6ea4d70f142fd926b0c013de61fb841c87d70f4c1f5407780ee3de41aa4e8987a6)) (q (ReplayFast.packedGroup 6 0x3baaa31c68d1ba133366668f1ea24b3f748929164a8c3130478f545f8d923742a2ed1030171516e3468cc4a8b3414c93254578c360c54385545585760812a29c01700c9093e13a824ea8a30c1c18981ae995733b46788caa9df30c4c12a4cf18e3a33c2655c715195533c63918cf0994b1c5438d8ca4921f243c77c544f882e44d288fc6e1223d3d3626f84551e9951363f8889314363b22a14c5c9075e00f4176942907ee0df2a25d33323dd4b9e237806d06964b9a800c463200151261ed923d807a0dfc2c68064a11b13fc846518988d611b41db83df0dfa18b488e85fd0c3e1b748c4502786960d241c6888c8d47409ca1345d38fe2414c91e45118a22174c35187bca3830f148e0451d83da14742b852ff882e4bfaa23c133214702148515445853604943c287b2a8871d3c2cd8696a88303441b980f722ce15c402b81ed004d50fe16c8675287b1d4434c543b8346491419d83072482016c14854398e46280a8bdc16f22f5081614d8d6f040950de15e829ca86b166c773482b8a1e20aaa19cadd0c49492e04e908100da2174834924b016a03ac15a93550372075401386811dbd492e04e885d224210741fc924aa8632f345e4871b176950be7d98ab9158e10e45584a9b8e2a2a6aa16d04b159550ae2e3851ea85314f4976542786920efc8605425a292019aa11c54f03a550861e286e12239507e0998094a83b19dc34c523d845a48f278ccf1924d1506e1d383a506160c1436053e1870e4f8207fd05320da001c07f5419a1121fc47ca879f282f0014768541587be400aa09c237042a15140ec541188a6478aa07c5c5078a43027e7c08507923c3a5c8c3c3238d2c76568857d14c52b867e783ec894f00b465c80730236129a203c40b1e3905c620387be8213042409d416d82da05c40b48b9082db2c740b68ae09fdf08c47f7540d80523e52a05c0871e093e1611a8542926b0f14895400980523e1408e80091269502607b80b8a80f014407b540580f2024aa00c0bb05a202fa9fcc3c522321b8c2fd515b87a6404c29083e70fe2224c8ad4931a7da001c49853f7800e483a9f6c00d241d4f7e0149206a2e71de48b99012a2b716e48ad53cf9e3e12929e6c51b0add4f1e8da936aa52b148494a4e6d9dde4a1c73651b78b7246da9e2c09d02754e461d684a49a5308542a28d288feb1fd48e24e45877e0d9491785210a82175c82c8e44a5e70e5486f52678a42499a411ce47104650023f3c7e71f1513ce22d811f09e549ae36493f6a39b00041ea51cb816a07628d2c12d2145465e27a8cd48fcf1f9c9c851738a42472a8b6c6570dc945660688432a277142466d4f49904644ea3fdc7fb0fe5383e2e0916c9b070f4c1e88d8286ab194c7a44071805a414c3ec807106ae0d5408d8e0ea2974ac42684d1d9a3a4c1a067c0cf145d3a2e2788e8a8ac7158c6e350f18822027c05d4c1d998a330c2be8c1ca01f0f148074e6d867e074a70dce1b024239b271ace351c3508a60d98228a1a33ddc880509f826a427a84ed1a5022d155e2ab83569eef084410482b49d9728b42bd8a429c63426c6cb4e0f8a4210149354da387a237b2692c28f05563492695c3c50bf64cbc8a584a29a5318e42fd85fd21a20a5c14885c7259e3a8c2d74d258552095a3edcd2b1a4a139c6944773804241540c980be87d7374427c84e71c6109ae95b83eb04d6372c97e8ccf08161dcc6d294050fb60f3c6f988511bc11dce667840b005a01cc3b987e3043a022c077929300c2378401783cf22e63dda3edc3d3280909ae01683eb04d6342403987770fb60d5c29090530fe2333c20292b706a201bc84e93b7239a0e5c6f78df71bca0f1423183db0f4236a404784f7280a222c6d183d31c1e38023d0c463026a4bca2b1c1231b3d0b4e1e291651fba0c3c16943cd82ae0ad2169c2eb1ffe17242fc426b8ac64adc31c83eb005a01cc66787790eee102c3d0876f04d634144988ecb280a002c6f0839b079a0f4c8788df284d74adc1e2806f0ac6059c04783eb06a24edca0283cd07a60f3c135838f1bd2378c446888b0b8a4562135c3eb0ac650141e993b7256e0f1401680730eee1f6c1ab8521199e101431c91971a0e343423193c50b8a4344135912b05a60b7c8e8c01b0179465e1f5940507a60f341cd802d00e64adc31c87770ede1de43d089310016373c878c5c50aca465c11245639b3e0fac2b192b684d715941ee862304d616ba2b1c02d00e61ddc3ed83570a42333c20583510ac60e3c8788d051bc247361e791cca1e3101431c90f1278d44ce5558447144d43c631c813523a60f1487880f11f56474489945638ac64f3a9e2c3db0c7217142b293c513c64fea9e2c6390b8a15947b586228ac708542b153b5876e12922b1c02d00e61ddc3ed83570a4218e409a91d3276e333c20293b501e2158c27e8dc88ac70f142b153b5826a333c20290f0a6530f4c6fd4563a65241d424f8ecf07720edc2d7856321e54c5e07793f8a5ff022c9f652b7806e3732376c6ed20dd452e08d92b6a1ff027409480b8a067148497f4f7b9ace45fc2fd483b87120df2326c0ef00d24f7c03043eb87d619346e580370682373497e8dc7024620ea326c3eb0c9a372a6d1c62f07c60f4c700464d845600dc10e8d9f1b9a022c077863900c240cc14b43eb9b9601bc1f58167011e08ac01b821502ce) (ReplayFast.packedGroup 6 0x4d22088c52103a606e46738c2d184204341978627248a0c2c183877b0162148481e91012762074c05a82d1214a04446b08ce9271e3be26b0c0250aee0cfca20862f1e9241bc6b085291b9941be26a8e351b9208c45ec4f4989aa2aec6e44ef98aee33a483a8b0720b2127c1e28eeb8c5218fa674ce0d1d95339e2909211051a3322616cc210a420c9c61683a319ce0a0c59281ed275d339e0cf83270a420b446738b25052207c47b5825699cf148481e8c2d07460c9c6108279275e07b47934c2d864e148461682831965332e38a8c2a99932aac2bf8a5a997b2d442bf8b9e9967074c633c1b9275d30b62909211016a40942bb8c1e9843148405a801d075202c460c81d3204a0a0411b828324222c9405883bb07720ea41d88577016a0b441518c1f1302127c252874b248a1b941578655052a15ba60fc0ef072d306e4c08868983323cc2bf88d898131c546e84baf978a15ec5ae42dba13a04420f6c1ed05b52d062bf8928964b30b46748ce6903f0b441a5914125c51af695b8dd885b707cc971410d860a0b4405882db021a41a440f45518906120455844c189822a9c2be8b9f18ce332c6598cbd1992120418086070cd22c92260ca6514c2302460d8b51183e308460c83010c0e11fc32f8b24821b2ebc79e82d1060a0bac15a8b41066a02c416d82e9021a27dc7bb86bd0caa215c7ff92450aa24b8c0fa84c10b130a0c31e8635250e074a260c2d10756491405a86250ada16243aa8163098228344e78439137d162619a8f770b2a162407b81d305021fb25d7c2d1060a0ad45a0833510ae02c416d810f248a154479e80b504ee07bc13c92e302c60eac8a58751098222a44df8b4b887222525a0c189032a0b6e18282db20de0ba216dc3ad07660b6a55dcabb16822eac2598bba968312c42578bae95772d0c5a084ad1695231e05380b525c64abc44892b10f3310dc44a46d594922ad423f8ac88cb30dcc218465195662aec21c8ad28aa306e415a451785a20ad40f381e325c512f60f394268973079477c44918d563e6412291ea86df116c906834123150d66a249486864b3d2484442db874a453a13fc26b1ad1003e3cf918b048a003c8c141ff83fe370a13ac38d00d107fe01b8d3281ab291c0ff8a410cc225343478a45145a15dc2bc8a3914860dbc43482751446110451e83731d3e4ab406a93b084eb09d451f843d147a0dcc2e5427585b607a402f822104ea28c41448a3705ea09fc913839706e20d64192833f016a075a192c25910d621a430286150c2218d452583bd091a142c28181670952231c192436f948e28ec91d844706e63a7c5118659248507fe523886b10d229149078a331efa15dc0ff8a3b2476110c2238a3f144628e41b78a2d0afa290c28a8373248645642b6838d07fa12f4308835b07790dbe06882db00be489c1cb80f71aae15441ad80bf013e3cb425c84ff203a18fa0ffca390aee28cc435886906ba07fc521857d145a1b5428b86512912288c05c84490882026c51f8a3d1efe1244246836f07791b561ae86811466199478b85d10bce292493e876910a61b5423b841d07f6522405c41ff86ba3bac28a8a3123e23c5c51e85eb088228bc511927d072e1ec4022805f0f3228b40ee825b03fd522602f8396a84f078c013520f948e073451694270d1e198c9078a3aa84f291c2bb857d1472290c907886b10d248ec1b98f3901aa07cc8aa520f90d621a405a80af144645542208a39255a28f28e1c6b70e1147061e284630dc247042518405238546e61a0916aa32713c48dc91c4a2c300dc6e147018e020c4c26b4b07874e2c1a1c9c34b06920e4a671c41b2605087e260821e9007196432a84748917102c401848a8ca31964328841c98630334262815e985b338c61685791861338e2bf857d19c510ce796802706f2036c219514f85d20bac04e847322c11f8601587e0a00f0d24803914e9a3311bc68c916302b2464a8ebc413083644628e1c11b1f05344e0d48cf182a605549aa4ced87820bb2668c53d209d31260778861807a0e244304c47a41e470a5eec309066d2f6e7a49274965700d468949f3a032509a4eaccd105c9271e2bf94389223077412d8200859f0b3c15a490385722cac8eb4901920227cc4e384b31205240648089d5095e24425eccbd9188e2f6c2598c5097b331245ec84ad17b9312625784b1189132ae6558ced19e232b2a43c03d070e42ec0328f210b1a0e02a42cf0b225a04dc04a5483870e00f40334cab8dde32aa652c71d1949447e1e2911ea2f70b0c8bd534782ce4d1a995c4f126551f4e17987d287af0d0c1eb51e389fa478aa15c53f2855510e16c94429ad702746b554378ce250da8afc46b22bd4e9e0aa93a6a6a300e49a854618cee3de2990c2372641459e06c946081ab03548b3516180da45827d8d1411f6152060d2922aa8ff1adc1de547d8df2187a8f1c46323c551ae044946aa8f712bc6e4547989c63722858c0692162072405c4fc787be3f1aa3bc155034d40ae383832706313926118822d1c91121e8158486a8eb0e1c01e821b0a92019c854d2ed06c60e848545473845a3e52a38c12d00f93afe01e8ebe9fbf0e2c7ef523f83f648faa37c23b0a8550ae0dd8569285551b6099912ca8d704cc8524d13879e344aa34c9e30499519e30f89e31dc1519618f8dd0875f0ebc2fc4eeb8c2e)))) (q (q (q (ReplayFast.packedGroup 6 0x9f413880ef22061acc06781111ad24ebc2d781ed0ace23de1a4838e8d670ec408681890d66371c0908d8c8d67046c4fd43b187620e8c13880cf05a2070c32cd2e300ae03da2b8c0cf05a215c21d8c281023602d41d884c11e1a383425283b3076209c408d80cf016a0b442508571a84e147e0e192e28983046c08680a716390ec608d810d0cfe08dc05383b122ca045c23986ea8763046c14090a503860ec411b81cf0cfe09c405a8e0d093e2c1c1d986b320b21b9428f81ed065d0ec613880cf05a2509c3a592e30c4e49141d583b325620c2ca3142718236033c088810d016a006c1d8806b00da0ea41dc827103920a0c2b881a3098226049c784a50cfe4c143a581cf046e491428485af0dca0c2c26d86570cb115c613883b9075201b4035811b016a127c70683330ae208dc374457180da01ac1dc83a9016a046c24f8e0d04e2072400e8013022223dc6f7832704da033c05a80ef0ae20e3c0e7929f1a0515c60e7902484e30ee41d4806d00d6046c067811104b202d413884a51c1a068c47b8e6b1aca09ac07790db1cb909c616880b5019e0eec1dc83a900da01ac08882710346339c3a5938f00be4b242ce943a84e3046c24f8e0d06661ba46ab90c9183d033e0678271051a26a2138c88b019f09c406781a30666374414684f51545033e6a580a7021a09c414180b1051a429408880b5019e18e42a48d3322c23732067d0a51ad209fc6ab87cb0ae2033a6a5c27105060a3414481d30372514ca4393ae965335a47358e1923560484517427f84fe397a58ec9fb0fdb062426046bd874e4ed22d9cf050502150a16dc3a106fd09c615182db033e0ccc88180ef064e029c05a82711aae08dc2d993af03724cc410481d322aa07bc148427185b6067c19991030b660c9c05386bd04da09c49d781b903de074c9d88b1d22a91af616d8333033e440c08680b1031227ec1938111016a16cc85287ed1eee0a440e783630d792ae61358e5e8fdb2ca46a542db85a20b6c07b45b3842a16d42d981cf19860a423bdcacb157212cc52842db85b604348b280a70162044405a91a309821fb49c7877b050228e23bdc111021a0b6c8b280b1234602d405384c10fda4e3c76087cb04261dec92653bd87020df41ee833e8ef7084c05380b10aa64ef49d8829103de1dea3f6c2d12892084c05387ed0b6a16cc29d8cc320b20a44028915507560e8c76f92b1093e12943a586af28c7136c28454498d3250ce967875109411fb61098281039e1fb42da83290d313b06168810d05b645940588111225a03dc97e8ec1271f35a470c811d1c653b0611b80a70162084c9c793bd05223b0418381ef248a508412b53bd80a2237c8aa538f842608dc926d2c728a609dc5c38b732297088c5b142db85b6452c89752238a8a16d28a5c10d016249148d1914b22060c2c6e8850b2861483e9de8624a12b38cc70c811f1cd50b6e16882db042603da16dc2db065e06e419480b1225e1fb402888df25c50b6e1688329014e02c40868c2101ee021c16d4c21a14a0b6a088c577256a044258ec3490aa515c679a85711c190b6e16d8e0c822304440cf8c21051a09dc58e82a3212a0b4492650958aee02d490889a9183a14542a9834906be07b41d083a7250e18942b74b1d82220a3461082d114e648444d48c1d0a7e0a8c053828d04ee15dc05a8b1d17863c9e4fb856e978715ac2e283dd250e189258ec53f051a09dc140819f1cda3ce42e282af248a3f1c75391592446100c32d86d70df250ca539c19f249916265e48bc316b5130618491f082230444a318a728223130408881c70d06483c610857705a20ccc31d8b1d0a2a16248378552963b0ccc19484c105a22c7461080f700ae3c9c9d74571a12a045a260d38f01622c749078a73184202d4a2486ef0ae2518c38987490981521e19392408ae315dc08885150ae23b04168948714e55126907944914e5521e07b833328c515c60f993af0ae20c9c01e9240a8932abc39e946297372d442be8b9aa71f483c9c78a72a84f015c673538f8ea6518a9a4c4a50a152b3e20186c10cb50446907828314e630840888577016a0b443da903d22020a8c0e993b1004a06e49438acf2692068c3a992450c4e4e3c31f922f0a154e3e7609240a6932b0438d832f1ba14a1e18593aea41f2c7461082910222073c566509d814e4ec4971834b0ae12c765398c2104f22c74661c30703e24eba539ca7304f22b4a539c10d1522330c84e8a72a3e30b6c0ad514b86120c9c4fd8e0ca22314540f683770ae142761118a8099d317a41ad83ca99cf068c07b4cc3984204440e181cf05061ed44fe9211164a07b49718c2d80ae0ddc0214c21839a0a1c1448acd022304441048c21064e0b3a610cc21022120be4178cc29843084c89741118a4215dc05a82d1184230b46738ef902220d2481283a1074e41bc674851d03a60a0c0f682950ae533a629080b1164a0a0c674506f870e03da674cc2d016a14846738ef902224c0c917810d204a0e94880811719d13bae13c830b06523baa77cc05b1d4d04466738c210a4215dc08881c305062c945a092e300ae0ddc1c84b4196822832088c521220240f46738c2d184215dc05a82d103a64ec4012811105463be43a992450616189c31f4ef983a635860dc877a8c7f09e43a9850b0a120e3482c915f07b6444426d863f2882) (ReplayFast.packedGroup 6 0x7be05a80cf250e07b40f781a306761d4c3a5847f014e1d441ad8543023601ac041807d0746025402c805122aa145a1adc0b5019e4a1c0f681ef03460cec3a9874b08fe4ebc28f82d1039e02d408680cf250e07b40f781a306761d4c3a5847f00d61d440e181c906b6509c2d9451f816a046c03583c7094a49041d98f0d00a2147a23fc11b1c1a1af41e5862508fe43940e783c50bfd0f2e1d0939083df046c9d7830903da4a1c067810d016a07bc19d89fb079638342508b0720ea1b843a4862508ff08f46e68db1045e30ec70e8e37023a35b21e5c1ef016a01ac1e58551069644bc01e92e30cb2016c08d84a108fe371a36ac4e31f7111fe36a847f090632fa36accaf090232d232cc11b0c4f070c03e455182360f2c08693af250e1544313806b014e0c2405a808300fa0e8c1d28393283601448ac92e308060a8c0dd865a8c4f046c05a84a100d6070c2d98051065e371a2d9c2a3014e4b8c9d883b3076a4ac45674551823601ac0f780cf0aa20e8c04a80430a3e01f22a8c11b012a3c32257ce5d1c26047c71543cb80d6046c05a83cb1e0a150c53981c325c6014475343cb8236033c0f7833b0e921d1408693af061227ec1e584af00b20252257d3af061207bc086811b13f6033c19d87450e920f2c03580a7095e020c1d1851722aa014404a451786b6016c04a44af819e07bc19d87490e8a04349d78309023627ec0e78ef906b50f2e08d82d100d63c3403e83a3039e07240e1865906b748442da9094865f046c2a886d483df043494393af0612067c19581ef220603bc08d89fb016a0d6c42a84d525620e4c1e5832f095e145c7a2865723da0f6c2184517956a13962218ad8895f12046e88e170e4203ec54843cb872613548818ac715960f2c26b846d1e8a302456443cba562029c05a83db00864554812838f15450e4e1d083a509ad0d6e08d89fb1b9207cc74e86530cae1b9c1ad8a8d1562294456480fb0906385a1adc32f09622b6c2218ab6865f2934194c44314a907ce3bd81f314ae12b452742719ba209b62738dc883df046c05a90751fd207ba0f9c4af09622afa0f7cdd11b92139405a84a103e6195c0f741f38cfe02d4372900f08ca07be74e877a83db033c0f5c3070499044618381ef275d033e13683a30752033c168811100ae03dc1938517019e09b477c81f3022209c4168805701ee0ccc8818327014e0e8c1d481ed039e07aa0f6c1ed275d09c602b828305120e5c2ce903c822307cc0678ef9014e0ca413683a7074a0e8c1d483a1016209c4088810d016a4b8c15190a50726070c0dc9287065e1fb41ad84d709420f143a486e50cae3a747a4435b879618e413f432fa50e3be414883071986187c12b41f3814e0cbc13683a9019e0d6c1d182d100ae03dc19383332206145c9d7914103e60e542d78283207915c67d98a3e865f09b406783a90746009c168832f0ae241ba197c26d07520e8c013832f0ae30c9c633432f84da0e9406783a90746009c2b883290742043405882d10fda134c1d3910f04e2044407b838b256a14740dc9287065e4ebc55d8eeb28623a4a2b8c32904da0e941d0915903724a1c197862709ad0ca62d98753065209b41d183a9019e029c77c81eb04da0e8c1d485708b6709b41d183a905a2033ca1381a3014e4554088850b0b66404c1e28d3304d645846ed48e191c223ca31fc04107ba4df2260cddf04d6350a136c271016209b488188e30c7e1302471c0cf1df202c413880b5147518fe13880b10c7e033c22188e30c7e09c40588ea7147d238e02d8a3e903f2e245c78443171518fe13691030c4e0b4405a827101620a8c40f80a7019e068c6739427248a016c02f830b10d24ec497191550386238c812863f0a164a4c6949059094a1b9432b8431247509b616880b504e202c4151881f014e033c19980f700b6017c02b826d0ea6238c477802691c7070c6b0426d84da0b4405a827101620a8c40f80cf066603dc02b88e311c3238422188e884db033c168833301ee017c02b826d016a09c405888e684db4ad42d0832f0b2a06e4136931291cf0b44151881f11e6238e58e92e2903f238c95888e7087210dc47a943d11d50e4e10a805f037e0e4c97141ed814e27dc0f685af072909b613681f48983033c26086b3833e291a260c2d101ee016c52343b18e423742138c4c10d660ec408d811104e201f40cf85b3212907ae16893af0a2e07ac148427182221acc9c780ef064e09c40678b29038e207c1ca4b2982221acc9c7819f0762033c05a938f0236307c9179025078235a45948e1a8d670ec4138811b019e043416886b3051a167431e862700fa27ec61080a7202632cc19380ef27b60e3a659c6b30c7a046c1d8828d00fa0434067859d0c4e27ec61090130c7234cc8b08e3498431acc067859d042a0ec47068327196529ce1d183b3093d1ace10a86b30d0614ec0e383b104e2046c06780b5184241645398291060e4ebc0f792e307463b7c24f84a50db250ea539c2d114e6033a610c2d1042a1acc2a481c7019e29cc6104d03823e3632610c0a7076209c408d80cf021a0a44183881f184203bc1c746b387621acc2d781d322062c760dc832e8d670ec40678cc31df20a421d8c11b019e02d4140827d05060ec40d18327039e429435984a12026307c07792cf071e4f8c9d746b3839e0a0c1d883270666)) (q (ReplayFast.packedGroup 6 0x3dc24186691396214c3c381ec83df0bf47cf41ed82ce049407d832914a103de16880cf00860abc19a819f03462b2402a80cf05a2010c1578335033e139202ac2d1019e010c1578335033e02d455a82d1019e010c1578335032a068c05a84a1033e2ac402882d1019e010c1578335032a062408680b5090201545f88c8901f627ec70b405580a2120416880cf00860abc19b8713066a062408680b50cbe015407b8db103f603bc68d40f7833e03da0a2c4b106064aea07bc7130902197c49e883f103a272c545405597a6304417e80fb0d4e27544e5405180a2033c02182d1055e0cd40cf8195034602d43bd8a3e80a30b440678043055e0cdc19a8195033e1d3c522404380a215dc95a8051079602c405381ef019e015402183a9074605148aa80f6828b07bc05380b100a2033c02a814500ae30b428b414585a202d40f780a7079602c40288145019e015402181ed0d06073c1ad9427094233a423f435b96a22dcc5b1825b1b6101562bb8f1100aa017c0df814791ba237c013404380a20f2c05881ef019e010c07bc5170c4e016c28a405780ae2ebc5df405780ae2d5c2bc8b5880af15f42bf8bbc808702c40a280b5019e051c28f80510aee029c0f793af06124a1c08680f706b615442c4805700860dd47a44589838e02d42d9455191e623b446c451d87564a5a28ac19f012d0d6e3418f390a2a3ba41a5837706e618448aa83b9159d03de34181cf019e051c28f814500a215dc05881ef016a0d7c32c8f3f1dd2447419d80ef01ed051e0a280510aee02c40f781ed016a0b442c481470d06071c0e785151dd223bc8a6847f213a154ca13835e828f07bc05880510a3a48442c480b5204a05140288577014e07b494380cf021a02d416881470346509c1ad451d98321ed21adc2a305a216cc9d880250a3a0cfca208371241d051e3aa8c1f0675051605a80cf03de02c40288147028a07b433f847f0aa215dc0df8f1100aa017c1ad88e12139154605a81ed03de02c4028867f019e051c0a2847f24223be4522447f8aee4a1c0e381cd0b123ce428a856f17863cfc1a583dd11c2189484e83a722220d7a0a2c0cf00a215dc05881ef0e920cec0a285e70c8d051605a857705a203bc1108517072e3e6c323405185a2014433f81450e8a1a620a2c0cf00a2051c1e580b103de05142a88fbb012602d423f4551819e01440a38145016207bc05a833b033e11fe51f84431475051e0d1874b067505160f780b1019e051438986b3067505160f780b100a237443a48bc880a302c40f781ed250e033c08680b50cc6073c0a3855100a220bc3f68db1028a2e945c78bcf17a22edc23e86e5092221344e54145819e02d494393af061207bc23f80b10cc6073c0a38051105e1fb40f682f10aa21cbc5dc8bbb0e2a37447dd80f7028a017c5cb472f816a07bc0588051021a051c40f80cf016a4a1c0f780b10cc6073c0a38051105e36c43f681ed0aa21cbc353872101ee238c24884431751238e390883d109a24f475b912916a520be5d08bbf08862ec23f6c6610cda2e923bdc77b147505165a18bb716aa05145dd472f974e2ee42218bce81ef02c405a81ef275e0b4407b8ea706561fb2028c2d10cc60f2c05881ef250e033c08680b50cf2070c34c8fbb01ee01447d285b280a3014402b8a388aa32dd45bb844316fa2dec3a79102828f198c23f80b103de4ebc18481ed250e033c0d1851f06761c4c3a88b7b016a0bc40e78bcb028e2d145e08ba1177e15440a281c916ad051e1788bcb0cce2f245a38bcd028a07245ad414583ba0b2449e883d1f321edc95d872f028a051c1228e0a8cc70f2c05881ef03da4a1c067810d105e148405a8db111ce238c5b78b6516e22d845af8b6d0d4e1c546e88491109a3adc33148e39b62295c2fd88e31495295e6d88a4f845e3732471c63711c5292e19d8dd1033e29245258715148d293612d8a2c91cf36c429082d10cf2239c1178dcd0bf61d3c34c48e796d628bc3a7819f067520be1e580b103de07b494380cf021a36c44178679149a510c4738b6a905f36c405a882f149b2e345bc822316d120be0e6882f11cf08bc6e6854511c708b46b4482f96de2d945b88b6116be2db45a686690e2a124441e893c8cc740e45b345518cc619a45e743cb81620f2a211c2c912210f2e2a883cb033e3c121e5c551019e02d419d842328660f2a211c7490a3e12821e5c2d10aa207b40f783c7019e0cec2a181cf1e0a20bc05a806b250e2ed427d874b01ee3be435e83cb094a016402892110b6a189423283b325c637dc74e928b1bca108c5ca482f8aa201ac05a82d109ba29cc7828543033e070ca0392e28aa307bc05a8551016244b4374874b0e922ed45d18551016244b437487490e8a07bc2218bc88aa307bc06780b50aa20cec0d1819f032a1fb651d910324711dee2218a468dcb1c8438b8bd08aa302c437281ed03de1544518805b16e515460f780b10dca029c3bd8f0d074602c42a88a388ef74a1c0f780b10dca04343bd806b00b601443f692e30386452a3f6c06b016a00942d9477b8ef601f402d8b868ef702d403581c30b66014451a46e585a23eec07b465997362e7a313ca41148e15fc516455180d6015c02d8627004d11fe058847e8a3f068c9c34517997a2e6223fc10d275e0c244fd41efa75e0c24086811b13f607ba1adc82f1981) (ReplayFast.packedGroup 6 0x33aa2edc5db1ba2373436487211c2e2fdc07d8bb28bb72f1c6018c7916ca2cfa263cc230bba30ca0a4c28d06161cf45b18efb1e9648dc0cf818d10ae515c385807b0e1a0cdc15b81a51eb2052426385eb1e023d3c64385db16260ec61d88b1a8bb71124641454797da2fa42248aee898f18142a384c717be2fb45f58fad102e1eb493e44c783be18142638c951632318c7d680c50bb5131e0ef8605098e03142248c8b18c23eb42edc2ff21a9131e0ef8605162a2c1445b8fad05fe184c40d84c70f820324588454795f6304c2248c1482930a34185873d16c63bec74c8f4b246e067c0c6885728ae1c2c03d86050e1a47bc2548337056e0ab40d281671eb21bbc18d8aeb0bb6151c2f785eb0e563b7c30984c702911cae386870b00f617bc2f581670c0a2bac25486870c0a052423f87a68293077c39582fd100e0314153878d029203ec5d6843f17611e9e8958f7e8a8f0c6c14686ef0e7a0c2c5b18f591df63a6491b8167034a067c19b82b728ae1c2c38684a91e96063442b91ef0c0a2bac2ed807b047a3f8432386e90ac21e9c30980251dbe151c55b47a783be0bf425484c7041a1cac32e85470f4e201c0628f32900f2cec59883b116711e9e58582fd018a0a9c3c6814901f62dfc21f8b808e57077c7d6881b24f60314064872b161101ee03d85f104791cae7d688170f5a268a2edc2fd04561e9c39585db181a2c0c0f08b688bb715e42ed8adf08922d522edc0fb1ba236c470c82690c561e943d48dcd11261fdc1f683e70e42176a3d3cb4f15f2303c5768c068e5708ac6e88db104d21e9c579880716ba309c3958afd81f612045af4af38bba2d5457e8c0b15db07843c545dd845637446d8872104d21e9444985dd1b9a17bc2f58c2e95d72bb45eb8bd508922baa576caed15fe2bcc5fd8bff169217ac7808c0509022c344de4af38cca2bcc5a18bf50bd63c046e88dcd17fa0a6c3648b0d8f661e14093806f04792bce6e8872108922bcc7808af695ff2f945f08be31e020ec45f34aed9f5a205c3d689a315da2f942248be095eb1c2c30a870d0952515c58b8aff18022bd42248bf695ff2c346118c3308922bfa586cb0d167a339459b8c7516ca2ef259ec2fd16ce31dc59e81dd16d3268c0628ec696cf2d9c59984f51ba12d9e5b3844917652d9e3c581dd089231aa586cc5f19022e0c5868b6583ba1e2a58bcb17192e11246464b63859a0cda5b0c0e9003d2d7e335944496b716741c64b598c3e07c43124abf8782153c2fe4abb87823342324c5c50c56187a29bc41108324122298c5310c9214da528cabf15751af652886bc96af01c49524b5399ae33643918ca096a31a3454e8ad90e322a6228cc4e3165110561df82ed081e1054976803d070e0ee423385190cb52d3630a8758968f08cc7ca4b459dce484c9174b299ee6499258eccdf19c21c8c6534acf8c5e45322f1c5e30be60ef255fcabf18821c5461f4abf8e3a1c6462c4abb98ba310c3918c5a956f0b3416a81d4956b00ac980458b876a0d3c1a683ab0a8e162ca3e865a95631b5c36e8ede89c3115436484e095170f24096929915160252548c2af05520882264c4c924c1183e0f086071d2d12d617e82e502921e343e4439d8de241cc307839d0aaa12d420f8380951708e44ff4a7788de044a539c4f909de38ba034c21328a601a405881d094d300f41c4806694c311a404e917e94bf1a9c0f74a4b83ca292c1104a57884e0e0a529c71d0e4e2eea06ac7ad107e0352528c3b7227245a2526c4fb23811446333851094970aa412a4a2f808215ac1bf49d58a4243924e5c2390a85155e290802d0aad24f62a791d71aad23be116941721f112c61e08f9b22be12c2476c5c50a0a142c473c3df0c5a400a471c2f711c33b1c4de4497892e4b82396c72d2279236616c8696918f0b643a8941c90db0c2c77048558cee4baa426c733066d036e06d8cb68197032c00f482f87ee46a240fd1c31ec217fa10ec21d25251fb609d80ba8f0f0f4c6a0477b9fb63e52397c33321191b9624a841c8d67124c20e46838aee09aa331c7150e2e31ba32cc24514ed19462878627902e203c299461181de024a2d9c7231ba1162607f920c8aa30f447ca454ba36a3b2228bca6514c215e452f4515899e0c5c06c870d0cae10d2272c2ff018a1eda258c54b200d11fe2638ee088fb324407d8bfa87972b1c564871515950eee71184df1c410dd65188a4d145d0d6e3608ede865f1c545344329844628d2168c30704f20cf2106c6b91dad07b61d283a106120c2c26d41e787764a420f1c3b90766009a086c20b262503de23e8e8e819f00b49bd405187520eec3004043a61e0e4c98d84d6803f033c1688043055e0cd40d1819f00a202d40f181e7014e03dc00f8027255e229c221888e803f007c46340f7841a4ad2028c2d1019e010c05a80510cfe029c157833501de06240dc83370e921d14399819f0346229407b9141021a13541c984310f42195c3758d57071e2aa2086d1590ca103de957802710aa22bc43684b11b91015622188a880a3014416880cf00860abc19a81950312067c0d18337021a02d425080550e9e27ec1978a8f1c2e03ec529405580aa03dc16880cf00860abc19a819f021a2a4416880cf00860abc19a819f034604342218a8c81ef015416880cf00860abc19a81a300a20cdc3898189033e))) (q (q (ReplayFast.packedGroup 6 0x2d9c5d0831b162210143918b83069e0d3423b84191e5e25c41798bad016a234c1618175076203ec4868b6522ce186c4e88619018e07841538785024e088c6674bad8236008c4b180b9057226f43d58f6f14be24345d5c317031630c25d4cdd116ce2d2418d8b110e460d241a6841d10ba1a1477a945712c6274430c82b9137a0bd40f087ab0f6e03244868ba7862e44525d2c43b13392e365c6898a9747284439289e6971f2e3c8264ba18766008c08b8b7902252d9e5b387230e3a28825cdd39920212e660d08888972f19f41a4834d0839166e1a783490cea166c2a94a07804a281c0eb4b9593ce1c9c5064b8f971e27d438e89ec971f1c9c38f8a1c971b285438f89e6971726945c4c3490696169c1c64b87888e22e259cc34d06962ce25c2c67708392e0e1a48dc291f337441d983a3004623e4252872311ea2154a2e4b818876273a5bfca0d142a1c545084b7d8e3628323b1c02505b21d8a123c307048d2dee141833a96f3131450f456d869e0d2c2b6493f927e27e42ea8a1096832d044fc4b77832a01825bacb7516ee27d438a89f096ef1c6c3908a2096eb286450e871713d92dce48288eb12d604544624b718b4e2232152c8d1088e26fa103c34f0696185c7514203840e0a941014b6f96ce215c4b84b6d96da288438f89f096db1c9438c89f496932d2450c872713e12dae01180bc96d310e44e446b38cfa1aca5b3ca1d0e3228625b2cdd116921c8c38c922d14392d7e6e88993131e1c543908997245a25fa5aecddd048a36ca5aac19901712c6616e8b18969f10e44bc4b498e461c944f64b3f91a61c8c45c4b3d887225ea2b6c6150ad92cee1558f06967312fc2164b378af624a259ac6af1dbd2cce15c89bc9663016c05e4b1b86920d2c02e8390928f26bc4d987151369186630c8946923b24744964b19804a47d258bc9a50af226ba503c2dd03a126164c28a08923b2474391892a930b281c3918984962b25dc4d7872313652c4e50a8a0d0e3a262a588ca11141a1c8c4c54b0d93ce28443908a0c9617285438c8a10961326bc582c43d13392c0e45e8449135d2bfe1a6834b1152112421e88672486225257ec0250032008c9574afb84d63a022d2c261135616944944af98162220257bc44112f52bd601492a095e716744464af186920d2c1c7888c95df0d2c1a4838c95db267495888bc95d726ec4e08ae9869a0d2c224843d117e490c4db405580aa4aba572c43b11a52b8621c844711812b7e1a4834d004603bc9464ab9810e51c24d1c0eb219920ee01e883a92db01b4234893492a7194c8b6491189fa41c2466c6f90d81028e051913e916f127405b84a290a703049d480b88147028c93f48458e8a2362409d133153d201e55c8dba8f83314c62b871b18951efe19f8ee903a91ece95a8f1b01791eb61258fc686f70e141bd47a79126200427786c927e242aa3d2c50f0f7d126e24d90c28f1b0c240c183348f170b541448f9c8f071c5435091da884715fc211476984f24e22325c5d50cce15fc4a68845107e204440e852f0c9625b23b3c19f1ff51cae35a86ea8e1702149c546d389d6388230cc9550e46254a309d043004242022eec22d1a9d057e0668317098a057c50f91650a0d176e06880cd09b5151e335829b1ade2442272c4990e8e3d52266c2d504fa0cda263c1951ff512d633a944288fb3e4c03a43b18f064b0215ed14107050ade33b88d884cb3c0c58f425581f612d2102c01b0171052e254814a82930af44de411581f61332073c66f040901ee0cf8ecc808f0a34185873d16c608ac18d9237066e3d6477d8e9902ce06940cf818d056e215c0a4869f0d5e176c03d80470a8e039c63e8c131626324c0ef89bd1b621eac2728ae104c9039e22483b0808f31fc58c8c1519222fb45c78c9903be03143358481137a36c43d587b30ed213943b3878510a6099407381270da61e94023945880f7176c0a486af0d6e1ae4146830b0e7a2d8c77d8e991e9648dc0cf818d10ae0cdc15b81a51eb2095408a93830c3201ec1de84a31f6627b208ac6b90d5e1a7c0b384a90e06045432186450ba217ac2f88577094611f45ae8b49177e2e1457481df0a1e19bc3c588130a5d11f62638bfb08fa2cd4266c0c50969131e6e8878d09de03ec5ff8be5180a19bc4d18cd30da509562ed828d06161cf477d8b631e960cdc15581490d721adc35786571d3248dc0cf818d055a06942ee9383098e12a442b81150c26133412a870b0e5637443d38af10e422bda3d3c0fb1b191e366e884ef1c2d1cae572843d15cd1c2e38584490e551e2e062927a8e5711045d5470b8e161e2c224844117e51c2e0ef81e10892302a309c4d3077a0d2c21845dd8d6e1ae430c807b077a008c05c45db851a0c2c39e8efb16c63d2c19b82ab0292195435c86b70bb648dc0cf81a51eb2184c30c807b0bba0ef2309c28d06161cf45b18f591df63a6491b81a5033e063419b8f4b10ae0aac0a486550d721adc2ed8b170d5e4e0c25482550c26465c6e846139ba2184c5998721167d184e2248bf7184631ac5b28bb28bbb281c4f084491199176e30a91d50aea0d2c1ed83bd098f17c43214149851a0c2c39e8b631df63a6491b819f031a215c19b82b7034a059c7ac831b0e1a515c38584a923de185403d8149162e2bd429085eb1e023e5c26385db19aa32045e28c0115fa) (ReplayFast.packedGroup 6 0x39c0c8897f02be063c444415f81ce06446e881490e4225fc092c16701f6066c44440fb81ce23f44b386a711b607bc07d87c70f921ebc3c28125090625e40af88b9016a256415f89bc82bf0bf40ee80e7132e3744588815f0ec106466e881490e42059c0ee83b3004a0064011829b023603145ba8b0d255e0c2c0c6807b120a044c462852f12d61a9c17e8a5f16e61f1c25487612706475430d89e103c2252a062cdd10e420a6c08d81670766008c0c881a50346044c43788b110ce03142978884818b031418588a50d4e0bf40f782550f8e12a43b0938323aa186c44f81e110f90a6e14d819d034a21aa14dc0250032008c4758199255d06261828b6282930774073898f143a0c2c0a482cd066e039c4c78dd1062a151c586414981ce263c4b18547053606240a488d2831327b4073898f03ba28740b383b3004606240ca890d022623d4240852f0f8625c2297c30b1d590a6e073898f03ba287418583b300461eac7b7829b11a606240ca890d022623d452f8ead12e10a6e06f80e7131e008c5aa88a883bb039c6e886ef03ba2dd45bf829b0e2a263c2978547834a22a2297cdd10e2a0c5419d433da58607ba18ac28d11510a6e6e881dd0dde2dd4073899314320a6c18a89c5067a0fbe22388d6867b0ecc1d581a3003e176c284431583ba039c4c98dd10dde2dfc18a828d11590c563778dd103ba039c4c9829b0d0a0d6c5ba82cd062a0cf21adc3b507660c141ad4315834a22b214dc1dd1ba21bbc5bf829b062a16ac4a343159ba207743778314853707746e886ef05360c565778946853724b40ee8a1912ca199415f80e7132637443778b7f06920d2c2bb829b1402251c2c88a09071e143c02291f70f261e5440a880f0c1e3eb429789550c0a174413c8642853707746e886ef16fe16744a341dd9ba2049c0ee8315054e26fc88183ef12ca19c4781943f053626ca1f7cdd103ba0c5415389bf0cd2049c781943f13560a6e7c0859514221a844b089f91252281415d850f0a8e4ac44e783ef0ed61eac14d4547880a2daa18aca110e2e279a0eec127136226cc18a8b8b024e26c46e8871703ba0c0e4d082a7133507766e88717024e0b641a6834b13423c0c2bb858f0b52269c48f81df2206256c15d81dd133a10c4958821f018622f447f943706063b1a0eec2bb03be374438b89a103ba1e6c21d8201117a096428f41dd9036183c3b48948824f039c4c58b8912ed039e6e880e70dde1c645b38b0b171226ca073c127144237440ee8b4906362864162854714022c5459c89d316220d241a5844108720e3c1c688d7138a01142c885ab016a261448e80e712c9151e6e8831b03ba2c540ee8dd106362c441a4834b16b5077609381dd1366168457741dd824e077450842a780462154a0e82f71ebd077609381dd0b4e26ca0eec127106226cc7c0802503a9052e2d3921281cf15ec0ef80e6824f37443928127029607742a38b6d1746515c3278fa3054d151e0ee812702961e242a3856d1712081c4da8b3928ae193c34f86bb25d63e8c48f899b134a22f44ce8969134e0b040ef8669018e0fbc17987b88adb151c6e8834f06962c2c4df89f916723a9433489ab139e28147c083ef166e143c881896116661eac3d8876b10221b1429745479ba219d49758315161626fc4688b3917010776093814b1ba207742a387890ada166c5858b891369166e1da83ab06962ce49168ba70d3e17542cd8f25062a188a2eac3ab15de2e242ca918e8b3718144d5891f133626944ce86150cd20fbc41589a68adb3e044da8ba70c9e3e8c4d545479ba21c942b642a78a8e0a9a0eec1270296374439281dd0adb2e8c969856d054f0a9c4ee8315862a2c622b6cdd11746151e2d389a0854f148401293fe83bb049c0a5859b25a6049c0a5859b054e08ac58c8b890ada15dc2c781dd129e249c16085472206257a0eec6670baa07723c4c349069a19dc17b88f90839077648f8949134e097416081dd0a1e34822b6c1270b360a9c115814b16322e2441889a5136a247c4a4895b0ada0b042a3857b134d166e0a58dd1161625444848b39139e03244d58f811252440c16081dd11c62582153c12702962e2446f812702962e241538937049e223218ac5eb0b350bde1a4834d092a2e12153c12702962e240cd888c84f70d3c1a589a71ed2247a0a5cdd10e4623d45b78dd106361c8c0a58b3f1ba20bdc1538dd106362c44454827b04a10a9e5a4819706360a9c58842f79692065c5b3831b1622186c153c6191152093c1118940849f0a14a02415f82be185430d898503c218620afc1db1ba22c441a7834b0aea26140f081df0c32247418a824e82973744391814b121a05bc5a488a90336367a0a5cdd116ce2d2418d8b11062e2d9426291d50c36261430c81e11ba21c8c5bc8b650c363a6c1a5851513a206140a5815f1ba21c8c57289c0829702cc05b88d3161e258c06388e0824f3744391831b0046046c1538b1116922d9c5d0814b11a6448405d8eaf02ea25c417982f7121a0c5c26291d5024d0bde1a4834d01f60ec423b841c8297046c6e882a716922d9c5d0872306962eac486816b17520bdc05a85cb12c62eb44e882b9137a25c406487ab143e1e240a54ba982d62704757848312e20bcc07d83b0854f046c01182a710aa440c05f42a78236008ca2e4127930a2ea408d8dd11692)) (q (ReplayFast.packedGroup 6 0xc56452834906960e3400c838f25464ac418a43118cfe196a062c4b9172e0d6a02ac8a500aa3744062874106210c564548b4b11210a0e17c82f312e9015602a831511120a0c44c45d5972a262a18ac0c50ce60c5444c459985be2bac958844316d1164633e867305bd15b633085790d1d0c5602a8889018a1c7c59a88b085071c9c4544055818a01543a488a480ab031402a867d166a22c418a82831131151e5be89e68a7719cc59a4423818a0a261a4834d0d650a0e0628349069a1acc02ac055112109e633e8b3480ab009400c802300aa09e495780c50d5e0d3c1a6865b0ce62bfa13cc0c500aa3c5444a88a50a3a10e4454405591622294062834f0692015433d85e715e6154a02ac055062a226428e88a905120d241a5889d111a15fc13c887d0506183c2c8889e850709e443e851d11520a2444e881b0f36108c223887710ce0a0c28f427980aa14744548279060e151c22388668a3b2e2444643159ba2031438d88a9114a2dc40f74055818a009400c80230e961d1402a428990e60c5445280c505121d2444685ab0c890c56439834f06960c547b48efb1eae147218ac873076a0d3c1d5834b1eae188c7b2859911190316062831500322bc40308065008a229495885d50ada1d3429d85a7256a2cb432e86070f32248c4ee895d03be15eca2a4607862a0064578806100ca22942b685a7255622422b6c56d1151176e95a81d48bab229418a801915e2019444f8349069616462c8838c8adb15b418a8af1004a008c00c92af00c24ac421e88948adb0c5400c8af100c24ac40628065114a0d241a5875316b60e342bb856d1112031445682c9062a00645788061114a225444e85d5138e2be443545d58e26197c347883f103a1cec4588783088222444338a03016a22022cdc349069a1a1420e458f876a0e8c2fc81cf0bfd15b618a88728a8f068c766453b8cea006403280610b422cb2093c127139d14be4fe88c90882273218ac3151149145615682b304410b7e57582df088e11144f642df918a0b7c469435b8a2a23041ad88be8a2b14541ad843f137514564e48445136d13263a7873d098b12e4240c4c50902272422489d0898b2314469843d118112e61d9834d07560d2c216843101b2135a241c34d0696036421a4481888210fc4f6435b887610dc4624315862a409a19ec60723d50c46012801900460c4218ac5ab11190c4657f92ae860b0d341a5902081cf039c061899283bb030c0ee8a2085ff3d0419042fd86160d6a16fc44315d10b5e04d89a285a30c2c42642a78c6a1cba14dc3c925b109f601e93bc828b1c5c0a242558a7644120fac273097107be339884483c30ff4264419187ba28ba061c6c3018505a61d3942882930e948c4412581164c5a07dc2ad27f503261e79060818b22b4061c0c51ba2032407d8b0d01860a340a440c3804a049406280c31ba2032407d8b0d16ea1e2c7ce815f859a07420a4c0250032008c4548721255d04960628dd1019203ec58680c316f503ee09280c50186052416b82d101f60d2c9138019004a0d241c6859103ea0e3c02d8509069a490c0ee88b1061613149a882b48293031409280fb069200641a5838f071a5204951412581f60d241a5838f024a234407d805b1149049609281dd142a2ce49ad412788822342092c0c9141903ee4d580c5018648ac44640c9818a030c0ee82d901922e244da8f9d051a2232064c0c513563e043b140c5824e374407380c3131e1c844bf850901ce37444c7872112fe03144ac82bf03ba265c25f84c512f623f406489670d4e03ec22088b881930324073898f1ba22c440ee8997069e0d3435d8f2f0622515c30286150c32261417f81e10efa20648f4843913061a044bc40fb81ce07744cb8dd1131e1c844bf84bf12f6131407d80b3169d03ee07388fd131e03144ac82bf0cd60cf446d40c583ba039c4cb8dd1069e0d34881898f0e4225fc06288db024a3cbc0a4897b02be131447e80fb02d222e405a8b4e82bf039c0ee89970186440c4c78dd10e4225fc0628ba102be057447e415f869a0d3c0ee80e7132e049479780c32206263c6e8872112fe031446d83b3074604f407d8169117202d4252850682930d341a781dd01ce265c0928f2f2206263c6e8872112fe031446d834b097e145474e88fd01f605a445c412581ce030c881898f1ba21c844bf80c507660e8c3429348818b039c0ee8997016e25e44c78b391679030e07380c3018a04944bf898b02920b7c46a89768293262c45c8149088a25e20a4c14b12ed049606280e701860a9c0ee8997167225ec5cc8979087622e2062c0c3018a06741538023034602ea062c1dd07660d341d5834b018a0ac4185830913ea244c26b843528f6275a062c0c501860b6419b40c58186031413e8762818b030c8818a06818737440af80c3024a052439081dd018a2bf2092c28d034a2c32061c15f1ba2052439081dd01ce0d3c1a48b11132e25fc0c888b9059607bc4b3812516be061418b84c5174e181430d86150c6618bc5d081650c9e18644c2855301860bec0f089830efa20648f4412581ce05246e8872112fe064445c812503df07740738997143e12fc57b41919ba2052439080e712fe07744cb81670316065c5d08eaf01f5057e6e881490e4207740738191132e25fc0af8a1f097e25ec2208b991171057e6e881490e42) (ReplayFast.packedGroup 6 0x46e43f740c382be087c061801902ee0bfc264415f80f605dc00c815f0046077416083a3076a01ec0af82790d0217e40bb81dd004a075c02a8281249d09e603d815f02ee087c06182790eaa0ecc1d18349069a0d2c20e84a301663b7c37d842d090109e610f80c302ee057c03d83b507660e8c1a4834d0cee1ce417e841d094604bc80d8ede843f01ec10f8a191422057c16c874f2839087e03d817713e20d341a5827913a6490c10f427982ee01ec21e89f0843f112446b41dd87660e8c05b84a30b3505de0af807b069a0d2c463801905fe087c2cd81771432235c22089d3167210b427d81dc82ef057c4638177141a057c00c834d0696087c2cd80c309f610b40bb82ff024d087e0bb896100f6057c463801902ee087c50680c30e260d241a5838d0aee280a10fca1102ef01540d2828d270d057e0bb815f00f60a0c10f827901850a0e17f801882ef057c0bb8282843f087c50c428386160b6439c833884f31cfc16f426f83ca188a0afc15f00f607743a8801905fe1d4c1528a0c843f0fbc4e241f5860600620afc01900aa0b2416f807b03ba1d3c02a80230176066416c8055004a008c05e86790b1e057c17e8335050e0a040e9417780aa008c0cf81990175051e1a6834b0b322bac16f89ed086e490c4e840c58b42006203dc0550692008c1a5801904f201ec06281471ba22e3c5c685a702960e444188b30828f006413c807b028e03140bb805506060cf436c821e82bf0d3c1a485a10aa5051e00c834906960e3c00c807b00aa016c3a0826e818b031402a815f028e1d2418a415f818a01540cc801900ba0a1c04a4147818a01540cc807b04f20064012814706761d14049809500f20a0c0af8334828f01ec13c81471ba24b3c0fa414780aa00641a4834b24aa0eac13c807b0766051c3a28055276603140cc807b00320ecc011808f00b60a2408c848309010a2602a819902761b6436f8ede8507015402d817707660d341d5834b05620c2426b84350901051602a834906960e4431e8094818b006401180c505fe0a0c05c81450db2440a141c07b00320bfc137c2790989031600c805506920d2c162807b04f2031210fc05b018901ee00c802305fe0a2405d8055062216fc03d80790932066c08d821f0e8e072413c86c3076a0eac0e7809304de18945a0805501261374135828306b5108e20589be86b71e1c1f242838fe2200498c8d38843f0c4400c85bf00f60a2417f827900aa008c6e880bb0336139491b8b128407080c02a407b804601ec00c82ff051202ea101c5ab163501ee188801905fe02dc03d874b0e860d6c03d87430e961d1c38983110cfe02dc24c80550336006417f827906920d2c558872b0dd61a7c1c6838f0a0a15dc02e8203004a074c2c582511b62169448b420389520114141805503360ecc1a58259010e04ec99980f9043e080c42d87c70dea0b944ba42038f2e080c4958ae112410c46188849900320bfc0118b9701790d6e4bc8b87131d0cf63398ede80f701ec02a4315851a3a62188c01900460b0617f80b884f309e41604303869623da17fc05505930d241a582c48583006402a834906960b04162c05b071d0b06357814516d50a2e577801884f719ac599825399a61b3a103c93b116a10ec49c41f58a8e28520bbc5d50eba37420a3c4b909a105161a7834d062101ee0cd92cc803326ac03d81f50032051439a853b01cd05160fa8145134100664bb89a1136a00640a2c9af160626841a584431336172c58240198e3e37443a089b3028a217c7a08859103a1a84012801900463adc4cd820723b205dc0bc8147016622f2103c2c10586247c45e85a92555051695e8145095212b447f8483133901ee0fa8055040e094c13d830b0e6601ec2c88b3484f7081c0fa89a1136a26ac3a48dd10e364b3c4d74253840e015413b8281129224dc9d9822312d1081e4d980c3040e1cf44d542079366030c0fa89a109722c243a789aa83eb26ac103891f04f60b244d782530e261d4c3a3873b12ee26cc4da86a10516167c162833d03ea2522129c207123e0b244d78dd1018626cc12989770e3a26d459a867d06b50b263a692d2858b030c389865f069e0d241a68859103a0c544cd8681083a3c5c23b85d10d9907d617c86a101861c4c02a834d06964af40fa86f285170be435082c501861c4c3448055069a0d2c4d28b170ada20f440a8f990c1e4af4379894903eb12a4302842d03ea267425988fe84a71d1c02a828b0845081e02a8303135e0b2412c82ff040e26cc3a38dd104a6108c4bb42538e3a097c4da82531291081e18189af134a0d341a580c30e261d4c39d894d12ee26d441e825f102a3e644a492bd040e12a44d3842d270a49e217fc51d1366030c3a9897704be09844a48937040e269c0e7857d2872256a164c303135e0b24012801900460bfc28e89b301861d4c39d8977136a181c0a3835b06920d3434086e48c0f0be435080c30e26197c1a7834906421f443e78841103a1a3c3c186cf0aee266c2e88f168a3b01543a3867b1ba22cd44da871d290225da211c1a506750bfe18189af134a108c17f828913650bfe16480c30e261d4c39d894d12ee26d442382f905fd108e18189af06b7266c18ac439088e2bb2181c4dd069a0d2c3a68303018626cc9828ecf117a0ab42188ba480ab229428e8055062a223202ac42300a9))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbec6dd82031a3d0bee1e791c50fe220042788549260610142be42259b8e367c2438dc31b620d0c1e791c50fe2462c22b84590b7646b43f787e30f3e224c2788ec9202208bc29584791f0e00140009201044a0db417d92c10f4a1f1a2c5c3cf238a1fc440084f1080d080e1a183cf0fe2462c2dd88931d92404411786cb08f21fbc3f187f10fb21e7c934926f040516166c8856d80d604b404e9163210235ac1719069240206cc01341f58c0a0f3c1a1856d1a4607d4726456da6f234122a9c21b046a18cc0438290891311b42e6834e890f0f3c6cf84890ada154c6ff85c5225a153c6ab84870535154e27883cf20d615242a9456d9b3e12242b68dff1bb244b4983811b0fe204b440087ff1b2915b68358dcc891337c48358dee820712246998dcb1b3e040c2a483c3204a10141e78d9f0ada13c48e287f1100215f678e8fdf0786201404a92991b1915b67ef8df31a0a422468a87f1000a1e7c40283571b6d040e1e783431b8e373c99f81030ada08d455c8d8c8adb370c6d884f124ea1fc42acc79f11260f3c1a1835723164044002847923f5040e1e784f124ea1fcc3b787f10fb20d0c99f81028aaf4d7c67f41039b8633fc0818d8c891312246994553a60610148e287f110023c747ef8d97100a02548d244899b8e372c6e68d9f0a8a13c41e78343260e1fc42448547a25a04b46c6453ba39a47f20c3c02b079e1dc40ef818689132004896811b235a116c2db84890d860a6a297caa3155218dc28443b587be118c1e3806b076a173409c8537160d14762e290e289cb51946d844d18e322b5a264c5e50d7913163c787f4897b3cac3f844b987c20d3a256d259080a3c72253d30319c642621abc2452305038e2e1839e809700d40158b2b24d2012c0718356890f046c202848689332a2c67c449787be0ef424ac3df1dae0d3a243c6c32325006600c937e890700642f144818032125a21fc019216d032e00c80ca81b7006406d443d8032346221bc019097910d600c92e28867006421944318032453a216c019226d108e00c940e880300648aa43ff8032448a1f7c01924510ef600c91ec876b006486043b3803244321d8c01923390eae00c91468747006476a438f8032213a1adc0191d550d3e00c83bc869b0064759434b80323a52013c019004d0d2637e8504867b132c06140ff8f3e224c80880ff23164604900847b04860ec2188d32b1c790c165ab822b27850c0e84482ff8fe20bf6829879f11dd0be6017855720790bde01692a11b610bce11b8545264244046b3917e85bf084c11b86390a8a43f4148810d1d850b262058352858b505c8fe42c19c1a415a152c455090d0a3611a8ab88517462c90642898d7e0bba141c40124fd0a061e7920284f30114127426788c61562127c0951e09087e2208584840f150c20b81392342404a101c50f0c4e1f920fac8431e321fc43f788930f3e1f8c11785bb20223b248c587e523fe077635286670a1e42820c3d30123f619b487a41778ca611d20b9c0951e1505be075801e82db006450740778dc20f14695822b00ee129c1db89d482d705b40b9816f02d62b9a0bac3fd07fe44ac79341478d024102093c1390a8601ac2348019013a458c0898d6b02c6033406b8a170171039e38c871d15b103661e28f36818b165c7c740c380323b84a3f870c81072b342bf8ad280f701ec08e8e1080f735346c44079969a1d7a02ac843219646ba012cb5d2745006600c8b8280471ea41334019804601540fa805d0031008e03d8023004a0e8c1da80c50bf23732012c283004601ec14580c301ce049c348805506920d341d5834b004a10b421880d91dbe1bec7f3841d00320c0c03c8037010e108c69c407980aa0314011807b127e0d341a5828b0186039c093802508621a4476f842d0df60eac3ad801906060d2406c8fe7083a13fc049807906d100960418147004a077c093828b004605dc50241478046030c4c54025810601ec06180e70516049c3488023028e0092041c0231251009601188d100f60a2c06180e7024e0ed41d5802504b2020c4e7843f0032279c2ca87370c3e0942012c127051615dc011807b0186039c3898973139e05e40ba843b13ce009417b89be82ef165400c4147869e0d3417c82f3142a3cbc4b74145879e4f9c8de836c824f008c03d80c301ce049c3ab40838046097c4a8402591e2008e14580230b4e0062011c349069600641c680550032080c062807b0186039c38983b307460d341a5863d0106008c01282ff085a05140498505094a01e410381470a5e05dc4e289c10c9624820bbcae1087627420a2c07b0186039c02a819b0a0205120a3c8bf11a610e44604145869200641a58adf071d009604181468047020c0a3802300aa006410180c5004a066c12781d28047020c03d80c301ce015400c802302ee45bc0a2417780f6030c07384ff02ee0ecc1a683ab0696134c92181aa82ef015418281870901020e00c8203018a0094041859b03a9020e03d80c301ce05dc3ac84dd0a02125427d805500f6030c073863d080a18c41a5880b0746024c041822b07ca3e1c3f880050f3e36c47688dce82ef015403d80c301ce18f41d983a30e76128c09a81390125031614580c50b3a0062062c28b02ee0314093c07b0186039c00c875f141a0bfc59c812682ef0a2c03d80c301ce03143ab415fa42e) (ReplayFast.packedGroup 6 0x12c8048543045604e41e384fd1f2e40041da86c3278e393a0c3c101009640240448203079e00ac6c585bb043e061c6dc421f806a0f3c1a190768113080c0448045043d02260808089009640246de420380963c141018087020236c2101c203043f012c09c8f05078e4632101c1010096402c8048cfc8203012c78283cf04b2040410183e70fde1f8c10f8045012a513c84d8f8b1bad087e0258203079e0f9c3f8879f226a104420c916505c6513c080854304560f1c10f81270756089c6ee421fa0163402101c203008a040402583672062370a103c2070342218a101c10100960f3c10183e7043e370c0fac1f51e09087e3f8889300963b2429090131a2d080e1a183cf0096022408082031e0a087c0fa8dda843f0964127804a8407402c67c8d0b1a0240041f392e51a0d07d63e5805b040d061e9e991e2828b130c251410180960f1c0448543045604e41e783431b9a16ec42187f10fde224c3cf918b0fc63b74764901108a61a94292852b0d863ed4251840509ba47ec002800106ae05149a7836a811351bc025c04b030e371c04480872596370a044cdc3079e0d9c1e191c71b3e47143f8880109e20964733812d020212b46c6404b9b8e36c404481870096370c42187f106ce080c1e7834303ea37343cf85bb045e462c8d684530ada36320fac36704060f0c1b0852110861fcc3b787ef0fc61fdc3b283cf0a9607d468542038786087a0fac1fb03ea47fa025c187011201bc1b3804b026644b46ff8dd907863cd4a238dbb04560d846848521236e080a10fd12d1e1608ec2a790df1aae0d8402e90d283eb087c02641879b8e101c0c38089079e0d0c2428d9f238a1fc43ec845703ea373222bc52908ae0d4a242c35106ce0b22210c0ef272e418a203c18706a20224037836700960b2609980ef010a01f41c690b083eb0f3c0c383c9215e367c8e287f1100213c42038546830f01bc1e7818700960b240fa92151a3507d6164806f030e012c0fa93271a4d0b2603781870096367c0fa83cf238a1fc43ec82c90841115e4498456884301bc0258d9f079e47147698d0a830f061c21080891bde061ea35818703ea0f3c9938cfd2366342a22cd39f2335115e2dd8f7523150b2629482c8830f02240c341f580de51b402581f508434c9c68241f580de51b40258d9f079e4714769858b093105cea368172830f0f3c96e8d08811301bc2bb804b011242bc1e4944703ea376c03785770096022485783c903ea0f3c1a18df1030e37e484d8d9708b613ac1f287f10fde20043ec91ad0fc615dc1e7840b23fa0d4c242800106d610842884187a42e1fbc3f183cf0a75022622b81f5011218148358577030e342a22bc3cf08b2115c9018dd488af0f3c901845688b307d4044845920d6376a22cc08903ea1fbc3f1806f0aee012c09983c300d644b42a485611a16129c7c584791bf107d622c806f0aee012c09981f5010a01f48578089079e0d0c2dd83a501de42c410d90bd20c6005401c803b255a420484186ed084a483490291ad1b2510961d283a1084911660378577009607d485783a50742021407781330112086c97b90bd20c64ab400a802f007200ec841939b1bda1096383815509b507d60378577009651ac0fa842508b233f41e792dd1b6511660fa806f0aee012c04483cf06860f9c3f88459112616ec11790ab241246b467c8d0f2126341a22cc1f508b202220fac089084a15dc0fa4487912642cc85687a688f30f7c244442580de15dc025808908ae33fc1e7834308b2480c3f887ef0fc63e2c6dc909b084a362a22cc6050aee080a22bc3c3011201ac68287e71bda1524812856107be338c20984a720320b16236834e811301bc2bb804b08b20b1404490af07923812162c06f0aee012ca35806f0aee012c04490af0792115c2438459079e376c099808500fa08ac85783c91b7a42243f8879f0589022622c808908f1115e22c806f0aee012c22b90af079237c222bc4590112115c693448788b202240378577009604cc851847988ae342a22ccdcf00de15dc025946b0112371c84487f10f3e0d0c9ce806f0aee012c099845919fa362c857808500fa0e94115856c88b342243f884590ab2370a22cc06f0aee012c09990a319fd02260378577009651ac2bb8459011211e41e7848704064b747274487a6f239ea23cc479079e4b746e14479a11248846ea40899b8e0f3c22c808921121fbc3f191ff1e3201bc2bb804b02663cd411591b7278e199c28786c706a215dc299880d08421daa044cdf300de15dc0258459216a02242bb8dbf0407080c421445988ae01bc2bb804b1c0a00d41e783431be2480c9cd85c10fe237e48d68e3088af01bc2bb946d0095061e0c38f1886db096c6324225813a215c9ea417d8a160cec2728a9482070c5c8cf404b820634cc6e38487079e367c112804b1b96021c8d1811b042608d427886330aa60a5c18d82fb20f2037c262817c85f7005c01c811103a1012e11a83cf0686012c79a8805260e16ec3f891ad025a3652025c25909e218141e782fb238a1fc43f787f30fb21f8c3b78dd90096342217dd3070c0a09642dd863309e201ac1e783430fe21fbc3f987d9231646b490287e30ede114c17d804b24d2363c6eb855522c60f7c21e83a710ae187a17dc5571a0108966cf8dc7090e089417d8fdf1b950bee1e791c50c0a)) (q (ReplayFast.packedGroup 6 0x1666317824b233e0c2c14945958b220f441f287f120a640b4699459189d2137c717410387ba18bc2c8824b0205164698691411ded0afe04e8dc901f2163c05f80b90a0a4aac1cb8a3915462a0c55584e909be199415f94448b1f027403682a3053e43dc6b5917f228210042fd43119d160c422bec06b079244ac1ee84230b8a18bc11c8acf284241442b4946685c70b8c90b456d8c5a012a2aec85725720baa2a9c1550e0e1352040c3c913fe507c040454b8e4a3742257c4af182d149e2fe8f51265d144e09689fe896f43dc89544af98521c6461541b3878206cc2fc44ad9fb237f224cc3971115100e231865b084e3bdc201840f072d1256316850289130f4425b83e4881b133c1c143f5a6ae0fb21f9c0970a0e29721ebc5d31fd90f5620c84a086d711bc1c98857289501261e0804925d90d0e0a990cc860b18fc15a42f9855a10ba17bc24b064e0a4a0f8c4ff07be171431694150dfa154c0f8945104990b8e3f88801095905262e283df02920d3a0b8c40d02e10b1e1de8f44850317ec6b391be84ff03bc84b8129251e053c925427587be11bc8cf8857164109a635790c28403402c09341df875a21b431241dd8122222a0d9d025077a11420bbc3a50bf105b623c849480230f042e290c50bfa1804316801082d7140c5514163813e027423a410190060d3a07ec6af0e621b9a064c13b018f01b40b640998e6244f202ad4690c45012e1de81770dcd01260369175069d00d605e93c508b100461de86e68003122402591b11b9a015400083670a9e4bcc2bb80c90912012c0148035079e0d0c82f884907ce3c647ca81f70fe21fbc3f981df0456074c3f1876f036647fc0248011058e031c1fa82010f26205404c80fd0f760f5c289855c8193122457a804a80af33e40908d1a80ab370c9bc804b800233fa002c12320c90006002804b0002084c24480551b3e4bfc83d802f27360d8202ac167023a158c6c683bf02c5012e0008057009607fa002c057091208c492b40019b6200142bb80570b76122411983cf06862d1c421805505160bcc00087f10fde224c3cf87e31d9240443f281dd06d50016064800502ce122402b83cf068604044214005819205ac13484891b3e046c02b8233079e0d0c0028def0b760efc80984170a4238b426e927084d3122402b82332786367c6ec8005891208cc1e783431086152c8d7805505161fc43fb87ef0a1e149c2bd80050002224c3cf87a90fc609a4900901106d60c7c35683f30da105ae1e7848900ae08cc97480c906860a04080c0ff0fe1015624483cf00a903fe119905300e6001407f40c980ae040424440579b9a0bdc064836725fa084c87682751b3e08dc02b848902d6046c08e90ed091242243f88dc31b1a2984038416b85ee032497e90ed04fd032617b82370426015c302848900960d9c0648577220e151431c941326420b7c24c87d704d64b1c99a9101021a359c1518d9f037615d42d885af00b616fc34c92cf051e095c189830d0e024f549999347095e05ac5a140c985ee084c02b848905f245442a78d5707820a8c2028413222e367c2b18489079e032473582e322361b0c2b642f985ee015c24482f904fe397c81b802f060909fe17b80570096032413f42f9846e084c244826b01920be4182d07b0ac50bde02b8489079e36c4179c22d283103262449037211200048dd405785ee373406490ed00ae084c11b80c90a9e40f4898848920f6035e2be8d9e80af032487682130192454488392b522620d9c11b8e6d1aae1a14202854f207a0f0424483cf082602dc83d80571b3e3a348c882e28193084c24483670192046c06b82f325fa09d46cf811d1cc212241828a611c390bce06480d70236084c24483d50c720bcc99643d58192035c109848906ce15f413a8d9e81af084c244836707aa4bf41e290cf0a4209d46cf80d7023a4c2c70943d589123ebc2b140c987aa12240648ddc87ab0f541e290cf0a42163a13ac08b01de09d22c7c4890b1732e46e143d59f5e367c24483d5019237521eac4891a3a370a17bc2f71b9a43b46d883d51b9d15f60918e6e87ab12241e7857d0b16153c1e083d50d86355c202848910861fc44008dc7095a0d822c5c489079e08b423e43d58b8a12241e786010ada08ac4218f950fde00043f183d506c3371c09083608afb17146ab84050782153c6cf85630ada1b0c1718dc68adb1804115847c8ab329741308a9485ef0bdc6e140d78b8a0f141d180d685ef0bdc244400b80160d5a2abc25126b1058e20b8f3681af17141e2806d08d204bc7ee809d069e35ac0b180d701a60064200917f261d154e2e2862d0c3d151e23c865a8a771b2c29385d681c7117c071451d8e063d12288c3c50c5a1472262c411026a3fca261c529081645f2256c4df27e9129e1e08d570826446224cc08b05bd12260258d32858b172416244858b8e4dca21ec5c12681101e34e907c876b2c0402e8b22875728a45634125811604921b0cdc921363632171c123232509e6a108dd0844f3af43bf4125824a244210fc40b1b6d080e09a911e830f1b5c3ab41458b8a239a080c3cf011308cc23e404b809602247ee813908d235ac8b283c700d60404093843d1ffe0512080cfdd013a11a409c8f05078e449a044c04b02720f1c733804b040609e40448203006a04040259009030e087c9cd8db8843f) (ReplayFast.packedGroup 6 0x9342fd919f1d6a0b440d845c39142009a2d4c5c507ba0114125829f04de025c2c7426f8a2a09bc110458f84960a7ca1585d10c0a163c04d809d015e0ad47068a3b03b615ac5208a430cda3b2c87a458f853e450426681c30b1e169a266c0c7004e383443442f7a1c20bdc26642bf807a0afa266c1d5004206e405c90812285092e1ee85c5008a133412582a90b4216a42e180ef017200840ea85cd00ba069c2eac32b2712174e185919e8b9b03bc0608205007a0f742e289e31dee518414984330bf21c1c1d2862525520c1c2e5ccab1ba1171e9c486248b8702449ec45a987ba092c15482af056201142668599012616a42e185fb03ae00849b180b90526017c13e45c387ba0114266824b05620abc1548599007a024c2d481bd0b7f031c2d345b1946628d45248a370b571a9c13d429587ba168438382948b5317142d081d526c621742ae89fb0b4f383452245a1862e0c4c31245998442075401094088497011426683dd0496075c01081b901723dec7a98248899b0f742e2942b0782355c97681b30bf2104c00e820504d207545ac8f108497092c1ee85c5008a040c05c80c1002a008404d81d526aa13342cc8091034d16661ee851d0362459c0a744cd899a0cc47dd826f9d6209ba28ec045012111be3af8dd109ce2d4a134c67d1e61092e1ee85c5008a50ac12583c125da06cc04b8c1a8497092c13482f7807a4d5415fc09b25ea03ac06980dc84d3011404b8a451c1a260404e80b913ee3c42125c3dd0b8a01148a481d5004206e49b1885d0aba09244fd924b022e0e5c0f08ef68493383412582490799092e06982b50493420404b82be84130e5c60e4103983e040a089c3dd08dd033687b8112808b0f7411b9131019a3ebc022854d0492082405580b7039a02c414f85a1228210041cb869b135a22ec223899884130924022854d019a0f742e2862f046e50ac10482a904960bdc4f185a1233e064c0cd81c10dfe1c1434b927f1ea2027c4f780bd004e051c1bb8b1e8413092402280cd1f5e0f7411b9131285616a4104832d032a450428e4209846e0f7431782490b5244c4022854d019a3ebca158269042208248a08f530a3b02f422cc85d0667051c0a7426987ba0a5c14781d10302064c00b877304d20b847b582759ef20372134d461029d092602280cd07ba18bc11b913104d2071c0e6829f0b4245042d4802713de09d4124919f028a1472124c3dd04923dac0a983cc84eb18bc02280cd04d2071c11b83dd039a16842d4829f2282009c4f7913104ea0ccc5b08f4510ba02ea13ac62f008a033413481c7046e0f740e685a10b520a7c8a0802713de1b0c14782491ea6116420285991b9109a67d783dd0c5e08dc898827504d2092c383919e876717cc7a883bd054b00740e842759f5e0f743178237226209a412582f7233e1bfc382927f1b92374404f84e701720e5c0d08cba84d316a405c8397020706447a94045819a01143178237219e17ec1d48f2302064cd413a85a913ee09a415a42758496055481542699ea60d0a0b5c6fd09fe1d72081c62f046e17ec06683dd04ea040c12582f70b22467c0c981d720aa1bfc134410384ea08dc99a90cf075218bc2fd80cd1f5e0114898942b0b5245044fb83b3056a3d4c08180dd08520e5c14990550546196c36b8fb302d6066c65d42938cfa3de2081c3dd0c5e3d4c8a0811b046e06040c28183124a040c14b8293070606fc30e9055080a2e743ae82a48567336c66b871d19410a966e48dd11b8e0f4427382a484eb08dc31785fb07ba44c413a8591056516661718dc68b2318bc125919f0dfe3d0a159c3dd226208dc99a90cf075203347d785a90b1627dc2c84275a6c209d214ac3dd0c3e0dcc26d40cd808a0f7423782e9027638343178237226216642d485a7019a0a5401e82130c260b5c2c583cd1ed6007484240cd846e0f7423785a91f2247c48a082b3085603ec06680d302061fb42008b9d11e6239422088b28b4f05742d345a9802a008404d8f7703a20a7c15a8f6b2109169e14a86130b161b5428288e8852b023c434858b052a0a7c82d82968b330f742378045027608dc89890cf266a0ea42cc89f70b160ad406687ed080a38346998f831b85166604d90d08b1727dc1e6446f846e16642d08213011d0f3615a914125ea0df49a8839684eb02e48f381d9017e084c790814f872e0df2022c62f00da011413a809d13ee053ca159131046e11bc051811b0a42162c69942819ef23bda051c09d0b1e028c42e80be829f027411b9335029d09d6317824b02b209d20a7c3cd050101160228faf029d169657d8d84852b08448a0835a829f0f743178237226250ac04e8129052a3dec125814f0a9a08948cf45a18c5e092c2d04595a0aa4a0c7fb4591872e040a14ac09d046e163c05f80b9072e3c841be8017007e3ddc0e84045808a33fc6e48591052a046c282859500da02744fb803d046e18bc1ee85c5053e02c405b8401256a4514419837313c64c341404595807a031c036809d13ee084c1e883dd0c5e08dc89881d90a420f943f887d90b2a101482a928301e63dac15a85a1a33e0c2c14745959e9a0d4c72e429580da02744fb85c50c5e08dca15858f017e02e47908cff07ba00f4109861301d60df402d8294857f0e5c51c4045846e011404791311b9218bca1582bf023616522cdd3e90801))) (q (q (ReplayFast.packedGroup 6 0x50ac2e2807901f2046c09d806d013a0d2c4fb8f11006a10140bb81b283b7412c54e41b38a0e025c1f584cf14dd05de285836b074503e604b80f9021f0bac174864f019b027406640f9867627ec7068a37014b13946cf4079808a019428a8a91012e018c316833b02b601b404e89f7069609342858db11ba229cc54a8a7904ba29ba032c045012e018c316833b0b8a07640ea85f10bde008400e81b92256019417880790276042c07c83a30a0e0fac6d88dd1152a2a345428ac9063a0a6444d92c080f30aa4158859880cb44ac02280970c5a50ac032850b00f20e5c6ab841b08a243dc23c813b1c1a15c203cc50b008a025c1ee85c521be01e409d83a3049501e621889fb04910196087810901a647c2031c5c500f206cc01e81db00ca40a403180ab0b1d018e0d9803d03b60194814807907ba01140bb80ef0b8a278c0318373014a10940f882950bf23e04236849b15a628ac2238ab2814b076c03285c507ba05dc2d081b301de011415485d5035e00f48148079023650ac2e885030e261bfc312830d014a2cbc3398a8f150e2b5454b8ad70d5609ea052c0a50b53027c221c0bd080a18620c3ce5f204635a2052c18721ce1d5a032c3dd0b8a05dc4f180790366076c03183730b4250ac09d809d04d2171c327855d26664ce41d285050bf219cc36e942e80c70f742e285a1007a50ac7fa806300ca04ec052806d04d20d2c3278d670aba4cca0edc1b307ba17140bb803d13c601e4022809301de066c0ed80ab016e163c03392b527c9076e03c8045036600f42e283dd02ee1684049819b056243840ed805d1dee110c1fb842f05261c1c1c985f8888706cc01e81db00ba3bdc03c804507ba05dc049819b0552175407780bd1e5a1c1c8ee869d197632c42218cc4888b13d42758e8e83b701e402281b3007a17141ee81770126066c07789e30236019c0ec923506e608ac20285530ba505de0d9803d21c201e408d83dd0b8a0114a1585d102ee0a8c14f80ab016e02c42c785c300c2019c95a80930302066c113856b16b22c9435781db0cb6457c2d44227807a0f7402a8373044d076e30281db13ee15ac3da866d21ea232c22289de82ef06cc02285c502ee189c319820b87ba00f48148ff5041601541b9935126a918ce31381b302ee03bc03c8045033218cc16b935503aa48d40dc824d056a051499d463380f205dc0cd819907ba06cc077803d21c20114a158633041601741268ef7233e3cb49aa80bd0f6610a442e81110e1918ce03c8177036603bc08d81d9246a08ac20285d28c4f0f742e281b302ee01e4077803d023601140c090292716082c02a8ef3017a10149aa862382a618662e984cf9b6237247a684ce8c0f08ac2e94177836600f403c813b00da027406389f70b2a181c0bb460f812601820bbc13b013a43841ee85c5285621742ae81768c0f01e40d9813b00da02744fb803d018e165405985d700c24d540ab85e38a0a1b5456245d7808a024a2e9cdc907a23d3423e8d64836701e40228091036602dc0588d57256a17361cb881284d316849ea82e70ab906ce02282690b8a0f740488a912856075400e81b327b1171e09d85c50b42171c312830d02ef4f54999867d02ed171e2e286ff10ae1c14999849b02ed03f621c82d101fa06ba2e1c5f90bf60ea400c4269808a09a428e93d88107020c53144cf845a3592237d30d124a133c5ac443996b2093431243b59b923744273942c849737246e884e7154504562378dc882231d7c37c90e680f30f742e280452856092c151807913c6168408885c3013a027c05780a70cb61a7c3828625060e0c3421c8167034e06ac95a81870b8e07dc02e85cd0a0612a46428bef022a0ed22e6cae3173e111c5c945c780360f744f191a706e6140c212816c887300f40498e0d087245140e483730bf6359c26d86d70a0a15c22e1c24b07ba1714088803d21c201e42d089e3053e0a8c022942b019a163c95a843901de019c05d8405083a0fe414a8dc90baa0b8e1e885a10356137428183e50dfe1d5c3f886c30fb20b8c6ea90051a7116a62d48f831cfa3d3473c45a99b023d346be44399c1a10e22c7c1bf0392009c1d485fc8873024c95a803d00ca01841b980b52475044603c85c507ba1684125829f05460114a15858f012210e4088809f014e196c0d385a9283617e221cc5c50782355c2fc80b50b51044612583dd0b8a01e42d082a3008a02442c78a9113c6170c1bb83790222069c05a8b2d153e2a8421c8aaa82230ac408885d28b871714048829f0546170c00c83a90bf216a460f888a8b87024414f82a30b8a17ec2d48c1f165a48446e545a98352069c3a580fd0b8d163e02280790b8a0f742d0824b054650ac04b858f013a169a2c7c097019a169a03cc24b053e0a8c1ee85c5285601e404d809f056a196c31f8b590e063cb203cc24b07ba171414f804504d216a42e1858f01de4504814827f256a0a8c05d840510ba3de431f8383044e420c126813d02a606340c7919f0dde1c3403c86c31b92122617184e3243212243f884610fb2387c8028d488b870a7c8a082a3037e4d540e480eb06d217f41d4809b087e09d22c7c0450126163a134c3dd0b8a50ac1e08d57036617e4209826910fe18922d4c24b053e16a404d82b5072e06422d4c04504960a7c2d480912282170c14f83dd020600740dc81c30b16) (ReplayFast.packedGroup 6 0x4384031862d205207640ea9235242621742f885ef0042007405c907f1d32066c1fc84750e0e04266e884f502110336032801101de011487080630c5a0bdc08d80cd042e4d5419b9283080a055c0ac8623035d05660c282d70a05055e941803d07ba01740c0819b25123bdc16b861528c20a4c07ccfb301a704246e840cd85ee046c077803d2052075491a92131d3206040dc82e102ae0b5c15a401180ca018c3168045019a004454880d3032a48d4909804500222a440ea801d00c607642f8912b00ca03340698195246a0fe42e2830707ba0c2c314862d1f1a17bc04882b102b605f42a940d3808a004454880630c5a019406681d90bde024408d824901a602cc0d78317242606ca069c1d5004207641158d57017a307c0ac8eed02ed004603280cd02360114031862d07ba034c07c8f090a3a08940d7824923ce075c928801d242600441cb837f1dee18541498dd1153a039c54942498456076a112c0b31aae040a0edc4dd02b1062e236936682b30fb43f8905300ea34ca07cc0d300ca03342e2804500c618b41ee81d903aa45242f885ef004200740dc912b1ea648d41fc8091049a03e47c68337055a0b640ac862902b613540bec3731ba20f2c0bbc44519922a920b2cfb30795056e2178fb3075505661ee861508fe0e0a07cc1af24260b8415a90cd0a05034e03280cd0252018c3168045030206140c1817f01a614540b292d30c5a0f7407c91e703ae494400e810f036617b41de849a821f0f7430a840c81f318b42e285f10bde06cc2658dd102c241fa069c17f030606140c0862d07ba07640ea92350be217bc00e912b1ba20cf490981da819b1714022806500c618b4a1583dd019a034c1588a9103b20754048822b0be217bc010801d26c602e489583f9255603e4185851f060e18a408784d506e6374408bcaad15561c54557410f885e042e0f98dc881f306b46e884dd0a061c1c23c8b5108a2061a069c0cd0b8a011403280630c5a50ac1ee810f01a6075c0ea85ef1e12024482281a71e22040c2b581e51aae114428186290d724d9a069c02103724bc2066c06500c618b402280cd15220c5c184815503aa024401093630172062c95583b4819b034c022806500c618b406681d703aa17c42f78f0925a6034c03c813d0c5a3744048816511f644ac26584bb03b503561368108819b008493b407980da02744fb93ee80cb0114032803d00f2033409d80b1018e06fc30740cd81aa018c316807910620a8c022833b285603e406680931c1a0c7451b850b0392139451f82c10bba1b4a07cc83105460c3c18980f91c1a042c0e48093146a28c411182c082170c3c1898093022d0356032803d00f20a7c02280d5027602c406381bf0126429a084cb1d194a337438c8ca281ab0f7403280630c5a01e4418829f05464384022942b01aa04247068093063a21a49aa809b0b15042687080d51c1a0a7c049815b10d24eac0df843e81ab0a7c036809d13ee0ad4925836880f3019401e804500c618b419d942b0b8a01e415882a90212024c285869d01aa04ec036809d02b20d2c0bb8857021641fc2f681b282ef04ec2859333267211cc238931d085e126ca17415980da00f4a1581d900c217c42f780b322561a1c87b40d58a160cec0ac8e0d148228cc51b8a3f148e0ae4337829d0e4e03520acc50b067602744fd80cd14ee02e405f88570cfa3ecc79081db02fa07cc720410980f20114031862d0676171418b817702760424036815920fe024c28385f10bda07640f0cefd0367076c6e8417780f20c5c022806500c618b419d942b02ee38340d980931dfa142c5238a3714a637420d9c30f062e0aa401e862d07ba17440ec81d50a161a742f885ef0042007489580b903c20df402d81db0b6105de18783170676027407c8159017e19dc0498507036501e62e28065007a4384031862d05ee046c09d806d013a031c4fb8595016601e40bb815706964d5413a885d0cfa0bac98e933282af101430381d880f3018c03285c5008a0bdc09d806d013a27dc01e80c70b2a101408d810920fe17c40ec935502ae1862032c0630c5a0114a15809700ca0a8c14f883100f2004c0208221207a17c48a0912b21ee0a2409d811706260c7203cc0630c5a019441882a3008a025c19d942b00f22a44124831d027602ac05b806d044a4f5400c82e7262a196c8af8298863b0cec0668e0d146e29045168a4709ca15fc7194249808a01e454880630c5a019441882a3012e0ceca1585c5062e0c3c189811702760424055806d02b241fc00c85070bda092208bc33b01f2383451b8a41145a291c51884e50afe097c71240f9813a43dc08b407980ca0a7c0228097285601e428a81bf0392088406382c103ca04ec0ad8e0d1462043c194407980c618b40328831053e0a8c0228097067650ac03c80f9027602ac058806d044a27dc9ea8019056a3ffc86682998a1609267d981db0492370203cc62d10620a7c02283dd0b8a01e409d8109015601b488789f7261a053a03cc0970c5a50ac03c42498a0e025c1f98a9504c229ba03ccdd114e601e4706850b147d01e66e88a73053e0a8c19d806d013a43dc4fb8117056a215c0ab850728590196022809700c618b419d83dd00ca2a4403c80150026479c02085f11e22265405c813b0a1610b406181b39f6650b46e84079808a019454880630c5a)) (q (ReplayFast.packedGroup 6 0x1abc1d98a1300a1070e04f80bf072e0fe4445848282eb004408180450a3a05d40dfcdb102ca0b740d6ca9714e2098453141758206147400880a307ba17142e88713008606fa051c54d0a9e50ac87b80a2820700442a78103072e26a2081c1ad002215340818045167650ac2e285f7225605b40f581de820706b428e80110bea073c0818015017e02e49558164820700440e785f5285615341ee85f70a9e061428e81ad0b4e3b9c42983971ba2040c074837d06fe32ac4c681750e0e10ba0d6c51d0b8a0f74a1580110a9a17dc2e8854f030a010c2fa81cf03961c4c0d681c30656040c42941c38ba200440e785f5285615341ee85c50bee0614021851d0e2606fe54b8a8f150e16ac56a41ad9c1a28cc5248a2d146a0aec335829d0d4e094a020cdd104e2010466b871519b5061603684b6830700f41ee8615071e0e0a0bbca9715a61c7456b41659ba2056656a8ad30e462a5a0a9cdd104e20f2a094cdb11ba209c42ac8152823317bc2f682c703b104365ac8f6d0c49042e399843881ef3cb477b40658eb61d7c37f901e80c70f744fb811910ae157431282e70499010e42b92b905d101061388cd8802301141ee80630c5a0194008829f106201040588b61016a03bc6ab839703223d4c11080430bde17b47a281d3003a0ef2021c0ef0122010c0d683170211010e077809102b2140a020c0630c5a00444188065008a0f7402085ef0bda3d1435783bd003a074c021805121c2217408640519e123d9c6e840438bda0f743168f45077a004c35a86af10620a7c0228f3b0122437c94481911dee185c02180511d3225f46e8405180360a4c05d4043833606940c7831907990106031862d002220c414f82a300ca0114a1583dd0b8a010c02080ab016e04a46ab8177021603dc028931d13ee088481e814f030a060c19b830b106a05946e84185835e043c492831702ad03de0088043008202ac0bb810b016e0194031862d10620a7c1ee85c501ee4504a288189061606120c4d45107ba06bc18b81858c5205f61bb8379163d03de0e481c31062006495787b510e2229c44788ab0afe357407b4177807a01840df81c900a2009a085c04100ca06740c28011016e355c055804300c618b4418829f021643341cb8191056a056638381579ba2039e54e80e715362a62086c8a7111e111c43240418086004414f82a300ca018c316804502aa0104870803d04fe04342814041808a018c316806500220a7c02181550082042a0aac1a917ba06c2020c29f054650ac84d810d002a004c02080bb044240f42f8912b08f23b6a086c62d2856171408781a7004206240c5865a8217125403140d395b629542598abc808f299c1978a648087018c316801110620a8c03280452856011c05580b702523a640c0819b012200f408580d322be40bc02140d39f66034c1ee86ef0c2a0e0c20f810c82a7313c6268723187904366e4915708aa118470b410b87ba0a8c0e1801903c603047d9915f205e135a060c9b913d2111c461404780c618b40088831053e0a8c03280452856171428e80c1008e043498e86ed0216043c0d58835066d042e14f803d00a2171430082a30c5a50ac08581ab066e4e24185941b0cb6027c05d802707ee06fc7d98dc91ba22f646d8815304b631c43318c7282a730dc6658c26821718b40c68109019b00f406640478182018c28e83dd007a004414f82a300ca50ac2e281c3018e042c023810f09ae0084875410f9eba05540a9818b056a196c213863e808f011c08781aa8217147401e80110392019c03185f101820f74032862d106201142e280c303562d8c1858307056218a41b988311b92240400c809f01ab02bc91240c387ba063406140cd87ba18547728382818704f46e8810911f60c5c06140c180c614741ee803d00ca4384316801110620a7c15180452856171426e81a5031e0304086850305ae008415a841d0cb61c14877818b03ee017418692890aaa36c46e88a5107da1fec6e58583019a1c7438a8c9c819b31a412e8c9e818300f487082a30c5a50ac2f885030042107432d80238176006c23c402187ba109c23583830c2a136a008c06500c618b400890e101de008401185ef24a2217424d402382ae018c316801101823bf401e80651fea00840fb80cd01de43fc02290e101aa494442e82ef00465144316942b07ba17140ac8efb030618a40218e9f0215008e26e8185033a140c3838319047e36c46e883ed153a1fdc073802281ab004401e806501823fd40ab80630c5a3bf401080cd01de43842f8862d28560f742e280d528a2056477d81830c523a7c2a9810a82b306bc18b81b281ab43fc0b3942b0ba2067428180d5015a21741a582ef114e221c44187d31155035605e868722be006c2a340c18042055c06682b100ca004407790ff008a00f4031862d07ba017474c818103364a2477b86170c2a0c6414482ef09ae195c217402182ae07dc0668065002203bc2e2804521c2018c10280b9018200840eb822b0be241fc06a885d02c605540d381a9063613740ac415b9446291c2208a3c81ab019400880ef21fe17141028063017200840eb85f120fe0a242f7822b0182055c0fb80cd008a00f4870862d07ba01749448ef70c2e1854a3080d50636374427a81599fa236c206acdd1063205548b380d482af0334032801101de43fc2e28045007a) (ReplayFast.packedGroup 6 0x2ac09d8027033605846e840218bce17a4316803d0a9a153ca1585c5012603bc02b810f004249fc20e802280af140c06181aa809700d40238011039a4ad401e81c7018e0f742e2804b016202ac05b813b00ce009c0cd8833130e03041b9861f1ba21bf4a3c404b8022011c01e80350b8a0f740e380c70086012c2f9854f008a015c7a883bd10ba006c30880ba80af0044023803d006a07342e283dd038e031c021804b0d864ad414f854d0a9e011436b927f013e024c077816b0176019c2028f790c7e37241718227049a04f48cf86ef0911012e14f81cf0b8a453499783a90802027c04d927f03161b047968705060900d61ee8047007a00442a6854f2856012c05180350c5a17a42f39435030a04ec0778057003602f47bc83830c2a055a02bc62d00ad00d60238011007a012c05180c9250a15342a7942b07ba171406e813b01de00d42f980fd1ea20ef442e91d081fb011c01e804b0b8a50ac008854d0146032494280dd0276011481480350be6168c077811b02d61b5c221801b02c644aa01ac0a3008e00f402585c5285600442a680c9250a037409d90290b460f748a6932f0752010c01a816481bb0f7401e80c7013a0704134806101661652064c1cb038a40a406440a38096011c008854d2856028c31685e90bce061409d819b286a37440b081830211028e051804b00220f742eb819b01ba03f42f983b31ea20b741de89871ba103f60088dd11dce13d45a940dd8bae011c07780a307ba004406e86d724fe039e01e854d0a9e027c05e83f91ef2120c1be801d00ba074206ec04b0bae066c02380ef0236004402280dc8147012c08d83dd008e00f400880450b8a07142fb85f50bd6031c021813b01de06040cd80dd1dce04540c5854d28560f742e2816d0772028c93f40dda11a1d6c37c85a924fd012e02380110a9a153c022942b009618b42f585e90bce0614309869700c63834049886900af060c0ab404b8022153c02382bf07ba00f42a680450096015c773885301de03cc28580dd01ce17cc7a883bd10ba006c05f40e7a50a171499782b50b4220d408a40dd838a16fa031c0ef10a5015e2a6854f0c22214a025c047002215342a7942b0096214c59680ef00ae17cc0c285a680af1d7c1a48756809700442a78047057e1534022804b250a184c02b86d724fe027c76c809280af0ad437f869b0ead012e2a6854f07ba17d44298b2d01de016c3af875711da18749444047808a012c31680e706763c2400884b50bce17a42f5854d0a9e50ac1ee85c5030a011c0318f8d01d2065402b829f066e4e24185862901ba05f420040dd90ea36c4438825b10f1015e2a7942b07ba074405e8017003a0ccc89584790d72054a023cf090122037414f833727120c2c6d88dd106ea011c6e581fb00ae33d206ed34301b9039e02280110096039c04885e70bd218b42a6942b030a04ec07e829f016202ac4188103020b221c45585b3114d040e025862d106200442f385c5080245040ab87070a06062207ec0450022012c04885e70bd618b46e880fd003a3d6c0e882dd114d03f60228011009602442f385e90bd618b42a6942b225603f400b81d115220b740ab820d1dc103f6008804b008a02442f3862d0a9e50d41ee81570c2a4c42073c51d0022012c2f385e90bd618b4073801b013e44ac93f86b901fa20c40ab40fda6860b740ab40e780221534025851d0bd618b42a7804501ba20c42f3862d1ba2242c2f3862d1ba2039c0e685e90bd61534a15912b041a140c09440dd817e0e5c05c81911e22074400b82808147109c269406588520372025c0450146012c03185c507ba091c26381030022070c03293b301fa074400b801d0219019605181030b8a0f74022804b038603a41238011229a0ea42cd80a3020617141ee80450096070c0748247098e00442a7942b00c903a6055934280cb074405e801708b1018e0cc809680971474051804b053e02c405b80110a9a153c34d85cc8097004403185f30a3a028c2a6942b07ba17144508483092e0ef40b1942b002215341ee85c50be6061409d811b008a120c24b83bd0096372430c927f080a0ff405e817f032e089437f81f280c7040c8a683a9265e011428e80a300220f742e281bf006a010c8a683a9265e171404e810700c500d608d85c50022011401a908d0c3210140ef89f7017a065c0748064806b046c1ee85c50022153402293330276168408289f7035a18642828405022a2cb401a41ad9eda0512086c3dd0b8a15342a7942b0be6120c24b83bd02c60ccc05e41038146046c1ee85c5002215342a780452856073c2fb81850276040c0cc8195048e0f7408683b902da186420280bd02c61ae421c410d893241fa081c51d0b8a50ac008854d0a9e08ac2fb8185014604ec2fa81cf038a046c02288a1225605b430c84050206058c35c810d1ba205d654b84d115a9043608d81db0eb5040e01389f7017a00fc0cb8c1f00ca092a051c51d02060f742e28011008a028c0ba81ad008603f614f85c507ba091c19a8b610a9a078c168810d01f9078e2e283dd048e453499783a9053e17148a083370802077e04f88cd24fd06b60088175039a040c022851d035a36c20bac103008a0f742e280110a9e50ac0ba81c303a2005c22c936283872a4416a826e82eb004408180450a3a0f742a781750be6070c93f86d7077a)))) (q (q (q (ReplayFast.packedGroup 6 0x11400883c50026438403583b900a2171402186010bf2284c11583dd007a264430a83832052284c0b0841f09ba0ee403583c503361294202818707da1a343f987eb0895014600b801101260142021c54d008a1a5402185eb131a3742021c54d0d2a005c0098011078a453408283dd00860174944861513223742021cdd11322186c0218db0808b005c1ee801300220f14a1585c520a241fc233846524fe14442fc818300ca119c232927f0536024c28481e10a12119c232927f0536024c02281b280cb00441e285c507ba004c01e942b20a241fc233846524fe1804288905901564e2c34e806503920064053806080cb019400840ab80260f7401e8011078a1714a15905120fe119c232927f0a22180482c80ab0696017407b40ab88ce119493f80450546019620c8686808b119c232927f10621a7490981d505560aa42ca40438086011448a825d12310116130825f125d010e499891b04b6251200bc3dd002600f4008896d078a50ac2e2862f046e084c7d790cf1ce202ac147815d0a9a1b6c828865b0036005c7b580eb00c9005e00e9042802701140088017084602dc009801d003650ac2e280431e7a062c201854d0a222adc19d93a7066d01160088017008601143168cfa808b004400b8423016e01ac048804506ca1262022c0b70022005c211806b0122221c27280430026007400d896d28561714201818b05d22a4434a8499008a508a05ec42309fa225c44388ab0a9618b484640438022005c2118013003650ac3718042816f004400b84230026006c1e2942b219e39c42a680438db6100a00bc011002e010c055942b017a004400b8043067602ae1e283dd0b8a18bc11b90cf048e50842a68339042202da021c043002e0044a1580ab017b18b428880950a9a416445089348157010c00b8011078a50ac1ee85c5017a02ac82840bd8022010c00b942b0b8a02f414d809700a241641b28509072e092a028c051126902f6a15854d20b224d4055c06b014b024c028c0a5110d010e00b8011078a50ac1ee85c5046e15f48678e712842044c2a686db20a2023c38686951ece09e200bc0430156014400885c5078a433c28883dd002e1b6c2f78f13048e10e200bc0110156144402183c5219e3c24028823b07ba02f43298365072e030419b82b1085e02441be8013002e45240658685153e2a8421d8a26817b02ac2e28011078a17e4867851100863c24028942b20b224d4876813500263d2c1cb84a516c63bdc1588f1e808702ac028801112da0f14867851102ce010c3718f230179010e02182a9002202ac288869d078a433c54880510476059c4b685d1008a193c1b282ef072e030a022c23b002225b4a159059017a24d475789c30122264443c8871110e097c6e040438156014411d801112da17141e290cf0a22059ca1583dd018e072477e80c90772416477090510d0e01142468042819325b4174823b0ba224d404888a71106221c3e988ab1ba217bc89e8176818f02ac028801112da0ba411d83c5219e14440b383dd0ba202f43718365072e030434e80c381222a245498aad0fa62aaa060c653055a0a84217914906f902f611d80112856174482c8695126a02444538883110e1f4c45085ef1155014600885c5078a433c288942b07ba18040259051003a01ac04881d3152244f402840b7a8560b3482c82a5126902ae2a6854f002250ac0559059072e004449a806b03b902ae2a78011072e0f14a1583dd0b8a18bc73889a920a1028e0238310813736840a18d8e80af015c6e04063807a064475e806680b7323c1118c6c80b303b400f92851d79015e6508c4b04c23092025c8311dfa0762023c4f92656139c71c4045952214541108eb103ca18a2021c091121d00fe1dd84e91ca5008e5698ad70e2a2b52008d42b07ba1714008806b07923c2c11d912b007e008c0a4846b08f2149c93f865b05360a8c33e811900b24942011c011007e3c2c04283c900d644ac11d912d07ba144c0218023229a44740c19435062a141c084402387ba00f489583bd004649fc0e380e707fa016c77b404384760f2403585c5053615b42fe403f802244b409980111e160254021854d00220f24035942b07ba39c41de865b1ea2027c01f829f080216448a0403f80d615341e483dd1ce20ef4a15865b22560ff42a7814f07ba18bc11d8f0b002e00fc0e88f7704e61bfc8cf404380220f24035823b07ba171414d90cf0bfa0ef4316811921863d140eb81b91e224942011c03d004e0a0c8954021807a019c77b81c101b64d52008c047007a00440108023008605bc0e680608087011c011802107ba00f4008854d0a9e0114a1585c5008618b425a833b01de40a49c58ff510a63d5c0e08efb066e3e343148e9f0aa63ecc41980ad255d010e1ee803d0a9a153c2e28247006a03bc9c588530f1a082a01ac3351ff643a2011c021008e00f4008804507ba1714011829f02de073403392b5006a18b419d8337271206940c6830b0c520dcc2a98dc9120220cc0578400806b00f40e380c707ba0a7c0e785c5048e010c19b810b03c5008e0108047002215342a78045004618b419d831500c5008e01083dd002215342a780450b8a091c3b388530332024a010c047007a004401a81cd038e008403090290162029c2664021806a011c00892b5007a071c063829f008a012c31685e70042) (ReplayFast.packedGroup 6 0x114009925f264208ec2a2810d003e034a020ca63152e097c53f401f871200f441d821b00ce488c07a92fb1d39004e009801f026e44b200fc013078a007c2a78d57081e0d9488d85f8803f010400983c500a2012c02a82b700be004400f804327060262025c3c500b1007e020805100224e0c0098f0300ae08ac032801f0106012a00fcb3b078a00f49c583370562029c03081950346007c25084a30f7e3c841d68382814f072c0de810d0bf2079c9e6938c81070e5c08b4065878a017c02cc3b708ce119493f85f880af2cec00883c515ba17ec99785ff0a7e3ba402f85c900aa051c1c1803d27b1015624e819d094901460208013078a08dc997805f0812004c1e2823700824cbc02f85fb0a7e2b74193832d13de00440288397064e00f402c907880a3450406d837f23e60a42020c0411ba1012e6e0804b1a864edc6fe404b9d0635cc73f82f28087000403240418082004c02183c5002232ac40f91c30bf2072c11587090d724afc09a84a309ba36c40c3868d195230d412f8c7a8087010400885d1106204640258ee70086029c048404b802204640208083012220c42e880568083004c1e282370022207c02585ca8027004c0208f0b033244b2020c01100264e0c028804100aa041a087d03b2715015646c81130a9a01542fd410b8426016485340a58a06041200bc28701160e4460e80168027004400983c924e608ec4ec881f0149004e02880110026042c02a854f078217e48e185ca8087029c1c880428217044c02ac22b00020152009c051002617ea00bc001002d0146008805107923c2c89692730476276440f8199014b17ec128811505ba37446d88271014901060088f0327060694020405180a2004478193830a060102028c01100a2043c041cee7021a3bf4418803d03aa0cfc34a869d0706194c17c405180a208dc04880831dfa0592041c051046e0244085811102b2020c701411180221744089811102331c3c38482a90c9e1a5a089d2131aad04464188056821b0e841d7410b80a208dc048810d02c9015e1cb804280a3004456e85fb0a7e15340858111007a015c7508f8f07063bc402840578d2a3ecc2818b5300ad044608585fb012206fa085c5fb0a9a042c7c7810f9ba209c42818b5282174a042fd854d0a7e153c008828f257e47cc08582a90d2e32ac10485a4821700442fd828f257e153408585ca821b153434a410ba7a21a5a06dc1c104223a847bb80db057904260148550820f140c6e88105958a2b4c38d8ad680f701bc03d404b9dce012a023c713008d040e1e7901481fb14fc24240fb87b20e7207cc3d3267d03de008910a81d70d741ac40e7870e05a2069c09101a503768818ecf04320762069c5031f662b12066c3950069032e7a68dc8819319547a240c79062255c8a48fbe8187024c56240c1a2924e2a05ecd631c2a048473140af815e48ca05cc1b90b2902de10b90690761029e418838d1dfa3bb4a1240a5814e029425740aba46602e2053cc51187a1c6462740a5a6a60db2032cd7b1b8208b40324099871a045a032cd7b1cea4edc74340559ac637249db8e5a80a3140c07c4011802201160008dc480872ab45418aaf15261a8438c827a806b024455440138a9e14840008012802f35dc1358e728027358c7318dc91cb600b498440118022004c1ee85650c921abc31585c513c61514a15801701f61bf482e85af220619cc8a48a570cb5005e31583dd0b8a15944f186490a8a3f14a15913d01321cb439993a50222086482e84290579004e008862b0b8a15142fc83a907ba159432489e32856004c07d86fd0e0641742d79103246645241c1842713ee1a4a009c0110c5617142a285f907520f742b2932100aa18fc79689f68023004400b842300261b6c371801b08c650ac32d841122b9004e008801712da004c01a87d504ce3e9c0a240358022005c21183c51ce201ac009809311560cec5098887114e1c8c2728dae802700441e28e71002e108c00e801b002600f44b6942b0b8a4e9c7cb82e9031600d49c5804303e205fc3ea4043a74e0f147388337017900d623184fd093a3e5c9d3819303020d0c8339355116e051c0ea4017802e0f74009803d00220f14a1585c5008600d437186e10db6414432d833b00360074022938b066e17542f385ef03ae2d8409a8050808b06640cf90f0806b010c00b8013007a00441ee85c5008a0cec3169421048e08ec0498034808b010c009803d00220f14a1580450a2250842a681cb20b2017c5bb911e808b004c1ee803d0022010c00b83c5008a24d479e805f27163c0c19b938905621754185830900ca147c7c68061279e02940e48204814b250c6e48dd101a61c544554065807a017c9c5833706163c0c0a9405f8332069425140458086005c009803d00220f14a1585c508ce119482c927f0c0217e40228f0300be147c246921d00c1017e0088013008600f423280451e06005c9c58337056210bc184886d03e637f427a83ca808b171400883c508ce119493f85f9008650ac82c8315034a0f52021c0170022011403580430dc20294009801100861b8ca1586db0cb6011400d84c480a3104405d4043808a01ac00b80430c5a3e840088043008a0ee41014043808a00441e285c5008617e40328dd1142601ac1dc8051002600441ee8991019a1854944805d00be04d40d340659ba2)) (q (ReplayFast.packedGroup 6 0x1fc12740359b9a016c01a81f5006a031c6e4805b288e141436a89e5000216ec9058de0818f016c8b8805b006a031c0668387010a4d12066c0c7010a1b5202dc05b0089025e003920a80b700d402d80951e0a178a02dc03500fe00d41e1925d1b92138c1e883e90fe61dbc3f885bb1b96371c67f81fb25aa481201acdc901ae025c01a8d9f09d20f440668d9f24621fc400084e907a235d422a918b0a0a279201ac03501ae45c402d40c587a2137c22a921716521fc4003918a812f00046e2823301ae00d401e83870126451484580c514e2072c790809725d9035e6e4803501ae036c06ec0011a6d027e91e809e81af0e1c11e822f1889025e1d0837c806b372401a84e3012e178c1e880cda5ae404a01acdd1019a059c6e48001006a035c06e90311ae9037622a92190fe20f4406e88a32315037606e845524321fc444983d10342063c0d290111d920a2c33386c7068e0d144c488cf120e423c8bd40d787a208cc271921916521fc4003905301fe01d2066c0cd1b92035c28084e3045e08f462540d79b92038426e80d71a7213741e883e90fe211548c580911145035e1e880d707d103866e483d101b6037467b8d7d09c607ec4f28c251522145403c93931a9103761e884df08aa279414540db87a20f9c06bc7f102ce08cc23e8f95000e03fa06ac03d07f60fdc13e802681a70e84176407f840e01fa064c085018f0f0c9768eff0396422a062c38706c6422c0e58a708147028c56240c3807a0e2c2d1859705b649b2060c58d01de520a05fc0290eea4db205dc263009a090c12080e1212102ae1ad9482814f3f547b840a590160bcc742409f9e420d8a04dd1fb05161014a084099810a4f5a041c3850aca0f74666837a806b0e1401a406587123afa030d26d10a203ac176405d84664a7202dc5050daa030a02cd28b0865015e1e092ed01d633b2011ccab034a008a029c245045a0bf47f8404b845a1db200dcdc90036014c12c84e7003e1c4c284804a80ab1c4c283804a80a7007c6cf40438fee1fbc41687e901f501060088dac80370104021801b28de34c200dc0431396010400f871300223504378850909ce1c4c00d4043803e1c4c00885070085012e19d84e51941010e27387131b9e1bc400d40418082007c0218dc30de20f141e884e70e2600441f487f120a6487c115881f2275010e0088ddd005a0f4427380111b5a492408e8e1d20660b4a020c4e7003e1c4c008850700821bc466d870f21b24e0c3848f6116a604642bb84e70de2336c18b8bf900de030c021826b0135010e32a864f013a4f52020c01f07a2139c0088ddd005a035c924401b8036336c18d8f610c062d4a00fc713002500761288a7e8037336c9c18ca0802f0bfc1f44013a8da374400f80170026006c077801d0db61b8c09a90f10cb649fc0dd93f90842124c8388ab702a90076009801f003600740088f610149007600e804104363b3c88180c080833d8c063401d8a8a17d416e89571062043a00dc01f008604d407790f10036086c02e801d034a3fe4158842f04c900760098043003e006c02e8011003a3d8402a401b8086007409a801f01de43c400986e30db6005c0088f610036069459d8a0b223649fc32d80ab26e62d8c158804b2446014c020404b941603bc2b9803d008303549d8401b8086007409a801f01de43c487680130dc61b6c1e280111ec20104249848f0176006c8d3804b14d2446c25c404b871a49fc87785e5069e0dc407e865a803b04d400f80ef21e2004c37186db223649fc32d9373018a440c00e404185660104393871f19dd01061598cad0e3632a200ec01f00260044025854501ba07542f2801d03760104879404b8dc61a52021c01f002e004c0088043034a06640cf804b00b201747b0805680b32cec008804b00b2151453485af015603242ba405996760d54008805901563d1432a856f164a372a02cc54f0a9a10741b492248087007c00880131ec203bc021804b8ce61b9c7678695220608642a2910710ba48d2020c3e11f5629a200fcdd10096004c37186db002e004412880911ec2016402d8041003e446c32d825500890106020817680b743b49ec4041808208647674059802e36c2025c01701a5007e09a90f1013e10445b080be802f08dc00b85452826007c9fc804b026a2d84878404b846e15141e28d6721fa04d487884110342127a00fc0170a8a085400982372796129c0098017046e1514a0980110aee012c00f84c0809708549e5832706aa074c5b081b904ae0a440cc841d21dd007e00b82370a8a00440098f6101ba010a00bc01721da3744009804b03de08dc0088f61003e0e5c02bcaa9198a331c0d2871b1975012e0098011046e4a040258f61072e015664d8cc50e3a331a00bc2370026005c6ab8abf0d62430a00bc0171ba1007e193832d0116042a00bc01100263d8402a801f0a0608dc86b81ef064e0cb4008810514160a1c0c681992202074c2c5833f002d007e0098055046e004429081ef27663d8428187c1020a022c13b801f00b5015600980111ec208dc0258042803f13bc74487db156a007a025cf631a4a255a021cfb30a060aca00fc4ef09ce39da009cdd10022004c2a28043078a17e48e183b724be4c8411d810d0096007c0224051800236d2025c0910096015456a8ad70e2a1c5c56988c71589012e04881748087) (ReplayFast.packedGroup 6 0x437c2a78d57127a18ec0a5800c816f496c6e6400d88ee12a426f920b0a0600344ed89eb0afe3f2a04fc4df242e267c8cc409b9b86026c04f80bf1a65026e1e191c70136027e6e780111b99026e04d8dcf1b3e00046e2809f1b96047c2788fa90fe21fcc3fc88010ede1e4427980e509da01340bd81fd03f2050409f8ec5064102ae6f480a38022379a020c0411b55027e1c28ea90a7249641e1806b06f6020c23c8146813746146c640998052376c118877a8113007c28380a280ff1c4c3188034802700540228089008a0054009801110a20f7400f8fc10c2a01fc01e838707fe03246e68d331b1a37241e885888113438400a8387002619043218085290603b4044858701364bb41b183a1074a20ec9548f2081130e1c01e8fc1070220bc069407f807a0e1c07780671dee064427f8cf1085620dc1c98fbb07724bb4176807f035502162c9859f1f820e849764015802a36c201ccf9507a636fa00acdc3002a00e48058d3280c7427c6964039805a00e40318c49000243ec6f4406380720054009801f0c8208b40168a4d25363e541e88dfa80bf0f44994403b848a380201cc001007221446e24039802a00445278dcd199e10140168f9507a23ff493193bf1bed005602f8fcf1b86017c00a808500ca017c00a803d010a004c00f80391bde37c406b8ded09fe03bc0998d13205100e600a803d002619041ee805f003e3734042806b1e1e04cc81483a500fa02dc95480cc802b031c02f8fcf017a018c02f821b010a3c3c0778133013e40a483192ad002a00ec01c9083011203346e6408983da51da031c2c900bf370c6e380cf1a65008e6e682331ac5007e32380110c89004e6d88013008a4384011401380460044009801f00be402c27e825100c62d7427a8c6c80c713f403184f5048a31b2031d3bb1a81017e0118fcf0026008c008805f00c634d41e983411a7213bc2e091c904fe116c69640638026008c008805f00c6375417e87f11c8d018e9dd801280bf37746a080cf1be5008e009808900be008c1c38713020e018ca2d8dfe80c70e1c087405f8156008e04c8db10112008c1df805f008a00f41c390bb25da0bb407680eb1dee3c849d3806280bf042436180890046004c3899035168a0d941df8045070e105497682ed00be15042078cab131a407432d86b723ca0f6c3878ef1055e15bc1c0410980260224011917100021c4c81a8b45021213f427a810d19ad042608184f51735008e6d880890026042436486c30e26042c0008de1007a0e1c27a8023021f3bb4087402399761c4c281802307b612fc1be410f8186520a086c68d1bc9042e1c581068213004c38986e9045e3152083c21b0a9247e42da910310aa5092060c3d11a7502266e680890133004c8058713010a1ba40608107007a0264735870b080d00765ae801c8183000438986e9020e398a044cdcd1b86004c04482311a6502269f58d3280270224a238089002603046ef900b1bea13ac1a0808500d63c3c84d8133074a0e9c1e48d9b00fa381c22d8c471c120dbc1e78deb007a40a47fa8295016d041ea2f8ad48183004c0848088817b00046f040899ba236c40098089002202f408383c10181041e0008d370112004400083031bd102f66998013011200441818ddd005a29349bd8df28137159c1078ebd290502266d88dd10026042c0778089007a0f6c1c38fc129060df421581070b1a4bb41d292a926a90226009810b000202248008de081133734000810b002613fc84d80891ac6351c083845b1ada13ac04d40898026042c80084ff213602241c384eb1975022600080bd208e0222085c0ef1a66370c6e680011ffa37144308dca821313fc0428f0f01de04cc1d083a5036206a4954833119e2429a060c3db1f820304976410781de214437e803d09fe0e1ca418ef7032247742158fba8187030c8f040a5a03210e2009c0351f9e00d400990e101ba00d40098db1020e000400890e10149041e1e8801121c2138c1f487f105fa04160008e688027041469a8105006a00446c18013020e34ec27183e50fe21f643708501026a454c94a91d2820f041469d8035020a00446a0815f1a7101de2808076820b36c401a8011020a0c0c6fd4105a772370a07fc2ff07d903ee1a083d124621fc409393951b15027e042813301de42c403e4097a4321fc482985bb012e41b2030d0bb007a0e1c42880610742027c1be4035806a36c2071c2310211026e4f28c46806b026c01a4063a6aa018a062c1b70da102b67828d3e813737340628dc9015a03ec12783d10682026c687802b0b760a2c1f391fb08c21fc42028d9b112604c204dc3d106821404071802b0135038e1e8834101c64e4c67c40fb815a03146e483d1068203ec91887ef040216ec9918d8c81f7402c6cf40ad9b9202b469940f59dba34f2071c137078e14042349124818b03146e640e183f6025c96840c5818a00d601a8dc281b721446ee40c59b920334062834107a2369427492310fe2224c938918b01c64044292852b25bd035e11780d6818b03341a08dc907a203140008de10516114c2308d91025605346b5807881af0d041e885291dba3aec410845308c21e742c240c78002396a062c0c71a720314066d3691b91031e06280ad1b91031601a8d351b9200d40628dd4815b0f440168518815700046f3407f807a02b405980aa80b7))) (q (q (ReplayFast.packedGroup 6 0x13dc6d487e103f61f7c0179370814b00240008d9f1fda3c143f88d3720a63dc2050c07d0016002412c8019012a010404e8f05005602847f687f120a63dc469940a188c634bc116883920464fac66786c309ba36bc20290be805700ac5a38d32813b36b47f687f11e0a414c7b88d4080c713dc11990228083002c025800904b20064020809500c602b427b925280c74ddc6f8401980160024025801900fa027403180a1005602948fd40a1880a44d405080a587a23722050c3411b924e4c6c640638142018c03fc25900563dc45a38ffd20a60f446fb87f100fe12b2050c001068237a46fd92190fde427c9d08d98813b01f400c8009013a13f423183c7026e478c25184050d862094937409d8012006403e802b1a662d1c1199263199e1b0c9e0407da6ee371a00cc04b1b99002e67f80a50012096402580a1012a033c782802b07a647ec20290890fe61dbc3f887d9001601ac09692db013a40fc03e802f0031002e84483d300561fc43cf80cd1b4a002c34540cd86820332067d0890fe24dd47828df0814300ac1e991fb080a42243f888930fde0284067938108a60d0499e40cf80560f4c8fd840521121fcc3b787f10fb21fbc067812b00d64b6c04e802f27da009ca00845303721bb2067c3411b8e03369ce8d8c814310149ba8df123c637e405091351b2d02861a08e0e80db11a4036812f013a35ac4fb9401164e028415a40a5814a0c0c699404b814a09640b9804a81030334679404b80220204686808119e6012c05240cd86060292065c25902e50206040800904b252140668d328103032c0668009045609640408d328197004406593771be5032e004802b0ba20d041e99089156a47ec3f887f70f5220b433685c101960fc41cf40cb848a4cdc131857b0195033600480cd045a0c0c00885d11fa6414c3f880cf008248c46fd8a4d1fc63822067cccf080a0c0c1e28011276e1e846fd40cd80120c0c008822d2791032e2de839f0c1a182c354850f0f7901de03b834e814b002467f4099803e4f62047c26707ee14041ef86fd0faa4e9c04786df0149023e1fb90930dfa0f7c8468755066219dc80c846e80ef04e42648542801300246d8407187be0f6c6f44009801208d400485430131002604c800d011e34cc03892b71b92004402f83c5005647ec2028d9f00123cdc6c64071a56e004402f931f07ce08ac3f887f70fde01c44048dc9256e00446e792b70022017c03b86c304d60d04707800109c644246f5909f1b3501de31d8076803718e400d80cb1a85018e69d80c10b76000469b834109c60f943f7932500c5023e04c800d005634cc95b826b00222934066808f019e36b470484f91fc63e1c3f8840520a603649238d98819f15dc52683c50022118c015835107a64be4844931f0fe208ac8438071258a0e5c9ec8aab1116177c2bf85790902296c55383db1ddd033652683c50022118c27e90870fe242249f940998132371a04dc3d31be502669bb800d813233f400680991b6500e67e990530fe21de441390130a4242e2006c0990072016c0064039813202440068039002234c46de809b01c636e204dcd31000236d40088dbd07ba118c118940d013608f443a4039801a02640008db51a6236fc0148fe5007208ac9038dbd0a9e355c8e780f6801b02640068db6819318142bb838506f6159492e85490ac2109c5538aa50a1e156c40b880f0a661974330866f0cb62aac54187031f7a440a04cccff001a026406491871b8d03267c28dd4813700a4118906d1fb6414c36187f11fd6013a04cc0c9013600446ed80991a6603240148fef1b41026604d8d33019200a40088ddb013208c483686c3281a414c1e887f11bae3f641538dde8193026c0068d330022032404780cd1b9a08c47e9940d0ef2414c1cd83d1104e1fc47ec83ed09ba13dc6d38daf1c8a18d445086a2819b00446f880291fde3692064c0111b9a033401485bb019103360088df1019a08c46d1940c819b00a42dd823120da3ae482986c30fe20a9c7ec8df48137026c6e140cb8dc24c82064d06d046245ca04dc09b001a03246e390ed1b9903266998029019603248008fef1b59032623185b921121fc48298893205a046c066409b801a026c81880bc81370034064809a819b0efc20b901324ce1292064c0c91a65032e01492071be50326014805f23bd026e6e690ed019200a402f809b0daa158c924409b8192026c92d83c100be08dc6ab854f07ce1fc43fb9053101240b49968dc91b96104c20d80cb0d8603346e886f11f661ca2066c237078218ec49e40cba236180204dc05f00520f9c7ca87f10456414c816811b013503268768d388137153c036809d1aae27dc99a8f7b0dda18ec239809a817f11dc05f40c7815e4ec205fc4f10da500366d8800d19fd00160028fa8816f03c492d82ab055a0f0405f80b68137430c98e400d9b86003404d40bf9e5a10bc0138413053e415205bc3830ade4f34080400d801a01145c880b7017e0f4c6cf91c50fde1fcc3b78d8d08b624c407c40bfa30a003205bc0b7172211dc6cf8dcd1a0602fc6ab8405019502fe11c83c300d60f6c16284b10836104c88d853d0c0217f431d90c2816f2e445458dcc801b0f4c0068d3308ee158c7a3400d801a4f7c699400d9a66011405b8dcd00520f4c23b84eb24920d841e980291b963e5411583c10b82) (ReplayFast.packedGroup 6 0x2400e8387007a0f6c7e082590ba208bc04990bb211648f49d68363015222841a58a70803f13dc6a9401d870e00f41ed8fc100d63aa492c858d00ce02cc1f781c51e690036059835e801333fc004800d003a007c11980291ee21ddc3b7807d03f630e4a0680a71dc6403402682c31f9a0bd4018803302f21edc39287cd0645007e00f805b001234d200fc009001a007c017805b01ba007e00f8009001a00740208233281a029c1e884eb007237b2020c0410012003400e801f00b60304a2683e68083007c03e8009001a007402d80c107ce1fcc3b78d391a7616ec070920a803f0024006801d003e0174020801f06ca016c004800d04b2024403e801d0ba201e427e823d045e21d4027401f80b600240068259012201f40fd801d003e08cc7b88c39281a029c3bb831b073213743b7804d01be012c0d781b1027a054408d878109d63642025c4f709d6369200fc04100fa01e40b3805b0012003412c8091009601c400f87130dfa13fc7e18acb001200340fd83ed0fe2224c02d82590122297400e8d39045e16ec7e88a6f0a76240c0e48a8480e3016c004800d04b202440fd804b1552298c03f86fd09fe01c47ab91dc80ff016c004800d04b202440fd8a6300963bf4569868d1a8501e602d8009001a48fc697404187b6016c004800d04b2024403e81fb009600742e8864111422aa4531804108c60d948f285ad0b6e2b4c03c8233005230e4053929b1d720c6c39384dd27ba382203cc05b0012003412c8091003a1744025864100fa07ec5318a4b00f229fa020c009001a016c12c8091003a1744025864100fa07ec5318a4b14fe01e400e8009001a08cc020407980b6002403c800c80bb08cc01c405b80fe0024006825900b6371c040816700ba01f2040c07d00120034040923f1b490206004800d247e017203ec04b1b95013e1ee846313e6013c213826712a5017600e8009001a08bc1e181fb09d64db47e887f10fee1fcc24387a90ede02ea025c05d0102000469b808f010201f40258385010647e2047c0450102012c004800d0002096404880c900fb0024040804b008a49747e487f7105a1fc43cf88931fca01742bb8d3909d601f46a04081808a465403fc0091b8500ee76490110cce0d5c01d933680fb0f4c000801d0012003493882452022460c99b86cb007706d401d405d80de0174004802f00190176025801d001200347b890530fe23f2492e404b801234d4004800d003a012c7b890530fe23fb46d0404b803a0024006804b0012003400e82331f6e5032025c05d1ee2414c3f8823304b250341f68fc91bba20e426e86c326da3f646ea8ddf08c618c4047849c807719442af402fa08e00ba00ec001003a379c025801d00760044082403b8012003400e8001060634da00ec03b003a342a01dc009001a09640b9801d00220204686401d9b9a00ec876801c80f309146a0403b8012003412c81730012003412c8091002200741e083670132153c6ab90df24ba01f404d85151e3600ec04484d90a0a1b543898ac1012a2b1c2bc8ac306e628a201dc01d078249746ab8009001a0964048809906ce00442a790df00fa026c548851500be01e401d83e70fee1fcc3b2876f009a037c03f8645014203f40088d570a9e0f04209841b08a2446c36b809d0c01028638990df078249742aa81e91d4216042c182cf0a1a195433090ff0a6a1c4417480a1101a22bc248888280f300741e0925d1aae3c6c004800d04b200441288a7f0c8a1c4c004800d04b200441288879003a0f0492e8a910a2a437c6ab854f00f202840528f11015210da050c37106ee02dc758409b80220f0492e90df1aae153c12c825110e2298c52c86450076026c2758a5d0e9a145c19f8377015e009a04cc009001a0964048801104a200741e083670142153c6ab925d00fa026428a84d91e3602b406386450e26029401d923f048a36b2052ca7b150229f40528a250cc20b2c287852c818f09641288a7f159a2b4c5688579007502b61e0925d1aae3c6c004800d04b2145426c90df00220dcc0f493cd25ce04ec706815a814300240068259012200741e0801106ce153c6ab90df24ba01f403f86450e2613fc04a80991e360024006825901220044050809b09d62b1c56085791585026e04d8d3905e637ca052ca7b150215e453e40a18012003412c8a910a2a004419f81e9059e075c04ec22b008234ca04cc87107b60f0416290df1aae153c22880fd06ee031a04ac009001a09640488251007629ec52c8a790a623c6c4078a81107e3df42248a75016a289203fc009001a0964048801104a2298c53f8acd1e362b4c959803a80fb096412881f703f601f453d8a7f0a621914406880f0e26205441f9279129a29f4540833f0bb501f60fd803a80e31bf4a0a8621076e0dcc688401d801200746ed804b8012032c006401d8012376c004800d04b20244008825116ba21ec6ee801d1a6a0f4c17e91130fe220a46eb83e9095610f200ec009001a00446ee8259012200745ae825107b634d41e9887b10f208b48898a6b08a617842f8834e80833f4c82987f1281a0fb4275809a805f00a4a39402b8fb20d0422b401989d6002e26183ec801333fc02580090082002c12c8019012a01f404e802f00fe3c14060802a805f0d44004825900320254020807d014a0004005807101420e5c04c84fb1546)) (q (ReplayFast.packedGroup 6 0xc6004801580263672005c4f100150036003800d004200240438235234601ac0188dc70012021c3d183a70742468c08d8235042601ac0028033071a00f483c80df01d20d3405880b3218e27dc2ca852109d6102c1a9848b0fba1b243fe8dd1002a1eb420f8ee9070500ce11a91a3010e01a2018c0690426431c074859d052e0a4418382fb20f20d3420080b30171009e0028dd4802f1fcc3f5801588161132006c00503fd001e003800d002e005403583c708c60f7c23c8db11b3e3fb43f8889320221b0c29b9364804700040028dd2802b005c0068009002a008c06e88511a624d2c69e4023800e34ba006c007002e00346e780090042008c02283db26de009c1c492890aaa00a61229402804f0c942948dca80470084028936f00460c942948dba80470f1c035846307b60d3c0048861071220ec944851b0b9e193c1de901709f612fc3218dc106764bac6554021800a370a00ec0051b65003600b80070012037400e8d41002e003484487f1112603d4698401d81260192006c007000a35446ac800d1ae1005e004940b1a6500560028d34800f00240028125002900160028021001200f41c3801d00de005c0098093228a08b40114005800e005c00280111b7900860008007000a028a00ec001000a002400380110c0a34fc00e80aa800b0024022803d070e001c00b8013003a024c8a28005004208cc011c009007a0e1c845888b14da072c1a580a906c5008600480170026001c022801d1a5e024c8b88d3909e2214469e803d070e422c77b914501a24d5417881f701be0f747e08555083e18141f680c315462aa43fb87f31556142c28284bf0e8e1d943f5868d09522abc5568581089a1bdc350852302e2216a002c009008a001c00b8013003a45c46988d9d000a36da00ec3dd1f8215a401e83871dee214403583c31d5249640a380d508f23c849538020802f001c0088dcd003a0114004801704623f5c86e8d9e803b002402291711b8d005e00492ef1a65001e00b80010012001c8b88de8802f000400b90ed000d005e0048007003a004c00b8d9f004639447f681f50fe20bf46bc4023800e008c0fa80088047007400b80270052008c19240298012004c6cf8d5b09ee08c45ed40279436001a00fc0930aad007600b8de7002e0024977800722b634da00bc00922e2001a006c3ed0fee20b41e98245266e08bc938857b07e9001e0008dc5006200a401c8009000e438400640078062005c01484f1000e0104049803300aa00d200bc0070052009c004801d007e007c7488d7f1c7639541e984f7002d007e01f8029000e009c00f80471c4e390c27580fe808f00a40138007007e007c02383d71cb1011e003803f003e0f4c72492e8803f007c01fc00900520074003809300ad007e0148009003a007c1ed8fc10aaa001c0138d871abe00be1e9802e800f00248708007005200e60138df0800f00a40138007001243847024007800e00c68708008800f001c006c029004e36aa003c00921c200c4006805f0052009c6fc91c51cca1fbc003916a806300240258d32801b00240148027006200348708e90801b00c40048029004e00348708e42801b00c40268009070e00f41ed837d084e3f04091803907822aec82782c50b1a019c00688dc807300a40138e05006300c40048029004e43846f84031801200a401390e11b5600a4004804f0456009c025803107a64ba2018c00921c20f6c00f8d5507a600241f487f1100234fc0738ced0092101478e8d2c805300241c3803d27fa004a013c02700be00a42e88031007e0fa43f88801112601040498db70ba200cc01a8009070e4964202803909c2395a020c041001100e62e88009070e3aa4019852124d600d2018c0311be600c4004804b004e0e1c01e91450072148469c8da50b7237b411885d88063009c023804d00620014026c00900963502023c027009a001402384df1b4d011e00494750462011a026c009004e0e1c02585b90a0a027c69d404b870e021c75480eb24b1011e004803d070e2f6c290904f07420ea47e0805906f900e601e83872151009e0138e6f0072009c0048387007a0f6c7e0801d005217448a28047012638a4845923d02464eb41b180b31489011e0138dad009e08ac7eb8039801200746b68027808e00a46db805b0052011c6db804b17b649d429087f30fd600241c3904f07520d8c01e83db06fa107c7e0821327c2013c0578285004e00e419f4047809a011c02d804b24ea1fc43f79053112601d4039936b08f64fda026c047009a016e115804f80120e1c01e83db003a084c8a2804f0a924a2c0e880b5086a0ea4176404f870e472c1b1404d8012007469783d30b7200241ed8fc10aaa007400f92750fee20b4304860b060212a441187f111264dac95d88590f8a0e1c5ed852106c61014363879f1002011c78e82e5070e413c1d48363007a084c0578229004d011e0048387007a0f6c1be842b1f82007401485d1012602fc85d908b247a49d407993ad1f62413c1b187ef11460e94059935d1ad6291403d8d4480730e1c10d854923f221842da8405089d00a601482590ba2002401c80930083018432080890e2600d201cc02900be09642e88009070e3aa42908033006a011c938403380120e1c92c8ea9007a1904042858700ce3c841c04031812e38fa017d34d24e9007e275801e8053) (q (ReplayFast.packedGroup 5 0x2e0108005000f1a0c0064005804200140118009004a000c00491791a5e022c0054005802a001400380130002059c0068009012613dc0078d36800f00140b38003078a003400484630026000400b804507120f6c0038003002209440498658802f118c00183c51a62023400b8db48027003400192fd001100160048013001a000c002800922f2006c001800922f20494697400d801a006600180111b9d00360108019005a43ec0064019803a0064010802386820f4c00184f707d21fc4699912d025a36342e091ad1b8d0076001946f1a6500660068259004d004e009800328de34ba006c00d1b610056a378002801b003400c8021002a212c6e34019801a00841e984f724ea1fc482980151f12491c00084051b1a01b46e240158012000c8bc8d32801b002400a800d1b3d002e001800900220b7c109800a802f0f6c03b400f871214bc001400780d601da001cdcd001e001c00180630041003e00180211e520024037800f002e019495b8092802f000401b8db4801f000c0038021005a001490d8806800f000c0108f291b3d000e0028009000e005c0018013003200a401188510712017c6e485bb045e00749a392310bb21fc444990110cce003c06d8df306824812007c7f10f3e224c8088245001e0d5c021845508be1174062401d800a368400e8da48047006400480070006004c0118d9f06824d1c081800107d2378c25e8de08053001c0018db9003216ec0028db31b6e00761a0920a8033001c00180090026005c00c804510a2373c004885100be0e241b384770aee367c6e484e924621fc43fb88930f3e20b41229271001e404401d80430a56149422f92de803334cc0018031000e36e4004801301f60072001cd33002e001c00c8dc9005e367c01580291b1a050c001402f801245dc1e38dc680570024043821d004500a61468008803351ac6994017800e008469980171b9200646e5852924621fc444987d906a600a4764821e805348c43f888930a523b24004801301f5006600380211a66009c00bcdcb28d600248bb83c71b920f4436a83e30fe200ac6e3400d8012084c045800b800a19340044007801a001c0058019001200bc014804507b620ec20f886101be13c400b8fa8805300cc003800b001202f401e83db10a20e241bf8555005237ca019c00d1b6100be0068027801200960098d9e8033009c00484eb000a0064011803d07b60e241bf8555005e036a00cc00909d600140008e4b007a0f6c428838906fe393c2aa92750fee20b4012400b801a008400380190066002c6e54033800e003401080191b6e4d2c6f740198066002400980191b5100ce00480131b49) (ReplayFast.packedGroup 1 0xc8005000e059c037800d0012002c0498065000a00040b3806f001a000c0088db500a6007c18f86371bd5001e0108005000e00141e982f30061)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31057 : (runProg 6 (evenMask 217) (s31057,get4 s31057 0) p31057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2129 := (m.upC 41 0 [43, 45, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2246 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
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
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [4] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 49] [4] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 49] [4] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 49] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [4] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [4] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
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
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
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
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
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
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 50, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6127 := (m.poolC false [6, 29] [58] 0 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h7 h8 h21 h30 h36 h38 h44 h56 h71 h74 h82 h85 h94 h104 h108
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u10 := (R u74 Z459 74)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6125 u7 7) u30 30) u71 71) u94 94)
  have u89 := (R (R (R (R Z6126 u7 7) u30 30) u71 71) u94 94)
  have u59 := (R (R (R (R Z6127 u7 7) u30 30) u71 71) u94 94)
  have u123 := (R (R (R (R Z6128 u7 7) u30 30) u71 71) u94 94)
  have u40 := (R (R (R (R (R Z7120 u7 7) u30 30) u71 71) u94 94) u104 104)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s31057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3743,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1011 u18 18),Z4688,(R Z1011 u18 18),(R Z1011 u18 18)⟩,⟨(R u121 Z2109 121),Z5304,(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2804,(R (R Z7168 u7 7) u71 71),Z2804,Z2804⟩⟩,⟨⟨(R Z296 u66 66),(R Z4000 u8 8),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1241,(R Z4823 u8 8),Z1241,Z1241⟩,⟨Z2345,Z5644,Z2345,Z2345⟩,⟨(R u121 Z2980 121),Z7765,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z634,Z4222,Z634,Z634⟩,⟨(R u27 Z1571 27),(R Z4948 u56 56),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2477,(R (R Z6738 u7 7) u71 71),Z2477,Z2477⟩,Z3247⟩,⟨⟨Z805,Z4530,Z805,Z805⟩,⟨Z1815,Z5120,Z1815,Z1815⟩,⟨(R (R Z2670 u36 36) u56 56),Z7027,(R (R Z2670 u36 36) u56 56),(R (R Z2670 u36 36) u56 56)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3810,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1040,Z4732,Z1040,Z1040⟩,⟨(R u44 Z2172 44),(R Z5381 u36 36),(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨Z2854,Z7428,Z2854,Z2854⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4034 u8 8) u56 56),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u82 Z1348 82),(R (R Z4860 u8 8) u36 36),(R u82 Z1348 82),(R u82 Z1348 82)⟩,⟨Z2378,(R Z5734 u56 56),Z2378,Z2378⟩,(R u57 Z3106 57)⟩,⟨⟨Z680,Z4280,Z680,Z680⟩,⟨(R Z1628 u30 30),(R Z5014 u36 36),(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2541,(R (R Z6836 u30 30) u94 94),Z2541,Z2541⟩,Z3276⟩,⟨⟨Z821,(R Z4564 u36 36),Z821,Z821⟩,⟨(R u101 Z1889 101),Z5159,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2687,(R (R Z7072 u7 7) u71 71),Z2687,Z2687⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1149 21),(R Z4762 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u44 Z2233 44),Z5462,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R Z2908 u104 104),Z7482,(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4092,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u27 Z1399 27),(R Z4883 u8 8),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2415,(R (R Z5775 u36 36) u56 56),Z2415,Z2415⟩,Z3155⟩,⟨⟨Z727,Z4360,Z727,Z727⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5065,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u82 Z2577 82),(R (R Z6899 u7 7) u71 71),(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3301⟩,⟨⟨(R u82 Z913 82),Z4612,(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u101 Z1937 101),Z5182,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z7117 u7 7) u71 71),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3579⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3890,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1212,(R Z4794 u8 8),Z1212,Z1212⟩,⟨(R u37 Z2291 37),Z5525,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u57 Z2948 57),(R (R Z7695 u30 30) u94 94),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u44 Z574 44),Z4154,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1446,Z4910,Z1446,Z1446⟩,⟨Z2438,Z5852,Z2438,Z2438⟩,Z3198⟩,⟨⟨(R Z774 u71 71),(R Z4456 u56 56),(R Z774 u71 71),(R Z774 u71 71)⟩,⟨(R Z1761 u66 66),Z5090,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨Z2621,(R (R Z6982 u30 30) u94 94),Z2621,Z2621⟩,Z3319⟩,⟨⟨(R u27 Z954 27),Z4656,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R Z2009 u71 71) u104 104),Z5240,(R (R Z2009 u71 71) u104 104),(R (R Z2009 u71 71) u104 104)⟩,⟨Z2783,(R (R Z7139 u7 7) u71 71),Z2783,Z2783⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3756,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 Z1016 82),Z4704,(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R u44 Z2119 44),(R Z5330 u36 36),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R Z2827 u56 56),(R (R Z7172 u7 7) u71 71),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z393,(R Z4008 u8 8),Z393,Z393⟩,⟨Z1245,(R (R Z4839 u8 8) u36 36),Z1245,Z1245⟩,⟨(R Z2353 u38 38),Z5677,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3052,Z7835,Z3052,Z3052⟩⟩,⟨⟨Z648,(R Z4240 u56 56),Z648,Z648⟩,⟨(R u91 Z1585 91),Z4983,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z6744 u7 7) u71 71),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,(R Z3258 u123 123)⟩,⟨⟨Z809,(R Z4539 u56 56),Z809,Z809⟩,⟨Z1854,Z5129,Z1854,Z1854⟩,⟨Z2675,(R (R Z7053 u7 7) u71 71),Z2675,Z2675⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3820,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z4744 u8 8),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z2211,Z5401,Z2211,Z2211⟩,⟨Z2858,Z7432,Z2858,Z2858⟩⟩,⟨⟨(R u74 Z489 74),(R Z4040 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u91 Z1379 91),(R (R (R Z4864 u8 8) u36 36) u56 56),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2382,(R Z5747 u56 56),Z2382,Z2382⟩,(R u57 Z3117 57)⟩,⟨⟨(R u74 Z698 74),(R Z4300 u56 56),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1641,Z5022,Z1641,Z1641⟩,⟨Z2553,Z6873,Z2553,Z2553⟩,(R Z3285 u56 56)⟩,⟨⟨Z825,(R (R Z4574 u36 36) u56 56),Z825,Z825⟩,⟨(R u101 Z1893 101),Z5164,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2691,(R (R Z7078 u7 7) u71 71),Z2691,Z2691⟩,Z3550⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3866,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1181,(R Z4766 u8 8),Z1181,Z1181⟩,⟨(R u44 Z2242 44),Z5487,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u57 Z2916 57),(R (R Z7640 u30 30) u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u27 Z531 27),Z4100,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1403 27),(R Z4887 u8 8),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2421,(R Z5786 u36 36),Z2421,Z2421⟩,Z3172⟩,⟨⟨Z747,(R Z4384 u36 36),Z747,Z747⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5070,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u82 Z2583 82),Z6926,(R u82 Z2583 82),(R u82 Z2583 82)⟩,Z3305⟩,⟨⟨(R u82 Z920 82),Z4624,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1941 101),(R Z5187 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u101 Z2734 101),(R (R (R (R Z7123 u7 7) u30 30) u71 71) u94 94),(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3595⟩⟩,⟨⟨⟨(R Z193 u66 66),(R Z3978 u8 8),(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4798 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u101 Z2311 101),(R Z5550 u36 36),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u57 Z2952 57),(R (R Z7703 u30 30) u94 94),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u74 Z592 74),Z4162,(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R (R (R Z1494 u85 85) u89 89) u94 94),Z4918,(R (R (R Z1494 u85 85) u89 89) u94 94),(R (R (R Z1494 u85 85) u89 89) u94 94)⟩,⟨(R u40 Z2444 40),(R Z5863 u56 56),(R u40 Z2444 40),(R u40 Z2444 40)⟩,(R Z3208 u94 94)⟩,⟨⟨Z778,(R Z4476 u36 36),Z778,Z778⟩,⟨(R Z1786 u36 36),Z5096,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2632,(R (R Z6988 u30 30) u94 94),Z2632,Z2632⟩,Z3339⟩,⟨⟨(R u91 Z971 91),Z4662,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),Z5251,(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56),(R (R u40 (R (R Z2035 u8 8) u38 38) 40) u56 56)⟩,⟨Z2791,(R (R Z7143 u7 7) u71 71),Z2791,Z2791⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3780,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z1026 82),(R Z4716 u56 56),(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R u74 Z2150 74),Z5354,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨Z2833,Z7337,Z2833,Z2833⟩⟩,⟨⟨(R (R Z402 u71 71) u104 104),(R Z4016 u8 8),(R (R Z402 u71 71) u104 104),(R (R Z402 u71 71) u104 104)⟩,⟨Z1250,(R Z4846 u8 8),Z1250,Z1250⟩,⟨Z2366,Z5690,Z2366,Z2366⟩,⟨Z3089,Z7840,Z3089,Z3089⟩⟩,⟨⟨Z665,Z4250,Z665,Z665⟩,⟨(R u91 Z1592 91),Z4994,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2493 57),(R (R Z6768 u30 30) u94 94),(R u57 Z2493 57),(R u57 Z2493 57)⟩,(R Z3263 u123 123)⟩,⟨⟨Z813,Z4546,Z813,Z813⟩,⟨(R Z1867 u104 104),Z5141,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨Z2679,(R (R Z7062 u7 7) u71 71),Z2679,Z2679⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3833,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u21 Z1105 21),(R Z4754 u8 8),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R (R Z2220 u108 108) u123 123),(R Z5408 u56 56),(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨Z2890,(R (R Z7439 u30 30) u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z497 74),(R Z4048 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u91 Z1388 91),(R Z4869 u8 8),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2392,(R (R Z5757 u36 36) u56 56),Z2392,Z2392⟩,(R u121 Z3136 121)⟩,⟨⟨Z706,Z4316,Z706,Z706⟩,⟨Z1651,Z5036,Z1651,Z1651⟩,⟨(R Z2564 u18 18),(R (R Z6889 u7 7) u71 71),(R Z2564 u18 18),(R Z2564 u18 18)⟩,Z3293⟩,⟨⟨Z829,(R Z4582 u36 36),Z829,Z829⟩,⟨(R u101 Z1897 101),Z5172,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2696,(R (R (R (R Z7107 u7 7) u30 30) u71 71) u94 94),Z2696,Z2696⟩,Z3568⟩⟩,⟨⟨⟨Z172,Z3875,Z172,Z172⟩,⟨(R (R Z1197 u71 71) u85 85),(R Z4777 u8 8),(R (R Z1197 u71 71) u85 85),(R (R Z1197 u71 71) u85 85)⟩,⟨(R u44 (R Z2249 u36 36) 44),Z5493,(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,⟨(R u121 Z2932 121),Z7657,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4108 u56 56),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1423 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2429,Z5799,Z2429,Z2429⟩,(R Z3181 u30 30)⟩,⟨⟨Z754,(R Z4408 u56 56),Z754,Z754⟩,⟨Z1712,(R Z5078 u36 36),Z1712,Z1712⟩,⟨(R u82 Z2587 82),Z6936,(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3309⟩,⟨⟨(R u82 (R Z930 u66 66) 82),Z4640,(R u82 (R Z930 u66 66) 82),(R u82 (R Z930 u66 66) 82)⟩,⟨(R u40 (R u37 Z1960 37) 40),Z5191,(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,⟨Z2753,(R (R (R (R Z7127 u7 7) u30 30) u71 71) u94 94),Z2753,Z2753⟩,Z3616⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),(R Z3986 u8 8),(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1232,(R (R Z4809 u8 8) u56 56),Z1232,Z1232⟩,⟨(R u101 Z2320 101),Z5570,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u57 Z2956 57),(R (R Z7727 u30 30) u94 94),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4176 u56 56),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1553,Z4930,Z1553,Z1553⟩,⟨(R u40 Z2450 40),(R Z5871 u56 56),(R u40 Z2450 40),(R u40 Z2450 40)⟩,Z3219⟩,⟨⟨Z784,Z4504,Z784,Z784⟩,⟨Z1797,Z5101,Z1797,Z1797⟩,⟨(R Z2644 u123 123),Z6997,(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3359⟩,⟨⟨(R u91 Z980 91),Z4668,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u57 Z2070 57),Z5282,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2795,(R (R Z7160 u7 7) u71 71),Z2795,Z2795⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3789,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1030 82),Z4724,(R u82 Z1030 82),(R u82 Z1030 82)⟩,⟨(R u74 Z2162 74),(R Z5373 u36 36),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨Z2840,(R (R Z7349 u30 30) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R (R Z429 u10 10) u25 25),(R Z4024 u8 8),(R (R Z429 u10 10) u25 25),(R (R Z429 u10 10) u25 25)⟩,⟨(R (R (R (R Z1328 u10 10) u18 18) u25 25) u30 30),(R Z4856 u8 8),(R (R (R (R Z1328 u10 10) u18 18) u25 25) u30 30),(R (R (R (R Z1328 u10 10) u18 18) u25 25) u30 30)⟩,⟨Z2371,Z5705,Z2371,Z2371⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z670,Z4258,Z670,Z670⟩,⟨Z1603,Z4999,Z1603,Z1603⟩,⟨(R u121 Z2523 121),(R (R Z6830 u30 30) u94 94),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3268⟩,⟨⟨Z817,(R Z4554 u36 36),Z817,Z817⟩,⟨(R u37 Z1879 37),(R Z5151 u36 36),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2683,(R (R Z7066 u7 7) u71 71),Z2683,Z2683⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3841,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1137,(R (R Z4758 u8 8) u36 36),Z1137,Z1137⟩,⟨(R u44 Z2226 44),Z5417,(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z2898,Z7474,Z2898,Z2898⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4080,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u27 Z1395 27),(R Z4876 u8 8),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2409,(R Z5765 u36 36),Z2409,Z2409⟩,(R u121 Z3143 121)⟩,⟨⟨(R u74 Z715 74),Z4336,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1655 u94 94),Z5044,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2570,(R (R Z6895 u7 7) u71 71),Z2570,Z2570⟩,Z3297⟩,⟨⟨(R u82 (R u65 Z859 65) 82),Z4594,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R u101 Z1902 101),Z5176,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u37 Z2703 37),(R (R Z7113 u7 7) u71 71),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3574⟩⟩,⟨⟨⟨Z184,Z3882,Z184,Z184⟩,⟨Z1201,(R Z4785 u8 8),Z1201,Z1201⟩,⟨(R u37 Z2284 37),Z5506,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u121 Z2942 121),Z7685,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4126,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1427 91),(R Z4901 u8 8),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2433,(R Z5848 u56 56),Z2433,Z2433⟩,Z3187⟩,⟨⟨Z766,Z4428,Z766,Z766⟩,⟨Z1749,Z5083,Z1749,Z1749⟩,⟨Z2606,Z6972,Z2606,Z2606⟩,Z3313⟩,⟨⟨(R u82 (R Z935 u66 66) 82),Z4650,(R u82 (R Z935 u66 66) 82),(R u82 (R Z935 u66 66) 82)⟩,⟨(R u37 Z1972 37),Z5214,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7133 u7 7) u71 71),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3633⟩⟩,⟨⟨⟨Z287,(R Z3994 u8 8),Z287,Z287⟩,⟨Z1236,(R Z4819 u8 8),Z1236,Z1236⟩,⟨Z2335,Z5579,Z2335,Z2335⟩,⟨(R u121 Z2976 121),Z7755,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z618,Z4184,Z618,Z618⟩,⟨(R u27 Z1560 27),Z4939,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u40 Z2455 40),(R (R Z6732 u7 7) u71 71),(R u40 Z2455 40),(R u40 Z2455 40)⟩,Z3239⟩,⟨⟨Z796,Z4520,Z796,Z796⟩,⟨Z1811,Z5109,Z1811,Z1811⟩,⟨Z2649,Z7006,Z2649,Z2649⟩,Z3378⟩,⟨⟨Z999,(R Z4680 u56 56),Z999,Z999⟩,⟨(R u121 Z2096 121),(R Z5294 u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2800,(R (R Z7164 u7 7) u71 71),Z2800,Z2800⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3745,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1012 u18 18),Z4690,(R Z1012 u18 18),(R Z1012 u18 18)⟩,⟨Z2112,Z5305,Z2112,Z2112⟩,⟨Z2805,(R (R Z7169 u7 7) u71 71),Z2805,Z2805⟩⟩,⟨⟨(R Z298 u66 66),(R Z4002 u8 8),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1242,(R (R Z4828 u8 8) u36 36),Z1242,Z1242⟩,⟨Z2348,(R Z5665 u36 36),Z2348,Z2348⟩,⟨(R u121 Z2981 121),Z7768,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z640 u5 5),Z4226,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u27 Z1572 27),Z4949,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6739 u7 7) u71 71),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3251⟩,⟨⟨Z806,Z4532,Z806,Z806⟩,⟨Z1817,Z5122,Z1817,Z1817⟩,⟨(R (R Z2672 u36 36) u56 56),Z7029,(R (R Z2672 u36 36) u56 56),(R (R Z2672 u36 36) u56 56)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3811,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 Z1044 21),(R Z4733 u8 8),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u44 Z2175 44),Z5398,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨Z2855,Z7429,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4035 u8 8) u56 56),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u82 (R u74 Z1353 74) 82),(R (R Z4861 u8 8) u36 36),(R u82 (R u74 Z1353 74) 82),(R u82 (R u74 Z1353 74) 82)⟩,⟨Z2379,Z5735,Z2379,Z2379⟩,(R u57 Z3110 57)⟩,⟨⟨Z686,Z4288,Z686,Z686⟩,⟨(R Z1629 u30 30),(R (R Z5017 u36 36) u56 56),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2542,Z6842,Z2542,Z2542⟩,Z3277⟩,⟨⟨Z822,(R Z4566 u36 36),Z822,Z822⟩,⟨(R u101 Z1890 101),(R Z5161 u56 56),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2688,(R (R Z7073 u7 7) u71 71),Z2688,Z2688⟩,Z3540⟩⟩,⟨⟨⟨(R Z139 u71 71),Z3861,(R Z139 u71 71),(R Z139 u71 71)⟩,⟨(R u21 Z1150 21),(R Z4763 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u44 Z2235 44),Z5463,(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R Z2909 u104 104),Z7486,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z512,Z4094,Z512,Z512⟩,⟨(R u27 Z1400 27),(R Z4884 u8 8),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2417,(R (R Z5779 u36 36) u56 56),Z2417,Z2417⟩,Z3158⟩,⟨⟨Z728,Z4366,Z728,Z728⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5066,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2579,(R (R Z6900 u7 7) u71 71),Z2579,Z2579⟩,Z3302⟩,⟨⟨(R u82 Z914 82),Z4614,(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R u101 Z1938 101),(R Z5183 u56 56),(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R (R (R Z7118 u7 7) u30 30) u71 71) u94 94),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3589⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3891,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R Z4795 u8 8) u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u101 Z2304 101),Z5529,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u57 Z2949 57),(R (R Z7699 u30 30) u94 94),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z582,Z4156,Z582,Z582⟩,⟨Z1447,(R Z4911 u36 36),Z1447,Z1447⟩,⟨(R u44 (R u40 Z2440 40) 44),(R Z5853 u56 56),(R u44 (R u40 Z2440 40) 44),(R u44 (R u40 Z2440 40) 44)⟩,Z3201⟩,⟨⟨(R Z775 u71 71),Z4460,(R Z775 u71 71),(R Z775 u71 71)⟩,⟨(R Z1762 u66 66),(R Z5092 u36 36),(R Z1762 u66 66),(R Z1762 u66 66)⟩,⟨Z2623,(R (R Z6983 u30 30) u94 94),Z2623,Z2623⟩,Z3322⟩,⟨⟨(R u91 Z964 91),(R Z4658 u56 56),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),Z5241,(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56),(R (R u40 (R (R Z2032 u36 36) u38 38) 40) u56 56)⟩,⟨Z2784,(R (R Z7140 u7 7) u71 71),Z2784,Z2784⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3763,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u82 Z1018 82),(R Z4710 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R u44 Z2128 44),Z5333,(R u44 Z2128 44),(R u44 Z2128 44)⟩,⟨(R Z2829 u56 56),Z7295,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z396,(R (R Z4010 u8 8) u36 36),Z396,Z396⟩,⟨Z1246,(R Z4840 u8 8),Z1246,Z1246⟩,⟨(R Z2355 u38 38),Z5687,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u44 Z3064 44),Z7836,(R u44 Z3064 44),(R u44 Z3064 44)⟩⟩,⟨⟨Z654,Z4242,Z654,Z654⟩,⟨(R u91 Z1586 91),Z4985,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z6745 u7 7) u71 71),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,(R Z3259 u123 123)⟩,⟨⟨Z810,(R Z4540 u56 56),Z810,Z810⟩,⟨Z1860,Z5131,Z1860,Z1860⟩,⟨Z2676,(R (R Z7056 u7 7) u71 71),Z2676,Z2676⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1095,(R (R Z4747 u8 8) u56 56),Z1095,Z1095⟩,⟨Z2214,Z5402,Z2214,Z2214⟩,⟨Z2886,(R (R Z7434 u30 30) u94 94),Z2886,Z2886⟩⟩,⟨⟨(R u74 Z491 74),(R Z4042 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u91 Z1380 91),(R (R Z4865 u8 8) u36 36),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2385,(R Z5748 u56 56),Z2385,Z2385⟩,(R u57 Z3118 57)⟩,⟨⟨Z699,Z4304,Z699,Z699⟩,⟨Z1642,Z5026,Z1642,Z1642⟩,⟨Z2558,Z6877,Z2558,Z2558⟩,(R Z3286 u56 56)⟩,⟨⟨Z826,(R (R Z4576 u36 36) u56 56),Z826,Z826⟩,⟨(R u101 Z1894 101),Z5165,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2692,(R (R Z7079 u7 7) u71 71),Z2692,Z2692⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3868,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1183,(R Z4767 u8 8),Z1183,Z1183⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z5490 u56 56),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨(R u57 Z2923 57),Z7643,(R u57 Z2923 57),(R u57 Z2923 57)⟩⟩,⟨⟨(R u91 Z541 91),Z4102,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1404 27),(R Z4888 u8 8),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2424,(R Z5787 u36 36),Z2424,Z2424⟩,Z3175⟩,⟨⟨(R Z749 u7 7),Z4396,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5072,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2584,Z6928,Z2584,Z2584⟩,Z3306⟩,⟨⟨(R u82 Z922 82),Z4626,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1957 u104 104),(R Z5188 u56 56),(R Z1957 u104 104),(R Z1957 u104 104)⟩,⟨(R u101 Z2738 101),(R (R (R (R Z7124 u7 7) u30 30) u71 71) u94 94),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3613⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z3980 u8 8),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1228,(R Z4799 u8 8),Z1228,Z1228⟩,⟨(R u101 Z2313 101),Z5567,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u57 Z2953 57),(R (R Z7719 u30 30) u94 94),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u74 Z593 74),Z4164,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R (R (R Z1495 u85 85) u89 89) u94 94),Z4921,(R (R (R Z1495 u85 85) u89 89) u94 94),(R (R (R Z1495 u85 85) u89 89) u94 94)⟩,⟨(R u44 (R u40 Z2446 40) 44),Z5866,(R u44 (R u40 Z2446 40) 44),(R u44 (R u40 Z2446 40) 44)⟩,(R Z3209 u94 94)⟩,⟨⟨Z780,Z4488,Z780,Z780⟩,⟨(R Z1787 u36 36),(R Z5098 u56 56),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2639,(R (R Z6989 u30 30) u94 94),Z2639,Z2639⟩,Z3341⟩,⟨⟨(R u91 Z973 91),Z4663,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),Z5252,(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56),(R (R u40 (R (R Z2036 u8 8) u36 36) 40) u56 56)⟩,⟨Z2792,(R (R Z7144 u7 7) u71 71),Z2792,Z2792⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3783,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z1027 82),(R Z4718 u56 56),(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R u74 Z2152 74),Z5356,(R u74 Z2152 74),(R u74 Z2152 74)⟩,⟨Z2834,(R (R Z7343 u30 30) u94 94),Z2834,Z2834⟩⟩,⟨⟨(R (R Z403 u71 71) u104 104),(R Z4018 u8 8),(R (R Z403 u71 71) u104 104),(R (R Z403 u71 71) u104 104)⟩,⟨Z1251,(R (R Z4849 u8 8) u36 36),Z1251,Z1251⟩,⟨Z2367,Z5691,Z2367,Z2367⟩,⟨Z3093,Z7845,Z3093,Z3093⟩⟩,⟨⟨Z666,Z4252,Z666,Z666⟩,⟨(R u91 Z1596 91),Z4995,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2499 57),(R (R Z6782 u30 30) u94 94),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3264⟩,⟨⟨Z814,Z4548,Z814,Z814⟩,⟨(R Z1868 u108 108),(R Z5148 u36 36),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2680,(R (R Z7063 u7 7) u71 71),Z2680,Z2680⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3835,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1111,(R Z4755 u8 8),Z1111,Z1111⟩,⟨(R (R Z2221 u108 108) u123 123),Z5409,(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨Z2892,(R (R Z7440 u30 30) u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z498 74),Z4050,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u91 Z1390 91),(R (R Z4872 u8 8) u56 56),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,(R Z5758 u36 36),Z2401,Z2401⟩,(R u121 Z3137 121)⟩,⟨⟨(R u74 Z708 74),Z4326,(R u74 Z708 74),(R u74 Z708 74)⟩,⟨Z1652,Z5037,Z1652,Z1652⟩,⟨(R Z2565 u18 18),(R (R (R (R Z6890 u7 7) u30 30) u71 71) u94 94),(R Z2565 u18 18),(R Z2565 u18 18)⟩,Z3294⟩,⟨⟨Z830,(R Z4584 u36 36),Z830,Z830⟩,⟨(R u101 Z1898 101),Z5173,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2698,(R (R Z7108 u7 7) u71 71),Z2698,Z2698⟩,Z3569⟩⟩,⟨⟨⟨Z174,Z3879,Z174,Z174⟩,⟨(R (R Z1198 u71 71) u85 85),(R (R Z4780 u8 8) u56 56),(R (R Z1198 u71 71) u85 85),(R (R Z1198 u71 71) u85 85)⟩,⟨Z2276,(R Z5503 u56 56),Z2276,Z2276⟩,⟨(R u121 Z2933 121),Z7673,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z550 91),Z4112,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1424 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2430,Z5820,Z2430,Z2430⟩,(R Z3183 u30 30)⟩,⟨⟨Z757,Z4412,Z757,Z757⟩,⟨(R (R Z1733 u36 36) u38 38),Z5079,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨Z2588,Z6940,Z2588,Z2588⟩,Z3310⟩,⟨⟨(R u82 (R Z932 u66 66) 82),Z4644,(R u82 (R Z932 u66 66) 82),(R u82 (R Z932 u66 66) 82)⟩,⟨(R u40 (R u37 Z1961 37) 40),Z5199,(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,⟨Z2758,(R (R Z7128 u7 7) u71 71),Z2758,Z2758⟩,Z3619⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z3988 u8 8),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1233,(R Z4810 u8 8),Z1233,Z1233⟩,⟨(R u101 Z2322 101),Z5571,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u121 Z2973 121),Z7737,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z605 74),Z4178,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u27 Z1554 27),Z4931,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2451,(R (R Z6713 u7 7) u71 71),Z2451,Z2451⟩,(R Z3233 u59 59)⟩,⟨⟨Z787,Z4510,Z787,Z787⟩,⟨Z1799,(R Z5105 u36 36),Z1799,Z1799⟩,⟨(R Z2645 u123 123),Z7000,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3372⟩,⟨⟨(R u91 Z982 91),Z4670,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u57 Z2076 57),Z5285,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2796,(R (R Z7161 u7 7) u71 71),Z2796,Z2796⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3792,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1031 82),Z4726,(R u82 Z1031 82),(R u82 Z1031 82)⟩,⟨(R u74 Z2163 74),(R Z5375 u36 36),(R u74 Z2163 74),(R u74 Z2163 74)⟩,⟨Z2841,(R (R Z7350 u30 30) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4026 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R (R Z1330 u10 10) u25 25) u30 30),(R Z4857 u8 8),(R (R (R Z1330 u10 10) u25 25) u30 30),(R (R (R Z1330 u10 10) u25 25) u30 30)⟩,⟨Z2374,(R (R Z5713 u36 36) u56 56),Z2374,Z2374⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z671,Z4270,Z671,Z671⟩,⟨Z1606,Z5000,Z1606,Z1606⟩,⟨(R u121 Z2525 121),(R (R Z6833 u30 30) u94 94),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3270⟩,⟨⟨Z818,(R Z4556 u36 36),Z818,Z818⟩,⟨(R u37 Z1880 37),(R Z5152 u36 36),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2684,(R (R Z7067 u7 7) u71 71),Z2684,Z2684⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u82 Z1140 82),(R Z4759 u8 8),(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨(R u44 Z2227 44),(R Z5427 u56 56),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨Z2900,Z7476,Z2900,Z2900⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R Z4082 u36 36),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u27 Z1396 27),(R (R Z4879 u8 8) u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2412,(R (R Z5770 u36 36) u56 56),Z2412,Z2412⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z721 u94 94),Z4340,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1656 u94 94),Z5045,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u82 Z2571 82),(R (R Z6896 u7 7) u71 71),(R u82 Z2571 82),(R u82 Z2571 82)⟩,Z3298⟩,⟨⟨(R u82 (R u65 Z866 65) 82),Z4596,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u101 Z1903 101),Z5177,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7114 u7 7) u71 71),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3575⟩⟩,⟨⟨⟨Z185,Z3883,Z185,Z185⟩,⟨Z1202,(R (R Z4789 u8 8) u36 36),Z1202,Z1202⟩,⟨(R u37 Z2285 37),Z5507,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R Z7688 u30 30) u94 94),(R (R u121 (R Z2945 u89 89) 121) u123 123),(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩⟩,⟨⟨(R u91 Z558 91),Z4148,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1428 91),(R Z4902 u8 8),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2434,(R Z5849 u56 56),Z2434,Z2434⟩,Z3192⟩,⟨⟨(R Z771 u71 71),(R Z4432 u36 36),(R Z771 u71 71),(R Z771 u71 71)⟩,⟨Z1750,(R Z5084 u56 56),Z1750,Z1750⟩,⟨(R Z2615 u59 59),Z6973,(R Z2615 u59 59),(R Z2615 u59 59)⟩,Z3314⟩,⟨⟨Z936,Z4651,Z936,Z936⟩,⟨(R u101 Z1995 101),Z5215,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R Z7134 u7 7) u71 71),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3635⟩⟩,⟨⟨⟨Z289,(R Z3995 u8 8),Z289,Z289⟩,⟨Z1237,(R Z4820 u8 8),Z1237,Z1237⟩,⟨Z2339,(R Z5581 u56 56),Z2339,Z2339⟩,⟨(R u121 Z2977 121),Z7757,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z621,Z4210,Z621,Z621⟩,⟨(R u27 Z1564 27),Z4940,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2464,(R (R Z6733 u7 7) u71 71),Z2464,Z2464⟩,Z3240⟩,⟨⟨(R Z799 u8 8),Z4524,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1812,(R Z5111 u56 56),Z1812,Z1812⟩,⟨Z2651,Z7008,Z2651,Z2651⟩,Z3380⟩,⟨⟨Z1008,Z4682,Z1008,Z1008⟩,⟨(R u121 Z2100 121),Z5295,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨Z2801,(R (R Z7165 u7 7) u71 71),Z2801,Z2801⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3749,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1013 u18 18),(R Z4696 u56 56),(R Z1013 u18 18),(R Z1013 u18 18)⟩,⟨Z2117,Z5310,Z2117,Z2117⟩,⟨Z2806,(R (R Z7170 u7 7) u71 71),Z2806,Z2806⟩⟩,⟨⟨Z390,(R Z4004 u8 8),Z390,Z390⟩,⟨Z1243,(R Z4831 u8 8),Z1243,Z1243⟩,⟨(R Z2350 u38 38),(R (R Z5668 u36 36) u56 56),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨(R u121 Z2982 121),Z7789,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z645,Z4228,Z645,Z645⟩,⟨(R u91 Z1580 91),Z4967,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z6742 u7 7) u71 71),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3252⟩,⟨⟨Z807,Z4536,Z807,Z807⟩,⟨Z1847,Z5124,Z1847,Z1847⟩,⟨(R (R Z2673 u36 36) u56 56),Z7033,(R (R Z2673 u36 36) u56 56),(R (R Z2673 u36 36) u56 56)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3813,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z4737 u8 8),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u44 Z2179 44),(R Z5399 u56 56),(R u44 Z2179 44),(R u44 Z2179 44)⟩,⟨Z2856,Z7430,Z2856,Z2856⟩⟩,⟨⟨(R u74 Z486 74),(R (R Z4036 u8 8) u56 56),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u27 Z1364 27),(R (R Z4862 u8 8) u36 36),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2380,Z5736,Z2380,Z2380⟩,(R u57 Z3111 57)⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4290,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨Z1631,(R Z5018 u36 36),Z1631,Z1631⟩,⟨Z2547,Z6869,Z2547,Z2547⟩,Z3280⟩,⟨⟨Z823,(R Z4568 u36 36),Z823,Z823⟩,⟨(R u101 Z1891 101),Z5162,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2689,(R (R Z7076 u7 7) u71 71),Z2689,Z2689⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3862,Z141,Z141⟩,⟨(R u21 Z1152 21),(R (R Z4764 u8 8) u56 56),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u44 Z2236 44),(R (R Z5469 u36 36) u56 56),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R Z2910 u104 104),(R (R Z7634 u30 30) u94 94),(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨(R u27 Z518 27),Z4096,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1401 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2418,(R (R Z5783 u36 36) u56 56),Z2418,Z2418⟩,Z3160⟩,⟨⟨Z731,Z4378,Z731,Z731⟩,⟨(R u37 (R u1 Z1677 1) 37),Z5067,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u82 Z2580 82),Z6920,(R u82 Z2580 82),(R u82 Z2580 82)⟩,Z3303⟩,⟨⟨(R u82 Z916 82),Z4616,(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u101 Z1939 101),Z5184,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2729 101),(R (R (R (R Z7119 u7 7) u30 30) u71 71) u94 94),(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3591⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z3974 u8 8),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4796 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u101 Z2307 101),Z5535,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u57 Z2950 57),(R (R Z7700 u30 30) u94 94),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u44 Z583 44),Z4158,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R (R Z1470 u25 25) u30 30),Z4913,(R (R Z1470 u25 25) u30 30),(R (R Z1470 u25 25) u30 30)⟩,⟨(R u44 Z2441 44),Z5854,(R u44 Z2441 44),(R u44 Z2441 44)⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z776 u71 71),Z4464,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1763 u66 66),Z5093,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨Z2626,(R (R Z6986 u30 30) u94 94),Z2626,Z2626⟩,Z3326⟩,⟨⟨(R u91 Z967 91),(R Z4659 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),Z5244,(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40),(R u40 (R (R (R Z2033 u8 8) u36 36) u38 38) 40)⟩,⟨Z2788,(R (R Z7141 u7 7) u71 71),Z2788,Z2788⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3775,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1019 82),(R Z4712 u56 56),(R u82 Z1019 82),(R u82 Z1019 82)⟩,⟨(R u44 Z2129 44),Z5337,(R u44 Z2129 44),(R u44 Z2129 44)⟩,⟨(R Z2830 u56 56),(R (R Z7296 u30 30) u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z400 u71 71),(R (R Z4012 u8 8) u36 36),(R Z400 u71 71),(R Z400 u71 71)⟩,⟨Z1247,(R Z4842 u8 8),Z1247,Z1247⟩,⟨Z2356,Z5688,Z2356,Z2356⟩,⟨(R u44 Z3069 44),Z7838,(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨Z656,Z4244,Z656,Z656⟩,⟨(R u91 Z1590 91),Z4986,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2488,(R (R Z6746 u7 7) u71 71),Z2488,Z2488⟩,(R Z3260 u123 123)⟩,⟨⟨Z811,Z4542,Z811,Z811⟩,⟨(R (R Z1865 u104 104) u108 108),Z5132,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2677,(R (R (R (R Z7057 u7 7) u30 30) u71 71) u94 94),Z2677,Z2677⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u21 Z1098 21),(R Z4752 u8 8),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R Z2217 u108 108) u123 123),(R Z5404 u56 56),(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨Z2887,(R (R Z7435 u30 30) u94 94),Z2887,Z2887⟩⟩,⟨⟨(R u74 Z492 74),(R Z4044 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u91 Z1381 91),(R (R Z4866 u8 8) u36 36),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R Z5749 u56 56),Z2388,Z2388⟩,(R u57 Z3124 57)⟩,⟨⟨(R u74 Z702 74),Z4308,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1649,Z5029,Z1649,Z1649⟩,⟨Z2562,(R (R Z6885 u7 7) u71 71),Z2562,Z2562⟩,Z3291⟩,⟨⟨Z827,(R Z4578 u36 36),Z827,Z827⟩,⟨(R u101 Z1895 101),Z5166,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2693,(R (R Z7080 u7 7) u71 71),Z2693,Z2693⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3873,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨(R (R Z1195 u71 71) u85 85),(R Z4775 u8 8),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,⟨(R u44 (R Z2245 u36 36) 44),Z5491,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨(R (R u57 (R Z2929 u25 25) 57) u59 59),Z7646,(R (R u57 (R Z2929 u25 25) 57) u59 59),(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩⟩,⟨⟨(R u91 Z544 91),Z4104,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1421 91),(R (R Z4890 u8 8) u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2425,Z5789,Z2425,Z2425⟩,Z3179⟩,⟨⟨Z751,Z4398,Z751,Z751⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5073,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u82 Z2585 82),Z6934,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3307⟩,⟨⟨(R u82 Z924 82),Z4628,(R u82 Z924 82),(R u82 Z924 82)⟩,⟨Z1958,(R Z5189 u56 56),Z1958,Z1958⟩,⟨(R u101 Z2740 101),(R (R (R (R Z7125 u7 7) u30 30) u71 71) u94 94),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3614⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),(R Z3982 u8 8),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1229,(R (R Z4803 u8 8) u36 36),Z1229,Z1229⟩,⟨(R u101 Z2316 101),(R Z5568 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u57 Z2954 57),(R (R Z7720 u30 30) u94 94),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z596,Z4170,Z596,Z596⟩,⟨(R (R Z1496 u89 89) u94 94),Z4924,(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,⟨(R u44 Z2448 44),(R Z5869 u56 56),(R u44 Z2448 44),(R u44 Z2448 44)⟩,(R Z3210 u94 94)⟩,⟨⟨Z781,Z4490,Z781,Z781⟩,⟨(R Z1788 u36 36),Z5099,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2641 u123 123),(R (R Z6990 u30 30) u94 94),(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3352⟩,⟨⟨(R u91 Z977 91),Z4664,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),Z5255,(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2037 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2793,(R (R Z7158 u7 7) u71 71),Z2793,Z2793⟩,Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3784,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z1028 82),(R Z4720 u56 56),(R u82 Z1028 82),(R u82 Z1028 82)⟩,⟨Z2160,Z5360,Z2160,Z2160⟩,⟨Z2837,(R (R Z7344 u30 30) u94 94),Z2837,Z2837⟩⟩,⟨⟨(R (R Z404 u71 71) u104 104),(R Z4020 u8 8),(R (R Z404 u71 71) u104 104),(R (R Z404 u71 71) u104 104)⟩,⟨Z1252,(R Z4852 u8 8),Z1252,Z1252⟩,⟨Z2368,Z5695,Z2368,Z2368⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z668,Z4254,Z668,Z668⟩,⟨(R u91 Z1597 91),Z4996,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),(R (R Z6818 u30 30) u94 94),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3265⟩,⟨⟨Z815,Z4550,Z815,Z815⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5149 u36 36),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2681,(R (R Z7064 u7 7) u71 71),Z2681,Z2681⟩,Z3509⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3837,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z1133 82),(R Z4756 u8 8),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R Z2222 u123 123),(R Z5412 u56 56),(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨Z2894,(R (R Z7441 u30 30) u94 94),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z501 74),Z4064,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R Z4874 u8 8),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2403,(R Z5759 u36 36),Z2403,Z2403⟩,(R u121 Z3138 121)⟩,⟨⟨(R u74 Z710 74),Z4328,(R u74 Z710 74),(R u74 Z710 74)⟩,⟨(R Z1653 u94 94),Z5039,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2566 u18 18),(R (R Z6891 u7 7) u71 71),(R Z2566 u18 18),(R Z2566 u18 18)⟩,Z3295⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4588 u36 36),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u101 Z1899 101),(R Z5174 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2699,(R (R Z7109 u7 7) u71 71),Z2699,Z2699⟩,Z3570⟩⟩,⟨⟨⟨Z175,Z3880,Z175,Z175⟩,⟨(R Z1199 u71 71),(R Z4781 u8 8),(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨(R u37 Z2278 37),(R Z5504 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z2939 121),Z7675,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4114,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1425 91),(R (R Z4899 u8 8) u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2431,Z5844,Z2431,Z2431⟩,(R Z3184 u30 30)⟩,⟨⟨Z760,Z4416,Z760,Z760⟩,⟨(R (R Z1734 u36 36) u38 38),Z5081,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨Z2594,Z6943,Z2594,Z2594⟩,Z3311⟩,⟨⟨(R u82 (R Z933 u66 66) 82),Z4646,(R u82 (R Z933 u66 66) 82),(R u82 (R Z933 u66 66) 82)⟩,⟨(R u37 Z1969 37),Z5201,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2771,(R (R Z7131 u7 7) u71 71),Z2771,Z2771⟩,Z3620⟩⟩,⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z3990 u8 8),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1234,(R Z4813 u8 8),Z1234,Z1234⟩,⟨Z2325,Z5572,Z2325,Z2325⟩,⟨(R u121 Z2974 121),Z7740,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z608,Z4180,Z608,Z608⟩,⟨(R u27 Z1558 27),Z4932,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u44 (R u40 Z2452 40) 44),(R (R Z6720 u30 30) u94 94),(R u44 (R u40 Z2452 40) 44),(R u44 (R u40 Z2452 40) 44)⟩,(R Z3234 u59 59)⟩,⟨⟨Z789,Z4512,Z789,Z789⟩,⟨Z1800,Z5106,Z1800,Z1800⟩,⟨(R Z2646 u123 123),Z7003,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3373⟩,⟨⟨Z985,Z4672,Z985,Z985⟩,⟨(R u57 Z2080 57),Z5292,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨Z2797,(R (R Z7162 u7 7) u71 71),Z2797,Z2797⟩,Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3795,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1034,Z4728,Z1034,Z1034⟩,⟨(R Z2164 u108 108),(R (R Z5378 u36 36) u56 56),(R Z2164 u108 108),(R Z2164 u108 108)⟩,⟨Z2850,(R (R Z7351 u30 30) u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4028 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R (R (R Z1331 u10 10) u18 18) u25 25),(R Z4858 u8 8),(R (R (R Z1331 u10 10) u18 18) u25 25),(R (R (R Z1331 u10 10) u18 18) u25 25)⟩,⟨Z2376,(R Z5715 u36 36),Z2376,Z2376⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z673,Z4272,Z673,Z673⟩,⟨Z1624,Z5005,Z1624,Z1624⟩,⟨(R u121 Z2529 121),(R (R Z6834 u30 30) u94 94),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3271⟩,⟨⟨Z819,(R Z4560 u36 36),Z819,Z819⟩,⟨(R u37 Z1885 37),(R (R Z5153 u36 36) u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2685,(R (R Z7070 u7 7) u71 71),Z2685,Z2685⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4760 u8 8),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R u44 Z2229 44),Z5457,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨Z2903,Z7478,Z2903,Z2903⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z4084 u36 36),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u27 Z1397 27),(R Z4880 u8 8),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2413,(R Z5771 u36 36),Z2413,Z2413⟩,(R u121 Z3149 121)⟩,⟨⟨Z724,Z4346,Z724,Z724⟩,⟨Z1657,Z5048,Z1657,Z1657⟩,⟨Z2573,(R (R Z6897 u7 7) u71 71),Z2573,Z2573⟩,Z3299⟩,⟨⟨(R u82 Z910 82),Z4598,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u101 Z1904 101),Z5178,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u37 Z2712 37),(R (R Z7115 u7 7) u71 71),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3577⟩⟩,⟨⟨⟨Z186,Z3884,Z186,Z186⟩,⟨Z1203,(R Z4792 u8 8),Z1203,Z1203⟩,⟨(R u37 Z2287 37),Z5508,(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z2946,(R (R Z7691 u30 30) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z560,(R Z4150 u36 36),Z560,Z560⟩,⟨(R u91 Z1429 91),(R Z4903 u8 8),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2435,Z5850,Z2435,Z2435⟩,Z3195⟩,⟨⟨(R Z772 u71 71),Z4444,(R Z772 u71 71),(R Z772 u71 71)⟩,⟨Z1752,Z5085,Z1752,Z1752⟩,⟨(R Z2616 u59 59),Z6976,(R Z2616 u59 59),(R Z2616 u59 59)⟩,Z3315⟩,⟨⟨(R u27 Z941 27),Z4652,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1996 101),Z5221,(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7135 u7 7) u71 71),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3637⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z3996 u8 8),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1238,(R Z4821 u8 8),Z1238,Z1238⟩,⟨Z2341,Z5591,Z2341,Z2341⟩,⟨(R u121 Z2978 121),Z7759,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z625,Z4212,Z625,Z625⟩,⟨(R u27 Z1565 27),Z4945,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2465,(R (R Z6736 u7 7) u71 71),Z2465,Z2465⟩,Z3245⟩,⟨⟨(R Z803 u8 8),Z4526,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1813,Z5112,Z1813,Z1813⟩,⟨Z2656,Z7023,Z2656,Z2656⟩,Z3401⟩,⟨⟨Z1009,Z4684,Z1009,Z1009⟩,⟨(R u121 Z2102 121),Z5296,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2802,(R (R Z7166 u7 7) u71 71),Z2802,Z2802⟩,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3750,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1015 u18 18),Z4700,(R Z1015 u18 18),(R Z1015 u18 18)⟩,⟨(R u44 Z2118 44),Z5327,(R u44 Z2118 44),(R u44 Z2118 44)⟩,⟨Z2824,(R (R Z7171 u7 7) u71 71),Z2824,Z2824⟩⟩,⟨⟨Z391,(R Z4006 u8 8),Z391,Z391⟩,⟨Z1244,(R (R Z4834 u8 8) u56 56),Z1244,Z1244⟩,⟨(R Z2351 u38 38),(R Z5669 u36 36),(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z2998,Z7790,Z2998,Z2998⟩⟩,⟨⟨Z647,(R Z4239 u56 56),Z647,Z647⟩,⟨(R u91 Z1584 91),Z4979,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2485 u104 104),(R (R Z6743 u7 7) u71 71),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3257⟩,⟨⟨Z808,(R Z4538 u56 56),Z808,Z808⟩,⟨Z1848,(R Z5128 u36 36),Z1848,Z1848⟩,⟨Z2674,Z7034,Z2674,Z2674⟩,Z3458⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3816,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4741 u8 8) u36 36),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨Z2207,Z5400,Z2207,Z2207⟩,⟨Z2857,Z7431,Z2857,Z2857⟩⟩,⟨⟨(R u74 Z488 74),(R Z4038 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R Z4863 u8 8) u36 36),(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨Z2381,Z5737,Z2381,Z2381⟩,(R u57 Z3112 57)⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4292,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨Z1640,Z5021,Z1640,Z1640⟩,⟨Z2552,Z6871,Z2552,Z2552⟩,Z3283⟩,⟨⟨Z824,(R Z4572 u36 36),Z824,Z824⟩,⟨(R u101 Z1892 101),Z5163,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2690,(R (R Z7077 u7 7) u71 71),Z2690,Z2690⟩,Z3548⟩⟩,⟨⟨⟨Z155,Z3864,Z155,Z155⟩,⟨(R Z1173 u7 7),(R Z4765 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u44 Z2239 44),Z5481,(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨(R Z2911 u104 104),(R (R Z7637 u30 30) u94 94),(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R u27 Z522 27),Z4098,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1402 27),(R Z4886 u8 8),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2420,(R (R Z5785 u36 36) u56 56),Z2420,Z2420⟩,Z3166⟩,⟨⟨Z737,Z4380,Z737,Z737⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5069 u56 56),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u82 Z2582 82),(R (R Z6921 u30 30) u94 94),(R u82 Z2582 82),(R u82 Z2582 82)⟩,Z3304⟩,⟨⟨(R u82 Z918 82),Z4622,(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R u101 Z1940 101),Z5185,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u101 Z2732 101),(R (R (R (R Z7122 u7 7) u30 30) u71 71) u94 94),(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3593⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z3976 u8 8),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4797 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u101 Z2310 101),(R Z5548 u36 36),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u57 Z2951 57),(R (R Z7702 u30 30) u94 94),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z586 u10 10),Z4160,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨Z1489,Z4914,Z1489,Z1489⟩,⟨(R u40 Z2443 40),(R Z5857 u56 56),(R u40 Z2443 40),(R u40 Z2443 40)⟩,(R Z3207 u94 94)⟩,⟨⟨Z777,Z4472,Z777,Z777⟩,⟨Z1765,Z5095,Z1765,Z1765⟩,⟨Z2630,(R (R Z6987 u30 30) u94 94),Z2630,Z2630⟩,Z3337⟩,⟨⟨(R u91 Z970 91),(R Z4660 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),Z5245,(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56),(R (R u40 (R (R (R Z2034 u8 8) u36 36) u38 38) 40) u56 56)⟩,⟨Z2790,(R (R Z7142 u7 7) u71 71),Z2790,Z2790⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3776,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,(R Z4714 u56 56),Z1025,Z1025⟩,⟨Z2148,Z5349,Z2148,Z2148⟩,⟨(R Z2831 u56 56),(R (R Z7332 u30 30) u94 94),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R Z401 u71 71) u104 104),(R Z4014 u8 8),(R (R Z401 u71 71) u104 104),(R (R Z401 u71 71) u104 104)⟩,⟨Z1249,(R (R Z4845 u8 8) u56 56),Z1249,Z1249⟩,⟨Z2358,(R Z5689 u56 56),Z2358,Z2358⟩,⟨(R Z3074 u59 59),Z7839,(R Z3074 u59 59),(R Z3074 u59 59)⟩⟩,⟨⟨Z660,Z4246,Z660,Z660⟩,⟨(R u91 Z1591 91),Z4988,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),(R (R Z6747 u7 7) u71 71),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3262 u123 123)⟩,⟨⟨Z812,Z4544,Z812,Z812⟩,⟨(R (R Z1866 u104 104) u108 108),Z5135,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2678,(R (R Z7058 u7 7) u71 71),Z2678,Z2678⟩,Z3472⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u21 Z1099 21),(R Z4753 u8 8),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R (R Z2219 u108 108) u123 123),Z5406,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨Z2889,(R (R Z7438 u30 30) u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u74 Z495 74),(R Z4046 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u91 Z1387 91),(R (R Z4867 u8 8) u36 36),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2389,(R Z5754 u36 36),Z2389,Z2389⟩,(R u121 Z3132 121)⟩,⟨⟨(R u74 Z704 74),Z4314,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨Z1650,Z5033,Z1650,Z1650⟩,⟨(R Z2563 u18 18),(R (R Z6886 u7 7) u71 71),(R Z2563 u18 18),(R Z2563 u18 18)⟩,Z3292⟩,⟨⟨Z828,(R Z4580 u36 36),Z828,Z828⟩,⟨(R u101 Z1896 101),Z5171,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2695,(R (R Z7081 u7 7) u71 71),Z2695,Z2695⟩,Z3566⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3874,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨(R Z1196 u85 85),(R Z4776 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u44 Z2246 44),Z5492,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u121 Z2931 121),Z7650,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4107 u56 56),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1422 91),(R Z4893 u8 8),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2427,Z5793,Z2427,Z2427⟩,(R Z3180 u30 30)⟩,⟨⟨Z753,Z4400,Z753,Z753⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5075,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u82 Z2586 82),(R (R Z6935 u30 30) u94 94),(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3308⟩,⟨⟨(R u82 Z927 82),(R Z4636 u56 56),(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R u40 (R u37 Z1959 37) 40),Z5190,(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,⟨(R Z2748 u85 85),(R (R (R (R Z7126 u7 7) u30 30) u71 71) u94 94),(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z3615⟩⟩,⟨⟨⟨Z247,(R Z3984 u8 8),Z247,Z247⟩,⟨Z1230,(R Z4806 u8 8),Z1230,Z1230⟩,⟨(R u101 Z2317 101),Z5569,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u57 Z2955 57),(R (R Z7721 u30 30) u94 94),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4174 u56 56),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R (R (R Z1498 u85 85) u89 89) u94 94),Z4925,(R (R (R Z1498 u85 85) u89 89) u94 94),(R (R (R Z1498 u85 85) u89 89) u94 94)⟩,⟨(R u40 Z2449 40),(R Z5870 u56 56),(R u40 Z2449 40),(R u40 Z2449 40)⟩,Z3211⟩,⟨⟨Z783,(R Z4500 u56 56),Z783,Z783⟩,⟨Z1796,Z5100,Z1796,Z1796⟩,⟨(R Z2642 u123 123),(R (R Z6991 u30 30) u94 94),(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3353⟩,⟨⟨(R u91 Z979 91),Z4666,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u57 Z2067 57),(R (R Z5273 u36 36) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2794,(R (R Z7159 u7 7) u71 71),Z2794,Z2794⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3786,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z1029 82),Z4722,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R u74 Z2161 74),Z5366,(R u74 Z2161 74),(R u74 Z2161 74)⟩,⟨Z2839,(R (R Z7347 u30 30) u94 94),Z2839,Z2839⟩⟩,⟨⟨(R Z405 u104 104),(R Z4022 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1253,(R (R Z4855 u8 8) u56 56),Z1253,Z1253⟩,⟨Z2369,Z5699,Z2369,Z2369⟩,(R Z3100 u123 123)⟩,⟨⟨Z669,Z4256,Z669,Z669⟩,⟨(R u91 Z1598 91),Z4997,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2519 121),(R (R Z6829 u30 30) u94 94),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3267⟩,⟨⟨Z816,Z4552,Z816,Z816⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5150 u36 36),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2682,(R (R Z7065 u7 7) u71 71),Z2682,Z2682⟩,Z3510⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3839,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u82 Z1134 82),(R Z4757 u8 8),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u44 Z2224 44),Z5415,(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z2896,(R (R Z7442 u30 30) u94 94),Z2896,Z2896⟩⟩,⟨⟨(R u74 Z504 74),Z4076,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1394,(R Z4875 u8 8),Z1394,Z1394⟩,⟨Z2406,(R Z5761 u36 36),Z2406,Z2406⟩,(R u121 Z3142 121)⟩,⟨⟨Z712,(R Z4332 u36 36),Z712,Z712⟩,⟨(R Z1654 u94 94),Z5042,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2567 u18 18),(R (R Z6892 u7 7) u71 71),(R Z2567 u18 18),(R Z2567 u18 18)⟩,Z3296⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4592,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u101 Z1901 101),Z5175,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2700,(R (R Z7112 u7 7) u71 71),Z2700,Z2700⟩,Z3572⟩⟩,⟨⟨⟨Z176,Z3881,Z176,Z176⟩,⟨(R (R Z1200 u71 71) u85 85),(R Z4783 u8 8),(R (R Z1200 u71 71) u85 85),(R (R Z1200 u71 71) u85 85)⟩,⟨(R u37 Z2281 37),(R Z5505 u56 56),(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u121 Z2940 121),Z7680,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4116,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1426 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2432,(R Z5847 u56 56),Z2432,Z2432⟩,Z3186⟩,⟨⟨Z763,Z4418,Z763,Z763⟩,⟨(R (R Z1735 u36 36) u38 38),Z5082,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2600,(R (R Z6971 u30 30) u94 94),Z2600,Z2600⟩,Z3312⟩,⟨⟨(R u82 (R Z934 u66 66) 82),Z4648,(R u82 (R Z934 u66 66) 82),(R u82 (R Z934 u66 66) 82)⟩,⟨(R u37 Z1970 37),Z5205,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7132 u7 7) u71 71),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3632⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u38 38),(R Z3992 u8 8),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1235,(R (R Z4816 u8 8) u36 36),Z1235,Z1235⟩,⟨Z2329,Z5578,Z2329,Z2329⟩,⟨(R u121 Z2975 121),Z7754,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z616 u108 108),Z4182,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u27 Z1559 27),Z4935,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u44 (R u40 Z2453 40) 44),Z6725,(R u44 (R u40 Z2453 40) 44),(R u44 (R u40 Z2453 40) 44)⟩,(R Z3236 u59 59)⟩,⟨⟨Z793,(R Z4516 u36 36),Z793,Z793⟩,⟨Z1801,Z5108,Z1801,Z1801⟩,⟨Z2647,Z7005,Z2647,Z2647⟩,Z3375⟩,⟨⟨Z989,(R Z4678 u56 56),Z989,Z989⟩,⟨(R u121 Z2093 121),Z5293,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2798,(R (R Z7163 u7 7) u71 71),Z2798,Z2798⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1035,Z4730,Z1035,Z1035⟩,⟨Z2170,(R Z5380 u36 36),Z2170,Z2170⟩,⟨Z2853,Z7356,Z2853,Z2853⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4032 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u82 (R u74 Z1347 74) 82),(R (R Z4859 u8 8) u36 36),(R u82 (R u74 Z1347 74) 82),(R u82 (R u74 Z1347 74) 82)⟩,⟨Z2377,(R Z5716 u36 36),Z2377,Z2377⟩,Z3105⟩,⟨⟨Z675,(R Z4276 u36 36),Z675,Z675⟩,⟨Z1626,(R Z5013 u36 36),Z1626,Z1626⟩,⟨Z2537,(R (R Z6835 u30 30) u94 94),Z2537,Z2537⟩,Z3274⟩,⟨⟨Z820,(R Z4563 u36 36),Z820,Z820⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5154 u36 36),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2686,(R (R (R (R Z7071 u7 7) u30 30) u71 71) u94 94),Z2686,Z2686⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R Z4761 u8 8),Z1148,Z1148⟩,⟨(R u44 Z2230 44),Z5461,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z2906 u104 104),Z7481,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4088,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u27 Z1398 27),(R Z4882 u8 8),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2414,(R Z5772 u36 36),Z2414,Z2414⟩,(R u121 Z3150 121)⟩,⟨⟨Z725,(R Z4356 u56 56),Z725,Z725⟩,⟨(R Z1658 u94 94),Z5049,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u82 Z2574 82),(R (R Z6898 u7 7) u71 71),(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3300⟩,⟨⟨(R u82 Z911 82),(R Z4608 u56 56),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u101 Z1936 101),Z5180,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R u37 Z2714 37),(R (R Z7116 u7 7) u71 71),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3578⟩⟩,⟨⟨⟨Z187,Z3886,Z187,Z187⟩,⟨Z1206,(R Z4793 u8 8),Z1206,Z1206⟩,⟨(R u37 Z2290 37),Z5516,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2947 57),(R (R Z7693 u30 30) u94 94),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z565,(R Z4152 u36 36),Z565,Z565⟩,⟨(R u91 Z1430 91),Z4905,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u40 Z2437 40),Z5851,(R u40 Z2437 40),(R u40 Z2437 40)⟩,Z3196⟩,⟨⟨Z773,Z4448,Z773,Z773⟩,⟨(R Z1760 u66 66),Z5088,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R Z2618 u59 59),Z6979,(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3316⟩,⟨⟨(R u27 Z945 27),Z4654,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1998 101),Z5235,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2781,(R (R Z7136 u7 7) u71 71),Z2781,Z2781⟩,Z3639⟩⟩,⟨⟨⟨(R Z295 u66 66),(R Z3998 u8 8),(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1240,(R (R Z4822 u8 8) u56 56),Z1240,Z1240⟩,⟨Z2342,Z5595,Z2342,Z2342⟩,⟨(R u121 Z2979 121),Z7761,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z628,(R Z4216 u36 36),Z628,Z628⟩,⟨(R u27 Z1570 27),Z4947,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2471,(R (R (R (R Z6737 u7 7) u30 30) u71 71) u94 94),Z2471,Z2471⟩,Z3246⟩,⟨⟨Z804,Z4528,Z804,Z804⟩,⟨Z1814,Z5119,Z1814,Z1814⟩,⟨Z2662,Z7024,Z2662,Z2662⟩,Z3437⟩,⟨⟨(R Z1010 u18 18),Z4686,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u121 Z2106 121),Z5300,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2803,(R (R Z7167 u7 7) u71 71),Z2803,Z2803⟩,Z3742⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31057 ok31057)
