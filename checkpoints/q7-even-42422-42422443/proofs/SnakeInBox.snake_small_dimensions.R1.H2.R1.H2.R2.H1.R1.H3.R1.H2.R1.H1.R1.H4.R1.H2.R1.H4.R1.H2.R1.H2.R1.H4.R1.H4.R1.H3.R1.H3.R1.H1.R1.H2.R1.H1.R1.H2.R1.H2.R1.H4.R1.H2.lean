import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s27915 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 123151745122309) (lf 90117) (lf 90117)) (node (lf 15637749927) (lf 8855401012569777553438) (lf 15637749927) (lf 15637749927)) (node (lf 5302181903) (lf 16845471756) (lf 5302181903) (lf 5302181903)) (node (lf 132506789224625) (lf 107764756545596) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1646761) (lf 963883578881130574) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 1080990361923141676) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 120960776175764) (lf 15235317828) (lf 120960776175764) (lf 120960776175764)) (lf 1711436585663037500)) (node (node (lf 10403111059) (lf 1035914782559158300) (lf 10403111059) (lf 10403111059)) (node (lf 9224218816401005428890) (lf 1008923970718318646) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101305049) (lf 91268994875406) (lf 15101305049) (lf 15101305049)) (lf 3408183)) (node (node (lf 17044242358287) (lf 1080987063388209180) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 9298122896727891165262) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 7231979445490303877146) (lf 909411) (lf 909411)) (lf 3252619))) (node (node (node (lf 1335431) (lf 1008901982968873006) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 9298194927933650157598) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192783) (lf 1022431474555158548) (lf 62128917192783) (lf 62128917192783)) (node (lf 13651122103079349665842) (lf 127556100358206) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 42333143932939) (lf 1008923973201428566) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685090995) (lf 7600896323561772761134) (lf 12685090995) (lf 12685090995)) (node (lf 9076770979996205891734) (lf 1859804) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3326217)) (node (node (lf 84023517546404981246148614) (lf 927837185984806940) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 4228341807) (lf 1117019159478976566) (lf 4228341807) (lf 4228341807)) (node (lf 130307497435301) (lf 127552879132686) (lf 130307497435301) (lf 130307497435301)) (lf 3227973)) (node (node (lf 87421577519247) (lf 1008893184392396830) (lf 87421577519247) (lf 87421577519247)) (node (lf 13490512069) (lf 8855446079352376918102) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 104464611000356) (lf 1859755) (lf 1859755)) (lf 3383707))) (node (node (node (lf 1351813) (lf 123154228576310) (lf 1351813) (lf 1351813)) (node (lf 34637904994347) (lf 138546787041324) (lf 34637904994347) (lf 34637904994347)) (node (lf 123709085556937) (lf 16845586458) (lf 123709085556937) (lf 123709085556937)) (lf 991351)) (node (node (lf 113811198713999) (lf 1026943867054456837) (lf 113811198713999) (lf 113811198713999)) (node (lf 31339772698647) (lf 9150548926545760272430) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 84671790792716) (lf 136903762043081) (lf 136903762043081)) (lf 3326229)) (node (node (lf 10268893333) (lf 102260621656092) (lf 10268893333) (lf 10268893333)) (node (lf 1548465) (lf 9150548933142830039098) (lf 1548465) (lf 1548465)) (node (lf 9076870068535266394278) (lf 84672461881366) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342681)) (node (node (lf 55528357437477) (lf 918821190502891550) (lf 55528357437477) (lf 55528357437477)) (node (lf 13758980235) (lf 1117019159478976602) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 8560145025396877279270) (lf 16175177957) (lf 16175177957)) (lf 113258757996572))) (node (node (node (lf 598057) (lf 1026922978548154426) (lf 598057) (lf 598057)) (node (lf 105015105904783) (lf 1026933971449659436) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728707) (lf 1022431476434206768) (lf 1728707) (lf 1728707)) (lf 13872496543863466164280)) (node (node (lf 1187983) (lf 1117019159478976519) (lf 1187983) (lf 1187983)) (node (lf 34638710399003) (lf 9298276001523035996206) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510305359) (lf 990900779068473356) (lf 6510305359) (lf 6510305359)) (lf 3326245)) (node (node (lf 85232590831888008332066826) (lf 1117005965339246620) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15369543875) (lf 927853679464792140) (lf 15369543875) (lf 15369543875)) (node (lf 136905372803301) (lf 104463671476246) (lf 136905372803301) (lf 136905372803301)) (lf 3539303)) (node (node (lf 1035923583082487942) (lf 9297996769550045495326) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306960662733) (lf 9298276031209849946212) (lf 130306960662733) (lf 130306960662733)) (node (lf 16175194343) (lf 118759067680816) (lf 16175194343) (lf 16175194343)) (lf 86870479028254)))) (node (node (node (node (lf 155659) (lf 126452763508780) (lf 155659) (lf 155659)) (node (lf 12416589993) (lf 1026907583170691102) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 1022418280012775438) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919390896) (lf 990910677894496316) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812062219) (lf 1008919575154917454) (lf 1812062219) (lf 1812062219)) (node (lf 11879702673) (lf 1135043453861691436) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 124809335324742) (lf 48934106488855) (lf 48934106488855)) (lf 1139548160517701820)) (node (node (lf 14161240211) (lf 95660598984732) (lf 14161240211) (lf 14161240211)) (node (lf 68723570860077) (lf 1135024762163740726) (lf 68723570860077) (lf 68723570860077)) (node (lf 827491) (lf 96766553096206) (lf 827491) (lf 827491)) (lf 3227961)) (node (node (lf 2080595983) (lf 1080989262411497500) (lf 2080595983) (lf 2080595983)) (node (lf 8486466157489772093574) (lf 1117005965339344974) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 614443) (lf 104463939911706) (lf 614443) (lf 614443)) (lf 3449251))) (node (node (node (lf 1597579) (lf 1080959577006932014) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 95661135872044) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418129) (lf 15234924564) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023603) (lf 114362497499206) (lf 2023603) (lf 2023603))) (node (node (lf 81000833945388945089052676) (lf 1080981567239487574) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12013838485) (lf 9150422825756193669166) (lf 12013838485) (lf 12013838485)) (node (lf 66526963769431) (lf 6124958620587021942796) (lf 66526963769431) (lf 66526963769431)) (lf 3260685)) (node (node (lf 711652314142883974) (lf 112155286749212) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 4228309023) (lf 8855355991966666555450) (lf 4228309023) (lf 4228309023)) (node (lf 1062975421309026468) (lf 91269397528596) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3227975)) (node (node (lf 15100797073) (lf 1134993975837818910) (lf 15100797073) (lf 15100797073)) (node (lf 14027399365) (lf 9298194958719975735382) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 14765293604) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506559))) (node (node (node (lf 319495) (lf 131950321729590) (lf 319495) (lf 319495)) (node (lf 34637770711055) (lf 102260621656108) (lf 34637770711055) (lf 34637770711055)) (node (lf 132505178579089) (lf 1022413883576811558) (lf 132505178579089) (lf 132505178579089)) (lf 974951)) (node (node (lf 6420178585566483398790) (lf 1035951068658057312) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515577) (lf 1035923578652672046) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 7010510422517748121612) (lf 15101272217) (lf 15101272217)) (lf 3277079)) (node (node (lf 1253525) (lf 1116994970222805020) (lf 1253525) (lf 1253525)) (node (lf 4765294659) (lf 1035930175722438714) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 990883187553255446) (lf 62129454243941) (lf 62129454243941)) (lf 3490139)) (node (node (lf 1026913085091496068) (lf 1008893184392478750) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 44535388921925) (lf 1135043453861691482) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 14765309990) (lf 15906676941) (lf 15906676941)) (lf 123151744991237))) (node (node (node (lf 1253511) (lf 1116994970222804999) (lf 1253511) (lf 1253511)) (node (lf 7010555477762724118670) (lf 1080981565829988396) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14832836819) (lf 1022421581366280248) (lf 14832836819) (lf 14832836819)) (lf 136904835801273)) (node (node (lf 11879456909) (lf 1135043454465704056) (lf 11879456909) (lf 11879456909)) (node (lf 11584825526706189451290) (lf 1008908577555300406) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 794703) (lf 118756651761676) (lf 794703) (lf 794703)) (lf 3309863)) (node (node (lf 86871821664394) (lf 1026938369496236060) (lf 86871821664394) (lf 86871821664394)) (node (lf 15369609413) (lf 1008918473160212556) (lf 15369609413) (lf 15369609413)) (node (lf 136904835899561) (lf 118757322850326) (lf 136904835899561) (lf 136904835899561)) (lf 3457387)) (node (node (lf 3288670247) (lf 8855355976573503766558) (lf 3288670247) (lf 3288670247)) (node (lf 121509793800333) (lf 1022398488668962828) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 990895284463042616) (lf 16040911023) (lf 16040911023)) (lf 1134993976576671774)))) (node (node (node (node (lf 548899) (lf 138547525812268) (lf 548899) (lf 548899)) (node (lf 1400875) (lf 1134993975838195742) (lf 1400875) (lf 1400875)) (node (lf 936862535504150670) (lf 16845488142) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958563) (lf 127555966140476) (lf 958563) (lf 958563))) (node (node (lf 13624254603) (lf 1080977169327194190) (lf 13624254603) (lf 13624254603)) (node (lf 1080961229026295952) (lf 963865983540707374) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 135804250415303) (lf 124809335406672) (lf 135804250415303) (lf 135804250415303)) (lf 3514795)) (node (node (lf 1243006692703223812) (lf 113254932512796) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16980091067) (lf 131948912263222) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 990896381156114446) (lf 1859779) (lf 1859779)) (lf 3391803)) (node (node (lf 4228112407) (lf 1117024657037197340) (lf 4228112407) (lf 4228112407)) (node (lf 5973286983) (lf 9298167932724164952142) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 14765211674) (lf 2056429) (lf 2056429)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 1135002772669693998) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477755949) (lf 1008901980485435436) (lf 59927477755949) (lf 59927477755949)) (node (lf 101553901350691461298454544) (lf 124809334931478) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1859795) (lf 118761215164496) (lf 1859795) (lf 1859795))) (node (node (lf 112159649513604) (lf 123154228576346) (lf 112159649513604) (lf 112159649513604)) (node (lf 12684927125) (lf 8265060175009817395246) (lf 12684927125) (lf 12684927125)) (node (lf 12691900403601495359512) (lf 78074720927756) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3260687)) (node (node (lf 963857191810515078) (lf 123151745204252) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819226783) (lf 8265069188806141919290) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 104463537258516) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490125)) (node (node (lf 123155906756752) (lf 7600842271570151194654) (lf 123155906756752) (lf 123155906756752)) (node (lf 15638077641) (lf 1035951066443415642) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 96768163708966) (lf 7584194637) (lf 7584194637)) (lf 136348368306183))) (node (node (node (lf 1368199) (lf 138547525812278) (lf 1368199) (lf 1368199)) (node (lf 97318524510375) (lf 1135009369000722476) (lf 97318524510375) (lf 97318524510375)) (node (lf 8265082710607389065360) (lf 1022431475763118118) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712130791)) (node (node (lf 1187857) (lf 1117015861950873696) (lf 1187857) (lf 1187857)) (node (lf 11511308765289750265880) (lf 8412724199592309817390) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9150593986187843141784) (lf 96766418878476) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3195163)) (node (node (lf 1777817) (lf 1008918473160097820) (lf 1777817) (lf 1777817)) (node (lf 13624729795) (lf 8412724206189379584058) (lf 13624729795) (lf 13624729795)) (node (lf 132506789404901) (lf 990893083158052886) (lf 132506789404901) (lf 132506789404901)) (lf 3514795)) (node (node (lf 88859811084653856798556166) (lf 7527109338470707314718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688531386380) (lf 8855473106447699329120) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 103365904662576) (lf 7584211047) (lf 7584211047)) (lf 136348368306204))) (node (node (node (lf 1253509) (lf 112159112249420) (lf 1253509) (lf 1253509)) (node (lf 8781505959783715618958) (lf 131948912263212) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14832836805) (lf 16845832248) (lf 14832836805) (lf 14832836805)) (lf 1121531562716496056)) (node (node (lf 14027202705) (lf 86865042718748) (lf 14027202705) (lf 14027202705)) (node (lf 103916399648923) (lf 1135009369000722486) (lf 103916399648923) (lf 103916399648923)) (node (lf 745551) (lf 81373390077966) (lf 745551) (lf 745551)) (lf 3522861)) (node (node (lf 15944730714125) (lf 123151745499164) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821732469624815622) (lf 1117004865827717196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 990883187821690906) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408241)) (node (node (lf 3825541157) (lf 927828390697353246) (lf 3825541157) (lf 3825541157)) (node (lf 8707800064226900869260) (lf 1022418279878557708) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 107764488110136) (lf 62129454063665) (lf 62129454063665)) (lf 9060139052)))) (node (node (node (node (lf 1335429) (lf 963865986695086126) (lf 1335429) (lf 1335429)) (node (lf 3959775267) (lf 9298167906335885885470) (lf 3959775267) (lf 3959775267)) (node (lf 1071970524325265550) (lf 1022418280415428628) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 974899) (lf 108864402407486) (lf 974899) (lf 974899))) (node (node (lf 11476885643) (lf 117653784674309) (lf 11476885643) (lf 11476885643)) (node (lf 1466531) (lf 1035923578652377134) (lf 1466531) (lf 1466531)) (node (lf 135804116066455) (lf 16846028880) (lf 135804116066455) (lf 135804116066455)) (lf 3211529)) (node (node (lf 1237015) (lf 131948911886364) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 1035951066443415606) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076773038304280612) (lf 990906276760911886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)) (node (node (lf 12819095707) (lf 837756396002181150) (lf 12819095707) (lf 12819095707)) (node (lf 7047028805) (lf 1080981565830021206) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 96768029491236) (lf 2056431) (lf 2056431)) (lf 3473789))) (node (node (node (lf 303109) (lf 117656804573238) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 102258474139692) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912858316945) (lf 1022425977399590938) (lf 114912858316945) (lf 114912858316945)) (node (lf 8389599349) (lf 127557845188696) (lf 8389599349) (lf 8389599349))) (node (node (lf 81605370651179753903570950) (lf 136348368306266) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 103366039732372) (lf 8855364992568851546158) (lf 103366039732372) (lf 103366039732372)) (node (lf 16711885015) (lf 990874390789013516) (lf 16711885015) (lf 16711885015)) (lf 3195157)) (node (node (lf 5972893719) (lf 138546787041308) (lf 5972893719) (lf 5972893719)) (node (lf 12819308721) (lf 9298086856935755857978) (lf 12819308721) (lf 12819308721)) (node (lf 135805324288167) (lf 14765162516) (lf 135805324288167) (lf 135805324288167)) (lf 3178841)) (node (node (lf 11476967587) (lf 8486285987109820284958) (lf 11476967587) (lf 11476967587)) (node (lf 6107537483) (lf 1035953265466703962) (lf 6107537483) (lf 6107537483)) (node (lf 7315693613) (lf 7010609516003201613862) (lf 7315693613) (lf 7315693613)) (lf 8925921308))) (node (node (node (lf 139269) (lf 102263641817146) (lf 139269) (lf 139269)) (node (lf 131403519221927) (lf 1117004865827602476) (lf 131403519221927) (lf 131403519221927)) (node (lf 8855446076609772716176) (lf 16845684774) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 2039929)) (node (node (lf 3288473613) (lf 1035953267547095140) (lf 3288473613) (lf 3288473613)) (node (lf 2039993) (lf 9298167915131978907694) (lf 2039993) (lf 2039993)) (node (lf 16980386013) (lf 103363488743436) (lf 16980386013) (lf 16980386013)) (lf 3490077)) (node (node (lf 50029859676187) (lf 1008919572671741980) (lf 50029859676187) (lf 50029859676187)) (node (lf 55530505183301) (lf 9298167921729048674362) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789404873) (lf 103364159832086) (lf 132506789404873) (lf 132506789404873)) (lf 3359079)) (node (node (lf 127005338427555) (lf 8412553054010376405022) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793849485) (lf 9298240000213807661152) (lf 121509793849485) (lf 121509793849485)) (node (lf 909415) (lf 107763951239216) (lf 909415) (lf 909415)) (lf 963857190602063902))) (node (node (node (lf 1384593) (lf 1080976069681348684) (lf 1384593) (lf 1384593)) (node (lf 26941189365777) (lf 1035951066443415596) (lf 26941189365777) (lf 26941189365777)) (node (lf 120960776290500) (lf 1022435875420307518) (lf 120960776290500) (lf 120960776290500)) (lf 208915598835820)) (node (node (lf 1812127763) (lf 963857187447488540) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 963883575726948406) (lf 105015911211163) (lf 105015911211163)) (node (lf 647199) (lf 84671925010446) (lf 647199) (lf 647199)) (lf 3178801)) (node (node (lf 1279055281468424212) (lf 136347495645212) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 118211393167559) (lf 963883575995449422) (lf 118211393167559) (lf 118211393167559)) (node (lf 9150666052578913616040) (lf 990893083426488346) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506545)) (node (node (lf 7046897705) (lf 963857187716382750) (lf 7046897705) (lf 7046897705)) (node (lf 1695823) (lf 124809334849548) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510795824) (lf 14765457464) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 117656670355500))))) (node (node (node (node (node (lf 90119) (lf 123154228576300) (lf 90119) (lf 90119)) (node (lf 11879653541) (lf 9150548917749667250206) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300615) (lf 1022398488803180558) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587536) (lf 990900782289698876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7379454317793767374980) (lf 963883579015348302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11216124826914795094032) (lf 1117019159478976556) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1761367) (lf 16845930564) (lf 1761367) (lf 1761367)) (lf 139105000063196)) (node (node (lf 12013723795) (lf 1080950779503951900) (lf 12013723795) (lf 12013723795)) (node (lf 9224227823600260169882) (lf 1026938369496236086) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101305041) (lf 6936768483318561112078) (lf 15101305041) (lf 15101305041)) (lf 3424567)) (node (node (lf 34636696870935) (lf 1117015860944044060) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 1008919572671840334) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 7305766421785276301338) (lf 909387) (lf 909387)) (lf 3375481))) (node (node (node (lf 1597575) (lf 1008901983103090734) (lf 1597575) (lf 1597575)) (node (lf 12550758539) (lf 9150666011339979096094) (lf 12550758539) (lf 12550758539)) (node (lf 53331750395977) (lf 1022435872601735188) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 114362363281476) (lf 2056439) (lf 2056439))) (node (node (lf 24740957921293) (lf 1008923973335646294) (lf 24740957921293) (lf 24740957921293)) (node (lf 12416606373) (lf 837765194242801710) (lf 12416606373) (lf 12416606373)) (node (lf 1108004270018969750) (lf 2056412) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3178765)) (node (node (lf 84023517546408279848181766) (lf 95663551791132) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228341791) (lf 7600977394952135344186) (lf 4228341791) (lf 4228341791)) (node (lf 1062977070778040516) (lf 82473304375316) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342661)) (node (node (lf 855771350710796430) (lf 1026907583170314270) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 14027399367) (lf 9150593984532266614870) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 107763145932836) (lf 2056395) (lf 2056395)) (lf 3408255))) (node (node (node (lf 1613957) (lf 123151745204231) (lf 1613957) (lf 1613957)) (node (lf 34637904994343) (lf 918836583665713196) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178579145) (lf 1022413883442593828) (lf 132505178579145) (lf 132505178579145)) (lf 8121147495)) (node (node (lf 113810124955787) (lf 1026943869269082208) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307581975) (lf 9298122879135705120814) (lf 34638307581975) (lf 34638307581975)) (node (lf 136903762043033) (lf 7231862344203410636812) (lf 136903762043033) (lf 136903762043033)) (lf 3162391)) (node (node (lf 1253527) (lf 1008908577555300380) (lf 1253527) (lf 1253527)) (node (lf 1515697) (lf 9298122885732774887482) (lf 1515697) (lf 1515697)) (node (lf 9076843046387410583718) (lf 90170020102166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067)) (node (node (lf 10773096719422698307588) (lf 927828389891850270) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13893198019) (lf 1135033558256894042) (lf 13893198019) (lf 13893198019)) (node (lf 16980517101) (lf 104464745218086) (lf 16980517101) (lf 16980517101)) (lf 117656804573212))) (node (node (node (lf 79791760605869320014184452) (lf 1035930177802911802) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015105872015) (lf 1135020364117164076) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728659) (lf 1022435874480783408) (lf 1728659) (lf 1728659)) (lf 13872496543863466033208)) (node (node (lf 11879456911) (lf 1135033558861054054) (lf 11879456911) (lf 11879456911)) (node (lf 11584834534455804051498) (lf 918836583665713206) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 794715) (lf 114358605185036) (lf 794715) (lf 794715)) (lf 3162407)) (node (node (lf 102815008776339) (lf 1135020364117164060) (lf 102815008776339) (lf 102815008776339)) (node (lf 13758963909) (lf 9150512914241415659596) (lf 13758963909) (lf 13758963909)) (node (lf 132506789388489) (lf 108861718052886) (lf 132506789388489) (lf 132506789388489)) (lf 3359083)) (node (node (lf 1035923583015338118) (lf 7896125284738862252062) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 9298240003512342544486) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194319) (lf 14765391920) (lf 16175194319) (lf 16175194319)) (lf 1008893186875850782)))) (node (node (node (node (lf 286731) (lf 131950321729580) (lf 286731) (lf 286731)) (node (lf 15637815465) (lf 1035914782559649822) (lf 15637815465) (lf 15637815465)) (node (lf 131405666967695) (lf 124809334865934) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367650955440) (lf 118759872987196) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 9597722763) (lf 1008919575289135182) (lf 9597722763) (lf 9597722763)) (node (lf 16174686383) (lf 837765192095285294) (lf 16174686383) (lf 16174686383)) (node (lf 5839052823) (lf 1044959921408114758) (lf 5839052823) (lf 5839052823)) (lf 210014640652350)) (node (node (lf 7748434236364146507923) (lf 3624239132) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 123151745499190) (lf 68723570860061) (lf 68723570860061)) (node (lf 843875) (lf 101164599672846) (lf 843875) (lf 843875)) (lf 3277113)) (node (node (lf 4228112411) (lf 1117018059967332380) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 1135020364117262414) (lf 1646665) (lf 1646665)) (node (lf 13355938164704931299370) (lf 108861986488346) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3473785))) (node (node (node (lf 1335443) (lf 1080959575597105159) (lf 1335443) (lf 1335443)) (node (lf 33538393350181) (lf 837765192095219756) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192777) (lf 16845537300) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056419) (lf 118760544075846) (lf 2056419) (lf 2056419))) (node (node (lf 81000834017446539126980612) (lf 1117010364258517078) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12685090981) (lf 9297996778346138517550) (lf 12685090981) (lf 12685090981)) (node (lf 66526426882073) (lf 6789041407241773760524) (lf 66526426882073) (lf 66526426882073)) (lf 3162383)) (node (node (lf 7895918115861830975622) (lf 113254932594716) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228243487) (lf 9298077849736501100602) (lf 4228243487) (lf 4228243487)) (node (lf 1892455) (lf 96766955749396) (lf 1892455) (lf 1892455)) (lf 3260743)) (node (node (lf 1843359) (lf 783713200205316126) (lf 1843359) (lf 1843359)) (node (lf 14564270277) (lf 9298239994716249522262) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 127554355527716) (lf 1941613) (lf 1941613)) (lf 3539327))) (node (node (node (lf 581639) (lf 136348368306230) (lf 581639) (lf 581639)) (node (lf 91277957943850287122169894) (lf 1008908577555300396) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 132506252353737) (lf 1022418281623388198) (lf 132506252353737) (lf 132506252353737)) (lf 974935)) (node (node (lf 7600770206283894702214) (lf 1080987063388209157) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 66524279136297) (lf 1080959575597465646) (lf 66524279136297) (lf 66524279136297)) (node (lf 16711885001) (lf 990883186882166796) (lf 16711885001) (lf 16711885001)) (lf 3293463)) (node (node (lf 12416393365) (lf 1135009369000722460) (lf 12416393365) (lf 12416393365)) (node (lf 5570601027) (lf 1080966172667232314) (lf 5570601027) (lf 5570601027)) (node (lf 66527500755045) (lf 91269531746326) (lf 66527500755045) (lf 66527500755045)) (lf 3539291)) (node (node (lf 1368103) (lf 1080950779504148510) (lf 1368103) (lf 1368103)) (node (lf 42336231399437) (lf 8486529217773582450784) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 990893084902883376) (lf 16980484301) (lf 16980484301)) (lf 123151744991239))) (node (node (node (lf 1384583) (lf 1135009369605242938) (lf 1384583) (lf 1384583)) (node (lf 8781505959783715651750) (lf 1117010363385823276) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14564352197) (lf 1130507972423172152) (lf 14564352197) (lf 14564352197)) (lf 136905708339416)) (node (node (lf 14026940557) (lf 1135043454599921784) (lf 14026940557) (lf 14026940557)) (node (lf 11584834533905444192282) (lf 1026922976333217846) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 794655) (lf 14765096972) (lf 794655) (lf 794655)) (lf 3326247)) (node (node (lf 102265185853586) (lf 1080981565829988380) (lf 102265185853586) (lf 102265185853586)) (node (lf 8412634141899923931268) (lf 1026932871938129996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803273) (lf 14765178902) (lf 136905372803273) (lf 136905372803273)) (lf 3539307)) (node (node (lf 3825541159) (lf 9150503881753393463326) (lf 3825541159) (lf 3825541159)) (node (lf 130306960629901) (lf 1022407284762116108) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 103366441533496) (lf 16040714415) (lf 16040714415)) (lf 95666437472300)))) (node (node (node (node (lf 77978150488493595035746308) (lf 95666437537838) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 8486511167091189219358) (lf 3154485291) (lf 3154485291)) (node (lf 8781587041621250719886) (lf 1022399588717477908) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 990899682912272446) (lf 958547) (lf 958547))) (node (node (lf 10403045515) (lf 1117005965339246599) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 95663551856686) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 1044959922079203408) (lf 119311441649815) (lf 119311441649815)) (lf 3547567)) (node (node (lf 1243008891927830532) (lf 117653515894812) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 16980091067) (lf 136347495645238) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 104463134605326) (lf 1859747) (lf 1859747)) (lf 3440955)) (node (node (lf 4228112399) (lf 1135039055815114780) (lf 4228112399) (lf 4228112399)) (node (lf 7047028807) (lf 9298185947122674466894) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 127553684439066) (lf 1941707) (lf 1941707)) (lf 3391869))) (node (node (node (lf 1089541) (lf 102263507337270) (lf 1089541) (lf 1089541)) (node (lf 33538124849165) (lf 1080959575597105196) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912858317001) (lf 15234940950) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859763) (lf 14765654096) (lf 1859763) (lf 1859763))) (node (node (lf 112159850864772) (lf 123154362794074) (lf 112159850864772) (lf 112159850864772)) (node (lf 103366442500260) (lf 7896134300734210031662) (lf 103366442500260) (lf 103366442500260)) (node (lf 103972048137830297584074776) (lf 7231790286609372577804) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3293455)) (node (node (lf 1253401) (lf 126450682740764) (lf 1253401) (lf 1253401)) (node (lf 105015911243935) (lf 8412643141396086767674) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563297027211302) (lf 107762072190996) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178833)) (node (node (lf 1335331) (lf 7895990176750040891422) (lf 1335331) (lf 1335331)) (node (lf 15638143177) (lf 1080987063388209242) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 6936804525309719674918) (lf 7584194605) (lf 7584194605)) (lf 138547525812229))) (node (node (node (lf 1630343) (lf 918836587491065914) (lf 1630343) (lf 1630343)) (node (lf 97318524510351) (lf 112156226453548) (lf 97318524510351) (lf 97318524510351)) (node (lf 8855378520966094717072) (lf 1022435873809694758) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16712130775)) (node (node (lf 1140973581) (lf 1135030259721961477) (lf 1140973581) (lf 1140973581)) (node (lf 1405189058262794264) (lf 8486511175887282241582) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 6107586587) (lf 990893082486964236) (lf 6107586587) (lf 6107586587)) (lf 3244315)) (node (node (lf 14564139161) (lf 1117004865827602460) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 8486511182484352008250) (lf 14161600707) (lf 14161600707)) (node (lf 136904835916005) (lf 101165136543766) (lf 136904835916005) (lf 136904835916005)) (lf 3391845)) (node (node (lf 88859811120682653817520134) (lf 7600896314765679738910) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124496039062568972) (lf 9150621011627589025888) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 925807) (lf 990896383437815856) (lf 925807) (lf 925807)) (lf 783713199668314117))) (node (node (node (lf 1384581) (lf 112156226453511) (lf 1384581) (lf 1384581)) (node (lf 8781505959233624260750) (lf 136347495645228) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836757) (lf 138003474776124) (lf 14832836757) (lf 14832836757)) (lf 136904768684216)) (node (node (lf 1204243) (lf 837756396002066460) (lf 1204243) (lf 1204243)) (node (lf 103916399583387) (lf 112156226453558) (lf 103916399583387) (lf 103916399583387)) (node (lf 745503) (lf 82472901722126) (lf 745503) (lf 745503)) (lf 3408175)) (node (node (lf 33537051025429) (lf 125351037190172) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217821735768226848774) (lf 8855446073854818779212) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 8855486620552901755048) (lf 91269800181786) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3441009)) (node (node (lf 7046766629) (lf 8265069173412979130398) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898132620) (lf 1022425976460066828) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13577312605488510992464) (lf 990906279579484216) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 102263507337260)))) (node (node (node (node (lf 1597573) (lf 963865986829303854) (lf 1597573) (lf 1597573)) (node (lf 11745452195) (lf 9150611968144450551838) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 1022421578950361108) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 114361960628286) (lf 811091) (lf 811091))) (node (node (lf 13624369291) (lf 117656670388310) (lf 13624369291) (lf 13624369291)) (node (lf 1466515) (lf 1080959575597170734) (lf 1466515) (lf 1466515)) (node (lf 1108004270019068102) (lf 1044959922616074328) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3227913)) (node (node (lf 30238650343447) (lf 136347495268380) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638576148511) (lf 1080987063388209206) (lf 34638576148511) (lf 34638576148511)) (node (lf 107598678076771388835266596) (lf 114358739402766) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3350935)) (node (node (lf 10671546511) (lf 927828389891768350) (lf 10671546511) (lf 10671546511)) (node (lf 5973352521) (lf 1135024762163773526) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 990893084097576996) (lf 1958091) (lf 1958091)) (lf 3506557))) (node (node (node (lf 565253) (lf 8926216246) (lf 565253) (lf 565253)) (node (lf 90673421238057828838834188) (lf 112155286749228) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 123709085573321) (lf 1022431474957811738) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121131109) (lf 15571058792) (lf 8121131109) (lf 8121131109))) (node (node (lf 81605370723237347941498886) (lf 136347495645191) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 103366442385556) (lf 963865983809404974) (lf 103366442385556) (lf 103366442385556)) (node (lf 14564384921) (lf 82472767504396) (lf 14564384921) (lf 14564384921)) (lf 3227925)) (node (node (lf 3825410069) (lf 918836583665713180) (lf 3825410069) (lf 3825410069)) (node (lf 1564857) (lf 963872580879171642) (lf 1564857) (lf 1564857)) (node (lf 128108608413863) (lf 127553281785876) (lf 128108608413863) (lf 128108608413863)) (lf 3211609)) (node (node (lf 11476983971) (lf 8855220868584682405918) (lf 11476983971) (lf 11476983971)) (node (lf 6107553867) (lf 1080989262411497562) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 990895283255083046) (lf 8389501005) (lf 8389501005)) (lf 9060139036))) (node (node (node (lf 204817) (lf 1008908577555300357) (lf 204817) (lf 204817)) (node (lf 131403519221903) (lf 1135019264605519916) (lf 131403519221903) (lf 131403519221903)) (node (lf 1728595) (lf 1022418282294476848) (lf 1728595) (lf 1728595)) (lf 66528305946681)) (node (node (lf 5435957261) (lf 1080989263820882020) (lf 5435957261) (lf 5435957261)) (node (lf 16711622825) (lf 9150611976940543574062) (lf 16711622825) (lf 16711622825)) (node (lf 16980353229) (lf 990896381021896716) (lf 16980353229) (lf 16980353229)) (lf 3522845)) (node (node (lf 50031738724379) (lf 1026933971449659420) (lf 50031738724379) (lf 50031738724379)) (node (lf 11953832472922519257092) (lf 9298185936127558189114) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404841) (lf 7305766419586253045782) (lf 132506789404841) (lf 132506789404841)) (lf 3408231)) (node (node (lf 783718705347707014) (lf 8486340030305348829214) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 121510062301381) (lf 9298276029010826690656) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927727) (lf 108863462883376) (lf 7449927727) (lf 7449927727)) (lf 963857187447488519))) (node (node (node (lf 1646737) (lf 1117004866700378188) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 1080987063388209196) (lf 62125695688749) (lf 62125695688749)) (node (lf 120960776290452) (lf 1130522266477199422) (lf 120960776290452) (lf 120960776290452)) (lf 1711436585663037500)) (node (node (lf 10134659219) (lf 86867458637852) (lf 10134659219) (lf 10134659219)) (node (lf 9224227824150620029098) (lf 113255738097718) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843297) (lf 90169483231246) (lf 1843297) (lf 1843297)) (lf 3211569)) (node (node (lf 1279055281468424204) (lf 138546787336220) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 127007486189767) (lf 8265105228598277226574) (lf 127007486189767) (lf 127007486189767)) (node (lf 909421) (lf 101165404979226) (lf 909421) (lf 909421)) (lf 3391859)) (node (node (lf 11342766245) (lf 8265105202209998159902) (lf 11342766245) (lf 11342766245)) (node (lf 5436465223) (lf 138003474382860) (lf 5436465223) (lf 5436465223)) (node (lf 132507191877809) (lf 127555697705016) (lf 132507191877809) (lf 132507191877809)) (lf 117656804573228))))) (node (node (node (node (node (lf 155655) (lf 123154362794028) (lf 155655) (lf 155655)) (node (lf 12416524453) (lf 9298122870339612098590) (lf 12416524453) (lf 12416524453)) (node (lf 114912858300559) (lf 1022399588314824718) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587504) (lf 108864268189756) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1006739467) (lf 113258623877198) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914660876304) (lf 1135033558256893996) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 5973401671) (lf 1022431477910601798) (lf 5973401671) (lf 5973401671)) (lf 139105000063164)) (node (node (lf 14161207443) (lf 1116979577059786780) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 1035945568885194806) (lf 1548349) (lf 1548349)) (node (lf 15101272273) (lf 7010555459613533536270) (lf 15101272273) (lf 15101272273)) (lf 3522871)) (node (node (lf 2080595991) (lf 1135030259721961500) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 1026933971449757774) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 7674701303260138422298) (lf 909355) (lf 909355)) (lf 3408249))) (node (node (node (lf 1204363) (lf 1026916381478387758) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 9298239963929923944478) (lf 26941055131685) (lf 26941055131685)) (node (lf 62127843418185) (lf 124809334915092) (lf 62127843418185) (lf 62127843418185)) (node (lf 2023651) (lf 14765555780) (lf 2023651) (lf 2023651))) (node (node (lf 42334217805837) (lf 1026938371710943318) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416606357) (lf 8264979110216524578862) (lf 12416606357) (lf 12416606357)) (node (lf 1108003719927611542) (lf 15571116136) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3195149)) (node (node (lf 118207768879251) (lf 1008901980485435420) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638307647519) (lf 918836584605384762) (lf 34638307647519) (lf 34638307647519)) (node (lf 1062977070778040484) (lf 84672327663636) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162439)) (node (node (lf 1302681) (lf 1035914782559272990) (lf 1302681) (lf 1302681)) (node (lf 14564270279) (lf 9298167937122211463254) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 114360215797796) (lf 2056363) (lf 2056363)) (lf 3441023))) (node (node (node (lf 122887) (lf 123154362794038) (lf 122887) (lf 122887)) (node (lf 26941189316623) (lf 927843783054671916) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353741) (lf 15235055652) (lf 132506252353741) (lf 132506252353741)) (lf 8121147479)) (node (node (lf 113811198697611) (lf 1026943869403299936) (lf 113811198697611) (lf 113811198697611)) (node (lf 93696104730989123407855654) (lf 1008901980485795886) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 990882087370522636) (lf 15101272265) (lf 15101272265)) (lf 3211543)) (node (node (lf 12416393367) (lf 1026922976333217820) (lf 12416393367) (lf 12416393367)) (node (lf 104466222612656) (lf 1008908577555562554) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076870067985174806694) (lf 6936723451720333836310) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3440987)) (node (node (lf 15369281699) (lf 963857187447685150) (lf 15369281699) (lf 15369281699)) (node (lf 13893197963) (lf 1117024657037197402) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 990906278371524646) (lf 16175177933) (lf 16175177933)) (lf 8926216220))) (node (node (node (lf 1106053) (lf 1080966174076698682) (lf 1106053) (lf 1106053)) (node (lf 131403384938639) (lf 117653784674348) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134467) (lf 15235153968) (lf 14430134467) (lf 14430134467)) (lf 136905775456473)) (node (node (lf 14026940559) (lf 1135033558995271782) (lf 14026940559) (lf 14026940559)) (node (lf 11584834534455804051482) (lf 963872580610506806) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 6510272591) (lf 990910674673270796) (lf 6510272591) (lf 6510272591)) (lf 3227943)) (node (node (lf 102815008776331) (lf 117653784674332) (lf 102815008776331) (lf 102815008776331)) (node (lf 125907840344261) (lf 963882476483821644) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388457) (lf 990906277297782806) (lf 132506789388457) (lf 132506789388457)) (lf 3391851)) (node (node (lf 1384489) (lf 918821191442595870) (lf 1384489) (lf 1384489)) (node (lf 130306155323533) (lf 9298276032309361573990) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194287) (lf 127555160834096) (lf 16175194287) (lf 16175194287)) (lf 1026907585385365534)))) (node (node (node (node (lf 548875) (lf 136348368306220) (lf 548875) (lf 548875)) (node (lf 15637881001) (lf 1080950779504443422) (lf 15637881001) (lf 15637881001)) (node (lf 113813078204559) (lf 1044959917650018318) (lf 113813078204559) (lf 113813078204559)) (node (lf 1085497268139327664) (lf 1044956072446328892) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10403029131) (lf 1026933973664432206) (lf 10403029131) (lf 10403029131)) (node (lf 16174686377) (lf 918829986595913774) (lf 16174686377) (lf 16174686377)) (node (lf 119311441748167) (lf 15235334214) (lf 119311441748167) (lf 119311441748167)) (lf 3195139)) (node (node (lf 1220629) (lf 102258474057756) (lf 1220629) (lf 1220629)) (node (lf 68723570745373) (lf 125351037190198) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876195) (lf 990895281644470286) (lf 1876195) (lf 1876195)) (lf 3309881)) (node (node (lf 34636696838159) (lf 1080990361923141660) (lf 34636696838159) (lf 34636696838159)) (node (lf 4899528773) (lf 8855446074954330406990) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 114359544709146) (lf 1958125) (lf 1958125)) (lf 3187075))) (node (node (node (lf 1597587) (lf 1116988374025961518) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 963865983540641836) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 1022425977131155478) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056403) (lf 14765572166) (lf 2056403) (lf 2056403))) (node (node (lf 79174300680324) (lf 1135024762768031830) (lf 79174300680324) (lf 79174300680324)) (node (lf 12685090965) (lf 7600977388355065577518) (lf 12685090965) (lf 12685090965)) (node (lf 66526963769417) (lf 7010402336126691033100) (lf 66526963769417) (lf 66526963769417)) (lf 3211535)) (node (node (lf 963853893275631750) (lf 117653515976732) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12819325103) (lf 7896134307331279798330) (lf 12819325103) (lf 12819325103)) (node (lf 57731273252903) (lf 101165002326036) (lf 57731273252903) (lf 57731273252903)) (lf 3342663)) (node (node (lf 1843353) (lf 6862972508620426952734) (lf 1843353) (lf 1843353)) (node (lf 15638012101) (lf 9298276023513268551766) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 6936768496512700645414) (lf 7584194661) (lf 7584194661)) (lf 8925708295))) (node (node (node (lf 1171591) (lf 136347495350279) (lf 1171591) (lf 1171591)) (node (lf 91277957943850287122169870) (lf 1080966172666970156) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 132506252353681) (lf 1022421580158320678) (lf 132506252353681) (lf 132506252353681)) (lf 974903)) (node (node (lf 7600842263877932630150) (lf 1080987064797626464) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 66524279136281) (lf 1116988373153300526) (lf 66524279136281) (lf 66524279136281)) (node (lf 16711884953) (lf 91268860657676) (lf 16711884953) (lf 16711884953)) (lf 3326231)) (node (node (lf 14563877013) (lf 927853678659469340) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 1116994970223067194) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 96767089967126) (lf 66528037642343) (lf 66528037642343)) (lf 3318163)) (node (node (lf 56628540203047) (lf 1116979577059983390) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535388872717) (lf 8855464099248444571744) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135039063399366860) (lf 101166881374256) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 123154362794012))) (node (node (node (lf 1646727) (lf 1135009369739460666) (lf 1646727) (lf 1646727)) (node (lf 8781442908838841073806) (lf 123151745499180) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14564352149) (lf 1044959920468590648) (lf 14564352149) (lf 14564352149)) (lf 136905708339384)) (node (node (lf 1450129) (lf 86864371630108) (lf 1450129) (lf 1450129)) (node (lf 105016045559979) (lf 1080966172666970166) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107619407) (lf 127552744914956) (lf 6107619407) (lf 6107619407)) (lf 3375405)) (node (node (lf 102265185853578) (lf 1117010363385823260) (lf 102265185853578) (lf 102265185853578)) (node (lf 1630279) (lf 1035940071327088716) (lf 1630279) (lf 1630279)) (node (lf 136905372803241) (lf 127553416003606) (lf 136905372803241) (lf 136905372803241)) (lf 3285391)) (node (node (lf 7046766631) (lf 9298077834343338311710) (lf 7046766631) (lf 7046766631)) (node (lf 8707854109071898132676) (lf 1022408384273760268) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 990896383974686776) (lf 1974385) (lf 1974385)) (lf 95666571690028)))) (node (node (node (node (lf 1138821) (lf 95666571755566) (lf 1138821) (lf 1138821)) (node (lf 3959791659) (lf 8855446048566051340318) (lf 3959791659) (lf 3959791659)) (node (lf 1071971074416656526) (lf 1022408384810631188) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958515) (lf 107764890763326) (lf 958515) (lf 958515))) (node (node (lf 11476787339) (lf 1135020364721520718) (lf 11476787339) (lf 11476787339)) (node (lf 3959873587) (lf 1008901980485500974) (lf 3959873587) (lf 3959873587)) (node (lf 135804250415255) (lf 13959454800) (lf 135804250415255) (lf 135804250415255)) (lf 3383707)) (node (node (lf 1220755) (lf 6040158236) (lf 1220755) (lf 1220755)) (node (lf 2072765) (lf 138546787336246) (lf 2072765) (lf 2072765)) (node (lf 57731139018789) (lf 107761669537806) (lf 57731139018789) (lf 57731139018789)) (lf 3473723)) (node (node (lf 10671579287) (lf 1135043453861691420) (lf 10671579287) (lf 10671579287)) (node (lf 5436416069) (lf 1008923970718351446) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 91270471270436) (lf 1941675) (lf 1941675)) (lf 3416479))) (node (node (node (lf 106501) (lf 113258757996598) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651620) (lf 1116988373152940076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 123709085573325) (lf 16845553686) (lf 123709085573325) (lf 123709085573325)) (node (lf 1728691) (lf 127557308317776) (lf 1728691) (lf 1728691))) (node (node (lf 1171471) (lf 125353251864666) (lf 1171471) (lf 1171471)) (node (lf 103366442500244) (lf 927837186790375470) (lf 103366442500244) (lf 103366442500244)) (node (lf 15101272279) (lf 81373255860236) (lf 15101272279) (lf 15101272279)) (lf 3326223)) (node (node (lf 1677910037) (lf 131948911968284) (lf 1677910037) (lf 1677910037)) (node (lf 105015844126878) (lf 8855364999165921312826) (lf 105015844126878) (lf 105015844126878)) (node (lf 131407277777095) (lf 114359142055956) (lf 131407277777095) (lf 131407277777095)) (lf 3211601)) (node (node (lf 2886000675) (lf 783713202621235230) (lf 2886000675) (lf 2886000675)) (node (lf 1663051) (lf 1117015860944044122) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 990893084231794726) (lf 8389501029) (lf 8389501029)) (lf 86870478536732))) (node (node (node (lf 204807) (lf 927843786745823290) (lf 204807) (lf 204807)) (node (lf 105015240155303) (lf 1008918473160097836) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609906966672) (lf 1044959919260631078) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16577781975)) (node (node (lf 3288473615) (lf 1135030260326170720) (lf 3288473615) (lf 3288473615)) (node (lf 1515689) (lf 8855446057362144362542) (lf 1515689) (lf 1515689)) (node (lf 1558295504352788506) (lf 101164465455116) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277083)) (node (node (lf 1269787) (lf 963883575726948380) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 8855446063959214129210) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 128108608659657) (lf 7010609507207108591638) (lf 128108608659657) (lf 128108608659657)) (lf 3424613)) (node (node (lf 96218610196643) (lf 837756398149779486) (lf 96218610196643) (lf 96218610196643)) (node (lf 121510062301387) (lf 9298194964217533874272) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584211023) (lf 104465416306736) (lf 7584211023) (lf 7584211023)) (lf 918821190502694917))) (node (node (node (lf 1646725) (lf 1008918475643289676) (lf 1646725) (lf 1646725)) (node (lf 1450033) (lf 138546787336236) (lf 1450033) (lf 1450033)) (node (lf 14564237461) (lf 15235252284) (lf 14564237461) (lf 14564237461)) (lf 2072827)) (node (node (lf 1543675923) (lf 918821190502694940) (lf 1543675923) (lf 1543675923)) (node (lf 105015911276715) (lf 1008918473160097846) (lf 105015911276715) (lf 105015911276715)) (node (lf 712783) (lf 6493947546356924235790) (lf 712783) (lf 712783)) (lf 3457327)) (node (node (lf 33537051025421) (lf 126450683035676) (lf 33537051025421) (lf 33537051025421)) (node (lf 118210990497987) (lf 9150593979034708475980) (lf 118210990497987) (lf 118210990497987)) (node (lf 9150634525732254580904) (lf 990888685379911706) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457393)) (node (node (lf 3825606697) (lf 9150512888952648220702) (lf 3825606697) (lf 3825606697)) (node (lf 8707854107422429315212) (lf 1022431474018287628) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13577312605488510992432) (lf 114361557975096) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 112159112134700)))) (node (node (node (node (lf 1138823) (lf 95666437832750) (lf 1138823) (lf 1138823)) (node (lf 12550791339) (lf 9298185920734395400222) (lf 12550791339) (lf 12550791339)) (node (lf 53331750412365) (lf 1130511268542185492) (lf 53331750412365) (lf 53331750412365)) (node (lf 811059) (lf 118760007204926) (lf 811059) (lf 811059))) (node (node (lf 7453250302387237781643) (lf 117653784674311) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550824099) (lf 1116988373153005614) (lf 12550824099) (lf 12550824099)) (node (lf 972895731106496662) (lf 15235481688) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260681)) (node (node (lf 84022336846697872777953286) (lf 138546786959388) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4228341815) (lf 1117015860944044086) (lf 4228341815) (lf 4228341815)) (node (lf 130307766132933) (lf 118756785979406) (lf 130307766132933) (lf 130307766132933)) (lf 3547567)) (node (node (lf 12819095703) (lf 963857187447603230) (lf 12819095703) (lf 12819095703)) (node (lf 7047094345) (lf 8412724221582542372950) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 101166076067876) (lf 1958059) (lf 1958059)) (lf 3539325))) (node (node (node (lf 1155205) (lf 9060433974) (lf 1155205) (lf 1155205)) (node (lf 1433647) (lf 6040240172) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 1022435873004388378) (lf 132506252353743) (lf 132506252353743)) (lf 8389566565)) (node (node (lf 81605370723245044590043142) (lf 138547391594586) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 34638441930791) (lf 8265105211006091182126) (lf 34638441930791) (lf 34638441930791)) (node (lf 123709622509769) (lf 6125012663782550487052) (lf 123709622509769) (lf 123709622509769)) (lf 3277077)) (node (node (lf 5972893717) (lf 927843783054671900) (lf 5972893717) (lf 5972893717)) (node (lf 1564849) (lf 8265105217603160948794) (lf 1564849) (lf 1564849)) (node (lf 135805189808295) (lf 6936669408524805292054) (lf 135805189808295) (lf 135805189808295)) (lf 3227993)) (node (node (lf 12013854883) (lf 9297942726354516951070) (lf 12013854883) (lf 12013854883)) (node (lf 13893214411) (lf 1117018059967332442) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 103365233573926) (lf 8389500973) (lf 8389500973)) (lf 102263507337244))) (node (node (node (lf 335889) (lf 1008908580038639674) (lf 335889) (lf 335889)) (node (lf 105015105904807) (lf 963883575726948396) (lf 105015105904807) (lf 105015105904807)) (node (lf 6107619411) (lf 1022421580829409328) (lf 6107619411) (lf 6107619411)) (lf 66527500640313)) (node (node (lf 5436219409) (lf 1117018060839911524) (lf 5436219409) (lf 5436219409)) (node (lf 16711622809) (lf 8855473078959908634670) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295948) (lf 104463000387596) (lf 138553499295948) (lf 138553499295948)) (lf 3195173)) (node (node (lf 50031738740763) (lf 1035941170838618140) (lf 50031738740763) (lf 50031738740763)) (node (lf 112713432342723) (lf 9298239979323086733370) (lf 112713432342723) (lf 112713432342723)) (node (lf 136904835915977) (lf 7969849206241004863510) (lf 136904835915977) (lf 136904835915977)) (lf 3424615)) (node (node (lf 8486285992611741450374) (lf 8855274911780210950174) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306155323589) (lf 9298194966416557129828) (lf 130306155323589) (lf 130306155323589)) (node (lf 909391) (lf 990906279042613296) (lf 909391) (lf 909391)) (lf 963857190736281630))) (node (node (node (lf 1384601) (lf 1135019265209892940) (lf 1384601) (lf 1384601)) (node (lf 62125695672361) (lf 1117015860944044076) (lf 62125695672361) (lf 62125695672361)) (node (lf 118761350267028) (lf 124809335259198) (lf 118761350267028) (lf 118761350267028)) (lf 208915598835772)) (node (node (lf 10403094675) (lf 1008893184392282140) (lf 10403094675) (lf 10403094675)) (node (lf 9224227824150620029082) (lf 1008919572671742006) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510288977) (lf 6936723447322287325198) (lf 6510288977) (lf 6510288977)) (lf 3244337)) (node (node (lf 1279055281468375052) (lf 1026943867054456860) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 127008023060679) (lf 8412679181188222074958) (lf 127008023060679) (lf 127008023060679)) (node (lf 893027) (lf 7010609509406131847194) (lf 893027) (lf 893027)) (lf 3424627)) (node (node (lf 11879653543) (lf 8412679154799943008286) (lf 11879653543) (lf 11879653543)) (node (lf 44535523106831) (lf 1044959917515800588) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507057856721) (lf 7305766440476973973564) (lf 132507057856721) (lf 132507057856721)) (lf 8926216236))))) (node (node (node (node (node (lf 286727) (lf 125353251864620) (lf 286727) (lf 286727)) (node (lf 15637749925) (lf 1008893184392773662) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967751) (lf 1022408384407977998) (lf 131405666967751) (lf 131405666967751)) (node (lf 8892402629997261095088) (lf 114361826410556) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1812045835) (lf 113258758094926) (lf 1812045835) (lf 1812045835)) (node (lf 11879702697) (lf 1135039055815114796) (lf 11879702697) (lf 11879702697)) (node (lf 5973401623) (lf 1022435875957178438) (lf 5973401623) (lf 5973401623)) (lf 139104999932092)) (node (node (lf 12013756563) (lf 1134993975837704220) (lf 12013756563) (lf 12013756563)) (node (lf 33539064438813) (lf 1117010363385823286) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709823844560) (lf 990888684574605326) (lf 123709823844560) (lf 123709823844560)) (lf 3178809)) (node (node (lf 34636696870927) (lf 1035953265466703900) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 1080977167783510094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811051) (lf 7969849208440028119066) (lf 811051) (lf 811051)) (lf 3424633))) (node (node (node (lf 1335435) (lf 1080959575597105157) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 9298275992726942973982) (lf 26941055131661) (lf 26941055131661)) (node (lf 62128917192781) (lf 1044959918052671508) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023635) (lf 127556503011396) (lf 2023635) (lf 2023635))) (node (node (lf 80999653353768227677749252) (lf 1035945571099918422) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12685041813) (lf 8412553062806469427246) (lf 12685041813) (lf 12685041813)) (node (lf 1777753) (lf 16846225512) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 118208171532435) (lf 102258474139676) (lf 118208171532435) (lf 118208171532435)) (node (lf 4228309039) (lf 8265060181606887161914) (lf 4228309039) (lf 4228309039)) (node (lf 1044961022799544484) (lf 90169885884436) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3211591)) (node (node (lf 1302673) (lf 1116979577059901470) (lf 1302673) (lf 1302673)) (node (lf 15638012103) (lf 8855464093750886432854) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 118758262374436) (lf 1663147) (lf 1663147)) (lf 3473791))) (node (node (node (lf 188423) (lf 125353251864630) (lf 188423) (lf 188423)) (node (lf 34637904994319) (lf 963872580610506796) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085556881) (lf 16845668388) (lf 123709085556881) (lf 123709085556881)) (lf 8121147447)) (node (node (lf 113811198828687) (lf 1035951068523839584) (lf 113811198828687) (lf 113811198828687)) (node (lf 93696104730988573316399126) (lf 1026916379263713326) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 90169349013516) (lf 16711950553) (lf 16711950553)) (lf 3227927)) (node (node (lf 14563877015) (lf 1080966172666970140) (lf 14563877015) (lf 14563877015)) (node (lf 1597507) (lf 1026922976333479994) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 7305658333195195957270) (lf 1908841) (lf 1908841)) (lf 3473755)) (node (node (lf 15369314469) (lf 86867458834462) (lf 15369314469) (lf 15369314469)) (node (lf 1679437) (lf 1135039055815114842) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 114360350015526) (lf 16980484325) (lf 16980484325)) (lf 9060433948))) (node (node (node (lf 1187975) (lf 1116994971095728186) (lf 1187975) (lf 1187975)) (node (lf 131404458745999) (lf 1008923970718318636) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 16845766704) (lf 14430134419) (lf 14430134419)) (lf 136905775325369)) (node (node (lf 1187981) (lf 1135039056419192944) (lf 1187981) (lf 1187981)) (node (lf 11584834534455803985946) (lf 102260621656118) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 794711) (lf 8560262104693537964044) (lf 794711) (lf 794711)) (lf 3260711)) (node (node (lf 837756402512576650) (lf 1008923970718318620) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 15369576645) (lf 8265105227498765598796) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 114359276273686) (lf 136904835899593) (lf 136904835899593)) (lf 3441003)) (node (node (lf 2751782949) (lf 8486421095098641645598) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629957) (lf 9298276037806919712880) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 7010609525898806263864) (lf 16040911055) (lf 16040911055)) (lf 1035914782559158279)))) (node (node (node (node (lf 286739) (lf 138547391594540) (lf 286739) (lf 286739)) (node (lf 8560118009301034123428) (lf 1116979577060278302) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1071971074416656582) (lf 15234875406) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 974965) (lf 14765490236) (lf 974965) (lf 974965))) (node (node (lf 11476770955) (lf 1080977169192976462) (lf 11476770955) (lf 11476770955)) (node (lf 16174686353) (lf 927837185984872494) (lf 16174686353) (lf 16174686353)) (node (lf 119311441748119) (lf 16845946950) (lf 119311441748119) (lf 119311441748119)) (lf 3416479)) (node (node (lf 10182728842672787832836) (lf 112155286667292) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548475) (lf 126450683035702) (lf 1548475) (lf 1548475)) (node (lf 1892579) (lf 103363622961166) (lf 1892579) (lf 1892579)) (lf 3359035)) (node (node (lf 2080563215) (lf 1117019159478976540) (lf 2080563215) (lf 2080563215)) (node (lf 5436416071) (lf 9150593980134220103758) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 118757591285786) (lf 1941731) (lf 1941731)) (lf 3219847))) (node (node (node (lf 1597603) (lf 1135002772535476270) (lf 1597603) (lf 1597603)) (node (lf 33538393350157) (lf 95663551791148) (lf 33538393350157) (lf 33538393350157)) (node (lf 101553901283135817486237712) (lf 1022435872735952918) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056371) (lf 127556637229126) (lf 2056371) (lf 2056371))) (node (node (lf 918813498284261508) (lf 1135024762902249558) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416491669) (lf 918829987535618094) (lf 12416491669) (lf 12416491669)) (node (lf 12691792317210438467608) (lf 990869992742436876) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3244303)) (node (node (lf 963857191877664902) (lf 6040240156) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12819325087) (lf 927843783860142138) (lf 12819325087) (lf 12819325087)) (node (lf 108203214782563847118798918) (lf 103364025614356) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457357)) (node (node (lf 1843345) (lf 7527055295275178770462) (lf 1843345) (lf 1843345)) (node (lf 14564335817) (lf 1026943867054456922) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 990888686185218086) (lf 8389533805) (lf 8389533805)) (lf 123154228576263))) (node (node (node (lf 1237127) (lf 138547391594550) (lf 1237127) (lf 1237127)) (node (lf 91277957943849737030778894) (lf 1116994970222805036) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8855446076609906966728) (lf 1022425978204897318) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 7986798647)) (node (node (lf 7600842271574581174406) (lf 1117015861816655968) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1405154423445192728) (lf 1135002771931217966) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 136904298930377) (lf 990888684440387596) (lf 136904298930377) (lf 136904298930377)) (lf 3162395)) (node (node (lf 1515673) (lf 112156226453532) (lf 1515673) (lf 1515673)) (node (lf 13624713411) (lf 1135009369000984634) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642341) (lf 6936804516513626652694) (lf 66528037642341) (lf 66528037642341)) (lf 3408225)) (node (node (lf 88858040197222780681601030) (lf 1134993975837900830) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124497688531386436) (lf 9150612004428334268512) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1957999) (lf 990895283926171696) (lf 1957999) (lf 1957999)) (lf 125353251864604))) (node (node (node (lf 1187973) (lf 963882479369502796) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651726) (lf 125351037190188) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14832787605) (lf 15235219512) (lf 14832787605) (lf 14832787605)) (lf 136905708208312)) (node (node (lf 1712273) (lf 783713199668314140) (lf 1712273) (lf 1712273)) (node (lf 105016045559963) (lf 1116994970222805046) (lf 105016045559963) (lf 105016045559963)) (node (lf 745559) (lf 7010429358823966933006) (lf 745559) (lf 745559)) (lf 3457325)) (node (node (lf 102264984453258) (lf 1135024762163740700) (lf 102264984453258) (lf 102264984453258)) (node (lf 98530627489893313900199942) (lf 1080976068271882316) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9150666052579048063176) (lf 90170288537626) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3375473)) (node (node (lf 3288670245) (lf 7896134291938117009438) (lf 3288670245) (lf 3288670245)) (node (lf 8117504253868195217548) (lf 1022413881831981068) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129722499121) (lf 104465953177656) (lf 62129722499121) (lf 62129722499121)) (lf 8925921324)))) (node (node (node (node (lf 1204357) (lf 837765197128482862) (lf 1204357) (lf 1204357)) (node (lf 3959808043) (lf 9150593953745941037086) (lf 3959808043) (lf 3959808043)) (node (lf 1071971074416623758) (lf 1022413882368851988) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 974947) (lf 7969885257028256448574) (lf 974947) (lf 974947))) (node (node (lf 13624270987) (lf 1135020364855738446) (lf 13624270987) (lf 13624270987)) (node (lf 1532083) (lf 1026916379263418414) (lf 1532083) (lf 1532083)) (node (lf 118211661586583) (lf 15235416144) (lf 118211661586583) (lf 118211661586583)) (lf 3178761)) (node (node (lf 1253525) (lf 123151745122332) (lf 1253525) (lf 1253525)) (node (lf 1564735) (lf 1026943867054456886) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 108861181181966) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506491)) (node (node (lf 10671579279) (lf 86865042833438) (lf 10671579279) (lf 10671579279)) (node (lf 5973286981) (lf 1026938369496268886) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 990888686051000356) (lf 1958115) (lf 1958115)) (lf 3441021))) (node (node (node (lf 172037) (lf 117656670355510) (lf 172037) (lf 172037)) (node (lf 90673421184014633310388236) (lf 1135002771930857516) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 132505178595533) (lf 1130507970409906202) (lf 132505178595533) (lf 132505178595533)) (node (lf 1126035161941164210) (lf 14765719640) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 81604190059559036492267526) (lf 131950321729626) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 101167016476820) (lf 8265069182209072152622) (lf 101167016476820) (lf 101167016476820)) (node (lf 14564384969) (lf 6124994649384040972300) (lf 14564384969) (lf 14564384969)) (lf 3178773)) (node (node (lf 3825410071) (lf 136347495350300) (lf 3825410071) (lf 3825410071)) (node (lf 1564861) (lf 9150512904345811009594) (lf 1564861) (lf 1564861)) (node (lf 131407277777063) (lf 118757188632596) (lf 131407277777063) (lf 131407277777063)) (lf 3244369)) (node (node (lf 11208532131) (lf 8264925058224903012382) (lf 11208532131) (lf 11208532131)) (node (lf 5302231115) (lf 1135030259721961562) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 101166210285606) (lf 7315693645) (lf 7315693645)) (lf 95666571690012))) (node (node (node (lf 598023) (lf 102263507599418) (lf 598023) (lf 598023)) (node (lf 97318524477583) (lf 1080976068271767596) (lf 97318524477583) (lf 97318524477583)) (node (lf 8855446076609906933904) (lf 15235072038) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 136356019618006)) (node (node (lf 5435957263) (lf 1135030260460388448) (lf 5435957263) (lf 5435957263)) (node (lf 1515673) (lf 9150593962542034059310) (lf 1515673) (lf 1515673)) (node (lf 15101305037) (lf 990895281510252556) (lf 15101305037) (lf 15101305037)) (lf 3375389)) (node (node (lf 32437673631771) (lf 113255738097692) (lf 32437673631771) (lf 32437673631771)) (node (lf 1613893) (lf 9150593969139103825978) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 990895282181341206) (lf 136905372803303) (lf 136905372803303)) (lf 3457381)) (node (node (lf 127005338443943) (lf 8264979101420431556638) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082829) (lf 9150666047623862812768) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584210991) (lf 990899681972748336) (lf 7584210991) (lf 7584210991)) (lf 927828393717252126))) (node (node (node (lf 1253521) (lf 1026932874152804428) (lf 1253521) (lf 1253521)) (node (lf 26941189365801) (lf 1026943867054456876) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832672917) (lf 16845865020) (lf 14832672917) (lf 14832672917)) (lf 2056379)) (node (node (lf 1812111379) (lf 927828389891653660) (lf 1812111379) (lf 1812111379)) (node (lf 105015911276699) (lf 1135019264605519926) (lf 105015911276699) (lf 105015911276699)) (node (lf 712735) (lf 990876589946519566) (lf 712735) (lf 712735)) (lf 3522863)) (node (node (lf 33537050976269) (lf 131948912263196) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007083520195) (lf 9298276018015710412876) (lf 127007083520195) (lf 127007083520195)) (node (lf 9150666052579047833768) (lf 96767358402586) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3482023)) (node (node (lf 7046832169) (lf 9298086841542593069086) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898083468) (lf 1022435872064864268) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111225344864161882050265136) (lf 118759604551736) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 113258623778860)))) (node (node (node (node (lf 1204359) (lf 95666572050478) (lf 1204359) (lf 1204359)) (node (lf 11745452171) (lf 9150620975343705309214) (lf 11745452171) (lf 11745452171)) (node (lf 62127843434573) (lf 1022425976996937748) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 14765506622) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 117656804606038) (lf 1155085) (lf 1155085)) (node (lf 12550824083) (lf 1135002771930923054) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068054) (lf 16846094424) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3293449)) (node (node (lf 84023517438318590189256710) (lf 95661135872028) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 34638576082975) (lf 1135030259721961526) (lf 34638576082975) (lf 34638576082975)) (node (lf 128108474179749) (lf 14765113358) (lf 128108474179749) (lf 128108474179749)) (lf 3195205)) (node (node (lf 12819095695) (lf 86867458752542) (lf 12819095695) (lf 12819095695)) (node (lf 7047159881) (lf 8486511197877514797142) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 103365099356196) (lf 1859787) (lf 1859787)) (lf 3359103))) (node (node (node (lf 1220741) (lf 123151745204229) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 123151745204268) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178595473) (lf 15234973722) (lf 132505178595473) (lf 132505178595473)) (lf 2023543)) (node (node (lf 113810124972175) (lf 138547525812314) (lf 113810124972175) (lf 113810124972175)) (node (lf 34638441930775) (lf 8855401021365870575662) (lf 34638441930775) (lf 34638441930775)) (node (lf 136904298930391) (lf 6493947545257412608012) (lf 136904298930391) (lf 136904298930391)) (lf 3293461)) (node (node (lf 5973155865) (lf 963872580610506780) (lf 5973155865) (lf 5973155865)) (node (lf 1548473) (lf 8855401027962940342330) (lf 1548473) (lf 1548473)) (node (lf 9076870068535266394310) (lf 990876590483390486) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277145)) (node (node (lf 1351717) (lf 837756396002263070) (lf 1351717) (lf 1351717)) (node (lf 13758980291) (lf 1080990361923141722) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 990896382766727206) (lf 7315497005) (lf 7315497005)) (lf 102263641554972))) (node (node (node (lf 598033) (lf 1008908580172857402) (lf 598033) (lf 598033)) (node (lf 96218744414351) (lf 1008919572671741996) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761491) (lf 1022425978875985968) (lf 1761491) (lf 1761491)) (lf 13872496543863466164312)) (node (node (lf 9731956877) (lf 1135032459349426276) (lf 9731956877) (lf 9731956877)) (node (lf 1531963) (lf 9298194936729743179822) (lf 1531963) (lf 1531963)) (node (lf 6510305367) (lf 107761535320076) (lf 6510305367) (lf 6510305367)) (lf 3227941)) (node (node (lf 85231410240267290920763402) (lf 1080977167783411740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931139) (lf 9298276008120105762874) (lf 13758931139) (lf 13758931139)) (node (lf 136904835915945) (lf 990896381692985366) (lf 136904835915945) (lf 136904835915945)) (lf 3457383)) (node (node (lf 1035920284480454790) (lf 9150422816960100646942) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912724033677) (lf 9298240002412830916708) (lf 114912724033677) (lf 114912724033677)) (node (lf 909359) (lf 114361021104176) (lf 909359) (lf 909359)) (lf 86870344810526))) (node (node (node (lf 1646745) (lf 1135019265344110668) (lf 1646745) (lf 1646745)) (node (lf 62125695672337) (lf 1135030259721961516) (lf 62125695672337) (lf 62125695672337)) (node (lf 120960373522580) (lf 16845881406) (lf 120960373522580) (lf 120960373522580)) (lf 208915598770236)) (node (node (lf 12013707411) (lf 1026907583170199580) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150619963546) (lf 117653784674358) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 193520556769360) (lf 990883187016384526) (lf 193520556769360) (lf 193520556769360)) (lf 3309873)) (node (node (lf 1302559) (lf 1035951066443415580) (lf 1302559) (lf 1302559)) (node (lf 118211393151171) (lf 8486466157483194499150) (lf 118211393151171) (lf 118211393151171)) (node (lf 892971) (lf 103364428267546) (lf 892971) (lf 892971)) (lf 3539315)) (node (node (lf 12416524455) (lf 8486466131094915432478) (lf 12416524455) (lf 12416524455)) (node (lf 5436465167) (lf 15234859020) (lf 5436465167) (lf 5436465167)) (node (lf 132507057660081) (lf 104466221613116) (lf 132507057660081) (lf 132507057660081)) (lf 9060433964))))))
set_option maxRecDepth 524288 in
private def p27915 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16d433d4f378a1e3cda377c7770ddd3d1e2f186049e87178c21e84169e6f155c3288f369d2f178c21e86088f3f19ec74b879e9e6b0b8c781c6810e1d1236246863691c700fc0208f34912b3c0c2ab88e30bca0a2c304807100de00fc020807300ea3d0c16c82b71cea18a4138866f0a0a23540d880c709d222527a2c21706320b8a7a1c33b007e010419b82ba9e7f1eac75d48e39e06155c471882f0bb6151c0218c4711be142401f804105b20aec15b884f060a0c3c149864f039a203c435853104260c6479f4f418a623cfe78782e29e7b16743044f3b8dea1c5279cc5e3087a180a79bc5e10a813c0e78188950bc6180c21e88bd91aa138c45e4f0389d213d446a88ad0ca612fc3354eff8bca0a2c3024c478a1a1584291444d889a3c0c6238efe9e6b0b6415b4f338fee13c43fe4c478c02311a798c4b90935311e01f80430c5a3cbc62387fd09c6200a623c03d008230023abc7770ead30066338c47045a300277fc44d007e00f4021862d0b460fc47978eff10e2138c43a4eff807a010c77f4f2f898e11f277fcc9919060f346004ef5808a02e419580ba907b1764297469b8f021a6c031443188623bd4031444d8c463bfc781856d0b321134304883d1e491b7603186dd03853cb63aa87890f2d3cae0a280829e4b3c2c784866e8e731ce4361c78d0d853c260a78f08907b16642d1804d00a6104c41e86691e4a3cb4795477b8f2a1dec3104f2d9932323c1fe8c109e5718b402780530c4612844418c9f0912323a792c04f186920f62d1804d0b32014c209804f107a30d479282c118e13c960288c58907b20f42788834889b3c0c77f844d0c463c94337860105ba327c633862d0c4616942cc804f009a01440298c35182231641368c8f09420914244881a9e531cec35cc78f0d711136226844909ba328a792cf25089a10fc25c8f1c9e4f1bfc3a686b29e4b19a4300856d099a020c2cc804d0b4a0144136804f18e2319c61a8c1118b20b0412288149e4703d408f4f1d9e3a3c8627184ef09e22dea78ecf1d1e3f2e0c27a8b949e3b139c2748b789e37051c0944f198e121bf2786cf0d176d3c5e1c384189e2b11340414f13863a0c9c5554f059e0a2bc2788c7a50e071e24381477d8f121df4310473d8f021cf2355c78d0d553c3e77287148e6b1cd4352c78f0d493c362778ba49e170544784c0ed01053c1e18e8f0586422a7a781c6231e030b643364eff8c4616642b58603075e19aa77ec0ef01053bee2718b969df3133433748c59186231404146dd8dba1a62380c7110e011a76031869d0e7d3bd677a869a9def1cf477ac7810e6d1b7e3c086de9de70394041416d82a6020a0b5c16d004a05aa778c28f051a020a777c5e504dd3bb60f781c29dd70d4c1a684788433085410c81c29d3319d474c4ee982a6082407880829ce7056c7394ee78e3a1c62772c7770ebd3a7e18e8e9e9dc70a5418d82e28f3f1e7c387868b0c320b8a770ce690f211d3e3ca874e9dbf024c0b446858b861a1276ec43708253b6e1d680828d9f1e343674ed98d3a018a384c7810e113b5e10385768e1b1d343864ed58a7615d2769c5e50c111da63b4858a9da31794135468f8d1e1e4a767c677043a0cb417f4ecd843a16a2765c0c708293b261b483ec9d8f18d423d47438f421d0a762c07b00fe06c2758c46108c600c2251c6771d611276251862709393b0e2ef864d064e1a2a760c3c5078600c275fc6791d7b1bdc75dc6490bb21a2a299c50b0a651d9628785e7070219542a24763840207ec29247498a1e144c0ee46958d2a1d8c2c546f38b16092c3b287950de51a4634887489d730f041df80309d6f00b40b44eb58eba1e92759c5110a2600c2758c32f06051cbe3bb872e9d5f1a543cf868a9d5b18f433d4eab8bea1e4c3ca87709d5315c43b74ea78ba61a2a752c1bd03c53a8e063821d066609ba37bce970f3d1a4e34986f68ebb1e243ae4ea1842609ec1254e419c82162a74fc29505c53a7610b829505d53a6e20d85f29d3313643414e978f421e4237ac7770de93a560ed85e903bd3a4e02881db0bd239da34ec76d0d393a461a683849d1f014429b825903b93a3614b82fa829700fc0a580829cfb14ec1d38e7c9d1706dc0e44e8980a60d441de83829d0f1434288836a9d0b0e841d183ec9d07179c1de85a89cfb014473e4e8180a207fc0414e7f83ea0b3a000c00b000207c40e14e7983de002c000822b038639e41404e7d83be00bc1c34e7b80a60e9c04140ad807a02b273cc6fb0dbb1e3c36e4e7580a239d273bc1fb00a206dc0ef4e7583be00640414003801a000c000806306de1a5c392c78d0e49110622080828d031a543c886809ce70ba430f84d49ce319d42e3868485bb0b6c16e80829cdf0ec40414bbf89c62efa736c5eb083139ae32984c1093539a63d0870e9ccf0a5432682eb08ab3934345444f889e01ec22a4e6586fe00c2731c0c704dd08ee2df823a9cc319dc188832f0d0a165417d4e5f852e0ae272ec50d0a45396e36387810d5d396619181571caf0c1c10a82e69cab0b6415a4e53875619aa728c15d05d51a1e33a86869c9f14341b485289c9b1e8c388c7950e2108ee052823a9c9719d43424e49875a15da723c6ab0f1a1cca722c5df04261a2c721c58b0f4639063ca87649c7f0a541744e3d853a077a2b8c7a10f3d15be2b780810ae1) (ReplayFast.packedGroup 6 0x3f860a081289fbf0a5c1804fdd9d6a218a2a0c6550a813f6e14b82fc9fb3088c17f4fd7843a3e927eac69b0d5d3f4e1a6847c9fa307346e14fcf8c723c227e6c29505c93f2e0a3812e9f93039c1f84fc783fe07827e2c07900fa06c27e1c07b06d53f0622f847a9f7f0d7c23c4fbd80ee11627ddc29705693ee6177816a9f6f050c0944fb58bd616a27d9c2970c6d3ec63d1868f0cf13ebe2da863d0cf13eb611082231d613eae04780ac9f531b640bd4fa78702103a7d2c30f1d193de61968f789f471bdc33d4fa18bd214fa7cfc67b1dc20b927cec45f08f13e6e09484a09f33342c690865d1a393e5e10081da9397272c2798b109f2b16342c9840e9f270db4207471b86b61c6c0314f918e561e0a291c5670a450d962e483651cb93e3e10e82729f1b0b241594f8b8b8e39727c4c09301913e1e265866e9f0b1a3c3c24f83828a04a27c0c1af05b93dfe10685729efb18ec2a586609ef709bc138821b03bd3de610e82fa9eef1a6437f82829eeb16f433d4f7382423dc6361868c9d9310d41de85c909ae3b227b4c5c91d913d5e04980ca9e4710d41de840e9e2f131c339428985120a1c0414f098b7619e2776c5c906d23972750c3111ce13a762e38e989ce73b841734e678b96136c341483d81de06c23d0c20b0ae51e560808128850b1a6437f82848f1f12a432f478d841615da208c59b08211e261a683868f0f01347b44781803a3c5a3bfc3b91ce5148e28685228eef0c7473347758a163d5a3b6c0471e451dae285883c8ed308247844219807208623b3c0391dd91d662eb8ea08ea70c6474e45178a12145a297c50b0a5d070e01c81c286b700ec1ad40ab806a02aa053c035014d02a601a80a88243011c090411f808e047a091c04702450476023811c822300dc08840b7808a02da05dc045017502e602280b8817b011405e41d1809207420e9c04903a5073e02481ce822700dc089410f806e043a1b8c04b06e10dbe025836e86e7012c1b945318a1614c23a8c7950ea51cae3d087588dcf1db437346a98eda1aa2358c76d0d611ca63b6872a8e431e0439046e58f021b92363c7810d8d1aee3c086ba8e3b1e0439447058e3a1c12378c71d0de11b6e38e86da8e631d4439846d98ea21b623aac7770ed11d363bb87748e831e243c347238f121d5238dc71b0e451cb638d87408e3f1c6c39646ff8e9a1bfa374c74d0dd1004e3c780128dc71e3c38f46d18f1e1b42350c78d0dc518863bf86208b171dac2c5469f8ece162a031c6a100c51a6634f80628d2f1a64031468d8d2e018a009c68d0025146628485188a37142428d435180a60d42756c5111d593c6e0278f1a9ceb10dc73a47b98b8a1ee2226c67508991a1633a86849d4b01447524e8f83fa3a3a749c1fb1d253a560288e949edf03a405647638a1a1d8a748c0531d213a8e2f58ea29d1b19dc7464e8b83f63a2a73ec2011cf93db604680ac83b701440ed41dd80a207720efc05103bd078e02881e2870f014c1c3438580a60e121c1c05307050e26029838883c301440f041c98082072271ec0511c790c0e33b8302816300f405843558a220d52066c04d0199151628785448257013c095412d809e04b2098c04f026104be027812e819f013406740c9809a0322065c04d019502be01e80ae816700f40594129809e04a2292c50d0a49149e28685268a87143c2a145418a1e150229fc50f0a7d0dae021836a85f719dc17d42fd8cee0bf217fc67705fd0c0633b83008a53143429446898cea1a22341c6750d05100e0268402988f1704623474980a21d22743c0431d0d331e117822b198d3dae2da863d1d7d3da606480951ecf025c2d44f6588e2378a7b1cde51bc219746e64353870e14441a986369ec318dc0858f5a9ebf168411182210c6e3d76232846700613d6e2d0859f013a3aca7abc5d90a61100e07284051ead0d46201835107093d66312866a9eaf025c0654f558ac219aa7a8cf5109d6138c5084f51976e13cc50c4f4f80a612727a6cd13048a370a729ce5309d2139c5c04e53972213d45d245239ca6148a781cf3f1e053d2632984b90cdd2b7e2ef85d915bd3c5e01483c51e2d3d0622f847c9e7f13a479bc4e317153c0e5c884f1176d3af61e280c301393ab61d283ab06a939d62f18895877a1052404c01d003e05a23dcc5e3086e182238cc4cb0cd51c3e2f1843f0c110196020803f00ca0c14340c2d90575019603a807300de01c4032828b0bca182477f85570d0222540218c4705b2238c14986290cde1c3c3dc8861108e236410a831d1d3e1c6438e8f3e8f7316f440482151cea3a7c17487b902b620ea73ac63d1e05202603a807300de01c4340850510ba138c42b470f8086311c40487f3100e1fbc31e831d1d7a010c6238f49100d1a0614585e5043a0cb473a826a80cb22540218c47007e019400c804100e63d3416c88e305760a4c31481db060a19b479b85470e1e1d7c3408321063a204a3afc7ef0fd60c643f9470f9e8216f4340821505c61c3c38a87a10eee1e443af8f4f1d5a20927a7cead108e2364431c50b0bb6193c7a846818b7a218440b883310c6142431e81cd0bb6193c29886810eb13d0640487ef0fd61fcc28585db0c9e073410b8f408f2718f410b874f86423d3a27fc4ff0e9e1e4a7a9c2151e693d460e685309e9f177c3cf4f4d852e238a7a5c63d1e93)) (q (ReplayFast.packedGroup 6 0x1b2408f50db91763292606c245181941de2d690769177143428788ba8d07140c341498d823e1ce425748bb917626344c3c54d0a9e261a86ac0d31db1410635580b69e433c7c5e5854f17a13c7e2a5854d17993c463128631093d3b566528c9d0cba31ba4c6c50d0a1e26264c6854b13113a1e287851303bd26467338e86931f0f6c470c3a906d522ee286850f1127262c4c88549131d21a61d480eb07be1162426c7a30e220b923d8c97f0a9226023d6c0eb08a11b067908f1e8d3b174c320868a8a7b13bc2718b3c89632cec2738b4485270e9c76a4005808e001467941458d3a12ba02bc58d0b2a09ba02ac147208100160248d010096345c08c8c11181e001402a8493092e347414981bd052e015c0ef820103fe3484685865d109a21a4470864d063a0b1c7888eba80af012c68b8055009234042498d1d000a14ec1c08d2100ae07fc685865d112613c445d40578096345c6078c1100aa126483881430252124c3d68d0b034e1ec202ac14321aa0124680804b1a2e3044607853c800b43540248d010096345c00280551822303c32c90db19e20444360872d00ae39f429e8145028e19ca02bc04b1a2e015402b8483092612c468e50db81f605040968497054a3d2286ad0d50096345c1d283a100fe11f422f84630259435603f804b1a2e304460780fb21b6342c15290d4a1b7012c68b83a5010201fc03d87b09dab080476a453d825a00b4838853d070d1eb60248d010286012c68b8c11181e126424b9071037a04a40ef819506fa33e40d3833f054a3a046878cf102e61eb23d8c0491a02012c68b8c11181e1ec40ef802b037a435624b812c8f6334740248d010096345c0278c11181e14ec29e90d51a4241c432e812d0f620df40414497892e126431b50d983fe077a86bc0fb028204b286ac53b0a7a19aa6d6c2491b59434e14e822105f543462a28f970a7d433e29482071cb92ab621384211559422e31d908a9f9303bc7e450cd8b8a1124865c0e707e50d762e2844306ba0fc2864c0e11f11431e86384f909d226da863c9b109d62ada862c04f009a068a861c60b068619ca860c2dd010615b433950bf8c9a1a2a85ec6551ebd42ee2878655216942e635886d4a16f0c4c72550b588be18da306cef10c1718342c6860aa167171422286029f0b19e47c2865ea1630e047fc90a9094a151478d8201215f00ac0ed50ad86da106c20750ab828a04ba853c72b0f2141fe3cc874d0be5248e491907f214e2492854c3810caa126a853c4f3035623ba852c54f0cbd428e26d86889d07143c74150a186ae145a84fc7a50e82197a053c0d90502029c35286faa113422432f509d8d161614171509b8cc21d043b950999df61a2a3bcc5530ce11cc63988778a12f0c5434350958ba616c421385f2a1270da462350778ba619042a790770d1542461af8354a11f1e9c3d287571f1b1d0428c8661037e3e32846c6290565420e2d7867ea103420c3d34a2f860a19fa516d0810b5e19fc33c830d0c7228d451884c71fca28b42778a2e8ea31d443b8502fa05e1e92845c54f0a2d42263a88784a10f0c2c33f50858a92145a841c74d0be942062d7867f20fe0c342718a2ea0ff138c491507d8b5e19e283dc4e3154540b6273902ca0f30da423f4f5f8cee3d7a83bcea90be52efe5df8bd08e0b218c0e687610e0a0b1a032c56d00ca020a83ac44f08b2039420c502181de14140d850078cca18da092c02b004a04948104e89870e0e0c7449006a0e704b4838c105020618da837c08b01be02b2836c36f0d6b1c7c35a506b8bd209aa834c02b03363eda833c0f502210fde2c6859b07e10fbe1fb859307dd0f661f583d90b511bae14e822106011afe08782cf0e1a1afa0e8c52d03a20dcc38f86eaa0cb14741ee836aa0c716542d383f2a0c300ac013816ea0930eb42e29048a0bf17042ba44178e3e1b32208c411082d417603e84d0a0b703c422c505980ee134282bc0eb08ad415608e800f039d414e2c6859b07e541462458d68957705442684ab39566137c2728ab495672aec2708ab2a09f020403c84569d5719a42bb43e58b5e3aaa1ebc3d707ca16a2826c4d10ca218da235c46b0c6d412e01480aea09314741b54107820e18da823c0f5021d41160fd81daa087147c2bc5041892604b281fc08d015d40f604c8168a077021405c80a90d4a1ab2804c10f2012047a81cc085017540de04580df019540d630b861d20671a2c726ce4d05c539967ae90210936049c7324eab9d5619e2818cec1200d3b6e0218eda983b00dc01d8c1ca05f1d04330502d89c62aea815ceb108f940a627384ef175d409e2bd868aa04b3cb428b5023811202e2810cf5d093d407e3248ebb1d6a1daa80ec6290c6a127a80dc10b00611e261d087889df71d043d24b9d9df62e7280cc30d202f16f433f50158dee19fa809c0e7016540460a1812ea01f37fc19d8deaa01b0384067500b821e402635c86c4a00f179c2d4500581be02ca801c1f31db1400631c867c9fff0ee41e94ffd8bbe2b5239ac73501552cd62dd867e96532cd420e8b289ff706fc1ab85289ff3179c32a83810a7d3fde1d985789feb03b40d84ff3862a392a7afc2971ebe3a327f8c2f10c6d3fbe76085a89fdb12fc7f24feb877a3e9e2f38fa69fd316f433c4add8bbe2b727f3c6511fc53f5e1968fd69fcb194c7f1c2d90cdd) (ReplayFast.packedGroup 6 0x45f48eb51f38b8e14a28f8c043008214a28f7c0531eba125c08551ed873a1a6a8f5c6510a7d47a602880530a891b9e0e786e70d91472e2e891caa3cf1b440af51e587720f428f1ca73178247860e68758a3bf06dc0ee45318ba215343218530a3bb03dc08751db8a9a190c3305163a2c61dba2c4c4d50b120b9a8ecc5eb081d475e083816ea3ab01fc03e8578a3a7422c3a8c7510be547261de91c8a3a3055c0ae897aa39f10d48e6c3bd07e5472e2a685f4a39310d420a4be7843a0bfa5efcbe717be152c5f14be58a9e2f928e3ca21139e07344de51c5877213528e1d10f015d470607480b287db16342cd83eca37f175c2fa4eb780523ada8dec33323711cae395876e9eaf09ac13485eb1ead3b2e86785771cb91d8e3b18e498a4a392429447478bd63b2a2c5c3b90b161d5477387470efd46ee04680b08d2b1a543b751b9843a3a328dbc0bf082142ae04a8300825703ec095412fa15604bc0a082b49dc7161434544478b6a18f428c4441888e1102770c67b1dc23b8a8dad1a90dd540be2a7902f0d3942062e985ad0d3a153c84051b38a96218a8d4c027005605a284dd09b0be93bee77d869c8de31bc43ce4fa39f461a2a78ac44b1e29466e105919a80cb15ac032504d8a1e4132818c50f20613ec62d78fb0a30f16bc8d45111871a4442897c137225d1afe09d86be83a30e4c0e8435380a60d4a22ac64d08a90b4609f82d0a28b0e7c8c351078302451229ec089220d12c629e84b0824b01c40924fe181f63f82382c64f0e0940d62c0903485c70a5417150bf8ba642fa8d0c14723410d960208364822704ec0894701809e1c028a5c0d72295442606b91088a6f080429b50ff827243fa81dc0d3207540860a49020a36304e48334eab841a3aaa7bec6431ef9468e0a391a2a283081c8a0518f874e463a832c3b120c914d61d38534a2eb0ea48ba511b82a2446a815c1152055410e1039042a21b0eb4886513f840244fa88ac50522290d761df835ca11716b4845503981a640e28d7c20303911dd632487748edb04d43b6476b8c921daa8d6c0d50506410682086f8a333037c8cc4005808a0012066c0df0199428e2e590a286a30e8c1a8444d8b221132749c1b71d253a461d08e909d17010474551ab8bd6031c1394455863a115474f42e3842a0c741714e438a16390c75d4fb19f6242fa8bbc29b22ed46a67d190be9e5304f479451a78af615fc819416d841205b2825d04b06d546961058578a347125409651a1891e04b28cfc39b01ba1a328cec0eb0165466e7788576a2830eb48a05199811640dc2f580c885a319741685197810201fc0ed802b0259465602381390d35464e72e81c8a323087c1328f66a31f14ec1c2518d87fe063c05e518b8bc6181c8c4c5930829461e0fc9185827e1a6a1b2c3651d15460e0748f6c9c8f391c2164e8f804e3a3c88751818b3a169c20c517f81d60f8c81f4e6f841639ba8bec09b013216a28bdc0ef08b114d629a84070709451e0759146a2f31d8c0ef5177853200c28bac3dd0a420daa8b9c02f039141160db9044a2e30394228516f8bc60ef48b6c5c50b513bf62dd83b9079d1c060a18efc858f0a54163870105c53ece33b8fb2a2d70a6414d8ec084a7094c0718786a2d30edc1e751678c4e19ba8b2c5110a1e18c4312849b07460e128a2d10501f2451282cc6ab0d8602e4004811c84e301ec82c426984e2167413451638a16174434a51618612250a28dc7990eae146a842c5ad2109457e0708f56a2bb0a2c777515b81ce3db28acc5c50416180476d83eca2af085c3bb5155815a0fba8a9c6270cd544760b086cf0d6d402e07a900aa08f0e541a483fb22391cfe09a904689673b6439f84b28213170429241078212041a8a8c08522a1393e2e48e4ea2a3034c0545135869244d28a7c03b072a3b628a6c3a50105452e04491089e3f3c7c5df514981c244628a3c3df015d40ae012801f002e00ac81551459cb604728a1c1510e6914de29b81dd0bca15da8a0c51f0ae944fe29d81dea27b0e9c1c3513b87d202ba89cc0e7015944de06d83cd015144d61c7836ea26708340415131826e07e4897c11d225b0b44875c70d0d95402e09a900b21d544ae2c98418a253034c1e683ff2075449e04280d3017144962b085c10c09448e838812aa2430e941c1511f820204b288ec48b06dd1cce1038e7a8e4310b439b87330e421aac1ad800d0171446e1d7850509a1446600b801f0105445e00a801d01050a8e1518636a22b0ebc0778450869f0d3c1b551138ca619441c3511180960d2438d510f811e02442d4510d8a3e0daa885c249016d44261fe80b8a20f060412280b6a20b060481150e7806e439a26cc4d90d0d440e47b84f111f5440622f84a48e6b00f40738082885f0e5406b83cd010a1cd42174405880a102c2d44f39871a0d241b7835b0dc61c9a12dc5c11e71094e129825b0b5143fe244811ea1fb01f403f853b0aed43a60f590e8a0870eb482146998d3243ee38682cea00700e409c8047073e400a794c10f1e5212ba87cc2bf059d43de22f84b908f939be0788e6ea1eb00ec1cb8ed8a1e7022405b50f181263aca3d8c7b112f943be09d810ea1db04d4875c0f5023943a615e82cea1cf3b6435e810ea1cb037c04580c8a1c73b6432e870b05a5438626d836aa1bf039404583e3015d033604580cca1bb))) (q (q (ReplayFast.packedGroup 6 0x2f549328b9086970bac10c83d306960baa1e9c1ab09e626a21a5c219063a0a5410a81ab06961e8c388924b1ca2241a1a5c31d1d7613c427784f3140a27dc9338a2085d708645db82190f5606ac50882df24b10b36784857d09a61e442b88e6905d50b2e18492688477166c1fa42198696138c10c834b063a08ec34e87a50e821eac26c90a30c8e1f2c3e489510596490c4be42cb86961eac85184d9043225441dc823b0b620c7434e87a30e221e9c3a6872f0ba60a542e384ef12ce487c2f985f5083e256448b85d3042a09ec7288e43124a23f4932897e84330d2c18e823b0d3a1e8c38887a50e821e9c3ab85d30f56191c14a815b09c6492c3bb857f0b0e0f4c31d902f0a9e41dc79b877b059a0b2c28c839b08ba0864257872d0dc10f4e26c8e7114ed0d2e18e823b0d3a1e9c3a6872f0ba61eac26c90a3069625c44a785b1084e17cc83b85470a9a25cc4ba85c71cba0d5c8b489571ff2139c4b2434b863a08ec34e87a70eae1eac85183d30b06116c83b908b084e00ec439834a8b071eac738445b87a60c7411d869d0f4e1d342e987ab21462dac2d884270be6151c2a68bb909d2497a1e9c31d04761a743d1871124961eac26c8a6c84771eac26c868507a608ec271898084770f4c3d584d90d0a428c2718b7304762f3453d85b70c760a54323831d09c6085418384f10e2611542778621171a129c2ec8ba108b642a45e8423b8f56428c26c868516e6171c11d8a7a87a71eac342871b1ce22eea11dc21524960c1c2df80a508aa1c542c1872f0dde0f4c7fd823a8e371eac34290a316de25dc26c8bb314e216dc10a924b060e029438984550e2a160c39784fd07a10d2e18e869d0f4e1d5c3d28647052a142431d9081205e41dc845877d01ba0b34165842b06961c6a92fcb851ff2139c5cb52438c7640bc83b8f3709de0b341659227884a10a40a250a582ae283279bc63b21491c4e31d8647042a492c18380a508aa1c5438985830e5e1bbc3a083d30476145432f4be3822e020a561c35708fd2a1625a85068f570c143d59269062a2a142718a74950b0c143d592690c8e0a5481984fb062a085422a85d90bba139c2718f371ea22e6c567926517851eae18a83050c8e49a43d58305052a40cc56c8a7f042a11542ec85dd17aa2e445db8f5109de0cc49218ba4923b13dc5cd47ab860a49a418a8be314ea1eac0ae81ab13511eae18a830524d224745f18a750c8e0a54819831d05ca3b9c27787ab0d3a1a2c75d85cf24be2b0c22f84b521522a125f1c91d060a49a418a821508aa17645f1922724bf13cc2778a2124ce2812913c305042a11542ec92690c8e0a548198315159e497c5e18a11051610f427b8e971736164c7d34be3860a085422a85d90ba6173c48e92690c8e0a54819831524da13bc561845f096a42a456f8be3018e0cc4145805724792b0e5619227175549b6182821508aa173c9348647052a40cc18a8acf24be489e0638331051610f402b8608923b0c143239269062a489c18e8a630bba1a2c3d187111239489e1829269062a085422a85dd171613cc0d589f6923b0c141719227123949ae24f86551d2149a632386391d3d499e22f84b5215149961989242a4c7109c83b51c582b64712930c3810949497e53a8bc724bb085492e5227863a3f34171815b14e93a7e14a831d234e19ec74f9226a4bb174c22a525b8b26166c3024fa99f521c5a771c65506fa126a175cee305d514fe2ac86550bc20df429f525992f605fc0ab816b1afe0c1c53a525794ea492c4bd51578bbe455a92ac5a504dd494e32a849ea44f469c7d14e9f8f2216147348e9ea43f16c42a3854d243e397420f835722d1409e8d38fa30b0a3cd2098c10302613b861848ee08b031784913457da04e15f42c08eaf0cf1474e2a791d2a30f174c8c3437f86fe0d52928c14f0361493e7eb8ac4a49b0c9c81a524b860e0b8a381c21508a90b160e687130e060b12924c4ef14cd491e0158166a48b1534323875d0e8214c415e8660a487031c91f4f0f8f321e5c77287411e1d49068388130a47f17ac7fc83811cda460420883bd04de0ec4145905a9e1f476c15e85308ea71d4c7878862a47b3bfc91dc26904023dea913c5c1244d48e62e98fb0a113153c844908aa16f0c4c7468595216d48de10081e0a46b073429850278ef61df43d18797204d48ce2a6852ea463143c2b78ca4a45f0e8c22c522d85163b4a819c3210bbe085c819484d82ae0c8c426868aa45709ec8405229818e17ac3a385a704dd489e2a88604a44b0a2c1344237837e08da911c5c11cb9409e8138678a443152c3ba521f92b23fe44bf45338bb214ca3a7c309042a16f43a74e7389de27ea33ece730cf948762a78bcaa4370384065521983fa0a42770c2151dc10506020803f057104ae0a0812aa42f0e0432a85e721a148562ef8fa28de7142c2ed81cd0de5484e2a88ff8a423031c134520f89ee2e52906c1cd0a65482e2f184370c0d48260638e74a06b177c3454f918ba616bc7d14eaf9d5e1e42310cf910c421df477387a521393e462c390349707152c7be8f910ee927ce4f984f909e62e0a4f9ca0709e227ca766c5e51d99481e2788b30a40b021406980aaa4070e9c24e520189e222228ffcd0f031e35628fec2f30b5147ee2a88606a39b171421b91cca3f310dc8fbc3bd07e13dc67b8811ea3eb) (ReplayFast.packedGroup 6 0x33ac68f83ff0be208b421752579bbe36941168ce2a31316348c45213897219aa8f2c5bb0c72153483f8f08a38b15ac2b68082a257163489551699a3610047144fb58c723ed242cc4e310b13b762f18053009a0ef476e514d99c636340b88d34a1630e941d7840ea13b1d1c327871aa10f155c8f5473380821cca7f7c3a500aa124c01683829f53137470f4f899f12139c2778bb29f132e842718b989e77013c02984a49123224444780309d6b10d41f74eaf854a42ea726c053229938fe1de835f06fd2f6e27184eb141d2f5e14b8fee978b0c1c0528fa91cad2ed65e284e314452dd618a84d894472dd451184f31789092e2ed824a96eb06ac0d04b57861208541908b1d8bbe1e7a53ec31109b1260e2de830d0cf51c5e0648f891fb11a4675d8eb50ee9193e1d18386834306845da42c58c9e0b120d0c1a116ae2c745ed869114fa0c144c1815b0e2e1b647338b75014a05ea348cb1d17b6428c3428b7517ae174c2d8898303422d5c38b8691238a186c53e8215060e162a5e9c3c5018610625e7c7910cfd2c7653e8983163a06845ab815b0b7a0c2410a8e3f1dce1e7433f4ba38a1e14342ba4b8f8b764792310c2a908fd15ee2bd85bd14f915ee0d08b5722d215ea2c2d2570f2115ee0d08b5721623abc5eb81a116ae16142ec857b0bba2f4c5c78b1d052a1934310863d179e484c93c458597461e442b885850d151e7e3cf8f3b0c2a393279dc68b0c1e1e7a757cb1d0ba616bc0d08b57063a193434587a30d1e2e8e4c181a1210e2d5a56bc30905c51ea618e90be8e2f06845ab90b10e2e2f5c3d485851d4d285e2d7867a91a3193484e471794fa2ed42e18bdb03422d5c4c183090b7a085438b879b02b619ec30a82e884970c6432381cd1e76092a0d0c1a1061e0a5c93a82fc919f41140ed81ff05651bce10381c8853b0a74110830283432ed493b8a7d11a2233c27984f109de285c5c78ba302c63abc7338b750b7e0ee422f8b1d06221a141978bd721a63b040d091bd1f4a2f4c56b821104f61bca757c4f3142e260c2778ba309e22e3c93b8a7d17b60c347578e1f05de383a757cbdb24ee13741de845f03422f4c2ec86491d5e260c80c8a7ca4ef3f5c93b5279974613bc5da527795ae0c9c58e5275865e285c2798bb48c27023401845858c9a2c722bdc61f0c2616142bd8f34a4e7010401f82b6a17b0a5c0a090bc90e70ef4439527184322bfa0e1c9d50432271a003c1ef05021bf436f869b000e070a937c43d0a0d1e3e27e865e8c8b19143c750d18bc24342812c5b5204a3eba936c30f02d549a688780aca2bf065c8af4af384322bca0d0c5e707020b340d084189df7190477d4e9b9d361d1a930c4e71685488619089bc9efb1e643cb8ee50e82488415e8f7ca4bf2bec10c8b2ea4b3139c57f4efb9df63cda92bc5711d8549362de924c9b8307346e0524d864e0c347d152438bc6103a11cc0dd01b608e2918cb4f04322c5290fc21915ed47ee195832711e126c64e98fd713614156145905494830c1c52051f9843224e28f8c219139d46864f08fd7137946362718978a30f085471f4e9f86123a7a8b4c30b1305455e6e78d0d048a36ea554ca9d063a2aa2899c4f113e93e7e13a826e8c330c2c0ab8fa30c323e7a858c31d1639429e7618b06a143193474f508f8bce42c282ac43d0c1514ce02580490a6540262758a089fa30c9c7e84ffb84322c327f7c30f05f93ed632185af0a9a3e127c5c5af0a62429c33c4f6f826e1a627aac9bd04f626a27a8c32915dd3d16754868a9e7f250410c892e97c315342a48be09e5b131c3374ee9881e2d4e1d283868a4717042b091251eaa148c3018ee90cd92d261d8913293b7276c5a481ab16a53b860a88083074a0ebc20849db93b613cc5a44ecd86f21042755c47107ed394622f84b9093d2d4e2718b529c8707f40dd825103b51b9636386e520a92f8e04280b697a30a7c1814bc3843a3ed2223c4471e5a3eba3a2c5c50e892e461dc875496e714349184b6b8cee3b3256cc0d723190b460fc82d08a7b035429e412580d20492269c5c109a514ce3248532931b17148fc494f820a4682487c3b31d55170e2e18ff2921339ec041804d08211f2e31d908e8efb0b543e547318e6247923a5c5511dd90b1614a82c50c8d1d1622286088b0f1d143a5877d1dce161c1744873886e103a3e5c20705751f262de8ee08f57443c7b7477b8b8e47c238dc0c71cd91a4e2e38ff2849f1a4c127471386ae151c7c54647852a3d1222dc0f520110b3632a926085970d341b54219863a191c10c82cd09f60b2c3898ebb08b6138c79f84e71ea22f0c9328b9a8e27086416682cb0f461c4427192568dc310842fc4583884e16c42fc457f8ba617ca2bec5b114b51466271897a88b749342718ace859749a4165830b08b62452269c5e123f511762a390a088b7138c16642eb8bc63fba166c2eb063a0b3434e87a30e22086422d8a7f2496261222dc2cd05d60c7431c845b230d0f4e09c898c869711e423d836317c50bae18e82cd069618e491c42cd859a0bac934830b05962462166c2eb07a60b34934845b86160b2c48b42cd852a191c18e8639059a49a418582cb121e11142e2922d1212455c0ae81ab11d90f4e175926906160b2c48a42eb84320bac1a58985043229fc0ad915715b208543bb84ef09e617642ee8ba51432)) (q (ReplayFast.packedGroup 6 0x1bfe02281e5190e318c19e8c788d2f1acc286851107520dac1e391510d461aac81c823d0d4e1aec81d817f0d4a034c01a8045016a143c28982450d2e30340ee81ff03ca31b46438113193611d4613469781de263c1b68631072607dc34b86ff021a11ec2828c528dff2b64021850f0a261d2437f804f1eb603ec0f18c148dff1bfc23a8be987523c44286851106d62b64077898f0b1e314c8e78c3a8e9304cc286851107520dac56c80ef131e163c3ca86ff08ea314c8e78c3c8dff143c2898c15182607740ff813718310d2e51186250c6211d424d40bb86da0eb405d80d301aa0d2c56c8c4917dd02ee2868511075a0dac1e3836d01761a9c35791510696263c0778ad9189231345f786ff017a05fc62946ff847a09143a48bec8697143428883ad06d602d42cb859f069502ee2868511075a0dac1e3836d016a165c2cf80bb02fe40ec359834b88262fd41f4834b0f821cd41058201183e31841228c508d672b645ff40bb8a2214341d6836b06da02d460b8c4b0176021460f898f01de313462940bb816a0db46258c170a1a14441d6836b078e011405d86b30d5a1bfc35280a9183e2b645f78be90bda0a0c94681e917d92fa635d850d075a143c2b98f7f03ca081c5f88beb0072044c6438be908ea2fda629c34b03613136312850d0a1e1114282856f1efe19ba60fc50d0a220eb41b585970b3e16842098bf507d21f041a58921183e1cd2625c3ad00863c9260bc3ad008608f43a48c1718a209147928c60982f08f43a483ad15b2312460b803517da09145f74c498a1a143c63e4c17982e03bc11e8749008a31241238c4d0676312c0fa8c8718a6322628292c0982f03bc35d850d0a220eb41b58045048a092460b84450c023174644833b18b532260f58c872582318a643c3912309305e28683ad0c4a143c2b78f7f0f42316c0898c1708ea19ba63ec6010f41258e5bf896292ab167c1b68597016a106c209861319023284312863108e2126c4ab84ef12a930f631286310936288c61dcb7d12a930c6318850d0a2249f41b54c258a92180c4af4c1f840209b2309c613190230946508477183d308e76a8bb5184332949418c96983f320405a8ca1187630c461e859f131e165c2098c1f1902263c2388c2102e22fdc63e8bf4984332044c784711842308c63ec3fd0a2d30f661d84710c4a18c424d4c1f97e605c460f4c3b931e30e62cb859f0a1e30b2618cc811942263c61d80b518720ff46184517890a13f428b4c319872167c640898f0b2e104c61d8471187a189431884fd0936121428b462b8b2e163c301434b808618c4286851100fe01f4034807702a20d2c1b541258b42167c04e80430c4a18c4319862b0a1a163c28785130a22014c1d087891eb60dac1f98435087204940d881271cca11d47b0412582a20492616c4151d2130966508c8101ce0fa40594bf98b2e14342c7850f0ade4a543044ad98a1a14441d4928a8c2702d464085970b3e143c95e8bf9011a451c20a8e91190a18945fc86130c62143c64085970b3e02d40469147082a3a442528fc300862b64644848b18612b662cb859f016a10544418c25192230c40c7876d13de1b240cc929d0d6231f4596832115b12fe605a8c810b2e167c318850d0b1e143c2888c2d24fe0dac23d83f30a0a054407781b1257605fc0cc8c2f07f210643c48483184a31f45fc8c310eda021406986c90d623bd2617c6250c62143c74884a51e3930b605a8c810b2e167c287898f082a3a446428c8108e2143c74886310c4a126c5118b7d131e297428b4b7f8c7a409252ecc9709fa327228bcc81131e11c45bd8e991702145c1868a5c96fb2df4242848718592df6643848b185d288e0a1911e8a2f165c286858f0a1e2df45bf8b810b6a18f433d87990eae145c2a385490a96180c7ac8a229f871434288808d07d23f0c89d4613809e040430952c381de4b060a881b0a57f039c0d84f2581da189410592951e4a01a40d883431e594af6640847719414aee0ca81b0990b0ffc2008c84a57342e40b052b78c4a18c4027805309414ad616188149183091c8d6451b8a362302959c3af09a13c86286850f1e414ac607583e30165193e28785110c9d4abe07081b09d0f165c2d0850f0a263a1c7e28199032e09bc0f146138a26144401e8612a55b143428986f2a55708343349276a54f0ffc09b9106a54307ac16081cea51b165c2c7928d25421d2430252a1a542163c77f922d040249da950c62525424a9a954c54b0a922ed2953c66d0a1e144c10081dea54b163c72552a3898e3d6274cc58f1d31263e2868511131d4a7e94f8ca48a3716d431e851b1f5d4a86287851321b14a7e62b852d191931166528c810a2a311294ec16302ca3aca94dc20d0c4a14342878f7f1e4a4a4a94cd11701594a5e1069276a52b082c5d150e18b3e14342c7851121c20fcc1b552918a1a143c1069290a527165c2c78608a5230eb42ba528f84020772946c50f0a260a3414581dca5170f7c1b55289988a31941168bfe8e9308043a452878c4a18c4319862b033a06647b0528580f601e42b952838be23192940c50d0a2646ba93fc63124fb0eac23d50f1820243c293dc6250a1a143c2b782010cde31561d98572981b303462a5279875e115a93bc3b1174549d62ca859d0c093d7e0a08f5e9de70ebc779442f9c6638ec6f18da91c4a) (ReplayFast.packedGroup 6 0x13bc60688a511b63fe42a688d8981b151c2a7854b11523fe45df48bd916e153c45a4001800200f4021898d11091bee278888c80030004055c1a109c622e2000c04100e601d472785790002233427188b6800301046d5803d19da399c45e85d30c820f1c11e863920fa0f943cb822d01b207bc14087410dfa1bec33086df0d4a00040554c0b88b2109c71a4c098082010c2e0852897fb2ff41fa4681862a1a02603c63508fd3016313847e980718d423e4bfd877a115a5fcc15b19812fde063918123552fd6430877b10d52fce423877b109d2fc62da85bd100d2fbe2de8f5297db21bc2778870910b2fb445884e911092fb6271920097d7226c27a888497d313bc2788880910700fc02184b509011f6627987d88faf220c3ee84f50fad220e27b84f911051f863ef84f309f2221a3efc7d709e21f823ecc7df09de1f62071c0e324310b2e1d082ca972700d402290d49667061c8794ad981ae453a530c46d0c6d26468fc899492c726444b14a5d89ee23ca4c8c1ab131f23cc279894092c7250c4aec4e31281256e245811e92ab122c79c483587c613723e0c06506ae18c423e4749890e03e40c283d280bf05240d8405b80b6017c3a447a1876231223a4c749023d1e4e1a4836e8dcf1b9c08e47498d921ca41b7451783ca07dc0f985168c570e4c76c45178a1a144c0e48c4286d70e6c2168ef7095d0d2e2448144829724b410c893e824b0afc80540bb81f20f4a032c0bb00c90336106814a80cb320431285970a1a163c28780cd0696019409283ad17f219bc7bf83430c110496066862a80cb3204032834b194203342cb8c810c4a167c318850d0a22135c1b583a10936103c6468c97193a0fec28b4113a5063292066c0430b4211d42388c310226049456c85051816314c026819b032e03346178ebd1d65044e2cf858f01de432a032cc810086044c1d58065024a03bc3a486250cda0b740268c0e8e93049428280ef02a2446c0d88c0f0c4a18c4287819b094a1024748412588e211d461880430b2e167c2c7850f0a2614441f98125096a1e242078c0f009a022c81b80cd0061049607381510a261444607804d011600c40d880cd8c6218cc0cd8197021501961d585970b3e143c0328bf9019a12e43c4840e80cb0eac4c8847108ea30c40a881250c66143428780ef25561d240328573040e0ada3a4c6330a1e450415b40658b1e10dc032804f009a01446028c09180e0b0441a41139902049408985110a1a1d241d6836b18922b64312850f0f2619bc2b79141086e4a24488479385b24a423a4c50d0a220eb41b580430c4a143c5fc866f1efe4a6c76e87c082270d2c089462b8b1e165c3018f59194a2974309cf2103410d2e640898f1941049602185970c6214342c7851107f204941d4898f01de0dac1a5847b0292184c607804d0c56115c77886048c573d6422290da8c27049460783a907f21434288836b189a1a0c0cd8c2e86970494077898f0a0a314c092804307f20ea423a80ef0a0a115c30992ab02a205fc1a591c5009e01340288c05180630244908c068697049428783f91d221894318911b0696303a309c5970b1e18143a483410f250d2e0cd84a4824b0fe4021859f0c6218cc2c785130a22049423a847118620fcc607804d206e022c0cd8197203503362c7847108ea30c42cf83f30756165c2d0850d0a1e2fe4334834b0f4249ec6079037019a067c135434b87562fe4263858f08e211d4618859f07e6039c0a88043238a013c61741258c4a1434287812502262fe43378f7f06864a4a089c5970b1e044a092c50f07f23a441d6834b19260fec64540bb8c26049405d434b8c4a18ac33588ba824b143c64083f91d22321464081250c62263c23d834b07f2141461749218582402a22dc13508b51e4e31982b48e93165c2c792ab06861812360c5b906121e4a351c08523590d2e077850502a22b644c792bb06951a0e1fc86828697013c05a80431eb60d2c0938c528d0713a44f9434b87f213a4360412599022b6428783f91d2202d40218125009e03ec1a58f5a824b320423a850f07f23a4431886250942143428883a906d6106c2c78b7d024a1a0c2228c4d2546177435146ffa53e229a351c96912de25ac4b685b523a504965be86310c4a12844b284e112cd02ee30980bb190214342c7850f0a221a8c1d4898f01de2b641b583c7024a2fcc81d817f18a6473c2228c4d12ba256c95192a919150496286851107520dac2878e91086e10d43c483c715b203bc4c780b518a604940bf819520763c4425c856f11762ff2351c0b51902165c2cf850f185a02d42cb859f0a1a104c4ad859f0b2e02d4209850d19021a8c1d680430c4a143c3e086ff0aea4a6c77c8c81075a1f042a3873521c2258a37fc0b50b2e1684105820118be313c136824512411a8e05a85970b3e30e420986a319151ace5c98a6106122cca351c5970a1a163c287895d184a256a089c6031eb2436a05dc6131902255405d8113192d1a5e0ce8f828227143428883a906d60f1c359915120761a9c35186bb0d5640e434b86ff06562fa4089833d18c9044e60d811318d11bfe359850d0a220ea41b583c722a21a8c355903920760cac34b86ff0e922fa61a1833b18b91d2662d833d18d11bfe23a86970d66143428883a906d60f1c8a8903b02fe1a9c069803506da010c37f870117d1)))) (q (q (q (ReplayFast.packedGroup 6 0x1c0a000c075007a010c000806f008201cc1488d9880eb005c02188e700ea006a01ec0170086239c00d803d00eb09ec407407182e235da01ec017003600f403a8cd1101e084c1198071003501d60378043000201cc14840438b86010c1828017007e010415d8e5f109e0b64435821911d1010e2e1801b0086084c038c5df002e1bec427845510d5010e00b80430d0a203a021c017101e0c1400d85df06261fcc10b84550fdd006e00b8001105e170c00d8001002e20bc41485d30fd601c4189804280e300043f588290ba6006c01f80411cbe010e4098703102d006e00b8001105e00fc02083051cbe204c40b821904fe20b200cc3210f1d005e00c87910ae2005c000801b00e2208200dc01b0002138c40e401b80321e442b88ec309c620ea00cc043007e006c2ba8faf20fa18e403a90f7002e006203ac04110f6393c46e401b802e15d42d785ed00de00f40208075078e116400d84270282369467180ab0f323f3c33f8233101902ae0378075002e15d42f683c708b200f400d84270282338c0218e23079601046d28c950ba602ac2d780010e9a1d542f985f90a8e145429388dd104a090434e4141803615d42e980ab09ce000401f804321ee1912055c4270b5e000402080430f4e1e8c3a6868f0be617e405585470a4e209413d88068037005c01f8043028215ec87b801a8283005c00088210aea18e483e87910ae201c676188408067109c7194017802e01c40198071002e135c5f64033807a010c5f68eb50065005e00b85750b5e050427787c50ffa0c3433f414180e200fc0218f090cfe18e418288ab0d82050200bc7910ae201c43408ec3002e20da340c001103213bc40e40179d86005a322c8191d8620da2bac6810aea01c43a745758d021d7c5da85750082010c46686450a8e149c27488db09ce3034447475f8d0200fc02190f70e9f22a427788b68d8318d479746818002302437d86810ef61faa340c57518121bec2dd85df0d02201c43082130f091a0660486fb0d0218f43a786c1061a1ef2360c63d0e9e3d2c3c885711d8620ca2bac6c10f161fd401e80430ae91a562f090868d03000437d8695060a1a045f887eb0ebe1e3e10b8b1c8d2b00fc02082bb0d2a1fba3c5c6c110151a5616c86948d83000402086c1105221e472788db0c7a1d3c37d88648d83302400086fb0d821dee4128817102618f429446c1981216f401e80430bbe084c360898d0ef61e16190878386121e7a3bdc85509e2215a360c8770d82214a37dc03f00820c3c72f4695807e010440682190d02397c3f94681861e1fca2bcc5d306523ec22bac98d1e6514a63268e9e884b174c2fa427f807e0104340427d8ca2155c335401b80362282055c63d1e110006000803f008609f4797863511c6000200cc0ab003109f60558001008600fc87b801980322282055c4e7003713bc458401789de20ea00ac3070fa1000613e80ab002a000400d80ab0c72109413f90010612005a13fc27f0156190401f80430f2e1d0432f8661094e0b2423e863524e5109603881ab0fb109fe00080710156010402185470a4e09fc45e828b0c1610f4019427f8a8e13c427788a51102153c82a88a880e300fc021807080371ff400d828b00023024039807509e21fdc277843d0ff2182c933857480370004020804300e601d400d85270aee1ff427884ef0fee499c3fc401b8ffa01cc03a85791016201c27787f9007e010c000801b015609f413f84a71e8109fe2a785d30b6e18ec320803d1e6e4224277878b0f0a1d3434785f31e120f3445684b519cd09f65ba80008453153c71d40ab800200fc02188b909de22ac038c45f096a11f200dc001007a010c00d84d707de220c21a803397d22faa00dc01b096a2fb200dc03f008621c42778f4110dd000600080ab1076086400bcfd710ad005642782191fae21aa000c88500e201d400080ab09c60054268845f094e18ec32080170cbe1e2c3c18ee50ae2006c463850f0caa210410c8fb310b9006e75d876b0eea13cc18b836d03962fdc3f140178a8e152c7fc88c6802b00fc02184ef1e822282000c01b000201bc01e8041008601d400a81a111ba21ec2948c090b562ed422c82291019005600d800100de00f40198041008601d432080150f5e230c43a877b0a52302446a8593119a116431c88030ba60f947f4827504fa09fc3cb92570e82107c212865f0cc2222409f814509ee1d1c3f140158c82006c000806f007a01040218075002a1dec2948c090b56116400b887d0fea21e431c8fe90ba60f943cb82750e821e3c92b4017807a010402180170c8a239c114c5d3084e338c6d28e23192a17cc1e582290d291916320803f008618e47e787970e82197c32284a708fa117c00cc4e31135005e407880b1f9e174c213907e802b006c000807300ea21dc37d80190aea201c01e8017002a1f9446f8685116a1f3c18880a510c205bc5fc47e58c8201c400b86391f9e1e5c3a0865f0c8a13a425388a5111a117c32a838124ca3e6a37dc87700de01cc03a85791816236a00dc0410086151c29388dd108e08647eb88608033010c02085271186237414584e9111a13ac42387e504323a8c4304001800202ac2a380411c9e236400c8c130082393c45e40198a8e005c00a801900361bec2a784f11122304e2e28efe91b302ac2a380411c9e00f4021898d117a) (ReplayFast.packedGroup 6 0x2af42778ac49873459c23e4c318c9a19243258b0494bf109c52f4731814a1cc2617ca3f09c628f2398c5b1084e1cc484a4bc58646055c5e24c2da18a068c0708082984f085c22a4c2580a208040414c1f818e3dea60dc4e3122930662a38312982f164c2c6804d00a6106258ecb1d182e483c5034c1789e639ca60ad10309e613e44ab4c1395aa107c55b4b798356257e4af85f916f213dc4f8495f89de13cc27889ee9157109c20e895e8ae70b643438e4b0b1e22ac31482b508e619cc3288e710b864234103857307621bcc7a4802f227a2dd42c9858d17a530364c08951083e2562605c3271245297e20f8a5e82db0c8c0b64c0992820c7449742fb8c520bea28ac2330a2a2372523c4e7148d2fe60768290965301ec5944bf581de416c594c08105212c8e3298e5080eb01d45948b5480eb01d4593842116452fce4cc8a4902b224325f8cd771b1a2fb62f88d9297d703bc9174a9189ce2a425f4c0c700ad2f8e0b790c497a7103c78e458b860e162a5e1c31d15f92d2618e8b18963b13ac27384e313f12b760c58ad983223502561c653240619aa515ca2b064e28e2554c03b007200d46614a8b95162a941938ae895170c8418e8a9494ef0c8419589be94df26b41948a8a94c749245364a2989ce138c53247ff89c61ffa341c9f30d06138c27589f09347445c88c816e922324c4484c4e3125d162e10a85bf0b1523a613084030b51237e190831d1451237646e88df09e629ba473c1a5034e21c2471c2990391237e0d589a2909f131c0d781ad109e21c422590c291bb29dc2718a6e91b70c443424163853e058c17e48d9865e42da46ac5db24191c8e31d87231f191d4695487512109074e00881d2919b01fc7de48c7840e083415b478f8f1e18223b3c4ef176d1bf625c84b503411be62ec85d315b91b7e043817502bd02de11588c68017035437e86f90dbe1aac3b3800b016d231e06a81ef048e0a0473c904091870acc14c81da917b03d487748b9806a036476c47fd827e07d491346e781f206040b046e5861e1ff2004c1e90dca1abc05b800900161b9a45bc3ff017922d61a288b184060aca2a9c6510aa619b2456c3a3081245c2455ce710cea0b647f1866d08d211cc45586368e3319442ae871891570aec14c86f28c3f187c17248a9827e1a62452d1e70d5922860fd91de9137396c893489187621162447c5391ced22360d381a50105222613d91be86c30d8408a8030910b00bc441c82906a922062b0825a90fb00d401d85bb1ffd21ee0c18137057e200c8758e7e800300047794879800243c243bc001253921d6000928690e300048e2486f80023932306c0010c1921ae0008ee090cf000448442eb80020baa432c00123dd1106000844090c3000478a470180021c0242ec00122d5215e000917690ab00048cd4853800239ba427c0012181212e0008fac90930004818484780023992420c0011eb90a260008288907700047c0483780023c2a3b4c0010ed120ce0008ef0905f0004760482d80023ae2414c0011d6120960008e809043000473d4031800200c2041c00101050d2e09c834a9033333c6ee83cd1bad205e19b833b1032066407e881702d10a1601a822f0509205e19d833d066e066440b481d948a298c1858910902f009c40e8821102e19ca410c4752042311c379860a903b0acc14b816a9033395415d8629053219b440bc5610de5204e66c822d1b3d203e554832706422bba406c63115860192405c5b50c763ebc7be8ebe900f18c4313862d2481200e09b811c82cf03f40b3405587360152291c52320891d7e0a8875e8ffb0a5c7af47f98cee2f0a3fbc04515b11fd60a192ba8fb318e47c542c586320b123c9c63b0fb10b7607b82dc88cb0e343c940ab878a02aa020c3a50081038e12b80e286ff11941bf47f388ca38fa3f7c0d317c51e2e22f878a8fd7065c86447e58caa423a3f1c63b21111f66320902e8fa300ec88841d183da07423e7c0010766082c78547c5832a3f820b3cfd702cd00360c7813501ea122c00690dc80ab13f402a467d861619f23dec653216916162c28f088f5f013402984110fc11e7e6b581811a3d1e3e2c6859308251e2e029804f0972194c2504785886a3c8c208919920a5148e00085e51cee19442918e8a85bb05cc87740cf80020b72065c403019e032c22b8451012a17948b6477b80022d223afcec509a11d3e66a8ced0cba33a2006c6b10e5202e4006836e8e7304ec16746fb806a034c34646c188be194c79846818cee0a5c85d464580f601e42bb4333818e17ac1998f8e8a8b00042f586550702151438d8bd303b23b047ae8127094917e627a84f913f115ee87581228aeb091c1228dbe8797341c67f82431a210c4e329921284ff16cc109827b0469092e014802d02dd090600086290c6a3cec1bf803082db272418e89d6828304e408f40ab843e031404e4075884e107c59840738002020c0b6820b0cd901be2e085610a49015609e8487031e12bc39c876c808700040278f2a8083124c02a802d070d00fe15f90ec807b18e41f2401b8b4e0fc200bcdd119a208cc6cc4015842e092a000c0010086006c2ef8017007e010418a86fb05760b2400a8641007a21245f987ef0c7616b42a7827b213500f6021801b002e0c9c10c88650fe648ac5fa401580021bec13f801b0bbe20344258867002a)) (q (ReplayFast.packedGroup 6 0x388e2f88e229e2b3b5c7604f118376076a778cef11bc93c2e00b88ec9def11c41f84ef582e205cc66c4ef39ada35342f88d669de336c42968dda9dc317c4710423b8b1a08ea6eecddf1b8e37d46b380091a3535966948dc31b6e32346a54d199bba359406a8d188013035409b80089daf0b0c1608dee9d8335846a582bd1aa53af616c82b2806700cc3cfc79f1b213a467078d9102ea33aa6b2cd651bb900ce47a803311f933b66688ced0be2338a6f9c06d00d2134269dcd2b1a7617c469a4db39c66378c2f88e3a9b5f0ebc22c45538aa639da2bac55f01050f2e2ba83cb1b5e374a35acdb308d211c435a86369b6720346d94dc5a35220240b4882f1d2135966b28df31b8a346475cc1371bcd006e2ca801a87830f0404e4eb582761f42759ce7718920ada758c58f0b3e0fd2471c8e3056930264168c091105321e8698163190d238e47182ba9b5f09246d74ea390ae0ad26f3c2c10011303614c82b6930f020482e44ff97ba38fc2d784ff0cfd25361538a608aeb15d41e548938bda224a455c5ed181a22ac210894c9127261c4494db388d60fba6a7ca8d084e2a525f2cd4f1bce0b0c6d94b6396c60682441c88300612f8609d90e68afb16bc2d9857c97bb2f845f28bdc9d3f009c9234e9987663b5a659c037007600d46594a838a9e2a0a748c093082936d615f82c31b69016e24580f900b53a062bb856f040e47ca73dc41107860e1a6a3c0471a8d39e6165834d1d11351e02580491a8d39ce02881fd010532fe8939023197d39be0fc8d969c7f38fc0d04c6598ce319431b4e6580a2020a550c0f91541396e101820905751aa635b86bd0d561aa4893841f22a139464178e6c9c9b20a423f810b181138fe2a6921c9c7b0ecc2684e358ba615fc6188f4497fb2ff422c4dd78b22168c1f9451d8a3a1732609c21f1ece09b2556c5ed155a304c55843a180a60e840414dcb81ea04821a5c0470695366e69d8c351ad918ae025862a9957035406c8caa91df03944774d97873e438a466c8cd0251326633884cd097204b243dc0f910f5323e00792a099073bfc1458056986b1344241845a983b0e94249814709a110ae64c8ca30856188c2d1859909f613f458e8f1d193e05fc207841521620544239847100a603840cf819b157630ac6418c1d010601cc63f8c35072a07946338047026a037434686c3007e033c638442b993219d427d842b194613741e3848309fa327c2498471191e320c1fd8f389a0f138c2748ce7a4be2e2255cc343056646bc0139138916b0b5445a47f78c5a188c1d983a7093510ae6cb862d0c463cec252849f074a10ac19e82891a0d10ae27d8c99194618b4311849f08e2365c3a381b102fe129443781e508e610ac182848315720d140cf8c351856320c608876d026a1fdc3644ab99b2e18b4311849f094a0e942d28599067620941358d0695430afc897442b8c5a188c24f84fb194631dc3a3842b066e31fa3a3c5a30b2219d426e84711f9110ae18b8c990c5a188c24f84a50e8e365c24185a50b32164433b886f03ca366c6518c3518ee457c2398047068230441378c2b0c12319c06b83ff048e2a8455c8037026a03d418e842a8e8f168c2cc84151b2e339c3a3819f1a0d366e6518c35188231dc02380f90682319c19f847108e603746388c83183a0afc09b83951ee5341e6838c7e9b2f18b4311814302a2127a673c5a30b32339c20a4d078cee138c67f8ae7064e2a8a67fc31d06422a4a673c4fb255d1ad62c7859f07e10ff61fe914b0d6a1192662c0db0d1a1a6c35586a7224e10740544cc3833a3f8264ecc9d1b9607bc6cd4c9d83e207d46cb4c9b9b6e07a46e64991a38202b42e4910e929726444a54c9783f247b2649c86f07663e82648c1fd03b5323609a82bf007e322e87582ce990f3f64018442b88563dca642cb13176a478c5664b63976a109c2108b62990319542504c7da1a60cbc8da4c799d463de42a28333050e38f2004c24500110036200800c98bf0e3c1fd800c94bb100462f49459c6633ac1e68e2490270ffc1fd8d168f7f07c40fa8d98802f005c663881280e301c4668471389c62592310d18d0341177614b85dd129618842e189468c430a5c38989430c4225242ee894b0636399c349893b24c62512389c2970bba2dd44a54621852e17742b9894a8bbb0a5c3898943124e19343df831b0c421e442b88ea7206a1a2c75d8947124617744ed893d10ba10f47d3874714ba24fa310cc79052e1c4c4a1863509ae3ebc4a28e4f06d2188263cc29712760a5c38989430c5231b47e7894898db0b647964c0986be00c2389c29712b90c7e2778c0886370c7c14b831b03561c4c4a14c69905a0fc218fc31d063d23be1d484588e27138c604431f922206ac18dc71306460c74478431986320c7c18d891e863323bc18c88f08e270a5c4798329124d0f3e2d8874d0e5e0f3c38985f298c7053c077877a8f0708543c148d19cd215c414a831d11a12d5e2de8b5688ab0854184845498c33f747614001809a000262fc0d30019317609b906689670e7c0fc865d096502ee1cd80ba98b718d423c4c538a3e45cc8864c5187be4672627c51f1d15313682282011185307e2778914945717ac60f48df91be28aa625c0a5198931260de81de8ae70c542b94c4382b62772531ca2914c530f62778a6c92cf259c27789709877) (ReplayFast.packedGroup 6 0x3d7c55b84f115890f061fb83b302a2069c22f8f3b0106081c0f28c25066e0cfc0198473097217b460e819b1bce45ec7be881309ba09a41e08311125645340388aad9e9a2ab26f3c3b302a230940cd82690972307423984710bda0f1c7278de712b2204c75a8f4d1f432ad42718ab69e9b3d3412182471a013ad66e68ddf1a56376c6ec8ddd1d6929766ef8d4d19a234ac6ed8d09071e297279bc191032633ca6cacf371b9a36547cdcdcd1a9a34ac6468dd49f0334c466e81711b1101c60388d2a83073ac47c08183030e33ca7c0ccf9031a3502758cd131ac206046c44e819d021372713caa504322a5249ec56f0b923b2a495c961127a0864495472588e2379c1f090cf000112ee1a4838d06e1123e41791d887ef00cc2f68305094e120c25c83f708360ebc22f84bb08e23c9c8bd883d07f23fe41e383e11dda136c19b84ff194e389c79c8e2f092612442038409034645f475843f780660fdc239848f1f0234ec0ca819d03363df48098bf10e4a33b27c0c48f1de600cc2398d3b1dc304d407a817f09061db43628e238d720442247cf670066388c24a848e9c4700cc7798473090634ec96080e1066e3b847c543f7897200cc24183c707ee30742388f811c46066c4098f391c513e067b3803307ee11cc69d8ced1f0206540ce819b17e23df43924f8187ee1254019848f99da11cc69d848f024a2fc40b88f809c5338a471785f11bb50fde1fb8f6701ce3e3e19b8f8da0de3db40d143f79de600cc24183f702fe11cc69d8f8b8eda225636286b91b350fde019847107ee4b0407088950d053ac67b091d68e4b05c44ab4003800a1a6c001868d0d5e1c9405c84651a291f9e29987e69947138c549408b89d2270a019cca10bda022c25c8eb108be00cc455d2c10c8a195409240338bda022c25c8eb12582191432a8ca30bda3ac425c808b25823f147fb80e12586117c7b390790066307420888aa8067120c0194f8192e202f2651cca312993d9e07392c09eb731040c58c7e9d633ac46d94ee1831e06446894eb18976022c41e4ea9998232ec0c18cdc9c9b18e47d149599fee25642b74de78ade3fdc827895984021d92019c9591e6200ca4acc3c70f3e379c6758de312b2347a6f3cd390eda35aa4b8c4eb09e625c243ac19f10e9375e7e38f5a8e8f14043a34dcb813605ba45bc0d7116d22262d988888a47014429146fb808a1bea2fcc4f10bf11ce60f887389b3704d48334d6f826a372a629c149257d25561038c5290e7178c4394879809a21e21bfc3c306fd21960158864800f00e4003461986461862406c5d123c91fce6c8818b1c3d1ad6660822d1add1016195832314dd0f767708e1a824b3d840b540bf8106215c46340bd91f6138c47e408b867e02fc073808b066e02f40928495034504960928ca319422532092c4b7097602fc05e812501ce0cdc69c8df91b6604ec61283dd0117022c05643dd9c3e372415e8de3048638cc06e817f1efa347c1348de71ad6124c4098a8e8783399c059412588be02fc2f6886908fd02fe09280bf08ea25146518ca1129a124424a8954817f17b41d780bf22f508ee2cc85a3083102fe1d7841b024a17b425383051cce117c25c847504763d9c05f8bfd0b92066c166856f09fe38ea11dc12508ea3ac405e85ed1e4e0cdc11d4125817a05fc2f684bb096e12e419b81a707ba04944558d391e623df461a819b1ad504962f680bd066e069c1ee84b9096e12ec22f817f20f20f040cd8f310bda3aa44ab81250be20b342b78d9a878317b405e8337034e0f741f7835f1bae418c1e08405009e125442b86b4880b02f419b81a287bb203425c84b70976117c793845920f24314041823b0812066c0619101059a188c3148c050ade39341ee8405037606e4107423ba18a1fcc1de81a3092a124c8c084190782166411d885708d5243648d890d0432242a7bfc5690cd922ae7198f3111553df6208849303453c9e1d7889b81de115a05ec19722b602f21c2c4211ef902f60bf838507f2226c15881991a3e37e46f18ceb1c3e36a40fa8247045a02f244dc38507f205fc2418f26870b12dc2f6889b08ea065415381a7061e115c125894512aa328c85d83849137069c0ca84b702fe17b4241845711353df61ff8a8b1a25226e44d8d1f07fe38ca793c195113502f606a80bd1e4e0a0244dcceb1a72347c6b5889b0ed93dce6ea8d4d057e37327b3c0e524f13d8633b8ff09ebf13a42718ab492b31b1436486a50d62481413d87ee92af256427484e312ad25664ac84f112e1388e7138e231bb11b9e04486e69a930afc15e8d48824b37346958dd5024a35327aec3fb1bb53ba6317863312993aa669a8e1b1bea04946b34b9da0522e725b4cea71d521092288c5110a1e167c2cb8ee8955f2da42778b6684d716342ca826a94a7294c13d8aae8e27259c27387129eb741140f1829905653d6607e829702dd3d4e4d6831d13553d162d685b311b9389601380ac85ff3eac17f49559c6635ac7168e2507f62552765c3b31d9615ba3c0d06f0f0202ba409c81322d1377606b80dd1a11371e6e38ddc9e830e4c45c4f379a12064c6ea478791d21e1a799c0d901b6377a6cac1f103d63652798cd911a7205c46754f2f875e0fba795cfb302d5371e6b38dc7058237d2209c2cb069e104a792c2c11b913aae75590529e472414478821911e5))) (q (q (ReplayFast.packedGroup 6 0x228a306c60d003a007c5f1460d875e020c039c07304064232020c0410bef0c3c1a2459ba3023e921a9c4ef1165041e33b83af01de115c88d8151218a128c08381a320e604b43148651005a0c0c5a99180820f0a741d780ef08ae45ec0cd80c3081241bc6048829053e042c181847308ea16545fe404185e20ebc077845722f60ef488d857308360544020819704960d4c2cd8345060a041c4378b532226157c3364107877a106411d85cf020d0b9e06a8eb8820f2a2c0aa84b11876085c17387150e9a041c3328eed0c9d041e7c4866d020e151c0b791171efe2e742d6860d0bed193e54584b10e2630ec5ce82170eee18f433e460d9f1230ec13d8a628b374844736909d03ae21ba020c2f1075e03bc8bd81510b360ebc22b83bd218a020c0d180410e26435c0968a8b004a02b47c0459b85e20ebc07784570336031c2048a8b09621c4c6b08e191b12122c0ad8b9486a7165c32784188083484473681d700810bc60a881a705e23c741998e3d076615b443343338bc6297417d90b10c190bee2c9859b0c050bc60d3815102fe0bec71e8665076630945db86771e3a144452e8867066641cc3e781e50ad2157c1a2894d1f1a1ec40cb82f106a610423d8c7b11aca01c47c0824318752ede17d83b302a238f40d38f1d10ce157c5db81970822092c5a94bb785f60ecc78e815114ba1f3c9148e3d034e219c2af85110cca1c4c5db81a3008210425dbc345151631fc4a68b8da0de3e0217dcf1d14ba2e340d382fb130e21ac0cb8bd685f72e341878b8d1e3a29740b190d3105e2edc0cb84150b3a0bec3364bb79e3e0bf25c6cf1d14ba069c5c6898710d6065c0cd80c715760e9425887131f122edc1a08bf11de6056c61d8b950642122c70c4bb795762ca41a24b8d9e3a2e341a09229060a15cc1c2819708220e94336824b22250e1625887131f122fc40ad8c3b070a2eda5c6c3450ae63c7452e81511719168e2cc85a30829416e15a8f1f8c5219b2714ce29167a13d45984e299786428427a8b00971b132c1448fd91e3d2dee55d83a510262dec5c68ef3091638a282ac6270cd93b4e02b8ed29e3f2a2c6ff4e3f834238fc78f50158b5e40521eec3dd1ba90fae1f59268a09f182c82788e6a0a7387c6b58df91bc621ec6c8504f914613d44454f879f0e3094336504183d607d46d846eb874e43f461245ff80fe01dc22b40a783ea029a2b2c5650ac6020a0dcc1b9235d17ee043808919610bd637582f50446042c0184253880617fc2fd82529cf739ec814918a9cf7178c20a918b0aae39ea81cc3ad184940c606c80d5195918060788601112140be07b911d23b91b9e37390b922093efe15f8802928f20a47df8030869f0d3c4a35029874e1042812c0f507a5406e2a787ca9fb33f647ffcfff061a0c2c5254fff94fe0c1c5ac4a5f947e0c745254a5594aa297c53d4ff786160e127f8c21916153f76593821915e93f664c29161122d05b60b68fd913ad24964928a7e9fb30ca45744925842a1dde5ac8bd9163e174c3bb47b192621ec44928c6112fd38b618d82b4932738dc6b584891c5911e63138478928f0b2c60e4919928e264c18489189f9f0ca419189269f93052c4b64fc3a3f6248a7decb5712253eb64e5831d1f593ec64d4832314a129de0898a769f5b0ca44ee47518ba21d42737c13f1cdd3e9e075903e9f430874196915c9efb252c59585dc9cab3f8c3148e5486ab0ea41d1835487ef16f41fb4f6783b209b2706c32306522bc25bbc1ff1e212cae184890c8d47373c7068cd71a1a07dc3514adb9656487c5bb4aa7954e27841958aaa954f0c8c9104a97952e2a9c10c8ada9ec318ec33045a18b42289a7afc64b0c9a2c0279acb4509de2cf2221c4490886020a797c1f71db13c9e35586fa955b2ab45ac48778b26166c30445a1a3e22782251c5a10c6621dc2514091a0de02c48ce8091082924d65da8947043224d2579caf316493c5679f89789d972d4410c8b169d6b19548684e8196aa086458d4de7843227226e3c9310432250a065c0e5019536562f2923c9a9733cc1228d4a983b178c20c4bc9a4622f225f7c3b3075e182a57ec3ab1e5d2ab610c8b1e94df0a5458d4a5d809a014c20843c189d60f024acc3d50c1124f62e2920a9157091c351474789d21192392cafd09ff13c458544a597de3cd41fbc5b511b90f062718a0c870b16bc00c4125857e34b2019c3410065044e18e832714dd00ce18a85ed024a00cc089850d0a1e0c1425384b909fe2dca019c5ed00660494238858f0a1e12e476541258782117c25c83f70bda22ac2f6803307ee0f0409291bb076645ec19b833f08e6117c0a8817f032e06540d383b3184a09a46e38385092210445568a5c870b30941348f3b094a020c39981e51aca1c9478a8d4e824b0cdc19f83c1006611cc238845f097205441fb83b30bda24f432a8f61024a05fc0cb8195034e12941668c250e663c9c1348dc7070a3e84392cf4d1b290f0601984b907ee17b41e092c11f8a19147fb831509ba4b043a38f6702a220f4238801b0b923a0c34143c1806611c425c83f7076617b41e08655127a3a021e0c3f7076605440d3803308be3cec04181e5040e0f04392831509b91c9619b81a307ee0ecc0a881a7184a05fc19f803308e611c425c85ed1c9e24f4392895912ae35947c6801b00e23e048358243156f) (ReplayFast.packedGroup 6 0x2dbc6ef4b9f804a44e25ceca7304f62b325cac053034e0694410888d0746182a5c3cf4d1baa36c41248d0896f713a4271925e96df376c6848dd907fa35da55bc247156d2afe2ca8f3c8a83178455f854096a335ac6e48df91bc60b9c68f4b4797ca0afc15e8d44967f14ec9474b3d88be11fa59acdb51a923542455c1f5115529a65348d78964337a46bc817519a52c0615f865d22612bf61e6836a89231904326849095a71ccc24e4abf8caa14fc8f4855b1119299e1218a66957b0af439c4aaf8cee47f2555c39b0e9129ee1bc849c8217119c14f810a94df0fbc1f6906f239129a669f8cf71aea0b9c6b844918c922c82246c491091915d6072857485ff3db417f46eb8dd614ec3224575881224922aec55d0ae9299e1238cfc916734344598d56947711cc24f4a17873605124a6d0d320c124961d1845691b336b468143eb81d20faa46bcd2d1af605c466a48d196de10745c345878b0e2d1a3c0c78116951cae3958aaa918b29a455f8bab16ae2cfa459cdcf05ce36ea451c19b082915ae2a6856a8123178c8378e750121219e0528b8e888b18e483e43f3888a17141f9484ba02e400459a8a588b1717a413744d58772162c18384d48f63296410c8a3a8f030864588477994e6086451e44d58c22135210dc21b1ecd1dde6758e0f02ee34e232fcbdd17bd1876313847c8c3718e432f452f8ba21534298852f03960db45fb4617918e31522c3cffb1779135630d86170c3a161c26a47678356006a395ca9f04322b8237bc6f720011a8e32090348c9f1934327467d8ca231b2338c30b0b5e3a9c00c87a30d1e28b2327c29506160c7430fc8d1234e2f3a306c32716d117de4c6878910e516260ad856d8c3e16222b5d2350e5622222afcfa510963eca252c11502150d4e39585f284fb3bb44be40418c5219ba00dc71306a609f40208f1d1cea030c76e8437065e0c3c63e8e8d02c641bc018835f00350d4e13e85c304fa298c26e8f1d155e178c052809119d50bc606b8e47204509f602088d9008209f45d08ba514ce0c3484187910ae20bc47eb8abc85e33b0c580427d80823f5c020827d0ece0c3461e427d865e0c3c2778c3b16160c9c6ff40739c16121c6ac4041896201042af81a0808315cc2588f0d04fa0d4c03985f70082129419882f084fb01cc020827d0bed0d4e306835300e601042fb828b0bca0b64339856b0ada48ec0d2819b032e30b2306c0411fce17da1a9c07300823d7c17881a104322a545ab8a3e85e30c2c7f382f1152a2b4c2ec870314610bc61858019206616ec2da829515ea424c58b407380e60c5c1788b55167a2d642e9864b0d161e8c3478fff21050bc6786830b00e60cc41784073896201cc0d08aad00e6068431c830b06a5150e2a38c6080e73ffc0398bd916b22c7c2e9870314fd01ce306807316aa2c6c5df85d90e0629ea039c4b10ba60d4c30a854302b601ca2a1cb0b0e0629b21a9d0a10a850bc67af82f116aa0d4c56a42f185e23d7c54590150d15183616c8fff008218343278bd916aa2c6c5e6863d2141193e020860d0c9e194433885471e1a16bc33e863d16a22c5c4688bce8cfb174c7af85af1f46285c71487990e9a10942f98275083648a2327c2d915160104306864f1e1a0c2c5aa8ae916a218f491c464f808218347c48c3b1e8a12c400c8f0c8c1b19443bc45f783423cd42afc2190a87150c585414d95fa0534268454389de2c02288c32f17ad12963258649173d0e1674a826e86a729bc819434f8c5241ca178c5d31ff90ba60eb906a85cb34bc10ac4731c1d01ce49290830f2239a417282e9042a297a020c07300820cec1a7834305e22f5a1a7c07300820d0c178804100e60cfc55d83a522363c741a78f951c950d3e0398df3130e09c488d81511c7a010419d83431e3a21ac0cd92290c1606847c68e810c1633b45f8871302ea0e12178c1511c7a446c30582711be6261c0cb8a2310d62dea039c151034e010416d886f06860cec3348667099620940678543009a23241348ef11e9a208a020c041065e010419e819f00e6261c6f9827110d63c72083d0cd0b8a3bda039c041033e0c5c0a8817f034e0cdc1988573020e2fbc17880730ada158447388c511ae1f3442f8845104618f410b830b052a1292039cbef0bda15cc336925b0ca201cc88a84dd0bc630743c091131fb200bc35181e322ad0bc60cf8e7b209d041e2b9804106620cdc0d3819f062e0544083841b075e0bc47c4834f06a6020a1a7c5470abe15a45ce85ad1c690bc633686511bae30ec82d84731fb2455a083c57300820cc419b81a7033e05442658f1d020e13747c48db3184a3f648ab8c3a820f46242088511077a10542cc859d1d563a2401480ac8083054417883af0082041c2fb83531065041e178911b00820ebc2b980ef02a2041c511834f06820a2c146883315163f6443788a31bfa122c6aa434f82a20bc4077911b075e01040838a23032e15cc0bf80731f4e44541fc85e3224a0d3c3068a8b09ba37b46888d5f19b6374c7098137224e2abc5ce81f506b23c9a306cc83184a4842083c04105e2446c1d7857301de0544862883310e219b43288073222a13742f186050f022fa45458cdb0e262abc0528a6280e710dc78e404185e2446c1d780ef02a245ec02083410c1a041c0b190d302ca193c029807310dd193e604835386a6)) (q (ReplayFast.packedGroup 6 0x213449d47b18f62290a614c15918850c4e0ac8d4480870c4c7a4820d00850fae0ac815b13c1019603283ea92b301944ac434f80ca0d3a557c065155d1236032848c8abf01942af425380ca094a610c06522451e1e0328786982701947954c0f80ca39e25ffc06523e92646032899097a7019460948e980ca23a25d1c06523851fe603287f8819701940654a6180ca29823dec0650f791eae03287aa85d701941754b6b80ca2daa432c06510c92e66032917c96fb01947474b7380ca46425afc06522dd2d3e0328fb29587019488742a380ca0a8a24bc065092d2ae603290b4953301948384a8180ca3a221ecc06507b129be032900688d7019423543d780ca0f5a2d4c0650b5118de0328636940713cc4cc49f18b5e15fa148c8b50521273616a82d710c1266627889f692cb33fc5738ec315451e063c08bb492a713dc5cc492989de2802426c9290432254a3c1c90109e625d226ac15b09a918663c18a0e8c2b0c2c30c860f0c2a213248ec30f1f7523e619490be917705648e88b4e90eb0c3443a48858c6618c243ccebb15310596869816490eb0c2c4cc47a196be0c1c544442986522a4a0f4c9c7064e26d2024c63920fa1e5c3a087990e9a16bc7da87d9101a472c8ed804903d210a43d04835861a0c2c52745798af224ba3e0c1f50f4304fc50b478389de280a37fc4fb0ecd18ce27984f712c918c647d84ef11f11896279891c8c2f28442778a048c27252418e89368c0f1744919459f8f5249144ed45978b2a464a2c7c9df063a273228bc6410cc1144e618868a8087010c7a4450f886a29ba247cef91f0d04c652e848e804700a4011412f826204ba221c07f088514362608ac2843717a410d4045808a3312251c13f1b2d008e011888486970e441a544438102324a1f8c5bd0f050aae6e381a080cb328430b86250c62019403682ab0a023cec55d42ab80ca4adc30b8ba300a60144027850f16fa1bfa032c51305561f0430b850d0b1e143c28b85970c0e34340a483430946392c76a8c7509ba0684032844316e622ec32f84e306162d32032c58f00ca0d5c2cf86330a1a2ae41f846078682144a2cbc5170a261f0430b86250b2e167c31887a1252a0e9c24d8bd28a2f11cc15545138a2e0aac3038513188a163c31285970c6218cc3028c65194a2ffc63a822f1501144e15586170a1e14342b786070f82165c2c7860908e627ac8b28f1c85570aac2868513235e0d0473642ab85564a94155861313e239b2309c2ab0b1e181c28686170a1e15bc3e085970c1237cc93b8fc510ea0d12155c58f1fe60aaa28bc58f1fe50aae3e08607106a185c032803b0c4a165c31886330b1e39ac30282ab18ca30a46528bff18de0e6428b861301b205c409d84eb09d2139c61f8e8718ae012434d8ed90d5e1b24893876d181e21e461948358c2e1434287856f1bea37cc93b82071c8d181e3e086170b2e14342c7850f106a37d43038c21176a2efc6528f2109c6152c5dd48358f8220d2736c63305712a0e85190129503185c286850f11ba4aa45418a8093e318cc4f84e6b8c2e165c2c7860521b5391e31982b68f83140c3e04c45856231123e0c5010f8137d630b85970a1a163c28786090add27c64f882b49847066c7f047c19c8e1f0461186331bea4a041a182b29c8f135c8094c23867e0d046114df58c2e165c286858f0a1e1824611856f1be9308e30b85970a1a163c28786090ade308a3e6c7cd09c61f1a6fac2af1889005641888e5002a2142155c2ab188b01941ab850d188927c603283570b1e144c10291928c2f18cc30b82d90566189428685130de619b230bc9f11c8e27c41a086250c661434287833f0cda37d430b4e4788e6328271dc2070565353e7898f0493e318947f145f98bf227be4f784ef13e12a6e6a78a9a87d703a41f580b29c6b27d46d689c29c532fbc2684e1382d640f47464dfd860e0c344f04c45988a4a2446e4df58b2e18cc2c7833f056e4ab43024df38b2e163c6f98604974701b40358ba29be74a5c3044deda1760782606d045181a076a6f4c0571b29374e3df86989b9f33746d0822d1ba937266c78d691c3a37dc43d8de09b7744f42ad8820966b2cd470f4443851a110a6dccec1057e2f926dac2bf1ad536b610c89d29af3261c0ed4d75a08a30347cb49598b8a25642d44d718b82171482488e10c15180e147859d0b2a20cc2b286030752488a141c1f505063c641674d658af639fa64dd0411935357e3148ee88a3b32ec6a081711a450f9e1f3851c9aa3193432089cc9a9337e471b865d1c7535160ad89de9a7f370c76b8d609a6f182c82f86089a6742bc0944d118a7215ba62ec6b918b933de67b89de9a1b03b402f49eb93d61372681c79f16a133f64cc89970432269a67bc15b141d33b6073925093d7263423b91cc938327ac4e882191381336e19089be99a72ed44e5821913b9321e8a98e6a80872c8c18986c1074e010a533cbef172a12720b2cc8702ca00c246cca6711b131f622f910110de127a331c6412132198a5e7cbcf1c6107b60f6862a98ab13f46fa4c3d806e00ec6994be5858636da5a3cb4717ca35541608db89877117c7e9849c974b2e9460ece0719c605d46c64be99c3a13f470d4bdf9b1e33a40b88d3697bb13a42718b8897b313f45e7c5f11c712ede69c8d9102e6383a5d2cb6300ea2dec10c87249743) (ReplayFast.packedGroup 6 0x4dc0f28c8b0239000e046804f0286000c69581871bbe03bc3fa883d1aee05fc0cd819d01ee00146848dd501120f4c04181e5084614846f192b119a2034c2388dd90bf6373409d8be1021e0e6421686b68bf7050c00181871bbe03bc04687f5107a06740cd80051a12013c6958d7701ee0f4c04181e50a42378c2388dd92562334419f8c63040a37446f28d990a4e1452290cd2b1aee03dc1e98dd51bc637842118d77011234ac07b817f25623344069813d021e439c35b839f085b1aac6f2910b184a36c2211c07108274ac46f143d39a560e2c1d783a9074637846ec8ddb027a0d24200848506de06a67118726830f000c69581a9067e373409d83371baa0f9c6bb80370286013c0468187036205fc0cd80051a1237741ff90230d5e1c2464b8de507a608041038db1157a36621e9c0831db620841d98b6f1bb612146f04187800634ac0d4833f1b9a04ec19b8dd507ce35dc20d8037011a01ec07080e7034e31d468485fb19a201c40c3903b11fa23dc1e383cd084e108c6ec8903008a1c3c2f187bf0a42104a0d4c04f000606a40ce8143067604a401680251d4506a60018d2b07ce35dc6e8817301ee375417081a902fe066c6848ddd01120ffc4529022835337441f38d77028604a408182fd1baa0b840018d2b02e6258a001c003054e06a466183448007330c0d48dcd0f8a378c23984771bc23f846ec813f03360e5c6848dd90076319c7f0817f1b9a0d1415887bf21ae120c24b8ddb1742100400192b101a633420d4cfe101f61a5c6ea82c918ce1f146bb8143009e066c68490d708be0a943de90bb055a0abc7ed84970c6e37446ed91a305c210046f089db034e0b540d4826900ae365451581cb1c9639243598b83166d06a604681e115163bc427e877b1bbd05a695c80b882030ec4612408d811a378a049c1f90c55023604685011bc102360498d4d0a06023424184851bb6435c0498d4d144635dc6ef839b09f634ac09e816919a2039c8378d0907fe04020b4c037012635345118d771bbe050c799817102d205fc0d4819b000a34241ff902322521abc6ec869b03ca0e820b4c09320223532046c0931a9a050c04681950f29023604680931a9a140c0b48cd1085a3f841e9819b1a1110b66bb8ddf073613ec695840d81ee3ca20b4cd770a06377c1cd84fb20de34246ee83ff0112062405c86af0e7a05a4695813d095d05a60498d4d0a06377c1cd8c6720de34246bb818909f60ffc17883c70162009404681431fc2067423b8dd516de0c6c24b812c811b024c6a685031bbe0e6c27d840d01ce41bc68483ff011a35dc080c18905e20f1c059408d820202340ca8168881b024c6a68143081a066c7f0879500e110360498d4d19a234241e9807107cf04040ca8fb687a7024c6a685031bbe0ffc1cd84fb1fc21f140bf84771aee37641e682f082cf11cc6f14119a26e11dc6ec409389f631bc6ef80931aee03e46f185011bc20614243839b07a5024e6f180931a1210b46ec8c6f1bbe13ec28084771bc234ac0c7848707364092049cde318de377c1f38ddb071e065c3f5809302ce34ac07a906f19a2046427d850102d6378424e848b110a0f4c0bb81911ba20bbc6ea43e7832e1fac04981671a5604d4637906f19a23ccc8af8c3f085a37646ef804709f60d34206872105963a746f1850102d637843fc8487142e35c41f385211bca07cc6cc472189ae378a216c7211a5604d46378ddf18ca13ec647842d20de33447998de30a0230c46f0442d98de377c3908d2b191e31941ca84fb1bba10b439b86bb1b35323e1fc915f18eb0ffc684472198de377c632839509f6315c6848ddd031e0ffc3904c65878e0f346324c6f8a06378a632d1bb19a1315e07e81971dbd31160bf818f030a34246bb87eb22be03140b34c438732379261fc03520de3342619cddf1aee45fc6f14ba3974617048254c31890e0daa2ebc20d104112ce09f84b286a7175c2a683532469303e0d781ad010512fe25f8c0e9203276c0ad815d12011eae2e285e30f561ee2607cb61109d2dae73b81b71d2a47aa3bec3b30efa020a5b3cd01058233ca5b2c4c9098a20ca378ca991e35135651f84d516150fce0fe83f2846b16f47ba86f104692d860278f4e93e727cc90b8b1c941b3e4c3b548ef883223bc207406f838e01ba4f1c6390c823e424a9cfa1245a100c5b549299252278c2798b6492531bfc5b284e316cd1f2e2a78641216e0a5c18b87cb0d39247e193864d24292346277897891870b647a44707857e04dc87482490e0e1b0c3508c8f10052156468842708422d8241ac63508de0ad23d0c8350f411e16185830710210fce82288c287db3d346ea435f89ae10d454281ab086a135c1af83ef0a0e0d8c23a87eb1e62248a1b1cec909ae10d41de8785082a462474285990b3a303c1f6435f83560fcc2c685990b3a135c21a83ed06c60d7c26b84350f0a141c25a8a8087e706ac42a40e989ae0ef41f984d7077a17142f18edd1d2e42cc07481ad22b1215687291c88987194c16c8fe30cda130c438458f8c723e122b1d133141d15462778976885315442148a008aa313dc2778a0c88cf24a4506442989e6254a195cc0b124e0c8448f425b8b82096c2a88e970ac62152098c46703b204c20f4c1e9065610a2191c58f06463d444ef4a43a35e0aca49dd0d70569203620d880c909b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20f46ef80611b9a3c2c45e89210d5236c4291890280c302340068de308e634ac0a880031a9a3b14676833f19a237440bb82d91869016e836902280ab0a9c31b400f81f6253c8d18636801b000c6a6805b02fe00346f08151001e342402680e1000221bc0418ddf1bb60eac2458dd9208e1c7c366876d02cd003e0078d77001a37840a880031a9a016c04680550906122c6ed8053074a21bc8a180d10036137c2728de30dce11cc0384055816a003c0068de102fe01541d783ab074a2e8202ac05b111a003c00180b5034635346bb80f902fe014c6ed840100aa1b24276833b1b9901563588729224e452c2328cd11bbe31446ec400f801a37840b381971a12003c6ef8ddd001a37840018d4d00b6317c6ed8053074a2232007c1991baa065c684800d1bc205440018d4d00b603bc1d78e65010636c41348249256900360018d4d090e05fc0068d7701f2050436286d100aa377c007833b1baa068c19f8dd11bc60b8436f90df19a1003e6e6817f000635340068d7700aa377c0778487034a03e40a086c90e52129c02d800f1ba20d146f1819f1a1201841d483a31bb2376c200846480c3020c9588b610f8605d46684055890e13f405d400f80063534243800d034a05fc6bb80f902821b34396813900b602340d383370152375461684fd1602377c1d88de4801b000c6a681971a12003c02e806100aa05240a78d2b1b9a326c00681f90f7e376c6f281b7227d01560cc805500fa37343df82b1068901f602a8199032e129c001805b011a319c15782a51b3207cc0f38de51b6201446318ddf09fa006c24e8b231d5e37b46f486ea801f000c6a6848700fa37340d3814f00aa0abc15681991baa065c68480031a9a121c09c804702fe027c08f8123001e0b0c6d888250716456c6cc803919a2005c06986dc813f01540cb8d0900063534243813900b6023436486cd0e5a02a427e8de3013e377a054c4a7003612bc5b0838b0105027e0018d4d0272011c23b917f1bb2334406990f480ab06646ea81971a12000c6a68487094e016c69580f500aa377c07783d3010639945b08db104d2092440d407d833237540018d4d027205fc15f809e80b7016c6bb8199082601f46f0813f059207940bf80031a9a3dcc243809f8af60b3a03ec16700b635dc0cc8dd50006353420981e502fe323202dc003011a027c03e805b02aa061c19b832f1ba2399c7ec409f8006353407c8413026e011c03e805b02aa07940bf809f0906047c36286c90d7202a46f08187033e0cdc6e882dd1a560e6423a8ddf1bb237748a74187a0de068a04fc07d00b6027c6f080a989fa378c1f18dde813f000c6a680f9011a104c0f2808102fe2aec32c809f066e3744389817302cd027e6a68137059237547b9912d1f7d01f603e8413059207940bf8003033e35346ea8f73026e03e46458fbe80fb3344043803500b60f1c20981e502fe001468480d30006353409b80f900fa2e4c34d86c90d4e3efc0548dd502ea0d6a03ec0031a9a04dc069807d00f2020404f8ddf073a37946128db105820ffc883409f813e37641ed8de2813f061c621405b80b634240028155013e404c668409f8826027c1cc8dde813f034c04f80350826000c6a6813703ca05fc1ca868d0d560ffc65f4395872a108a02dc05b082607940bf808d200a22b46688ddf006a3ccc001819f1a9a3754023813701f23efc364914f1db2108e6ec839b0a41016e0bf8ddb00b610b46bb84130006353407c84ed0d921ac42118cd11bc640149588d092296377a211cde3085a35dc01a84131bb6000c6a680f909da1b2409b842307323cca211c04b03ca108c76c44ed8006353409b817f12b510b66f1805b1bb601e481f8cd1085a108e1c8838d1bc211c46ec405b80b6378a1adc3371ba1016e6ed804b082607940bf805b19a200d40018d4d026e0d6c6ef8f33071e3b64346842d0d921aac6bb914b01f234247df819f1ba90d6e20980031a9a04dc02d8cd1078e376c0bf83db1bb20e341a4842d1aee03e421180d31a12067c6ea8fbf0d8a1b8c1ad442d8826000c6a68137059207940bf8197033234247b980d30df6100482c405b878e0f8c1f48ddf1bb2376c1a4841302fe000c6a681371eba108c6ee819700b635da211c1e50fa1104e16a8dcc82cf059c69543998732104c668439980fa023441e83990006353409b807d010203bc0bf84231bca081c6128d991b620b042168d7701f20474365870d0e7234ac23b8de2885b05fc001842d1a99108e0bf80350592079400184231aee065c0cc8d0901a63e6c0018d4d008e11d47378de0884705fc04f80031a9a108c6ea83371ba205d4276839f0a433d946f044ed89da378a211c0f902aa2c047df8de10d8a11d435c8d2b00e21cfa1ccc2c903ca000c6a68dd9030e37941cc852102fe1a5c2fd8d77084605d46e883371baa2a846f184731ec517ee01a80031a9a04dc16480470bf51a5e1cc80350006353409b82c903ca011c6f184ed1aee17ee0cb81991a123dcc069869889db05fc0018d4d026e079407c80870bf6067c6848b930df61b2436a86ab023e058427691268bf70b246a68dd51ee62c048058de108e634aa290c07d011a20f20c3c07d011a20f403e808101de30946d880031a9a05fc0c380f91aee10b60cb81991a121c1c6ea418782fe000c6a6807d010203bc6128db10582) (ReplayFast.packedGroup 6 0x19c029801f003a0084026806d001a06c444d917b06760cc41de823b2302305c197833d066e106474185cf008a0f6c0278b61048211cc15a404f8012005413685130f4e139c37a88a71036231441c91e10ff5011600a8051009a013c5a8400d802a014c02784fb0a0a140c24e876700190056029804f002a127427b84f3113d00560bf806900ce06c428287ae801b0e343ee4009802a00340048053009a3d0c3eb401585ba0022006c1ab00130054171806900ce014402681b100121d9c2a08845119219342ec800d034218e410c885f1f42208c9268804801b01a403381b100121e2c3b3400980d2019c0d8801f003a002419b830f17c50026034806703620144026800906860cec134800d1e9a138c40f4009802a01a41718067036205fc028804d009e09dc18b833d065e0114006885906160e548078d59001236f213bc01505c60d6c13b830d0ffd09de0278051009a2d1c40a80451bfe09246de426d8036028a00ac5c31022019c00e80ad009a00547d0883100a60084136832f117e2144193827706e23ad427788ae84ef0b8c0288cc9014a21fc6df8edd09ae3c0a136c04d002a3e843f48053004209b475a84f7115d09b63f4881105c6019c00e80ad00a20134027837109f2225c76e887f014a32a465b8181101232f200ac2e300a609b41e186590ae61a543d9886d1062239410b88110f0a21441b886491e0e005492582c5058e09e413b8715026e0b4c772870b11aa18ac3ba43c38b860f0a136c06900ce0d6c19881b1009a0a2c02885e504da16541ad83311d2e1f821e1c85110da0864475439980ce01b460b85cb08a50b1643682c511c90e56028804f1ab236f41608dea871b014c027899286e320c447281cd10a10d6e028804d24490b8e17187b509e61f1a171c1ab0f990b7625a8b60859b175437041478c82427c34e40c19eaa2892000d2671ff20ecc3b282010caa179c8f4845f059a051c0418001082246dc06087e48003117c16681471ff219542f391e907661d941008083087e10e4000907504760f0c1e2827e859f2fac89542ab8f1223ba13fc8570c6d09762ee8ab8846b14bc3ae8773018e08d48e582111f3d08d628585d10a9a14bc3ad875d1c821dcc1da8e9a84671d2c5da41f3893a117c9358f9c83a70e4c29681d306e1079e0c581851aa9061e07080ed087e178c03c807b1a6e0e043c7416783ea07e42fa40ab958602aa091c0e100bd04662b982ab0ae6399c4a889170b7e068418888db1ce226043e5897c815f1bc424a8fca814723f40578a190146275c185809f1342174c38189c88147268405181a11fae26dc04f827b042602bc50c88fd061a02a40df827f046a1bb430789c90ae20c9c75340a3814602be2b981a1015e0c448da89a11fae272404f89b70ad627cc50940af8ae602bc0d040d187fe343a057cde713ad027e50a809f13ae02bc0d080d1014728640518fd7136d028e4d088fd061a18e40518f7481a3027c46d89d6815f027c4eb80bb015e27ea05dc653016b117c5a740af89de281a054c30f052e3af2051c7910ae23b0c4e4409f9342027c50c88fd060e27241718ee70f3a405a04fc5731bce0682046c01b11f901f60a1819d1fc204a4038c29b05690116022806900da01ac0339298808b32c40228d0b00a201c467882af055a33ec687823306860cec00182691e9a1fb2038c0451a16014419f83430676343c001826902ee3d343db4045808a33c40278cf300e201445b38d6f026e34040f58c8a808b01f40388051009e2d9c679813700ce0074057808d0d96048c0bf8044811b01440278b671a0207ac679813721f501f6028804f16ce34040f58cf300a6345c0028cb1006a01f47b787bb01461fc203ec38d0722345423a8d1c80e3014c68b804f091633ca030c8690bc61eb2022c14901ce06c426b8d1e8007000c6a6804500c206146bb4061808a000c6a6818f032234246ea906f188a3344695806102ee0d6a030c0031a9a01140c78d09188a34ac07a81911baa0cec6e687eb04c636c41608c9b0d7d01160018d4d00c2378409c8047001a023403e8d2b0292314c02f883d19a203446ef8035073601146e8833f066e37347b982b11ba50116046800d00fa34ac02f80e11a12052441e8ddf01a2314c66880031a9a01846f08139060a01140ba8de31aee11dc6ec8c6509fa121c1ff836a808b0234006807d1a56314c668805f01c2342404280611bc2052441e8ddf073600d40018d4d027223f478580451bc60abc6e68c9b03f206dc6f280710d5a1a9408c407d811a00340308de10006353403e8dd1013e33440bb88fd021a116c72a84a91209027e03e8dd1006e00340468fc500c237840018d4d008e039c676906f1b9a0d1404f82c11b62389405481db1bca19cc1968e6f1e4637740b98c32815300340468ced00fa043415d800d011a33b46e680031a9a018403e8dd1013e0b046d8834518ce4114749888f065a09743378f2302e6378c6bb83d92375027e07a880318ba1b1203ec0031a9a03d419f83371b9a375444a8fbe80e3021488487ef1bb608f459f406180063534006808d02a2378c0308dcd107a06c46ef80e101ce342466884731a5603d403881771ba20cdc6ea8fbf0d921ac41ff912680e301840018d4d00e20cdc7b9900a80e3000c6a68151001a02347628c350362039c66880e11a12)) (q (ReplayFast.packedGroup 6 0x38440fc839303a60dbc1b98dbd068e14ac45081088a6b21ec00144898826014c708800303ee3d02099c133026e008416a8dea84ab37ac0f581f91b7a313c70841098212238206fc25501be0d0c6f5425585ba382c0768203029203ec07e8733036a35646bf90af1c0a381c12b82550912343c0c183fc81bf0b24038407f8a06383a03bc36900ee02444c640779dda14d41b480770c5a11f41d985990b92433c1de8577099a10e401091f701be105203bc55f00fe01dc77685c906d2433c2b28577003e14d42668c388ad724cc48585d907e115964c68fab16bd157e1b485c91dda433c2af8439876210e4010455f8b920da48678eed23ee41bc81481ce8a6b17241b490cf1dda14d41d884390292008229ac3691c9e17248fb81171dda039c8378733082112ee24a8ab887bf080c033406187be0ea40758061174621a220bd0ff082e122425d43518e7a12ba0ddc34d0a6a419489f853b03760d442d4455d8416059a2a5c501258115260fe80668a8b100402d452996462c7213ec0a3011a09f429485411f8a3b140a181cf1b1206246778171195915067e28ec5028645247db4529971a3ac213ecfe100be0384758411988be3f8451d408d926209f44c085d3011a250c08c8455122d02364b380bb122e02347eb8922811b24c40d081190c7209f44c086770ad625fc14b90bb011a0c9491c427d92e20234294893108be15044918c0b0a8a25fc0e6827d0ca62d3a13ec119034218e435186910f46151c2a5868f1e1209f22a2c08d0d0214a22a0c52901463e8406389568a5302346e381a10dfa3f9213ec27d12a114964ab81ab1829148e281844e823304644c2449185b2131c796867d09ae3954339908d08f2045c942820702cd052e0a5896f127e12444b4863d122614a44964491892225ac49f85230ac23f22291c5c11f7a3bfc49144918ba624fc0a5896f12261154496445782c605921bfc5ad2035052e0a5857312d90d8e27580bc86a70004854431186c6257a109c3bd0ff102d653e852311b63a842b985250622428c53e80b50a82115c1a984e306220cbc86988db0ae615bc53e8e3f237a078c1098ad5177e2c6c1938dc08427236c2b98a7d1c7e124418890a31e8a0dfc1098a79163209ec306421398c228fc57a888904260ee48b1437f94fa174c284831121462ac41dc82971f4a1c8c108869e86a70d4c5858e3f17623184927435386a62efc588854b18c246f45654353865e058c0b284911e8a0d4c5b68b0f24c60c9c7eb8ac886a718ec27491bd06a60dfc1ab875109fa1f8a1a9c85515f60d4c55a44578a8202d42928ea10622236c53e88dd0a8a138c5dd8b0d177215ac2748ac708ae2e122a2c31117962c5c5e6856b237a2b422a0c5731d4229f40d0854109c62ef22a0c0b50ae6236c5da8a7d0342149418884e316262f042a484e918c22e2422b8acc816b15cc53e80b507932f6c0d040b594fa3a8405a852f0a8102d62a280b508be0c4485188db14fa1a0c29783c91ef23b3c2f58629053e3714466849e879307a41e4454591b629f41e040b591b629f405a83c18a5e0f045d940b591b6149418880b50c523de437c84a70ae612447508a7d0a5e07a434587a70dea321477d8541a0122eba297c4e309e6028a292c68114fa148e14b8e6116390f2634e87a70eae190418885090b5a420483b908b14fa428c529842707922b147228a6c84bb097449f452182563f2c403847a8a272a8c83d8aa509e606ac4d642cd89f63e22147c0e50f0d09fe2b481c70a49093655f841324e900061c08000846f0a3c16340bd846e241c05e87910ae209344768237120e02f43c88e6911e22b5c7eb88f2849b248c76188f0846f23b45ba80a30b8615cc48189050ba616cc32088f11e463f5c4918fc31d8609ec10987a721022da437786f50e9a23fc2a3824d059a160c2e38525207608da05ec0bd04fe240c47d851311ea03a488145139e1213c431e863911ee23fc440890484ff09fc0d780430c6109fe22289048013002413f44ed80121df2261c00916c9115e0048c7888a70024607444180121b9221fc0090985096e004825a885b00244e6416580120592211c0090c05104e0048c6287b300242ae43d3801222321e2c0090abd0bd600482f4878700242b243b58012251a05fc009017d0e660048882872b0024604438d801239421b8c009109d0d8600488e686b700241b042eb80121512171c00922850b7600487ce819b002406642c7801221c2162c00921790a26004886a84f30024175427780121102120c00910c108fe004885c8477002442b41cf80121cd20dac00910a5059e0048eda819f002442440838012211a036c009108101ae004828880d3002441d4067801220da029c0090ed101460048832809f0024417404d801220b2022c009105100c6004803080430024041401f8012033a00ec00908ee045463440158c7216bc33c87970e821e643a68ee50a1617442a687d91f6a190c8e591db002a059c2f9813f076a467c3aa86a1047e06d40e740158ba2153430390ad0be500360ad87910e8639a42b64009802a00343ef800914b900360d58009009a014c20888131116138c4434009801201a4033806b00da00740068457036243144d18053009a166a00ec009003a007c2818399066e1a2200fc01d001201b444d8c171fe5007618b800900d2) (ReplayFast.packedGroup 6 0x37fa02cc0631c0e004c6bf805900b60ebc06f405b9c1e016c0098d7f00c6381c0a48059107a065c05884db1c961a141678f1c80b702c402c80131afe018c7038e0f00ca11dc700801100e603f463b84dd049605bc78e83c707c202641fc84331502016a032c0131afe018c703814900b220f40cc80ef01620a5c26e8f1d116a10cc010405980c601fc7034013802235640c280111ab203e40318e0701de02c40a4801300b2446c1d781330042007c08e8deb058236f40fd908d091d01660088d5900ca382a009c6cb0e1a004c70580631c0e03bc0a483af004207940088d59026602c488d8659003e0b4c6f540138d921ca4365870d002235640318e0701de02c40a481390026343c02c8e0f0a0604f40cf801b1bfe036c01081e505aa43e46f540db894e00440398e0100c6381c1d187471c09016670780631c0e0ea407780111ab2140c1ed809308a1004e0088d5901f2018c703808901b6016406980d519b237440098c511c01004e0318e07029206d470886cb0e1a1b140088d59002636f40798e050746014c6f582c105a103ce29684168027018c70380ef029200446ac804718ee39cc0fe83a31c0a0d2420b80130a5606cc0ee825904a20f5c8ce40db811200446ac81390d921ac436280f900c6381c0778149008e43cc11e80db1ba206d470890031b3e080c01083a907463804702803b0692105c0f680130a5636f40d981dc81b700446ac81390d62018c70380ef0292011c29e8dbd020238441cf81f721ea2e4c7008c5119b1034673e8dbc80c70854031406580e60502031ce0b09fa382c1cd80111ab2019470780b108e6382c068806308e60044039814901a206c40708d0f08ee38046298cd9002235642398e0b0272043a068c0111ab211cc705813908ee380462b84d700e6343c8dd810f19b102c60a480111ab2120c0588e01042a382c09c80f31f3a456c66c811f027a381c06d814509f6315c0688afc828b052407980b1042a3e7408f813d1c0e456c66c80111ab2382c09c8e01090606c4070810f1a1d04f6281883c823f03cc058821522b6336422f80111ab2382c09c8e01090606640cb849d093e343c314810f1c0e0e8c45a83d2821f034c27e83ff15f903ce0588e01042a382c1cb80111ab235fc3a48483042a382c0088d591afe03e40c281410d9212740588e01072e04e40a4804709f613f47078e07107a0e8c1e992b103ca336445c8b931ba2343c028857481bf05240088d5901de20f401082d502fe06640cb8deb1bfe0d1468787070a9236f2058c4771c1d01963a48d7e80b73ce4702401180b6381c032801107fe308c687401180ca3f8463b80650f8a35fc0088e0b00b6381c1cd84fd01e6120c0bf819b1a1e035c81186af0e3a1cf470784771c0212bc89a813f1c0a37ac152849680cb0044705805b1c0e0e6c27e8d2f01be02c468783ff00ca05fc0ca8d7f1dea0bc41e3901280cb016c70380b11a1e004470584fd00ca028c0c4811e80cb016c70380b11a1e0ffc00880650a0d02c606f8d2f20de043a032c0111c1634bc09e803700b6381c27e80f3090631dc0028d0f01ae058466c814503a60d0c0328deb0b1a285c1b581f903d60f1c7088dbd16fa02c20e9cdff0326382c697813d073613f40018247116e0d4435741458022382c697813d006e016c703839b09fa03cc241833b067a37ac00181f50289058606f8d2f02e2047a087cef5023d037e00880f30906382c02d8e07073613f469783e7081a35fa02dce0f01be05846bf80ef01e60044705814318ee11dc7f08e0102fe066c0ce803b000a343c02d83a3092e008495882a503ca33646f5834501a606d42518e1080b7382c1cb84831c0a0d24200805b1e72034c1e3901319b1037e0b08d7f00fe00447058d2f027a03dc707815f021e023435d80de83a3102470240df82c235fc03f8143107a4ac40bf819b19b2037c687416180fe03bc3fa40f3a022288c6bf80111c16066c68790d71a5e383c37f80631c0e03cc0afd2b11de903ce69780f71c1604f4044817f021e1adc367815f05be074a06fc0890d5e1b4c89384e102c1018e27e801a80230044025c5011c1d00460a180f300c60044093883c8023018c1d7870107ce35fc07984930906050c094819b033a343c6ff81f105ca343c0bf80ef1c0a043472d800301aa00441c984ed1c21004601b8d0f0112079402580b90a8a1abc008869b027637ac106820903fe384446c81d11b79018e1f38d7f01e6124c70284831c0e018c0bf819b1a1e0ff470084711c1d018e07984931c0a381c1fd838f07ce012c24a848318ee3c6c7f081031a5e00dc129833d000603742358e0108ca1c7c19d8deb01be04ec03142539c0a381c1fd8d7f1bfe0bf40c5816d04a605a4208425381160c744e940f3828604b40798fca82d3038496040f3944635fc5cf8cd9010e03ec6978ef501e605fc0cd819d02c6343c069816883e30fe42008fef1c0905a6046814b09ca137c0b441d382c2023426f814a81bf37ac0f581f503f207c40848dbd1ba238446cf80df1c01047e1f38d7e821337ac0f882551b3d024e0778459200a336401a84091c0a122c205804718ee03e40c2811f0d9212246f5810904a6000c29a80d91bfe024c14785fd1c2104261fc84091c0a122c07c8185023e1b2439484651c021b2c374819f018e37fc15f85350c02))) (q (q (ReplayFast.packedGroup 6 0xd0c1a080cb02420a1c4718067057e04cc1708d40826704cc34989e110ea23ca099c343067a3b0412b818282430afc1a08343067a0fcc0338ec0823f047c0908343057a34b208fc11f1a51049618e8962823f047c1a0834301da050c73981fd07e60ad4759862f0c5218d41a7837d0886126a090c33d1a61047e19e8d311a460d0c092411d85ba06d4283410f86821a145fc40d781ae358207fcdef1c3a197471040f785fa0a7c7db40df82d62eda069cd8902e634c2068ccdd02ee34c2038c1891a25019e7f080711f6d00f60d580f7017a0d0c1a080d301be3f8426c833d007a1314033846d098e0f7c45a908d052e177460980f301a100f607b81ab06860d0406980df1fc20cf401e8c5b0a0e22d422983a3023900f60d580f706860d0406980df1fc2045401e833d0a06384c0d58bd701fe13ec087411d893a221207fc923017a0c64192892681ef0d0c1a080d301be045426c803d035613ec19e8fe101ee03fc2818e1317ae012c0878111880a2a9c089830b137d043e70e8d611c362aac6c4410999ee0c4c0ab8b4c81ff0d0419e80f701a6316c45a8453007a2ca4225850681ef06ac1a080d309b203b419e84c50a96019c16e84c3098e0f7c45a8527052e012c04c87a10452031206fc2b50c6a301c280847c81af0b046e140d381da06b42ae834109b206ac1a1833d01a611dc23a80d708a622d414b8fe101be0d0419e8453116a03b40d68e73068619cc18d8def1c3a35846e18e211dae197449b40d781da06b42ae834301a611d433984770682136419e836701ae423415983c501be177402580f39656252a06fc673009635243d040d78682136401e81ab01da0cf40dc91af1f4a009c74f8fe10192060c05e80df0095034e1a083431cb6238c1b38452807b06b41a0834300d60a1c069803d08ee0d9c471403d83560cf41a091b901a6135c8098343106a140c01e81ad00d6131423e816b017a3f8406b8fed0c65035e7e7884d1d52386c1e68e1481a700f40d6806b098a141c21d8524807b06b403580d3067a0d048dc828b03560d0c13a80f309ae404c025816b098a02642be80f70a8e131421287710ede1a3c2b8803d0f423fb406b80c51f5e03d63128616807b174c01e80f50d3903de33987a10e9e05d46c78d7b0cba364a079c0cb067a0d048dc80d3051602642e980f30f4206b403584c503560d0c13a8e1f1bf238dc32d865d07ca03d67d88e0d1bf903ce0d6806b098a03b41a18f2d0ce6157423c40e5899e035a06fc87501b737f44d440d78ace19ca069c34109b103460f38d7d032234f2065c3410095031646e8307061a2d6a04cc09906160c1c5434099949a0c345ae407389ae0da47b485c9219e09da003c54f0ba616d43208faf16fe111c01e858f0f321e5c3c88397045607bc3a687410ae227c47b0868b01ba04fc00383271151018e32083210dee40d202cc8bb00b1004e8378d9100263cc403180e1033e308c02f8073096a257a039c1f312bd018e009833b1e620cdc590807300260384798819f066e018c611805b00be13ec283840901320e443a440b1985242945a5407381c205240cf833700e6017c28280b11846016c19e833b098a114c71d83331b663c944e5407381c2067c19b80731846016c02f86290c6a31b45a7823f066a098413380c50b52032c23a850522aa25140c289c081970a6434380ff18b60ed41ad926f0b9902c6070819f04c6032401380b1052e0cd2058c337119d0266701817519c1024e311862d093d01ce5fd817518e501965f9815b02ae267a009cf3119d605d400982ad18460d04829406399ca05d4704405b80b632e202ec3b31849016e0ba8d5680b30fac508405381ee05c435f404b8096014c68780d319b2035c70392b11c1d014e837804b19b203646e880590022356469783431bd6017419e8dff03223232025c053009600446ac80591a5e01cc8ff8f8a80a7014c27d804b1c1631dc27e8e0700c6016c1c5839103a2032a02dc04b1c16014c27e8e0700c6100c0728e0f002201cc27d8d5900b234bc07a8135006e011c04c83f90812102c702849d01620dcc1b784650a560d1c70083a907b6019415588e101261a342e08d7f0d86016c0a040b18022356402c8d2f01ea04d40d4409980b234bc0088d5922be40dc6bf8ef5030a116a031c04b1c1600440398d5900b234bc07a817f0282018c362406587520794084814f0041014e025801100e6014c0258e0b0022356402c8d2f026a12bc39d80638d7246c2029c04b1c1600446ac80591a5e03d409a839b072e0e7c1c88e071c02384470284131bd6014c44a812080a700446ac8c77058206ec6de404b809600fe0a880111ab200fc6bf818500c6381c02c8d2f1b363e2c35b86bd0906122c3618e0521da0e9426880531bd6416c16080d0807f018c70380591a5e00446ac806502fe05440cb81991a1e37fc06b8c5f1c0a0e946cd8f8b0d6e1af424186c309a200fc0298dea80cb05a40318e070022356402c8d2f01ea04d468791ff07fe054495f8cd9224e1abc35d811080a700446ac80591a5e04d401b804700a619a40018e1101ba0e74797406380c601940088d5900b234bc046815101de06c40bf807f89ce116a032cd7f00b234bc0af8bb680c70ebc02c815101de00840d881991cb60b541a2405b82fe00446ac8c7722be1fac20588e90322) (ReplayFast.packedGroup 6 0x69c0cf86730cda416c21f865108e6006c6eb806f018a455a037c4e70295003e16c80071186027c305867302ca1bfc11e82d9061e001c04f860b0ce60594461801b0cda19445f78f1f089a15cc19b83d300de04e410782b703c6003c239906120a504e62ef823d060a41140b48c27027105a60b484e715c905a619084e716062c147b58b0882cb0dc4961409f860a0c3c2b0836106e215cc04f816913c226fc4ec83f70c7a247a04fc305061e151c2b0855706c2230c1b885ed0ae6060404f817702e613dc584409f8642027c58f816517a906061fb801882ef155c2a3817710c6139c5d441778eb61c44323926082e7177c1878573137e273c4cb832107e105a611e817f066a057c275816b04f9059614a82170bb6073443187530e0a1d840c0824e81f701fc07d4161800e2e52083c449020d03b617680ec8133026448c415f82fe1012055cb99015505160fd8b6a8283220412d413b877e4242099c62f069d047e03d8442821f001c1a2410781ce041a076c2f905e9032e0128864813b2d9c685403d899613340104007821e0d040258007019601fc1a1809d01da00f402f83411f75032e1a18341013a03b401e805f019502760d2810f023e0d040258007007a027473885730b86399c0998307185d04ce5748a3915d62bbc5768ae315ce153c398411f86820d0c19e90d31fae3e9414b88b505662fe421191ae813b0274087c007007a244207dc92712720c2448540e386ce0f0c91140cb9cb6032a04ec3410096001c03fc07f0616290203fca39061a2bc203ac51306161caa003c07f06820d0c19e800702660acc03580f71e92435a035c5531d15014622f84b706fa3202003c10f067a0d0c1a0803d00fe038c076814903620144003828b00d601d412b804b0346435c04e80990f4208647ec813509c648fc7668433164a276c4068bc8813b01fc86b845f01f6390c087828b00a2001c076814906820d0c33a8e710d0e3fcc54184770b26027203ac04b01ee435c08f81350d0e3fcc7338a830a4616342c98074826b3f643d0821909d22ce41868a44823f0de45fb410f80a2038c076803d00fe05240d8834106860cf41f9811f07a6043c5fc8135009603dc3d090d70a7e086428981399fa2276a09ac11f17f203b401e807f029206c41e98343046e132c339411f8682038c076803d00fe05240d8834307e60144003833d116a0a34099811f1fe6399c541858d0b262fd403ac0f7183a228c03a821916c5047e1a180e300fe0d0419e88b50266082c028804b0f420864289832701fe11cc70f405181da0d0419e90b71fae014414b8290818b28a418384b0800f01fc07e80ed007a052407181b1032e06541a08343067a03dc0fe8e7307e60a2c4a681df000e39c48d7908d18fa3c741bd838c800f05240d8819501ee25340ef8719009602640258fd9029206c40ca80f7129a077c8ad8197000a1e8410c811f08ee1374273800705663a2c2aa8364800f18a41548c7d1552393c5a180070189038e03f8149007a0d040768343067a06c4046804b01c604d40ca80f71c8639cc7d28139056639dc38c8124826b038c1a0804b007a0234076807f029206c41a1833d0a2204e4159812512ba0c7470f808d08e619cc3378135111e03da09cc1331ef904d602590d71e920496079895c824322d401040e3867a0d0c1a0803d00fe03b40a481b102421a14738867500961a1c7f98e6708ee11bc2c685930b2a404c08a809d01ee308c139810f1816080c1058da119ba385428a8e20813b07f47398e8b01c60acc846809d037a3124004837707310486738819501ee1a1c745847308de423424f871280a301fc0a48051051603b401e81b106820d0c19e851121a6058c0b282ff032a32441ae84dd1669047e70f8db51bf103de6dc8d3e819739c4471407f823e0d041a1833d009601fc0658db907ce03dc0b98d73057a35ea07bc33d068601fc0658db907ce0d0407b8ecf181503de092807e81970d0c1a080cb00fe047c71680ed034a39cc0fe834100960d0c0bb83f3056a0aec7dd81351d66096431786291d16110c738855513221d3c3d0407f8682012c06581a502fe047c076833d024207f403f81951ac203dc22d918301a103de243848b1c3a21bc70c407f823e0d04025833d019605fc01e80d31b12023407b807f1ac103de1a1833d1bde00f40bf808d0276066c07b8d128243047c1a0804b06860cf46f7813b019605fc01e8d3f07ce066c0698d891a26023407bc08909c640ba065c343123a032a06bc3e701ed032e09c828b024200f41a080ed06860cf40d88ec52582050c0a08145019619648ea878d0bd2012c63f8def1c3a3f644c880d70952034429c80f304b905161a08e710ae64692065c13501950506076803d258204e4143812106820d0c19e867301fe238c73880cb81961e840798948827304841a1833d1bde04841a08343067a0fcc03380d6826b0d041a1905b05ba3952090c34101da0d0c19e8121026a04e4025814107ce3edc012810301920bf46db8d7b1a160b84124851282830cf41a18341024204d409c8be51aa504e664890d3022504d61a0804b050e08f409083410686019c15a8fbb11c61a4c18e8d53058636dc12b8d0b031a468443a831a8267010431482dd0cd904861a1891d0196047c1a18341056a019c15f812122b632ec0bb831a8243)) (q (ReplayFast.packedGroup 6 0x2e405d81e3005604f409640bb81e219440938120817320947e3919706fa130464340ab8156085441240ab815603c47fc8dd6815714446838a8a80ff06740d281a700fe20940874083824e17ac1c6826f0926126410f808280ff067403f810e80db162c2d2806c811338947d5838480db015c2f4821b0caa0df40ef811f00da126a03fc19b033a001c0408057032a2f9c0d58ff301720b640f5807f00961e845bd923f018901fe5f3807e8023067405d81ff0112066c0d3803101a606ac0ca8511042a001c16a820905b20694008807f945601fc02540118b1616940558eaf002108567e39197096e117c77142098cea392c02b8fc703b6465c0de90ba81a7066c0ce800701760654288808904d2362402583ed04110046069801084172b9c2718ae88413144c0ad830b15262b3c10c8573159901fe09a807e83ff02240ce810e809f0d4c027871b03c507e65ee81a083e7341c39241c783f6411473b83d3023e3b8a0c0c18108723da209ec6530d82326410088208243313464c40f1826624ea071c4e31e2902ee003819b033a022405c8923034e06941f6810f03fe20940f081db232e06f463f90ba81730674087819b032a001c5f380571fe60b644868011024a02ea044c1ab01121c4c0448195033a0694055d0d7025a2e7c7c04089862a0654288833f060a06740cd81ab000e05fc7a480ab03422ab40018def1b12344c80081f501121e444f186410ae240d48d640ab867e3d240ce8315032a14440cd81ab000e069c0bf80e312ae0fe40018c7f1b12344c04480d501721ab435280ab19ba45441e38fa88157243405991390f5624d413d892300ae17ac05540e3833a120c0ca819b034e05fc07180b31c3e362468983e92562385470d83fd09fa38642498e1c81c706ac0ce8315067e06540cd800701c613741e3800318fe3e046f7903108e60ac415384770f7e387424b8e15027e1f4470c40e3833a387a000c3810002485c2089069093903360e380e3004101e60408079118e00840668e3a8047008c197810f000e0cec1268e8c80630b5c16a8020804700c40118b1c8063008c21e895e8047082414b803106023a341978795004620f409e843d03e500c610482970b4e088c110806d024203c40fc8423004207241aa82b3057200c419c80fd1fb5048614b859d0b2a0824090820b01de0cec0108e3b24e9082e1d88604824308241058241024220f2105c121041201e40d8842d021d04861978223044201b42d3845706aa0a5c10480ef0241082616b81491239081633b82790407088c0184023875e0a5c01182028377169c11182210731008e81082970cee0cbc7468fdb08ae169c111820514c211d4011848d2236199462392750cce06ea102c3af052e080e15a82b902a608140fec0ef004107e610488b0824b19640928007067e39c419d80031fe6170c73390b7121a404c49a801704f63a2c1358922824b07c404683630cb207c419f804b000e0234092833b0a223f5c7d287eb12462ddc5c341f1800e0cfc0d7833b035602f40f881f91f9d07c619f81ab067606bc00381f103f3434c8dc829712461c5c4678b8683e30cfc0258007000606ac05e833b05b224341178cdd2272456c83780251f06060a0f6c269170e248a0f5cfd900950186163860a807700d401b81eb196a30f40f681f1007600dc01c81eb1a4e00d465a8c3d119621a44aa8d3a807707c401b803903d6349c01a8cb5187a30ac01d85c311a6146c28f80610c1507c601a803703d632d461e91c103db0fa469c41eb83d600e401d82af1b460abc0f641eb807200ec0f58da303db11dc6d441eb811a0ac402581eb08ee425c469830d100107ae01a80390076337c6d182b10096043c629832f15063f620f3c0070005077e10f8bd316e609ba0eec33f0095074e62a8df683a32fac20c844e8383224c4c48bb4837f03bc64441bb929a3d6452141b983722cf437f847f08c62cf46028c07090206ec0a892b301de3c04463803c8377001c00d815103760fbc8ad8bb7066e0cfc09690528377404c4a284e7125106e624081bb1f8a3b141718777061e06e20ddc481096a14140dd9013128a06d20ddc50f12bd06e60b58f30836b24a427b81b389de27920d4c0dd01b2338a04fc9f90352027c31241a996ea2c7204fc885013e0c340c6409f813e10a402588850ba627e42d78615061e2cea04fc899113a257c1fc8b1d087a03a40038139031a02444948877172e490c165809e831b063427984f714c906364cf84ef1339060677683690b923da41fa83b120ad05ce187804a81772524184899480ef135c04684e300ee05cc26b894101761c4a03bc4d7011a242426b808d183619340c085bd031a248c6058ec30f4e1e8c3a6868f1f5e3fa430886391c8a25e44c583bb1dda25842a38077111208ca0c6c4d7011a05cc7eb895c8303135c04684db0a3105ce26d817309ae1464046417389ae02340b981770612306a0bbc31d052a193430f417389ae24420b4c381000212720b2c06d094104e60d681af000e0f0c305409f8c16151c31e85b909f617b40018945088e3fa45bf8501035a06bc0df81c1045a08ac112879906b2175c92b8ce919aa1bbc11c813f086101be0b6827c801f0b64003800f021e205c1b8823d00de0cd448e829702920c0441e8abe80df003c16c810f000e0dc411e8361065e) (ReplayFast.packedGroup 6 0x2d605a84f914062e2a05ac999142100be30583a70a7608048c78d37005e14da059c56908a5021604186390b5e19e43c885710d3a02147eb81e8810b020c31c85af0cf21e442b88084811317ac4d5408593aa1ea44e340838792020c5ba8a27061e012c05e830d134d020e2e98b75144e277c4d3832307e101de26b8435150901d64e0841f1c6901b61d881fc80a3054c3348e3c8073004403b84dc802302d42b98315214600e403a805109c60042028c051043201b42718083138e2f1451e408380a2138c2738219000a2bfa03ac0510072086418a90a30b862c6c2e980511fba086426a806c80730c5485185c300ea2c9c5a28b551e6a2ba42d8845f240e01445a2864106a6276c2a68c610a2600e429740758b860c5485184b109c6014432085730f022c9421385b100ea1e9c75384eb12ca341c18b89d505d617ac11a89da80eb16c42e980510ae61d342bf85470a9e15342c389db079e3fe41db925e80db02d45ba808d0ae6038a02bc0050ecd00e6198803880a315cc0288b750c41014605a857316ea06840288057060e138c539405789c62d32028c315009500e62f5823480232bcc5b84005800a06ac0418039021e0cbc008800b000e000c01c8005021e067c02881a70356012c0418199065e0cc402b830d060e08bc1058513013a09ec1228c59199a404c6818e6707d202642b28f0280af015c27187791491015e0d08a3f0432292a028c0050072043c1989045065e067c0cc80830356001c0d380510d0a428c72580b30b1a164c00b81d1121a105460e8d0714a901460028039021e0cc419780830096002c0d58fd91bae05a4683403980720cec1648083000a012c0058007034a069c03682d5006202140448051009e02ac13480571fe603ec3d0821900ea436474a865506fa047c0ef816480eb072c0ec81b713b6005c3b18b8311b901460258075170e01440f04089800a002c22084571d1a189c1ba85a71d5a127203ac0750a2639c42e18307152e28cc51a88df0f25021603682d500720cec04180050096001c0d382ff2272404c0138e67010a09a45c38074810b02240ed406d80720cec04180050096001c00581a5034e07b40428825000608bc0f68f8d1962331c66e8247036e248c03690d880730cec04180050096001c001800b0356069c0cb80d30102144401c8f8d01aa02141178cdd19820b84092894881ab012c06a8e67096e12741d183791749035607d84b714f604d2069c1a700610216092891a8107020c19d8f488107001400581a7021e143400f40398016001c53383d2800b0cfc7a480050356023418780e28023038c0464005802200e40cb8337034e002c0d588c31f1a0cfc2418007034a05fc0018005010608f4134804f010a034c65d8cf31aa600d406c88ab0fde00cc357849d1ad245143758d6c81a702ec6858df919aa32ac3f780350d5e1b1c3b68d2d08ee0ac42398df11b3a37dc1cb81ef232902ee15f81371ac902160028d131bde33746b09031010a1fbc0fa8035026e1abc8d687090d3600cc16984ad1c39020e0088197000a001c001803902aa0cdc0d3800b11863e3418a830f067e0c140bf807f010631fc6f78cdd1ac2387c81880351dc234c415390bb08e648dc70e8e6f1c4102e60bf8f8a810741144078d4f11be40043cd86d902f205ec086822d181a36746a181e5191901fe07b8b871945013e13480b9190500e60d5800b09060c1419b830f062a055446181a1009e2ab40cb800702fe000c800879b0db205e40bd8f8b1ac22a2c52f8269045a00e47458d42809f2ab431c817f1fba16ec33d879b0db205e40bd8f8b014a297c6b04011866e06ac461800b0346004419f830f02fe001c24181a71f1a0c1418a8013009e2a2c06381a1155a40043c8857114be1e5c31c845f09ba07cc07b825f04ca00e47458c0112b23a042cf803324a5004619b800b0346069c7c6833f0906001c0bf80110026013e0018def1b123e0466e8d6103ea11cc23b803501b2011c07c81371b9238541cb8f7080230cdc0d588c30016068c18783150022031c683403988be393c776888f038d00466a788df00220c9c01c401199462d5c105400b8356001c0ca819b033a004400582690a222a2c5c380398a260c74651400b833a066c0d58007034a069c03f833f0016435c096813300560adc0fd90451d2639dc0e483d300ae162c2aa8e5d0b4e0e8420c8f1c8017002c0ce819b000e07ec82280d31ced002e03f88c3024e0c540ca8511033a0cfc1828011033606ac003800301060434153845f0176040411e8057015637a455c84bb092e1d8c68880390382197c0058a2b03aa013a01cc0051c7236ac6fd8d211b2638bc1c8813f007207bc06a8fd51665002e0bf83f70cfe1e6c36c817d03f2036407881ef045a0a040058f988203000c1958d4f11be203c0f192370c723dd4013879b22721b64600817d097608b4078cd9d1b4e19746d540bb88be000c85d835301562adc608408380fe230c0ca8511067e00440d582b7010635d45458ea51ff2341a041c07f067e0adc14c88c3062a0654288819d0022066c0d58007010602ec0eb80d380da0f4a05dc2b703f207cc02b829922f2341c18e8f031d96202c4ed40b982023b4a055c59924a901fe03f81a5034e02ac7cb9237184a06f48cb87f7217502ae03f8011032a06ac0d281a70156)))) (q (q (q (ReplayFast.packedGroup 6 0xb7419d8107121e0f4c19f801780961a0400b80f3131d005e340804b0caa117c05582a31d5e005c068811f065233f2055cc7f01560442083c20d02a6054433483b300a20b7419d818710ee041c0e7824d01c23b4c00183d3067e012c7d2823f01f6044c70d8cdd045e08e420e87b0826704cc08f4255800e06b46dd860a846313c40e341c3897e19640e140018c3212fc50780070462140c09c860b10ee286c2a38faf09e21e640e38ee50bc600045068a1e846312fc2b1843d1509070e1b8861882e7283c0f981c3133e02f4186817284570c3c0118138842b177c060c0070182082c104832701ea04c40db81ff0c821a2c3d2800301ea07fc320830f052e008c025860b0462151c630872303be160409e40c18182079a107c0a309c607ca07ac2d91e9203d2096c1cb0eca04b2100c4f1010901a67a484b508be194c24d837900d1076e33b82970f7a02120e3c0430d05052e32780bc808727bc0d780431c6a0b7c10a89c313ea18e44d88ec313361e8c3478983017903a6074814a837b02f4074814b1fda25c2074c20f01d2071c27a892a81d3307c0de820f01d210f40ed85ed0c96258c5ab830912460a2c10080030c16086431c85471eea1e5c3a0861b0cc212ac14190130351083e0ed8c1f0aa2258c2e9831f07e108060e388d083c704dc3cf41db89de07e20e6c08d09c607e20e3c1c71186052a0e3c371037b139c046419f8ca20f643364191817a13cc0fc401984ea06442f68203146a16bc48d819f029a0064197830f0a220a5c7d28125116a3c4200cc2510032293a0cfc4f3173906460c881e704f6248a0cec27b03cd06460f3827b03b62a742e9830d08aa05cc289417792da08040c88b41061605dc5834191840206743d1868f032106768538fd71581064680c8a6a82df0a6c14c823b069a0e520a6c0831769051e8088182826702940e641258fd62e1a090d15b0eed00060908000814f029c59284e303562c9a053c9d109e62c9204bc63920fa3c3c91c40958536129203dc07b012a025c7689243201901ee064921b1da2169c921405b80b601ec0a480a7035e1342053c05b098e069c58e405b814e06ac02d88848163001c0928bb50c260f72053c05b0e25021e1178087014d016e003813300be05fc005847300b60cec198819f0161026e062804a80b7026c087813300be002c003805b05b211cc7c6814c82671404003805b08ea143c5bc405ba026016a058c14716a1016e04d80b1026605fc3b3819f0332067427d847306760cc45908147116629a402d8175199e332c1738cae828f411404d908d05660a642478d7880c3018471441338136052496081bf0a9611d426280210266182c10381b5103206440c6413382924b04058854b098a00842638475037e0c5c04d81330a8e081c0a3816e83230294625822b19ad05be4a2801714ad051e2538945002e29640e38639028d04ce2a581bf1b6610a2058c09b01624b0408784c5006104ae68c8b3507962a6a06bc2d9021d02c623980b1032e004a067c4112312033c5a940bf89c606f2058c47308ea026c3b384fb021e0abc0188051075e10ba04dc0b1035611cc058830f003611d40a480070562357c156846d01ae456c07e80bf099600f4099824b02de418404d812a82671644215844d17f904ae537904d041e078c84e8f1c817f02fc06b915b08ea052400382b1223638f421740d7855a02c40058337000e414a05fc0b1032e11cc00940b18a9649b419b812b000e06fc1568d91002637e47198d6b1c3e347c15f8ddd254d01d68098f30805b06ac28184d7000e06b40d7802d061e2f5c14b80d7116a384c24e83a1205500b60b5802d01623eb46c4402d82d6000c22f81331b1e36346c48bf100ea064c0c88cf91a82308c7db847d005a00941d680be80eb17bc2f880dd090613ec04189c11aa204c404280750c7219e493387990f2e1cbc772874110fa1f9c3e086608267120c27d810900b218e42d786790c821e643c8872f0ae23a9c0c589c1010a13c443e8e350092499c09940db90ea036a0a9c3b302a60082129c66f082619aa05acfaf20fa2e9a008c011016903d600880f481e7004407940fb802203ea02cc01100b1036e00880da8223004408840c180220302128c0110f41093e0088ada849300444a54247802227aa122c0110e5509060088aac847f00447ec40998022026211cc011103908de00891a0846b004456f423380222bc2114c011162908960088b0884470044567421f8022281210dc0111671085e0088b80842b00444fb420b802226f2104c011139d080e0088a88840300445d641ff8022289a0fec011168507e6008897a83e7004450841ef80222e6a0f6c011163d07ae0088a9e83d300445ac41df802228820edc01115c107660088a2483af00445d541d580222f1a0e8c01113d907360088af6838f004452d41c1802228da0dec01114e906de00889a88337004453f41658022294209ec011143904de00884dc826b004472941339202282a045c4eb011504c600885a0825b00448e3412780261e7a059c0e5016504861a98765070204c208fca3d023e13cc4cb411f835630ba08ec0051f8900465ba8010820307344ed40098cae002207cc29d04060c0a078c031021d038e28585d917210356337867308ba11e2069c50710ee0bec0a8811c813f05fc27b84f3013d) (ReplayFast.packedGroup 6 0x2d2016c5ed005901ce03980448047008c0224205840a0112066c0cd0089013e0278044827304e4022400f801e0112117c5ed092108b64a98044844712fc022414182820112106d2430089081e123804483f72afc022416182c201120fbc5ed124907862fb80448123024402241d9a41201120ebc5ed0dd5075643b8044839f3bbc02241c5927a01120dcc371008906c61b08044833b17b4448419390e601120c3c5ed0c89060693a804482fb1d14022416989a601120b1d22d0089057e2c0804482a717b482141519d2e01120a6ce750089051e3dc8044828b17b42bb413b8ab60112095c559008904862f18044823b1784022411b8b8a011208ac5c10089044e21b8044822310f402241078c120112080c60b008903ae002902d0ecd020e0758083136a248c1118a2d0f2215c447c8a92810713cc27884e30a5e071c3e9820b09060d7c93389af00d226e4024808281d7027c4da84f309de26ca072c3d5026d026627d84b0812b1414129400180020532047c15f013101de231809480e70c3c011404d88c204ea022c04509e60132022c045035601cc0e38045011e01dc233408f81ca27a407589dd1396023c5da86390b0a3f5c4dd408f80e6071c047804481d70b7c03981c7008a334c047c069085101ce278804c808b011400283c0808b01340398045014501ce166801a809b01cc5d9804d059901ce026842909f61d9c026c04d08be2c44072864d14e216f45a786811fae25dc32986f915960c345da83271c9901365a58b1101ca193c4bb404589be280201ece4f038a3bb410383690b9201cc83c84810c5a118c02283b3009a3da41fa80eb011e00f40108e9909923a0c2ff40739c9e07147768207022a045c0268073030101e603c806c81cb04040ec800501c9040627981d481cb075c27781d4800300040ff40db923a0cd2067c2970565019658e81690d05016606780ab1fc241bc19b8bd70562016403280d395b23622032c0650316373a02cc33717ae0ac4156810d01a6019402c81e7202e373c3cd86d902fa08b46a1887b1b39034e19b8bd70562048c28180e10a960ab40a4810d02f21b6c3ce80db01a602646c440d3866e09ac91680d3118603d47a5810101ca09fc22940db81b6230c07a86731e963094072810193fa13bc50440db81a604e4305829303ce1ad424e818c81a705340f386b5200206da067c04b015702ac83780cf18ae004c091803f18ae13ec2818ce919822aac67140cf824600fc62b84fb000e02ac023803502ea004c28180cf1af6363479980031b1e04fc0fa8487142d034685580c8819f0c1419d8fdb01f6036c1948d8881573f848378c57197605d46a040998226336c04c405d801603847db8025019101060208f4900b9022e2d78a2e80c304042894033848218e44ed86411692409a017c05d000a00fc003801702a20cdc25c883d03623f140708033030e0184769802f01ee2e1c0458a94805f182c0f0802f0a724402030c05d000e0cdc0a88005007e20f40d880e100663b4c25c81871f8a34cc5c390c6806700fc02e800500660f0202ec009007e1c4a004c061007e017455d83a500b602ac1d581b908d204ec0a892b3130e069c00d8f1d077a0a2421590b10186179c004405d80ba0342058cb8715650176055805b007e006c03080070f72069c069805d242240b4514819d0599018600b805b015624740d3800b007e05fc003815101a202c402e810702220b1c7a3806120aa033c23f91750496004c5a84111820e02ac02d81a70162034c068800700160174908803f02fe005c6d78111002604aa088c1a7007e36bc02d80d3000e002c02e921102fe005c0cb812a820f00fc09b40df81ee2a42069c01702a20cdc276905a81a300fc78e405d802e054402e80cf028a07ec43740cf9e3e0ada058c03f15760eac02d80d081572c7401fc501035600fc25a805b01d205ac03a8f3120de0c42028c19319f100fe25a803f008706ac442403f835614040a880070a0a06bc02d803f066e010c7988eb705e6404400b895f031a01442148db300060ecc612827b1eae03dc04f89aa80a306bc06982552485010e01f83370cee06ac0d785051eda44e48378fab053a00a401280cf22420144409804280a306ac0a3403f8a02016c0d5888502422eda00bc0170a0206bc0d5833b067e07c416a803102a612f41d5805b01be3e9486985971cbd005e0a8801701de0ebc01082db002e0ebc55d80ef02a2047401040178156005c16c875e802f0b6400b833f02a202ac7fa805106760b2401f80b1022229dc0834111858a3f6c7e38124820f05447fa80030c16129c63f8e1b1c420f7405780dd073a07dc5da89cb020e07642ef86390cc5041e6b080471fea000c08d92bf050a3372058c0030c1602c463f8e1b1c420f7405780dd073a07dc4dd89cb104e20ac6b0811b1eed02c604c86771fb63a3414b848d0fd6460440981c706522a3a04cc15f1ea5005e0a880ab255e054405581b106760cfc0a880ab1fea014430582d900963f5c16a80e7002e03ec04c823f1ef60f7419185eb065213a46d640ab800a02ac4c382711576014419d800717de02c419f80ab15760eac0a8898704e221bc19d80f302c606ec74640f38096031400d40d1826e06e2058c0b10a22065c14485248157069c16d803c80a308340a980e1076605440e7866900a2)) (q (ReplayFast.packedGroup 6 0x36403c84b31b2500e6003833b003e0cdc01b86290a0601f401c808b8c520cdc19d8007003e06bc0d6803f011e0ad4045805901d1023e19680d081170cdc19d908d00ca2b4a01cc00119f2063c6a08fe1056900de6c88007003e140c03e80031b1a037419b804b007e363c0d781ad09f600e401b407d9b1a022c001403980023f842378d4102322d3c0c780e9015633e201bc33b1af6001c00181f5066e0aec692873300ca00dc6c5834b1a8100966208039004a007c317862d0c4619dc000803f035a06bc19d83370cde0acc0848c9f18e2027c32e849b0e66329a01ccf5b0001009631686230cee007c00080e903e200fc0de802509360db460a835300723f3c61b40398cee258c000818b02ba31ec635878312f2197480f40258cee03a40f8803f066e01f4049401f803e050c01c80250c4e117c6104025803e00e40a185411f8a3b14380802480cb0cec19b807c804b3f8458e8683015e10447e0847d0252125c09b802502dd00e63168039003e1a0c2a085a2807320f40df811708fa019423d401f803e00e441e81bf022e053c15a8ec7180601961ed813680733b140038fc5000200e4047852900bf01940a24039803e00e419d8fc500be000406a81230182046c0f140d591c6045406040398002060c08780e124a1007e02f8001005e0cdc0c1812320de007c07480391f81007e00f80008183058c19a405f963a0304000833b01aa017c48e84730f3d017e58e80c1066e001c591845f0002494c80e830101da052402f883d03f6061c04740ed88be30ec07640d5824602f2060c0010306038409192c1021630ec80e80f8817b0cec48e40b588060752051ceb7236a0814341409b87ce2f447db408f97e206147794061866a023c70e8def0cb6196400080610492258c48687c90ad5018619a808f0c8200040518dc31c3a018404d40a3a46e3f1c07f409b81f6047c025833f1bde196c04d87a3206a21e204dc7110d1e39644c1823280c30864030402385de008a04ac3e3026d022e5f68100810b34140c58cf4803f2b747c040198002007c1978331062e174c00c81ab047e006c042808b023e292c6138a30811716bc2e983f10a262ba413d864d18322da2042c23f010a07a438181ec810b06ac0cd4019865e0cc40038317003101a610c8164803f00041978331000e0c5c0088019800600642e9869d0f461a3c00f8219023e09ec1f88244803f144c13d844502c9004627d8001065e0cc400383170006230c074809b060a174c007827b0a2649741f881ea801f047c32690bf0f461c4452386710c8e0702000c00f000217e47f680110146000410081c68003003c00f84d7086a0004542806880030044007801f1d92282405180011e960c14117808480d313bc007801f1d92028c00889fd0c7a02d4007801f1d9227f4000c7990eae004431e800f003e135c05185af011601a4000408b8f321d5c84583570a1d01a626382d901a9007e00780a3003e00042638069202206b40d782d91e5a3c5c0cf863f0a8e022c27789c513fe02543ad87a30eea3a9c0e5831701ed0256007801f000201a400881af035a02f416c819f0146131c8088f170a8e022c277868f20322672045c01113f2282c044876b203e1d6c18b868f0116043a044c48520a1007e05180110cb2007c2778084803f003c00f80110182001c00180a3088a1e6439780890a06174c2d784fb0fb627e404a85f1192a2e3c5c882271339030632080a3003e004422287910ae23a9c18b8659001e02f425a802c8113003c05189e50faa030400084ef1252499c04489e68183003c03481b4803f007c06081b31251030600f87d5001e028c933806913ce022400040958c723c243cc872f10fa1e5c3a0874d09de19042d784250afe163c3fe8516803f003c0608001098e01a429080f5138a35ac28381ad035e10ec04a801f08f23c5c6fc90391e4903d600780690a42131c16c89931e5a3c5c1d38eeb2225030605180110cb2021405180110c7202f478487990e5e003c2d783b9007e141c20d83d11dfa02941ab8f9d0319028e003800f01460444080854702a204542d581d5024205f400881c30002190431c800302e613ec27786790b1e02f4048840f035a06bc3cc879703520db416588210e661cbc77287411552079409d876b0a2e1f9c4f389a5027e285c43340a3801e070c11881728113190400884450f2215c475387990e9a3b942d78533012e14c48e580150486022201ec5eb2475003e00780110146052c4e3400f8a5e00f400889d51fae26d400781db163900f629789d5138e283c0088fd7136a3b0c3d1868f0c723fa44cf4011802203d40984011807a001c00881d105be082411b8073018204f40b48eed0a86077a060c03d00e60b7c11b82090022074406087a71dca03d40ff811b000e46cc0ef811d020d030608d8ec30416084c0e384f103e500f600881d1041e135c07a81ff05be08243268297046e0c3c01e8327206a0dfc09e40a389c6028a008c1f3043e3f5c008820904160c9c32690350f4e1bd4060812d0eb206da060c0c1077207ca060c0c1027a16dc0af8595042a0c5c7d24215836e030409e850905be08243268e45046d057e116821504150306003811502be08b411a80c0843f13bc10f417d800e04840be403d8bda00f2022c22b0089070e0e1804480f701ec02240b58bda) (ReplayFast.packedGroup 6 0x74a01dc04b021e02dc1578da48047000c2108023074e2f62019c01d0332005a013c01d032e0654019802710261274011c031004500ce00e8199005b069c0784027803a009c12580050705009e19f800f001a00740cb8199032a001c0e9817f245200cc0eb807e804b121c05c401189d20092007c03f000a3c7401f803b004e0ab402d866f0ca2001c339801b02fe0044016800f03cd00b6063803c801f003c015c27b2059009e01d802f05b200fc013817f0032001c0d3803f008219cc46383d307160694036800b056e19bc447802d0e66059c6a38cb303ce372407b8c9b11ae06a44544027808200fc01d802f01ce0cfc15b80ad004e19cc463802a808300ec1508040807f00b400f40238822008a016c03b005a00640bf8fb8801f0c3c18288df001d00de2738224805b00dc16c803b000e00b4461804100360adc01781a7034a065c03586730e6609a4463806d082202c201bc8c3163900b601d830f118600b40cb8122805b00ec01f83371fce00ec182810d02aa05e436d879d21060ab401f867321ae03f46e5802d000200dc07b8e7d246e1c6c09a403f8972016a01dc01d01ae05fc00c4039806e0c2c841879b0db205e40ad9258806f08a42778224805707242b383d2803b000400e802a806704040018ef307ba2f3c24380ba802b0074000400d834209040d08039061640043c88e690e86018c10c8037000200cc7ee883f1c4e00347f884ff066200543bf8bc3000e084406381ce8073068431c8033014e3c243cc85bb10b600dc136845f090600045a284f116620d4c4ed80491d7e038c09083170422001c7318a8a806f05fc01c817f02d600cc09b8126806706841208639006e2ba45a284f3000209b40199239012e13c454589db05d62cc2019c1a1006e2d14279826d00022ba4003920703b207140898feb1c4e151c6308032806f00ec01b8317001b0684120830b1fe20034800403b8342090401d803f02da2a2c7f88015803613c410c8bc3108617ac1758015163100fe18589e2806f0684120830b006e40043c887431cd200fc2c48ff0807f068454581d91786086427f403782d601ba019c24100660c2c4ed403380662c6414a89da804b00d411c830d060e086a011cb2d042e193c57c401d808a0cdc19d80cf008a05fc00e801f235206bc0d68025000e008c06686f302010096022833b000e0cb4822800302fe007c1f387eb02fe020c13d8d4b023e063c04e401d806e05240bf8c531fc201140128337000e007c7e28ec5235220f407e81c9003a007c01f81150145007609b85c9003900fe02f8db2806f0114196833b02fe036a012c025009a011419d803f0ce600dc0bf91a90de602a2026c04505ee013433b87bc809b05fc58e4017805e005a023c0431c3d011601283e7005a00947eb87ea8087001c7eb8317052e2f5c7d2830f0fd6088446783e7024a00b4075800080730f9c00f4037807e0b640598672806b00dc01a8884806f00d40d58712806b00dc00280350086023411189791e7e00d4021808d044625e44978fd712463b0c3d38ee5007201144ba91b312e5010e27580008073001c0398101035a06bc0104035806a1c4c0218035918600d401bc00509e6000201ac005000200d44bc86390af100d60e681ab032100c60448d63090e38aa016cf371a26063c6b04017802e043a015c16b003d008609d812b004100a60148137003e068c015801b005a031c0618031081200ac5f4801a80630fe4014802b03260134389902d047601dc07c8099006a361c6ae8e1702b6122c018403589fa00d424384851ab500d61e3803102b636146c183db1e723602018cff703dd00b678e802b800a007a014c025000206ac0128001034600140098712804b05fc00fc001005606140c4802519e600b4003801f016a06bc0d6803f005600c408880290a0e04041068635104211bc4634031800240347eb8c1502b2055c27c8b2e805300b4003801f016a00940dc81af035a00fc0158001031606140a0817d022205442838101041a0a4c41083a7059604ec23e8059006203240148387093e022c6b04031804a007c003803f04d62214045849e804b007c01681b9000e00940008fe100ca2f5c01880b509e613e404f8fb7008e339c08180cb0a060832018c065006100b601a8065006a0cdc19d802d000e007c01f8001005606140c48cf30006354c025906f197605d44b180e9037a021c0ae845f24a608f40308978806b00b401580010316061400f803120de358400380011fc2000c66e8d311f02258c0f8815d1bde174c48a81f903ea11540294031805600040c58070805b001c00f81af005600040c58189005a00c404281831fc2026c677821d1f56020c656827b02e213cc48a4031805a00ac000818b030a00e46b0402d866e007c0d78001005606140c480bd1fc233cc14b808e8057000401a80d3000200d401580511b1100ae0128fe1003e00d400381af007e00dc06b812f00ce3edc0f880310056040c08280cb008e3b8c28190d9005a01ea01bc035006e011e3f980008073017410e809a806f007c2818fb7003e40447f6833f004a3f8401a8007007e040c54c80cb056e00dc5f881530c3900de00381af02723a2c03d4035866e0cec003801f035a00fc27d8001006e18a46c78d7b000600e428382b51fc23504023818f090e33e48378cc1006a))) (q (q (ReplayFast.packedGroup 4 0x7a000c0131fc2049c0004013800a004c86b81a3066e3a4200bc1b10ce5003e00e81ab001e001400e400f803a006c01280c5001e043400e8023004a006c0aa81790dae1b6c734879d210600dc05f91870131003e007801d002e008c0ca8199032e446c00c813707b6009400383e1003611f430e8c030c5a2ffc013833f056e3a4c015c269170e037a013c01d01e6009600780172236007400c813707b640ac1f080e50046066401281bb1f4900960cc80ef074607dc2038aaf0059006600e80230332011c007801d002e008c00d911b032a35ac71b80990056121c00c4023802e00740078023001a009404a80052236026401580271c6d009600e8005001e005c88d8023001a03bc00e8099005600cc0ce8137004a352400990d70676068a019c00f223600ac01c803b095238dc1ed80328077003c00c802a8073009c64f4033801e00ac019861d021a086401c4033801e00ac0138bdf1b1e33a4237805502ea012a015c4e702ed009e254801989c649c200bc01d02fe003c00b8023001a001c002800300323c7453192290055009609b80748047144400e4017803a066400b801d0046001400d4023803a008c0cc804317d1008e00e8197033206540bf800f001a00cc0138007000a000c5f480231ace346c7188025090e34d401d80bb055a) (ReplayFast.packedGroup 3 0x230c16c8009002d0006010801100020cfc19b802f1f4a0074009800d003e079c46b8bdf1f0205fc0d2800b004612a405d851c803b008400e801e8043004c00f80111fbe001407940118026007c0d38005034a003c0088007000206047988021026e078478e401181ce3eaa000c013003e00440028f1d0002003c10340238a22003c00b8005034e002c003817700460cdc0d180290062203c0b080c701020e24010818105d1008e00780170a22008a008c01d0021008e128804a803b069c0058f8e8023012c2888057001e024400840198cb2093c09980a500d10006000801318a60014003800f2026051c78e40138356)) (q (ReplayFast.packedGroup 2 0x46ec001884b001604dc675400b849e00640528202800700040aa800f033206ac002801b0f361b640bd87911cd207740cb81a5034e05fc1f380070006013c015800b208a04dc0508c9d1c3e230468f400d85b2005a005c0a70002055400588df0642461c546400b8002055472b8fcd023d000600f8001001e) (q (ReplayFast.packedGroup 1 0x400781ab000a065c001814d1e39000e0d5800f000a0024006801b000603ec128821900160c34523400b89ce07f2001c001001e06ac0028009001a) (ReplayFast.packedGroup 0 0xd40018001000a066400a40058006003c003807303f63e92001c00102d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27915 : (runProg 6 (evenMask 217) (s27915,get4 s27915 0) p27915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [13] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4341 := (m.poolC true [26, 47] [1] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s27915 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4161 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1006 68),Z5025,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u47 Z1995 47),(R (R Z6028 u64 64) u128 128),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨Z2904,(R (R Z7747 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z173 68),Z4518,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),(R Z5183 u86 86),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z6626 u64 64) u128 128),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,(R (R Z3183 u46 46) u61 61)⟩,⟨⟨(R u65 Z424 65),(R Z4746 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1498,(R Z5474 u91 91),Z1498,Z1498⟩,⟨(R u80 Z2493 80),(R (R Z6970 u64 64) u128 128),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3574⟩,⟨⟨Z716,(R Z4885 u78 78),Z716,Z716⟩,⟨Z1808,Z5723,Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z7362,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4226,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),Z5049,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2038,Z6146,Z2038,Z2038⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7796 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z237,Z4594,Z237,Z237⟩,⟨(R u90 Z1315 90),Z5224,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2239,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2239,Z2239⟩,Z3359⟩,⟨⟨Z517,(R Z4773 u78 78),Z517,Z517⟩,⟨(R u63 Z1568 63),(R Z5500 u91 91),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2605,(R (R Z7036 u64 64) u128 128),Z2605,Z2605⟩,Z3635⟩,⟨⟨Z742,(R Z4914 u86 86),Z742,Z742⟩,⟨(R u68 Z1848 68),Z5798,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),(R (R Z7538 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4342 u91 91),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1131,(R (R Z5100 u86 86) u91 91),Z1131,Z1131⟩,⟨Z2067,(R (R Z6292 u64 64) u128 128),Z2067,Z2067⟩,(R u63 (R u57 Z3000 57) 63)⟩,⟨⟨Z317,Z4649,Z317,Z317⟩,⟨Z1349,Z5282,Z1349,Z1349⟩,⟨Z2276,(R (R Z6778 u64 64) u128 128),Z2276,Z2276⟩,Z3420⟩,⟨⟨(R u68 Z574 68),(R (R Z4818 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 (R u80 Z1646 80) 96),Z5556,(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨Z2661,(R (R Z7187 u64 64) u128 128),Z2661,Z2661⟩,Z3732⟩,⟨⟨Z877,(R Z4954 u91 91),Z877,Z877⟩,⟨(R u117 Z1907 117),(R Z5829 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z7603,(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4398,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1169,(R Z5142 u86 86),Z1169,Z1169⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6470,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u80 (R u68 Z365 68) 80),Z4699,(R u80 (R u68 Z365 68) 80),(R u80 (R u68 Z365 68) 80)⟩,⟨Z1450,Z5310,Z1450,Z1450⟩,⟨(R u47 Z2403 47),(R Z6865 u46 46),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3496⟩,⟨⟨Z621,(R Z4856 u78 78),Z621,Z621⟩,⟨(R u106 Z1746 106),(R Z5655 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2703,(R (R Z7264 u64 64) u128 128),Z2703,Z2703⟩,Z3792⟩,⟨⟨(R Z968 u91 91),Z4977,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1964,Z5860,Z1964,Z1964⟩,⟨(R u117 Z2833 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4170 u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1013 68),(R Z5030 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,Z6058,Z2010,Z2010⟩,⟨(R Z2909 u128 128),(R Z7759 u46 46),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u1 Z186 1),Z4526,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1216 96),(R Z5190 u86 86),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2198,(R Z6638 u46 46),Z2198,Z2198⟩,(R Z3208 u128 128)⟩,⟨⟨(R u65 Z431 65),(R (R Z4751 u78 78) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1509,(R Z5479 u91 91),Z1509,Z1509⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6981 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3583⟩,⟨⟨(R u47 Z720 47),(R Z4890 u78 78),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1816,(R Z5729 u109 109),Z1816,Z1816⟩,⟨(R u53 Z2735 53),(R (R Z7369 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4238,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,(R (R Z5058 u86 86) u91 91),Z1082,Z1082⟩,⟨Z2046,(R (R Z6166 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u121 Z2938 121),(R (R Z7822 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z250,Z4606,Z250,Z250⟩,⟨(R u90 Z1322 90),Z5232,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2248,Z6718,Z2248,Z2248⟩,Z3376⟩,⟨⟨(R Z540 u91 91),(R (R Z4801 u78 78) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u63 Z1572 63),Z5528,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R Z2611 u122 122),(R (R Z7106 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3645⟩,⟨⟨(R u80 Z793 80),(R Z4919 u86 86),(R u80 Z793 80),(R u80 Z793 80)⟩,⟨(R u68 Z1857 68),Z5809,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4354 u91 91),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1146,(R (R Z5107 u86 86) u109 109),Z1146,Z1146⟩,⟨Z2072,Z6402,Z2072,Z2072⟩,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z328,Z4656,Z328,Z328⟩,⟨Z1394,(R Z5287 u109 109),Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z6809,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3427⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R Z4823 u78 78),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨(R u1 Z1663 1),(R Z5561 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,(R Z7223 u46 46),Z2667,Z2667⟩,Z3739⟩,⟨⟨(R Z913 u86 86),(R Z4959 u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1925,(R Z5835 u109 109),Z1925,Z1925⟩,⟨(R u117 Z2785 117),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4021 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4411,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1176,(R Z5161 u86 86),Z1176,Z1176⟩,⟨(R u106 Z2163 106),Z6498,(R u106 Z2163 106),(R u106 Z2163 106)⟩,Z3098⟩,⟨⟨(R u68 Z372 68),Z4722,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1472 u61 61),(R Z5424 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 (R u47 Z2409 47) 63),(R (R Z6877 u64 64) u128 128),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,Z3505⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4870 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u106 Z1755 106),(R Z5680 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2707,(R (R Z7286 u64 64) u128 128),Z2707,Z2707⟩,Z3806⟩,⟨⟨(R u4 Z976 4),Z4998,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1968,Z5958,Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R Z7693 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4184 u86 86),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1023,(R Z5034 u109 109),Z1023,Z1023⟩,⟨(R Z2025 u111 111),(R (R Z6100 u64 64) u128 128),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2916 57),(R (R Z7768 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4540,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1231 u86 86),(R Z5213 u91 91),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2223,(R Z6658 u46 46),Z2223,Z2223⟩,Z3337⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R (R Z4757 u78 78) u86 86),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R u96 Z1530 96),(R (R Z5484 u91 91) u109 109),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7005 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3591⟩,⟨⟨(R u47 Z724 47),(R Z4898 u78 78),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u4 Z1827 4),Z5736,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4248,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1091,(R Z5066 u86 86),Z1091,Z1091⟩,⟨Z2055,(R Z6218 u46 46),Z2055,Z2055⟩,⟨(R u121 Z2942 121),(R (R Z7836 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4622 u109 109),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u90 Z1331 90),Z5251,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R Z2266 u42 42),(R (R Z6730 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3386⟩,⟨⟨(R Z545 u91 91),(R (R Z4806 u78 78) u91 91),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u96 Z1587 96),Z5535,(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2635,(R (R Z7144 u64 64) u128 128),Z2635,Z2635⟩,Z3677⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4926,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨(R u68 Z1863 68),(R Z5818 u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3963⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4364 u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,(R Z5113 u86 86),Z1156,Z1156⟩,⟨Z2078,Z6426,Z2078,Z2078⟩,(R u121 Z3027 121)⟩,⟨⟨Z334,Z4664,Z334,Z334⟩,⟨(R Z1419 u32 32),Z5292,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2293,(R (R Z6828 u64 64) u128 128),Z2293,Z2293⟩,Z3443⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R Z4842 u78 78),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨(R u65 Z1698 65),Z5566,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2693,(R Z7244 u46 46),Z2693,Z2693⟩,Z3763⟩,⟨⟨Z940,Z4967,Z940,Z940⟩,⟨(R Z1948 u46 46),Z5843,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),(R (R Z7651 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4482 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1180,(R (R Z5168 u86 86) u109 109),Z1180,Z1180⟩,⟨(R u106 Z2173 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R Z3102 u122 122)⟩,⟨⟨(R u68 Z379 68),(R (R Z4736 u78 78) u91 91),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1479,(R Z5429 u91 91),Z1479,Z1479⟩,⟨(R u63 (R u47 Z2415 47) 63),(R (R Z6900 u64 64) u128 128),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,Z3534⟩,⟨⟨Z657,(R (R Z4876 u78 78) u109 109),Z657,Z657⟩,⟨Z1789,(R Z5684 u109 109),Z1789,Z1789⟩,⟨Z2714,(R Z7328 u46 46),Z2714,Z2714⟩,Z3827⟩,⟨⟨(R u4 Z984 4),(R Z5004 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1973,Z5986,Z1973,Z1973⟩,⟨Z2878,(R (R Z7711 u64 64) u128 128),Z2878,Z2878⟩,(R (R Z4132 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4218,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1041 53),Z5040,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2029 u111 111),Z6126,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2922 57),(R (R Z7781 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4589 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5217 u91 91),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2235,(R (R Z6672 u64 64) u128 128),Z2235,Z2235⟩,Z3352⟩,⟨⟨Z493,(R (R Z4764 u78 78) u86 86),Z493,Z493⟩,⟨Z1564,(R Z5489 u91 91),Z1564,Z1564⟩,⟨Z2582,(R Z7023 u46 46),Z2582,Z2582⟩,Z3596⟩,⟨⟨(R u80 Z734 80),(R Z4907 u86 86),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨(R u4 Z1834 4),(R Z5792 u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4336 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R (R Z5088 u86 86) u91 91),Z1100,Z1100⟩,⟨Z2060,Z6266,Z2060,Z2060⟩,⟨(R u57 Z2947 57),(R (R Z7848 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z303,(R Z4638 u109 109),Z303,Z303⟩,⟨(R (R u90 Z1339 90) u122 122),Z5264,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u106 Z2271 106),(R Z6760 u46 46),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3413⟩,⟨⟨(R u4 Z555 4),(R (R Z4811 u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1637 96),Z5540,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2648,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2648,Z2648⟩,Z3725⟩,⟨⟨(R u65 Z843 65),Z4932,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u53 Z1879 53),(R Z5823 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2760 53),Z7588,(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z3990 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4392 u109 109),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1162,(R Z5135 u86 86),Z1162,Z1162⟩,⟨Z2082,(R (R Z6448 u64 64) u128 128),Z2082,Z2082⟩,Z3052⟩,⟨⟨(R u4 Z346 4),Z4674,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z5296,(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u106 Z2386 106),(R (R Z6847 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3456⟩,⟨⟨Z603,(R Z4852 u78 78),Z603,Z603⟩,⟨Z1724,Z5570,Z1724,Z1724⟩,⟨Z2698,(R (R Z7256 u64 64) u128 128),Z2698,Z2698⟩,Z3784⟩,⟨⟨Z956,Z4973,Z956,Z956⟩,⟨Z1959,Z5848,Z1959,Z1959⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7666 u64 64) u128 128),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,Z4086⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4498,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1185,(R Z5173 u86 86),Z1185,Z1185⟩,⟨(R (R u106 Z2183 106) u122 122),Z6582,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R (R (R Z3179 u46 46) u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),(R Z4742 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,(R Z5455 u91 91),Z1487,Z1487⟩,⟨(R u63 (R u47 Z2421 47) 63),(R (R Z6931 u64 64) u128 128),(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,Z3545⟩,⟨⟨(R (R Z675 u16 16) u46 46),(R (R Z4880 u78 78) u109 109),(R (R Z675 u16 16) u46 46),(R (R Z675 u16 16) u46 46)⟩,⟨Z1796,(R Z5717 u109 109),Z1796,Z1796⟩,⟨Z2718,(R Z7349 u46 46),Z2718,Z2718⟩,Z3831⟩,⟨⟨(R u4 Z990 4),(R Z5021 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1977,(R Z6014 u46 46),Z1977,Z1977⟩,⟨(R Z2883 u64 64),(R (R (R Z7729 u46 46) u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,(R Z4154 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4162 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1008 68),Z5026,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2004,Z6030,Z2004,Z2004⟩,⟨(R Z2906 u128 128),(R Z7750 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u68 Z174 68),Z4520,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1207 u32 32),(R Z5184 u86 86),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2189,(R (R Z6628 u64 64) u128 128),Z2189,Z2189⟩,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u65 Z427 65),(R Z4747 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1499,(R Z5475 u91 91),Z1499,Z1499⟩,⟨(R u80 Z2495 80),Z6972,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3575⟩,⟨⟨Z717,(R Z4886 u78 78),Z717,Z717⟩,⟨Z1813,(R Z5725 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z7363,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1069 117),Z5051,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2041,Z6150,Z2041,Z2041⟩,⟨(R u121 Z2935 121),(R (R Z7807 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z242,Z4596,Z242,Z242⟩,⟨(R u90 Z1316 90),(R Z5227 u109 109),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R Z2240 u111 111),(R (R (R Z6700 u46 46) u64 64) u128 128),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3372⟩,⟨⟨Z518,(R (R Z4776 u78 78) u109 109),Z518,Z518⟩,⟨(R u63 Z1569 63),Z5521,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2607 u122 122),(R (R Z7052 u64 64) u128 128),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3641⟩,⟨⟨(R Z757 u111 111),(R Z4915 u86 86),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1851 68),Z5799,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),(R (R Z7545 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4343 u91 91),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1134,(R Z5103 u86 86),Z1134,Z1134⟩,⟨Z2068,Z6354,Z2068,Z2068⟩,(R u57 Z3001 57)⟩,⟨⟨Z322,Z4650,Z322,Z322⟩,⟨Z1358,Z5283,Z1358,Z1358⟩,⟨Z2278,Z6798,Z2278,Z2278⟩,Z3422⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R Z4819 u78 78),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨(R u96 (R u80 Z1649 80) 96),Z5557,(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨Z2663,(R (R Z7214 u64 64) u128 128),Z2663,Z2663⟩,Z3733⟩,⟨⟨(R Z885 u26 26),(R Z4955 u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1909 117),(R Z5830 u109 109),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2781 117),(R (R Z7604 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4402,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1172,(R Z5146 u86 86),Z1172,Z1172⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6474,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z366 68),Z4702,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1469 u61 61),(R Z5419 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R (R Z6873 u64 64) u128 128),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3498⟩,⟨⟨Z637,(R Z4857 u78 78),Z637,Z637⟩,⟨(R u106 Z1749 106),Z5660,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2704,(R (R Z7277 u64 64) u128 128),Z2704,Z2704⟩,Z3801⟩,⟨⟨(R Z969 u91 91),Z4993,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1965,Z5864,Z1965,Z1965⟩,⟨(R u117 Z2835 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4174 u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1015 68),(R Z5031 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2013,(R Z6086 u46 46),Z2013,Z2013⟩,⟨(R Z2910 u128 128),(R (R Z7762 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z202 65),Z4528,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1217 96),(R Z5208 u91 91),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u47 Z2207 47),Z6646,(R u47 Z2207 47),(R u47 Z2207 47)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z436,(R (R (R Z4753 u78 78) u86 86) u91 91),Z436,Z436⟩,⟨Z1510,(R (R Z5481 u91 91) u109 109),Z1510,Z1510⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6991 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3585⟩,⟨⟨(R u47 Z721 47),(R Z4891 u78 78),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1818,(R Z5730 u109 109),Z1818,Z1818⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7382 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4239,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1087,(R Z5059 u86 86),Z1087,Z1087⟩,⟨Z2047,(R (R Z6168 u64 64) u128 128),Z2047,Z2047⟩,⟨(R u121 Z2939 121),(R (R Z7826 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z251,Z4610,Z251,Z251⟩,⟨(R u90 Z1325 90),Z5233,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2252,Z6720,Z2252,Z2252⟩,Z3382⟩,⟨⟨Z541,(R (R Z4802 u78 78) u91 91),Z541,Z541⟩,⟨(R u63 Z1573 63),Z5530,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2613,(R (R Z7117 u64 64) u128 128),Z2613,Z2613⟩,Z3647⟩,⟨⟨(R u96 (R u80 Z794 80) 96),(R Z4922 u91 91),(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨(R u68 Z1859 68),Z5812,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,(R (R Z7566 u64 64) u128 128),Z2753,Z2753⟩,Z3886⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4358 u91 91),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1151,(R Z5108 u86 86),Z1151,Z1151⟩,⟨Z2073,Z6406,Z2073,Z2073⟩,(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z329,Z4657,Z329,Z329⟩,⟨Z1403,(R Z5288 u109 109),Z1403,Z1403⟩,⟨(R u106 Z2282 106),(R Z6814 u46 46),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3428⟩,⟨⟨(R u68 Z586 68),(R Z4824 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1668 1),(R Z5562 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2668,(R (R Z7226 u64 64) u128 128),Z2668,Z2668⟩,Z3741⟩,⟨⟨Z917,(R Z4962 u91 91),Z917,Z917⟩,⟨Z1931,Z5838,Z1931,Z1931⟩,⟨(R u117 Z2787 117),(R Z7639 u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4023 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4414,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1177,(R Z5162 u86 86),Z1177,Z1177⟩,⟨(R u106 Z2164 106),Z6500,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u68 Z373 68),Z4724,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1473 u61 61),(R Z5425 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u63 (R u47 Z2411 47) 63),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3506⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4872 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1761,(R Z5681 u109 109),Z1761,Z1761⟩,⟨Z2709,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2709,Z2709⟩,Z3809⟩,⟨⟨(R u4 Z978 4),Z4999,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1970,Z5974,Z1970,Z1970⟩,⟨(R u117 Z2848 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4194 u91 91),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u53 Z1027 53),Z5037,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2026,Z6102,Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R Z7772 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4543,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,(R (R Z5214 u91 91) u109 109),Z1235,Z1235⟩,⟨Z2224,Z6666,Z2224,Z2224⟩,Z3339⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R (R Z4759 u78 78) u86 86),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨(R u90 Z1533 90),(R (R Z5485 u91 91) u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7008 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3593⟩,⟨⟨(R u47 Z725 47),(R Z4899 u78 78),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u4 Z1828 4),Z5741,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R (R Z7397 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R Z4314 u91 91),Z35,Z35⟩,⟨Z1093,(R Z5069 u86 86),Z1093,Z1093⟩,⟨Z2057,(R (R Z6230 u64 64) u128 128),Z2057,Z2057⟩,⟨(R u121 Z2943 121),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4624 u109 109),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R u90 Z1336 90) u122 122),Z5259,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨Z2267,Z6740,Z2267,Z2267⟩,Z3388⟩,⟨⟨Z546,(R (R Z4808 u78 78) u91 91),Z546,Z546⟩,⟨Z1593,Z5536,Z1593,Z1593⟩,⟨Z2639,(R (R Z7151 u64 64) u128 128),Z2639,Z2639⟩,Z3689⟩,⟨⟨Z811,Z4928,Z811,Z811⟩,⟨(R u68 Z1864 68),(R Z5819 u109 109),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),Z7578,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3966⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4374,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1158,(R (R Z5130 u86 86) u109 109),Z1158,Z1158⟩,⟨Z2079,Z6430,Z2079,Z2079⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z335 4),Z4665,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5293,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u47 Z2308 47),(R Z6835 u46 46),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3445⟩,⟨⟨(R u68 Z592 68),(R Z4846 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),Z5567,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2694,(R (R Z7247 u64 64) u128 128),Z2694,Z2694⟩,Z3776⟩,⟨⟨Z941,Z4968,Z941,Z941⟩,⟨(R Z1949 u46 46),Z5844,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z7656 u46 46),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩,Z4053⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4483 u109 109),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1181,(R (R Z5169 u86 86) u109 109),Z1181,Z1181⟩,⟨(R u106 Z2175 106),(R Z6556 u46 46),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R (R Z3104 u122 122) u128 128)⟩,⟨⟨Z387,(R Z4737 u78 78),Z387,Z387⟩,⟨Z1481,(R (R Z5446 u91 91) u109 109),Z1481,Z1481⟩,⟨(R u63 (R u47 Z2417 47) 63),(R (R Z6916 u64 64) u128 128),(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,Z3538⟩,⟨⟨Z658,(R (R Z4877 u78 78) u109 109),Z658,Z658⟩,⟨Z1790,Z5689,Z1790,Z1790⟩,⟨Z2715,(R (R Z7331 u64 64) u128 128),Z2715,Z2715⟩,Z3828⟩,⟨⟨(R u4 Z986 4),Z5005,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1974,Z6002,Z1974,Z1974⟩,⟨(R Z2880 u64 64),(R Z7719 u46 46),(R Z2880 u64 64),(R Z2880 u64 64)⟩,(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4220,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1062 117),Z5044,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6134,Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R (R Z7786 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4590 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5218 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R Z2236 u111 111),Z6682,(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3353⟩,⟨⟨Z499,(R (R Z4765 u78 78) u86 86),Z499,Z499⟩,⟨Z1565,(R Z5490 u91 91),Z1565,Z1565⟩,⟨Z2585,(R (R Z7026 u64 64) u128 128),Z2585,Z2585⟩,Z3613⟩,⟨⟨(R u80 Z736 80),(R Z4910 u86 86),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨(R u4 Z1836 4),(R Z5794 u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z7518 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4338 u91 91) u109 109),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1101,(R (R Z5090 u86 86) u91 91),Z1101,Z1101⟩,⟨Z2061,Z6270,Z2061,Z2061⟩,⟨(R u57 Z2948 57),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z304,(R Z4639 u109 109),Z304,Z304⟩,⟨(R (R u90 Z1340 90) u122 122),(R Z5277 u109 109),(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u106 Z2272 106),(R (R Z6763 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3415⟩,⟨⟨(R u4 Z560 4),(R Z4814 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5551 u109 109),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2649,(R (R Z7172 u64 64) u128 128),Z2649,Z2649⟩,Z3726⟩,⟨⟨(R u65 Z849 65),Z4933,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u53 Z1885 53),(R Z5824 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),(R Z7593 u46 46),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4393,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1165,(R Z5136 u86 86),Z1165,Z1165⟩,⟨Z2083,Z6450,Z2083,Z2083⟩,Z3068⟩,⟨⟨(R u4 Z347 4),Z4678,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u96 Z1438 96),Z5300,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u106 Z2391 106),(R Z6852 u46 46),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3458⟩,⟨⟨Z609,(R Z4853 u78 78),Z609,Z609⟩,⟨(R Z1734 u42 42),Z5575,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2699,Z7258,Z2699,Z2699⟩,Z3786⟩,⟨⟨(R Z964 u91 91),Z4974,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1961,Z5850,Z1961,Z1961⟩,⟨(R u53 Z2819 53),(R (R Z7672 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4087⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4502,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,(R Z5174 u86 86),Z1186,Z1186⟩,⟨(R (R u106 Z2185 106) u122 122),Z6584,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z4743 u78 78) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1495,(R (R Z5456 u91 91) u109 109),Z1495,Z1495⟩,⟨Z2454,(R (R Z6958 u64 64) u128 128),Z2454,Z2454⟩,Z3546⟩,⟨⟨(R (R Z676 u16 16) u46 46),(R (R Z4881 u78 78) u109 109),(R (R Z676 u16 16) u46 46),(R (R Z676 u16 16) u46 46)⟩,⟨Z1797,Z5718,Z1797,Z1797⟩,⟨(R u53 Z2721 53),(R (R Z7352 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3835⟩,⟨⟨(R u68 Z999 68),Z5022,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u47 Z1982 47),(R Z6016 u46 46),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨Z2895,(R (R Z7732 u64 64) u128 128),Z2895,Z2895⟩,(R Z4156 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4164 u86 86),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z1010 68),Z5027,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2007,Z6034,Z2007,Z2007⟩,⟨(R Z2907 u128 128),(R (R Z7753 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4522 u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1208 u32 32),(R Z5185 u86 86),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u47 Z2194 47),Z6630,(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R (R Z3206 u122 122) u128 128)⟩,⟨⟨(R u65 Z428 65),(R Z4748 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1500,(R Z5476 u91 91),Z1500,Z1500⟩,⟨(R u80 Z2498 80),Z6973,(R u80 Z2498 80),(R u80 Z2498 80)⟩,Z3579⟩,⟨⟨(R u47 Z718 47),(R Z4887 u78 78),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1814,(R Z5726 u109 109),Z1814,Z1814⟩,⟨(R u53 Z2729 53),Z7364,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4230,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5052,Z1077,Z1077⟩,⟨Z2042,(R Z6154 u46 46),Z2042,Z2042⟩,⟨(R u121 Z2936 121),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z248,Z4598,Z248,Z248⟩,⟨(R u90 Z1317 90),Z5228,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R Z2241 u111 111),(R (R Z6710 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3373⟩,⟨⟨Z523,(R Z4777 u78 78),Z523,Z523⟩,⟨Z1570,(R Z5524 u109 109),Z1570,Z1570⟩,⟨(R Z2608 u122 122),(R (R Z7067 u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3642⟩,⟨⟨(R u96 (R u80 Z790 80) 96),(R Z4916 u86 86),(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨(R u68 Z1853 68),Z5800,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R (R Z7556 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4344 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1135,(R Z5104 u86 86),Z1135,Z1135⟩,⟨Z2070,(R (R Z6398 u64 64) u128 128),Z2070,Z2070⟩,(R u57 Z3002 57)⟩,⟨⟨Z323,Z4652,Z323,Z323⟩,⟨Z1363,(R Z5285 u109 109),Z1363,Z1363⟩,⟨(R u106 Z2279 106),(R Z6802 u46 46),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3424⟩,⟨⟨(R u68 Z580 68),(R Z4820 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5559 u109 109),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2665,Z7217,Z2665,Z2665⟩,Z3737⟩,⟨⟨(R u90 Z899 90),(R Z4957 u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u117 Z1913 117),(R Z5832 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),(R Z7619 u46 46),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4406,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1174,(R (R Z5157 u86 86) u109 109),Z1174,Z1174⟩,⟨(R u121 Z2123 121),(R (R Z6490 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3086⟩,⟨⟨(R u68 Z367 68),Z4704,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1470 u61 61),(R Z5422 u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u47 Z2406 47),(R Z6874 u46 46),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3501⟩,⟨⟨Z639,(R (R Z4868 u78 78) u109 109),Z639,Z639⟩,⟨Z1750,(R Z5672 u109 109),Z1750,Z1750⟩,⟨Z2705,(R Z7279 u46 46),Z2705,Z2705⟩,Z3803⟩,⟨⟨Z970,(R Z4994 u109 109),Z970,Z970⟩,⟨Z1966,Z5866,Z1966,Z1966⟩,⟨(R u117 Z2836 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4178 u86 86),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1016 68),(R Z5032 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2016,Z6094,Z2016,Z2016⟩,⟨(R Z2911 u128 128),(R Z7764 u46 46),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z206 65),Z4530,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1226 96),(R Z5210 u91 91),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2217,(R (R Z6650 u64 64) u128 128),Z2217,Z2217⟩,Z3319⟩,⟨⟨Z440,(R (R Z4754 u78 78) u86 86),Z440,Z440⟩,⟨Z1520,(R (R Z5482 u91 91) u109 109),Z1520,Z1520⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6997 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3586⟩,⟨⟨Z722,(R Z4894 u78 78),Z722,Z722⟩,⟨(R u4 Z1822 4),Z5734,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4242,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,(R Z5064 u86 86),Z1088,Z1088⟩,⟨Z2052,Z6206,Z2052,Z2052⟩,⟨(R u121 Z2940 121),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4614,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u90 Z1326 90),Z5247,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2259,Z6722,Z2259,Z2259⟩,Z3384⟩,⟨⟨(R Z543 u91 91),(R (R Z4804 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1581 96),Z5533,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2623,(R (R Z7127 u64 64) u128 128),Z2623,Z2623⟩,Z3651⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4923,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨(R u68 Z1860 68),Z5814,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z7568,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z3895 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4359 u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1153,(R Z5111 u86 86),Z1153,Z1153⟩,⟨Z2076,Z6414,Z2076,Z2076⟩,(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z330,Z4658,Z330,Z330⟩,⟨Z1404,(R Z5289 u109 109),Z1404,Z1404⟩,⟨(R u106 Z2284 106),(R (R Z6817 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3430⟩,⟨⟨(R u68 Z587 68),(R Z4838 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),(R Z5563 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R (R Z7237 u64 64) u128 128),Z2671,Z2671⟩,Z3756⟩,⟨⟨Z935,(R Z4963 u91 91),Z935,Z935⟩,⟨Z1937,Z5839,Z1937,Z1937⟩,⟨(R Z2805 u86 86),(R (R Z7642 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩,(R Z4024 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4416,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1178,(R (R Z5165 u86 86) u109 109),Z1178,Z1178⟩,⟨(R u106 Z2166 106),Z6526,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R (R Z3100 u122 122) u128 128)⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R (R Z4733 u78 78) u86 86),(R u80 (R u68 Z377 68) 80),(R u80 (R u68 Z377 68) 80)⟩,⟨Z1475,(R Z5427 u91 91),Z1475,Z1475⟩,⟨(R u47 Z2412 47),(R (R Z6883 u64 64) u128 128),(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3527⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4873 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1765,(R Z5682 u109 109),Z1765,Z1765⟩,⟨Z2710,(R (R Z7292 u64 64) u128 128),Z2710,Z2710⟩,Z3823⟩,⟨⟨(R u4 Z980 4),Z5000,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1971,Z5978,Z1971,Z1971⟩,⟨Z2859,(R Z7701 u46 46),Z2859,Z2859⟩,(R Z4124 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4196 u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1032 53),Z5038,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2027 u111 111),Z6118,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z2918 57),(R (R Z7775 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z213 65),Z4546,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1248 57),(R Z5215 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2225,(R (R Z6669 u64 64) u128 128),Z2225,Z2225⟩,Z3341⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R (R Z5486 u91 91) u109 109),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2576,(R (R Z7015 u64 64) u128 128),Z2576,Z2576⟩,Z3594⟩,⟨⟨(R u80 Z732 80),(R Z4901 u78 78),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨(R u4 Z1831 4),(R Z5789 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4328 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1098,(R Z5070 u86 86),Z1098,Z1098⟩,⟨Z2058,(R (R Z6232 u64 64) u128 128),Z2058,Z2058⟩,⟨(R u121 Z2944 121),(R (R Z7842 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z281,(R Z4626 u109 109),Z281,Z281⟩,⟨(R (R u90 Z1337 90) u122 122),(R Z5260 u109 109),(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u106 Z2269 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3390⟩,⟨⟨(R u4 Z548 4),(R (R Z4809 u78 78) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5538,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2645,(R (R Z7162 u64 64) u128 128),Z2645,Z2645⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R Z4929 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1871,(R Z5820 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R Z7584 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4378,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1160,(R Z5131 u86 86),Z1160,Z1160⟩,⟨Z2080,Z6442,Z2080,Z2080⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z340 4),Z4666,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u96 (R u90 Z1431 90) 96),Z5294,(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6838 u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3446⟩,⟨⟨Z599,(R Z4850 u78 78),Z599,Z599⟩,⟨Z1706,Z5568,Z1706,Z1706⟩,⟨Z2695,Z7248,Z2695,Z2695⟩,Z3778⟩,⟨⟨Z944,(R Z4971 u109 109),Z944,Z944⟩,⟨Z1952,Z5845,Z1952,Z1952⟩,⟨(R u53 Z2809 53),(R (R Z7659 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4073⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4486,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1182,(R (R Z5170 u86 86) u109 109),Z1182,Z1182⟩,⟨(R u106 Z2177 106),(R (R Z6566 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u1 Z389 1),(R Z4739 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1484,(R Z5447 u91 91),Z1484,Z1484⟩,⟨(R u63 (R u47 Z2418 47) 63),Z6920,(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3540⟩,⟨⟨Z660,(R (R Z4878 u78 78) u109 109),Z660,Z660⟩,⟨Z1793,Z5690,Z1793,Z1793⟩,⟨Z2716,(R Z7339 u46 46),Z2716,Z2716⟩,Z3829⟩,⟨⟨(R u4 Z987 4),Z5009,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1975,Z6006,Z1975,Z1975⟩,⟨(R Z2881 u64 64),(R (R Z7722 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4222 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1064 117),Z5045,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2032,Z6140,Z2032,Z2032⟩,⟨(R u57 Z2927 57),(R (R Z7790 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z225,(R Z4591 u109 109),Z225,Z225⟩,⟨(R u121 Z1279 121),(R Z5219 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2237 u111 111),(R (R Z6686 u64 64) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3355⟩,⟨⟨Z514,(R (R Z4766 u78 78) u86 86),Z514,Z514⟩,⟨(R u63 Z1566 63),(R Z5491 u91 91),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2598,(R (R Z7030 u64 64) u128 128),Z2598,Z2598⟩,Z3620⟩,⟨⟨(R u80 Z737 80),(R Z4912 u86 86),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R u4 Z1837 4),Z5796,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4340 u91 91) u109 109),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1129,(R (R (R Z5094 u86 86) u91 91) u109 109),Z1129,Z1129⟩,⟨Z2064,Z6274,Z2064,Z2064⟩,(R u57 Z2951 57)⟩,⟨⟨Z306,(R Z4642 u109 109),Z306,Z306⟩,⟨Z1346,Z5278,Z1346,Z1346⟩,⟨Z2273,Z6766,Z2273,Z2273⟩,Z3417⟩,⟨⟨(R u4 Z561 4),(R Z4815 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u80 Z1640 80) 96),Z5552,(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2659,Z7178,Z2659,Z2659⟩,Z3727⟩,⟨⟨(R u65 Z851 65),Z4935,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1900 117),(R Z5825 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4394,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1166,(R Z5139 u86 86),Z1166,Z1166⟩,⟨(R u57 Z2095 57),Z6458,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3072⟩,⟨⟨(R u4 Z353 4),Z4682,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1439 96),Z5303,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6855 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3489⟩,⟨⟨Z615,(R Z4854 u78 78),Z615,Z615⟩,⟨Z1739,Z5582,Z1739,Z1739⟩,⟨Z2700,Z7260,Z2700,Z2700⟩,Z3787⟩,⟨⟨Z966,Z4975,Z966,Z966⟩,⟨Z1962,Z5855,Z1962,Z1962⟩,⟨(R u63 (R u53 Z2820 53) 63),(R Z7674 u46 46),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4506,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1195,(R Z5175 u86 86),Z1195,Z1195⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6586 u46 46),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,(R (R (R Z3181 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z418 65),(R Z4744 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1496,(R Z5457 u91 91),Z1496,Z1496⟩,⟨(R u47 Z2459 47),Z6961,(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3547⟩,⟨⟨(R (R Z678 u16 16) u46 46),(R Z4883 u78 78),(R (R Z678 u16 16) u46 46),(R (R Z678 u16 16) u46 46)⟩,⟨Z1799,Z5719,Z1799,Z1799⟩,⟨(R u53 Z2722 53),Z7353,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3837⟩,⟨⟨(R u68 Z1002 68),Z5023,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1984,Z6022,Z1984,Z1984⟩,⟨Z2897,Z7734,Z2897,Z2897⟩,(R (R Z4158 u86 86) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4166 u86 86),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1012 68),(R Z5029 u109 109),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2009,Z6050,Z2009,Z2009⟩,⟨Z2908,(R (R Z7758 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u1 Z180 1),(R Z4524 u109 109),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 Z1213 96),(R Z5188 u86 86),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u47 Z2196 47),Z6634,(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z430 65),(R Z4749 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1508,(R Z5478 u91 91),Z1508,Z1508⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z6978 u46 46),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,Z3581⟩,⟨⟨Z719,(R Z4889 u78 78),Z719,Z719⟩,⟨Z1815,(R Z5728 u109 109),Z1815,Z1815⟩,⟨(R u53 Z2732 53),Z7365,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4237,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,Z5054,Z1079,Z1079⟩,⟨Z2044,Z6162,Z2044,Z2044⟩,⟨(R u121 Z2937 121),(R (R Z7817 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z249,Z4604,Z249,Z249⟩,⟨(R u90 Z1320 90),Z5229,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2242,(R (R Z6712 u64 64) u128 128),Z2242,Z2242⟩,Z3375⟩,⟨⟨Z532,(R (R Z4799 u78 78) u91 91),Z532,Z532⟩,⟨(R u63 Z1571 63),Z5525,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2610 u122 122),(R (R Z7094 u64 64) u128 128),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3644⟩,⟨⟨(R u96 (R u80 Z792 80) 96),(R Z4918 u86 86),(R u96 (R u80 Z792 80) 96),(R u96 (R u80 Z792 80) 96)⟩,⟨(R u68 Z1854 68),Z5803,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R (R Z7560 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4346 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1137,(R Z5106 u86 86),Z1137,Z1137⟩,⟨Z2071,(R (R Z6400 u64 64) u128 128),Z2071,Z2071⟩,(R u57 Z3003 57)⟩,⟨⟨Z327,Z4654,Z327,Z327⟩,⟨Z1367,(R Z5286 u109 109),Z1367,Z1367⟩,⟨(R u106 Z2280 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3425⟩,⟨⟨(R u68 Z581 68),(R Z4822 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1659,(R Z5560 u109 109),Z1659,Z1659⟩,⟨Z2666,Z7220,Z2666,Z2666⟩,Z3738⟩,⟨⟨(R u90 Z905 90),(R (R Z4958 u91 91) u109 109),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1924,(R Z5833 u109 109),Z1924,Z1924⟩,⟨(R u117 Z2784 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4410,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1175,(R Z5158 u86 86),Z1175,Z1175⟩,⟨(R u121 Z2125 121),(R (R Z6492 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3088⟩,⟨⟨(R u80 (R u68 Z371 68) 80),Z4714,(R u80 (R u68 Z371 68) 80),(R u80 (R u68 Z371 68) 80)⟩,⟨(R Z1471 u61 61),(R (R Z5423 u91 91) u109 109),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u63 (R u47 Z2407 47) 63),Z6876,(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3503⟩,⟨⟨(R Z646 u78 78),(R Z4869 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u106 Z1752 106),Z5673,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2706,(R (R Z7282 u64 64) u128 128),Z2706,Z2706⟩,Z3805⟩,⟨⟨(R u4 Z973 4),Z4997,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1967,Z5869,Z1967,Z1967⟩,⟨(R u117 Z2844 117),Z7688,(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4182 u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1018,(R Z5033 u109 109),Z1018,Z1018⟩,⟨(R Z2024 u111 111),(R (R Z6098 u64 64) u128 128),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2914 57),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4538,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1228 96),(R Z5211 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2219,(R (R Z6652 u64 64) u128 128),Z2219,Z2219⟩,Z3331⟩,⟨⟨(R Z462 u42 42),(R (R Z4756 u78 78) u86 86),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R (R Z5483 u91 91) u109 109),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7000 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3589⟩,⟨⟨(R u47 Z723 47),(R Z4895 u78 78),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u4 Z1825 4),Z5735,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4246,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1090,(R (R Z5065 u86 86) u109 109),Z1090,Z1090⟩,⟨Z2053,Z6214,Z2053,Z2053⟩,⟨(R u121 Z2941 121),(R (R Z7832 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z277 u86 86),Z4616,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u90 Z1328 90),(R Z5250 u109 109),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2264 u42 42),(R Z6727 u46 46),(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3385⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4805 u78 78) u91 91) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1582 96),(R Z5534 u109 109),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2634,(R (R Z7136 u64 64) u128 128),Z2634,Z2634⟩,Z3675⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4925,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨(R u68 Z1862 68),(R Z5817 u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),(R Z7574 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3947⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4362 u91 91),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1155,(R Z5112 u86 86),Z1155,Z1155⟩,⟨Z2077,Z6422,Z2077,Z2077⟩,(R u57 Z3014 57)⟩,⟨⟨Z332,Z4662,Z332,Z332⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5290 u109 109),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2285,(R Z6825 u46 46),Z2285,Z2285⟩,Z3441⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R Z4841 u78 78) u109 109),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨(R u65 Z1692 65),(R Z5564 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2677,Z7238,Z2677,Z2677⟩,Z3759⟩,⟨⟨Z938,(R Z4964 u91 91),Z938,Z938⟩,⟨(R Z1945 u46 46),Z5840,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2806,(R Z7648 u46 46),Z2806,Z2806⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4478,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1179,(R (R Z5166 u86 86) u109 109),Z1179,Z1179⟩,⟨(R u106 Z2169 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R (R Z3101 u122 122) u128 128)⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4734 u78 78),(R u80 (R u68 Z378 68) 80),(R u80 (R u68 Z378 68) 80)⟩,⟨Z1476,(R Z5428 u91 91),Z1476,Z1476⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6892,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3531⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4874 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1787,(R Z5683 u109 109),Z1787,Z1787⟩,⟨Z2713,(R (R Z7319 u64 64) u128 128),Z2713,Z2713⟩,Z3826⟩,⟨⟨(R u4 Z982 4),Z5003,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1972,Z5982,Z1972,Z1972⟩,⟨Z2875,(R (R Z7704 u64 64) u128 128),Z2875,Z2875⟩,(R (R Z4130 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1038 53),Z5039,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2028 u111 111),Z6122,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2920 57),Z7777,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4548,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5216 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2230,(R (R Z6670 u64 64) u128 128),Z2230,Z2230⟩,Z3351⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4761 u78 78) u86 86),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1553,(R Z5488 u91 91),Z1553,Z1553⟩,⟨Z2581,(R (R Z7021 u64 64) u128 128),Z2581,Z2581⟩,Z3595⟩,⟨⟨(R u80 Z733 80),(R (R Z4906 u86 86) u91 91),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R u4 Z1833 4),(R Z5790 u109 109),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z7508 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4334 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1099,(R Z5071 u86 86),Z1099,Z1099⟩,⟨Z2059,Z6260,Z2059,Z2059⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R (R Z7845 u46 46) u64 64) u128 128),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z302,(R Z4634 u109 109),Z302,Z302⟩,⟨(R (R u90 Z1338 90) u122 122),Z5261,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u106 Z2270 106),Z6751,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3412⟩,⟨⟨(R u4 Z554 4),(R (R Z4810 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u96 (R u80 Z1635 80) 96),Z5539,(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2646,(R (R Z7166 u64 64) u128 128),Z2646,Z2646⟩,Z3691⟩,⟨⟨(R u65 Z840 65),Z4930,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u53 Z1874 53),(R Z5821 u109 109),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4390 u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1161,(R Z5134 u86 86),Z1161,Z1161⟩,⟨Z2081,(R (R Z6446 u64 64) u128 128),Z2081,Z2081⟩,(R (R Z3050 u91 91) u127 127)⟩,⟨⟨(R u4 Z341 4),Z4668,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u96 (R u90 Z1432 90) 96),Z5295,(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u106 Z2385 106),(R Z6844 u46 46),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3451⟩,⟨⟨Z602,(R (R Z4851 u78 78) u109 109),Z602,Z602⟩,⟨Z1712,Z5569,Z1712,Z1712⟩,⟨Z2697,(R Z7253 u46 46),Z2697,Z2697⟩,Z3780⟩,⟨⟨Z950,Z4972,Z950,Z950⟩,⟨Z1954,Z5847,Z1954,Z1954⟩,⟨(R u53 Z2810 53),(R Z7663 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4490,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1183,(R Z5172 u86 86),Z1183,Z1183⟩,⟨(R u106 Z2180 106),(R (R Z6568 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u1 Z392 1),(R Z4740 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1485,(R Z5452 u91 91),Z1485,Z1485⟩,⟨(R u63 (R u47 Z2420 47) 63),(R Z6928 u46 46),(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,Z3543⟩,⟨⟨Z669,(R (R Z4879 u78 78) u109 109),Z669,Z669⟩,⟨Z1794,Z5705,Z1794,Z1794⟩,⟨Z2717,(R (R Z7342 u64 64) u128 128),Z2717,Z2717⟩,Z3830⟩,⟨⟨(R u4 Z989 4),Z5010,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1976,Z6010,Z1976,Z1976⟩,⟨Z2882,(R (R Z7726 u64 64) u128 128),Z2882,Z2882⟩,(R Z4146 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4224 u109 109),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1065 117),Z5048,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2033,Z6142,Z2033,Z2033⟩,⟨(R u57 Z2928 57),(R (R (R Z7793 u46 46) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z228,(R Z4592 u109 109),Z228,Z228⟩,⟨(R u121 Z1280 121),(R Z5220 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2238 u111 111),(R (R Z6688 u64 64) u128 128),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3357⟩,⟨⟨Z515,(R (R Z4769 u78 78) u91 91),Z515,Z515⟩,⟨Z1567,(R Z5492 u91 91),Z1567,Z1567⟩,⟨Z2602,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2602,Z2602⟩,Z3633⟩,⟨⟨(R u80 Z739 80),(R (R Z4913 u86 86) u109 109),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R u4 Z1838 4),Z5797,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R (R Z7530 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4341 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1130,(R (R Z5095 u86 86) u91 91),Z1130,Z1130⟩,⟨Z2066,(R (R Z6290 u64 64) u128 128),Z2066,Z2066⟩,Z2999⟩,⟨⟨Z316,(R Z4644 u109 109),Z316,Z316⟩,⟨Z1347,Z5281,Z1347,Z1347⟩,⟨Z2274,Z6767,Z2274,Z2274⟩,Z3418⟩,⟨⟨(R u4 Z566 4),(R Z4817 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5555,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨Z2660,(R Z7184 u46 46),Z2660,Z2660⟩,Z3729⟩,⟨⟨Z864,(R Z4952 u91 91),Z864,Z864⟩,⟨(R u117 Z1903 117),(R Z5828 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),(R Z7601 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4396,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1167,(R Z5141 u86 86),Z1167,Z1167⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6466,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u68 Z361 68),Z4686,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R u47 Z2402 47),(R (R Z6862 u64 64) u128 128),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3491⟩,⟨⟨Z620,(R Z4855 u78 78),Z620,Z620⟩,⟨(R u106 Z1743 106),Z5584,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2701,(R Z7261 u46 46),Z2701,Z2701⟩,Z3789⟩,⟨⟨(R Z967 u91 91),Z4976,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1963,Z5858,Z1963,Z1963⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z7677 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4508,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1198,(R Z5176 u86 86),Z1198,Z1198⟩,⟨(R (R u106 Z2187 106) u122 122),(R (R Z6600 u64 64) u128 128),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,(R (R (R Z3182 u46 46) u61 61) u64 64)⟩,⟨⟨(R u65 Z421 65),(R Z4745 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1497,(R (R Z5473 u91 91) u109 109),Z1497,Z1497⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z6967 u46 46),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3550⟩,⟨⟨Z705,(R Z4884 u78 78),Z705,Z705⟩,⟨Z1802,Z5720,Z1802,Z1802⟩,⟨(R u53 Z2725 53),(R (R Z7361 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3841⟩,⟨⟨(R u68 Z1004 68),Z5024,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u47 Z1986 47),(R (R Z6026 u64 64) u128 128),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨Z2901,(R (R Z7740 u64 64) u128 128),Z2901,Z2901⟩,(R (R Z4160 u86 86) u109 109)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27915 ok27915)
