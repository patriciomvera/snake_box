import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s40659 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457315) (lf 1153025968949411872) (lf 90117)) (node (lf 10805829777) (lf 1026943869403299936) (lf 10805829777) (lf 10805829777)) (node (lf 3825606689) (lf 9298122883533751631926) (lf 3825606689) (lf 3825606689)) (node (lf 15638257865) (lf 140752723410980) (lf 15638257865) (lf 15638257865))) (node (node (lf 1646737) (lf 3391835) (lf 8560172052492199690288) (lf 1646737)) (node (lf 3959808043) (lf 1294412) (lf 3959808043) (lf 3959808043)) (node (lf 14698504387) (lf 1144037459110920268) (lf 14698504387) (lf 14698504387)) (node (lf 16040911055) (lf 140752723689542) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403111059) (lf 100066162434102) (lf 972886377472131142) (lf 10403111059)) (node (lf 33538930286629) (lf 12482723886) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 9371972927815693402198) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 6936723447322287325198) (lf 7986667575) (lf 7986667575))) (node (node (lf 10671579283) (lf 1026922978548154426) (lf 10671579283) (lf 10671579283)) (node (lf 12416622745) (lf 981883680853688372) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457348640) (lf 1022418280415428628) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 141304358953151) (lf 1153012774138593302) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 1204359) (lf 3522869) (lf 8117414159328276348964) (lf 1204359)) (node (lf 10773348921001831055364) (lf 1144040758115811430) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 11953832472922519257092) (lf 8043708259921224646714) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 909387) (lf 1130506872374657072) (lf 909387) (lf 909387))) (node (node (lf 13624270987) (lf 3359079) (lf 1153025970560024632) (lf 13624270987)) (node (lf 11879620749) (lf 15302115428) (lf 11879620749) (lf 11879620749)) (node (lf 12322920488879339945998) (lf 9371927887421373104206) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 17248952553) (lf 5903597691702104670220) (lf 17248952553) (lf 17248952553))) (node (node (lf 10256632912558071889926) (lf 100064618266670) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 134702591025317) (lf 1144027563506122798) (lf 134702591025317) (lf 134702591025317)) (node (lf 1008925627905540248) (lf 9371981940512506298464) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 16577667257) (lf 1153025967741452302) (lf 16577667257) (lf 16577667257))) (node (node (lf 8043618172539877081226) (lf 13825064965) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224227824150620029082) (lf 131953475846196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876195) (lf 1022421579084578838) (lf 1876195) (lf 1876195)) (node (lf 3195139) (lf 8117459187627968741398) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1220741) (lf 3350935) (lf 846767995719483430) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 126454441230382) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118211393151171) (lf 8855401027962940342330) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056395) (lf 1044959920468590648) (lf 2056395) (lf 2056395))) (node (node (lf 113810124955787) (lf 3441009) (lf 891816086621175868) (lf 113810124955787)) (node (lf 26941189316623) (lf 1144034162723766362) (lf 26941189316623) (lf 26941189316623)) (node (lf 131955221397648) (lf 123159932829786) (lf 131955221397648) (lf 131955221397648)) (node (lf 2023669) (lf 8117288045344570212364) (lf 2023669) (lf 2023669))) (node (node (lf 7895918115861830975622) (lf 12080021509) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93696104730989123407855638) (lf 1135026961187029038) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1126020317460381850) (lf 1022408384273760268) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153055660596461752) (lf 7969714097152671875092) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 14832607393) (lf 15033491552) (lf 14832607393) (lf 14832607393)) (node (lf 16980091061) (lf 8486529193584326639668) (lf 16980091061) (lf 16980091061)) (node (lf 9003056068993060733092) (lf 1022425977399590938) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3178765) (lf 6494001599448057430048) (lf 3178765) (lf 3178765)))) (node (node (node (lf 598033) (lf 3391821) (lf 7010609521500759752752) (lf 598033)) (node (lf 7046766629) (lf 12215107638) (lf 7046766629) (lf 7046766629)) (node (lf 1646791) (lf 13825065036) (lf 1646791) (lf 1646791)) (node (lf 2072813) (lf 1022435875420307518) (lf 2072813) (lf 2072813))) (node (node (lf 1187983) (lf 3506557) (lf 8117540274411494113342) (lf 1187983)) (node (lf 131953274978448) (lf 981883680853491758) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232775721031) (lf 138553901154406) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007157) (lf 8117423153333391573004) (lf 2007157) (lf 2007157))) (node (node (lf 12416393367) (lf 12214902838) (lf 12416393367) (lf 12416393367)) (node (lf 9076653869361651925158) (lf 100067638165556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 1022408384407977998) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852565098911132447113276) (lf 855765299369590804) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 105014166282383) (lf 981902375571374166) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551833759) (lf 8043708257722201391158) (lf 140200551833759) (lf 140200551833759)) (node (lf 8781695141208057757862) (lf 1022438072430329888) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3326229) (lf 8117396142730743578656) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 548871) (lf 3260709) (lf 8560181050895361425440) (lf 548871)) (node (lf 15100813457) (lf 1135030260326170720) (lf 15100813457) (lf 15100813457)) (node (lf 1597507) (lf 9371927874227233570870) (lf 1597507) (lf 1597507)) (node (lf 132506789388457) (lf 1022420480646676518) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379454317793767374980) (lf 3195229) (lf 1153030368069730352) (lf 7379454317793767374980)) (node (lf 1400995) (lf 139648580960332) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 117661569302606) (lf 51132458639373) (lf 51132458639373)) (node (lf 1657386792662171752) (lf 1044959922616074328) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14161240211) (lf 1294341) (lf 140750776680518) (lf 14161240211)) (node (lf 93091568025198314593337380) (lf 1135009369000722478) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1549291054346977352) (lf 8486511200076538052698) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2023607) (lf 6789194530728616263694) (lf 2023607) (lf 2023607))) (node (node (lf 12550627475) (lf 1135009369605242938) (lf 12550627475) (lf 12550627475)) (node (lf 33539064422427) (lf 1080962874132234292) (lf 33539064422427) (lf 33539064422427)) (node (lf 123709890961569) (lf 1022425976996937748) (lf 123709890961569) (lf 123709890961569)) (node (lf 1153061709118619838) (lf 1153018271696814102) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1335435) (lf 3473719) (lf 990882084283973668) (lf 1335435)) (node (lf 15369281699) (lf 1144046255808168048) (lf 15369281699) (lf 15369281699)) (node (lf 1026930679425286276) (lf 9371873833230728282170) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 109412288176133264657432618) (lf 1022435874480783408) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1155085) (lf 3178857) (lf 1153042463234687032) (lf 1155085)) (node (lf 15906250893) (lf 17046945918) (lf 15906250893) (lf 15906250893)) (node (lf 13893165199) (lf 9371954909019137376334) (lf 13893165199) (lf 13893165199)) (node (lf 9445818464107210014896) (lf 7231790286609372577804) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777044238822162438) (lf 1105966) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 6936804533563976614036) (lf 15301640238) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825608357357961242) (lf 9371981942711529554020) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16443580633) (lf 990869989656068110) (lf 16443580633) (lf 16443580633))) (node (node (lf 14832378011) (lf 1035941173053407310) (lf 14832378011) (lf 14832378011)) (node (lf 1548349) (lf 8265105214304626065460) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 1022438071759241238) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 990874387702579222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 188423) (lf 3522881) (lf 1153025969352065062) (lf 188423)) (node (lf 819747502366670982) (lf 819754098831573044) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486430125394151096454) (lf 8412697184591615311930) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 1130507972691607612) (lf 1941613) (lf 1941613))) (node (node (lf 927828394321764486) (lf 3359091) (lf 1153040264479834172) (lf 927828394321764486)) (node (lf 61027123585063) (lf 1135030262003892320) (lf 61027123585063) (lf 61027123585063)) (node (lf 1728595) (lf 138553095848026) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6789194529629104635916) (lf 2007219) (lf 2007219))) (node (node (lf 1677910037) (lf 963869285364187188) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 1080987063388209198) (lf 105015777091751) (lf 105015777091751)) (node (lf 68725718605901) (lf 1022421578413490188) (lf 68725718605901) (lf 68725718605901)) (node (lf 1007707) (lf 1153011674492731412) (lf 1007707) (lf 1007707))) (node (node (lf 14832607373) (lf 15435874309) (lf 14832607373) (lf 14832607373)) (node (lf 4228341807) (lf 9298239976024551850036) (lf 4228341807) (lf 4228341807)) (node (lf 61029942616103) (lf 1022407286104293408) (lf 61029942616103) (lf 61029942616103)) (node (lf 3293453) (lf 6789194540624220913696) (lf 3293453) (lf 3293453)))) (node (node (node (lf 79791760605869320014184452) (lf 3408207) (lf 8117414165925346115632) (lf 79791760605869320014184452)) (node (lf 11342766245) (lf 1035927980457377846) (lf 11342766245) (lf 11342766245)) (node (lf 14564270277) (lf 14630469708) (lf 14564270277) (lf 14564270277)) (node (lf 7584211023) (lf 140754334236734) (lf 7584211023) (lf 7584211023))) (node (node (lf 11879587985) (lf 3408255) (lf 990896377935134782) (lf 11879587985)) (node (lf 3959873587) (lf 100060658843694) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 139654889193596) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2072821) (lf 1153002877996924942) (lf 2072821) (lf 2072821))) (node (node (lf 14563877013) (lf 1035927978913873974) (lf 14563877013) (lf 14563877013)) (node (lf 1515577) (lf 9297978767246163886132) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 1022425976594284558) (lf 69825364451407) (lf 69825364451407)) (node (lf 9445872513900345131228) (lf 1153030366190682132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 105014031999119) (lf 1035945571099918422) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044446) (lf 117659958689846) (lf 139650796044446) (lf 139650796044446)) (node (lf 62129454243941) (lf 140754333990944) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277079) (lf 7305757417884556427296) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 1153042461624074272) (lf 286739)) (node (lf 11208532131) (lf 1035953267681312868) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 9371972910223507357750) (lf 14161584323) (lf 14161584323)) (node (lf 16175145129) (lf 1022425978204897318) (lf 16175145129) (lf 16175145129))) (node (node (lf 1812062219) (lf 3375457) (lf 1153042462697816112) (lf 1812062219)) (node (lf 12550758539) (lf 1008919576832639054) (lf 12550758539) (lf 12550758539)) (node (lf 100344827939107644646129676) (lf 138552290541646) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1657386792527921200) (lf 1044959922884509788) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1243006692703223812) (lf 119857371734106) (lf 1044953867785846872) (lf 1243006692703223812)) (node (lf 101716973740197) (lf 139646433067054) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691792317210438467608) (lf 9371972930014716657754) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16577781975) (lf 1153018271159943182) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 622597) (lf 14698373275) (lf 14698373275)) (node (lf 94905178115550791936065562) (lf 8043708256622689763380) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248821465) (lf 1044959918052671508) (lf 17248821465) (lf 17248821465)) (node (lf 17249067249) (lf 7969840199041750106134) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597603) (lf 3277113) (lf 8117360117232259432486) (lf 1597603)) (node (lf 15369412773) (lf 100066161770542) (lf 15369412773) (lf 15369412773)) (node (lf 56630151028807) (lf 125356808634426) (lf 56630151028807) (lf 56630151028807)) (node (lf 1941707) (lf 140752723509296) (lf 1941707) (lf 1941707))) (node (node (lf 1207006482650996740) (lf 3359083) (lf 7969849227131725791292) (lf 1207006482650996740)) (node (lf 15906349197) (lf 1080981568917209174) (lf 15906349197) (lf 15906349197)) (node (lf 16174932169) (lf 9298239990318203011150) (lf 16174932169) (lf 16174932169)) (node (lf 958515) (lf 7969669056758351577100) (lf 958515) (lf 958515))) (node (node (lf 100615985504407) (lf 123154362794030) (lf 100615985504407) (lf 100615985504407)) (node (lf 9002857884217955877012) (lf 17046683694) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 121510733439179) (lf 9372081023002843512934) (lf 121510733439179) (lf 121510733439179)) (node (lf 17248886969) (lf 5903633724897170210836) (lf 17248886969) (lf 17248886969))) (node (node (lf 12684845197) (lf 1135020364855738446) (lf 12684845197) (lf 12684845197)) (node (lf 8389107765) (lf 8412697181293080428596) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076773038304280612) (lf 140754333909014) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 6936768489915630878746) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1237127) (lf 3260741) (lf 1153042462026727462) (lf 1237127)) (node (lf 1035927981061849222) (lf 12080889908) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646665) (lf 9298167921729048674362) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 1022435875286089788) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214731791) (lf 3449251) (lf 1044938474623057980) (lf 2214731791)) (node (lf 1450033) (lf 1135033560538775654) (lf 1450033) (lf 1450033)) (node (lf 6107586579) (lf 131956428636256) (lf 6107586579) (lf 6107586579)) (node (lf 2023603) (lf 8560081960708442816524) (lf 2023603) (lf 2023603))) (node (node (lf 2214797333) (lf 1026919677798285319) (lf 2214797333) (lf 2214797333)) (node (lf 135802102669479) (lf 1144039658134208558) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101305051) (lf 124803965763596) (lf 15101305051) (lf 15101305051)) (node (lf 2056411) (lf 8117360107336654782484) (lf 2056411) (lf 2056411))) (node (node (lf 990895282853200012) (lf 16912449541) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8523341871) (lf 102266795671606) (lf 8523341871) (lf 8523341871)) (node (lf 108203214782563297027211302) (lf 1022418281220735008) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3244303) (lf 7305703374689027883040) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1384583) (lf 3424599) (lf 7305766433879904206896) (lf 1384583)) (node (lf 11879653541) (lf 927843788423544890) (lf 11879653541) (lf 11879653541)) (node (lf 15638143177) (lf 16107044940) (lf 15638143177) (lf 15638143177)) (node (lf 7449927727) (lf 124807723860036) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 3539327) (lf 891820484667686980) (lf 1543675923)) (node (lf 12148170899) (lf 981884780365135918) (lf 12148170899) (lf 12148170899)) (node (lf 135804250415303) (lf 8855419057754612645974) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549813) (lf 1153006176531857422) (lf 16980549813) (lf 16980549813))) (node (node (lf 7969822190145161576596) (lf 1144014369970962486) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 3825639449) (lf 7896044232040197341236) (lf 3825639449) (lf 3825639449)) (node (lf 12913288357932668993614) (lf 1044959917650018318) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 9335178535360133824700) (lf 1153049057888632852) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 855771900802187406) (lf 1135024762902249558) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 4228358193) (lf 126456051843126) (lf 4228358193) (lf 4228358193)) (node (lf 13282128667113555558440) (lf 1022420480512458788) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3195163) (lf 8560136014899087638560) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1138821) (lf 3408175) (lf 6936768495413189017636) (lf 1138821)) (node (lf 8338730055520019054755) (lf 1144039658738401380) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8338874188302428700867) (lf 1008908577555447866) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007725) (lf 140752723427366) (lf 1007725) (lf 1007725))) (node (node (lf 11476770955) (lf 3514795) (lf 7010609525898806263864) (lf 11476770955)) (node (lf 12684976293) (lf 1144027565653999694) (lf 12684976293) (lf 12684976293)) (node (lf 52232104534031) (lf 9298122896727891165262) (lf 52232104534031) (lf 52232104534031)) (node (lf 16175194289) (lf 127558583386206) (lf 16175194289) (lf 16175194289))) (node (node (lf 12147925139) (lf 131951999639664) (lf 1153049062720471132) (lf 12147925139)) (node (lf 99517816152213) (lf 1008919572671741998) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564384969) (lf 9372081016405773746266) (lf 14564384969) (lf 14564384969)) (node (lf 17249001689) (lf 8117414147233648443406) (lf 17249001689) (lf 17249001689))) (node (node (lf 120407194820747) (lf 131948912148485) (lf 120407194820747) (lf 120407194820747)) (node (lf 103916399648923) (lf 117659824472116) (lf 103916399648923) (lf 103916399648923)) (node (lf 1153045214430691488) (lf 1022407285433204758) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 17249050849) (lf 855766398881218582) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 172037) (lf 3440955) (lf 8560118003799113007142) (lf 172037)) (node (lf 56628540203047) (lf 1294382) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 139650460008506) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 1022424879901212728) (lf 1958091) (lf 1958091))) (node (node (lf 9961448974183116652550) (lf 3539307) (lf 1153025970828460092) (lf 9961448974183116652550)) (node (lf 1062952877965000844) (lf 1026940572411920474) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 16175079625) (lf 126458199326806) (lf 16175079625) (lf 16175079625)) (node (lf 811091) (lf 6493974566855176880140) (lf 811091) (lf 811091))) (node (node (lf 118208171532435) (lf 139646903238702) (lf 118208171532435) (lf 118208171532435)) (node (lf 34638441930775) (lf 1080981565829988398) (lf 34638441930775) (lf 34638441930775)) (node (lf 1126020867820241098) (lf 1022399588180606988) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 1153056760913526968) (lf 6493974571253223391252) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 12684894357) (lf 14630469637) (lf 12684894357) (lf 12684894357)) (node (lf 16980091067) (lf 8486511179185817124916) (lf 16980091067) (lf 16980091067)) (node (lf 128108474179749) (lf 1022413882771505178) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227913) (lf 1153040262198132762) (lf 3227913) (lf 3227913)))) (node (node (node (lf 204807) (lf 3260743) (lf 8117396151526836600880) (lf 204807)) (node (lf 3825541159) (lf 1035926880945750068) (lf 3825541159) (lf 3825541159)) (node (lf 5973286981) (lf 9371972912422530613306) (lf 5973286981) (lf 5973286981)) (node (lf 16980517101) (lf 1130531062436134972) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288604689) (lf 3391869) (lf 8117459209618201296958) (lf 3288604689)) (node (lf 7583703081) (lf 1144052854421438588) (lf 7583703081) (lf 7583703081)) (node (lf 14698569923) (lf 131956697071716) (lf 14698569923) (lf 14698569923)) (node (lf 1859795) (lf 828739303558807564) (lf 1859795) (lf 1859795))) (node (node (lf 5972959257) (lf 1144013270325116980) (lf 5972959257) (lf 5972959257)) (node (lf 100617327796375) (lf 1144046255204073518) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034775) (lf 1022399588314824718) (lf 53332690034775) (lf 53332690034775)) (node (lf 14020088513050675347548) (lf 1153022669609173012) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 88521357615247) (lf 17046683653) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823216672815) (lf 12214435894) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 1130507970812559392) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195157) (lf 8560081971703559094304) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1384581) (lf 3277145) (lf 8560145030894435418160) (lf 1384581)) (node (lf 15637815465) (lf 1008908581716361274) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 1135026961187029068) (lf 6107553867) (lf 6107553867)) (node (lf 16175194343) (lf 1022435875957178438) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 10603577351) (lf 1153042464039993412) (lf 10134659219)) (node (lf 12550824099) (lf 1135007169977434158) (lf 12550824099) (lf 12550824099)) (node (lf 135804116066455) (lf 8855446079352376918102) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 7010483402019495477262) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270046982567772170) (lf 12483338298) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 12416639157) (lf 9297996781644673400884) (lf 12416639157) (lf 12416639157)) (node (lf 53332690018337) (lf 1022405086275698708) (lf 53332690018337) (lf 53332690018337)) (node (lf 14093884496544902529086) (lf 7010483406417541988374) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509830169) (lf 1035947770123173978) (lf 6509830169) (lf 6509830169)) (node (lf 4228259873) (lf 8043744286519220420662) (lf 4228259873) (lf 4228259873)) (node (lf 15638257893) (lf 1022435873675477028) (lf 15638257893) (lf 15638257893)) (node (lf 3211553) (lf 7969849211738563002400) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 90119) (lf 3178789) (lf 7305793446681575456800) (lf 90119)) (node (lf 15100813471) (lf 1035951068658057312) (lf 15100813471) (lf 15100813471)) (node (lf 1441185969646010416) (lf 8265123229802647207990) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 15638257833) (lf 140754334023716) (lf 15638257833) (lf 15638257833))) (node (node (lf 1384601) (lf 3473755) (lf 1153029268558086192) (lf 1384601)) (node (lf 3154468875) (lf 119857371365452) (lf 3154468875) (lf 3154468875)) (node (lf 14698504331) (lf 1135032458745249868) (lf 14698504331) (lf 14698504331)) (node (lf 17114718415) (lf 140754334302278) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 102265185689658) (lf 1153040265150922822) (lf 12013723795)) (node (lf 33538930286613) (lf 963872580610506798) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108004270018969750) (lf 9298194958719975735382) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089207) (lf 7305658328797149446158) (lf 2089207) (lf 2089207))) (node (node (lf 10671579275) (lf 1026922978682372154) (lf 10671579275) (lf 10671579275)) (node (lf 833265998702641304) (lf 1008905279020564532) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401323098144) (lf 1022420479438716948) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 141304358887615) (lf 6936768487716607623190) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1335431) (lf 3359031) (lf 1153024869706203172) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 1144040758250029158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940559313576148996) (lf 8265069188806141919290) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909355) (lf 1022421580829409328) (lf 909355) (lf 909355))) (node (node (lf 11476885643) (lf 3408231) (lf 8117459206319666413624) (lf 11476885643)) (node (lf 15906250917) (lf 15436333158) (lf 15906250917) (lf 15906250917)) (node (lf 13893198023) (lf 8486511193479468286030) (lf 13893198023) (lf 13893198023)) (node (lf 141303419314353) (lf 6493893502061884063756) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10256777027746147745798) (lf 102263507337262) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 134702591025301) (lf 14362001454) (lf 134702591025301) (lf 134702591025301)) (node (lf 1794139) (lf 9298240000213807661152) (lf 1794139) (lf 1794139)) (node (lf 17248985321) (lf 1153029266276384782) (lf 17248985321) (lf 17248985321))) (node (node (lf 10805797013) (lf 13825531982) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150619963546) (lf 138550545711156) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892579) (lf 1022424877619511318) (lf 1892579) (lf 1892579)) (node (lf 3227907) (lf 1153030366324899862) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1351813) (lf 3375425) (lf 1153024869840420902) (lf 1351813)) (node (lf 127004935774371) (lf 131951999451182) (lf 127004935774371) (lf 127004935774371)) (node (lf 127007486173379) (lf 9298122885732774887482) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056363) (lf 140752723574840) (lf 2056363) (lf 2056363))) (node (node (lf 711647915559436422) (lf 3457393) (lf 1153030368875036732) (lf 711647915559436422)) (node (lf 34637904994319) (lf 1026943870946803808) (lf 34637904994319) (lf 34637904994319)) (node (lf 131956429406352) (lf 125358956118106) (lf 131956429406352) (lf 131956429406352)) (node (lf 2056437) (lf 1153009474932572172) (lf 2056437) (lf 2056437))) (node (node (lf 7896026202252887867526) (lf 12080685108) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015777091763) (lf 1144034160575987758) (lf 105015777091763) (lf 105015777091763)) (node (lf 1810525) (lf 1022413881831981068) (lf 1810525) (lf 1810525)) (node (lf 2056315) (lf 1153009475469443092) (lf 2056315) (lf 2056315))) (node (node (lf 12684796045) (lf 15301640197) (lf 12684796045) (lf 12684796045)) (node (lf 2072765) (lf 9298185932829023305780) (lf 2072765) (lf 2072765)) (node (lf 9003074083391570215076) (lf 1022438072027676698) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3195149) (lf 6936723457217891975200) (lf 3195149) (lf 3195149)))) (node (node (node (lf 335897) (lf 3440973) (lf 7231970450385677025328) (lf 335897)) (node (lf 3825606697) (lf 963870386419318838) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 1008919572671742028) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 124807321206846) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 3539325) (lf 972881979425620030) (lf 10805715085)) (node (lf 1466419) (lf 1008905279020367918) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 139653412798566) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 1153040261258608652) (lf 8389566565) (lf 8389566565))) (node (node (lf 14563877015) (lf 1008906381149601846) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651925142) (lf 8043600170231632674868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701903) (lf 1022413881966198798) (lf 69825498701903) (lf 69825498701903)) (node (lf 141304224653501) (lf 8560145015501272629268) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 87421577519247) (lf 1008923973335646294) (lf 87421577519247) (lf 87421577519247)) (node (lf 105015844192414) (lf 8855364996966898057270) (lf 105015844192414) (lf 105015844192414)) (node (lf 9076843046387410583718) (lf 124805307940896) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162391) (lf 828750298675085344) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 1153040262600785952) (lf 155659)) (node (lf 1008894837821472912) (lf 1135030260460388448) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4765294659) (lf 8855446061760190873654) (lf 4765294659) (lf 4765294659)) (node (lf 15638241481) (lf 1130506871703568422) (lf 15638241481) (lf 15638241481))) (node (node (lf 1138699) (lf 3162463) (lf 1153040263674527792) (lf 1138699)) (node (lf 1532075) (lf 13825720398) (lf 1532075) (lf 1532075)) (node (lf 12249124504285601153092) (lf 119860592590926) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 13577312605488510992432) (lf 140752723837016) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 1294469) (lf 1153049061244076102) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 1144016568389681198) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438467608) (lf 9298167939321234718810) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17114783975) (lf 6936768483318561112078) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698111123) (lf 1135009369739460666) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665770) (lf 1135006070465986612) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248821469) (lf 1022435872601735188) (lf 17248821469) (lf 17248821469)) (node (lf 1153061709118554302) (lf 8117396137233185439766) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 1597579) (lf 3522871) (lf 1153042461892509732) (lf 1597579)) (node (lf 125906229436579) (lf 1144052852743716988) (lf 125906229436579) (lf 125906229436579)) (node (lf 125357547602052) (lf 117660227125306) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958125) (lf 1022438073504071728) (lf 1958125) (lf 1958125))) (node (node (lf 1206973497100812292) (lf 3211625) (lf 140749837156408) (lf 1206973497100812292)) (node (lf 12684927117) (lf 981902377114878038) (lf 12684927117) (lf 12684927117)) (node (lf 16040714383) (lf 8486529207877977800782) (lf 16040714383) (lf 16040714383)) (node (lf 974965) (lf 7969660049559096819724) (lf 974965) (lf 974965))) (node (node (lf 87421443301523) (lf 117653515911175) (lf 87421443301523) (lf 87421443301523)) (node (lf 9002857885867424759972) (lf 15435874350) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 104576584825608357357895706) (lf 9372026978707803340900) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16443580601) (lf 1153042460416114702) (lf 16443580601) (lf 16443580601))) (node (node (lf 10403094669) (lf 1080977169192976462) (lf 10403094669) (lf 10403094669)) (node (lf 4094124085) (lf 8412679166894570913844) (lf 4094124085) (lf 4094124085)) (node (lf 59930430971941) (lf 124804636852246) (lf 59930430971941) (lf 59930430971941)) (node (lf 3449251) (lf 1153042460952985622) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 3547567) (lf 882796792738512934) (lf 319495)) (node (lf 1035920284480454790) (lf 837768497341087796) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8486466154191170060422) (lf 9298140900131284402234) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194661) (lf 1022424880169648188) (lf 7584194661) (lf 7584194661))) (node (node (lf 927828394254614662) (lf 3391859) (lf 990895278423507004) (lf 927828394254614662)) (node (lf 91277957943850287122169894) (lf 1144037461258649696) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 6107619411) (lf 139652607492186) (lf 6107619411) (lf 6107619411)) (node (lf 2056439) (lf 6936768482219049484300) (lf 2056439) (lf 2056439))) (node (node (lf 2214797335) (lf 981883683873701940) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 1135030259721961518) (lf 105015777091735) (lf 105015777091735)) (node (lf 68725987057741) (lf 1022424876948422668) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007675) (lf 6789194534027151147028) (lf 1007675) (lf 1007675))) (node (node (lf 846764701211852940) (lf 16107044869) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8523341883) (lf 9372026952319524274228) (lf 8523341883) (lf 8523341883)) (node (lf 57731273252903) (lf 1022408385615937568) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326221) (lf 6936768493214165762080) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1106053) (lf 3440975) (lf 846773493277622320) (lf 1106053)) (node (lf 11879653543) (lf 1080963976731164726) (lf 11879653543) (lf 11879653543)) (node (lf 15638012101) (lf 15033172044) (lf 15638012101) (lf 15638012101)) (node (lf 7584210991) (lf 1022425980218163268) (lf 7584210991) (lf 7584210991))) (node (node (lf 1319057) (lf 3441023) (lf 1153042463637340222) (lf 1319057)) (node (lf 12282405043) (lf 927841584031383598) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 8265123247394833252438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007269) (lf 6124994650483552600078) (lf 2007269) (lf 2007269))) (node (node (lf 12416458905) (lf 1135007170581987382) (lf 12416458905) (lf 12416458905)) (node (lf 3825655861) (lf 9371765743541136310324) (lf 3825655861) (lf 3825655861)) (node (lf 69825364418639) (lf 1022435872199081998) (lf 69825364418639) (lf 69825364418639)) (node (lf 9445872513900345131196) (lf 972858889681436692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7010483411371519295630) (lf 1080981567239487574) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 139650796011678) (lf 119858981978166) (lf 139650796011678) (lf 139650796011678)) (node (lf 62129454243881) (lf 1022408385884373028) (lf 62129454243881) (lf 62129454243881)) (node (lf 3293463) (lf 7969840204539308245024) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 140748226543648) (lf 548883)) (node (lf 12013838499) (lf 1135032459349426276) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 9298239977124063477814) (lf 13624729795) (lf 13624729795)) (node (lf 8855486620552901755048) (lf 1022435873809694758) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2885902347) (lf 3408225) (lf 1044931877553291312) (lf 2885902347)) (node (lf 11879669925) (lf 1035941174596911182) (lf 11879669925) (lf 11879669925)) (node (lf 12249124504285601103884) (lf 139651802185806) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175194345) (lf 140752253116508) (lf 16175194345) (lf 16175194345))) (node (node (lf 10182836929063844724740) (lf 125354929856612) (lf 140751984640088) (lf 10182836929063844724740)) (node (lf 101716973740181) (lf 13825065006) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549291054346862616) (lf 9298194960918998990938) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 16577781943) (lf 8117396132835138928654) (lf 16577781943) (lf 16577781943))) (node (node (lf 102815008776339) (lf 1089612) (lf 102815008776339) (lf 102815008776339)) (node (lf 94905178124557991190806554) (lf 8265069185507607035956) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272225) (lf 140752723279892) (lf 15101272225) (lf 15101272225)) (node (lf 17249067233) (lf 846759199626461206) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3309881) (lf 8560081975002093977638) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 102265185058862) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 126456320278586) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 140754334122032) (lf 1941675) (lf 1941675))) (node (node (lf 1155211) (lf 3391851) (lf 8117423179721670639676) (lf 1155211)) (node (lf 846773498378748044) (lf 1135024764445753430) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 16175079631) (lf 119861129461846) (lf 16175079631) (lf 16175079631)) (node (lf 974947) (lf 675616916227932172) (lf 974947) (lf 974947))) (node (node (lf 118208171548823) (lf 125353251864622) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424645268) (lf 981902372551442478) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733439131) (lf 9372081028500401651824) (lf 121510733439131) (lf 121510733439131)) (node (lf 17248755897) (lf 6789077440436839301140) (lf 17248755897) (lf 17248755897))) (node (node (lf 14832328845) (lf 1144027563976278094) (lf 14832328845) (lf 14832328845)) (node (lf 12685107381) (lf 9298140896832749518900) (lf 12685107381) (lf 12685107381)) (node (lf 107598678076771388835266596) (lf 1022405086678351898) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3383707) (lf 1153018271965249562) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1368199) (lf 3342661) (lf 140748629196838) (lf 1368199)) (node (lf 1384489) (lf 963869286907691060) (lf 1384489) (lf 1384489)) (node (lf 4899528773) (lf 9371954898024021098554) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 1022438074309378108) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 3187075) (lf 140750105591868) (lf 3288473615)) (node (lf 3288719401) (lf 1144040759793533030) (lf 3288719401) (lf 3288719401)) (node (lf 14698602707) (lf 138553498501216) (lf 14698602707) (lf 14698602707)) (node (lf 2056419) (lf 1153018271025725452) (lf 2056419) (lf 2056419))) (node (node (lf 3825410069) (lf 1035926879402246196) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 1135033558256893998) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353243) (lf 1044959917515800588) (lf 16980353243) (lf 16980353243)) (node (lf 2056379) (lf 792714904586289172) (lf 2056379) (lf 2056379))) (node (node (lf 990895282450497676) (lf 16912523388) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 34638576148527) (lf 8043618185729653817398) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288199) (lf 1022420480244023328) (lf 135805324288199) (lf 135805324288199)) (node (lf 3260687) (lf 7969786161343779700768) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1646727) (lf 3178841) (lf 7969849220534656024624) (lf 1646727)) (node (lf 12416524453) (lf 12483543098) (lf 12416524453) (lf 12416524453)) (node (lf 1663051) (lf 16912449612) (lf 1663051) (lf 1663051)) (node (lf 8523735119) (lf 1044959921273897028) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 1105925) (lf 1153030369411907652) (lf 1812111379)) (node (lf 12550856883) (lf 1008906378532012078) (lf 12550856883) (lf 12550856883)) (node (lf 119311441649815) (lf 9298140915524447191126) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547829) (lf 6125039686479826386958) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 102263641702458) (lf 1269787) (lf 1269787)) (node (lf 11511025036863824265240) (lf 8043618184630142189620) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843297) (lf 140752723230734) (lf 1843297) (lf 1843297)) (node (lf 2089087) (lf 6493974572352735019030) (lf 2089087) (lf 2089087))) (node (node (lf 855771900802154638) (lf 1008926172358901850) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 4228358177) (lf 131953610063926) (lf 4228358177) (lf 4228358177)) (node (lf 13282160193960348811304) (lf 1022421580024102948) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3244315) (lf 1153024869437767712) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1204357) (lf 3440943) (lf 8117360116132747804708) (lf 1204357)) (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 1613893) (lf 1135009369000869946) (lf 1613893) (lf 1613893)) (node (lf 893003) (lf 140754334040102) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 3375461) (lf 846777891324133432) (lf 13624254603)) (node (lf 11476967565) (lf 14362591318) (lf 11476967565) (lf 11476967565)) (node (lf 52232104501263) (lf 9371909873022863589454) (lf 52232104501263) (lf 52232104501263)) (node (lf 16175177961) (lf 17181728862) (lf 16175177961) (lf 16175177961))) (node (node (lf 12147957909) (lf 138549069406332) (lf 140753058463838) (lf 12147957909)) (node (lf 103916265447589) (lf 1035941170838618158) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 8486529217773582450784) (lf 14564384921) (lf 14564384921)) (node (lf 17249001657) (lf 846754801579950094) (lf 17249001657) (lf 17249001657))) (node (node (lf 120409073901723) (lf 138547525812300) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911276699) (lf 119858847760436) (lf 105015911276699) (lf 105015911276699)) (node (lf 827491) (lf 1022408384944848918) (lf 827491) (lf 827491)) (node (lf 17248952545) (lf 8560145016600784257046) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 303109) (lf 3473723) (lf 1153022670817132582) (lf 303109)) (node (lf 88858040197222780681601030) (lf 117658348077102) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 8043744288718243676218) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958059) (lf 1022425979412856888) (lf 1958059) (lf 1958059))) (node (node (lf 9961593089371192508422) (lf 3285391) (lf 1153029269363392572) (lf 9961593089371192508422)) (node (lf 1062952877562298508) (lf 1035947771666677850) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 16175079569) (lf 131955757547606) (lf 16175079569) (lf 16175079569)) (node (lf 811059) (lf 6789122472035066576908) (lf 811059) (lf 811059))) (node (node (lf 118209782145171) (lf 139647037456430) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772698647) (lf 1135024762163740718) (lf 31339772698647) (lf 31339772698647)) (node (lf 1126020867820241050) (lf 1022401787203895308) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 1153056760913395896) (lf 6789122476433113088020) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 14832378005) (lf 14630838362) (lf 14832378005) (lf 14832378005)) (node (lf 16980091067) (lf 8855446060660679245876) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 1022420479841370138) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3260681) (lf 1153042461221421082) (lf 3260681) (lf 3260681)))) (node (node (node (lf 598023) (lf 3293511) (lf 828759094768107568) (lf 598023)) (node (lf 7046766631) (lf 1135006072748081204) (lf 7046766631) (lf 7046766631)) (node (lf 7047028805) (lf 9298239979323086733370) (lf 7047028805) (lf 7047028805)) (node (lf 1974509) (lf 140752723607612) (lf 1974509) (lf 1974509))) (node (node (lf 9731956877) (lf 3416479) (lf 891817186132803646) (lf 9731956877)) (node (lf 7583703057) (lf 819754091852234798) (lf 7583703057) (lf 7583703057)) (node (lf 14698569875) (lf 138553766936676) (lf 14698569875) (lf 14698569875)) (node (lf 1859763) (lf 1153022669072302092) (lf 1859763) (lf 1859763))) (node (node (lf 5973155865) (lf 1144013270459334708) (lf 5973155865) (lf 5973155865)) (node (lf 105015642742935) (lf 1144052852273938478) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332690034767) (lf 1022401787338113038) (lf 53332690034767) (lf 53332690034767)) (node (lf 14020088513050675347516) (lf 7010609506107596963860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014166282395) (lf 17046741118) (lf 105014166282395) (lf 105014166282395)) (node (lf 105015911309471) (lf 1080963973643862070) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805189808295) (lf 1022424878290599968) (lf 135805189808295) (lf 135805189808295)) (node (lf 3227925) (lf 1153018272367902752) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1646725) (lf 3293529) (lf 1153025970023153712) (lf 1646725)) (node (lf 15637881001) (lf 1080966175754420282) (lf 15637881001) (lf 15637881001)) (node (lf 13893198019) (lf 1144034160575987788) (lf 13893198019) (lf 13893198019)) (node (lf 17114734831) (lf 1022438074980466758) (lf 17114734831) (lf 17114734831))) (node (node (lf 10403094675) (lf 10604306478) (lf 1044942872669569092) (lf 10403094675)) (node (lf 12550824083) (lf 1144014369366392878) (lf 12550824083) (lf 12550824083)) (node (lf 1108004270019068102) (lf 9298167937122211463254) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 8523800631) (lf 8117288046444081840142) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064574753816586) (lf 12483354682) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12416639145) (lf 9371783757939645825076) (lf 12416639145) (lf 12416639145)) (node (lf 53332555800609) (lf 1022407285298987028) (lf 53332555800609) (lf 53332555800609)) (node (lf 14093884496544902398014) (lf 7969714098252183502870) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6509830161) (lf 1080983766396960858) (lf 6509830161) (lf 6509830161)) (node (lf 4094107697) (lf 8265105215404137693238) (lf 4094107697) (lf 4094107697)) (node (lf 128108608659625) (lf 1022438072698765348) (lf 128108608659625) (lf 128108608659625)) (node (lf 3244321) (lf 8117423164328507850784) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155655) (lf 3195173) (lf 8560172043696106668064) (lf 155655)) (node (lf 123705863954585) (lf 1080987064797626464) (lf 123705863954585) (lf 123705863954585)) (node (lf 1441185969646010400) (lf 8486484158687564480566) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 16175145189) (lf 1022413883576811558) (lf 16175145189) (lf 16175145189))) (node (node (lf 1646745) (lf 3490139) (lf 8117459201921619902512) (lf 1646745)) (node (lf 3959775267) (lf 123155906297932) (lf 3959775267) (lf 3959775267)) (node (lf 981897982089117834) (lf 1135033558256894028) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1144046262788341966) (lf 1022438076188426328) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 14161207443) (lf 10604306508) (lf 990900775981645894) (lf 14161207443)) (node (lf 31339638464533) (lf 1008908577555300398) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108003719927611542) (lf 9298239994716249522262) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2023655) (lf 8117315068041846112270) (lf 2023655) (lf 2023655))) (node (node (lf 12550660251) (lf 1035930177802911802) (lf 12550660251) (lf 12550660251)) (node (lf 1531963) (lf 1026919677798481972) (lf 1531963) (lf 1531963)) (node (lf 15101305049) (lf 1022421578950361108) (lf 15101305049) (lf 15101305049)) (node (lf 1153061709118619886) (lf 8117360108436166410262) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 1597575) (lf 3408183) (lf 1153025969217847332) (lf 1597575)) (node (lf 10773348927599102173188) (lf 1135039056553410672) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 11953940561512800755716) (lf 8855364999165921312826) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 811051) (lf 1022424879364341808) (lf 811051) (lf 811051))) (node (node (lf 13624369291) (lf 3424615) (lf 990893079400251448) (lf 13624369291)) (node (lf 12685025421) (lf 16107421808) (lf 12685025421) (lf 12685025421)) (node (lf 13893197967) (lf 8855446074954330406990) (lf 13893197967) (lf 13893197967)) (node (lf 16175145137) (lf 1152999579327774732) (lf 16175145137) (lf 16175145137))) (node (node (lf 84023517546404981246148614) (lf 102263641554990) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 14630469678) (lf 103915996881045) (lf 103915996881045)) (node (lf 52233044189211) (lf 9372081019704308629600) (lf 52233044189211) (lf 52233044189211)) (node (lf 17248985305) (lf 1153030365788028942) (lf 17248985305) (lf 17248985305))) (node (node (lf 10805797005) (lf 981897977524863054) (lf 10805797005) (lf 10805797005)) (node (lf 9224218816401005428890) (lf 139650057355316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859779) (lf 1022425977131155478) (lf 1859779) (lf 1859779)) (node (lf 3260675) (lf 8117540252421261557782) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3408193) (lf 7231979452087373643814) (lf 1613957)) (node (lf 127005875314855) (lf 138549069316142) (lf 127005875314855) (lf 127005875314855)) (node (lf 127008023109831) (lf 9371909862027747311674) (lf 127008023109831) (lf 127008023109831)) (node (lf 1663147) (lf 140754334187576) (lf 1663147) (lf 1663147))) (node (node (lf 7600770206283894702214) (lf 3482023) (lf 8117540273311982485564) (lf 7600770206283894702214)) (node (lf 34637770743823) (lf 1035951070201561184) (lf 34637770743823) (lf 34637770743823)) (node (lf 1080987069697294480) (lf 126458467762266) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2007267) (lf 6936714439023520940044) (lf 2007267) (lf 2007267))) (node (node (lf 7896026205551489900678) (lf 12080021511) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 101717107957927) (lf 1026943867054456878) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555817037) (lf 1022418279878557708) (lf 53332555817037) (lf 53332555817037)) (node (lf 1024123) (lf 6936714443421567451156) (lf 1024123) (lf 1024123))) (node (node (lf 14832279693) (lf 15301640199) (lf 14832279693) (lf 14832279693)) (node (lf 1564735) (lf 9371972909123995729972) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 124804905287706) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7010510433512864399392) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3457357) (lf 7305757426680649449520) (lf 598041)) (node (lf 7046832169) (lf 981884784928833590) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 1135020364117164108) (lf 15638012103) (lf 15638012103)) (node (lf 7584211047) (lf 1044959920871243838) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456909) (lf 3359103) (lf 8560262132181328658494) (lf 11879456909)) (node (lf 3691421747) (lf 1135006070465789998) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 138554572243056) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 1153042460281896972) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805780629) (lf 1026920779524898870) (lf 10805780629) (lf 10805780629)) (node (lf 9076626847213796245654) (lf 8264961099116549947444) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909938767) (lf 1022418280012775438) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304224522429) (lf 1153025968144105492) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 105014032031895) (lf 1026938371845161046) (lf 105014032031895) (lf 105014032031895)) (node (lf 139650796044470) (lf 9298086854736732602422) (lf 139650796044470) (lf 139650796044470)) (node (lf 9076870067985174806694) (lf 1044959918857977888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211543) (lf 1153022670414479392) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 286731) (lf 3162407) (lf 990879885260718112) (lf 286731)) (node (lf 2617548835) (lf 1144037459715145824) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 9371954895824997842998) (lf 13356277955) (lf 13356277955)) (node (lf 15638241449) (lf 1022421580158320678) (lf 15638241449) (lf 15638241449))) (node (node (lf 1006739467) (lf 3318163) (lf 990888681353740336) (lf 1006739467)) (node (lf 1400971) (lf 963883580558852174) (lf 1400971) (lf 1400971)) (node (lf 12249052438445024641036) (lf 123159127523406) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1657386792662171696) (lf 140754334449752) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1220629) (lf 1294471) (lf 990910671586295896) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 622638) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1549291054346977304) (lf 9371954915616207143002) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 17114783959) (lf 8117360104038119899150) (lf 17114783959) (lf 17114783959))) (node (node (lf 12550627467) (lf 1144016568860000314) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550665754) (lf 1144013269854945332) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101304993) (lf 1022438071625023508) (lf 15101304993) (lf 15101304993)) (node (lf 1148555360443678910) (lf 7010609507207108591638) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335443) (lf 3178809) (lf 6789194543922755797030) (lf 1335443)) (node (lf 12148088997) (lf 1144052852877934716) (lf 12148088997) (lf 12148088997)) (node (lf 125357748953220) (lf 119859250413626) (lf 125357748953220) (lf 125357748953220)) (node (lf 1941731) (lf 124806381682736) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 3228009) (lf 7231979464182001549372) (lf 9887797105876965343236)) (node (lf 15906349221) (lf 1008923974879150166) (lf 15906349221) (lf 15906349221)) (node (lf 1071970524325265550) (lf 8855473096552094679118) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 958563) (lf 666609716973174796) (lf 958563) (lf 958563))) (node (node (lf 100615582834835) (lf 117656804573230) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 16107044910) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 104576584816600607743361050) (lf 9372081021903331885156) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 16443449529) (lf 140747018584078) (lf 16443449529) (lf 16443449529))) (node (node (lf 12684845205) (lf 1080977169327194190) (lf 12684845205) (lf 12684845205)) (node (lf 8389107771) (lf 9371909858729212428340) (lf 8389107771) (lf 8389107771)) (node (lf 57731139018789) (lf 1044959918186889238) (lf 57731139018789) (lf 57731139018789)) (node (lf 3482023) (lf 140747555454998) (lf 3482023) (lf 3482023)))) (node (node (node (lf 581639) (lf 3178821) (lf 972868785286086694) (lf 581639)) (node (lf 8486322021408760414342) (lf 98966650322996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466157489772093574) (lf 9371927876426256826426) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8389533805) (lf 1022425979681292348) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 3424627) (lf 8560280145480326545468) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 1035953269224816740) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5839151123) (lf 125359358771296) (lf 5839151123) (lf 5839151123)) (node (lf 2023651) (lf 7010555458514021908492) (lf 2023651) (lf 2023651))) (node (node (lf 3825410071) (lf 1008905281637974068) (lf 3825410071) (lf 3825410071)) (node (lf 135802505339063) (lf 1144037459110920238) (lf 135802505339063) (lf 135802505339063)) (node (lf 1567305453124927564) (lf 1022425976460066828) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 2072827) (lf 6936768486617095995412) (lf 2072827) (lf 2072827))) (node (node (lf 990879889287708812) (lf 16107217008) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 4228309039) (lf 9372080995515052818484) (lf 4228309039) (lf 4228309039)) (node (lf 108203214782563847118798918) (lf 1022413883174158368) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3162383) (lf 7010555469509138186272) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1187975) (lf 3457359) (lf 8560136023695180660784) (lf 1187975)) (node (lf 12416524455) (lf 1144014371514466358) (lf 12416524455) (lf 12416524455)) (node (lf 1777865) (lf 15301640268) (lf 1777865) (lf 1777865)) (node (lf 8523735143) (lf 1022435875822960708) (lf 8523735143) (lf 8523735143))) (node (node (lf 1450129) (lf 3473791) (lf 140750239809598) (lf 1450129)) (node (lf 12550840499) (lf 12214255662) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748167) (lf 8412697199984778100822) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007221) (lf 7305586271203111387150) (lf 2007221) (lf 2007221))) (node (node (lf 14563942553) (lf 1135007170716205110) (lf 14563942553) (lf 14563942553)) (node (lf 3825655833) (lf 7600896326860307644468) (lf 3825655833) (lf 3825655833)) (node (lf 12913153249393756520526) (lf 1022438071222370318) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 9445872513900345000124) (lf 990873288190951444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 720663361889681550) (lf 1080981567373705302) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1144019321196298398) (lf 123157516910646) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 62129454227497) (lf 1022413883442593828) (lf 62129454227497) (lf 62129454227497)) (node (lf 3326231) (lf 8117414157129253093408) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 7010510435711887654948) (lf 548899)) (node (lf 11476983971) (lf 1135032459483644004) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 9372080996614564446262) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 124805710594086) (lf 909421) (lf 909421))) (node (node (lf 9597722763) (lf 3473761) (lf 140749300285488) (lf 9597722763)) (node (lf 12685025451) (lf 1080977170870698062) (lf 12685025451) (lf 12685025451)) (node (lf 1695823) (lf 8043744299713359953998) (lf 1695823) (lf 1695823)) (node (lf 17248952559) (lf 140752723869788) (lf 17248952559) (lf 17248952559))) (node (node (lf 1243022086067363844) (lf 126454441500774) (lf 1044956066809102428) (lf 1243022086067363844)) (node (lf 103915996995749) (lf 963883575726948398) (lf 103915996995749) (lf 103915996995749)) (node (lf 123709622509769) (lf 9371981937213971415130) (lf 123709622509769) (lf 123709622509769)) (node (lf 16577650871) (lf 1153022669206519822) (lf 16577650871) (lf 16577650871))) (node (node (lf 120407194820755) (lf 1105996) (lf 120407194820755) (lf 120407194820755)) (node (lf 105016045559987) (lf 9298086853637220974644) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345441441) (lf 1022401787874983958) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304358904033) (lf 1153024868766679062) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 1089541) (lf 3359035) (lf 1153018272770555942) (lf 1089541)) (node (lf 1368103) (lf 10603823150) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 131953878499386) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 1022420481854636088) (lf 1958115) (lf 1958115))) (node (node (lf 1187981) (lf 3457387) (lf 855787289602146364) (lf 1187981)) (node (lf 1062952877965000868) (lf 1144031963700510806) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 15101190289) (lf 123159664394326) (lf 15101190289) (lf 15101190289)) (node (lf 974931) (lf 6493947545257412608012) (lf 974931) (lf 974931))) (node (node (lf 118209782161559) (lf 126452763508782) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499191) (lf 1008923970718318638) (lf 1499191) (lf 1499191)) (node (lf 121510733373595) (lf 1022395190134030348) (lf 121510733373595) (lf 121510733373595)) (node (lf 15638143161) (lf 7969669061156398088212) (lf 15638143161) (lf 15638143161))) (node (node (lf 14832607387) (lf 14362001413) (lf 14832607387) (lf 14832607387)) (node (lf 12685107381) (lf 9371927873127721943092) (lf 12685107381) (lf 12685107381)) (node (lf 130307766132933) (lf 1022407285701640218) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178761) (lf 828747000140202010) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1630343) (lf 3162439) (lf 6936804530807277813808) (lf 1630343)) (node (lf 2751782949) (lf 981883685417205812) (lf 2751782949) (lf 2751782949)) (node (lf 5973286983) (lf 8486529196882861523002) (lf 5973286983) (lf 5973286983)) (node (lf 8389501005) (lf 124807186989116) (lf 8389501005) (lf 8389501005))) (node (node (lf 2214731789) (lf 3219847) (lf 1153049060572987452) (lf 2214731789)) (node (lf 3288719377) (lf 1135039058096914544) (lf 3288719377) (lf 3288719377)) (node (lf 14430134467) (lf 139653010145376) (lf 14430134467) (lf 14430134467)) (node (lf 2056403) (lf 6936804511016068513804) (lf 2056403) (lf 2056403))) (node (node (lf 5972893717) (lf 1135006071070359604) (lf 5972893717) (lf 5972893717)) (node (lf 105015642841255) (lf 1144040757645852718) (lf 105015642841255) (lf 105015642841255)) (node (lf 16980386013) (lf 140754333827084) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 1153018271562596372) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853150860) (lf 16912449543) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 69823216705591) (lf 8264979114614571089974) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288167) (lf 1130506871300915232) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326223) (lf 8117360113933724549152) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1187973) (lf 3211609) (lf 8117423173124600873008) (lf 1187973)) (node (lf 15637749925) (lf 963872585442574394) (lf 15637749925) (lf 15637749925)) (node (lf 5302231115) (lf 17046683724) (lf 5302231115) (lf 5302231115)) (node (lf 8523735087) (lf 140752723673156) (lf 8523735087) (lf 8523735087))) (node (node (lf 5570207763) (lf 1089543) (lf 972885277960503364) (lf 5570207763)) (node (lf 12282388643) (lf 1035927976698888238) (lf 12282388643) (lf 12282388643)) (node (lf 135804250415255) (lf 9371927891819419615318) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023543) (lf 6493974567954688507918) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707987) (lf 927843786745823290) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974313) (lf 8264979113515059462196) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690051161) (lf 140754333843470) (lf 53332690051161) (lf 53332690051161)) (node (lf 69826438225983) (lf 6789122477532624715798) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 855771350710796430) (lf 1026940570734198874) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4228325425) (lf 138550679928886) (lf 4228325425) (lf 4228325425)) (node (lf 13282160193960214593576) (lf 1022424878559035428) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3277083) (lf 7231979448788838760480) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335429) (lf 3457327) (lf 1153018272636338212) (lf 1335429)) (node (lf 55528894308389) (lf 1135033558861054054) (lf 55528894308389) (lf 55528894308389)) (node (lf 55530505150531) (lf 1144016568389828666) (lf 55530505150531) (lf 55530505150531)) (node (lf 892971) (lf 1022418282294476848) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 3424613) (lf 1153024871048380472) (lf 10403045515)) (node (lf 12684976269) (lf 14631026778) (lf 12684976269) (lf 12684976269)) (node (lf 12322920488879339946054) (lf 8265123242996786741326) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17248952557) (lf 140753059471464) (lf 17248952557) (lf 17248952557))) (node (node (lf 810731505810817156) (lf 98964972404782) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 1080977167783411758) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101272265) (lf 8855473106447699329120) (lf 15101272265) (lf 15101272265)) (node (lf 16577798361) (lf 1153024868229808142) (lf 16577798361) (lf 16577798361))) (node (node (lf 120409073868947) (lf 139646433067013) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911211163) (lf 123157382692916) (lf 105015911211163) (lf 105015911211163)) (node (lf 843875) (lf 1022413882503069718) (lf 843875) (lf 843875)) (node (lf 1157564759124345056) (lf 1153025968278323222) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 565253) (lf 3506491) (lf 7010609516003201613862) (lf 565253)) (node (lf 88859811084653856798556166) (lf 119857371365422) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 8265105217603160948794) (lf 118211393167559) (lf 118211393167559)) (node (lf 1859787) (lf 1022438074040942648) (lf 1859787) (lf 1859787))) (node (node (lf 9961593105863934074886) (lf 3375473) (lf 7969885255928744820796) (lf 9961593105863934074886)) (node (lf 1062952877964951692) (lf 1080983767940464730) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131956429406408) (lf 138552827412566) (lf 131956429406408) (lf 131956429406408)) (node (lf 679987) (lf 6936696424625011425292) (lf 679987) (lf 679987))) (node (node (lf 118209782210711) (lf 837768495663366196) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638307581975) (lf 1008926169741606958) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820175514) (lf 1022405085738827788) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 1108019664322756792) (lf 6936696429023057936404) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 12684894349) (lf 15033171973) (lf 12684894349) (lf 12684894349)) (node (lf 1548469) (lf 9298167918430513791028) (lf 1548469) (lf 1548469)) (node (lf 9003074085041039229092) (lf 1022421579353014298) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293449) (lf 140747823890458) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3342663) (lf 8560118009296671146032) (lf 204817)) (node (lf 3288670245) (lf 1144013272002838580) (lf 3288670245) (lf 3288670245)) (node (lf 7047159881) (lf 9372026955618059157562) (lf 7047159881) (lf 7047159881)) (node (lf 16980484325) (lf 140754334220348) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805715087) (lf 3441021) (lf 8560181067388035842110) (lf 10805715087)) (node (lf 16174686377) (lf 98961147199534) (lf 16174686377) (lf 16174686377)) (node (lf 981902380672499858) (lf 139653278580836) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1728691) (lf 7010609501709550452748) (lf 1728691) (lf 1728691))) (node (node (lf 10268893333) (lf 837769595174993974) (lf 10268893333) (lf 10268893333)) (node (lf 135802505322647) (lf 6863008549512073887796) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 1022405085873045518) (lf 69825498701915) (lf 69825498701915)) (node (lf 14020088513050675216444) (lf 1153024868632461332) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88521357582479) (lf 17046683655) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551866551) (lf 1135007169977614390) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870068535266394310) (lf 1022425977802244128) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277077) (lf 6936804522011184791584) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1253521) (lf 3342681) (lf 7305793455477668479024) (lf 1253521)) (node (lf 1400875) (lf 1135009371282964538) (lf 1400875) (lf 1400875)) (node (lf 14698537163) (lf 1035951066443415628) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 124807858077766) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013707411) (lf 98966650789940) (lf 1153049061109858372) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 102259682132014) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 9371954913417183887446) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 7986798679) (lf 1153009475066789902) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265106) (lf 963872583764852794) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 12416639129) (lf 927840484519936052) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457348696) (lf 1022408384810631188) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 14093884496544365527102) (lf 1153009475603660822) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1297089471455625232) (lf 1135026961925505114) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 4094107681) (lf 8486466144289054965814) (lf 4094107681) (lf 4094107681)) (node (lf 16175145191) (lf 124805576376356) (lf 16175145191) (lf 16175145191)) (node (lf 3277089) (lf 855771896439357472) (lf 3277089) (lf 3277089)))))) (node (node (node (node (node (lf 286727) (lf 3227941) (lf 8117459193125526880288) (lf 286727)) (node (lf 15100813465) (lf 1080987064931844192) (lf 15100813465) (lf 15100813465)) (node (lf 1441185969645944864) (lf 9298140897932261146678) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 132506789388489) (lf 1022418281623388198) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1646761) (lf 3539291) (lf 8560181059691454447664) (lf 1646761)) (node (lf 3959775243) (lf 131951999451212) (lf 3959775243) (lf 3959775243)) (node (lf 51132458688581) (lf 1144052852273938508) (lf 51132458688581) (lf 51132458688581)) (node (lf 1974385) (lf 124809066037336) (lf 1974385) (lf 1974385))) (node (node (lf 12013756563) (lf 113260301967438) (lf 1153042464174211142) (lf 12013756563)) (node (lf 33538661720085) (lf 1080966172666970158) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 8412724223781565628506) (lf 1777753) (lf 1777753)) (node (lf 2023639) (lf 1153012773601722382) (lf 2023639) (lf 2023639))) (node (node (lf 14698143899) (lf 1035930177937129530) (lf 14698143899) (lf 14698143899)) (node (lf 34638710399003) (lf 1035926877187440692) (lf 34638710399003) (lf 34638710399003)) (node (lf 141302345474265) (lf 1022424877485293588) (lf 141302345474265) (lf 141302345474265)) (node (lf 9445881521099734106302) (lf 792716004097916950) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1204363) (lf 3424567) (lf 1153029267752779812) (lf 1204363)) (node (lf 12148056227) (lf 1144046255673950320) (lf 12148056227) (lf 12148056227)) (node (lf 109964384813188) (lf 9298086856935755857978) (lf 109964384813188) (lf 109964384813188)) (node (lf 614443) (lf 1022425978875985968) (lf 614443) (lf 614443))) (node (node (lf 7453250302387237781643) (lf 3457383) (lf 8560280143281303289912) (lf 7453250302387237781643)) (node (lf 15906349233) (lf 16912728188) (lf 15906349233) (lf 15906349233)) (node (lf 16040714439) (lf 9298167932724164952142) (lf 16040714439) (lf 16040714439)) (node (lf 17248952497) (lf 6051198665889813790732) (lf 17248952497) (lf 17248952497))) (node (node (lf 10256777044238889312262) (lf 1089582) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 134702322458773) (lf 15033172014) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608357357961290) (lf 9298194966416557129828) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 17248985273) (lf 1153040261392826382) (lf 17248985273) (lf 17248985273))) (node (node (lf 12684894363) (lf 1008919575289135182) (lf 12684894363) (lf 12684894363)) (node (lf 9224227823600260169882) (lf 8043744285419708792884) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1859747) (lf 1022435872735952918) (lf 1859747) (lf 1859747)) (node (lf 3326211) (lf 972859989193064470) (lf 3326211) (lf 3326211)))) (node (node (node (lf 122887) (lf 3473729) (lf 8117423167627042734118) (lf 122887)) (node (lf 127005875298467) (lf 139648580960302) (lf 127005875298467) (lf 127005875298467)) (node (lf 7896134315035445444742) (lf 8265123232001670463546) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9224444023323630321834) (lf 1022421581634715708) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 927820697673220230) (lf 3506545) (lf 972880879913992252) (lf 927820697673220230)) (node (lf 34637770711055) (lf 1080987066475348064) (lf 34637770711055) (lf 34637770711055)) (node (lf 131956429357200) (lf 131956025983066) (lf 131956429357200) (lf 131956429357200)) (node (lf 2007251) (lf 1153011673955860492) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 12080701492) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 1035951066443415598) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057755) (lf 1022420478901846028) (lf 68725987057755) (lf 68725987057755)) (node (lf 1040507) (lf 7231862348601457147924) (lf 1040507) (lf 1040507))) (node (node (lf 14832607381) (lf 15301927012) (lf 14832607381) (lf 14832607381)) (node (lf 4228341815) (lf 9371981916323250487348) (lf 4228341815) (lf 4228341815)) (node (lf 65428391796839) (lf 1044959918455324698) (lf 65428391796839) (lf 65428391796839)) (node (lf 3260685) (lf 1153012774809681952) (lf 3260685) (lf 3260685)))) (node (node (node (lf 598057) (lf 3490125) (lf 7969840213335401267248) (lf 598057)) (node (lf 7046897705) (lf 1026920781202620470) (lf 7046897705) (lf 7046897705)) (node (lf 1646789) (lf 14362001484) (lf 1646789) (lf 1646789)) (node (lf 8523751535) (lf 140752723623998) (lf 8523751535) (lf 8523751535))) (node (node (lf 1187981) (lf 3383707) (lf 1153040264614051902) (lf 1187981)) (node (lf 3959857203) (lf 1144013269854748718) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 139654083887216) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564533) (lf 140746884366348) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393365) (lf 1035927978779656246) (lf 12416393365) (lf 12416393365)) (node (lf 9076653868811560468630) (lf 8486322028001467220020) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 1022424877082640398) (lf 69825364451415) (lf 69825364451415)) (node (lf 139104664395965) (lf 1153029266679037972) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 105014032031887) (lf 1035945570965700694) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019321196298398) (lf 9371873831031705026614) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 1908841) (lf 140752723378208) (lf 1908841) (lf 1908841)) (node (lf 3227927) (lf 7010609512704666730528) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548875) (lf 3227943) (lf 8560280130087163756576) (lf 548875)) (node (lf 87650737709102135901454371) (lf 1035953267547095140) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624713411) (lf 8486529194683838267446) (lf 13624713411) (lf 13624713411)) (node (lf 16175145161) (lf 1022424878693253158) (lf 16175145161) (lf 16175145161))) (node (node (lf 1812045835) (lf 3342687) (lf 8560280138883256778800) (lf 1812045835)) (node (lf 12550758563) (lf 981897979068366926) (lf 12550758563) (lf 12550758563)) (node (lf 12249124504285601153036) (lf 131955220676686) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657386792662138928) (lf 124809334472796) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10182836929063844724740) (lf 117658348478550) (lf 1153042465382170712) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 138546787221550) (lf 103916265447603) (lf 103916265447603)) (node (lf 1549287205854838808) (lf 8486529214475047567450) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114783927) (lf 8560081961807954444302) (lf 17114783927) (lf 17114783927))) (node (node (lf 14698111115) (lf 1144016568994218042) (lf 14698111115) (lf 14698111115)) (node (lf 94905178124558541550600218) (lf 113261777895476) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 141302345474209) (lf 124804502634516) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249067261) (lf 7305757412386998288406) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1597587) (lf 3227961) (lf 6936768496512700645414) (lf 1597587)) (node (lf 15369314469) (lf 98966650126382) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 123157785346106) (lf 1630279) (lf 1630279)) (node (lf 2056429) (lf 1044959919931719728) (lf 2056429) (lf 2056429))) (node (node (lf 1207006482449645572) (lf 3309929) (lf 7305766440476973973564) (lf 1207006482449645572)) (node (lf 15906152589) (lf 1035945572643422294) (lf 15906152589) (lf 15906152589)) (node (lf 15101190345) (lf 9298194954321929224270) (lf 15101190345) (lf 15101190345)) (node (lf 958547) (lf 5903633720499123699724) (lf 958547) (lf 958547))) (node (node (lf 118207768879251) (lf 119855827861550) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 16912449582) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 104576584825607806998102042) (lf 9298240003512342544486) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17248887001) (lf 1153049057485979662) (lf 17248887001) (lf 17248887001))) (node (node (lf 14832328853) (lf 1135020364721520718) (lf 14832328853) (lf 14832328853)) (node (lf 68723570860085) (lf 8265123228703135580212) (lf 68723570860085) (lf 68723570860085)) (node (lf 107598678076773038304280644) (lf 140752723296278) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3514795) (lf 1153009475872096282) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1171591) (lf 3195205) (lf 990883183795601446) (lf 1171591)) (node (lf 1035927981128999046) (lf 927840489888661556) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 8486466157489704943750) (lf 8855446063959214129210) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194637) (lf 1130512370738184252) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 3252619) (lf 1153042463503122492) (lf 1140973581)) (node (lf 91277957943849737030778894) (lf 1080990365010231398) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6107586627) (lf 126458870415456) (lf 6107586627) (lf 6107586627)) (node (lf 2023635) (lf 8117360102938608271372) (lf 2023635) (lf 2023635))) (node (node (lf 5972893719) (lf 1026919680013271092) (lf 5972893719) (lf 5972893719)) (node (lf 101717107859607) (lf 1035953265466703918) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 1022438071088152588) (lf 139103322218715) (lf 139103322218715)) (node (lf 2089211) (lf 7010555462912068419604) (lf 2089211) (lf 2089211))) (node (node (lf 990895282853200020) (lf 16107044871) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8523341879) (lf 7600896327959819272246) (lf 8523341879) (lf 8523341879)) (node (lf 108203214782563847118798886) (lf 1130500274231050272) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3211535) (lf 7231916398394055458848) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1253511) (lf 3490127) (lf 1153024870511509552) (lf 1253511)) (node (lf 15637749927) (lf 102265185206330) (lf 15637749927) (lf 15637749927)) (node (lf 1908937) (lf 15435874380) (lf 1908937) (lf 1908937)) (node (lf 7449927759) (lf 1022438074846249028) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 3506559) (lf 1153049060707205182) (lf 1204243)) (node (lf 12148170915) (lf 963870381587218478) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748119) (lf 8486484176279750525014) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980549861) (lf 1153003977508569102) (lf 16980549861) (lf 16980549861))) (node (node (lf 14564139161) (lf 1144014369836744758) (lf 14564139161) (lf 14564139161)) (node (lf 3825639465) (lf 102266661453876) (lf 3825639465) (lf 3825639465)) (node (lf 12913288357932669026382) (lf 124804099981326) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 9445872513899808129212) (lf 1153042460818767892) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 855771900802187414) (lf 1135024762768031830) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 4228358201) (lf 125356540198966) (lf 4228358201) (lf 4228358201)) (node (lf 13282160193960349040680) (lf 1022418281489170468) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3162395) (lf 846764697184600096) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 8560036937906308562980) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1144039658604183652) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 12482871354) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 1044959919260631078) (lf 893027) (lf 893027))) (node (node (lf 10403029131) (lf 3490145) (lf 1153049059767681072) (lf 10403029131)) (node (lf 11879669901) (lf 1135020366399242318) (lf 11879669901) (lf 11879669901)) (node (lf 43435743043599) (lf 8265105228598277226574) (lf 43435743043599) (lf 43435743043599)) (node (lf 141303419363505) (lf 140754334482524) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10268876947) (lf 131951999623280) (lf 140752253075548) (lf 10268876947)) (node (lf 103915996995733) (lf 981897974504865838) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272279) (lf 9298239996915272777818) (lf 15101272279) (lf 15101272279)) (node (lf 17249001705) (lf 7010609502809062080526) (lf 17249001705) (lf 17249001705))) (node (node (lf 102815008776331) (lf 119855827861580) (lf 102815008776331) (lf 102815008776331)) (node (lf 105016045559963) (lf 9371873829932193398836) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248821409) (lf 1022405086409916438) (lf 17248821409) (lf 17248821409)) (node (lf 17249050865) (lf 8117423158830949711894) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 106501) (lf 3391803) (lf 7010591501604692099110) (lf 106501)) (node (lf 30239724199971) (lf 113260301500462) (lf 30239724199971) (lf 30239724199971)) (node (lf 98531217785703672605851654) (lf 138550948364346) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 1022421581366280248) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 3506539) (lf 8560145037491505184828) (lf 1171471)) (node (lf 1062946280492531852) (lf 1008926173902405722) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 16174932113) (lf 125358687682646) (lf 16174932113) (lf 16174932113)) (node (lf 974899) (lf 6125039685380314759180) (lf 974899) (lf 974899))) (node (node (lf 100615985488019) (lf 138547525812270) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638441930791) (lf 1035945568885194798) (lf 34638441930791) (lf 34638441930791)) (node (lf 120410684874907) (lf 1022398488668962828) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153056760913527000) (lf 1153003977911222292) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 10805747853) (lf 14362402902) (lf 10805747853) (lf 10805747853)) (node (lf 1548475) (lf 8412724202890844700724) (lf 1548475) (lf 1548475)) (node (lf 134705812644005) (lf 1022408385213284378) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211529) (lf 1153024869035114522) (lf 3211529) (lf 3211529)))) (node (node (node (lf 139271) (lf 3211591) (lf 7010591507102250238000) (lf 139271)) (node (lf 3288670247) (lf 1026919681690992692) (lf 3288670247) (lf 3288670247)) (node (lf 7047028807) (lf 9298185936127558189114) (lf 7047028807) (lf 7047028807)) (node (lf 16175177957) (lf 1044959920737026108) (lf 16175177957) (lf 16175177957))) (node (node (lf 3288473613) (lf 3375485) (lf 1153029269497610302) (lf 3288473613)) (node (lf 7583703087) (lf 1144046257351671920) (lf 7583703087) (lf 7583703087)) (node (lf 14430134419) (lf 126459138850916) (lf 14430134419) (lf 14430134419)) (node (lf 2056371) (lf 8117396131735627300876) (lf 2056371) (lf 2056371))) (node (node (lf 3825475609) (lf 1135006071204577332) (lf 3825475609) (lf 3825475609)) (node (lf 105015642841239) (lf 1135039055815114798) (lf 105015642841239) (lf 105015642841239)) (node (lf 138553499295962) (lf 1022398488803180558) (lf 138553499295962) (lf 138553499295962)) (node (lf 68727329366109) (lf 8117396136133673811988) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 88521357615255) (lf 16912539772) (lf 88521357615255) (lf 88521357615255)) (node (lf 69823216705583) (lf 9297996782744185028662) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 1022421579755667488) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178773) (lf 792721501656055840) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1253509) (lf 3227993) (lf 855780692532379696) (lf 1253509)) (node (lf 12416589993) (lf 981886983952089146) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 1035945568885194828) (lf 6107537483) (lf 6107537483)) (node (lf 7449731119) (lf 140754334285892) (lf 7449731119) (lf 7449731119))) (node (node (lf 1812127763) (lf 10604290094) (lf 990899676470018116) (lf 1812127763)) (node (lf 12282388627) (lf 1080963973643681838) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 8486511197877514797142) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800679) (lf 6936696425724523053070) (lf 8523800679) (lf 8523800679))) (node (node (lf 50031738707979) (lf 12482723845) (lf 50031738707979) (lf 50031738707979)) (node (lf 101717107974297) (lf 8412553066105004310580) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690051105) (lf 1022399588717477908) (lf 53332690051105) (lf 53332690051105)) (node (lf 14093884496544902529118) (lf 6936696430122569564182) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1318945) (lf 1026940570868416602) (lf 1318945) (lf 1318945)) (node (lf 4228325409) (lf 139650191573046) (lf 4228325409) (lf 4228325409)) (node (lf 132506789404901) (lf 1022425978070679588) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178785) (lf 7305766425083811184672) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 7010609514903689986084) (lf 1138823)) (node (lf 10773132748219717271556) (lf 1135033558995271782) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 55530505183301) (lf 113262180548666) (lf 55530505183301) (lf 55530505183301)) (node (lf 909411) (lf 1022420481317765168) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 3457381) (lf 855785090578890808) (lf 11476787339)) (node (lf 12685025445) (lf 15033679968) (lf 12685025445) (lf 12685025445)) (node (lf 12322920480632667160590) (lf 9298140911126400680014) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175177905) (lf 140754334580840) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 100064484048942) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 1135020364117164078) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101272217) (lf 9298194964217533874272) (lf 15101272217) (lf 15101272217)) (node (lf 16577798329) (lf 8117423154432903200782) (lf 16577798329) (lf 16577798329))) (node (node (lf 120409073868939) (lf 139646903238732) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150620029098) (lf 125356405981236) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 811043) (lf 1022420479572934678) (lf 811043) (lf 811043)) (node (lf 3162371) (lf 882787996645490710) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3522875) (lf 8117414160427787976742) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 125354929586222) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486189767) (lf 8412679170193105797178) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859755) (lf 124806918553656) (lf 1859755) (lf 1859755))) (node (node (lf 9961593105863866925062) (lf 3408241) (lf 8117459208518689669180) (lf 9961593105863866925062)) (node (lf 34637904994343) (lf 1135026963469008986) (lf 34637904994343) (lf 34637904994343)) (node (lf 123159128375440) (lf 139652339056726) (lf 123159128375440) (lf 123159128375440)) (node (lf 111830139851395718072385586) (lf 7010483400919983849484) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 6715326495144419672198) (lf 837768495797583924) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 93696104730989123407855654) (lf 1035947767908483118) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9224362949183415074970) (lf 1022407284762116108) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1153056760108089528) (lf 7010483405318030360596) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 14832377997) (lf 15033171975) (lf 14832377997) (lf 14832377997)) (node (lf 16980091061) (lf 9371954894725486215220) (lf 16980091061) (lf 16980091061)) (node (lf 8707908163813707907236) (lf 1022424877887946778) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3326217) (lf 1153011675298037792) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3375437) (lf 1153022671488221232) (lf 335889)) (node (lf 3825541157) (lf 837769596852715574) (lf 3825541157) (lf 3825541157)) (node (lf 13490512069) (lf 9372080998813587701818) (lf 13490512069) (lf 13490512069)) (node (lf 1941733) (lf 1022424880303865918) (lf 1941733) (lf 1941733))) (node (node (lf 11879456911) (lf 3473789) (lf 1153030369009254462) (lf 11879456911)) (node (lf 16174686353) (lf 12080021550) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 131956831289446) (lf 1761367) (lf 1761367)) (node (lf 9224480056518695862450) (lf 1153024868095590412) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10805780631) (lf 100064618446902) (lf 10805780631) (lf 10805780631)) (node (lf 135801968320663) (lf 819754093328646196) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690001999) (lf 1022407284896333838) (lf 53332690001999) (lf 53332690001999)) (node (lf 14020088513050138345532) (lf 8117423157731438084116) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 105014166282391) (lf 17046757502) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866527) (lf 113261912113206) (lf 140200551866527) (lf 140200551866527)) (node (lf 9076870068535266394278) (lf 1022435873407041568) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3293461) (lf 7010591498306157215776) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1384593) (lf 3359067) (lf 882802290296651824) (lf 1384593)) (node (lf 3154468899) (lf 1144016570537721914) (lf 3154468899) (lf 3154468899)) (node (lf 13893197963) (lf 1135030259721961548) (lf 13893197963) (lf 13893197963)) (node (lf 17114718439) (lf 1044959921408114758) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 98966650806324) (lf 8117540278809540624454) (lf 14161191059)) (node (lf 1482805) (lf 927843783054671918) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068054) (lf 8486529212276024311894) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 7986798647) (lf 1153011674090078222) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064576834265098) (lf 1008908580038639674) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 12416622761) (lf 12080218164) (lf 12416622761) (lf 12416622761)) (node (lf 12986944728738600517664) (lf 1022413882368851988) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 115457101795695841518534718) (lf 7305658333195195957270) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10805829785) (lf 1026943869269082208) (lf 10805829785) (lf 10805829785)) (node (lf 4094042145) (lf 8855401025763917086774) (lf 4094042145) (lf 4094042145)) (node (lf 132506789404841) (lf 1044959919126413348) (lf 132506789404841) (lf 132506789404841)) (node (lf 3359011) (lf 8560145022098342395936) (lf 3359011) (lf 3359011)))))))
set_option maxRecDepth 524288 in
private def p40659 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2864044528b8da618dc36186050d520a7c2de528981c20222943c2df01114a168958402a50705bc044528189a61054223527f86ce0d840808161028149f612e821ea4d31d4429e853b0c7249a293dc18522730edc89c477d8e9215743be527981d2082a438c8d110e121a6334862910d2127290ec6670ace1be490e527782de09dc0768088a4eb212c41f52739052229e46288a6a3bb18a48ee883aa3b31d2c1ea91d88efb0f2c3be5271888a1772937c8e5106a49b63a387790d6e0e2a935d16f11ad49a6367878ca4cf18bc31583e1223949963a583c723b1498e26585590a4d498646d8892a3c316748f0525f8dee19b43bb525d81be031292dc63d0db214fa92cc4330b99495e2f4868aa4ab11ac04452538ea622cc1d2912505f20bec90752518fee1fbe46987eea247470c03448b38ea619141478291224520be467882e90d322cc46d886890672234419487f8cce21fa927c6670eed22d645a8628a49b19ec3c2524b8cb611f491552498e1a1e12923c7450df21dea906c7530dba0be417d920d0a8148163a98551032214f429d86450dba0e9a3d4c7a911b147ce3a484770caa47ca440c6e30f671ecc46b875a90ff1d24440887f240949160c2923690ff21fc3bb87b30d56235c3ac524191ce21fa902c7490a5614a43109204a2cf1d4c0cf848322ce4902921c7470ef949063a98291033e0e9291fc6730ef948f633d878aa477236446d8844a47319f48d148978df61dea440c74511ca23a43d987a911ae220491c47af8f5e225a91cc52b0a52186c3578758a3b71d4c17991daa46f1d4c17983db074148d63a983df0f1948ce3a9819b226548c638a813d06cd48be43f87b3117a1a32281c71506cd13f628186cf09f948b633a87470df60f643bc522b8cfa191a914c47f08f600ca913c7470eb2489624b92238e8e1bdc33687788ba316742e852218b461a0422287110bc9487e13782690b794876898877691631ecc4588628a43718a416588b311b6206290cc5a30b4e092a442c7af110947d63a991f4a42f19542a492158ad21d1c909875911ae1ecc43f88e51091484e2b484790ce61d1c35586af0eee130c293521191b62202907c483241b120401944c389862202905c0a5082e042401952098772198415a5207a3ce23aa902c6b50eed480e2d285a70065480637c856b0eed47fe46f8865918a21928fec193032e00ca8fdc68b23f3236446d88bea3ef44a445e51f587761dc28f9c8e90f52220447287b311ae15243ac86af0a4d47c633391ef8e8e1de28f6c3b7056947ae2d0865f23451eb638a813d06c5125e8e688e4859f167441b883b0f521eb440c88a3116a0b3c24b85d0a3931b742824497892e18a23d5c7470efe23ac3d5882711d21ea441b828105d247241c591e987f60cfa40dc81b23cf234445251e585020b2a8f1c3b7073d44be8978628a3c310cc2e851df81ca0b828e4c77f23920b2a8eec8c51169476e1ed839ea3b30ba41c551d789a61c5409e85048eef1d1c3bb51d38a4e123c8e9887ea3ab23948e9c8e710bd474614082d70595473e43f91cd91ce235a8e5c8c51039472640e88c511d9471e07c811ca38b014c12451c391761eea8e0c40d089146fe0218269042208ca8dec34b07050cce01e815502290ca619486c9066546ee3ec91b991aa1fe20bfc4d30a7505f60bf800b02f946de07f80fd0dbd46d6176839ea36704fc38a8140a3630bac1b151af88c2129c26051ad8da21b7427d51ab8082059c044519d8bae11948ce51a98b46176432351a78dda0cb28d2c0530512092a804cff708ae3ffa802c26b04d20ad2801d0032012114c802500388ae116c80151a38ea60a2c323519d80a646728d0c34907c5467e029826d0111467612680310895466e35084c6a33301542328088a32f0e0c8cac6ed0661464e0d181a70661464618d8382a31f06dc0de8330a31b2354402518984d24622000c00d0002087a8c5c16b0415462602982110499461e029826b049d46160078003000201a421a87b510ab234c42a5183840616628c0c28b057606cc1d2517f8e9a1974377876aa2fb11bc044517ba2ee1d848bcc8d70f6620d4464838b0c4a1afa8bbc6170c3a1afc1c588cd11a220e28a5c751229545d603e8520a2e71c1c28c84faa2e306540cc8032a26b134c3a891350a821204224516f91ce20d28b6c74705d21bec1c991450ef145ae8a8857c89871ea447444bd897a0204261516988ea123a8b3c6dd0a8144868908540a2cb1104019516391ca23a43d987a911ae20dc3ae86b1229d45861b58404a2bf04f427f515d85da0cc28adc74d0cc20f0c374876aa2b316842dd51578fce233c3e851558e2a1b7a424c7470ce611e43bb86b50a4d1ec63d88848a2a711a439b5151a25222428a7c75f0c3a0e2a8a6c75109a6452e23e8538a2931d4489a51478e8e451a8a0c74722821ecc46b913d106e1ea447491478ef61df435586150eb544f61c686b122794516474914391b620da8a0c747106a23941c686b70ef544fe173838aa27b0e3c30e875aa2771d1c43f88810f661ea446b88e90eb218543bb513985160e8a89bc2f307d544d623e913389a61502898c62911d244be46d88b2a25b103422f86eb085144ae421912991ce2392893c7af11dd449629f86dd0749448e29f912189b2136c019511f8826113a88ec70f0f19) (ReplayFast.packedGroup 6 0x1b943a28939131a0a0417383c90f6500d638489d30e8a0114746842d006a24cc1d8889f142e0f4440e87431301207633a80451d1a0a04173838b107620fc462884b103a23c49118a0f0bfa4aa42d7823505a20b2a44fd2ad07c2244a2d7c5fd06df19e4354403593a616bc3a1899f215a19442cd86e50e8a010401f80350086011434383b123c63efc8138f491d8e1d6c0a880d511be236446288db113e21142d885e708b64aac168840306de17cc45688af119e22343e287bd0156000c034499f885a1c2492689da8b5f274c21685af133d26ce26585670a51267e38492ad0ca21b943a283b11ee2267c4d985fd144224d44c283d10cea435e1408f678eb6473493749b387621d1402289b3215a435a4d9d2ab05a24ab40228939131a0f244d982951ece42da86bd0ef0b5a435a436c8c510d93dc61d88709255a1944372899f23c624e44c68f7107924aac2f38486a3c74894856c3d10796248a7b8c3b10ca2166c3a28045127226341e492bd090e0a547b3c5ad2159267e179828b23c5226e2b387768b5f274c32886e50e8a0f147b385fd0b5e24d41d88743258226122d7cf670bce0f144e986510e121b9421683b1244a1d0c92684878ca2166c3728745131a4aec49c828105ce0e2c41a88e71136235c2d78761090e267a7b3c9d31ece16b495582d1078a194402083b10dca1d1495f8f70a5830a0417387b387161ecc41a4f67a5560b441e28651008201141d886e50e8a3d9c95fc75b060a46a647187b1080526ce4c68a2112720a04173838b0cf2177495491a91076128c11a88c51366207433b82caa44b1d14912875aa57b4aec23986990c8d4aee4c6893905020b9c1c5867123b94ac637692b0a06f08e41b59036a57323c49115273a4e64ad295bc2ed076a0cc295ac2e506d60cfa959d1cb10754ac6020804305d64ac240bc8e7102d4ac61bc832ea55f095470b4989876e26223a1c03f00860a2c3a152ad8cf61e1a955c03f00861aa431d82b6a55319e42ef52a7a2de210a947c7070a2e1cda746c5a11d19229645288d110d53a3637586050b751d0e1db82ba885b10b401f80430e86190c35282b69d07231444f4e778cda17323dcc8cf0f7201a2734c069251e087a72cc89d11a223726f4c161011136c627981f2995339642884a1590e61f8e46987e29307147c04448cb914e220a36ac16b13051b2e46d88cb0d7d10b63a18a15085a1b2c3618ca90e761a943088e330daa02240b5837d1b6237a23ddc7bb00d1393e0fe8e1b9c9e1f9a6d8c74f0ea60f941fc8e688dab3a3471986d50d960144027805300aa36c46ba8e1b1d06140416084e5125939166aa8111100b21d43ecc8d50fb110b650a88050e8632a407380eb097610b2640c5491901355622c8512885b16a47468de9085a355267ec0690156335c3db442d8ea210b42ab8e771d2e12242bd8c6a99531a9439a8ca901d6391467e8e32a54b151c67a4ca98e6a1a943088e451c6632a4044816d19fb10046f44cf58a9231aa654c04f00a6014436586d706ca39147198db11aea386c19d82c11241326e0788122992f325c2ac855b0aba326a64bcc971952159467e4c978ace15a464b4c9d993a15ac6754ca199ea157c6504c958ac2158c64a52a39992334c2a28c72a543058c09f51b99a4a342c2b38cfa8f8746e43e1529f8a3e4a7625d8088a5370f1c60a529985ce0ba45b4529786824a56475882791a2209a945c6e7119b234446686be90ef233c43b4e9f8fee1f3646987cc9cb321dc727c8cf0ff5382e1e583cf17ad380e453883a99af23543e14c57827a0d924c3c16d130703a40444743900a285436986cb0c6e1b0c3548739251609dc0768743130e02248cf80550bbe260c50f47438e86261e02180451d3e380c2d68e768e8703b436186cb0e7209dc168928b0112467c31b86d30d96177c02a86e30ca21b0c39c83690e9e1d0c3a98983130e288c1d683cb080648ec3ad49839d3e386c2e58e82900b285436986cb0c6e1b0c4028c571306181435485bb0e7216f413b80ed008a02248cf8cd70ea639741d883ad046224fa66bc6370da61b2c2ef80550ea6287c4c58cd7075608c44ab4cd79cb2382c2e58e4e9307285431b8cd713064a1e13b86110d51285636586c30c1e284e23687369307315c4028643250e260c5098a15252202224c1c7531cba38cc1d683ff130626046f4929381d60222943cc57100a1d4c9498e5d075a260c4c09286a527315c5098a15250d335e40286cb0d861ce472e8e4507f6335a948c0b50571315e40286cb0ea61b0c9458e5d18ae1cec722816d07fa37a262bc60507024a4462b83ab17854a461c0860516ef0ec41d68b76a5171b2c361873702de1ce2402c80525164a4466d48058d861b2c40287391c8a1a942008e3293eb27dc4fa808893ff27fc5008088a51f46343db4cd78d4a38ca402c8050bfa4a2c66d928f19ae4a466f481c12521458e022842c99af38cc1d4874f0e861d4c94885431862337466b83f922c6488a3ddc7bb022222ec3ee51c380d2470c43c52918ea23a5c661854918d94a3e3528805a5161d3c36586370d861a1c354873704ee03b4236816f251a3a7c152829f1aaa380c01b8261251e17d445588d5100a089411082ff041a0e0c70d8349233e39a41e88932a51f115c22d8e831cee01540228088900f233c403528d942e)) (q (ReplayFast.packedGroup 6 0x204a405c88d10151e8646a87a0909f2354444480d91aa213a3f8c8d50fe11e7e469879e9003234c44547ff91a6203235fc8c90d7d18a645c86288f7f22dc314420f9002083a3dec7ff041d01a63df80688f6f1ef403447b58f6e01a23d3c7b500d1005e3d380168f4b1e9400b47a38f46005a3d0c7a1002d48fe3a3923e87171d2c1c543938e960e4a1c6c74b07190e463a583908eb31d143ac47618e8a1d823afc7450ebd1dfe3a3877e8a571d24295452f8e9214ba293c7490a4d14a63a485288a5b1d2429645b18b3616c22d9c59b0b6544fe02a913ea22b013c88a52a180a24a8292ec04f24b94aa62d192a8885b1d34216528180aa4a0289cc753227149ee3a9927aa47b1d3c91e524d8e9e4932924c74f249146ce02891b2a57b09a48e2521f8b42487a8e3c041238d470602a91c0a4130a2c90452018ce64802899c751226505fe3a8817ea36b1d4c8da519d84de4672125c05304950936029824c84a3014c128444b80aa112a227c055089d112602a8448888f0154223444d80aa113288fc055223d1e263a787888f0f1d3c3c3478b8e9e1e2a3c2c74f0f091e363a7878ca23b1d3c88e424f80a6093a29ec7510a7914ee3a8853a874f1d4c1d345418ea2150229cc7510a7114fe3a8853e8edb1d343b642198b4e086220cc5a50831031e02780c68197013c06545e58b4617920a0c0510281050e0288142828b01440a240c9809e0322061c04f0185031602780c4823b010408e413f80a204fa2dec5a10b7917062d085c08bc7168c2f145e18b4617822efc5a30bbd17762d185dc8467010c1194427808a109a215c045085510a60228428873f1d4c1cf43a18ea60e821d1c75307450e963a983a48b7f16842df45c38b42170a3b8c74d0ee11dbe3a6876e8ed71d343b547698e9a1da2822c745208923de02188f69d1b195c746525b8ea2496a90cc053243144b6022912c8f3f1e7c00b52bb8186027c95cc0a10c8d043e034810f0fb21eda956c44b0b4a105436f52ab8dbe042c8f152718c7e0a4414786df24df135426b8032a3c718fc8f152619cc2397c6c28e4582aa00f472251e38c7a029c90151cda05e415419d8f82a2bb3fcc893d09d080241ba437c7470ce612843bf912710dd44fe2518413089144ae36286cd0e6d445605080c492cf1bac2d085bd0e7209cc4b350d78dd6181439b50458e921d1c68c50378e0e19f42d185fd24e13b1e763902980aa13f2813c5a70c7e08cc15b501588ea1282653d0ab0802404a48ec37d1239326665385630ac23262653cca70ad633ea7dfd115205216b487b45bb8dd6454c2dd4c9f826a24d23a0cc9f0e813dc638384ff0d8e1cea7a4c1330a363d227b3c6750cda2d4a763c70709fa3b1c27f4f498e0e13f427f84611d8f10542244c9f8ac6157464f4741994e15a4685473f8e7e1b043a04e6788fe030405349838a3a260a701c16302c21cea50bc6d10d92259e39b8739129f05bc1c149358a3613f248ec37b011123f6384861106f61ce247bc071004608ca472c05100a60d9a46cc70906fa04c41b1483f907e212c95c489f8b3a19c437f889e91031944371828107ae2202456d26111b1227e11c85ce910319d441bc7451ecd1ece36384ef0e751de640d82ca8eb71b8c32884878e8a1d6a124c5a30f6501ae8118f5d060a427200ec9d3008a3a34216801d0e8601ac36685a30492121c9568e03215a399a243c6cd249a0f92124d2b1123a22b2035c743003a1b342d189d3008a3a34216806b12ce4934701406b93a61b943a1801d0d9a168c0228e8d085a0ec40358933126a19448f18939255a0f8447b406b93a60ec43a1801d0d9a168c0228e8d008610b403592ad049228844c683c91be6397c50b85ad090d09261e88e6680d7007431f8043007e1d0c4e983b1056e0b443728745008a3a3402083c51b2638041828403108a236c46c88370eb620743288980806b00fc02182ba803b274c0228e8d085a00d444f87430ee601ac00e8079215a2474958824907ca1ecc82487791266248c49a86510dc60eb491247798ef20eb44c2823912b91de633a874511fa1bec11c8779141e23943288880923b42b43a2894f123a24f432886e30cea0eb486b491f8766010402189138dda457247ec9650dc6244a44fc8fd00d601e400e891f04921ecc0228e8d113e380e0358079003a0924021804512de24e450b8a2107ca26341e6859b0ce21bfc11c9045202a0eb414085ad24ca380c2e748fd9e921c0c956804100863b1c1ef88fc9e93010402189591d8f1bb495b491f8e124ac4456c959255a0f8447e403593a60114746806b003a01e401a82490f6622b448f8966933f44ac20249678ee601dc17f807907060f9437283b1215a244c1b590a0923f01dc17f807907061b941d889671266247c49a8651079e48924b3c3b10dca0f44489836b076e4272489c96512ce194491248ad80d601e400e803504921ecc03b82ff070610b43a1889f12de0f9449c8a21079a40da44fc703249920d614092648ebb1d143ae481d850244fa3d9c5fd0e0a4aa201ac2ff13a61d140228e8d0e1200d43d98743106a24cc4c08b77215a207241ac1f713a619443728745007e010c1d890ad23c61d6c46b88d911ce236c41a8845080e0b4415b85af04fa44fc4c247b3885a1c2492680451d1a285c2168709249a274c1d887430ca2) (q (ReplayFast.packedGroup 6 0x40269fb9008a7f344d42fc8428a01311447ff900908b64fe47fa53f3811a4fca9d5c1132756048a9fcc40d084d4fce05d93f30f9d4fde3979000a7eb03dc0bd81230fce1fca9f9ccd701594fc604780ab02f61fbc3e053ef812a036c062526da25245bc93653ed8db61b341b253eb8e964fa4447883b11da49b29f4c6b30d764f9e8f793e5a28a0e2a9f1c47d0a814f8693793c309f604e48b253df85164cb41db82ed05f20ae415d93dd84e208ca9d3d229274d4f6e172836b06114f663848360a7af03a48c553d582964f2c07b93d38fa21f9c0915255808a49529e8c4d309fd4f3e2658cc89a0f15842b38d06a79b1adc1c553cb812202ea7a3c039007a00ec7a353c98cea0a0441b53c79cf2384c2e58e88a78b0d2c0a245f58f6e22242fa53c3a4de13fa45bc6f72446481c45b53c18da21b7427f53bf821600ca166c281059944d622f9134a77b083410f53bb9b220c1c6ff53b98dc6489a8a8d24322a2160230bc61711994ede3a982f322a94ed614583a2a7671b241d253b1892e1d7a9d7c15f02894eb608993ab8fb21f929d4c2d101520ae29d3c6810c8d4e9613091228dc31b843ae53a38f8e1f729d0c2e707560e329cfc07d05c14e7620a84dca737285428753998cc20ee43b5536f8e124dba9cbc6f90ef54e5632a875ea72704040a053918d6a1884293434186d60b941a0538f86f24dd29c6c28b076e0e7a9c5c8ef11c24e26921877b0c2a4e1e3558758a70b1c3c1ee8786a70718ec1d35381875a23429bfc6610ed54df617986dea6df1bb49b7537b8d021c4422285dca6f30ebc40e53778cea490a9bac2eb234d4dce378876aa6e31ba439d536f86f21cea9b6c61d0ec14dae1758379065502c606a80b0a6af0f74179870f26ae1e1a9b4c23106614d9e1f59346a6cb0ed48da5347876a4d1a9b1c2ed24e246d29b0c369068145861d89160a6bf48a432352d98de64b629aec759092e1dea9add27107494d6638886dea6131bac98453578c760e9c0da839ea6ab1c0c3c45353812a00ca9a8c7050bc94d3e3728ba0a5af195496b534d82ba04fa9a5c2310b794d26903889ea68f0bb41d053458dca1d729a1c6bf11ad4d063dc87d0a67f191415c533d899632ea99dc2e907194ce60b18144a66f09b412753358c3e1dda999c4e522094cc603e84c6a65f0bb4196532d876e4b8a995c2ad0c8d4ca60af813ea64f08c432f85c2a64b064492953238cc20f0c3b8532185160e7a98fc2ed0dbd4c7644288ef0ef54c6e47487a90eb14c6632886e30eb14c5e14591b4a62b089c15a531382d60222984c70526114c46372913aa61f1044213530d8e1619fc3c2513ba276149c30d86210eb2125c3bb530ba252149c3108776a61317e4982c5dd0bc618ac90f930523894c1e24b8486a60b08442de5303881a111a2bec54b258a15f44705301890e4bfe935838ca5fb15543b452fb84de471297cc16707054bde10b91c4a5eb04048d952f3a422149a978c73725df1bb41c152ed8842214c03452eb8cba1bbc3b445bb8c1616ea968c65d25a14ba604e80c2a5cf058409f52e584f6184a971c28b07494b861da83a4a5bf09dc1c152dd8f6e204c11d52db85ce0e32065c09d0195329e6539094a5b308c419552d7a39e1d8296ac12525a71f8c3d352d18dde4562967c5550ed94b3604e80c4a5971c0c3c248af8a8a11dc45752c98a8a49f2963c5530ed14b162a592c38caa1d62960d1cf0eb9498e23e9262a57f19542a4927f239e1d6295dc0e101914a7e34192488afb1ebc2be527f8996152493ec4770a4d498e2a88538a4b31ba439c521d84f2184a8e9c4790a4d46f6017813ea323040409f51818caa152c913517b89fa13ec26b813ea2ef134c29c516d8ca21d828a7c703227b1a0c3c25135881a112a451d12f11450b3e33b82cea24b1d1c90e486988ea21a2890c74923a51eae1eb87aaa04f1d4c8c04f498e8a45ea73bc745229d326e02792ba9367168481348e780de3d2246dc4b9253d2356472927e91a71d4489046198c3245da468c745227916ee2d085ba919f1bf492c48c980aa44d2462c753224921262b4884891870f548b648bb8e2a457a3d9c6cf0f6520763a5881c9173012464d48b78b3a39da36ac2770da922d63a389b2915f1d2493148a1807649f244ec1612379225e3a38896913309cc8c8438f8e960e3a2e6c59d0b99088601d8220844700ec111421f8076087a210c03d0841108e01e8422815f00dc05740ab806e02aa056c037015902c601b80b0824b012409241238092048a094c0490251049e02481268243012409041138072044a05cc047017102ee02380ba817f011c05f40bd808e02f211ec04b047908fe025823e8477012c11d411580720452212c03d0849089601d82248483012c12041118072044221bc04d086d10e60268438886b013421a443b809a10ea3bdc7470ef5173e2ce85ce90c3236c43046bf91ce1afa3dec8e70f79216647388a09047239c41147a591761e92428c8bb10a1204645d8810901322ec40447c791761f1a3e9c8bb0fa5212e45d88588f47233c3d1480f919e203a3f3c8cf0fcd1f6e46787da9057212c415482190962082433c89910cd223e46288b4841f2314107488d918a230a40fc8d1103d222e468889c9083210444748539082214a43ec84110f92176420885c911322344574813911a) (ReplayFast.packedGroup 6 0x1b34362846f142506662b58a90832b06640ca9202aa4b09cc119552384b651b2a90c6e70b5a0c2264ec773192e3272721cde71c861004718551f9cfa3a1c2728daaaa3b09ac125551b84f60e0aa8ac0fb012e480aa88c5a10b4602140418612a73711bc35280ed09891bbe1e186ef0ee1062e0c7818b00654d2e341911ca3871bcc9a54f218ace157461e4d759876158462349d587060cd49cd812480b7012402d8eee928b470c28548f5842e0bf22ecc65f22b10d660b184f30285016e1ac86ed238e3ba40258f0700b60d3c78a835900963c1c4a283051dfe1bac8df405b86b20134792805b225a3c8a02dd5111dd23c840268f250bb213cc7938f2d09be0d640258f0711ea016c4a289d51aea16a48df8eff0b5a0c14797872b1e29275602885791dfa057c0758089233e09a478a83051dfd016e79684df0012001402c805b05fe1bc408989d50fba1f84428887d0842142c2a585730af23cac77e855701d612fca89c1a9229154461ac950d8dda471aa83c40d08513c8602684611e4935d6004805900b6142c211895190a221e22ecc35900963c1c0268f25233a3cbc4a88085010e050c01685d9049925464a8804d1e4a012c783919d1e5e35d4a8a81429aeb0d640268f25005e00b422585d9809a3c940258f070bb21b04376912d0dd6541c7918eff0b5a27124a8c04d1e4a012c783919d1e5e0d640b1814301f21bb4896872d0dd63ba47918f15237e3bfc18285ad12a10d660258f07009a3c946ba8d731e42058c279846306b2050c01794830bb6112a1acc05106be0d641a787390bae4ab2790d5111dfa012c783804d1e4a544ca86804b1e0e01347928d751ae63c84017802d0206093427c808708953c860af804b1e0e01347928d751ae6050c09f84f903be085c790824d04d609b478883f51e29544e02595131e0d546633e82e0aa2301347928d751ae6546427c9511009a3c94025950d1e0d13e627b84f90dbd54660258f072a3201347928359042e5434126551984d609b478884011e29545e3fc87d9022554460258f07009a3c94a89919d2a2254560b0873eaa270d7c1a7873aaa23050c8ce802d0e7e543e136824caa1b175c2ed8736a38f05748e3550b858e40baa84c26b04f2178aa83c233237e09d42ef428f85f20a3c1cf52fb8bca4bec2ee55058e361c9c36f550380a2013c0fa550183364834a7e54ffa9f60e92a7ec19b29f60e9a906c6dd241953ee322828f0522234aa7cc4cb0a5d53de1ee911ca9eb1bec8f753998dd24e62a79c7d30fe953c63848362a2771be4265913aa5af49fc2a492d6a9df4c1c3bb513b8a8e44ea467c59d119d53b60af8140a9d7473c29654e9a0ee0fcc83554e782c20512a72c8df111a1a22906c54109064832a71c4d309f55386222871109f5226e37c889aa9bf1ea4243537d8e124df2a6ec65f0571536e23a849ca9b3179c344537d8ea64df2a6bd27511e247baa6ac19b27c5534e1e791eea9a304f427e54cfa3de188c1c554cd85e60e7aa65c67b249153269878427081a13ea8a9d16308d6454aa63c46b22c5531633383cb27d5530e21992010ad623b4436849ca9832214470875ea97f4a9c20154bd8e9e1c3ca5dc2eb0dbd52e6333864f0d1152de2f382d10d1552d638986dea24b11dc89254b384224712a58c6d1065552be36883a4a95b08c432f82b4a95705b4a54c0eb0415529e89491eea94b0bc408c832ca9470af415c8227051a00caa50c6cf0e79527e38483792361527637283af090d526e8fb8776a933061499654978b964462a4ac1690a414d2e32f934aa6c71d4c9b154938c2200740445491897a131c07084aca91f13142fe844ca91b040c082871d8e521c7436f548b805a009c09793c2a9130b1c11d5487860a087aa42c1432907041408186de8fab10d442e87d4a903058c2798140a8ff03c4089547da6a2184aa3dc2ef05ea0e0aa3cc2f9051e0e92a3bc5cb047951d606d84a9097d51ce19e85cb047d20562e5823d0876217440a54718fc60482a37c5d309e2112aa36c0d5006e012407887ba8d3711bc26386938d361a4c323546b863e0472a34c6f30b85519e42e87eca8cb19fc3c652f188de11b4043808525e1518e07684c6a8c311b49988520a8bf0b84a2ec08701061482a2dc0e505c2516604384c6a73f020c9cf54578242004411d54558f9e514e66b80aaa8a30b8413b82790e7d513e13b82e0a89b061c29d544ba29e50fa429c8530fc1512634384bca88f03cc9f8544590861012a21c1bd056d5106043807f098950fe3438573097950f60e282baa877070415c543988ae1ee2a1bc46109f950d607684c52867021c170523ba2c248eca18c64d0dca50be1d88486a4630bac9ec51c98e2a04f48e49230a85b2234423542b8c62191415a54298cc2509e3788770a84b017402f8372a84700942135421820e1b7aa0fc0e10952031aa0ec0f10221506e1098232a8331614290432784ea00b48db8327282f16dc1195415805e109a3e4c06500c2019c10f880b0fbe1f24a09c113001602aaa08d3f7043d503e37585bca81b0d4c1a386dea817202c3e454098f8a02aaa03c5b9085150160798110813f027c06354038fca40263ec81109fef14949fa4ff5a0123fe422c8ff508aa3fdc2068451084d500600580aca7ff03c49fec1110fae1f8c45c53fb8ffe200a9fbc80b0fbd)))) (q (q (ReplayFast.packedGroup 6 0xe43dd55b98816172c21b55b783ce4ba2adac163272556ce01f80e3011156c625284ab0c8d56be2368591098d56b6341878cab570eac1e4881ca50b1bec1e7836b250a47baa14c3bf28514a96208842aa5474a949518cc10a9631a2952d2a52545502e2728122815f02bca0593bcab5303cc1828112995332a40fe45b78b6e46faad3c0310465569601d814f009211749d255a3829603dc7278120ab4303ccacfc15502222014285559d82024a828bac08122e9566e12a820d0445566613d82730b79563e0a493feab1707f48dd8110a2fb03b48be55858496560e01480c6ab0300f422c9122aae7119c213556f812202e2ab4c3f907e6387aa91d005049549867328e1f080238d2732c3fd07fe38726f8c09d2405368606893d4866718fcac7412d86f25492087c3330cc21b141e1876b0f1e1e5c3cc863f006a1dc42d085a50856043c09682bb27ba36840d781191be13906028805327d937c6138863d0c7e37c46c192029be355940534da183ee1b6c2d186c503960cb49c787310e660e048c482251b0637c4901818d030636826f8c189030236861f38da11bdf37bc6f84c0d981a0f1c6294df194fe0f1c5364def879637ba6d0d5871b0a39946a48e5f1c1a368422d95229bdf0f3c52f4dbb87960f3c5ea4d8380e601b4263422580a204049018183027d04b62d085a50856043c31f80350db21b6c36281b3016a02cc0e282a1265a0cc46dd812d1b06480c077810b044a09dc399889d02c20e0c09b8def1be2292c1e58a5c9be3398c2bc8e609bdf2dd45df83cb24c1360e0399570844b360c0a885a10b4a10ac028920301de044c3ee88091c824abc11283fd2b164ef46f84225844a37ba720c5a10b46565a096c6db0b421694215863f006a1b642d185a700a640141269203066a03bc085834f025a02246c1846f1c81360eab78d829c83054408987dd0fbe20244198e411be20ff46f74e41844a097c1b942259c8254c413082249b0355cc6f78e35060e36026ddc2a12ae636eca278d809b7755c42369581060e36ec7258e512ad23952ac0cdf51b6a37e46fe95698af25562087c63f0b42169c15c82b5036602cc0e29583021e08cc0439570821f1b6c36282ff065a0da439887332b0238bcac395992b0a55a47128dbf1c1e0364079804b021d56662289570aad3561cab395852b3236dc6dc804b01b255a2accc0f307fe3814714804b2ab207ec08743338cc21b141e187710c7e0ccc0df82b9066603a433083c30d8a1dc43b587972b3218fc0df82bb045a0b82accc63f037e563e15d93dd0571400e6bc81551bbd0cce1e186610d8a1dac3c787970f3218fc01a87710b42168c2d385a50856376c01e900319ae0ccc0d781c505760ae413893dd063e04646e8824b1b96012c12c95990e5e379422d958f0f6a05346cb80512aca478aaccc6cd0b42168c362873d2b2f11bc90e4333a0061f143ed863f0db61b146bc833303660aec15c93dd05fe0cb43998ddf02aa0452801c5a10b4a10ac6ed863f0db6168c36295991af20ccc0d982bb05724f7417f938f065a462439887332a5612f46e58de51bbe400c6ee849502aa045420585cb0fae215421b43339af216842d2842b1bb6374c36d86c51b66072c07983331b920cc4183959b1ba21cc4acb8de4ab37374c183863f0b46169c0a9825f02261f743ef8809106656241b98dcb066a401412643339ba60a846e683332a4a0fec6e843339af236cc07985a10b4a10ac6ed86db0d8a0bfc19687310e6637946ef845b02aa0ccc72295370fc221f428785611bc5566631f81af038a36cc15d82b91a7a09c4047958f0155565e2d68b9eab2b0c0c0a98112ab270524ac8c0f10241563e06682e0ab1b16b46f8558b87fa3822ab7c3fd1b014abeab792af1bfd562618393bcab0f05640a88d8aab0b0ffc6bf55838c7e00d436c86db0b42168c2d386c500a6401412691bf24060cb41a7810aab03559c2d185a71cae387c71a8dbb1b06392c13280d904e654940a880f308b60bfc08987dd2246012c0248e091b3e55fe1a7824caafb1f74088557b81b60254061557981aa55de04780aaa7bb16842d393dcaaeb0c1c5cf5573aae6360c1808d7aaae70c0c1828df0aae3162ca96556f84c2096c6f5556d807a00ec6fa4e69841a39a2ab4d5690f6955ae3dc87b50f8a504e3ec9412aad31f6408a5567807200f46c3556581be0b82087c039021d552618f9524aa57015431f85a30b4a162c230844b2a5a0aec15c804304e603b4a9595490111558e02580471ac1558604a80c69c5f558471782571c2d5586132825b1c09557e3f48122aabb1a94972555b9b1213946bb555981e63912aabc5251b5155560a784e3142b048c50a850aaaa7035404787c381561f0c0fe55258b42169ca92555189521122aa7c5ad1bb555360a58122aa9701340248da4aa930584aa3c6cd0db213faaa2c5a10b4e09d411955438ab2132c29455418b42169421449b380ea01fc07380ed136554fe2d085a325ca4874721553d9b96172c6ee52738dfe0f3444f823924e554ee19d8d96aa2b0104a8a553988ce54b2a9bc5a10b46337467385e919c554d64749143071920fe1eb883f10390d8e0ee8362aa6739042008e2eaa6337bc2d68e38aa5f378471e84011c5554b607384c6aa5705bc044827704e60adaa94c0e7097d549e12583649427) (q (ReplayFast.packedGroup 6 0x1174aec812f0256057c075808908c25864832412babb204040e58f4d2bb204bc235906d015a419c22e946f00c603bc01380210036039c3dd804d008e419478584610952022409580c4825f04bc832846b20da02b4833845d28de3d3407796012a2d580e832960189c241aa097c0cd2bb2580c0979600ac0700bcb018fcb01a23c2cb08c4612c1f12a42235603abb203340af960188c2572aaecc0ad20ce51bc7a680ef1f064ff4a5ac4e320d517be2e285cb2c010a6e89187fd03f902b614d9065004e507c7a693f91f960a6c832802f08c651bc235906d0072018c077802100363c2c02380d1015a02240b1816f1f064154213906308b61e9c89187e30fba04841b58112815b034407780ad0ae6562a056d4b51f06039c765808d01a2011c01784630072018c07795d9092a111c22484df0b8a55343f587e50fd2222466b9123015a5874a2485eeabb302ec3e887e722ea137c45c54b580fa118c01784f32c290a6ea37846b20da3d3401c806308da0a6c7c1810102c63ec4ae580cd01c250e478587d12796253e24d906a85373d349fc8fcb08da51bc07780210036387c710894f019a0354a5a80d101123b2c0908f0b02de1f9482a87d902260c1480c82af053656c4ab0494f9e9a11ac8368457009a51bc01c8063129d55fe83787250e32520a4a7c7a70fc603bc0908335009a018c235906d08ae51bc7a6803922461f74077811305fe0dac4a79054a91750e43e893caa8df3d340a4815502a63e0c83385d320a94fe623696108ba7387c71085b78e4255fa235cf4d0042174c235815102aa3f2c15e906688d7174c010846b20ce0af4aec446b81de3d3408887e110fa00bc2db906308d651bc289850d08aa137c9fc9064a8df16dc831846b0ba600bc2b995390c0a10a22dbcf4d01de04443f0887d0fba174c2db80632b023554a37906903f606fc7e5546f8aea41aa2e9c5d30e4641ba2e9cf4d2c363b2c7a680ef0042006c017811128de033406a80cf1f963c2c23796110112419c0af960320ca12a42e9948aac07580c7c1548b8042006c01784a92916111aa37c0ef1e9a16dc031802f0f761144a3784592bf951be7a685b701de018c3dd845102221f5c3f1802f20ce57f4228802f1c3e3884229906528de5844a418fcb1f061cd4b07561d88a216a420f95b38852418a2e9c5d3089116de02485b71f050af623895b285670acc31982bcac3705540a990670e6a41522dbc02d005e013402585b720ca40bc09d84650bae112ab0cc04d0f7516de026804b20ca16dc81756179f06387c710948cac2b111c25a8520ac270a6c323561182da03acae5560f81de047caa6812109be0cd48ce91ccac0703bc3eb87e3281552d619a811f0042006c01680cd011205bc8e291cc864f519c21c406380c64154133906d04be406412c902f04a6387c710960301fe0c9c36094b4ac1b008400d80db022e0222b01c06320aa09648178253005a580c125560ba2ae0482b01c06320aa097c80c826720da00b412996030bf208caad9c16d2b65580e03182f1234d52d601691c504960bdca5a55178a1e402443a45d592a2142a031c0630e6241ba2dbc5d70499018e0318253005a41b412d960286bf545c0fe40678af241aa031c0270042006c016802f1c3e388417b85d520320954130902f20da0d4403185d72c0a49bc39586de80c7175480c826120da0d7c7c1806700c6094c077906506fa0de439a85b720cd582623584268bab1c242ea560588ca112a2eace211c3e0bdc2ea86df005a094c19086eb0465505e0e282b88bab0cd407f85d51e9927564ea9066a32f176411949d58e6641ba2eac35f1f0603bcac845b789ca27521afc2531c3e38842ea835f20aa0d3c1a9902f04b60954836941720310d7e2ea91971c3e388412c825f04ce40bc80c906d06be16da2eac2532c0a41540b085d50705581e010801b08ce4a4ab02c253005a0964b01d1c5205d16de2db9482aaff1cb4a41519781f2175408191a68bab5814836957f04a6387c71085d5069e1c4c817941704aa40622ead57f020a387c71085d5205e0954b0190188bab0584b02906d2afe03e408182531c3e38842ea9417232d5816abf81051c3e3884130826720324154b01c705064155fe129802d2c0641b412d8267205e55fc82a56039c3e3884b0186ed2905580e07c81030d821c7c1965417820a00b4a418321282d5806126902eabff023405555fd884e418aafdc40d08be109aafcc46d0a4157de76580cf01761254ae255f588d21482af9c08f015957560a895d4abe31c34ad655ef8a4a2adaaf6c14b1c9e048aaf5c27b011156460a494032b2157a61a795e784da0e0aaf2c6310959578e0eb9392abc3023406780baabbf181432b86a8abbb520c0a0435786ae0d7436f55db8f2248f2aecc7350e5e4572aebc463088d5756078958aaba7125425490652ba3102c2738434869b03e40f4814086870d341a186deab9f1c3c3c455cd8d061e2aa1cc04d2871572e00d80210111572610982fc8033006400f808886430c8418886dea827335ca0955c7891202b2ae2c46d01d612faae1c46d088e112428b82490989570638387050895466e237858b233556fe18882328647047418983230dbd56f625a8982a26b103489a8447280b1a042ef409b82a2501204cc0990136191aa03c46b280d56ee16380b88f77) (ReplayFast.packedGroup 6 0x1254225812f01f23d3404180ef2032088c136824520aa051418281df022641843eb87df0f9a20cc05f83cd2849088e0338087005e045c26f95c10255045e09780ad1f0603e47a6803900ce021c03180ef022e419440285d320da09bc13a827b044640bc80c905520ce012c18281130fba1f84891887d0a1641ac2b9857520de41a4350957128823b2c4eac4a9019e3c2a2e9c5d320ce201409780ad1f0603e47a680ef2a2d253e2d68cb68ba7179c08b9065015a3e0c07c8f4d00ce021c0178e1f1c42174c2799055088e112cae086812906177c89686eb0dda09a483190190b5a0c145d5480580ce021c01785b7284241b22dbc0ad1f0604bc07c8f4d00ce018c077826f04ea09ec817901920aa0c1408987dd10124ef2111c0ad2c2d045e0568f830206041470f8e210446115422b8116844702b47c180f91e9a019c2db902f04da41541349019060a04bc0808fb1010e018c01795a90fae1f7442a880920d6201421a80150816253c111480580ce01fc013849509363c2c40280c48b6f019c03f80270b6e3c2c40280c2929f418c2d48428900b02b47c1813903ba41ac4a78fcb025e02b47c180f91e9a04047d880670106021c4ea852120ce15e42858805013527562c5906e929f02b47c1810101f2073a2dbc94f015a3e0c09780f91e9a03bc2db8015115710d480488568b6f02b47c180f91e9a019c2db843b0b9641b413a827b20324154182812f015a3e0c07c8f4d00c603bca0881128b6f02b47c181011f62024402680f91e9a00e4033808701de00bc42b87a1081657f2097c0ad1f0603e47a68e1f1c4205540a990670b6e4152056ce1f1c4202b40a4814d029e3d3482a846b20cd04a63e8956e815b04a483380ad0e3241ba056c12f20aa019c0949067023e018c0778e1f1c4202b413782750e52473480c91b71e9a0c141b99471105902b605684df00ce021c017906d13aa04ac1349019280602b426f812920ce04bc83689d500ce00bc043812b04d25054030946f1f62406422585c520aa018c70f8e210be222ac3ec9473236e56a47a65473825e02b426f8067010e020c09490670e4a14842c9915ca8df387c71081090e4a41baa0ac02f00ce021c83694152843116cafe541580ce00bc04380ad09be27540958269203200ec22585c520da012403187b7111217c4a01c5a90b5a56ca4eac0ad28de4192097c12913a904ae2239405089504260849420825352d4056c12920ce053c0568fcb02563d3407d81bb036e3ec48348ecb011e4fd4292906a825704a4833814f01de04443eb87e30252419c0a780ef024504a60949055029a02b47e58593023e019c041807f010e03bc0138021003600b4017820b030214847d8926f02461f943f487d90fa604ac0fa906b025e3b2c04793f50a4a41a40dd8f4d021656a436890190a0a09a425495c2825f009c016801b004249bc0568fcb023e019c04381b702161b44a3a85048257164c0f08f0b20d602449fa852520d206fcafb4129815a3f2c2c9811f00ce01fc0778e1f1c4204a4830918b03b60784785812b024605242358f4c8257009c016801b0042164c0338087010601fc290926f1f620244835826d01de00bc3f287e90fe21f4c0bd852520d206ec0df810b1d961b44067850501761254ae1412980ce09b481782732032083413d906d010e018c017833d02521fac409823f28e652242e290652aa23c2a094c0ef025102b60568fb101f63d340a580ef2806553208bd0670e3a41b2056c0ef2a9a1fa442580ad1e1604ac0309415025e045c831541580ce01fc01380c6a7ab083411d412faba641aa095c049029603bcaa687e9015a3c2c033808700c600bcaf68573022e418c01e912308a6116c832906d095211242ff9440822f019c0439414815b03449ea849501de019c03f80872bda15cc25f406780c603bc01780ad01f23e0c024812f1f96052c0338f0b01a2045c833960101ce3b2c01b812b20ca51bcaa687e92246114cab99062a8df139c835412b825e3f2c05680fb1f62045c83381690256019c78580f91f0603bc010801b005e41ac2f784df088e56f429045ef812203440a593d527ea156caf64117825604bc7e580671e16034405680f91f06052c07d8fb10092018c077802f022e4194ab99063007a1164ac087a70fd21f342f74117825e3f2c0338f0b01a202b407c8f830296012403180ef281611543f491232b0200dc8318ecb01ce045a095c12f1f96019c78580d1015a03e47c1814b0092018c077846108da119c832906720c6502cac087e880cf02b4070811720c65804833845900ce3b2ca3787e5101a581c832840b2c1a11bc095906cac0f1184b06546f815a0384b00906701f23e0c0978fcb029603bca5a812280cf02b4b00906701f23e0c0978fcb02960354a37806703f95806010801b02d257662368088a8df045c831803d015a03e47c1812f1f96052c02480630ff61ff43dc958108a2419c0b495ca822f02b423381172b954fe62318088909b335cabc45efa796048c24a84df088d11ae390872d236d04be056816501f23e0c010801b27f203acb0390670112418c0a7845108de1184836906509ca102c097884d025504be05680f91f0603bc01688550fc610e409283350bdd04ae056802d084616a42d69019023208ca056c06301de008400d8f4d08d641b4a3780ad20ce))) (q (ReplayFast.packedGroup 6 0x5b0638d8322ad7f0fdc7ea56bd8b3a19bc44756bb89a61b7a17bc2f70065178e38985e2ad7314b4313838e919b19a4344481b8dfa23322e7c2cb1036173aa5fc28105ae52fc1c556b78bce470ab2ac2ef2ca95ad633f870b0bbd5ace07d811cad63296cb148a44ad5f11a421356ad81660742b2ac2892ca9582620896aaa8d3010c01f82b28b7b51a4b0485bcad574c0cb0491c29907193c3258c82ad5304240d053698de64da2b53c3ff07e23feab52c3ff20b15a8e0d582baad43089c15d569f83560c7c159569d8202019ab4dc2f327194c5e1d99316ad3319a434656978aa25a4ab4ad4fb241a0e92b49c53b0a7a1b7432283a4ad230e9c31d86450f1a1b3c2a0568f911a1a3284cd06920b20ff47ea50578e0e13fa7efd09920ae0ffc7ef568d8cd61a2ab45c7050bbd5a261158032881f103c213568787d60e822e0d5fb0b815a160b4811cad0709b412556818c721502b3fc5e91a61216642c88bcacfb058c0a0567b80a2013c0f951ada35a4a842824fd3a0ce0fcc7e9567987ee3ce2b3bc1852ce559d6a7d920d074d59ce17983db074d59c61e794f4a5e7226c265856725e623a2b37c8b1117920a614082e904720cfc16591cb105152c636094b0a62b0a2498a566d82c20502b35d66b07960f1c5fb566b987259a61e78bd08ef319c416b8778a9ff066ca7f566781f20502b32c6fb225245bc8f7862324c9598e3ad88d722de44a4371865126020e3c35b862323dd598632886e30b61483e36e82f1241e1502b2fc5512cb950563359414acbb595c0c5965b8a7614f426d9659890600cab2bc4d9090214e2b16c031082a58b2b2ac2270431594e1f583e52ca30614b27c2ed26595936b2686dd0a71593629e85390d8e136419582270315592e32d964985160ad23bcc2390ef258ca9c2d3850c765892b23c3ad05021d6c9359264ac8b0eb424388d722de0f2c37d92650c464c1ab0cc8d70c465862b21c465088d495e16b9256ac8319c42f49414ac7f154499252398cb611f491c563d85e60e92b1dc6530c9631c2b1cc1870a8158de2c9873ea60f4c1c8f7529d89724a72b1ad49d24d64de2b19c5e9113d58c6179932caa5718b4a9554938c1e524a9d3c5a3274d4d6e3a9935aa2631d1c898562b8c8258aa98dc64d2635588e3269622a91f11b4a47442188b21082804c1512011545e0aa9516815f0954057432382ce0c8aac5c1512b15205622b8814a4e31d4c93852ad80aa4ab2434c64f10d1448623b91208f5719d43d551d98df64762b10c3ab2c41254622a8950a7e7033c9f954158c9a50522f7c0f70bdd57b607b95ecac5f15dcaea54c3829607f26bacf211ae951b60a5946ca7d319cca61461f8c3e4fa2b16c67f2c5953d633394f4aba71174ae955c182a657022eac0510ba956a60a995a8ab73116cadc513588be44d2a05c14f2815562612a9588ab0b037cac252878cb64a1aa43c14f28fd51de12d94768b3f097ca43420f8b3e083a3dec59f0f791b2e0b186ca8b7309d42dc45b588de16d2adfc2732b7d0d360ae834cab8b164cae253bd84aa4ef24d9c62d13651bbe32e86ee866718b4199556182ce51aa918c3792461233e33788cea78b05849e248b9829222e202dc04700b5541e22f9506a9af036cab0534b87c24d2aa32c4692a814c9e3859464a6071bcc993513f88be4c0a317c461227d10b6317842ca57b084495e51c188be47028ecc3d529ae4762b16c70b25f544c62ce9131244558ae08480a5034158a61d582d72c41589e1d882d7235250c2b12c3dd29994c6e98d94f4a96b0bc4a5a5623a60e53d29b9d37319a2193c6355621879252fcad5561f87861dbab0ed27511c61d72a37c70328dd586e10081ff011158668b7838aa6e731ac32a865319a633341e1879722fd0efe1df9372ac2f57ec2ee56158ad214aab09c6150c3a4f9ab07c7130bc9583630291c2a50709dc9414951829e102c272842312a2143a365c4f5028514363658825067d142628480650a194b360f192ccac1701240a787b8ac0f096c2d692b9841a088204fc0df018e027c95c56038e0a1772afec51709f916e62dc8232abef03cc0aa8110aba7056c28955c38c76191425655c1860a0452a47c07d0a36523a9f9c48927e556ce315863b056916d62da9162ab231c1c282558182d205b40ea557f81c2031a8bec27922f9028e05280a30c8d53f607584c6a96b0bbc019547581ce0752a39c0e1097d51c6469819d00654a4e32a84770a92122a2eac15f252510862ea8420a8df1e44926531f8ea64c7aa20d32d234650960c681892405326e06f8c9aa84311d424551f9a3f21a32a0ac2d70d15504636386cf0e751ece27e87070f6613eaa01c5a50b461b6436684fb239b11842245065956a2a642b28ac0a0c74f2c07b960a9f631f343f180bb001604825d5c59d0cca22c24eac8f12485230e36e94fc900b1934a4e47df851a029a111c281118504be0bd87ef0fad045e0789590815b0524a0e406782c20d2c09f40639c3e38840568f8300c655fc8334063900a045cb01812f015a3e0c07c8f4d00c603bc11180671e16011c3dd4067805e019c043811709be583a2e9c7e110fa144a111c02f00ce021c08b84df088e2754765844b0d02387c71084a309523c2c11185b7855e584a111c117005e02b47c185b701a23f2c0808fb10122019c04384df088e) (q (ReplayFast.packedGroup 6 0x13bc36f582b87f24282451c8a3113d22ce4628553116560a608e81cab04f1e943fa8178aebb5d749c65761910a5d82c12c4cb0aca474ac11c88d1075608607887bab0370eb4c0d581f88ee223ac0ec4cb0c31606e8a187a924ca187424357a585ba5e9289dc55d227560662a8944caf971be4be558058ea24d62641c64d190556fe10995be918b154c1dd8191074a1b24c0288c4b02f11dc2a2848eb02b05443dd581396762d4c2198b1e90730ba441c8834b02318ac318980f8f0a1b3c29c51dd8502477441a521b8502486ac06c46d097d602e330961eae6b1c2cb9a580987c61e22c03c49b1519600604298008b834af42e058058c621dc2c01cd2923862f1ac00c07d09815ffe9358834affb199434457fb81224fd2bfcc79529955fde08681ceafeb05249d557f3830e07b29d5c0f127555fc6140838aafdf193cb4c57ed8e1a13f42309748a5ff0eb497f875caf9f1c44be757eb998e157466857e98aa65dfa312c8270c495f9e14491c4a5931ae496457e58c9e1a32bf1c6670d115f862b18580a6bf19f49af57df8aba151c9ae54b7829e2852a56d1c3296e52b2b7cc5e72df15bae32a96eaafbb166c32997db8e9619d4140888e8de31bc43b657d98ac648faa67d7cd0ad2533abebc661077d5f5622e87b8afa749d4478883d110a132c2b3877f0c4214babe8c55d25915f3e2228504af9b19cc2b4877eaf9719cc2b5877eaf8b19d4be2564585d20f54b2257c98c6218e435457c785260a8c32357c58ce62c7abe1c31f03a95f0607d96848bc319e42f057bfa38e07b2bdec5512efd088e33a8222a9bb0a2ca6e57bb82ba050abbcd77924915a263799688af73584c98357b785025eca9acc5a326b15eae01097aaaf6b196c35457b3871649ac3b057958cf25e52bd8d635177d5ebe0e282b2ac47199cb1157ad8c9a1d62bd5c06f02395ea613b91aaaf4f110420c5305a2b257ec982535989a64d62bd2c2732b664a1a41cc2391072209c19f536da2861ea49b6838aaf4705840a157958cae5e52bd0c46f097d4c6e333931aaf37061cbcd579f85025e4abced6b7113d5e6e388844529c2567428244c38986226abccc66711355c4e3899712af2f0b9c18653e787ae19d414093e6a84f0f04a1357958bee1aa2bc9c67708ea22c2b74c4792dd1544ea89914caf2318ec15c578f8cb60adabc6c6dd05ee12042a05659acae596429c418f831e120c2a0578b8cb60ae2bc4c56715595e1e8e381caac3b0ebcb0e57858c96223aac2c26b2b095e0e179978183224cb28afc71509a6457a17bc2f505ed5dfe0c3817eae635cc492481872ef15df606881fca2830f2c8a05177a2ee18e4924577b8aa650a2bbcc63922655dde0cd817eaeeb1c3436f573187c65cfab44d7312d110c5618a86deadcf0f84b7357738a7206d42a05771933e488abb7c19122915db6021804106615dae386878caccf0574b335769823e13fabb3c4450e221a0497d576587a25d62898c66d22615d8e368878caec3238496156178cf2585a90dc59d0ce208e490d56178bee585c8ac5751aea22dd41d88c50aebf56ac5a6575dae424cb22e8c2390ba15916b099644aeb70eec92248b58ace4c7445a57598cea47ba954c713255106660cc8aacaea719d4ba957578cce19349835755a94e235aa67c4c323a5189641c88eb299d187e312861eae835d0462983d116095d4e3398b18ac3b587440e5751875a0eac5de4a9195962adc2b48a90ae9f0604085574d88ca13f2ba5c6c70a095d2627f84fd09aa1122ba3c2bb0422548aba2d011215210048485743a9ae07b2ba0c3cb07922d32b9fc70d0f1150ce0409432ae7b1c3c1f0878891670644459478787c21c3c3c3569187be066cb4856cd88ce458a88ec3e122394b4e07881492d99210e96981229047208c421573b87c21eb2b9cc18514a95cde0b6820aac4b0a2cb12437785d6046c1bb832cae6b19fc2ee568d85ae5a32b99c46922c522564468894ae63011402185c2ad135a242de572f87be4d1ab96c1f703955cae1ef927aae530f8409e81f2a45f0b5c335922eae4f0bacb88572584220adab91c1670239315e38a8c56ae4306141f55347830a4d1a8bcc0d904ca0a6a30cc3ad0e8a0f1c17487010c3245e4243571fa2de5c2ab8ed20f2e3718f436f571988ba2512b8bc7070dda0bb493892e0a41f0bbc9075715830e154410196c903e207bc8e394d703995c4e34085dcae230ef496c570fa96a1b7ab86c1592aa55c2e31286bb07155c261e48a46ae0f4f6c201821b05a20adab82c5172e071c1c9e856ff8bce5bfab80c7090dda0de439e56ff86d21cf2b5fd6bf20b15bf660483cd1685528636394a0a5c30bb497056fb833659cab7cc41b232d4d96b299364adef11644a256f591be5bce44696f185ae19ac3465317aca64c5ab77c6c90da21cf2b76d1f9090d5bae23a888eadd319dc44756e7830e49a2b72c36b06155b8e02980550bc95b8632282b6adbf08ec408c8110fd15b760c38a7aadb711dc24756d98322593ab5fd6bf20e95b5e1db963eadab08441b256d38422092ab68c3b52c7d16fe32f85bead9f15440c8817e9d3f3a7c0fe56cda75a0482b65c0f302250d7e079815106bd46ee8dd81fc9037167440d56c988fa14f2b63c2d70cd656acb47883aad8b219424556c389061204a5a8033044e0caa9b5c6ed26d5) (ReplayFast.packedGroup 6 0x497c619491780e601bc29048c3acae45c4b2d47678bfa580a370c46306b213cc01784468a9f09b48e2419f8df60f3c95a419dad2229ec370819d033e153c68285610ad6348c56a8cb10336618a2a7c3bb03225a4c2a787670ac227ac4f696948ecf28145039694833b06740cfcd331452289c459419d8ece11f49198ad50e0e11f49199149033a245c0cf89192406134c3a886e926fa230c36f476789a65b3c563819b2eee26ac2b18a05140e348c38387669357066c4d58cb1135a0ee4b4a4ac7958e158c54a46e194f65a443708b492d9e2ffa5f1c05100aa1412461c8c300aa2f8a5ffcad7158e158cbb78a9497c70be48b288c296935a443708ad716922ac42b08ac696931b84b488a7b03222b5cc318ab10ad62a52461c6d123591b8653d96910dc228a40cd8a2731551b8653d819b0dc2540ca808b4913d645244d5856311852d260cd95032a021584461d20514091b8653d819b0dc25a5c53d83db078a066c1d488c311ae44a45a497772d922f8c5ff922d16712f8e37c856b2eb22c725a4ca7b0aa21b82461c19b118615ac65d8c412eed230e6278c8e8dc30f6c461819b19be2d2447487a917c6281450386e097c7066c2b0856317c626b44d586e1a41a5a541d486e097c7066c8a48c4f13d627b41d4969496932d242b0856317c648b459c914916392f8e5ff914917c52d265a4922d18151b860cd8751184a313c652856b19f25ddc9ac85430dc1313e0cd96c91883150c6204c258ac2158c65d9149191d230e0cd88c325c614ec2a18c25269e01440278055135a313c27e81ed0ac616245034c25918626ac61285632f7a28129a7d6952cea0ea41e2922311d21ea43ae875f0dca19541d98b88a5c7230c2698c8f0ad632ea627c9ed0ad626b2612c9eb0ad626aa461c19b2d924f8c2a186dd184a158446183c5244623a43d48c4107524b8a620c75d2c9e4d3a461c19b27c65b24a8188c30aa22812612c19b229232ea53dd69118ba5b7462785610ac6310453d983518495b762a8969118ba5b74612856b14f65ef462056ddadba5b22b48d691315a0f7c61a45c18dd617e42e058af830e44cac56ca7b1232245c0c898ab876e5a52c54c19130c71544b644767ad2a48343b3971aad235a44c54986303226282c31d8633156481456358ab8abe2ac2c31ca952b5a11f43679862b15329ecb48cc352d03066cb4886d10dba5a027d6c4e109ca3eb2c53c14f27e962961ff83f921714fe623091af0982128c323534d81f24d328f4c05527f147968f491e4b14719843b858a1a26618e4bb5579b89a65e6a465c8cb23c114361b5850ca94f19c4a5348378cea20dabe9c6f92fa54ece33083b905164ecc3b8589f8a924b0ac4ec36103ca0d92c02d1d7300a44cc241978cb137118422557b385ce1b94bd951e18dfa4782b87c6ed0ea218f4241970eae371d44b8d8540ae3b1bb43a884d30e1a5c7489957858dee1dfa385c4d909b618c438546f187821bc241cc6ff107117962d18711088a1a04be786df0bca04f4a4188f4ae3f11fc06084ac9e93166cbc246bb8e96121c46f88d72e3e4932249c6b90d5a1acc35d8f48891b124c30d848cadb719542a496dab0e702d415953e5b0e6235a41bc83731361ac49f2589ba3de1aac41b589987aa53d2c4bc64d090d625632986e30a921d82c49c659077d624644288ef110e49d4c3656438bca177c2099642a94f0f4c41a823925660b2a310c6ab294d14a629585290c421ad43bf51e18cde4782b0ac4792c29623e40f93dab11b0f34b13588b812e00ca98ed31d0a554ee632893b8ad771d44b5d58898d7a1ad435783ad2f730f2cb0cd6132f725864243588791ae121ab44c6ed008601041974ca1830a4b823d1cc9719411c2e24196888b831c2c33f97350b82177a02cc7db0f4601640895885809639a2c41cc1f304a30aab54c6510a965aa2b40d6810f190e761ce94fab103061455452fb8cf24beabcfc74b2f3d61fe35480ed097d61f684185ad203961ee13582e0a3af457c8eb8463119161e6bb28a3cb0ef0eb41e59306b0eb158c6105873a25248b2985d241261561c61e58b0095ff19cc33a8afeb0df199c33a8b2c912f0f3c44b586d87964f32c35c67507a2490a24bc497248561a61eb9242b0cf0f3c9118c32b0cb1be4bb253cda4861dec31193ccb0c706442a0524d85025ba23cac79524994eb60788149275961862b4923e9063202441856638796598ac2fc66724856176b7a92c2b0b750cc07684c0b0b317a4bfe58578c960eb4b7a875ab0ab110c97d58538df659129e4c3ad2791614688e81872d01610e23c9842b09f0f7c3c4584d8cd219ac590584ba3ee47bac24c8df111a5052c23c6eb0cf61c0c2dd52fd8dd24bf2bf7c4630895577e16b97eea7171c1c39e52778a8a47cc9c5877b110a1ad4be845bb8cae1814aef90d70b7649dc39c56a98dc61d644568580a523196c94840a381465aa29d1d3a301596116080809d034157ae23795eab08719cc97958418cce4bca963c6590f2e1ba4963583f8e061e3c89e583da2ea6032c1dc18727c560e62b392beb06f151c98c5835830e4522a69c6fb29a55fb638687930a2e44f4bf6583388de4b92c18c36b2c4d54663578758a8af1c0c3c64e6984aa39a264dc7e7101e515a06fc08d0171032606f8c9b2a320322c17c145027e1c1ca41582d8e5a))))) (q (q (q (ReplayFast.packedGroup 6 0x332c2a48c749a573a7473a85ad1c01304669585a304be169c13b824d2a66168474e8e751c0238642d68d29182208e45a8576da2e23792695d5330b423a7473a8e011c6216b469582d716a1064e0c9819724055b7631f862d05755a5eaac8db8aa9f18fc36d954eaabb338c11c8bf6aa7f16842d1846f2ab954f60f0918aa3fb097c31f86db0b4e169449c8afb12760f1c58591fd074d54ce39885a304be169c13d824d1c325446a989511166154c612f8bf6aa23168c11c8ce284bf043c12f4a198c5a1b143b581c90ed126ce1ff8e4a8163335c058425f84be33a24c7c3ab18bd0d8e1d883ad16f5097e4d980a9007e263c12f86350b4218b450c836307520a94354879b01ce33744ef8cd50ca21d6c48e88df09622194b398c75292745a46494363936600fc4c783631cae0ec41d68379288318d431e86db0c5a2dec4ad94409433263c4d9803f04be183c05a89df123926ce4c789b3025a0de41b4863f0c5a0adc1688a1918be2d6cb108bcc9433263c1bc862d0c7e04b412f82b705a20da450c93ed8d4e18b400e93eca887455469253bf86fa1cc4a4949b3876e18fc4c7862d025a0aea4c7c9b3131d4d8e31f862d056d390636c863f0db618b42d385a5056e070c05981b1277d387605982ba9367168c2d389b32a3a26cc9448e410d9a18d431e863f0db618b41b081df1c3a0fa401a94409c3b4a240ef81a72c620fa24d9c9b31c3a48ce316863f056938764d994429c0b09bc1254ded80fe020c1054d2181d6524a4d9c25f15a6263c2c989b295a71b34362873d0d421cea4c7c25f06c62b4c36686c5131e1ce4353953295a737944c7c6a50d42390a1b1c25f0d9a18f436c85a30d8a179c674898f0e7a1ce4283879b26b21a9c6f68ad306c634844d98dd11b9a0fec3ad88e10f5e160c2a185391c3926ce021846d1c821b3436d80eb02da0224134953f06c10d8e12f86c50bce1b3439e87390f362b4c0218e4106c611b436686db0b42169c11991bf1366020c1b083652d224d8ca9e4ad38d9a179c362873d08da097c39c86a70db61684a9891bf06ca5a4436686db06ca0d840fb80431c82168c90a8e05055648cca888ad2aa631b342f386c504be1ce435386db2a625a4e1de832c9c0b5a4c2008e270b963812b49ce070b9638eaa98c1f7064a48526f6cded0d9a179c4c786c504be1ce4353863f0c5a0ad4a21c63f0c5a510a6f6c25f0d9a1b142f3898f0e721a9c9ac873d28ca54c48b884011bda16b471256918b461694279844aacff37ac2d68e0eace7152c63a55978b46169ca8e51ed8caa152c3af498f8c5a565c0968ce926b218fc8f6898f007e0ada8f6c63f0c5a1d6c1d482b4931f565c1bc812d11ae45bcb39862d0c7e256c49d95ab23da263ab39d67306f226cc48e56738bce18b412f86352b2e1aa43cd935919d201ccb3a9673263159d62a1818b22a959ce46f886504be565c258812d19d24d646498c750ca218fc316916901520adab2dc4672a81565e168836919d2097c31683791432565caf2c6a70039286636686db0b42256c50c88e507620f148d4d1a90eb5565e12f86a727d9553ea1283a4a7db284c076891ca513168c2d3951d27d90d8e1de8362a2e3553c6e44363ae020de436286cd0db6168c2d3832d065605a41b18271054245c416f824b01f202241b08519069a4a24b3343638db61b14196921506c65294ac8c1b70346478aa9fd36306c9548e2a28d18aa2304dc0f491e29a5b59fc6965155a2aa151c64051559a1a152c63d4e1d9a42151c68a418b8b4e16940c5425f8b42168c12f983304be0de48aa8ce70d9a1b149ac8e1d0e6e1e642d18ce9174a338ca1888df111a59045984e1d8e66387474e53598b4233729a7c2e7075e0c228aad34f22a94b8e31686c5037a06fc3b8515584be16842d198332a6e3a7270ec12d1c0216b4a328e7484bf1b3436d86c525c6544470e825f0e764554238836106ca4d64a9f936383be082a9acc6cd0d8a1cec23885932a7d4d3e087879c9ccb1b3436c86db0da61b140ef81db2555097e087825e9c3b16842d18833810201fc309425f99d20cd467392e3269e20cc12f86650b424b8c9a78ce719ba19342f3863f0c5a1b8c70e888b2cc2086c15a83a929ca625a70ec63f0db618b436288dd0eb60ea41fd8e65056a0ae46e89545036e0cb2419c5a319c5097e3ce8ce90cca38742d185a10e5e38a42f3863f0c5a193434588c1117e222c8f387a908de184c13a82b50752625c35585cd08aa056c2b985a10bce50c4289887b10660dcc12f966119b94d3e2d185a12b2e4b8a0c5c18b24b50d8e0b680dd0d9a1b6c10581e106c54b8e36686c5021e1ce439e85910f394a260f291e2a4c3070c15b52338db61b341b08397313a0fa28b8c63f0c5a168c2d39170a42b49846e98dd107f63732902c3b5065546b631a863d0db618b4a205171aa464fb28b2cdfb0b5a39ba6f8c1011be1455636685a10b461b14137873b1a6711c43094d238d021114b074d0588da13123c4c71507ba1e2267cc6330c761aa2652c6ed2eda4d8a148c291032e59ca627c46d251131063269214984b4a8c605d09121d60fe48084b49830a2d225ffc65f0bf2503a5a4c3db05e60a2c1d34ac7875a1d7a53dc2f722a928a630786110111281631595e493db10cc88349eb80aa01442699590935b1c342698be29357) (q (ReplayFast.packedGroup 6 0x114403094250e6a39cca888457268239ac3f484490fa6125425493cb1acd5096073803f1cda4d648fe84551ce60584735827b233103a602580e91822383a8c6d18d292603cc41887d902260bfc18395251be946360b580e7007e20c48c68155029239b46d1846d233e17547078273284a37d2a98cdbf01e620c43ec8ddb02a2044c17f95251bea0c1c7259531054a3892a98c0391bb6054406c87b90ff639c40fe85791cda51063998e74a77703cc9dd5425837a56247254e3784da4862418c7e51c6e20c46084e379c6e368c3f288b91c3a39c29a0cda30b46169422891fd0e6a39cc22b8e6b08964b7626f88b8a3fb114436686db0da6168c3628e6d08aa551c8fe4e69819e037a71bce751c1e38dc712825702c2012c01c87311ce6544473487b5019a03640698ddb1ace165c8d6c1dd041539a60aa87331cd938de73a82771c1e012c01c87312a6239cc399825b1cda05543da80cd1a41387626f85a30b4a138c2738e6d2fde39aa418c34f066a564c6d1482d8096096c3da40e980960124707834f1b45006e41680e9066a0cec19b953b1b46397c00d8021106246b41f1483183be077472f8e1d1acd03a60748df5041a0964a2083731062087a074c2711cea03a4690c6a705c120b673a882d1c6e051c0ab815b029a376c7368da30b2a014407c8d2103ba49e271bce371cd2509412c804b25ba0a846a580370f6a1e9c66b87ff0476003405552dd809637d4ab6820d25b939a6a12882d00820964025863d0c7e0cd419d83371b46397c02880f9269a480ca9d81e903ca029c6ed8d671b7e0a840ab8e692ade55b49a0542584b216842d184511cea54c46d1833b284a54c46d1806500c21144739935908ae03b435385911cd6131424a84a91ace02f464d87d09cd3034406a8d671a9607a404a80cd018520b61b4832d105a0cec6d18d871bea0c140a99567009638dc73a8e692a6316842d184512a225094739551188a24d6422b96911cd50cb636d86c5053e0cb49ee482d9b0e054c12c8df5041a0c1411d87ff105a0dcaa20c2ff27ba37d418295329c6f0964a208df5041a544471295312a6e376c3ff8e370476368c1b5953b01f204046c38dbf2b521f7440493bcaa770cd419d83371b46397c0af81df027d54dea988ddb100651046fa820d277a167ca99c3011b0e06e4725553187fa035472582a51a955106a208e252a23036406b83fb1bb6352ca49c1bd1c9551061b486db0d8a0a7c15093dd1c96352c19683fd07de033c6ed8e751cbe359c0b2859703c249e2a12c2790d46184a9ddc15102254ab62008e24a3fb4ab47354e4780a2478a71bc259067608ea71ac183240538762d185a7058e09447074e0d81a203646b14dd18c7e18b470e4d21808256422e9cd9d01f235fa12fd53104be0f3412f83c523fa291a12fc25f0ba62fda585c62d1a4109362d185a704d609324b8ce0d1ba1256eb44895881f701042d385a5013a03ec01945d38ba60edc4ad45d392e2097c4ad85d307ca38dc1b583bd15cd28862d185a704de09324adc95b1c8e288412f83e49443256c2e98e351616097c510836b12b2553a510c6db0c7e0e9471a8b0b0b461b14b44832b065a064c8c48a2096170144029949292b7174c2d08b0b2776008403788f712b604746c053bb9616043c9dd8a2b179a0eacaa78c5ea7770ec4a204e079b3636b42e58da4961725c449d86db12e218fc70383a527760eb458553bb821e25c45ad4e078d8a174c36d832d0c5a381c0d7877116b53836a9d8dca9c0f174c36d9689075a50945854a21a69a524a4b8c25f0b46169c128897107ca383411c93bb1442391c1d6810f1a6128862d185a704be09444b883e51c1a08e42e98e3706d62f1c51083c11a6128862d1825f0b4e09444b883e51c1a168411c8d292c8e4eea4b8c6db265a168c2d3825f04a2174c4b88e071c1a0fac1cb81db1c120ff46e5497184be168c4b8823914425092a49cd9f067638229ddcc3304722c2a414c6ff0ce20f4c414534389961c049a14e9d810a021c1c14e819bba372c2e58de494473a0474e45d38ba6550423385d39446174c18d95248ba716842e98cdca6b3116c22e8e6c9823168c2d3950e8ba7174c9ac879b26b21b6451193bb182218f4bb9855725464592a1ece6b0b5a37da9acca232a6618b42e986350d520a7c076827704be1b3497885a1225605bc695928c944754cc36686c514461cdc9ac95490ba618fc31686a705694d662e9879727761b6c3629359066250f2a20c959075a5102a1ec5a119d233745d283b12b1a392a9acc5d30d4e18b42e982730c7e0ae407380a90f2e4d64a928381008650f467489df18ea59d432893190112237c2588865292550f62e9879b144654cc8954a238e6605bc9dd85d32a66097c36686350c5a168c2d385a50d8a1aa43b592f104ee03b412695cb0032007401991e914463a0670c85cb1d014eeea99825f0b46169ca1e824d2776385aa1ed53304da544470b53bbaaba2cc2608c7970ba525c64b88a23047224ea2e9cc11021e549417f831f2a6654dc7398d911d3a1e7439985731d1211640aa85d30229371e07695d8982354dc0878c112a6618fc3169777287a395c36d86c506624eec5d24c11982254ccc198765036a071c3ce87330ae654dc7398e891b8e55646c85833aa66043ca9b97779d22277c4ed8ce90316) (ReplayFast.packedGroup 6 0x3836b6f8120942b047c02e8061003612542548a151cf6048c20587c78fd2212c21a45d381b21b6436d8e0d23fa013c04a803f2406174c08f87c71c5606cc0e2810a8f8f150c06c8e0d23fa174c08f86cd0db21f1c9f7914b09522a745408e2d1c4e14142a4810f09ce32f23e3c543023e013c01f8095240618f436c86db0c5a1b143e38e2303ce36e4085853f1c5a14940e181190ee2387c5cd83b119911f1eab487c7038635fa3e3c11f0db21b6c086974e8ba7013c01f809524061b3436c86db0d8a174c6ce81411b725c6c71687c701361f5c3f795311c56149454e817d026e07a45f583c71c4554c60e495691c4638c40f4858b153d1f1e6ce8e2d02821b6c36286cd0db25c6c2b985770f8e38aaa8fc0f32b15547622b9122aa2338bc15092aea98739c46a5954a8f7703cc3dd53418b42168c9a05353801a08ea9a0cad30c25351669f95491a8938960288e248037596c00d51fd81b203546a14e7582b2052c6d34e71809a012c7084c9d993a39ea737c2ff238d39b613d91aa9c8f169c2d2804f012a391a72fc4a92381391e0198e398db21b6c0ee81d9021538d61018aaa9beb0f5412f4ddb9b4a082a6dfc4950ac62a426d2c1811c69019e0ef80669b471b34362873c9b0f0524c104d818a4a139c9fa4d678b42168c352921c9a970d3c6084c9d9d0a13946d44c958ca21b8c9124a159d1e39ec2738da8905f0f5c12f47c3992a3272289d51f0a2613842718da48a2739e42738da686e7057caf1414180a2040404b40e988c65a4200dc01b0a26164473a401b8a2615cc73681411bb605643e18dbf0036368c8fe80f726a6285200dc01b1b0e03a4020805101f2480c04a8d670282376c06887c31b7e144c2b98e6d02b207f43fb87cd27961254738940309363602074c7c30282376c00d8d870082352c06a94c31b4603e4723801b1b0e05043e1934103a21b646ed8d4b01aa530c6d191c7063a38e4074863d0c5a36fc29f94271cde18fc970935905fe03e428985731cda05640fe87fb105e010402792031ce2399c0f48df50a4a500c72f837318760f4c59954c38f8636fc0a08ddb1cda144c2b993532bd91f0e73681411bb6056428985730036361c07d81ab1ace352c068808d0f854d665408aa70a922a720a0c1410a254d4e26f84e51b014d06289801b1b0e06ec6ed934102b239b42c38e74a683006c6c381bb1bb607146a581af1b7e55e466b87f901aa144c2b981fca55b0354af6518d8d9a1b64739c05100aa1402707c53f0c5a1b140dc8e0e9cd7013c9a94e4b8d4e518a712c0f92405144e087863d0a2639bc36c85392545387623095509c1f1dc495147c98aee530a289c01b1b0e144c0dd8ddb1cea1ccc71c81c707fa392a289c7c91ce2006c6c38e6d0af2144a3e4c01b1b0e1f2473681af037607146df8ddb2e1a352a07dc04f01f537d626f84e11b0339ac418c5a30b4a626a3e4c01b1b0e1b3436c846d02d214845f185130036361c0e28d4b02d211b429084df035e36fc02080d52bda368c07c91c723c6313c1bf8e3902ae554a3e3c10f0aad144e0dd8dda865f335cabb40978b4e169401f988a8037025c08686db0d8a5a4c04b8e390036376c956832f1b7e03cc04b8e3902a6144c08987dd101204341968df50b46169ca8e93bd1c1d006e04b8e3902a6168c2d387c70036547470747c7865e36fc07980971c72054c28981130fba1f1c71287c927da352a3e4ce25012e38e40de83fb1c95144e1978dbf012e38e40748153021a00e436686d90db61b4c2d085a30b4e16943628305060637d47258043065a08ccaa288f7237e0aac71280871ce6383c6a580d7009655dc3e287b928725444735955125550cbe04b810d0db61b143e48513065e20c419945138a26376c3e48097021a18fc316832d1367069c15c48318a264d623e4c513034a376a289c0971c72054c086851301b203540688e251a96359c196803f0362013c6f88d811ce2368c70e93aa8a27025c71c81530072168c2d383fd0802392c712829f036254746fa8d4b1c1e0c1410687c9310903a62d085a304a6099c1318e731c4a1a942378612812f39d404b8e252682376c06c8151231a03a401c87311ce609944188da32a22448c43c87331cda26cc737857b0a2526ce71281b51365524e24a8434906320c43ec80aca8830994a1c5341a31a18f436c862d0d8a069c0d48e6f0ee214e495181418b2e39d204bd18d10621f640a08d4b007e025c15081b11bea392c18381a51bb6054408980ef01e2480c0288da2828320c466b8141268257fc6b3534182824d048c688312882376c0a89412a88354fc36686c502d6076493c8593284b165c39b4141a68203b48c688310fb21b3436c805d01aa033c0898ddb1ace03bc078816b03b202746d19279018a05042c984a909f54d068c682ff2a4a37d41838e4b268203549acc1a71bb54d064188cd70156002ca2082ff2a4a37d4a9f8e7304c203a4736935902aa1eea8c6d3411062335c6df918d1a9603cc3ec942502254d064188cd71b7e46346a593ed26823892a12c05d2aed4fb606b9576a6834d046ed82ff01d605ac6df918d1a9620c466b8277070655dc0678d67009e043c9f682e0a68336fc8c68d4b109a20c28c6cdbf01e603a441887d9231a376c0a8811305fe54946fa93412a6209741308e252a7e39ca9a0c5a30b4a))) (q (ReplayFast.packedGroup 6 0x1b642d085a31bc614142738cff13ce45c49418271065a05a4627434d802e035c06780010036168c1a684390b2620c42c28d971b9a37746f08de31ace565c27384891d0231da21cc6cd0db2164c6ae84250a090d3636686d909fe005c06b8001003620c421c834d1b2e163428980fb1b5110e600d85a31bbe38a42c68d672b2e144c74293c7091231da1a6c57301ae000402e806100360d346e68ddd1ace565c20584e51d0210e442a88730a150d3600d85970b1a144c74a80fb8912319a00bc0011a7a005c6a680fb0b260c9eaa3883081f7000469e863d0db203ec0dd81a31c1e353a07dc0171a9a20c469b8d3909be03c402e93fc80af138ca8b40179a72005c6a884e72b1e34da00bcd39064e000469e801b081634e402e8061002e34d40698d431ace354c0d18d3b01ee048c3f287e9101a212c21c85cb1a82093494483691a8a16b42114017800234f421786cd0db21b6c36280fb1a763544282971b0376353c2928cb28003018400d80d501a2174c0008d351ace565c6a98d41084a353420585cb002e34e402b8d3b01ee0d3421c94672a990d362128d4d064f139c6a84057803610946a6840b01f634dc6a884e7064e22e200bc0d50002174c6b38d5301a234d4acb8d41084a35342e58057009e37c400b4057803616842d18043105e283a00bc00101aa174c0688d352b2e35046b38d53084a35342e5804f00361b3436c863f0db616842d18d3b002e01040ae80571a8e0e9461983871a9207a41a684fb189e09c4566882f8b5a34fa02bc00101aa174c0688d352b2e35046b38d53084a35342e5801b0b42168c14f8d3f0b5a015c0f48acc80af1b3431a863f0db616842d18d49074e30cc3c6882f169d005e06a80011a76174c0688d352b2e35046b38d53084a35342e5804f019a006c36686350c7e1b6c2d085a32e5a0a7c69f85ad002e283c68392031a920e9c6198acd026e1e346fa8c0e802f000406a85d301a234d4acb8d411a7e083400d8d671aa634dc07984251a9a172c205805700c200f404580170f4a21743fa95b9087205ec2b28d508be3138c091400181a200042f885d31ace03346d182771a4235ca2f8c0d1000221446b4801b0ba6359c6b885a10542357c2d6803f019a168c23685f11ab2215c6b085cb14224a0c9448d650676303a2f8c46d142a006c068800110a235a420585d31ace35c42d082a11abe16b401f8061019a1b342d1805102c602241358d610b9632ac2f8952909821e5442d8d6f04be15ac21c45f180c2017c44485f0942b000442886350c7a12b242bc053049a4a0c94447c780ba01843e348518036174c6b380d1000235c41508d5f0b5a033436686d9106211843d0885110ae13fc2c2952d0d4e35ca42bc0cd01a2174c000801b1ace35c41508d5f0b5a20c423087a110a235bcb488d6b0af21684666858b225521466b780550b4235b48a688510282356c2928cc290a300fc0fb86cd0db216846ac84ff25064a246b2824d1ac20cec53381ed0302025a000c001084b12a43d040018c5a174c00081b10d8a06cc3b8801b009e545436c863d0a72050401f8095240603bcacb8d670b420a8402e86cd0b46141442b84951a1e21442128d771b1e35ec6be8d890b5a172c2738cfe90a328546d4442580ba018400d85a102221f5c3ee885510a236546618cdb0a9210926cac01b083650f4adc967e9a1f36b46ff8e991b22395c73f84e718ab0c1c9d548578ba6013c01f80952406060492e4001812a033400080c68f43168c2d291cc8003387c027803f012a480c07785d32b2e359c150805700ba017c00d803d09521e8473f8dad1c2e37fc2058e25041a364442b81130fae1f743cf88090001215e6c882a11bfe0c1c1528e568f43174c15080951c3e125425480cd0f42565c00d86cd0c6a18fc36d85a31b6e36d46ca8dc12b72083468385cb10b61e341d38dbd1866204c12f83d728ed1e862e982a11ace0254027803f240603bc70f84950952315436d86c50d9a1b64b8d9597019a215c68387a10185341e0f480c290af006c36c86db0b42168c0858d991c0e07142d695571a1d1e862e982a11ace0254027803f240603bc70f84950952315436d86c50d9a1b64b8d959703ee017431a863f0f1a07bc1d3825f1c4a04dc3d08d891c2237dc42b88090fba044c18382a51c99215eb03801a8f43013c01f8095240603bc2e995970b420a8402b805d00c2006c20d840b0f4235f4b3f8e1910ae1f5c42a843509c2341c2c88e1290af565c1508deb009e00fc04a920301de044c18382a51c111e8600d840b0b46172cadc8c3310ae1e846f983d707aa2bd23d0c01b007a16842d1820d0b5a1e840bb8d0e98ab1b6c36286cd0db25c6c2e9959700ae006c01e863f0b42168c70a8dfd1b8a36ac73e8e99041a102c2d685cb2b722b34687885703d21e841d3817718a9359e2378d669c3f174c04a804f007e480c36c86db023e042c0e182a101de071470f959700ba0184066801b018e12542548e2d1c2a384420584e70f8f1f1c0914e2d8db21b6c08f810b01de174c02e80cd1c5a553409085130676580413b8e3f09ce38ea716c5d300c2017c3f587e50fd2202c3f8884b1c5a47f473e8df71c9a1494106817d0756087a8fec11f0036102c21a95b909ce144c74c846d1acd38b600d8dc52ba23702711c40b0869387e0668a15018d) (q (ReplayFast.packedGroup 6 0x8e416b9034803b00744a1807700ea011403c807b26064a3442d82d1123f0ef4a34485b803a24e448f898d079225841d6894305fe25bc62a885a92df258448f801d131a24e4b23896e923f247c4a149db91be1d7a4e9cef5058e3f024e6c793309d26bea16840292c325844e94989b09250c24bcc6e5075e5eda4a1c07500f625e44a184c0930b1b94bd64943930a00744bc8a27128601d403c82e11311264e0da90909313007449c8961145650c446b916f2b56341c4c6498592f201d403d897f098d2606381923492ff1c0c3c9913c92fb0f24b1a4979803a276c4bac9610f2226124b5c281294d258603a8079078651a449382e0926715543cc980a806b0d0c36f830f142d007603a8079003a0b84499803492bb1ba43cc92ce92ab192c1e8867524ae47dc9114035806a274a49ec2e727cd007600e892728d2196caf249278cb21ba449e401d924e19d401a83a90786196c00e879b14120f444ae828123b225ac958895505ce20749f392750df21bdc47889ef143a490c81b8563135d257601a8988927b1e5c3b54933878651a2485c3af106d010eb4788ec806b249c1e88933123e242c01a868712861b944b080432c45242e4998b49121524ce49380350c9a25e4491c3ad106f0f5c4bf47438ae6131a021c3a900ea01e4170946880831be44be4035939a010402187430dda4adc3a180452606196c4c98655127a00d449189810cea0f4437193070df64ac44ae40359326195485683bd008a4c0c01a8c7704fa20dc499493d875a25e23a1c9930caa1d0c4938d392792196c4ba83a9006a0a2c1d8893c92eb34e449389930caa121c46b8d3712e934e637289428e870f2c32d83d10e86248a3b3c6790ecd261632d801c92ff0a0441b497d8ac21dda4bad129215a488c3aa86752eca490c37c897505020eb49364975930a25f481b89750cb6158c00e879b12fd34de32d87429a6b0f5c9bc4d278472067a687c3b1260d341e1db9468995723b444697e298ef0104021946906520b4462ac3692351303e3cb989297831bec1d69644969f199c34548518cb22142566c6e325ad299e0cf8235049128560248d86941f47dcb3849ff8e0a17f439b49f58dc64b124f3c3cf2635271e333864d29dd25c623b854925e5259602492d492b71ad492749598b364a2a4a7c64d0ebd22260da914890b72564175895a90af1c349e840df811a033ca2a80de90a31e5cb0f482f8e2a1bb417596ba901b1934913424d81c20932280d1c5257a085415b432784d65592126c4610952130201fc70f2279005e000801b0db21b6c2d086c5002e00fc6cb81b7034a06f46bb810b1b3e0d346ac80d3049a36746d682a11b32463c406424d807e034c6b38d9c81f738ac0698d6c807f000400b803f036e03ec0d58db3038a37841268d5d01220c9c000805d1062137c7fb8de2864f005c01f81b7000207146f081ab1b6603ec1268d5d012201746ee8d811bc509362d082a10036106c0db8d672eda1b6c0d5863f03860e946e9862d0d8a07143b885a32b2e0d342128e81023230cc5e083af1a4d03ee00b803f000206dc0e18dcd01a635741a68425023218fc31682b50d9a1b6c2d085a32a9246fcaa2836512e23a045f8403f802e00fc000805d00c2006c07d81a5036235e407881110fae21541268dcd01a6357402784251b4a37746f193ef0816139ca49424d8002374c6bc80170036106c36d85a10d8a0a846e48331064d03ee07d80170002006c20d86d90db6042c1a6824d1aba034c6e6846d0542359cbb680cd002e00fc42b80011af216844e38117250625c2126c6d90db6042c07d801700ba18f40b681bf037a4b8c29f824d01a6164c236852109be140415092a31b1a394c62a8dfa8a0336e46bf80f727f909360b6834d1aae164c236852109be563a07dc6db002e03ec28081bd0d8a1684150918f0036359c1268e891b1637e4728880d8b5a55d22e9d2a304064d62126c0170b420a8400d95471062359c1268d7b2ab6253c6c8424d8036106c2d0824d1cfe39346fb943d2ae90936078824c8a03000402e8ddf1af203c408887d72a8e20c43f1940b1bb90c9e1838b9f1ace5db207dc00101f637346ef8d7901a603c46ae84251bba0936272824c81f7005c31e86d90db606fc0d292e30a7e042c1a680fb0a0235ac27283268a03137c0698e291062139471340fb80c2140419380d32a8e03ea193c3271ad1140636c80610d9a10bc28080fb01a6355c078824d1ad50d3601f85a70b4a39aa126c0612a2d03ee7148d7f1c5603c4acf8cbd0a8e32ca00bc0010c7e18b400b80d7049a551c418834d1c4e37346ce8e2909ca50ec00d80fb1c550d361a6824d019a359c895843984ee34821a6cd67049a368a196c3bd070509361a6801701ae033c236832d049a358c212816d0ba5093600b80cf019a0d34196880d084a359c6b8846d00aa20c42d185a5089235bc6ac882f251235941268d61067610e426f816d00ba1b3436c86db0da61b146ed8d5b2556023c9fa81bb0a4a35b221cc01b0b42010c21c8964905f137c0b6805d019a006c31a85a104ee4a0c8d5820b0086355ca898d5f275616b417f89ff13ea0e0c2ae911d04bd20360b6846d0ba71b3436c85050a4110e62d68d5e865b005c06b80cf000235746e684250002359cacb8e811bca37740278d9708da033400d841b0d9a) (ReplayFast.packedGroup 6 0x1934b7a875e92ef1d24c0f49418e324d7a484c6e526b5218e23b92f284574f0c431822a91e715249ca44918caa1242431c8631391233e381873a90c726443a286550a9211dc248886310be2194433888b11be231c99788cf0cca2eaca18875f04fa0ea44e194ad1281233e32a849110c6222c99789db0762272c4e1960d1281203607384c0900b09cc1c145bd875a0f2c8f788e922861ea43ae86b11ced08ae9e189c9045626e447985510b7a276437b866d100a1e6c4e5864d101a1b944a092ab12ee2b1c1e59754901b193433686f711e62034c3b83c512ee49bc48448058aa223cc01b80391dca3dbc0e19253219e0eb44bb45bd93921e4c4bf91771342595c4da844f13d908ae9ea89b90a8627244ce8977119e4d0440289c30dca23cc4ec894124ae1e4cc088031045616f2402d34113863b144a0935b103e2374a4e88050caa2662762c037007600e41de91c304625aac7628f450c1a182c01280b502360222467c3cb244623a48a187a911a205ccb64817f244623a46b19341128226d44e189a12d6e233a4cec8f3250526664ce93d113314f561d483ad137223cc9298976a7a31c0c3ca53c9a3fe1d829e3c3c9297d39663288e591c99276e32a854913b612429e1c93313a14eae3cc92fca74f0f3ca6753a586f25c9a9bcc3cf2445481e1e797ca919f233c9039200a6bf46dcb424e3b87b238ea248c037007a11dc2a48490a6b700ec01c83af2f2d4d3e3308d58a68319443ad8e599cb24cba4edc86513b54cbe01d803d0dc616ca992c0f702f14c7e19d92d2931b05840ef898ca627562418388090fba378a6d2c24f04a2021c0188448803b00746d24e25803a3892627c01d189d37c600e8df0832700740c94e65803a3992977c01d2a9d390600e8e40831700740c54e47803a391a514c01d14514b8e00e971ca5af0074b8752d5803a586a8f4c01d23d129ee00e8a7aa59f0074c0248c3803a230a95bc01d26490e7600e839ca5630074c2345bb803a16ea955c01d2da122ce00e88b2a53b00749af528d803a5a5217bc01d05ed4a2e00e9658a5130074bc65283803a5b5a93bc01d2e2d49c600e96c2a4df0074a80525d803a5972907c01d241d495e00e965ea4a70074b1f524d803a53fa91ac01d253948a600e964c8bab00742ea520d803a52d2905c01d28e1481600e9282a4070074ade51fd803a53ea8bec01d22f9089600e8224832b00740ca51f5803a528a8f1c01d2419467e00e93a6a33300749f05193803a4d6a8c7c01d278545c600e926ea2db007493850ad803a4aaa823c01d23c53fde00e920a923b007448e4983803a260a4c3c01d130d1b5600e86d491b7007446d4fc1803a494a782c01d24513a6600e920291a700744694e89803a467a740c01d233100ce00e8032811300740444e7d803a196ca514e6b834651bc0ed81a7271e0faa71dc2391c75395e33d83ea814b02942424e4d8dc645b2725c74f2ee938fe00e86d705f60be4145935e9c77478490397ca9c5b093c99b826f0e7d389e30e8623092e1d62711c4d909a6113a70fc497312d386633f824a9b8f00746e34e17829a048270ac087045e458a02cc03900b1384e32a985c9c231c1cc16497985ce25e23e4c0d50f9132961768ca49c1f0ebcbd94e09807662123d1c5730f45381e2ae92769bfb1d249264d9d8c96367269cd4651a7137e623793409bef1b949a74dbf8ee636fa6fac0dd2a7937ce31c964290730f4c41c4de98dda464a6f1c14928fd376e07995949a77038469d4dcd88a6388a50bc2ed142d01ee231807a9b9309549ea49cd8e0627326e0c3df2d0136e626a97a69b6f199cc2643778dda0dda6dac6ed265d36ce376931e9b5b1bb4a524dab8dda52f2195c6ed06551b0e36186c50d8e1b041914d9f82ce05a439f4d9d8cca495a6ccc7452dd53656372961c9b231d24b744d898cae585a379c3bd2d3d16f637985bc8ef30f343bc4d87879e59926bec79b2c6d35ee31e962a9ae7147ca47481584b620523d5c6fb0f5535c632794209adf00742388279130d35ae1a792e69ad3052407884e71a86557a6b2cff307ee42726b1c7a922860b9ca4e861d071535869f292c29abf1be4bdc4d5b8dd247d26acc6e90ee1355e4dd854713ad23ee1e888fa9aa7024406887d70fb21f343f787f9279605ec2ad81fc9aa31c9c38d948294df29e4537854b14f9353e06e918a86df17fc1b74d4d892a36fc548855b1581352600e95ea9a8f139caf64d4581a2547a6a1c7d3109602ec00784349a83097415f93d48847102c22984229a7f00dc06787a69a7712a4062441188d21c842138411064534e60b484690a421c84235832309aa109a452c7090e7917362e688a5093934de00e86cf0e6e504413d93129a0f15ac5554c778e361c9c0844c5588da392a515c0d52be5289e16182c1208d28767868f05057e3c7a50bc6ed24092826504900107ea3f92504c401305527be0b092ef305d26361a5889d0dda60ba4bac1e52d390cc601d93a485e31bb4178833092df053c0914961907a49d444288e30a5a250e30d875e923f007448f4939803a03b448fd17d25061ce242dc6570c0a503a30cc2c72912003405f444b803a01446f4407b89e60d64017844a80f3058c27983590dc212a40a2810103e101de315863b057501d62648618803b00744ba807500f20b8448f8942808b)))) (q (q (ReplayFast.packedGroup 6 0x117e02a845f011154fe07b9554aa7b05841a781429ddb011c776553b81a6035c750412581e20492a9bc2c301bd46ee0a891bb0229547622d92dc9ef705540a48f7a9e6b052c0ac8f349db30134a8e4ed79dae15dc76c553381c252d2a98c10102854f0e38782eb06c1456632f86eb22b12e9e5d393c2aa2b058c29052dd809200e43d387e325ba1482a3fd47f0fa154060db82b8a0bb02440bd499d933a2d0a1aec35d0d9540e67f18fd707f63fba819c6ed06321b7a4c6c1df131a1d4c3a783e6a05b40cc816826504ae40e2816d033205a096c82e503384b2099c1319032a07740ec12b905e90a70d2cbd1442390a6108aa7fc16323d12d4e1608b529ad3126c6b454fb85860cf45a954f784123a029d1d3a3015553ae16380dea983037c8b454bf8e960a04335966f2de152f61fe833ea96b119c26345bb8dd616ea958c791256116be38285aea95b1b948c054a78b3252960b580eb1a91528e2d0865f0c8d0c563768314a6934d2491654938c8a18ecc0752c98e9211dc34688bf24224b24897548f8df215843bd4c4f809e313aa3fc2670072054ca1c5477807255aa232c05508ca39b2a39c0e708ce12faa38c159195151a6070804f02de35223e5c85d0f95519e07686a508de1302a2ac1012cd950f6078954ca87713940789516a85b05b42904d5f85ce0eac3728d5e880f0f241d58406a81309bc10c53fd8c5a1da29fbcb350ace2cf25fec6fb0dee1be45fe4ab7988a15646264ab5956a2adc565539187ae4e429f2c05304de02229cbd3971ee14f868b5985e8f8715cc3e14b1b8cd619a43328b1aa7ab12d42578088975318c4315804f00aa12b25d3cba90aba15845d34ba9975e159c5d453c3977e2ed42ac8baca72f1c1c27e8dbb0e6e11149724ab7af122ada9c8c3d515d92ad69c88ac10ab22ad29c8c5610aba2aaa6ddc7071b754e260f181ca9b775d3439b4c0d9b7630329c3c6fb067d06660cc85630ac22a329bbc58530191e8e64b87a29b7f00bc01882fc8f8736fc2ae8a8e8f471f0c3d18d0ca6b716b422d85f48eaf0eec4ae46af8c361abc3ab85268c2f185c243534191de1ebcbf042218dca0ebcc2940ad84424fdc05653318dda0de439c532f87ba573a1c7c28107ae0e3a97ec2e707560e2a96bc48125ad22b62c088ad0ebd4afe03e83828ba319c42e8521fa43e4712454c3cf0df60eb417486219b0e584c46b8ac68be7188445e44378b9617cc45488550ffe10dc00a823ea55702149984c7f983a316437192be87a7193cbfe40598caa5304457400987a625e2003cd0b24fa31fa002c27704e60aca001c009000e0014001805928114aa60679576a54f00dc06b9122a11f053c22a84e50a213d9e1e7899f112d3d161d294790db60bec94e4d63875e358a762c553264504ee269914902765e6a73bc0f702f53836029821124b9347e2d086eb0dbd34765a486f7154532b62ae8a370ef6490c44293909947197ca074c9b85d60caa5dcc03902a203643d34b5384ae326c3e880b9001600347064b3982d257d258ec0cf1d3e39a2583c3e503dd2bde138832a946f1574477877b0aba23bc51b9242955f1c142fc86eb0e7128de2ae88ef1372617c57b8a3719be19cc33a86f90df62aba57bc8ef11c215742a39388958b11842549472946f2bdc51b855d11de2b1257bcaf7160e28dc477855d272e2cea583ca370aba23bc4dc903716a62bde2ae88ef26ed28de4288b07146e2bda2d7c6e90bfa16bcb7192590e6e11b40b78938960f1574477986f24852bfe35e838c95ef150c2ae88ef30be238457b8b07247e1dec92186ab0c2a19d43ac8afe960f1574477939689d31c143b385fd085e1cdc28384e895ff2d5c58f903716752bde2ae88ef2486150c47788e10aba18547b393870ef528de51b8926955f2bdc58e89a1167128de1d4855d11de617c4dc883d279a1dec92186f9155e28dc6194aaf8ae6148c5574ac5af8a490a557c3bb0aad28de33a8aff160640dc58349b98cda5e124bec97d137228dc5578d1f0f1e5cf45624aaf92fa26e451b870f0f265cf43c2862b25fa2b424becaaf223a19ecb9e934b137228dc4be85650f26328a4bec3e10f2633dc5a38d1d169204f4326949f186625f45dc4aaf937228dc3878ac514821e54567864d0f2625fc9aa8a93078a0f742b28c33155e58d428b936f14b11aee1e486ba952f11dcc4f854929d529c63589896946f4c3433f911d0f262a7a35dc3ad0d7526e62ad89b9195a19fc986911d29ee3b1451b8a710f1e2a5c73b879115293b1633f911d0ab22684762983f15653b162ac867f223a268451d94f714ea4c3473b8791156132b64dc870f0ab632b489e87910d0653dc619934b14822b3c73b983f15a132b658d8a93223a2d24b9e867b186632b473b878f195d39de2a38991875a26424dcc9b90aba338a691c3c3124d2eae13496d2937326e45d54c9f837607b25d5c55d0ab6324a4dcc55d0ab226e24f6d5e1011a51524edc1271393455caf049c3a11e1d9483645ff848a17fc954481d851a02cc0c18e66880f101c953881c9373268465f49b588de131a4d0c7130d025b8c691844526f6091c137813b22e211fc256846f01c2327c044413ba6f6348c1378247088a1c4c34096e309f65f3c09d81631e0a313c256499d8ab6157459049998766593c14582ed26d2197c11896a29323) (q (ReplayFast.packedGroup 6 0x139c5a987c72a72102c7e74e77812239da88ac4571ad1442e991879ca13f0b5c20080df1e25421eb6491150a792bf61e883cb15f93f8e90c905b213e0fe47f1500fa3e247dc5a7500787d23baeb1e83ea84a34af412882ef065508ae775822b1df6403c8439006a1fb11fc3ef508788ae421a117c22f194540b6623854918a12b0ea4d868c8343585c8a781a09133038497445c38386559a18bd6672e7a58da0d0c68730b6068418b81c50e9e06843819617259618d418b81c3036e18e434381ab01ce14f456196912acd0c5eb0b92cb0c7618ac0d08317038e0ae218bc1a1062e585c81692ca862f2264b0b92cb0c6a06843a7870303a218ac986868721fa11c4394831726be0c942e184c0a1fb2264b0b92cb0c6a06843a7870303a218ac31d86872cea51249af96850a3a1bac01684c100fe08cc15b48998d0e2262879c0ed05c140b60d68f329db711c42904ebb8362559a0d0c1a101ce585c343914f1d6e14742604eb78d0e5742757d61d0bb13a8e0da95668f170f7cc27878b0da24e0a0d0d6172596453c0d0862b0c761a1cc2d82b883430ef40d04ea18c9a5bb25a9d53b1d4526ce5a984571fa122662c98ac28343585c0d0914f0d0e616a17ec585097908ae75d8ea11d5e57d475b41a18342585c95992cb0c7618ac44c41a185fa4accb0b9355136607541cb8703259618d43a7822b0e52042431c96590c5618ec15b930d08e21a1c13a861304521cd4c0495270dba5dcc0d0801f229e032c76d42fd93660754b0b92cb0c564d5495983970c760adc986822b08e21a1c13a8613045259648a787030c6a1d3c39481090e6a5cf40f3818705fa347c26e80251db751242b98983019a3c3caa893a308020b5c76d8b1d1e2908aeb0b92b3259618ec315822b113306d415c422bac2e4d549599659229e1a1cb68851d09820334070822b11313cde0a8814b1e6d2d4e7eb8fd11dea3ce46b48f7291334e8c16b8a388457585c9aa92b32cb24c348a7932b13665b44343851d09820384965863b0c56075415b807f0b060334115851f0ae61c0cb9e889912ce3c3cb99902d1dda2d4c14d90f321fa114c88550f388b6115c87949b3ac2e4acc965863b0c5626ca959d2b3039a1614b684899a59618ec315973d11320adab68d6172d87453ca2452b3ac2e453cae245c38b8620ca166d2b305995ade36f839b01455a8e18c827528355a7e9069194ad3b28546cb569382de1482b16c46d2a593f1e06880d51d493df6b1684dc96a73f6c77e96931efa2d4c7e3569580fe0e0ab49cfe51efa0cec7e356918e5a11ac191935f09ba0dfc0128982ad135a2484b568f8cca19ac52050ad8d8a1b6c36c90acaa770364a9d5689a06a172c844568181a62d4ab3fc739236e0c8a9bfc6e926fd58861b59620acf30ff4854476d8dd21db2ab3d15d2acd247e072891e862f05a4b579163261e00bc68f8317023959d6376831d0e7159be37483c126bd59b615281ccaccb0cf4969565f8e066022928d87d212d40c6928817a9eb30f0c2ab4f439e8610047ac4a278c06022250eca27143a40c483a40598a8e01629a1c59b0dc64c643a49342acbb11f42ab565b829a57d2b2cc1e52b69586e7a8961b1f09593606381ecac8b0fd47e55031858e40c2adec6db0db256f2b21c28911a558fe90691a6ac6f03e4bdd562b875a2dbab0ed5eb2945586e82c931f2061585e3c991750d0e56bab00cebd1d720fec75d55f586762d4aaf9cfd51fda0fec7f04eed80923bb2af5c469081d38660b195309593111c01891c4958745d46824583842238621c6cac30b06224c8a187a9071a1d7c53e4ac395922b0c53c86e326012c1658296f1117e450c3d4838d0ebe3142582cb4b168a2c1437192fe9dab100476a55e58d065242513ca2714393bce15f82c31de5578e0f683e2abb346fc1b255cb84e2506c8df93d8aaeb18b431f82b8a67f18c499f4f338c565e42787cf331e1d4cae231844c85330a649955219a4320fd42008ffca43341dc1fb8fd6a32f166c2ce8d288033572c00c81a097172e2c5c085471705270e31896e0912b2254346435586aa270a840c6e5312d3c0e026804b008e3c0a754c039007a00dc7544f75a32e506caba4f3b868a486436f4eed809a3bb2787cf751e62053479d4ed184a6093c8164ea7807200ec01b8ea686ab42047878ed0842f085c1aa82fcaba311b426355bd82163a62ac8c3e103e55636a6b934b2af53bae0248eea9eff01247bf4f3382a23ccaac4c0b5011155de16b80dea5db00f43dc87c50912571c00792eca10f023401b8cfc9e1f4fcc787507da0fa42042299086a0fb116c22b907caaeb169c36f4b678b962d9a7bfc04d00963dfa775c04b008e3baaab6c05304d602228d6c0dd02be46b275ad5e127963ad27bac15302a205247ba4ec99d920ff4765556b870e41eaaa8cefd1d860234aa8556980a60222ab3cfdb20de0ff482f555f8f3a557638195acaab709c413b83289d473a8c77a80cf1d714cc638493309e67055c0a58f329e9f013c06d80889d4703540688ea29e973d2cb3c8f4ea7473d547c48ed327460234788555786724b4a516c20704120222348c93712da088c516468f8d2218543475555a0be3f6c1fb907a9a8b3c447ed8f551a8a3ecaaa8cec31e864e8c7be554f8cce5f8c5fe984aa2bb0b448ae83ff07f63f927bdc1511ef5) (ReplayFast.packedGroup 6 0x32b4c4888e90a4e1ea44a14f59985a307c2ae90371866305c7abd1f324bd15fe2838c3719920f2c2ae8a370aae1ebc2bf4f538ac619cc7a98e97185a0f2c2de923f0d561adc9b688e89ea7158c61b8cc93122474c35a86bd27ce2cba7a8ccd5199633a42a383bd19d230e41d48ba50dca1d7446b916f2b562cc22bfc57f222e42343998401214939361e497f09bfb39343288dfd11bd3d2e1bf80889d2f484c3ae88d7248244a44244c5d8e0e14643a884d32efe061cbb981c92bd63a344e18e970492232428283152d761c7439297c8979704f4a4f4765876e1d925acc6e50af91d965ac87250f3a1d948854b59806a0f0c5ac888909792d662ab92a319ca2d64bf5911696b331745ac83c918ba0ef45e54f3591d232b25e5cbcb1b2a2d62444c8892299288e34384c69423288c5084f138c9a20da787c4d32ee53c3632691fb129d21fe326887e9e071c1c28d89389df719348fc894e806b1a1c01a846d28c53bb6028813903d2411a76bc6cd0db21b4c28281c7039210948564315827204f418a95c89c37386ca1e4e97877a46fa444c8890aad00d601a81b51d2d3aa63fb87f90fc6335ca0081229d2f00d434384bd22923d62426c84d0fc928ae66b8a2a86ab1c1c269850507c244cc46485830c6219142e083552d69399607b954c9c7f063c9444e1fa292155a6a6c2d712d52a666f88e949523353454887c3153137c60c592a29b731b6c71f4da58cce387a208d465082135ee0f08e6484a34cdc128498d86962632001c0d5000516be32c85ae9a7f19344664047808e34fa683c5691a0d34161d6966298ab078cc22412582920492606c1511e69095612a92b894bf164462a4583935a4b8a117c60d045d09a613485829413013c6f8494188f636e249cc46d127117361de9228871b19bc2e6422b8dda49c201ac5190d0e54b43438c0d0069028ea75907a806b0e340518733006a4a8c74a4035871a028c39687330e0e00d418e822b26bd00d61c680a30e6600d4115d2a31d2d00d6115838d006a146ca5480a30e6a1ccc28c894125463b948088f6f2122446406a815104ca3eac6d292dd0952115c88349418e5a146c7088347305d08ae343822b071a028c39980351b4a190654f84ed953a151c553438d9d52028e3438c0d0e0e028c1c68641006a06e49ac9744871b1a1c25e914d0e0e028c0dc838d254654bc343870701460e343ce874f0e4a25021c6c74d021e59ba125c6e92645085e9be982e83270f341e48a5e8147064c05180350a3652a434384bd229a28220c9d80b01471a1c28c952d006a146ca548687014612f48a683c301ff4a8ca9740a3806a146ca5481cd0d0e1c9438385190a0e0f0c3ce874f0212131c25e80e1229a57c43418397014635ec31986492bca13cc27686df05c607341cb83c50d0e1e743a7817307520ef4a518299042e4a8c682824b071900d601a8193063a5a1407f91c70e421a1c76b822b0952141276bc03503260c748e381b9035a07b201ac0351da31a1c767c0e12ba100d601a85191d831a1ca7e4ea98e66602a01ac68708da54b40c98733006a369677290912aee3caa01ac1cd0326061c3438035254535a65938d1b965e151c5924c0da29a12f201ac72d0e6a1c84399846d0e9a30343b4862b0c62131c25e807f095a13b401a8db083271a1cb1681929a0b41647a8901b060a586a320c641181b1b149fe46418e9a59ba0c9cc0d03261a1c23694fd2ba2038468281ec8c6f18dc32084ac9a0b0ef48e34941877a2502612c275043130360c98687039a03acae84b1782924b72582cd5713811a6e98795fb0a09064e0c3819330161a6a53dc6c12e951a6e34d81d90326079c612469b830e069c343819328922824383874d24b24bacb0f862b0c5a18c431984ad0d3611144194a09a5465d124d9c60d298d1d8e24d90888e3341ec7c4833920bd17b60f285d7941255521ccc5d71b490d568df82b6845703846824193832602740f38b170e1a56b4abf4193834e06b40c386870bda512439787190e4a26cc1cb83c5032611b434384c72a5a01b4115844109da0e641aa87628497092c58247638f1e1d3c0b983a90302060c00e80330dbe084c1718ca319060b5c582824b1d82037c77d424b8802427c76b422b88da1a1ca2489b303ca131c066952d0e5e4dec38c8f0f0326141436e824b2b221e3c768824f25463c4c200822a8497570c23686872a5a1c640f2879d0ec6092c1cb83e484970d94b92824a93675124af88b1686ab4c8c95141938d0e51240c981e508da137c1aa878f098e125407392a31faa3b3c7c28f0d1ea257848ab943c8bdb11b42f5c07f098d0d56343944903261e7439281e506aa015422084ed07331e743a683970306007453d83e486ab1cbc9bd87190a360ea428281b10d0e12544d98eed1e1e11b45a9930f1d524b4483e8d691ea60d542bb829b0bd617b468d4193892a11b4af881f31b621c9409e84f509de1cbc9bd84c700fe3b44127952d2cf65afc9518c0d0e9a0e640c986de981b2d4c7818f4b181a3bd475c8fd91f923f44a3f95e0981b00e40a88fe30aee303414d907908ae41c258bc6871ead26764ce85630aba2c5a7a9d05b1f0e424c7a9907f04ce54727abc72522153c4e7c58f131eae429c8519115214935a67868f511f0a4234842907d1ad126ce7ec8f391ee603c47eb8fd11366))) (q (ReplayFast.packedGroup 6 0x30ba640c3811e95300e36386cf0e6d2f8e514873694df029495b8a6f16ae2f8c052875111860a2461e818703a2073c29e86391806471cba14c7f87fe57ca628c26126b531260c3853c97c729bc62483e917c5312653783e92d4e31243538fd498930fcc3539074988b0a240194be3a0220fcc8754a6f94de2ef65f18bbc98875bbc38497012bb130fea0688a4983330641f883ef1f9130667ef83fb1f9929be0528c1914de0eb45534c3d8ea2492a60cc751118600b40c396c90a7a07440e78639016a300c08e8085097d300e32d9315044e027c9b5965303e12dee5bd8c02814b4a8c052879d20221e7460c4c3ba73e4b7a60cd0cf07fe4244500d43328c5029650092a3014a432c32d828b156a1e8c8ed8db92eb9029632d8a0105164a8c3a98c3b0f46403488b83f307fe0ff4874908d214a1a5c393871b2346306480380a5082e5ada60cc7a3201a0ffc84682df05ba0ff4852828b23b606146508c19039d30ee50092a30cb61d4c1458f45030a2ad488b900d07fe1a9c8464c199d3a46aa601d0130af6444a5b8c8af110a28da500cb711402312c6218c5f2546306c23b92f30cea2c22500ca0116e22fee6648cbd19d20f2c51b8885115e31ca5f1c5750aee3faa5decfef0af6431a5bdc5750aee402a5b8ca0125462d5c55bd2a3177a0ec45f0879d156e30ec6268b730ac21be4b068c490dc619449ae83f307de0f3c7f0837917a52ade9518bbd17c21e741d88b71188a2adc5bd960d18fd2dc61d88be316e2583461f931911ae44a465683d116052f8e1d8913b0dc62dbcb068c3097c340448878579222d2ef695183ad16af43147f68579219528366af8b9a9403001c9518a0119f6342c69285672195282e0688e9f27952806617800714024a8c867879d19aa22a45058ceb18061be4b8085bd0bfa3422505c8a9219e432c2b38bfb0d425c02500ca0b141a30f46298c5116ea311c50086f909964c42506c007141a33ec5de8d250df224f45a54a0d941a2efc372875d11ae45bcbaf4a0d8796432c5d38d9527ed282e2bf8cd3141615246408cb51abe2e0a505ca0b175d001e9518a0d185e0eb467d8d0b1a4a132c37c83cb0ef623a4908800696170f948754a0d94020eb48dc4a0b99d6357c6864a019aea314a4d6c0e13019112634a84489103196c91548438e224bea3b2c26504ba095c80b457fa05a3062224c69d0c8d1096884911b0b96414a18ac67d095903fe00d845b08a639fa01ac035021e0c52074c7351c8500d621289c1006a0c542bf818b01d2112439986a7295603fa074c3150afe062c21280350036146428d84df003a112439787332546370c7488e3d08b6099c074801b007a005c6d480490ec903a695180e91fb238ac20095c51bc115fe18a863d1e1e155a212c3150c7a3c3c1db8035062a10942bf87911eae097a212c03528de10923b2c14d01ee210a2bfc3150aae11245828e94889315fc18a4425862a097c28c86d90e0e137c5f1801d0eca1ccc2ab844901d214149518e8f1b8638f42ae8da9084a0534bfd8d6c81d318d407481392e3e3a62224c6d90b4616942248505027a4a8c74785630aba1d0461088a917c11d9638383150db22f8c2bfc6c51e060c5401a86350c5a146c35487351616390a01ac3b7062a00d431e8f0e806b00d46688519062a55042d085a3006a26b42bf921d16ae0a7c2d0879d1a5633622bfc3150c6a1b6438380350afe49243998be328ae1d94951952f037a06e46bd4765803a07247768ed68aff097c3ce97eb1d350c561e1857f28de0edc28c851b062a1d942bf83a9053e34bc498885b141625ec50688811401275693a89d49fb327046974247848e00ca5acc3f721d5250e883949720a11d961db894316b20f0c3b289ad806a2a923b2c31512860a7c153874f0e0e00d41d483bd1fb21c94397940f16ae134c4d696bb1e1e5dfc0c3818f251260ec31c81c1013e07b427985dd0eca406e61a8fe3965a3364b238bf296af2d5c6724fd987525cf4986973116ae1d924a1c3c312853f4609e83e49eaf0ea47e849eb9c9a291a4a1c57f062a146c28c83a913d63d5c697897b160a26ec4a189d69f9f40dc61949eb93d634ba7abc57f062a146c28c89df1a5f0b7416f80889793151c4a1457f862a1464a3143158afe0c545acc79129950c5618a803519a10c561db83c30afe00d418a946f15490c562bf803528de339418a8b57a8de30d459683c9198e151c6ca8355877a2e8218ac4d30afe1d3c38385192efe061c78781c92ef262844e187250e5e0d5418a96ba911302dc0fb97288ecb316c5ab8bc9182634bc1b588388aff1d947ab92c71eae15fc2838fcf153e1c1c2698db311122aa45538a8b14a22a042b18b589f9f15fc54f8f57111215fc5548a73154e2a2c1e58563247e23a46b183bd14a13e1e1e583d114653d5e2bf87651f9e2aa41dd8a9d153e0ea42ae8aa71f0e2a2c81b8aa31eae2a027e7c57f07523f3c1e18a9f1fa32a743208a7312862a9a684c66d1a113f3e2bf8aa88d5f1d7c357875c9f171b945ce4f878a8e3a5a7c2c6fb274d3d661e7922d24462d1a59fc3cf245a488c59f4c5d8c0a259a1cbc1f3072e07b22bfc3b707861d9462e857e9ea3307c4548bde8aff3d441d4857f185e334c9b98f53906e2c9a2bfc3a925463d4c2bf8f59128631a45928655106d250ec4483cb0aba) (q (ReplayFast.packedGroup 6 0x549436c85730d9a18fc36d85a10c5a168c36287371426359c13d92e5089612cc08587a1069a530c50c8e7903d6072415a41eb9ef6496c9ac81eb1cea35fc1a48a209cf339e400d53f7aa925b7273ac0171bfe21e2722d549238e18fc3168e452b2e0ad2722cdff002e544473a4e299c8a36326f5c12d1b7935fe00d8deb1c525a5c6bf4e759b3621e26ffce751bfd21e600d803d0536448c43c8ddea7d74d8c1de95449b7b36f412f53a784be0edc6dec3e525d636f2730c3e91cc236f2801d587200539867c3825e9b7b006c7308d852ab236f2699c2751a654e8e13a832a9aab006c01e954b08b2005c891887990f235529c1c5970e6e529c39d4dff9bbe053c6cb4d9b809601246cd4c119c5e099412e8c11025a37fa6f5c25d04ae37aa94ec22705264a72764cec92c01307622e960a95fb2bf458883c918394db6c388b30a0771bb436882eb2909098e131903a84673ccc159933f23d608ca00fc029003e009c146929ca6bb1b242ec95bea68309bcbf34e7988a6116473c52c78e0e13f436084ff00aa36ec69b4f019e024b1a8c7c25b1db143f606994fa8183030487e4197a682076c0cb828f073e1b448c7534189fa01549a04e818f663a0439f535baf425f22849cfab20a242a484890931e554d06a579340842b0854b92534189fe1b0436e91929e030afc7804f31a07a41841608f16981b303479842b1853a0ac4323518f89fa01548c746c18d821b1c27f4f7b803636346e195591d093d0695f84c09e633dec7a0814f1e614a5e1509296a6330994b8c53118a3614640445297b0f60862513c3cf0df64a5ca6946018c02289a780c2c31e01431e08790c6a5d70f2cb3452e388c2131296ec3df2bb5431e14586611e664cfc3234f93a18e13947c952c7aa163c2a95fc07f257d4ae623094fca567557cae651fda3fa5bea8a2c3e521d90e7623e94d50cfa451418a86d9073a191a94dd3412401225644a85808b5f1e5c33c85ae93ab0f5c4ea97f0a3fb066c8fe4f9189c2139c7c84315809e015418a52719686345411c8c088987132c261526f87a20f3c57842478e265c4ca028443048d49360cd91e3249949666158c1f16022f444659882a4975bcc476522bb0465bc28e7c28107ae4faa83fce0b25352bfe3768afe9b3f4e7c8be443f8d0210fc30096028c071c14301907e95ff320439d496182c25212314d275092618a2468d8890796258446891cf15fd08163cd85ff0bfa48d446d837d026208146cf817089d31bb427452298dee16f285ec83b1c99232e11c88ca9b33366441d4f8fa18242f42718f8ea23717e488d9308a43b45bc1e4970b2f3d48662f3915897ff08c45ff51fb8dc630c28fcc8c12d193e8627184e11f412bfe57f96b8a3ef0dacc4651db9a9a333a8dcc6812d15429e1eb90a6a3371b4439d5157964e31acaef8c8ca28b066ca81926ea27f43247ca84e321a50e36219838c8c4b0ba43129386a23744fc8ac4bb78dca1b8c5db51158436623c46e510b87724ed2871c3cb2a6a490a870c88511c2253a862c1f1113a07b2628c15118a142b61e48978a073359485c4f1b9e3640e20cac6d90d9a0652853d759228a0e3a851c7a321a5427e3228218832b1b6c0ca971aa137361c1b59444a127034cb2d50858c6a20c4256507f848a501283ec7a3219541d63688738a0e31e8c88b505b8d8e1b3c39c4f1b9e36426c200906a9e8330347bd8f4084c709641319034a0a73f1c0678efc886f096c21b4a33929e2a920c9c19314660f1c5185041a55652a2816ce9d25565a542635017810a01f4262500b8d4e52d2803cc170a9630da52dca5b075a0ec45254fd5ad4e41d41f98fd48c0f182430380889fdf119c2074fbd811e02447524faf9f5e15e47de4fed9d1204aa7eec0eb23153f667ab89d69f9317f470246598cb21dba7e0c70919f53d5e2a58994814b02945534f4b9a7600acb084f1b87fe0ff482d4f03a0d63c6c16090408e5735643ce471f8e561c7c36f412f81e604bcb654c1998323f9cb228fdc9ddb1c6c39381612bb93b5ec52906f07e641ea76ac0e123353b2676483ff1da903f6b6080fd2a093a7e353879c9d37434c1ff90949d1f033c73bce7729e64f2a70bc75108fa590c44043398672385a55bcab72a5939fe90791a69ca703c4a5b4e5188de54b2215d1630856021cad34e3d805a04726e9d10f1f5613948834d6d896212dc8d54ceba2b208ca4dacceb1369349623e84bc9a1b1c8c38b86de995732acc2f4d0b85ea1c2468f4d098dca2e9267dc6ed29753096612947c99d733ac2bc85751ff533ae87085771ff12feeb398ce897c32ff43bd4b9f8dc61b945cf4ab788ce118420c4771865652c436e92d70a7d02962a58a80800f02949778ceb156e0294362862d0ee2001c9518e52956f029497780a50d8a18b43b88ceb17c22adc5fd8c3699d7062c0524be19ca2394c2bd8dd2977b3a54745857b1bcd130e33384c30a5d2dee0cd8fc0814b4d3c0524b57977a2d5a4dacffd21c615ec8744199906626d2052c199014a2dec0c396c909792dee54f81990f3a2b2a52dca7d0756296a565cb7b17c1066605292b7033129be114885a833302940cc88c3051230f40c381d1039e02d4a6b81ed2c6e05748e38a292e0106666758a6f014a49741448c3d07d229e456583cb033242d2675ca6f19d629bc6694ceb875a) (ReplayFast.packedGroup 6 0x1dac13b873502de1b34b6e80e523d2530c07f846d1c6e24e422592af1bce005c0cc946313821a1c7ec80e8833315cc112410f8216025c00087330e6a4f7431686db204e18b4362876b0036106c2d08e5b1b2638046958b77060e2f0a085c097021600043999214821700044e28de68003025c0008a5f012e042c0b480010d9a1b146b389392cea5eaa085c0010216297c04b410b8216025c01a810f122e18b4b0f8a98821f168c2d28097006a5fbc000810f053e1b3436285730a3a066407f873901da38dc13b844b255e005c112969d1af1089600b801b007a0a6c0a8814b1aed06666b3800081d3006c01e8dfb1b1a31447484001833203a404b8001021600d448b82250f2e37c2112c097006a00048ba95af0333025c01a80010216245c316961f1be203a6085809701d21ccca9740e982163a52000c0970d9a1b14000859101d21ce40e18a2081d3025c2c880e88003025c2c881990d9a1b1439c8a1926c615cc04b803503321b3436287390a3a18b431a86a92596097c31e80e7101a4214027834d076e247407783e525d6375c6c280012b1506660748096806b145c01a410b812e1b3436281990b0a00d40858d6701da1ce4353945e8217025c2c28035044a1cbc085945d0036106c36686d90da6168436283bd1ee908960cc8e42821718b40e4810a8333025c2c2846d028300d4b49410b8c7e0ada04bc10b012e368c2d185a1026f2b4c0cc410fab2e39c204bc0972a92043c0d68944821f04dc0a081d1026e496c04b954902ce042c18e91c7023a551c077883129860894398810f1cf237fc00b8e851bf63a446d48e7b06621fa4a054225826e025c8e39547106239e46ff80170c5a496c0858bbd2c3e4a8c7428de1193a32a20a0c097028218fc0e180e72a9218b421c82b4828304dc316809703863564073925b02ce042c36686c50e6e284c5de827b1a921194225918d13c62c1464e4137812e071c0e293f6821f043c95140978036400c43c813718221cc404b8ddf1af237846f28459044a05046a58a091a7a372c6ae956304b6033c97642258036377c22c95471b2e20c4a1d8ddc812f304409b88792006042c11281d5026e18b4085900310f230441128d5900021cc400d803d08361b3436c86d30b42168c2d386c50282551c41894c31cf235541398f75025a0a8417f950f1c5e025c3da87d91afd355660880e70872042c43c81371822400c9198225821e1cc40d88a190002089250cc01b08361b3436c86d30b421b14139831b1ee9089639882251432362a112c01b007a168c2d382ff07020de4a878225255e551c6cd88311cf21ed43ec8d551aff35fc7ec8df09aff3a146c694871b5135564e0818b1aaa4a8c7424c1190f2304409b8bbd10f2042c04b81d498231b3436287371ace06c49f54137826e30446bf801b1bbe11646bc887903661a9c0da96dd066654ac09683811bba0894a1d8d969aff379c608cc11143204de43c81b5026d304636686c50e6e359c43c81b5138b369c718487990f2073c087887924b6042cb3689c5254637824e2cd7f10f22ef4398925b0216073415592a30002006c20d85a11d0a36346e18e2b1d2211640798c1122ca2714c0a4da787fe396a6bfc10b10f23dec6bf86c5264535fe92d92a2943303b421c4879821e042c36d86cd0db21b14b8d8556812f006c4e0818b0c5a06c404b8d5901de4a8c7148e84826f18fc31681b30571042e36d810b026e368c6fc808304ea21e4b5981ad065521e609b8da31bf209d46b3810b0c7e18b443c8141056d21e609b8da31bf209bc1298573002e551c6cd88311cf221e209bc10b026e06b4aa4894583565b7209bca190f3635fc09b4879a00621e209bc137128a07541de8d8b8c7e18b4a9282b6928b28643989003021615cc00d803d08361b3436c86d30b42168c2d386c50282005caa38831298603fc2898dbd04e63dd409682ff2a1e54443da89450fb2362c6f18da69b7b042c0d892329433166409bc10b0d9a1b140d9858b036a1cdc6b39574821718fc316810b026e368c6fc8d6704ea4984919413794321e6c09b8d7f81da513a09bc10b026e2886aa49362826f2864398810b2a9215cc0e18dd11c4a551c41880ff026e391408c8e989433042c0b386cd0b42168c3628737142609ec97284b3097648d43d0844b026d07ae18e97aa826f013c8c6851303da243a085c6c50d9a042c39d858b039a073c2b987931b4637e403f807108de2b4c260813710621b342d383b70166466473041378ae61b14366810b0e76368c6b386d90c7a15042c58f7b0f3211bc5698df900fe13040e681cf0f2609d40388635095a0d3472083b726b204dc6de410b8ae618d431f810b06f207ac0e692e10b164b2c6de41eb821607ac1de81ce83d718fc97085730c6a1b6c0e4858b259637ac8ca410ba0061b6400d8573007a1b3436d85a10c5a168c2d386c52a4a07ac0e685550b161cdc5098d6704f64b9425984bb0f42500c22594c3002e042c2898a19009e4efca878d7f2dee3a2a50cd047218a243a0f5c57301ce07ac3c9858b039e286402a8461123a4e9a50cc1eb0f36162c0e785730f261b6436d8a190042009c0858161144255fc9ea837b274d288631a863d095a07ac2c581cf0f261e6c07385730982021c1db90c51cc1286631e8635069a12b407384c100e602cc74c41eb81ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x30b2418c5510a8606146658beb2ce223a43d4964f106114266d1850919ce31c432a8c3516c30eb441b8b2c8a13368c2a18d970a8600fc2848da318822d826c9c151053531063338971188219346d3813d09fa57ec6c983ad0b7a20dc37b8b13088a2caa6c9c42f0cce25c46d3864d1b262c0422283d11866489c45b921923f5369e615899116452d866d1854316c1368e2848d9f969200fa284c58b0a11361637585f90cbe4c12284c5430a1236146738bf3115230d26c2c509007e150c673818517e631c4596986f12e2358465d86e524ee2e824f3cbd91152305a284c54313ce0f945b092eb20024bac1f290e702b2310433385731b2e36144b884b50a12514443b907b0ff603640fe4d9bac6e469a5b0cc3913222cc24f3c03f0a8606146cd8c4113ce2c4c5ef8c611ac21b94b278b8e93cf193425a9451095e279c5ec8da31619279e6cf89e715da2d843728e1293cf19344f386e515be368e92596709b3f0ed464095669b3731d45988e130dca1b8c5d2899919b9364e61c8c41183d36166db864d1926307c5ef8b132722626498d828111da1ab44bb4ab397ee2cc40048ba4919f30b42f9c991164900fe6c2803f0aaa2a9a01fc5f30f2600fa419c3b51b6900fe2f98aa50a86364c9ab803f249218ec315930d2e7e1d3cbf6834b119e1cfc3d986eb10662aca01fc03f1b35365e60b89911619364e6c98d969b3729cc5458a9b075a4384c124d9792fe19345458a9b147248bcc124d938e1a4a7c98698011b1f45ec23091cd237a5d226c6d2591865362e35585bd185936162a88a9c8be72aa45408555154e150c32a8aa530de28e41e896f10be6384a6bfc6e514a135ee3839171142535e626594ce9aef4ab47694d678c9e194c66c4d5d8ad212cc54547bf8b3a19c43df4a8f9f1e3e447c9438d8dfa0e32451cd07151d0c3e38386ed0e760c3c54c417186ca05c49f2401f8b3a0a0445140018002007a349c0010d253556000929c9aa3000481d42b180020ac24b0c00112c1352e0008e168e3f000438f435780020d5a69ec0011dd934de00090329a5700047e04d0d80023432224c001089130f60008c3c910300044404cfb800233ea64ec0012a0903f600080fc842f000410b4c7780025772628c0012cfd30fe00094848b6f00042db429980020a624c6c00113193046000935e93df00044f74bc9800231da5e1c0011aa12ef600097c696ef0004a064ad38002392a417c001105d2ace00093f895330004b5d4a5f800260ba064c001019128860008e109433000491c409f8002027a509c0011b650266000809894230004ad8410980020422190c00106410d0e000834286470004191446b800211aa27cc00109f12826000948293db00046d549d580024df24e2c00129191c76000871c930b00049db4945800246da48bc0012345191e00086468dbf000436f48d18c9a5f8a43cc70715fd20c64c28b9a8f771b4486b47a1805600c424088d28db74bac9118af48db322a4c3346d38cb60a2c09646cd9566159c55f46c585d60d92354c6e50dc62e1224bc667092e253a31fc001187d030623e80c111a518f6364919a8c6b2ff48f744c38ace130a316c675239d169e33a89d48b4b0eb446845a38dba38fa09bc345026d0e763a9839c8b431a946cf45138152414a232c0ed201510e606789ec886f0eb48a0434d875a2f2207dc66b01f503a628c80e88667196c6dc43158b2652aa12fc54923e6493c35584770d6a5d84293422584da3cea0ccc64f259106563609396831718c4c3f413784d64bda096c7531e89043e3638d368217029454f40ff88aa50ea07dc3c923a103a63608dba812f115c21b401d98da3254637401b81da11b490240018c7a006c0368073003a00042c984c7062a12fa00ec01b231a01540288513136d006e00e80fb14be000404b862d0c7e540400e80fb0e5e025c07480010b261b6c8d3863f0c5a006c15a40fb812e03a4000801d02da03ac23680890c5a1b3431f86c512721ce413a82b481d3000400e816d01d611b404480970c5a18fc085401d8b42168c07f801d026e368a00ec10f000203ac21c80ff00023f7400e816b01d63524074818b012e18b46ac85a30b4e48ccaa48273025a074c96a950f2546391c2288e2f2ac63a146e18d8d01f605543dd410f80021b343628737294a1cea07fc0e900021b34362938281d3000404b86db01fe000407580970c7e18b40b580e908da0224085c6d504e60ad2074c0010b1a150c04b81f70c6a1b147ee92ef035206ec0df80e91af61e84a019457032a39e412f87a31d0e39547318d8f1b8a0e1c0799517185e4a6c60f401b8036106c36686d90da616843628f752aea02cc6f681b7034a3a64ade813928b903fe0dd81bf234e0cca04bc001012e05b401a85932bf1025e00086cd0d8a025c39e912b02d628642cb94a9037a00740dc80e9097a1a9c9b140e98d9a18f431f85a71cce3a648cc8e392109025e00080eb0d9a1b1423794a50e762b4c2cb84c68003025c0008a5f02150006000810b0d9a1b146b387388003042c04b86cd0d8a1ccc0b7873504ee0004aa480ed1c6e24e48f4801b083616842d18d2b1421005e2c28e1f26ed0006000810b0db6005c8ca82a103aa042c00b82ff012e1ccc13b80ed08da112c2c2969309be364cbfa8dae802f043c08593dd000218b436280970e66) (q (ReplayFast.packedGroup 6 0x1ab62d885e70cfe470c5ce45b1953e19fc5ce82eb06f216c41f0934b2e7623643c78cd31b5e1ab466045b18b6219fc1de8b9c8b63335433f8b9d06f21e1c66885b105ae2c9a445d4290cc2505a2d8c67f173a0bac195821b0f0e33441e59373169e403c46086ab111616c496c8ccc8f0f364466a87910f0e2a7a3cbd331271e4dbc30794948f0f1e5c1d68d9119aa19ec9b989c10f0e36bc5f68cc12562453c6668c8d164e166c23c86771b5136463cb9373075a3d4a3cbc67f173a303c669467f8cfe1e5c8ad8cd28f2f4dcca4e88d705ce0eac6c8467fa6e619fc66a879719a6242c59347978f2e19fc66a83cb07562a7c9b98cd10cce368c97e94c523b249d45f688f1244647c466786f9196a5fa466084791342323233fca9f0cfe0b9c9b98cd3075e527446b8d91a2de3934593467f87560b9c3a593730e061e3c89e8b27191a31ac7268677050211d441d96bd111e333c2cd85af0cfe333466887871b651aee3838a988d5b32349b98b27075a0a0435d86ad0d62364485e4db3964e2fb42e091da9b5f4dcc4e0818728de2c9c66883c91322615cb1a8543199a2e7429e870b0a75092e2a1824a9b570eb4c4b4da98e9647726d3c64f1199368e1408b269b3f07c47e881ec9b2f134c96b91329ab73c241fe8f0a848f5c4c02a8246918b19844628d9f1b46365c1dd8d5b0a862a043338c6725e611cc48b924530861be48f888eb104e18ec6508c610d022c345ec8b7f1a4e31ba462cd9f18d218ce46285530c66356a6d1cd9f0776369a6cfcc171b46367c1e08da7924e31c26d1cc171b3e365c63386f923e223b48e58da30bce50a4bbd91c30a8631a463698430bd2318463791b9046a03ec5864da398ce365c60b8d9f28525dec2a186f923e223b44468667161a5a3430d92f318d1367e5bf8c6707561be449e8b0c9b2f1dcc1e783d115fa0eec51a924515d136361b583b10dca4a14201861529be21126c5c66b05ae35761d886e51d4129c68a187a914e23932022c045230534663c993549a2f1e3c9cc4d078f1e5f5a63cc18730c52366175936f2662236476d4c45844e35ea3dfc7bf110a22ba620c547075a4b0429348bb85de22ea5efcd2f0cb60a2c1db964b057209d4ac44ab395662b5a5c7c28d1889274e77989d29637053c9ff4b138ace294a559cab10ace2af2546c1710b0a00fa4f3c6e319b127369188bab26d5239e9878d1e919f0fac2eb48a3a1da21e643c906482e316140b84879914641946838567151905c6a37879b001212ec25c891d0e7e28a43cd873f0d4a18f425c84bb09661c242a88879194e559c0e38171026204d483248798f361cfc352863d097212ec25987090aa221e46539567038e05c40988135114521e665385670ad2559c0e38171026204d45464869876258aa418c65b122d002601f946f0aaa002467480090aaa2a9c004855517ea154401f854310621bb4664879b096627fc6488f85279e32f494784bb11ce28a2418c0090aaa2fd42a8803f0a862e8c1e786fb199212cc6488f852f9a13249e788eb197a209c383976906811eee1e783d115d9124e1d88b8087db305c90b8c1e801300fc2a184b307da20c40048c3918ea324c1d6966b0caa124c5988ab31bfa583466e4009906200fc1f684b30a864bac4f386550f76485c00448318aa2332c2a1855107da31023ddc79b0dda27fc25984bb097221e441885691ea1002660f8b1317be00245c743ed807e0fb40c2879b096649ec32d83b72ca64cb4368863d21ae5e949ef889d2e851426bc381ee87db15442a1850907da310466543ed8a1200fc3cd83ed1bde2aa46ae90ec8a13142401f462f885a1c1cba48d8f02c21cfc3d9862f0d2514263cd83eb2eba1eec2844831a3e62f82284c65b05160edcbae93b50c7a56fc0d982ba86670cccbae403f807e142402287932e7901162a88555008a33242a18551008a27344678cc6808b01142aa8830859f2fd461b83c7059d20c667289cd0f264c349aa83c5059f1d246398bf5165e30dc67084770c9e0b5c90d4045808a1e4c4bf89cd261a4d541e28c710e9219545f98c35165a323c66f82e9075a0a0411c86ff059e3932022c543139a20c43c9897f261a4d5458d985b2fda0f1408f8e2d0c9a0114563899111be23745768b2b111a209c17486ff26c2345a022cbd11602011461948318f2625fc9868b1b0c9a36346d383ad158e3bec46b82d72482609458945098aa215542848cc90a1215546728d1918f220c428485510aaa411401f854310d122ee113832a90d3199c6398b2f1b1630dc23b864f07960a0431688bb027a44c41d584d509fa33845d196ab085e111466d8c910b3615a44344d198a1215546744d17a9b21cfa63cc555106214242a8904519d2199c7058c7317ea2cbc61b84770c9e59c4316828111da0eac8988f49174633845ff8cda906314242a88555007e20c468c8c791a2e2d246034d179a2e59c4476888d0c9e5bc45a048318a121554672803f169220c26c5cc7310c632f2418c5430aaa00fc2848ce90cce06146398bf508ee4bcc65e8b2f2ce223ac41388ed111a193caef968d1922179c9bd8ce124ee349c5d145098a1220c42a88cc6906314242a88543119e367c4184bd3964a619465948318a1200fc2a885431062332c3338d8b2f5a235c8948bd3313226445784bd3ace22f4a620cbeb1152) (ReplayFast.packedGroup 6 0x3c4a1e87e30fee07f403094b68bf706bc0e28d771f65117e0d98fb28843070483740b183463d52009c5730b26163484a908b2122053c27180b121061164a9f8fb3296e004c2108489034a3b4a058d0950b26422c27180b116363d52058c0b10b26422c84a80eb0ae6059422f880d0346397c7d9953f08ba541c2fd9096901b42542c9908b09c6053c2c690911e22068c7d985252ff502c684a8593211615cc844845501623d540d190950b26422c2c69091023e13f42718fb30a4a3fbc29e8e3484f3068c7d940b189c6394a007cfdb212215cc84a8599001e20347888279210621047aa81ab1da61f2424480b10ff1210604e814b01e2562ca0e80d50fae3b4c3f181b11172139c76b908903ce34ea13cc80d1e22220484882791082386c7aa488189be139c844840d2c21210607087c91da606c4adb8ed684f32034788809d029642440b481ab189e3b4c129803701aa1f243fe941f2112139c76c8ea904f2425a406c14b212203442cf87f70ff21f3466b87c71da60234af095c7093636a484147c7a12203440d5836fac5e3d52007cfb301ee3f6c84890950a4a003c76987c9011e40c2007c57321223f6c7d9846d212a003c25985251082039c1b787c71a8e422402a89828f8f3f6c06894d71e210dbe7d9836f1fb5003e292880d092a003c6a38e77211212a4788400f81ee052c0688f11049a42242738d81001e1f1a1b7d0950ae612cc32d836f265642246a384e71102319c13c97b4908342540a5857309be39942f793f50fda3c4404588410ada1254abf4db38a4a023cc534a9f82ba03e42cc820308ce46cca6448f583ee16640c09091211615ec54f4181a11606040d58f551b663c4406888f49b67078c84a8bed9f1228862718b1a91eb422c8488185030206ac7aa81b120de15ec0fb91bb05fe0c1c80e8599055e1dbcba84181a122422c2bd815903ee3b4c06a81fd0fee1fe43e68cd7212a16640c08f11011a5784ae384950936420c25e90892a0e5e548e04877abfe3c420c0c7fb10ee078c7c4908f158a422203cc16f08da01e406680d501a2368c7448ed31e2209cc81a81ab0362078c0f3901d1eaa41bc7c4907b060e599203cc46d0302061484881f71c6636cc7c4897503c641ec84a8f110aee36e43fb87cd11ea40d4add82c7011a02f4769849b01ce4224225807904a60cd45f648f5aa7a0d3c47a8a209b7307f40a88ed7035a3d526d9c16f030204746d7d0911eaa58bc84a4da9abf642226d1c0d11b23313c7884a5b99f6471a4d9ce3302b2055c0a581512116417c7c48f550d874d3407c966706a60d1c36184ef0dbd22060688f110956535a2e1d56712ea3b5a207c467081e119c8b18e3301ce119c44082890b6e4074158906f092a5ed42d4979522fe1824702903504aa200c3e685c324aa3d3c0288f111f124c4c7aa81b703563f6c7d980d12795170e7198467056241bc32d89170b6e01bc2e1816502d64b541948a5a8b8738cc2db901d056241bc2e18f5526263e240b095668b8738cc15881672acd167e2bb977c84f309e413d905f04ea4074137903503ee26cc84184891da6167c40487dd0b8657047aa459f841a36442cf8f549b23070c83783012779341e18192d299ab3b9c76185791dc5334e17d81892659334614596fa999f1becbef4cc180e6508a317c6571d1a1bac3cd90d718ba5abc47e802511b505c628b87070f3605c494786c71ce61cfc31784b909762474459462f8a2e1c1c3cd8171251e1b1c739873f1982145c3cd81710e7e05ac67c84b9096612ec744863f04922474101862e998312e436a41718c2232d43078a2d02e23302666c655173e1d824dccce913723382660c79b0a2e12cc30786110bfa16642ea8ec6996b145c31f4c8d82d64b7a63bc035271531ae03081fc985f4a0429d4bed8f9a1ffc9a980b8973b0e1c9924b2781ee0cf409049bf8a86602c4df86408b9f19c411c85ce94133c1c19d8eee9383282495049bf8a8645da4dec517034122ce00485988f5b518c23784612e691dfe7018c768c7f014481443d9adde18fc97343bb883657ec24584732a6612b2166c3c9059a3932141c78f22b508de2d88c2f046e3354b958a9e846f16c461789c1046e33044598282846f08dc141ccd30f5a3e2c2d88c2f153e2e741dd8b270cea4dcc145967717da0ec437d94ee846f16c46178a9f0f5a06145ce83bb164e19d49b989bd137e5d6c5f686fb07b21dfc47688eb11d2209c90893b318d6150c23b819f24fa14ac11b86b9099e13444bb8283304d1eb654f85b12ca230ba1ddcccd1982159c2b48cb5191a2a7c2d88c2f16922fb40c28b27245a23ac41387ad19a60eeca3c9767199e349cb278b9c8f5b2c9c54f85b1185e2d245f6922d11d21ea40c289c124ee4dcc3d64ccd953e2c9c33a85b1185e4dcc4e088b323fa49346698bed0f760ea41da86fb1f164c1a3d6cb9d1f1650ba3c3d32d226e44e2395c72b301516c62d88bed0cfe33543c38cd126e659c447691cb111a2c9c07d968d046a08e42f38ccf2372455a33fc67f173a341c66986ad875a16c43c38cd1164e36ccc2b8ccc8b631e1c668867f173a0bac54f85b10bce1ab41f083792e021eb40d046ad8b62179c33f8b9d0f0e33443a5937319aa199c998879d0d5a33342cd85e9199e2c9c140977b18d6330423b9125225e32d445f89a122ad))) (q (ReplayFast.packedGroup 6 0x3a2413d8273203a40d4106803b01463f6c83d82b11e22425406a9097001e01ec3fd81fd0af2422cc0695d1158a1254ae685e121125a2440a856116a901ee025880f0f7250e411d823d08ba422419a85c500f6422a158c0d5206a012c84b808d058e56ec3e8880f291208f419a833d0b8a5a247c4807b21160564bea40a380fe021c0418e89206a0ac40ec81a503b63c440518ed2856302c40088f8900fe021c0418e89206a3ecc2a681b9037a07047aa8ed321220524047909505621494788817b03c21fcc83d87e7164d15360088f8904e6407403f808701063a2481a906f0a9a4c4c7aa454d836e0012285c5652bc10e8e0e38f5486bf360484a40b180223e2407b80f101623eca1a9cf5508a211b423384612116420c84481550816126c27088aa822b1c1c39d912d0f6502fe7d990950a4a05ea008c15f001e00440ef94a880bf41bc0e090908023003c8d68f1100223d540af805120f6017c08a81d71f664254079809104020ac4837838702f21fcc3fa87db0fa6376c82f80bf092a126c84494a525c648f467c83a32cd502fe04893cb017e017416396cb206a0bfcaf3426382be52a202fc33520f600447aa800f022a075c09e8fb3212a573c0798091056241bc1c383ef04c605e482f805f0fe61fd41a7880f0fa640d430c82c7246e5d042af8b0285633ecc04880f3001e08040de81c11da64244067852502f61fcc3fa87db0fa657dc75a908b092a6032131c38707de05e482f87f5069e1f4cadd9034802300440ef811582be019e00794a8802341ec008905f03720fbc83740119c66068c7d980f9001e019c83d8011269a1b0c0dd81b9068e422c848906f07420e1c84a857514f1004607c806720f6068c7d99095002204f4b9f81bb2efe42442928079a4de5bf2008c1dd1e2203e4033907b2a7a40d416381b701be3b4a007c00f1f12004403c908b02aa3d5407c815b20be05647ed9561036e06e415940798022003c7c48e330b263f6c0ab815120be3d5407c80790022164c7ed815720be003c7c481511eaa03e442991c7063a3b5a03cc4f5002713bc19140118026003c7c485731c660454845816306a63f6c0088fb3212a031478880d12efa1fdc3fc87cd0fb2098c0f2907b056254c41af84950936422499595d70e26105467d80790bad0d7e05e95e101760b1c769800b206a06ac0d8834f1eaa41bcaca905e8563003c7c480111f66098c0f2907b06a63f6c08a908b212a15cc0628f112efa1fdc40087cd01a2137c6d89089093602f41e8857084c7003c7c48115211600447d9909500260d4c7ed857321220314788977d0fee20043e688550ffa034408081632726520426f90890936350caf08dcd0ada115c76990830a46425c0d893590b6a1dba062c1e31131004600983531fb6003c7c490910ae64254292801114163c4406281e920f6098c15881fd0fee1fbc400817d079615ba131c0c50ae60d4c7ed81152116004450582631e210ac67ed80d51da6003c7c481e91c66129425582b11dad03162b983531fb6004c0088a0b1e2203848488173210e602c9ac40118026424408a908b212a14940b983531fb6003c7c485731c66125400880c51e220244bbe849b0fee42243f7948101de05ea062c16301c24fbc06280272cfa4a848d981cd09de296a008c495022a422c00882638a2e003c7c481152116058c1318143004e55fa131c00f1f12045484580e103d211b4028891d06a6175a008c4950026424408a908b212a14940b983531fb6003c7c485731e2207c4048977d09361fdc84487ef0ffe13cc99586e102f6171419a835b0696004481a8263047d0d4e08a8593211504560078f89022a3d5440683530406599a1a9c013001e3e2408a8f55101a141c26f857306be142c22c835286bf004c0078f89034642447d990950a4a15cc43a884f0a9a06dc769848906a72a7c84141158a0e004c2cc81150026141c0078f8900a215cc84a94a7212e11741a984df2b42142c7d9887b10ea04044ba81d710261f649738d6b20f60cd481a825b02220044a4488991e210d4e84b845d01d6004c848800f1f1215cc1b98fb32bee03cc29295a10fae13843f7908908c20d4c0ee887686a70584a768145005e0d4c7f64115a0be0d7cafb8fb3101a045418181a720dd203600985070b310d7e28380130b32417c4068ed30ae61f8443e95d3212e1f74404800f1f12057c071846f06bd21de82e8f10901b15cc3f0887d2ba61f643fc87dd1012003c7c4880d00c20354067850b1fb63c4426f81dd1e9642542709088901b425c0078f890ae607f47ed846f02be03ac1afc5d527ca09d481a901d060a4ef2009c0130b1a3f6a183c2671db1004e2b9801313660c1c7d981b31da603540fe87f919ae21dc009830711323eca183c013136615ccaa98ed3016a02cc18380c31e210c1e00989b30ae6554c76981c51eaa02d407981c920de07dc0078f8900a20344048835f03fa0c0c18387f720be40743f7816104e605e4044838720f64f141a585150011004e0078f890ae6004c0f18fb3101a3d540a888810392554c7694881801e3e24009884183d23b5a406c00f1f12004c0f481c71dad004e0fb800f1f120144009880d038e16140f880090696559a406c01303ee15cc6a24013801e3e240da81e51dad003e009800f0b0a422c84a84e31fb6052c2b985fb1eaa) (q (ReplayFast.packedGroup 6 0xaac2a6415b82e602dc0f6414180be05cc05b81f0825f0584af440b188aa51c2032c05f00ca3f6a03dc1671009019604d8f5480bf4254023805f211605b46c8805f211600447c4804700ca139c844805508c64b52032c05f211611b402392d500ca00447c48fb301ee017c845800f00aa422424d80b10fd222e41ac8f5520be01ecb4940b18fa6212caf08dcd0ade3b4a03dc01100aa29ec0328fb3001e06ec848817f0a4a26944f98ba90ed2355a032c1db20f60764788805f211605b40088f89008e03ac23691e92ad20224844903509ce0b1c19e892d2392248202fc05f1f66068c0ff806480bf00447c484e301ee25bc3f28cd70fb21fc40588ed300be07849548f1080cb076c83d81d91e2200447c484e30a0e011c7aa80f101d60d4c04495690c7e40d4163892c808f011c008817c808f17140978f5500ca011c845815b00f63ecc0ed81e503ce3f6c7c490951e22138c2bc80d11c9e50f2097c04700f63ecc0978fdb035e0602097c07b04f1011e03d8fb300ca011c76981a503620da4ab34047808e04bc279814102fb3e2403d8fb300ca0da40ed81a3034e1c647aa8d0720dd0506023812f09e63e2403d8fb300ca0da47ed80d52ace06d40d68dae825f003ca2e40b1836e57dc7aa407b808e01941b4807f010e003c03d8fdb02ae02c47699095158a3f6c0078f11097e1254af08a0b0f9e15dcab39091038e3d5405fc0f3201102c6032807b1fb6055c007909501623e242f690910aee02fc24a8a0b1e2207a493d907b2b9a5d0205fc00f010e54a2058c07b02e6011c007811f158a07b203dc065002202c47c4807b1e22078483d83390fca1f643f8805f1da606f40db906f1bb63d5202fd07b00223e240588173011e02fc5ce805e80f7019404881411da642540088f8900f642440dd8f55084202440a68ddb06061f5cbfa812f0f9a142a03dc07f010e003c292807b1d1d05060088f89029a06fc0de81b7212241bc7aa8303025e149484a4047a112011c7d981411fb601940088f8901ee0d641d18ed3037e42443f287f1212a149415881e120f606f40be838720dd0e8e032908902823f6c0238fb300223e240a690950ae20e8c8484571811e36021d1c0471f66023c01b8065211205047ed80111f1203dc1ac87e90fca1fc40a6835f019e3c440f0907b173a10821afc04d04a601fc043800f1db2448c84b845508a6422c84197330c12131a1acc0111f12053409184e721290506043807100fe020c12980652112011c7d985711da60d641af8f1101aa00dc026800f098e42540a0909704ea181c80e83a308aa114c845973321050e8e06a803702ae07dc1b491232ace1f74ad483a2828301940fb804d06d2094c0418087001e115c11d908b2ace175c0e381e902810d7e06a803702ae003c25f835f092a522c84b435f801e28a426343598ae23b4c06a8037008e01940ab8fb32112094c041807f00e2021c007909106b23c4425f84c7092a4f2c9f987d1210650e484b8607298d0d662b88ed3008e3ecc047806502ae42241ac835f1f110d6603281f706d20d622f6c1f70bd915c62b881f700ca17b61b481c92acd15c62f6980b0ae117b60238087001e5b24a944571a122003c9514047a11201941b485711f1205342f680471d763b4a023c04700ca0da484485711f1205342f68fdb030e424403f8087001e03546d784c7035a249c95145ed9f1206940ec81db1da63c4438c90950936139c4ed40478ae242240d98ed30bda3f6c023845508a6115c8459083212e1834b9945ed9da642547c484e70bda079c788849b2bc21f443f3943d035e3d522f6c1f70b8b01941b485d68ae301941b480110bd915be0519082881f013401e845305350d660f485d685633c4404880651f1205341af40bf9f66023c05f404780ca00447c4814d06d2094c0ec81db1e221c6484a80cf008e126c7d8423d806a559a032c065010e003ca94905f00fe021c007823d098d08fe0d58fb2847b19f494340a3801e51cca9c867d081d0196032909480f7125425f4065a0be09ec84b806508b6115c8419089081a021c213406584a6417c13d909700fe021c0418e89206a012c139901d0076028c7ed8ed301aa08ec845807b00ca003c3da829b19ae15dc848854d1f6607940d781419f122c5c7aa40659fb601940a5815902a23e248458f5512ea0d2c0f480f9212a3eccb1b83591e22137c84496890a9a126c3e5843a80f7028c7ed8ed301aa09cc80e803b00fe021c0418e89206a0834025827b212e094c0078e3320f60ac4788807b02823e240f190951f6608ec845823f047a05447aa8d3924a215343e288071cde566a11fc45b08ae420c84484a9081a13ccaeb423d85623c4406a90350096003c3d387ff079a08fc56296888477056422e85790535050603f808701063a2413d8273203a40d40518fdb1da641ec06a909702960cf40a0908b2b4a1fa409384e321290506043800f02823b5a03dd07b01463f6c76980d504e6407401d807f010e020c7449035041a012c13d909704a6003c719807b1f12052c19e823b0ffe204c3d387eb08ba116cac9908b210634e47aa407b84a601fc04380831d1209ec139901d206a083401d80a31fb63b4c83d82b11e22078c7d9807b02b205448458f5501f215343e2880f047608f419a83592d111536abc8ed280f7094c03f80870106) (ReplayFast.packedGroup 6 0x1f744048053277a3c1a04ec09d00a63c1c0338f15063e3bfc17f80511dde052c02a8f25004a55cc79184531c1102760338f15063e3bfc17f80551e4a014c78380511dde3f1c0d58ef1277a200c3f180a31cc9019e02980511dde2824058812500ce0274774406782ca3a9401b80551e4a009403981c31dfa144c0338453084e3c8a033c0b100a601447838eef029a019c07b83fd1de206b478e41c39d4a0144777814d00aa3c940d181bb1de23cac2b88f2c82cb06dc0e182231df904960b28eff024a0aac1508f1d07f6003a092c2ff0046059477f80b100a601445048f0704b23bbc0a680551e4a016c7528037047a3ba409283030fd23c7414f800f01ae4a9c76c84531e5e16e4791423d85fe5eaa111c3fd1e39059605880511dde053418283011dd23c740dc81c3035a071c77e8ea51f8e3bc47958fbd2bda39949fa87e50a8a28aa05fd4071e4502c602a8f2500a23bbc051c4e71e5902769d6812480bf139402f409b84a6095c00780ed0d4a0b82033c2590676259202fc7351e4d011e01a917480231f8c092400fa12a003c7aa80672116017c7ed801117d9003e007805f1fb6011c0b294a880cf017c7ed816d008e019a02fc05f2116026c7d980a3035e3d5423680bf1da6035401b8047136607dc1118f11009e02740708d3b212a42240588f8901e2139caa687e906be02240b78ea28163026c7d980a303ee06d405895668447026c7d9805f2116011c0fb82231f1256d4058823c844702fc769808d00be422c04d8fb3014606bc7aa80d5008e26cc00780f10446137c13c8122844711b40fb96931d45028e84880a30aee4252051c2231eaa026c7d981ad2122011c00780a2844702fc023809b1f66017c84581f7021a07541118f89006a56d2111c0bf1da60354aea40bf808e55ec05f849500be422c007846d2a5102fe04d8fb3017e06ac7aa90911e22034402389b3212a167c2bb817d8fee1f3405d800b2b15056e11180bc817f026c22f40b180be422c0238e3302c61c84396877f14be13bc5bb409b808e026c06a80d11da655ec788409b80be422c04d81690162424402f908b008e003c2368521006a028a058c09b038a38cc023805f2116026c05b8f8901ee3b4c42680b0816f05a4b33934d01f2471c8d984ef19f502c602f908b013605a4007954d09be57e204dc05f2116011c4d98f55007203cc04d958b0fae1f743f790951aa63c4402780e108da4aec25490892af63b4c047817b0ab20d7cac7808902c63e22051c76d021501863ea93ca80bf011c02f84df212a138c7c496670af2141c0fb80611da602fc7d994551d4623d2030d0950af2011c4d9805f09be1384844806103fa1fe43ec84e31f12599c7aa85070146026c7d940a3836623d2030c04701a23d2c788405fa12a15e402389b300be422422a94710a22035406888731da63c4442a80a327de420c24a8dcc80bf141c84a8579001e011c556805f136607dc03280b11f1201847d981b50b8501860078047155a26cc03280b11f1213dc05b8f5501e6056c030959e82b7003c0238aad136601940588f8909ee02dca8f8f54817f3d5407980d52b1502de023800f1c664d340e381af2a1a26141ab906f1f6655ac53c40b18bf6056a032c7ed0fc621f43fb8c6b0a21017e84a8047001e424447a817f2bde3eca023c00f00ca3c445628047211602dc7c4909509c6017c7ed8579017e3b4c06a80b1211102fe0328f11017e011c84580b71f121394844800f158902fe0328f11017e1fa4425800f01462b1484190891b9a1254a6b40bf816e3e2402f8fdb1172399411f8f54808f017c0328f11008e313c0b4816f20be175c7aa80651e22003c0f38fb3212a2b1405b8f8900be3f6c84484e711725fd43f28303060a335c837817d203902de0328f11008e02dc7aa815d189e02fc845418189c251c205fd09500be3f6c2bc800f046d02de84a805f1fb6003c05b80bf211605062bc8236817f017c7ed804702c6368a05bc0b700ca3c4402f8fdb02a242540f4804703fa175c2bc8161189e422a05bc05f1fb6019478881e31f6602fc3fc406580ca3ecc02f8fdb01a202dc0f28f89212a05040da81ad06de42420a0c05f1fb601947d980b703ca3e240a080d1001e06040d781b31eaa3b4c046846d058e5a4c26f943d04f3514c3f2418180be3f6c0328fb3016e07947c490950f8e017c7ed80651f6602dc84a81e51f12052c848859f0ff2335c3fb87cd0282034476981d5011a5784ae381810936420c236908909e21a6a05bc0651f66017c7ed80b7035a3b5a05bcf5505621fdc3e680651f6602dc7c4909520f6061c0c2805f1fb6003c76b81b50362424476985771cd20f2413c86f10afd0ac602f8fdb02a201947d990950b3e264c76b40b780be02dc08f81f28303003c0d781ab167242447699083011a571a0adc8b91ea9050684a805f1fb6422c0ac85792efa1fe466b80651f66060406881b32bfe3b4a032c05f02b60504032805f1fb638cc07c82b102b2055c845905f06ba004c42942b18282425403280f91c66471c37682b1038a3b4c19c831310a613e43b184388673019415881c7058f017cab342b180ca471c02f8fdb212a05cc00790910de215dc5058495093642242308c2f2545019602f8fdb1eaa054407980651aa6425213cc05f008e41ec2eb82c702c240d41a7838282fb)))) (q (q (ReplayFast.packedGroup 6 0x14410197f2886b0de4362442380aa014c33c960e884311e435886bd0ab631021e9c55b23a50eee37f85d087471c0c3c7937087130744be081d486b3145c38886812dc64dec238922104de0e24be78163134217f4394872f06b2313c8a994910c6e250423f89c5013a1c741af803305f217921c4d37b08e2488413787110d025b8c1c48089006a03b462780e7140a570c15c438989de24d21c3d37b244209bc31f813527a90d8e23b87be865b1a1c1624305a8de0b16c1f8074842b5ffc3ae407580ea339403a8305186a4d2c10a85c100ea3f8a10ac07519ca01d4182934b186a0eb45f98cdf165a591c41a883919b220ec1b588a72f3a2e8203ac32d042a0c3c3419457078a25fc6c18703058a085419683ad0c9a4d2c3a78b2915da1ab4371875b05d2606c46f88dd11ae4c0445f8865103e45bc0b9926504fa188c3138b0d0a96122c24786890152179c2f485ad1cce2cac9ed83632e6a2b7c591844300ea0d7a1b1d4d926f50b1610a832d26961a0c16282d712fe17041b183ad0c9a2cac586854b129e237c432888d077648641e9436fac124c0a1b1c97f0d590c3e1d6864d061d0b1610a832d075a1934162830fadea121c358922b1c990b161968215075a1a0ca2b83c512fe1c0c326830f058a1bac9a5874f06de35a41b1827d0c463c342f38eaf0e790dbe375870312fe1a0c23e98353076068426c873d2c0a182ca484363875a35a44a788d722de0e2c93286b115ea1994750430f875a0da4201884522861ea49c08ac702e6150cb648d68858b4d2c2e0421586de1254162832d042a06842b9944b25660f143c083630dd62cbc1c3838905ae0a04335934b0b820c3a1c4c2d706a65bfc414430f9a2632141878d02870f0cb410a836f165e0b5c140866b2696125460082c5180e15640cc8bdc86df0cb44bf85b086c70cb44bf867f165e336c325859b065a12541628cc906ba31ca10ac97f04290d7e376920d0dbd0b3e83590670af23f2a121d7672442111421f82432ad204cc49a42158d064924af89835060a4d2c1af82cf2ece48849bd872f09fa07a450287ad1ca208521afd835060a4d2c22282cf859e33221aec477297d0d66222930886af0bbc1de9655044e0cac128873126f50d4e37f82d7113e173c8f3861d23f10cb6182832d186d0ce6b1988591b390cb6196857325660f14182833926962c0433582d706a635745ae4353b0622dba19cc32d06720c14341864d0ae62c0433582d7182e5f9470988bf23f621841dd930286730c14803432d92fe08da187c55903310c1634189808603161c00442c78c9e5b1a162c2c7058a370461b42c78ae637041808c1b184e316c584864f25660b1c16b96f1078a0da44d743018ae612f45978301060a0b5c33583c926960b1c5ee8369135e5f92182ccb12696304a180cce5165e20d441d888d05d219ac16b93c72fca0da463282c7858e370461b8187165e60ec8a488351076223467281a105ae52842f3868e858b2cbc2b984bd1b8208fc9a582c4858f32449a58bf4858b061cc1d84d917ea0a042b989d719ca31cc33582d72d565f9466d88bd0ef2205c67080fb087e08d4b2a952d01810ac602a87a1089d0a9629e853b0c721b3c3c24279871244ba11fc869047e0eac5d140018cb61d440008d4a84b311f40c388d284af506c686423f90d230da11ec6550ce61d142a58563258a237c46b886510da44a48b49015247e1ddc06f82c50d665e4a111c363131d07ae1b18bcc8387255c1d6893e83733fec0d28ee0835b195c62e4165830a1e2a0a6c5432fc1049641d88ed2799045e2ae888311da256c29340bf81c6082a058c34709fd02be01a830e8147220c4768848813b270427a9338813711dc261406782024ca202fc4f90a05004e07c81430d96004a012c0251e3a017c0338f1500de01c404d83350659026e0128f1d00a23bbc0dc81171dd1017e0128f1d00ce3c5477e809b00be07ac774409b9f8e0364152800e80bf0144777814b00be0cd408b405f8072019c78a80551e4a014c78380511dde01bc038838305fe378cbfa87dd09ca463c79387351e5d009604e83ad00be026c77e8025034a593c4bd409d81363bf4012805f037e1bc44eb4025804a5eac752809b1dfa00940dd8f2b19823c8c24481a31de23ef40338f1500a63c1c17f831f015e3bfa02fd7ab004b0ea40338f1500aa3c940298f0700a23bbc03780231dd24c4c77f805f004a23dc2dc917f1e5e172c40285e312a60ec450f4025804a01cc2148ee900a23bbc0298f0726263bfc0338f1506220ea49b4405f81363bf404e82ff00bd02760288eef00a63c1c9898eff013a23da02fc0551e4a3c8c22980511dde05246f187d70fc2215443e805f1e4e1394287405f80aa3c94205845300a23bbc0338f1500a63c1cae28495086a56e402f8f2e813b3c8c0288eef029203c402a8f250b52108c088409b80a63c1c04e80a31d4a5eac7748cc10162096c04d8f2e816301547928f2308a60144a368eee8147028c77f82a107fe003a051c0a31dd20274bd540a380a63c1c02893131ddd02760298f0700a23bbc04e8ee901463f1c06c800f05424c4c77f40a385fe0144777809d1dd2378c3ee87d90072052c02a8f2500a63c1c02d918f1e5e028c77f80b10f6a014c04d8f0681630154792802508a602fa051c2ff00a23bbc04e8ee91bc6) (q (ReplayFast.packedGroup 6 0x15c600c92b68adf0064958452f80324a3217bc01905ed14a600c928a8a4f0064944451380324a0a288c01924ed08ae00c822a8a17006492e44f18032483a271c01924ad138600c9252898f006491a44c580321732261c0192415130600c9204890f006490142bd80320af222fc01922f9113e00c8ca4887f00648fa44378032478a21ac01924a9108e00c919e873b00648cc43938032464a1c7c01922e10c2e00c916c859700647fb424b803224720e1c019130506e600c8986834f006436a40ad8032236a044c0191e0901ce00c88d280df00648d54033803200ca02ac019011101461e483c715d5013e82d8538804b199c56140218c96616200cc019136e32d4012401980a2006402781c3098200842b580250b26165c02a805100db444c7d691088043009400c8073004a0064010858d0495008601284b3003201bc01080ad034e047403680250b2e1442056c025015a006412582030b26165c0dc424b809e01440e1c1ed121906e69ac84f0815b009400c85512d9201ce483804f00a2080c0f6406d8786073a029d16b0eed00960368073098e348c01280ad0372014c50f824b03861302125c0ad1235070e37b8957126e5d9447491432b56262c3848422837306e405684c112da0f3c0128957143e488c475882709c2067a056c02509820e3c0dc80ad070a251c0e186e504420b9c1658968815b00944a384c1004a0e3c1c9843503721b9405689690982257c49083d1230106e6036805500e61d9c0dc824a815b0ec437284c10df60f3cb118d8d086e02b4a6988970cc619cc2ae824b135227e450d8c3317520e72056c36b05ca0ec437288eb11d2207c41387a927b60c2c1a092b50eb602b221bc3cf1b1a0dac17286fb07621b943369223192a289c475881f104e4f6c18592b5015b097410680ac886b01544a689630dca0ec41e79623140e1d9c50189311eb24a546934393846e0e3c260805507261b941d88901079e588c48c8767122a52b44824393804a23fa1c7c709071e0e4c4bd842387b6113a1c9c38f003258c4481438f80a6009400c84c1071e251c1c98a031abe0d344f491d713f10e4e2608025128e0b9c372838503860b2a1c7c025070a070c26088ff0dca0b9c48a82cb8dee5ee2029c06d00aa014c039960f0ece06e634084c4804b10d4012806d00e612fc33e8d82804b0094260897b05961bec174892905024f9c1d681b8859725b449089230caa257a125c05500a64d420dcd2eb00aa014c4c5893712da0ba437d922d27ce23b447591cb104e01c49a884e080e319d416583fb270d009600c964e80473a6c80940198496009400c802303222c12011c97b003200940b984c100da01cc1e5807104960e3c9d0927511e2488c0dc84c70ee60154011842309c61a444218d051abe27921c7c94d12ae151c47f8187129506e650f8a030a8e06e2125c24b004906e64fc8187122901c603880250032117a038c019004a150ca148b05030e246a00cc0250a8600643cc8070834f01b4039850b284d01c6038806d00e616640d3876f0cb2142a038c5910a21006600c8cb5136d00660128173098200640c88071096606e44fe8a250136266a0dcc513137501c600c81850322137c0b984c10ee621e44d184c1240223a4908807129f22442038c47908ea265a00cc019087e243200cc4c10df205cc037806d00e201cc00c82032cf60f144dd856709961dec47492110a5e11dc4cd843712e5056e3998f1a804b01bc036805500a200940fb81a30352056c0dc81db062a082c27e859709e2243a0dcc055009e01440dc8f5f21d23e5c86c8f1f011a033c078814909ce126c9e980ba82b7130447d81850ee60f442614025921a06144bd967b030e05cc01281b502b615544938d8282b713041c783c513fa0eb449790a70d561adc97f4025acf60f14260802524ea23c40ad8487071e27cc4fe9223086e0e4c4fc448782b649d4471883d110a130424384b30a4e27f44cb8655158d149eb0a857e890f056c93a88e30982015402885272bfa121a293c9fd13f60eb44a74487afa615ba0adc15b0f3214420add27511e213040ad89f3244627e41c9985f222e149c4fd439380a6158c2b089a5244227820add27511e220f444280532fa658540ad855d13c6269c91092231405056e93a88f1107a22142944025acf60f14260806d00a6013c028807102b600941c783933016121c8278fa91e5240340a596811a424232243c4c10ad215744d38ba92742509c4a6439389821bec174933b07260ea4313931d0ad215744d38ba91ab10e3e2d289d682b7130402993a1129650a41de89fd075a3414454838f207e27dc2438231204100962b985710982013c02880252022445c7d580d10ad2052c0fe87f70f9a056c7d8457f8b4a26c22b8c4c100aa01442c884fd0ae215bc9d09429129115c637c88b48adf16944f8452780aa014c35085e08a0706acbc544c18a06277ca37806d00e625fc26041c38386149c1d5898a8a9b410c19d909c8a4f0ec40e142a58aa20a92289c549132910d638484348a2301b403988512c3e142e5d484c089c7015402984e28a07277c036807328de131a278c05500a2374a271c5f70bc1138649b8a1f047225b2022c3e10089130e49d83cb124910d602980510869121eacd93fb1b91117e7ab8236889f0bcc4724443839e0aac0e6443f809e) (ReplayFast.packedGroup 6 0xa04345963b01f631b42fc8c6f06a6488c5ec88e9274a450c97e8b7e888f2c341d984471b162dfa2d7c557222d111e54083a318ea1dbcb288c1687470ecc2d781a1088e31cc1d183690f1e345c60b83b3161a58a4beb8b7e888f2a041d98755088d01160228d188b5f0ecc34385af046e2a0468c87930a2e01122d7c3b328961e3c1d98a81088f2c34639830f2e56305a1e0c1870e150ee695a882322c10ece1d9946f18e10ece2238c6f161a19c463a86f707a20ee4639876f23de305c475882707662dfc69385af17b10ece2238b0d18ea0ee41e08c730ede305c63882ed07661e6cbae933106ee183c36543c198de19c437b83d118e647bc47487a90ede305c11b83c10ef21e2c5bf4571876a15c23c5c76f182e0bb44cc8c6d306e5e042f9477998e60ec4372875d076e1de21e0c6710dee0f4463991ef11d6209c3b78c170a86155c9dc819118da4cb44cc82f316fe349c5ec43b998e22c3463a844718de1bdc49383b907822dfa1dcc927075224f41dc8c168ef315c49514447888e31c23b8c6ed05da0c2c6504447888e51bc63a44478ee2305c22385af96922a02223c771182e16bc11b81710ece19e441884b3082612e422345af8b5e31cc3b38771182e2f641e786fb2bf63a3463686510dc6333c2f98a192db231845bf86731a1d1dc62d787ca8edf1f3c638876f0f1631b2260c4bb09825ed232ec667079622fc45e87a92252488c8f7985f2ce231bc35586f917b2319c24c89331b5631ca24cc2371342158c63040fb8cc24eac11b83cb18e21ba499185431d8a17cc65688ed111a15741e1801d01f62dfc8e18c6d2c765a3458640fb803a0eac868401d8796179c07d8c6f0dee007463885e923e231b4474914323861dc200ec0fb0ede00746918c72803b0f2c1d6801c81f703ec636849918e216bc3df449981f631b432584990ef231ca24cc0fb18da192c2f38499161918b63e388c4893312645ec924b3131126637484990cba2dfa24cc2d70cce0eac1739629127a18b416685a706d21be424c88a518ce0d64630465d8dd250a42a188c51d8a4dec2f98c612de6028a07dc7050bce1dbc3758c710faa31cc32e92d1260a57ec2f18b0d046a03ec40c91432b56470c5bf47d58ede31c43e7c64d0ef11f2e5868c73124619343288c6d0ede31c23e3d37b18c11efe639878b8ca21de64918b0c8edf1bac3b78c6f0e0a36223b7c3cb244623a43bc8c731ac61dba3bcc8e92286303c3b8cb7f2b562c323b7d60d16fd1da6bad8a808be717cc1d4876f0ef21dc466587690f1633223b8c7bf198e1dbc3b887c71736332461695db0ade0f1466186512c6a2c923dfc76f0ee21efc66447c7877a17ca3bcc7cb19961f1c663876f0ef233223e5c76f19921f1c663864d0f151f1e2f987c7199625fc6348c8b077a15bc661859b0ede33243b88c2d17362c9414095ab0cee36623e3c76f199217cc3b88c2d02e232cc1de8a0c8edf0f0c2f9c5f30ede4d3c664476f8ede332c3c5865518d11dbea37876e8f171dc43c58c2c8edf331c3268771185a0eb43b78cc70ef32c94335864d0ee230b41e482d70ef258d440c88bf173603ec34582350bce470cb5a8cc32c8233123b7c76f19951efe616830f16491de61d68a708e5f09a43c645f38be6332c397877912ba33223bcc5430ee230b435e88a90b1e16245f5936f0ef22e6a397c72f0be6332c3b88c2d124e33241d687690f151cbe2f98ccb046e1dc461683cb198e31a43278b252de222f489498990e5e488c5e98beb0ac633144d08c8a8be7150c3d685f319911eb63c7937e8be71dc4616946f0be6331a3d0c2ed0f5a1e84bae47718f5a1dc454e47ad876e491454e47a1ae5e2a723c5c92316491dc6145875317d65cac650818524f6334c1db8ccb17364cb41e28b2518d251e437d86c90da219d43c08cc9264619842aa82370ee223b4475886d111a209c6938cc50846322c2b195df29b6331c21792fa8f031b9432a8d0e8ef30ec454e8b49185a357c6598171198e3c4c5924387888a0d641c384fc8edf20dc592476999921944661876f11ae44a454e916f19921de495187688ef32e6c3b88c2d1a6a2c923b8c3b7164a49149168bea8ed31dbc46b916f225233244cc8c2d1b0e2fac3b4986c8edf3324951939518d11da611b85610ac632cc64589a1164a331433a9228824f052c727812686b311141ac476382c61782397c67530d11c6617383ab0b4d1c4614583b91dd6442a1afc9452e45006600c835e8603006418040018032000212cc01904b11c2e00c8d968de3006445946d580322e3a369c0191af51b2e00c8bde807f006401f400980320022362c01918890cce00c83328d7b006454646b780321b4a359c0190f41030600c80c08d5b006473f401b8032006a352c01915fd1a4600c94a48d1f00646aa460180321802344c019262119fe00c924c8b4300642d042058032081232cc01916f5195e00c97a88c7f00646b6463780322f8a30cc0191901001e00c80068c1b00643b84609803234ba2d1c0190b45181e00c963e8bf7006448f45f780325a7a2f6c019145916ee00c85ba8bcb00649ea412d803204b2087c019021d178600c8dc68ba3006473e45cf803235ba2e6c0191271171600c8d488b87006473645b9803228a22d8c01925ad169600c92d48b3f0064385458780324b3a2bfc0191185))) (q (ReplayFast.packedGroup 6 0xe3c06482c701f65f9445f921108550b1e03c8661284e090c0d7964f0a865dec04988c5091a0bc2064c66100f20b1ca13407f8e9a198403c824302320224a1381af038a01fc1e18033087e207406487de89cb139436a842289cb1a04c2a448d8cce17cc23b92f3022e30acbee8b2285e3231433385f310c632da121c0fb00f20f0c1218329046220cc0498661284e15549c785432ef60bc424682370be62fbc618847707aa1de2246c09305e201e41e18661284e15542a1977b046e166c333864f0be611dc08b8865111a25dcc0b97e504fa4ea2178c0930c9e01e41e18243065208c441982832ef617cc61c8cdd08ee166ca5f8b3084870f0c04980790cc20efca13855505065dec3a682f10462089cadf824301f6139464e838f0a1e0b4411b80b30c9e150c2f98aa9103a060c64981cb0cd2156c246450f8056009c059843e89cb024c333866100f2509c2aa83bf2ef60f0c3a68c9d09920e3c26a84d7016610fc16882372fca22fc90897d10be513760c686c4891b07dc44a424380f25dec1418661284e1554121848d046e17cc2ac8cbe891b01e4bbd8661284e155412182370aba17ca215c5f3115e32fa121c42b092a198403c83bf284e155439982f1046256fc03f86ed05fe0f0c3a68731271e1c6c1c08c9d187e1234a5984dd046e090c7b591111f4e41346f187dd109656e488044dd8856198403c83bf0e620bc403f83c3271e1c6c11895bf0e9a327437694270aaa0e0424694b323724a9461f873321ea43ec7cf90f12096090c27285cb19ed123603c822708c210542a7812a848701e417882312b7e19841df874d193a0e041e1938f0dda1c6c61f82830486594cbae966b1ec1090e03c80fb2ef617cc0aa84c90506198403c94270a865dec37682ff01260f0c3a6864f08ee49f48908883248202a443288910916160422c81f701aa090ca0984dd10ea594cbae966b082a143c7cc84e521b510ae3308079284e1554a24809285e301e433094270aaa024c3438a0100f20f0c8ca82f10cc21b74a13855501261a1c15982b528562adc36a407f80fe01e433094270aaa024c34394588827356c77a4199834e072a03cc3c30f5a0f0c3308d590a56024c343855528b6066429581b322160f14049855519a602cc1e19479265a0bcc36886c90e22150c05a80a900f2199c9048413118a193c215822f1b0a1232215d41b2b7e09d4a2e96ee88270bcca3c80330dba1b44343841308562504a244413845e361434486e90d0a47ac20984fa891b18d447688652a9e5be424640438cce010c31a452b83320a2c0498687078619843a690c7057650cc9cf827101da015219fc52b08ee03ea03cc199067e5d7403c85f901261a1c2ce941b010e17aa2fcc0930d0e16740cc83c30cc22804b24459d83321554c4093b28aa70b5c598433f83325d6c3c380930d0e0f0c330874d0eae35640d98a01218d01e619f807901f50cfe37782c78aaa08da03cc09303321bbc2a183c300f211dc327874d058e605c24580a90836431c2d092d0858f219c46396f1166101e60cc80930c662ed41638c0905ca0dac6048c7b0c9e5d745a180790da25bc46c288c11a2a49c441386ff067d0b1e0cc86332eb62b020ccc3c30f5a06642fc83c3058e1554c518ccb0d8e606455442c7833217e404986870c5a154c63d8c4d176a0b1c5a14243928a04240e5419981f617e40cc83c30f5a30e20ccc5f901260f0c330937f0f321eb411b8b310c9e148c163866b05ae0a041ae81990b3a156c5d38bc7172e090c52e45f981260f0c33085f926fe1e646ac85430eaa17cc1e5878b01f608dc3bcc64f0cce4bcc2ae87788f170f2c1e1866126fe1e6404986670c4e186c23b8479118a1e2c3be922318c62a141218c7c8f170f2c47688e9111a450c97e96f115b91de651b93e122a232ac442886702b2117428781fb0a56605c19788748edf15742b48c628eab17e42f983c30cc235642a1937f0f32024c07d823708ee193c08b888d2de22c02049c3c312ba024c11b472b871e1972251c4a30c8d1ae68d297468127348c049468b86ea08b464d465d8e2a33ea13fc185051604b2049c3c30f5a2a941e186610e9a1a2c2a1872b0cba03ec673827f146e32b444288eb11d25f44413914309924cf435c80930c3a359c3838d1f0eaa30d497e8ba117fe0bac8e18cdf17e6179c9a48b2c8eab339c5a49651165a36145f98ba11a4e337a13fc3c5079649ec61a409388ee339c4e789cb0e925f4429584c90d6a133c26887550a0e024c64794e104fe337a049d7d109a2133c23b852b0e9219cc051888f10ca21b4049916901be40523aacce70eaa323c3b4c67300a51d563aa824319bd1d5667389cf139609fe92f866d11da223c596809381260a0413f98268cbb15cc32e85f28e5715cc32e97eb19cd1ba6344839c848748849bd89a104864af49a080b505751a2e2b9862c8cbb154c316c3c30cc21caa2fcc6e91d8912664a2811c87470f2c1e88b0081f7007460b83a318ea2c341e8844718e60ecc33380fb29a6617c8f7922317b21be46378c670eae126207dc44718e60e8c63a8b0d07660b5c34388ed111a03ec636963b12aa2d3c63785e72d3218b207dc8eb104e007460b899916fe2c342238c73074631d43b48bd91a4e31bc3828d84803b0e8c63a8b0d07a20ecc16b844718e6199c343801d0cba) (q (ReplayFast.packedGroup 6 0x246131806786e63edc00a90d303ba077c78e90b900ce3d7407990c902aa024408887d70fde108c05c8ede81a702443e887f32bc2156c0bd40b9819e3d74079809101721f443f9956f079205e205cd0c91eba055404ac7db0221019e0ef8373002a432486983172c6e0e4491b90b90aea080cba040158632005409c8314802b11b42ea80eb087e019c7db831909ea13cc26f815f21a604fc0ee81df1e3a42e421480151eba06ec867817f0a4a025485c90c3213a030c2e7956d2a12435482183370b96301200acf1d012203ac23690c3021a054c00782c301a602e400a87d108ae1f6c86a869104ea4274ad4902282a7430c13b85cf2ab655b40dc9509213a4354821806b066e2d9a00ac0391e3a0244129804d01760a4c3e880150f72054c84e827b04ee09b486a8f01102a410a22ac1bf1dbd10fe18c813d062910a6869849509361b84861442382f614940df90ce81b7599c06d934c881f103c837441d88c61cd43908961069e2ddc20a812a88271004007440f88be4352106d0231a6e471a06dc65d238d030e1fa800e812b09cc1064011812a036c00f80c3018e00440d281bf04065b2495190ce80230a5c00780db012a031c2558e5d094a16dc811825d283e430c86980c31fe603642098011217610742b9840f029621047ca441d9d9e06048644413801e3fcc06c90d309565ed40c090c928d245720c0c57908aa0602008c0db296a0044204c03f0b31004606d94b50ae60254063801f018601d414b846721a6507c8618585002205a402a822f22c500460078ff301b23d740e7815103c656dc0c281fd1f2a42e4b3587f709ce0cd400842979cba0a5a154ce5d01b203448378f1d052f0a5c15483c39422535a12acff3213a055c01c87b50fb21e9c3f181631f2a03c46f18f951fe642740ab836b024107660f081d921723edc19e8b2710223502106d02304da410c106804b04f6435404381a7001e00ec0d181b71f6e3b7c04793ed0f8a1f0440388a12c0e095417f90bb0b52471c7ca80f70f3e102421443bf834606ec867817f0eda4a8a1c8c1bb219d0dc6af08f1c86c717b4a7e435d8be61524670432f8d0e4aaa0dcc27103710c66236859328590c362c281ce8613039c02a42f188da5062164c5250be509ae13581b880cf075c033429389360182142c0f519b9014e2b1854b00a61aac2be41f986e207e4202422384ee22720f5c22303d509061d88a5c82ef0f1c1b5970681eb03d461c817716922aa20bbc0fb05262e945fb82e5003e33a42a4865308ee0ec41b5989511be2374432881f2a42122a0bac2030de103d65d2829301ea31d423b85ad0b5616a4107854905e25b1446f40f582ea0a04588832f248205d414282870c4e18745d282e70dce16a44ee89d9041e15241d782f111be2374741881f0b660c34184841d02a605dc07a80f30a5905de3d2957c82eb2e942d480fb02ea235c18c417582ea03ec329847713b2277426884cf174a0b9c14986e70b361d248b788b1041e15241d78e0f0ec20e4446e8177103e37dc186826702a604443eb87ff0f3e1ef42e48337059209020bacba505ce1b9c2cd8749065e05d435f432f974a16a446b8c750633083c178c549075e33320bacba505ce45bc0ba801f190e0ebc178838a82eb1bd4149859b0e9211dc32988b10b8e05d4107c01f19d105d632987490b3611dc4588663174a490417382930bce1b9c2d48549075e33342968e5911be23740ba81771d06207c2d9830d06122774671841d02a604442ef87d7046a083c3cf42f1870a2bf2163c32f0f690a4e1498ba5003e33a44c48b3085272e9437380fb0ca6007c674854907621d8446f8e832cc2086c07d854907621d8446b916f11be21941498ce685770edcb2542938cb62cc4ad58c3905160edc15d828381525b6a0fac3e90bad03760fa81ef01ba031a13ec4770ef1091e5898a548487157411b41c594fa5ac456a411789a6063c00c40c9896e1862049c6a5010a18da044c5470d5d01e61d88da48057268455a401f81f60f0c04980790cc20efca1385550506007c044802b0486071403f811903761d349b580c928921254211828d0526091c76a83791d9210e42a984128193007c049866100f2509c14183c3011200ac12181af2c9e5dec8cb864f0be630e41ae8b30811308c49b5402b8126199c3a3864f003e19841e18079284e090c0e2807f0aaa150cbbd874d0be608dc23b92f3022e223434682d11116143c13e8f490e5632da00fc079048604641e18661284e071400f843f0aaa024c3438a00803f01e433094270486155404986870786007c13e8a011115007e0648079011208c433083c3284e090c0e2807f035e593c14185552ef6024c343802b0e0e1c1400f40c9848601e4044831904621bb43a680c909aa1c1c36f40898cc20f0c03c94270486071403f8555077e024c343874d011200ae01584bc81131b443678c9d296101fe14496a0805701e43309427048606bcb278119038a0a0c2aa977b077e024c1e1874d0112139403f802b05e209f41b18465003e032616380c888cb5b344a0401f803e08da1b1c23126061194159401f81f630e4327874b06c6007c5fb43639a223404694836316a1007e2f9874b0c9e11dc6718b310cca17a400f42f180f21984a138243038a0a0cbbd809307861d3444582bb0c8e0b441188d370cc6) (ReplayFast.packedGroup 6 0x5754068802e802f00547ae80132b1e3e5200ac015002e004c7ca80f700ca00f403090ba807b00f400a80131f2a01a4864913f12dd01a62c98b3880c300540db8edf011e06ec867806500263e5407b80690f821fbc030406980263e54ae3805d01ae0484091906f227e00540098f9508da006c135854c80cb00541c887e50fe2005404880131f2a03dc047806182f61494869403d802a00f42c983bf002900f600a80910026434c86484df002a3e540d18fb71b660e4200bc1a31f6d00567f980131f2a434c00a85730aee15e486790c908da06bc0b485211f6e137c2f78f1d01c23b3c4938016805f3c7425480d2802b3fcc06580131f2a434c0a581fd0fee1fe43f18cd7005e139c86180152b4604847db800b035e06ac8678edf2b8e018200ac015005e137c86980131f2a139c861803d1fe6052c06581fd0ffa0124032829b00263e540248e5d00b643541338331213a408c033c46b2ac100f601e806080cb016c86a845b00c357ec85d405b866a004c7ca8735233a1532017c0131f2a3fcc0a580cb03fa1fe466b87f70fc6005472e95ed024e55347db833501de002c0d781ab219e3b7cae390bb2e66104484e8aaf0676410c8c39566802b004c89f90c91fe6434c0098f95029601944b78e6500163edc0d781ab219e3b7c3e480d528a61fe2009c013002a58dc030802e802b01a47ae80151fe60184864815900b6019c04e8f1d02fa5df204ec061002a038404e8599007e12cc00892cd0395027602d823680d300540658ff280c3016c0098067002a3fcc0b18061267258dc70c81431eba3edc07781511416562c78e80d903d241bc85c801b1ac9018602d80610a3a08da030c05b002600547f98e5d00c20d3c39a824b0e5a0de482190d5019a10748e3804b04b6430c7ae84570072364a030c70900b6004c00a8ff3213a100483780610dda1bac8e38f5d019646ecac5806b01e6572cb2c8fb680c3058c2e6405b802600547f990d30aee15e486790c902c60bc2017d36f238d004e86980151fe6004c86485790189004e27990c309de13d402d84df002a3fcc86980bd01b603142bb90cf08da00bc09e80cb0026115c22990d521761ca42da91630ed618142ab983b05f9004e0b180151fe6004c86a873508be449a009c46d009a058c03380151fe63974030909d0026006c7ae800f04ca2ee48c287cd1dae02ec0f48f1c80c3099c0268067002a3fcc034840110ba41bc21d80ed2ada172c821402f802a3fcc27990c309be019c72e80b7013a56749508fb7005e2714ab990d52176115c0e5840b2af60aa40308f1c813b39742778163002a3fcc236809d213a02dc27a84f321861974082872921aa1004837876301da55b4a848271208601ac2e58a58820b058c00a8ff30b9a104a04ec72d16ee027206dc0151fe639740ab815101b642747ae813d0d85031602d8236817b397401c803b041a3d7202dc573002a3fcc06580bd21921bc42cc803f02b204f438a8135097212cc26394c904a642ec01e84592576016c14d40bd802a3fcc065857309be397427985150b0a430c86780bd016e044400a8ff31cba02dc7ae815102c61614065857300ce07f406281d50fee1fe43fe8f1d01ce21543e687d91a8602ec02a8dcd08ae002c85d90d5022638542e2806a817b058c27990c309be04f405e80db82c600547f98e5d02ae054484e80131eb9032e06c80d501a241bc76f82971e3902f603380151fe6434c0fe87f70ffa1f34400856d0a4a3edc0f281e321723c746a180bd08ae0b0c2074067a1a6019c06d8105026213cc2c280cb2186126c78e81e3022104c600a8ff3092a034c08284df01b615cc86486f10b3200fc38a84b9299242ec22c94708197019c08280db092a434c27985852186126c78e93ef0196074a082c0db092a0054869810502621bc42cc803f0aa221e40a9c70f0f2904c60338015020a036cada830c820b036c2b980151fe6019c7ae8151092a434c08281e503c642e478e80d10936430c230844d2efa1fdc3e681311c321614ac5800b03aa56ec0739043048a53fa098c6f10b3200fc09885ff098d041606d8573002a3fcc0338f5d092a3edc0798104822300540e740db80ce3d7424a80151fe6044406d8fb701e63d74082c0d32b15036e06d8105092a0794080818721465cf491e90170285044606d80151fe6434c2bc90c908da5452082c0db00ce125400a8ff321a608dc2bc90c908da54a4ada81ca81b700547f990d301b6050486440db81b6125486984f32186126c95d8f1c81b7019c24a80151fe6434c09e82370af24324236952908524e2478e40d381aa034476f94d71e39019e0ae80f9002a3fcc8698e5d238e1bb403390c926de58dc383873b0e6e0c8c27b90c3030203342e24067a38e019c0ae8495002a434c72e80d32186126c78e81e9189e40e41ba801281a713ccaeb86e1082a34aa033ce5d2cce125486992bb1e3a126c86184f701b5005600a90c902a6057c7db8067020a06ec7ae815501e608dc08887db01a61152082c15304c5019e0af810500cd034e86981dd01a63c72082c1051f6d057e0a981d704c5054e033801502be163486781531f6e075c97a81a51dbe03ec24490bb08ce53220a9c58d00ce04160b9817f219e0b248694091836e3b7a033d0d306e63edc03394ed020a02442c690cf0a760b2205cc2d9058d))))) (q (q (q (ReplayFast.packedGroup 6 0x752106cf6d06064292102c2750ea6284c12b41f588de09d41b141e9835e001a0eec5491ac103fe07f8a8883b30fec85541c3a2ce130c299965683731bc4078c15f000d030e38180c280af03c402b4179863e4be20abc5330aad030e799828b0566537499f978b2c4a055c06183a507be05e411387530dda042450987850f2606340198415113212b425e41799e661e143c9828b2f16055c1ef90411e660a2c15994dd018a5e2cb12815701861e143c9828b074a057c0ea92ab2d65057e0c8855681870f7c1cd82fb05da506c04180c31bda60a2061c785018604740e94157aec64c820a4c1672d650516a2191552a46321a082c6cd15b103fe63385671505024e07f816b28de024c384810506fe131a049c79b01fe05ac104946f012604141bd84c6820b12cc3cd80ff02d608242dc8c030406013c0b88e9d25be579c40293af2f92092442d858d089a5b3429c887921ee44147d4910d1f7e254207fc79b097612e412586f0809f150c3cd80fb01fe09242fe81050a9217cc0a2873f0a3e147402784bb2ad9051607f824904da1d9c0b88461097612cc1258ac8820b03fc0a481450be6150c428946f19d21d9c21785fd0f36055c601914b192219cc082415781fe052433c85fd0f361474260414981fe19e42fe879b0e7e147c28e8130828b150c428852328de33a40b88cbd0ace132c37c874701fe1c143cd86790b76336c124823526b212cc648814517ea0f3c903814911d62e8c43884e88293166c37382e50a19051610280ff828a150c428817101fe32f467086fd01f61e6c2598c9108ea10cc33793d119d215ac1c6849d0bce21ac436873f01ca21c48f388ed0a0e47844dc84eb046a0f1419e93d917e905162a1885101fe05c465e8ce127a212cc6748c910cda10cc082c0fb08ea150c4288171197a15ac25d84b9093a092c4368bf511da481a07fc0fb0f3615242f9815702be05240ba80fb0a9217cc0af81490972055c3cd80ff020a1bc207fc17102ae057ca7380fb0a9217cc9e88543096605e425c84bb0c320524226879b037203fc34886f081ff5f240a2853f03220f9cb3590e521ba3e6c07f8f62837312e407d85490be605243cd81a70de103be07786d482bf12e4259879b02be519c34c873f0a3e04c20afc4b902ae03ec2a485f30f3606e40e198190de2057c82d41c3897206e40ab93d10f36233a0dcc5ed0c2235f20c5c3e929e1055e2a180fb0a9217cc25993d10f3612ec25c824b02ae1844a3380ad0bda5044c0c851303e9055e25c84bb04961e6c39f8157009d05f628e860882f3179c07d85490be6150c3cd84bb097205e428f81c309c6052482d80e5009e14e4ab68271213d052625d81c3003605220bcc54301f615242f984b302e212e422684bb0bce4f443cd873f1806092c30c9819028a539c5548a9b15162a8c23a843327d23da47d1910301e21174a8b415f8c2202b2027c79b2f92013a0abc51f0c1105160b386572d6605120a4c51f0b721e6c67c97c90b0a147429c86dd20b609cc744821909c50516be4853e82631824bda4127acd64512091c22f22b2182c2f6412187aa0ba437d8620822f1be4265930b11ae1d7c30a861b25e5044e222835909f904461018408821f16142c6803e820b03ac18a810e8207151413e40f78dc63582077c4d908310396364907481271bb404940db876e09fa069c751022d00ae0158a9081a30f341a940cf870a41fa035c6fb00d5032eb648c2e818b1d4c86340c38b1e0c0205ec6d71aa102ee1ac94e0813b0d44112409181ca4a5a047c6891d0101ae1ea862480d318e40c540658ea6085a030cf6f060642a202dc45f0bc21cfa01ec63d0d921b442e78738805f04fc0a284d702062b4a00bc55d30e90056343824c80271c1c01a873a8023005c0088013227d0046008802f1fe6032c2b980131f2a0054aea8f5c805f164c008c0131f2a00547ae814908da00bc7db803d03ee072ca94849500223c7406893cb1b42418c3e884df0fb64eec1b59693213900f60178fb700b6004c7ca80151eba03c40a48ff3037e3b7c18c84df02461fa43e98061007a42e40f08f1d019e4f2c24a95c480c30c547f9405b805e00540e78315219e00bc7db80131f2a00547ae8149007a42e40f08f1d21a61494bfd84df063100f623680eb02da01540098f95002a3d740a4803d0036092c7448619100a003c821902321fa076478e403d80263e5400a8f5d213a555c0358271018500be02d81a900b600f401790cf00c2571202dc02f09be004c7ca80151eba03c40a481230fc61fdc3f4884b0fa61f9466b8ff3007a11b402d80651dbe0354aff8f1d158a26b486994cb218612543e48dcd219e42ec2ab869b0322061c38a8def07c642e2032c1b32a52433c030d14d2545016e236952d097a3b3c76f849506e100f601784df00263e5400a8f5d01e205243b6892703660bf47678edf092a3c744e48122805f00bc4939460805f00bc0d98edf21a606a401e90c32bf642ec0d98edf1fe6035423680151eba004c7ca8e5d05e25a4c84e806121aa016c6b9840125a65974253800f177a01aa030d09d002a3d740098f950092116c1338254807b3fcc06a80131f2a11b400a8f5d01e2052401c84e72a9a1fa4b49909d2ace0c1c2d090d4805f434c0098f95005e430c2738016805f0c6486780151eba004c7ca8ff30aee) (q (ReplayFast.packedGroup 6 0x128424e820d02510c3633a8b00832f3f4c1fc8196849b021c86242459832091412683f7080241820aac15102aa3fe2183c5310b610c0e87390ed0af24002180c163187d014e339805285fb0ba411c867123c90b662a583b285935e040c88436858f19542a5897885871c243a886ed105e1dfca4f42bd8e8e44a499a86be856f0be41ce42af986a610461542a98f262aa214bc17f020e098a012c6f90ad60092149c58b001d009e0168027021201ca13fc3bd002109f6417827684f7250401941078dba0bd4083852884ef5ef4b8281710aa245340bf9801232109c6383870a84d70de411383bd0c19099e3c98ce684c71c5454c418383065ab212bcf011e61095631d82692b0a0ada126c36907520ff460c4247a66e0862122cc191fbe0fcc1fc905484670ec4528422d8b3e14f2112c10f097903167c380c4842f00ac55d420dad32510446641f5989a156c61440bd817a366a0f4c4830065070e9ad8540808b1a1c3c989bd008906e628b8110836f01542e193a2832f0fc47f5403f807e05a61c0811b1b6903c6376936f0d42229201fc03f06fe0bb4116832a807f249c0b482ed0dda1d4c263803f0e0e0c2c1c986bb089e1b7c735855709aa03c48d3897509fa1184a3a805481e31d4c0c680f10d2616e425b848481e31c1c9c587370c7e065a01fc92702d20bb4a37803f08be1a9c1459701236a0e9473581b8807f51bc263892702d20bb401f83792ca252a40789686807f05a40db80e7007d06de1768db528de131c0b485b92e025944a5481e92d0d065e242844882d30bb4b288169234e006c9c787350e6633e48da8e5725960faa0b4c1690e121c0c98b416982d21bb40cb86a70b99065e176932d0516140a091c27715ed04163818791227903fe3cd80930e7d038e4739162818b5c2453f40b18dba02c2059c4fd151e3c5c8579807216901b6147823280c32a3c27e8a3a8047008c145806d0386593c1d2852f05e602cc1ef81df03c2018400f8203037e031415780e5257a038c3ce812d2b89038e9519092818b008c059820300c2038c15d95d080c3007c14580b300da077c0cb81c307be14bc01180c500c2080c145879d0f46196c09640618516065cb2783a5036e0bcc29782032546155c3d18ba70d6e00448168060818b0a2c059806d03be065c10180c5038614bc95185ae818b01b405981df0386593c1ef828b074a008c0db82f30a5e031432d812d2c96039495e82032546155c83e8fa91eda4294827820d263d0316101879c81670a2c0e183a50d92008cb2786d105e6038c059816b2316546c18a942481670314b24865f0c9250ac15d81c328f20a2c1d282fb004602cc019801f05e64ca4364964f0da21b74297806d078a038c09181f509fe1cf42f394c7083210bc95c82070f26180407f820b17c222dc47487a9159e2b445cf8759286207641ae8b8081ff041455980ff0416199c5fe8781048d082e1428cca83eb1654b9b4123862a18f2062c28b03860e94179964f0046039409180c483b3152407d41238386593c14583a505e6039401186c90da2048c041816d040e506c39e86051ca1048e14581c3074a0bccb2780e500461b2436886dd01c6082c2ca873d040a09d421a812281cb05ac40240c58c7a031407241c3834a008a036c06d0045031613a82bc80db06949da40238046019e0c8852e804700fc01180c50a3e019c036859502b706140e8406d851600fc01180c50a3e019c92294dd056601b40e140c5807e056cac0802301860a2cbc580c502b64914a6e82b300da1e740e1c185074a074cb5180e482b703142ab406daca22012033c58919a60614b289828804700fc18a803f0386056c01f802303860a2c15980c52f16030c033848704e601b2011c1c305160314bc580c3007e1e7418a802283870a2c15980c52f16030c01f806703862ad42ab831503a213741c441c3862a1644ab38005090d06562c486bc80cf019c548851710f1019e17e806682bf162c3ce406780ce01b43ce85951e3501b600881d9001d019e3a9831500ce075201fc0c305165e2c06281c3007e01b439f85970f3901b615994dd05165e2c0e1803f02be03ac0618f33000a56fc0b5839f074a01544c681db08c241040c896030b2e12bc601887903ea10940368cb882bf03ac145815f000a56fc0b5839f00aa2634a1b415f8e0e528439f84fb0b2e4ae201fc1c301860a2cbc580c502be528439f81950e0e284c27f91c70f3a00fc0ea41958386057c145873f01865e2c06281950f3907d68df8a132e021c148c441958386057c145978b007e0acca6e96ef074a06140ca8217188506560e1828b02be5bbc1d280c32e420e7a0afc0c305165e2ca6e82b30ea656fc1cf83a512ea057c0ca8bc92ac207520cac599097a0654003415f8516537415995bf074a5e2c062803f02bd070e061828b2f16031499f8f3329ba0acc3a9827508de184c0fa81c30f3a12f4a488445000e0894adf871f02ae0e92112c63d02be0e920e1c2b305165e2ca6e827508de184c38281f5007e166410286dd074a0614a6e82b304ea11bc145978b0c261c1499f80c303ea00fc2cc82050dba0e943988225044e36d40e1811b031a179436988791e3508963a994dd056609d4237828b2f16184c38280c303ea00fc2cc8723040a1b741cf87311e6646fc1198c2507d60d9427c8217acce) (ReplayFast.packedGroup 6 0x1e7453780c701320d3c1a480dc8133007c23983a91be6086414f8099078a5d041d18bfb143a2cc204cc23701f6026465f8cdd003e324c674855f2d51026604c84052ee2211c6198cff2fba2cda04cc5610df2267c3bd408b81ae33f203dc75100f6327402b8099011502767268a3881330bd4bb9818f0a1614d4293408b80c2022c00f8a7314c2294455382211551022e3c8809900f7022c03e808509a6018403d87930f221d0c11b408b89b2015c03084db0daa1c9c38d875106be134c69e86dd07521ccc398809d038214c42a881b503923034072879101661e0c14c801f1d4e0f1411b854306d207141f18a33066a0d2447182190f6201cc20184050116029c06c8765158a3dfca4884510f72448c3e287e9015603bc2bc8eab2b263ac2077ceb3142a3ab2072c01f019711240af409d89b2015c03084db0daa134c36e850b012e02741a480cb00f701ec55440cb8e361e4c3c880b3ab5a12f204ec7511a7a1c6c1b3821907d20ab43c987910f0634943234097900a579c10c407b803e29cc5288aa71abe2a6a019c2fb006501861db80578e62018402b8793012e01ec0b5809d24f202fc159409d813a061c058c57f0a76032c29e92690dba5cd432283e1048d0276b738e9c80f7007c04b80570f26019c11f873300f5025e02b80970132007c02b809d06fa01843c98097016206fc0598075097902ce3c99279056502c600f853309a6015c04e837b0e4e1c6c3a8835f00ce08fc04b873306d2072cac690c51a7a03bc54784612ae1027602b8793012e40b204cc7930ea21c6c393902d097a0d0cad64057803e1c9c38d875106be025c0af879d00c2015c0e9853b0a7a138c36e86310c8a086415a826d23bd015e00f809702be1e74033823f0ea21c9c399818700ae3a7414b8d3d0102061c257846107d2031497480b280af018402b81a5034e0aca02bc01f0292025c0af81d5003e061c033823f0ea21c6c39387330e6206ac04c8a991a7a039c1258def07ce42c485b8f5b216a3e3422e80568133007c04b815f0f3a1b7493181071e81018600f80970132057c03082130a15018600f8061030e025c04c815f0e361d443938067047e1ccc3988c9d1532136469e8e0d013a0fa446a409d9d3a0f9c095809c8133007c38d87510e4e01840848067047e025c399873106d202642998c9d26ba57241a28b77016244d4547818701dd026600f873300c2061c3c98067047e3f7403dcb57046d0186030871b0e6205fc29d853d2d921b740f486390422177c88f807b0452007c04b879d04e6019c11f87510e361ccc04c809d2e2a34f204ec01f151e0d9c65f8cbd173230ac1108be88133007c1e2889d151e32fc65e8cb7192a32e203dc01f00c25b2429e817f0e621c6c31c853b03d208442ef911f090609cc033823f0e6649a444e807b151e2a6a03dc273113a0f8495f80e52c99018600f809702be019c38d87270e661cc40308783013a01ec88e809880f7007c0af8783013a162c03d93e309b655847ee81ca80f709cc3a8807b1bea559499f80272ac2072a03dc01f04e6227442b86b3047e1d441b4807b004e15043ef803304225ad47118a8f01df28ec5588a752c52294a03dc7510a624cfc1a193d700f502762c587511a4a16da030c01f012e057c1398067047e1d4438d87270e666284ad6932728ae0ac4315863b0c7209a40139561013a535c150825701de34f403040ef837e431204ec2b92866066204cc0e500f701ec0e5409781de061c34a869d01321d44323809709b6136436a40978f36025c04e92bf27c612fa077c01f0d3a1a5404c80ef122e08fa077c79b0e661e447ee809d01de37bc1f390b11fce050485a40ef8d3a1a5404c8916813b025c35387510e361c9c399873106f6092c07384b7013a1aeca7184d3068a09248e08e8d1eea0aca04ec01f012e092c07584b701c2039c1be879b0f221d443938733000e03bc4ea8b770686027411f8249089a1e443a8873301fa072c0c380c5016503be26d85333051026604b879b0f221d44393873308fa120424184bf01d64afc17b8c9d04c614c400340978f361e4438d873308c2538c00f8e9d066a1c9c38d879d0ea2119c74684610ece12c4043869d0d4e1a1c39880992b7e46fc6758f752f020a2411f84492f1614c41e182370766025c86590c11e06152cc094097803e025c5fd854b1931025e85f90cd207e3c6424d809681331d4434e86950d4e03bc04c80ef0d4e0aca077c46708c21a9c38d872703621d444e1978f004e03ba0d8c085010e0e0c25880810d4e1ccc3cd8791037a0a740e481b10576142c2d19583043243141a480c5136a08da04cc099056a0a24a15850b036601ca1a9c71326ea599c1f491b083170de40c583bd26e907a620b84db03d1062e1bc80f103160d4c192837705e1062e1a9832506ee57e41bc8353064a36b41bb87970f221c2417586ed0e7a001c30786cb0b720804a76818a86a70de41de8c9a86a30bd4b6a434b8f260d4428b820307c60824963834b0f665fe48d7924886a3080c28b8793261a4a7c386932f040e363a137c01f15a9044e089922126f604cc13785e4867b1e4c0c882a486771e4c0c382a480f31b941e88078866f007c55f8ac114ee048453243318376068c29f431786b604fa18ad69905b604a20d7c379271e593c0d781a3213108361828c8e8253))) (q (ReplayFast.packedGroup 6 0x5c44699440f80fe21a41d4840b803e00646d6822b09890dbe1d68a7281a3151c2f9407f875a01fca378c3480ff03ec434864d0d0e0eb41d48b012de222fc43087a9081617cc06897ad258a150c11b84e30f26524cc0882ef00fe4c52068d1fb17fe470c1b78c330bce27b40688bd088174a4cc4f841b260647ea1e9c54724221ea4a8c83d287ef06440cc41178ace045a1ebc3ad0cea0f5c2de88d70d561d721a5c7931a32145c1a5840887bb1bac2168e8d10b6181486b84690e7218bc987832087b3539496243af9ac623a41d793cd24d6451a150c55d0ac20a82152c79305490f5e14083d70cea49b21ccd2110f520222094c62702510cf655e8549150d0c361d6896a86130f74b4d4165876e4cb4b27830681231e4c98687030f2644f40b2809114720b5cc2d800e81231e4c0b28acf0e061e4c89e8165152a0cf455e8091156215945218309076e2a1c9c2927f119629aa048c7930f125cfc28b809086131e4c0b28298860f1b2431e8737257e3a74a8d85c3040e00240e740918f260d2c378407f812201fa056c3070df20c2407d8307014e1b8cc1c920109be02b461084b31ae902b65398561060e48043b986ed07320c34ba0879b26de23f405643998df25d64580430d8eea0c3463c8c1e861b534c5ea4309861a1dda183c0a711d21ea407d86e325864b140278236860320bc9b5818b0583089c27141d78e4a161a0d9d22d1601060639e80190e6d04e6c0c8c79030e136c0f79801028504561da803e81cf0dac9ed840304360b4415d40e585ca5b9206ec0dd1f4a3e847d440dd81ba443427390fe81bb3e8499940d383160d72059c035004d02c671e84e280ef56cc15997a52f6a11bc1844061829e5a0201dc753030a0c040f64027804e07dc5654027807640443488027023e3dc201dc027023e1c1c3608736804f009c03b8fab026604e4808803b215204745ac8fab09be079408a8060807701dc808910f02b2009c7d5813d0266137c40295e725be546c8159051001e446401d804b01b22b2c98c402780ee1c1c7d5813d02661bb439b910f20220564013845f01ce0334070800f1dca3cac0588fbb1596445c58e8a0b03020b0424a910707324142058cfab00ee1c1c376873b0e6e04cc22f800f202225d41fc90ea80ef3eac09c8133027a075c38384df01d6009c08e80570d8e1bac27d950700c3443c7dd8f6f01e643e422c951680af1cec3488736804f1bb435292f10e750066030801900ae0dfc1bc87510e361c9c399873101a61e4406e8307004e5b641de80e512c201dc36e853301661e0c05881ab063e16dc0e541ab877a5ebc8ca40b1aaca578a03bc71b00ae0de43a880d300321e4406e8307077a5b6419085412c7206cc03b80b081cb1d4435d885709a60f6206ec37f07025b641de850b01ba51ec14482272caa4654072809103a103960c381ab234201dca2b40d380c2006402b871b0e660ef4072965701a6001a072c05700c21c6c39380e487b30f041ec40e58ea20c1c01383bd01ca0c842a081b307ee0aca072c75109b21b5407240c98962032218ec3e32b590c6e18d97c281bb142ca3d822728564654379853c817f406c07e406180ae0184399801906f2002405f831d063e1bcca15853c817f595c28583bd00e700a4039406180ae1e6c1bf90f280331c6c02b80610b62167c00c830706f215c451c8a7305322a84b238a6081630f8ca2b406180ae0184058838106fe51ec29e82271bd102c602b8031005206ec0e08073844e17da030c01900ae0e04285858f017e353c0d487df00e5006600c8645051a0a240c3807280330184624871b00ae1d44030857f2cae00a400c87310c6214dc06e8791044e02c4a1983bd2629037602b871b00c2595c3a8857f0052006429b847d0e4e0de41c0837f28f62a644b080dd2db20f920afc59707ed018602b871b060e163c3a8844906ba0b1425e405780c2015a00fc01f02bd055e00f8156880b007c2e941eb803e07aa11fc01f047d033e00f80ce87ef007c74f43d5803e34b2052c01f01490f0e00f8d1a877f007c32043a5803e13b2085c01f02150e7e00f8d68828b007c0a24393803e4d621c8c01f17150e3600f955e8707007cc094377803e5f121bac01f19050dce00f92a286e3007c3a04367803e32621b2c01f25310d8e00f8e0a86bb007c3ce4345803e2f5a1a1c01f180d0bee00f8b4085ef007c57242f5803e2cea15cc01f184d0ad600f8b948563007c52242ad803e2de2155c01f18950a8600f8cf2853b007c6894299803e2a9a14bc01f165d09a600f8af884c7007c5f24257803e3052123c01f169508a600f8cae8427007c58f41e9803e2d6a0e9c01f18bd071600f8d308363007c5b441a7803e2f320d2c01f1765066600f85568283007c587412b803e2fd2084c01f19b503f600f8ce481df007c67040cb803e32f2055c01f1745029e00f8c368133007c648407b803e274202bc07b00ae1d4464e818727c660642d18075a57e3a7425f4057803e01ec26d84d90daa015c04c8c3d00ea057a04cc0570aa202643c884bc8133007c02b853109b2136c36a87510195015e26c805709b61b5436e87270e361d441af807b030e15fcb648099039a0aac10c826d29ae431204cc01f00ae01ec0c3853d0c7215fc01496c909b2136c36a84d30dba1c6c1b481f702d6080c1008097223a) (q (ReplayFast.packedGroup 6 0xcda07bc2370ee600ac07b411d846e3e1c91197d9154604ec545411994e629441e58d62822317cc017855d07320d3447489aa81ef1dcc06280dd14ee0f5c51e40dd805e0e6479a40b7a48647cc22340b5845a6062051c3b50021022647188f1228d01fe44388e30111016e1a0958f01c900e60b9854325fd00be05b80a300fe016c01c83b1075202d40b98185005e0a2c08880f70232090c43f80dd171104661d8805b016e00e4b9c80b481ef0e442a4854b175d02d605a80f7005f02dc017824081ef02d405b805b0762295401c80b522720f1405b80a300fe0ec41218a4d01bb097c7038bba816b02dc017807f01460d7402d8039016a0ea4922932d01ba008c816956681bb1b243838c3b273e00f4a19863d0bf602f60cc8388816b0ea401c9245016e00bc03f80a306ba016c1d8927b265a0f1417186d1016a197c1178967017a30ec17091750c7902f61d48e5129b902d605a8145017902de01c83a900fe00bc051835d01ba05a43a992450e120de49c7936b26de4cc405b847106a21484288818d0da5037606e80388147028c08a803881bb0bb4017975c814700bc03f805b00720ec41d48233030a4914a3c865b24f6036c99683c50d920b8c06e85a90c0a3a3490f841b049203dc08c8b8317020e4456e8b5f16fa1dbc5c38cad2426028c713823911d6472c41380708233016c1d88119175e485c5c9411980b60ec432a854b1c0e2d8c5c88b3f23aa508207bc3b100fe00bc02d85f3177e2e345738b97028a2dacc01865507a6156c37f8239104a224ca5e858081bb4f7c05480b5177e2e345cb8bc5028a19544fa91ff22d102d605a8baf176e2e0c5b281dd15c502d605a849316c62b845d8854b01ed02d670386a9170a2d7c3288cce81372b2c11b403f85be4a42017c3a9007200bcaed83df007e08ca017c02f00fe016c0cc402f80725cac119805b0072026c01785470f4100be01c80b5031206340b9809b0dda0c241d48169005e01fc06e86c51402048a06ec03913321c0c50984c90612016c9ce8f7d023229ac5f781a10dc603745fc8a9718cd046602d8119023a319c54b86e3196d04766778cf116660ce4676411980b6046455c8abd147a0ce455d4119aa8622144709837154102d6b278038813708dc03fc03900fe51bc048407f875200e405a807f023a00e405a82ed01361af408c83792eb9047601c80b505da0a2c1d4803f0136162c03f811d26ca43cc1bc83a918fe06ba091d64f142e1bcc489411d87520dfc0918136816b026c01c83a90466061492282030d7a0ea40e881cf19a65d7405a9685023a1b44041816702ca1e6c1708137abe60ff4b524111878a0f3ca668a48817b2eb42f98bc526862daa04dc05b026d01fe176975d271e068cb27406783221e1a02dc0390752019a01cc07f075a00e402d809b187208dc2f980ad9c0e03ea00bc01703e9026e01c8137075a21a4376809b03060dfc1c08379015a016c03f8195036e1c1c05e811116164a3c35e94f722f502f61bc80bc836f21a403f805b013600e40c183ad0dda0dfc1bc80ad036e02f639891c323f602f20dbcb0b0d7a080c1f388a2832b0de43998195161502b63cd804f015a05c40498c3326561cd40ca824f1285060e04d886902730dfc1c085e4817b30e45e8931b1869026e02d803900fe21a41d6836f040604e405e8c390be603ec09b809b0caa0464118879b23f630d49139839263630cc615838717a1026e1d680fb007217cc23b813700fe30e405e809b0966145c157409b813602f601c807f075a30e41f685f2813721a41d48329023652c464d88bb06de080c09c8183007201fc1d6839d01f602f42598b07186a05cc61c85f3013630aa09cc36f04061af208cd6792021016e03f80c507de0fc401c807f10d204e402d811906e6066482c405b827201fc43483a9036e08ac0ff823d007a048c02d423d90d201fc08c422b90d201fc09c81b707de0fcc08c8fe4836f0f14b358bcb01a504e61f783f3007201fc43482030d7a04647f0813783b217ca08cc3792cd500e603f8869075200e408c813704fa04e4160936a82730f146f78203027104de08c835d078a0314b35882f11b10466180966a815b19e438285fd0f3603fc25c84c10e7100e601c807f10d20eb461c960d023208dc61891fb01f602b411e918118563f3c60f4119ac1a30c413e80ad185500e603f8869075200e420587510dda06dc1bf837913de061c13889610d9e6064c1d84bc807301fc434840f036e0de4b29886900fe0eb420781b706f21d441d883a91f3a08ac19890e7029e00e408c831306461c7c38290ef18661174128875106261c7c877831f204a412470485cb05dd00e6873814f06f21d447b280391bc61f6409b831106421c7c38290ef1866462422e90490b9620b4177d0df019a118430c41379eca0de41c086ed0752465481286d105de4c4c39b90492a1e04dcc39860086630de41bf86ed0e6a1c8462886df06423d94177902526264714824422b90d201fc0db83a909a608ac18c900100363b5a115c6cf10d21bb439b838107521a44800845f1dad06de37683a91b5a08ac0db90a107fa0fec800800f007a1aec8d38331063250420dbcdad045610441a981872c7213c489986ad2822416c08d917508e206da1a9c3e705d620bc1a944119b5a08ac2a884c486a74dac9b7933106a6) (ReplayFast.packedGroup 6 0x9c2036c2c50e1e5cf41f0911d01ae499c00c8639030e168c29e83610c764c9c080806d200a06fc35c4101a64e07040e4825503e103e61ae827e81af134cc2840d587d20b0a046c02f01f9022e017812280db01b4aed82c503e207bc99394d7039658dc4e6850880db576ca2b868300da0a6468c823726aa1ccc017822516ad01b668c806d048901de0c381f080e7145c204406d8d0650d2032c02f0ebd018e14c802f04fd017eabf81f0809b00bc14c4031806201ca01bc6c90da2304431e400d8b260c6407595d10e6600d423680eb02da0154139801b00ed002e0e2825703d220a40e94003801600dc0068003048a01341f8800f1ee63ce4399819714423f5a026cebd1f963ddc79e80d700221cc43998ff1032e099422e8a14806f002c122803706f21c2402f8dd5009a004202fc2450006002c01b870906f20fc40078dcf009b1c9c1af4037856609cc0bc400d806e04040058003001a0fc475c800f005e09140b0871b009a0de409f814303c6113c77a80df079a0f241a2404d848a000c00683f1001e006401b800b1b9e04bc026828f0e4e05840c2818d1a7a0e3c032404d87e23ae462a8ef513a6037a01bc00b000600341f88dcf001e09145e18036801b0914001800b1f96004475e8dd517860034a9b8ef703c600de15981cb02c251aa006c00b00063f2c00882450e623fc46ea8bc30e4e058469e8a5f1ad60d1c7e1805f057e3fa42f185cb1481002e00183f907e6002c0088245001a1cc4836812f205e096c0258ecb01aa00dc3998197047653a2006c00307e60fe400882451f061cc483687270296000c1f983f91d960354005800d03fa1ff43fd80371c42018c00882450bce1ccc0cb8c1d2b4a094c12d9019205e46fc108933f1e66197ca5185d92d06140436a840d0e261772006c3f300220fe4122800d0e66419a006c3f307f2141c167400b80060fcc1fc8ecb01aa00dc00882450e621ccc00c906d032e11740ac800b1f0600342b9857b033241a2006c04905fe07f414d87f904c21f6480c8de3063e3d32005c00307e6004412286ed0e66065c0ac83f90e6241b422e83790e363b2c06a8e2112c2137c1678ca88007002c1228003001a0ffc06c8edd002200dc026873321621cc485b8265047642d2026c04b009240f40978f8c801b000c122800d052607440a481d4801b003c006838d097900360019061001e1a7434a933f122e08fa001c003048a0034149804c801b0034001800f048a1c6c1ae8f330f19013618d82b2801b000c0059061001e091439990730032003476680d52bb603243cd804d09be51c42bd81991fa901363d19076801b000c00782450e621ccc83c845d20e5000e005824507fe00440018f8d0116052c02483ff00220364006808d029d003676e901f04ba0032001c00b07fe004476e8e4901b21bb417f8245011a01b480f808b00063d6c07c83130e6642c40ac800d1c12013481e90af09f254f2001c0d905fe0544001800c80db091400583ff00220234376831100da022c0a7c3ff063e3d6c0a88edd01b20032046c2650e6242da045c7310e6642dc22e90b080db3924026804b215e40f427c834f0422543c2ed8960801b00dc17f808b0f6e51dc006880b1eb6087c18f901e80173f3480082450e623ffc13287331ff23afc01b8ff500da3de4024814f01164a9c00587e90be23ff2036cf330566091439380190e661cc438d8dd9178601b41bc832112c25dac26a831b0ba2007a036c245000a3f347ff82651d7e00dc7fa806d025e3f1402581891e7e072c0aa8c550116023477c418982c2376424c40098b0a00220bec02f0f3600440be81c10d7905f60c4819502fa147c2d080fe82fb06240ca817d0c1e18220bec19502fa03fa0cac79b009e42a400784012022081c10485b91af906263cd804f01261cb40b7851d0e42173425d85930496302ca3783ea830700ac555417f8caa00bc90e988682d300bc00840bb8ae602ec222922106b2135c27e92ab062d0596381831c828b1b74bc0413b84de00bc1378abd067a3a5c56b411d805e625a08cc64d279235c207bd3f5068103761f18d18805700ac06e8277023203dc2f941198056037413b85f3023a00ac06e8aa3023229cc530937902e223a43d4802f0ee62a94840931714a1047601580dd04ee00bc259937b0bce0e4c51988df111a234455240dd805604ec1c38aa301ba0464539811d005e051491188e90f524e5407d4145878a5a6a09dc02f01ba047474b8a8a823b03742918392823319b437b8523072616f207bc523005e2a2c1c98e9681bb17cc01584d30ea2037427185511a1605fc0b98a731a0a2a8206ec02b2d9e17ca015c77301ee04641df811111ae44a408e80dd026e00ac68e9878826f61ac51e40dd846e03dc08c83bf023a0bcc2ae80dd078a4e3208ec23702320efc08888d7225204743e1986b1471047611b8119077e03dc0178773023a0d74091c3b70021047608888d72252048c81b811c8247044446b91290aba497c44b903714d1047655d937914c9046607b9783046e03dc085811111ae44a446e8827070a1dcc08c914926ce29841e794f5112e4de4bec819d1526299c5274119832203da088c02f0eb62a849a28a332c1a294207bc237005e03dc474811914e60d342f9882f0216048453040f7846e00bc08e83bf022203dc3b98def195a)))) (q (q (ReplayFast.packedGroup 6 0x9240858299005e0ef4008981b117e0ba41e386ed070a4bfc0b985830e0606240d081810bce34fc0b28a8a84930a64122802f30a62aa2123cd7f0531091614c824515521ac4355802f070a37bcb0988371471091614c86e50dc600bc5308aa114a2078c5ff8aa31a9a28e202cc299147628d402c8a3c848705f414c4235853200ac1544195846a068a035c23500d502ee34380ba81231a1c048404d8d0e013200ec195003905f60be801c8193032400e4115822a007201fc03f003909061ee801c847b1a1c1a5415382a600720c5c18b003908ee343832684671a1ca27404f809e0072049c0930039070e0e1801c81ff03fc00e413182620072082c1050039036e06d801c821f1a1c08742318576007206bc0d700390006000801c82e305c400e406d80da0072117c9ff003908b67e4801c84571a1c81642258d0e349210fc637003906b60d6801c8427583400e42118c120072106c6872a5908162dd801c825b04b400e41fdaf9200720fac85b003901a6034801c83e316e400e41e98ece00720f1c56f00390776bfc801c83ab131c00e41bfa8de00720dcd037003906de746801c835f576c00e41a3849200720cec42d0039066e302801c832f1a1c1ae418d8bfa00720c4c791003905e63cd801c82ef1a8c00e41758d4200720b6c69f0039058634e801c82ab1a6400e41518d2e00720a7c6950039053633e801c829719ec00e41498cb600720a2c61100390506307801c827f12dc00e413b89620072097c4b30039047e25d801c820f0b7400e40e7883e122a061d651023e030c1db85430cb20e7a061cb49030a041c01780c325ba49ec06b83c50276237446b88e3103e44a43d8812f15ce2bec37280e682774d1456f412f825e225ca699753133a10dcbae412f95e65f64575411f820e00bc061879b0245041e93d83df03d20f6c13486fb078a0a2c061818506663284996821305ee0b8c36886dd02820dac08382470a26013c0b882fb1af20bd2083c3770426158cbec8a2711da047c43694db085e1d9c2828382818749ec05dd651076e061400e80c30cce01341ed83c501760d74008816904d2091ca7a932d11da23bc0a086dd111a1ebcbf283ff020e535432c814d0425041e17d83c30aba160205dc01d01860f6c1e284e1052e00bc3268667020e2b6c5788ae90dca25c490b80f101762bba083d62329ea1b944748ae115ba1ea447940c3809a0f6c1e2801d03d22bec01781852ca22b9c372908124760edc46e81f702d2207c1ae858b2fee039205dcaeb02262bd2048c091017600ac15840bb809a291a048c04d148e013404880b7948e159c51d4091947a28ec2b0856b046e62a4545404dae5602dc16482d1020e0074048839f01760a64026813b151502ee09780910592041c1cf80b705a2007414c8237146a28f4026801f1df628ec05d968e80670be401940b78592041c048839f027e00741db8299146a28f405b88df10ca0a0c061413f87be04ba09dc6691df504be68c955d0979041e00e82d7020e1e4c00e866b025e5cac09d96d9077e013477d413b861204bcb95801d14a247dc530412fae560a62083c0912d86007207ec717040902361d5808c81f300bc8d440f1805e489203bc20300ed01ce0b8807281b70de407840d78cb6036a06ac793041d02fe08385a2816f00bc4a740b59a320f843c98174815f0eac0bb407187a201c2046c3cf213501b6151868e803b00745f9808d05e65264552401d80da0074673405b805e4ec200ecaa5011a59445d083cf01fa00bc37d801d0dca0b9405780b511d6207c413805a816b61bc8f740af805e1d142658567248e0af447588d70c2d023661a806d19ce03f41d9865516c101b6552820d154a023403680fd005e00441de83b7174230d405781b9197502be07e86e5003a357cc0e8ce72e7a2fca046c08d00da1e4c2c580af19ce03f400e8569242e03f4017818504062d2493d83b72ca22f6c1e281cf1712022408686e510420392057c06d0f260074291813a811b01b461a8267003a03f43398569079602da036caa500da03f411b802f01fa00741628c8f165a156cb958c3500fe49d441a8bf307c202341e490b4811b0ef4ad58ba080db2a9400e80fd046e339c2ae806d186a2d245f9808d073223a49168b2c80db00741a680fc803f00bc02c401d80da32ec07e802f0be600741c2819d003e2a946e0819b19ce225c47487a90eb6336459680af028a4f8a057cc8f00da007c19a8e3b2236337a00ecaa5015e02342f9801f01fa061c61a801d0676154467380b513ce2f0200ec2e9078e03f43a2823701f20b146478b2d003a0b6423a82811c9a19dc32a8628815f01b42f9801f01fa32ec61a8ba1078e357c673833b046e2cb416c8d9480db17cc00f833504ee03f401780af06ba00441db8ce701fa30d4110806c815f2a9407e8335005e272c4e782c51b82323c59680bf186a591c41a883b114e170466f830d0776227c41c82d305aa10c41b685f480db02bc5d0401f803e17cc55284d301fa01b45f98ce7105e2d245d08c3507965ef4c1d83af046e158c647406d81ae2fca00fc5f317e6007c673806d1549007e65d877301aa007c55280fd19a215fc61a8d5f030e09ac5d040d5997603f4017801101aa334409740d581fa00bc00883b719761dcc07e8c351abe03545d0412f986a357c1aa4101830e) (q (ReplayFast.packedGroup 6 0x166003914f007208acb288049160d012e236800700723b4475b820d005607b4015849522ea01248a683731e5610e47724049830e066201cc13f0276092c01c4043809601247c040398056035c015830507c900ce8a68372800f001c3a9874f07ca0df41bd85e5032e04ec09f824a800f001c019837d06f6179402c4033800e010c0268197007200ca021c00700b21e4c1f24033895e12d412587930b2e00cc58383e680670edc25784b5000e043c2cb80331d12059c0e7403380c6001c1ba84af096a092c3c9859700661cc41e291b900562c1c05d80430f2604e425784b504960dd403383692c4e0b5c07c8bc480cf010c1ea81c5034e49cc12b404385ae010a031c00700b2001c38d87270e62165c08784af096a04e4125835f0bb2109c0718dbf07360e540e740338e661cc427e80332bf64562019c73309fa10f482b84c9000e0f14019806301aa0242031c7470ee6065c25a81390496018a019c73309fa10f4003873126f600641e28067012212d409c807f049600cc9118bf0806700cc474409180b2001a033c00700320f14033805900ff1e4c09c820a80cf1dcca7a819711d204e4019c7a90065018e09580ab29ea1bec17288eb12b20422019cb9f0239001e0c4813b027e001c12583e4800f0a2c39387330e36053c0b08063027e04ec064818902f22844323847f08f600cc36f806702d600ac0f6839702ae001a033c47b08fe00cc12581890e4e015404b959905960e9c09683eb072e06f49ef4063a78213f418584a280b3065c196802a80730614015c059005600e4033402b80722aa414c807f02fa08dc1d2811111ae44a401c8063048e00ac55a986b147644ec09b4039807229cc14c802f00fe06240914089879e1bec017819f0772209441587a9011215dc9a2407f812201fc0268aa881230a640178091013a0f4405186e5138e1be407940a3813a0f440318a2e813b02440318299005e35fc6d24091820a024404e82990c9a00bc37294312eae237c37c888d014502760318a50812301fc1e8809080ff0a640318039149650c446f888d0c9a5bc401c8b0080c7016403185f3053200bc1da8011013a01fc1548235014a1d6c4cc8aa0814b199c14c864d11be235c44691291136028eb788a3a813b0a640be807f853200bc08a804d032e028a031c571053200bc0318059076a00442c786bc80c701641fb964e80b329cc01cc03900c6016414c802f046a0aa40ec83d7022e28ea01cc0390be5018e0318aa900b2018c01c80d90532037401580d280c7016451c8299061e062202cc06301b200e403f95cf078a0a640178011077a1c3c04e8059145e294c052817d046e007c52640a5861e0a6202cc03900c603643878299005e00441de807f2b9e0f1404e87450dca0b9c0528a3b09960164c4b88dd11ae206c920897d24fe28d202cc299005e05f402c8236814b0a646ca96350a8e1934062409d8532295451e96350ca2193455c814b040901fe14c802f00220ef4031803926aa0f1405b8063053200bc0528237253e2a2c210855b00fe49d404e40b7814a0a6452a8a3d137e3652052c23d03b9018e14c803900c62aa405282430cce16f437c818315520a640528063005e090c1e5849707ae02dc082c02b05310296554806300720a640be8299005e00441de8a5105320f2c017864d106e1b9417383af2602149451e406381b200e403180dd14ba0b9c14c802f046e2b042a380a481bb08dc14c802f07960d3452a86e505ce0ebcb0c86f7042d02969a288d722de27aa01cc29901ba00e4a1888d722de56ac0528a471abe03ce0158a3a814b036438780dd053200e4a1888d722de56ac46e881f1212238c3d888df111a219432682e70dca00bc47c80a526024bf40b986230c4e0a9411b81f9146a19342a597e507b2122c24782db0171029614c943111ae45bcad588dd103e237c446864d05ce1b9401783c51a3256b411b8a8b2d3223341fa85e71bee086c51a854b0232106ca9085bf147d00e606e80d9007202941e281ae814b054c11b8299014a365451c4039853200e4062c17d046d00e606e82e705321b941c280c51ac623a40798d5f2fb22a2c01c80a507ae28ea079c29915120b1c52340dd81b20a6401780dd01e6042c0828a5d149a195441b8a2e820b0a640f18105145e295c54586e302fe2932085c82f031503ce12180dd85320c3c51c40d9853200bc122810b02ca0f1c174824904a21d7410a92ff11ba235c0b9881f01b2148c1528237145e0256017916f24ca0a1cc0d8845078e07e407280f302f602543f940d984920e1406c80dd046d036614c802f02ca091412882150216036451740b988b602e206cc1650532091408583c73036211412882e925fe00bc3ae88d722de499430e862701b215cc46e881f11be219410a916101ca07dc0869817146904360868173015206640e640d9853200bc3ae88dd103e237c4328a5506d64584072840301b203cc9f8848f150509461c283e30532092468c8237049f152c07d4039a29200e48a64249849205960858299149205945368d5f0056298a0b2c10b14920a640b2943111ae45bcad58a3082cb0e140c4965e821729841228299005e614c554810b078e0a640178385049e05941de83e3033242ca0b2c299005e0592127c299005e0efc0b2c79304fd042e14c8245005e614c1de80110552) (ReplayFast.packedGroup 6 0x480487185a7079623b447488f12c2621b444691430f62009497e81f905b604a2022c015005a013404c40298156026402080cb005217cc2b28045041e013403740418082029c026c04d041e2d2414b80fb0256283caef40418cd20eac1738041041e0a5c16b9621080e0b34444812a80830b9c1d5866900f60f2c02082370ac65f6438c812521c623a4478886d111a450c3d892fd03f21874313831480830b9c1d580290be615a42d38296805b005401080ab065a083c016807f0196010440e8185265a1c1c28b82b680ff005401680fb0c9e0cb410780290be6199c44d88ed111a5bc414b406f814e00c638c8296805b0cb411b8015041e0084055802d00620106053829705ce0eac16b93e72c421bdc09589a101dd00c6196820f2ede01e407d81030be500b60658237065a083c333804111d24844476888d005a17cc45780fa805b061cb64983b01f61b1c36794b90bce0cbc1788180804300540108099103a0ef401685f3030e5b24c1d8259229213c426d82272caa22ec01881ab047654f464f402d802a5944053802101320cb410783cb005a08dc03788bd22525e6491180cb022603ba037c0fb08ee193c196820f2ca2029c3a5807f226201bc07788ed02265e64065407faca2029c140829680df03ec32786671e920424a6c91c2805b148c1de820f0796199c3a585730aba1df451b807f032e23a444280fb06e60664064864f08ee3a4c13c4021802a0084037812b041e59c4476888d01f6577c14b4021892a00842f980292891008600a9651014e11e4010820f07966184476837905d6594405397110212166c32597db052d00861de80b707c20de49b5809d26a9005600a802f005a19a401080fb03b2485c2a98efa805b00b42f940919aea248c5994015805a00542f94079817e0e8a00ac01501860b5c335802f00f1022e0c283b719a65944b4281ce80f3076477d4015802a01e40108b3080f3008400a830f18710056333802f01f6152477d80fb0a9211dc017864d0ebe235c92083a3225247c435a852d02e602c4333897100f2080c01082d701162c545758d9f027a0054afe408b85ae152423b802f0c9a1d7c46b9241074644a48f886b50a5a05cc91180b10cce25c4010808b15de24ac59b860305b600bc32685490ebe237c4328491111a1794bf196db2526051c05c408b8406367c08985170952534436d4079804200bc326819700fe024403c85470ebe237c446809701160b5ca0a83bd001e179c14f80c1074602b2060c0f51946316203cc091004201e404bc0c3160101e6017807f0c9a0ef41db8b751846314cba086e523ee01e40788bd51e4226846194091804200bc3268385018202440629741012e035441b97b081ab2b8c5a686e5044203c457989a1168d025e67a8991166a025c5a640c5812219342a3834d004203148568b30818b2644573409180420242060c021005e01fc1de802101822e4c1a68b9681830084017908105ce235c8b78e4d16420d3458c4021805e013419680c1018a00840228b931846420417388d722de393458c4021818a0304026802d005e008406a88d722de02dc5d78c4705ce393459e40d5a86201145d74021818a0304010811d008a3e2a010c8df01f62234436886508f219a4062864d2bbe369c2a49293091e179c20d80df016e127c2179735168e00848ac8b44818b0cb4a1f40c1877a0cb40b48793289100b601480c5005a00a4048c02f077a01fa016c029005e00b402683b700fd00b6014802f01aa01fc0cb809101b207040e482d70052065c0c3822528920cbcc5780c130760bc414486c70dba1b3c9b680dd0e6e1cec016889d000d038e7d78fb881bb0c0c11b40d98052061cb649448812303ec014802f001e0a5415380d901223bea06cc7510cc6191c23e8db681ab00a4062408b809a15cc0cb808a818f083c037c0c701aa068403740d5847a031a064c373067d031e01580c5865a5122030c6d100c20c1a05fc3d1018502ee1e0802a816f01140df40b5acd60f9418140b1a252361c0d940a58c860a34144872a81470de437688a501430de4175818b117608b462b409d832e1c2439793c2812f00bc08b407f832e004203bc2090b2601fa016c275281100a604b80292f7a00aa014c4e300521544016809d0056061c0f694d7018e07440e6807d077a02c2016c02b013a15442bf80a1005200b40b1957f028602fc0c380770a7a214c1ad86450432110c05197be814300ac04e857f0b3200a4abf80770056079429e86450a761b742bf802d10a61e4c050835b0432110c8e380a3864a22ea050c51307c9027663c802a81370e642f9406f816a00aa002c1cb000a01ba04bc203005502462a5823680ff081c0f880fe80e70284252957e80c75944015406199a65a1202cd72b005500e614596770055001e00380390096003402c858d1fba018c76040598056012c01c8007065a076cb6480592c9e0f940f080eb001a018202cc04b03b65b240f0803901d60034003805900c30cd41a48233001e10147d5910f20a201847954059809600e474e82031d81012e01580070072012c08785990036003c25784b50496453c02c8b0705ae02ea02cc5990e5a1c840f38073229e00ec1f2404b800e012c04d80590055019e11f801080b3012c003803900b24dbc1bd80631446038402490c480c711bc601983b0331))) (q (ReplayFast.packedGroup 6 0x132003c02b002a001c02c823700ee010400482d9002a016400586e30426011a005c07700b200bc0318045042a00da004c0150e0201c402c802f0e8a08dc004804d05ca003c07293db043607d405080470be619443ad821d11be237443289590002133407d82d9008611d42af80e7001622b2007c015009a01640178237103e237416c9344800f005402c802f046e001c2f980d100ee003c00480a1009a1d7488a81f4801f005402c802b00ee1c1c3b88045042600dcb238046800f00543838059046e148c269802b030e60ec38598af01f60b64318864500920164017939511ae45bc46e881f001208dc003806f00d2013c02880952675001e02c802f272a238c3d888dd103e237c4328655001245a40548077008a02bc0264003800600ac00a8001000e08dc00780570be5001e0018007001e00bc00880350be601d407d4007802a001c01c400f801e00ec02c82370056004c15080208027000c28382370332004c013402186e600f2007c02b001e00ec02c8237000601740368b491342019c2ae802080db0174001800f007608dc00a805900ce15740d28343000a0aac1d5808d007200440fb8577026602cc0da809680cf0054889851b0071017602e80ca80bf00c4055405d81f600ec11b805900be2dc42f9400f801e000c00a819d077a00e403983811b5a01b4ab3400f8056000c01d800f00b208dc24a80fb00ce01e41b990eb03b6077c0f08fbb222e3eac79585612ff6017473b407980b20f141e593470555019e2ae8545222d00ee01d800280bf00a402c403f802a0ef4052803e80af00a4056404b802a05d2010c29d034a0aac37b83ab127a0bea003c237010a020c03e804b0e0e001c269951308fa5c0cc57976f004213ec0c7815d026a112c22086070326019c04c90b51fce15e48584007802a012c0dc8707010a08dc0cc805f29922b2c4a08175005604cc27e86c11c3a1cf400381f2809708dc07d804b00ad01d600a823700ea0164949841b036e01040238559159901d642f92410139012e00a8083010a00ac2d2983b030e1b1c367818102ea5044701804b03dd01ce1c0811b077a0ca202fc08501061694015405780b217cc00f804080930b24002403380560054175837918ae05c405283bd007e401434480a280472e64591890b1855004e2a18032801f080c0cc400d86c6022c02b400b83f66052001c003046e002c006800f00560054011813d0266004c05a81852ca201d439f87b3031a23240cc40138e0e020404392f1011d003e005802b00260614007829107b6017a007c013000a00ac0099651030a002c00680030a4619fc03a81c9038e504439f9639273601cc5a9800f046d004e00a80030056012403f8187046e002c0068079016a036c04f801302820514bd09529019a03840f690c5238e003e66a800f01c6511c7a14049802a003411b800b016a036c0158003013e004cbd080e1028a01248628ca6802707f4009409f8016003400a80db0056000c0ce80ed02da055404f85a1097e1cfc024824c8013002468440b5801202d2058c00901a5005e004801681430024142409d801210aa04cc00903d5025e0048b0681170024067407f80121e8a03dc0092cd501e60048c9680ef00245fb407180122772037c00917cd01a60048c2880cf00241f3406180120fa202cc009041d015e00481d2809f00245cb404d80122e92023c00919b901160048c38808700246494041801232fa01bc0091661004e601963903310036021800b005600540ce8187307a62bc28c803504e2134c034871d0e6a00dca9481ca8017011400a802b03fe08040f8800d000606a40e095c500260e8425f846122e6002c46c80668017005401581ff040207c4006800303525714022873f0382004c1d0819903860b4425f846122e607a41b480110082002401783670015011600181a903760704021852f008a4e3c03340458012010c00181a9038214bc1f240438332000a011c0e90d8208bc7634003800600aa009c6c90da2087a001c009002a08dc02180232a5212fc10080ed159660f4023815b017a004c1f280028047002400a814108c211b460191730045003682d800d1805010ebbf944d0d8e1b3c11b983d00ae2b2a020c009024d00f60cc911680770054000802a8073053409f813b03e204c2016c23905d219d4140922323b223b447591cb104e01c2009c6ed06f24cc400980a08003061c000402980f200aa00dc733005200540ce872d0e4205bc006873508da0bc400d8521001e15cc0ea804f06f60dfc1368273223243e480889611822010c7a3845b1e6e45e2014c721002a05bc234852104825cca011c37320e1002600a81be800b00541db8039000a06fc0bc80770012045401581852eba01840e7400580b2005401c802b2eba00b4011927b01ae59440c2828b076e00fc0148e9d000a535c0f690c5044609cc11840298dba00ec11880292dde066c07e403b8da21b2406b828b076e00fc0a4875302ee0544083809f2dde1a2401d4023876e057c011402d807200acbae9651076e00b40118c8d007900b600a802b01ae06140a480392eba1b44b2881ad27be535c36481ed05160edc01f8e03043e00a60cc808a804b050428e80fe802b0054015402188fa3c3a00ac021002a02ac03d802d013201040658029046e011405380c705ce0eac2af86690df2) (q (ReplayFast.packedGroup 5 0x428f80830006000400a809301fe007409794668007005400080250bda1af2000c0490056000400481010be6001400a80090dda000400180070372002c1bc82eb009631dc1958bab18ae01844e6400b800e0024001800106ae00ac00a8213077a1c1c40e839d0e665ccc6d6827a800f002400087070176002400080030096001cb8080350a36146401f868b00a9001e00a800706e20034053812b052e00b40094009801602ac004800b0022003c00383710061004600a800f0012002c0008007037200440d2823f053a20fc17d4011815608dc003855d0061003e00580a68013002c015800109be001c00182370a460064269800f047e061cbbf98af3076003407d854308e60044156834505721bec1b582e50ac619cc0048fb51ece289c43781592ff50046003823706ca004415a81b10ac61bec6c385a710de584c42f94c08023001c30f8237002223b447588e911e22194436882722861ec496d838b0c3a188c14380170ac640548b497db01bd005e00084df000e08dc13181f90df603da008c015000e08dcbec922304c608a41b5806b0345002e015800300021c1c0038237002200bc00b84d3001e60ec12780fb024219548f6883711be21b40058aea802f00440038237069a17ca008c007046e00bc0088057003e005c6108673004223a401492428043026c11b401f802a004411b800700ae2dcc00081b9186603ec0038237005252b2008c015005e00ac00180010e0e001c11b84d3001e60ec07d82d923da237c46b886d2252002c5b68bcf0112065436c400b8ac619cc02994db0a0e10bca714005800e015c11b4001801600041b980fb000e08dc017939511ae44a400285610052491a002c00b000e08dc02b800b00020dcc07d802f272a235c8948655000e00440028090802361ac599400b819603ec0008007046e17cc0148b70800303ec01580150042007c0088655046e152c03288d722520004003807b046e002cbec8c888043000c058801f0022195411b854b047e4e5446b9129000e008c1d1800a803f0644b18802b0022195411b854b000e030c3dd805b001648b45f4401181960044b6c8011000602c400382370ac21be4006800b11da23ac8e58827002a0034053812b05d20a5c2d382fd00271eac0ca80ee80230b2400382370ac2017c053400ba91e08da004c769046d001e003800300120104005802b001f457c0c381d68017003c0268049008a0164017823701a24d1446b916f0015003e00a8009008205240198006801756ac01b4009802a00ac005805900121b940038cd10002011402180fb02fe00da005c059046e17cc00f80fa8013137c00380030162) (ReplayFast.packedGroup 1 0xa800102e2000400a8003004a001400d858504220072002c015000203fc08f81f08007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40659 : (runProg 6 (evenMask 217) (s40659,get4 s40659 0) p40659).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h64 h78 h86 h87 h96 h102 h104 h106 h111 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s40659 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3483,(R Z7460 u64 64),(R u1 Z4 1)⟩,⟨(R u78 Z786 78),Z4652,(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1623 32),Z5479,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u124 Z2700 124),(R Z6398 u64 64),(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u68 Z170 68),Z3735,Z7665,(R u68 Z170 68)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4992 u15 15) u42 42) u102 102) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1914 117),(R Z5692 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2844 117),(R Z6650 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4064 u15 15),(R Z7824 u111 111),(R u65 Z424 65)⟩,⟨Z1299,(R (R (R Z5225 u42 42) u87 87) u106 106),Z1299,Z1299⟩,⟨Z2239,Z5806,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z6961,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4398,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u124 Z1436 124),(R Z5355 u102 102),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6126,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3244,(R Z7226 u64 64),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3570,Z7527,(R u65 Z25 65)⟩,⟨(R Z887 u22 22),Z4706,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1734 u42 42),Z5534,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2728 53),Z6456,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3784,(R Z7704 u64 64),(R u65 Z214 65)⟩,⟨(R u86 Z1114 86),(R (R (R Z5015 u15 15) u42 42) u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2001 u40 40),Z5731,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2902 104),Z6716,(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4196 u87 87),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1329,(R Z5267 u87 87),Z1329,Z1329⟩,⟨(R Z2290 u106 106),Z5846,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 Z3088 124),(R Z7008 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z651,(R (R Z4513 u42 42) u106 106),Z651,Z651⟩,⟨Z1496,(R (R Z5378 u42 42) u106 106),Z1496,Z1496⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6198,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3319,Z7274,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3613,(R Z7594 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,(R (R Z4932 u15 15) u87 87),Z942,Z942⟩,⟨Z1802,Z5555,Z1802,Z1802⟩,⟨(R u117 Z2749 117),Z6526,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z322,Z3828,(R Z7751 u111 111),Z322⟩,⟨Z1135,(R Z5035 u15 15),Z1135,Z1135⟩,⟨(R u104 (R Z2079 u102 102) 104),(R (R Z5761 u42 42) u106 106),(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u121 Z2930 121),Z6789,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z541,(R (R Z4273 u42 42) u106 106),Z541,Z541⟩,⟨Z1364,(R Z5290 u87 87),Z1364,Z1364⟩,⟨(R Z2347 u111 111),Z5978,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R u124 Z3104 124),Z7077,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u78 Z694 78),(R (R Z4564 u42 42) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1545 78),Z5403,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2610,Z6266,Z2610,Z2610⟩,⟨Z3372,Z7411,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3672,Z7643,(R u4 Z154 4)⟩,⟨(R u4 Z986 4),(R (R (R Z4956 u15 15) u42 42) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R (R (R Z5653 u42 42) u102 102) u106 106),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6582,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z3878,Z7787,(R u104 (R u68 Z367 68) 104)⟩,⟨(R (R Z1233 u87 87) u96 96),(R Z5200 u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2194,(R (R Z5781 u42 42) u106 106),Z2194,Z2194⟩,⟨Z2946,Z6852,Z2946,Z2946⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4330 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1389,(R (R Z5317 u42 42) u106 106),Z1389,Z1389⟩,⟨Z2407,Z6050,Z2407,Z2407⟩,⟨Z3183,(R Z7142 u111 111),Z3183,Z3183⟩⟩,⟨⟨Z739,Z4592,Z739,Z739⟩,⟨Z1598,Z5456,Z1598,Z1598⟩,⟨Z2662,Z6334,Z2662,Z2662⟩,⟨Z3420,Z7440,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3493,Z7472,(R u1 Z11 1)⟩,⟨(R u78 Z799 78),Z4666,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1659,Z5487,Z1659,Z1659⟩,⟨Z2705,Z6410,Z2705,Z2705⟩⟩,⟨⟨(R u68 Z174 68),Z3743,(R Z7672 u64 64),(R u68 Z174 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R (R Z5001 u15 15) u102 102),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1942,(R (R Z5708 u42 42) u106 106),Z1942,Z1942⟩,⟨(R (R Z2880 u40 40) u64 64),Z6682,(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4081 u15 15) u42 42) u106 106),(R (R Z7831 u64 64) u111 111),(R u65 Z431 65)⟩,⟨Z1310,(R Z5233 u87 87),Z1310,Z1310⟩,⟨(R (R Z2263 u42 42) u60 60),Z5818,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨(R u124 (R u121 Z3029 121) 124),Z6971,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4414,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1455,(R Z5359 u102 102),Z1455,Z1455⟩,⟨Z2493,Z6142,Z2493,Z2493⟩,⟨(R Z3260 u111 111),(R Z7237 u64 64),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3577,(R Z7561 u111 111),(R u65 Z29 65)⟩,⟨(R u86 Z897 86),Z4720,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1762 u106 106),Z5541,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2736 53),Z6474,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z228,Z3793,(R Z7729 u64 64),Z228⟩,⟨(R u86 Z1118 86),(R (R (R Z5020 u15 15) u42 42) u106 106),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u104 Z2010 104),Z5737,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2907,Z6740,Z2907,Z2907⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4216 u42 42) u87 87) u106 106),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1335,(R (R (R Z5271 u42 42) u87 87) u106 106),Z1335,Z1335⟩,⟨Z2318,Z5856,Z2318,Z2318⟩,⟨(R u124 Z3092 124),(R Z7031 u111 111),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u78 Z682 78),Z4536,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1500,Z5383,Z1500,Z1500⟩,⟨Z2560,Z6218,Z2560,Z2560⟩,⟨Z3331,(R Z7287 u111 111),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3619,(R Z7604 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z964 u87 87),(R Z4937 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1814,Z5560,Z1814,Z1814⟩,⟨Z2753,Z6536,Z2753,Z2753⟩⟩,⟨⟨(R Z332 u87 87),Z3833,(R Z7762 u64 64),(R Z332 u87 87)⟩,⟨Z1147,(R Z5040 u15 15),Z1147,Z1147⟩,⟨Z2083,(R (R Z5766 u42 42) u106 106),Z2083,Z2083⟩,⟨(R u121 Z2934 121),Z6818,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4280,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1372,(R Z5294 u87 87),Z1372,Z1372⟩,⟨Z2356,Z5994,Z2356,Z2356⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7094 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4569 u42 42) u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1555 32),Z5413,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2620,Z6294,Z2620,Z2620⟩,⟨Z3378,Z7423,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3682,Z7648,(R u4 Z158 4)⟩,⟨(R u68 Z999 68),(R Z4961 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5664 u42 42) u102 102) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2809 53),(R Z6600 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3882,(R Z7791 u111 111),(R u68 Z377 68)⟩,⟨(R u57 Z1248 57),(R (R Z5210 u87 87) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R (R Z5788 u42 42) u106 106),Z2210,Z2210⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6900 u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),Z4352,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1394,Z5325,Z1394,Z1394⟩,⟨Z2415,Z6074,Z2415,Z2415⟩,⟨Z3205,(R Z7157 u64 64),Z3205,Z3205⟩⟩,⟨⟨Z748,Z4604,Z748,Z748⟩,⟨(R (R Z1603 u87 87) u96 96),(R (R Z5464 u42 42) u106 106),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨Z2667,(R Z6348 u64 64),Z2667,Z2667⟩,⟨Z3427,Z7446,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R Z7485 u64 64),(R u1 Z15 1)⟩,⟨(R u65 Z840 65),Z4676,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),Z5498,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u124 Z2710 124),Z6422,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u1 Z186 1),Z3758,(R Z7684 u64 64),(R u1 Z186 1)⟩,⟨(R u117 Z1069 117),(R Z5005 u15 15),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1949,(R (R Z5715 u42 42) u106 106),Z1949,Z1949⟩,⟨(R (R Z2885 u40 40) u64 64),Z6694,(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4092 u15 15),(R Z7846 u111 111),(R (R Z462 u14 14) u42 42)⟩,⟨Z1316,(R (R Z5257 u87 87) u102 102),Z1316,Z1316⟩,⟨(R Z2267 u60 60),Z5827,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u121 Z3039 121),(R Z6981 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z635 78),(R (R (R Z4473 u42 42) u102 102) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1472,Z5365,Z1472,Z1472⟩,⟨(R u104 Z2497 104),Z6162,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨(R u124 Z3295 124),Z7252,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3585,Z7574,(R u65 Z33 65)⟩,⟨(R u86 Z908 86),(R (R Z4922 u15 15) u87 87),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1771,(R (R Z5545 u42 42) u106 106),Z1771,Z1771⟩,⟨(R u117 Z2740 117),(R Z6490 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3801,Z7736,(R (R Z254 u14 14) u22 22)⟩,⟨(R u86 Z1122 86),(R Z5025 u15 15),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u104 Z2062 104),Z5748,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u57 Z2918 57),Z6759,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z525,(R Z4228 u87 87),Z525,Z525⟩,⟨Z1339,(R (R (R Z5276 u42 42) u87 87) u106 106),Z1339,Z1339⟩,⟨Z2326,Z5868,Z2326,Z2326⟩,⟨(R u124 Z3096 124),Z7038,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4548,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1513 32),Z5391,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2582,(R Z6232 u64 64),Z2582,Z2582⟩,⟨Z3339,Z7333,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3637,(R Z7629 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z969 u87 87),(R (R (R Z4942 u15 15) u42 42) u106 106),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1818,Z5570,Z1818,Z1818⟩,⟨(R u53 Z2758 53),Z6550,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3861,(R Z7766 u111 111),(R u4 Z339 4)⟩,⟨Z1182,(R Z5049 u15 15),Z1182,Z1182⟩,⟨(R u57 Z2102 57),(R (R Z5770 u42 42) u106 106),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2938 121),Z6827,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4291,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1376,(R Z5302 u87 87),Z1376,Z1376⟩,⟨(R u78 Z2378 78),(R Z6018 u111 111),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7114,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4581 u42 42) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u32 Z1562 32),(R (R Z5421 u42 42) u106 106),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2639,Z6306,Z2639,Z2639⟩,⟨Z3385,Z7427,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,Z7653,(R u68 Z162 68)⟩,⟨(R u68 Z1008 68),(R Z4968 u15 15),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1864 68),(R (R (R Z5668 u42 42) u102 102) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2819 53),(R Z6618 u111 111),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3886,(R Z7800 u111 111),(R u1 Z389 1)⟩,⟨(R u121 Z1271 121),(R Z5214 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2223,Z5792,Z2223,Z2223⟩,⟨(R u121 Z2979 121),(R Z6931 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z595,Z4368,Z595,Z595⟩,⟨(R u32 Z1406 32),Z5331,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2426 u15 15),Z6094,(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3209,(R Z7172 u64 64),Z3209,Z3209⟩⟩,⟨⟨(R Z755 u111 111),Z4616,(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u32 Z1608 32),(R (R Z5468 u42 42) u106 106),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2690 u60 60),Z6362,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3443,Z7451,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3538,Z7502,(R u65 Z20 65)⟩,⟨Z859,Z4692,Z859,Z859⟩,⟨Z1706,(R Z5525 u102 102),Z1706,Z1706⟩,⟨(R u53 Z2723 53),(R Z6446 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3763,Z7688,(R u65 Z207 65)⟩,⟨(R u86 Z1107 86),(R Z5011 u15 15),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1992,Z5723,Z1992,Z1992⟩,⟨(R u104 Z2895 104),(R Z6702 u111 111),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4108 u15 15),(R Z7851 u64 64),(R u78 Z472 78)⟩,⟨Z1322,(R Z5261 u87 87),Z1322,Z1322⟩,⟨(R u124 Z2276 124),Z5837,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3084 124),Z6997,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨Z640,(R Z4497 u102 102),Z640,Z640⟩,⟨Z1479,(R (R Z5373 u42 42) u106 106),Z1479,Z1479⟩,⟨(R Z2503 u111 111),Z6178,(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨(R u124 Z3302 124),(R Z7262 u111 111),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3593,Z7586,(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,(R (R (R (R Z4927 u15 15) u42 42) u87 87) u106 106),Z935,Z935⟩,⟨Z1789,(R (R Z5550 u42 42) u106 106),Z1789,Z1789⟩,⟨(R u117 Z2744 117),Z6502,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3809,(R Z7740 u64 64),(R Z302 u15 15)⟩,⟨(R u86 Z1126 86),(R Z5030 u15 15),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u104 Z2073 104),(R (R Z5756 u42 42) u106 106),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z2926 57),Z6781,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z532,(R Z4250 u87 87),Z532,Z532⟩,⟨Z1347,(R Z5281 u87 87),Z1347,Z1347⟩,⟨(R Z2342 u111 111),Z5962,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u124 Z3100 124),Z7070,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4557 u42 42) u106 106),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u86 Z1535 86),Z5398,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2602,Z6246,Z2602,Z2602⟩,⟨Z3353,(R Z7391 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3647,Z7639,(R u4 Z145 4)⟩,⟨(R u4 Z978 4),(R Z4947 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1833 4),Z5576,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2781 117),Z6564,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3874,Z7778,(R u4 Z351 4)⟩,⟨(R u32 Z1200 32),(R Z5056 u15 15),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2126 121),(R (R Z5775 u42 42) u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2942 121),(R Z6836 u111 111),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4310,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1381,(R Z5309 u87 87),Z1381,Z1381⟩,⟨Z2402,Z6034,Z2402,Z2402⟩,⟨(R Z3179 u64 64),(R Z7127 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z733,(R (R Z4585 u42 42) u106 106),Z733,Z733⟩,⟨Z1571,(R (R (R Z5444 u42 42) u102 102) u106 106),Z1571,Z1571⟩,⟨Z2658,Z6316,Z2658,Z2658⟩,⟨Z3413,Z7432,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3729,Z7658,(R u68 Z166 68)⟩,⟨(R u68 Z1015 68),(R Z4972 u15 15),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),(R Z5685 u102 102),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2833 117),Z6634,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4055 u15 15) u87 87),(R Z7814 u64 64),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),(R Z5220 u87 87),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2235,Z5798,Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z6937,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4382 u42 42) u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u124 Z1424 124),Z5338,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2461,Z6110,Z2461,Z2461⟩,⟨(R Z3233 u64 64),Z7193,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4632,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1614 32),Z5473,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u124 Z2694 124),Z6382,(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3470,Z7456,Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3488,Z7461,(R u1 Z8 1)⟩,⟨(R u78 Z788 78),Z4656,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z5481,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u124 Z2701 124),(R Z6400 u64 64),(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u68 Z171 68),Z3738,(R Z7666 u64 64),(R u68 Z171 68)⟩,⟨(R u53 Z1039 53),(R (R Z4994 u15 15) u102 102),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1917 117),(R Z5696 u102 102),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2846 117),(R Z6652 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4068 u15 15),(R Z7826 u64 64),(R u65 Z427 65)⟩,⟨Z1300,(R Z5226 u87 87),Z1300,Z1300⟩,⟨(R Z2240 u111 111),Z5809,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6964,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z627 78),Z4400,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1441 u96 96),(R Z5356 u102 102),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6130,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3246,Z7228,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3572,(R Z7530 u64 64),(R u65 Z26 65)⟩,⟨Z888,Z4708,Z888,Z888⟩,⟨(R Z1736 u42 42),Z5535,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2729 53),Z6458,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3786,Z7714,(R u65 Z218 65)⟩,⟨(R u86 Z1115 86),(R (R (R Z5016 u15 15) u42 42) u106 106),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u104 Z2004 104),Z5733,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2903,Z6719,Z2903,Z2903⟩⟩,⟨⟨(R Z515 u15 15),(R Z4198 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1330,(R (R (R Z5268 u42 42) u87 87) u106 106),Z1330,Z1330⟩,⟨Z2295,Z5848,Z2295,Z2295⟩,⟨(R u124 Z3089 124),(R Z7015 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4516 u42 42) u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1497,(R (R Z5380 u42 42) u106 106),Z1497,Z1497⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6202,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3321,(R Z7277 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3614,(R Z7596 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z947,(R (R Z4933 u15 15) u87 87),Z947,Z947⟩,⟨Z1803,Z5557,Z1803,Z1803⟩,⟨(R u117 Z2750 117),(R Z6530 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z328 u87 87),Z3829,(R Z7753 u64 64),(R Z328 u87 87)⟩,⟨Z1137,(R Z5036 u15 15),Z1137,Z1137⟩,⟨(R u104 (R Z2080 u102 102) 104),(R (R Z5762 u42 42) u106 106),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u121 Z2931 121),(R Z6792 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z543,(R (R Z4274 u42 42) u106 106),Z543,Z543⟩,⟨Z1368,(R Z5291 u87 87),Z1368,Z1368⟩,⟨Z2348,Z5982,Z2348,Z2348⟩,⟨Z3105,(R Z7081 u64 64),Z3105,Z3105⟩⟩,⟨⟨(R u78 Z695 78),(R (R Z4565 u42 42) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z5406,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2611,Z6278,Z2611,Z2611⟩,⟨Z3373,Z7413,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3674,Z7644,(R u4 Z155 4)⟩,⟨(R u4 Z987 4),(R Z4957 u15 15),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),(R Z5656 u102 102),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2806,(R Z6590 u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R Z7788 u111 111),(R u68 Z371 68)⟩,⟨Z1235,(R Z5201 u87 87),Z1235,Z1235⟩,⟨Z2196,(R (R Z5782 u42 42) u106 106),Z2196,Z2196⟩,⟨(R u57 Z2951 57),(R Z6877 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4344,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1390,Z5319,Z1390,Z1390⟩,⟨Z2409,Z6054,Z2409,Z2409⟩,⟨Z3199,Z7143,Z3199,Z3199⟩⟩,⟨⟨Z742,Z4596,Z742,Z742⟩,⟨(R (R Z1600 u87 87) u96 96),Z5460,(R (R Z1600 u87 87) u96 96),(R (R Z1600 u87 87) u96 96)⟩,⟨Z2663,(R Z6338 u111 111),Z2663,Z2663⟩,⟨Z3422,(R Z7441 u111 111),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,(R Z7482 u64 64),(R u1 Z12 1)⟩,⟨(R Z809 u96 96),Z4668,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R u1 Z1663 1),Z5490,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u124 Z2706 124),Z6412,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨Z175,Z3750,(R Z7681 u64 64),Z175⟩,⟨(R u117 (R u86 Z1058 86) 117),(R (R (R Z5002 u15 15) u42 42) u106 106),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z1945 u40 40),(R (R Z5709 u42 42) u106 106),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2881 u64 64),(R Z6686 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,(R (R (R Z4082 u15 15) u42 42) u106 106),(R Z7832 u64 64),Z436⟩,⟨Z1311,(R Z5234 u87 87),Z1311,Z1311⟩,⟨(R Z2264 u42 42),Z5821,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3036 121),Z6972,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4416,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1469,(R Z5361 u102 102),Z1469,Z1469⟩,⟨(R u104 Z2494 104),Z6150,(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R Z3261 u111 111),Z7244,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3579,(R Z7563 u64 64),(R u65 Z30 65)⟩,⟨Z899,Z4730,Z899,Z899⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5542 u42 42) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u117 Z2737 117),Z6478,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3794,(R (R Z7731 u64 64) u111 111),(R (R Z249 u14 14) u22 22)⟩,⟨(R u86 Z1119 86),(R Z5021 u15 15),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u104 Z2013 104),Z5738,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u57 Z2914 57),Z6743,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z520,(R Z4219 u87 87),Z520,Z520⟩,⟨Z1336,(R (R (R Z5272 u42 42) u87 87) u106 106),Z1336,Z1336⟩,⟨Z2319,Z5859,Z2319,Z2319⟩,⟨(R u124 Z3093 124),(R Z7033 u64 64),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u78 Z683 78),Z4538,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1501 32),Z5384,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2573,(R Z6222 u111 111),Z2573,Z2573⟩,⟨Z3333,(R Z7289 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3620,(R Z7609 u111 111),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z966 u87 87),(R Z4938 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1815,Z5564,Z1815,Z1815⟩,⟨(R u53 Z2754 53),Z6538,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z333 u87 87),Z3835,(R Z7763 u111 111),(R Z333 u87 87)⟩,⟨Z1151,(R Z5041 u15 15),Z1151,Z1151⟩,⟨(R u57 Z2095 57),(R (R Z5767 u42 42) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2935 121),Z6819,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4284,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R Z5296 u87 87),Z1373,Z1373⟩,⟨Z2362,Z5998,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7107,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4573 u42 42) u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1557 32),Z5414,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2623,Z6298,Z2623,Z2623⟩,⟨Z3380,Z7424,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3683,(R Z7649 u111 111),(R u68 Z159 68)⟩,⟨(R u68 Z1002 68),(R Z4962 u15 15),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1860 68),(R (R (R Z5665 u42 42) u102 102) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2810 53),Z6602,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),Z3883,(R Z7793 u64 64),(R u104 (R u68 Z378 68) 104)⟩,⟨(R u121 Z1265 121),(R Z5211 u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,Z5789,Z2214,Z2214⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6904,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),Z4362,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1395 32),Z5326,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2418,Z6082,Z2418,Z2418⟩,⟨Z3206,(R Z7164 u111 111),Z3206,Z3206⟩⟩,⟨⟨Z752,Z4606,Z752,Z752⟩,⟨(R (R Z1604 u87 87) u96 96),(R (R Z5465 u42 42) u106 106),(R (R Z1604 u87 87) u96 96),(R (R Z1604 u87 87) u96 96)⟩,⟨Z2673,Z6350,Z2673,Z2673⟩,⟨Z3428,Z7448,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R (R Z7487 u64 64) u111 111),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),Z4686,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z5504,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2715,Z6430,Z2715,Z2715⟩⟩,⟨⟨(R u1 Z192 1),Z3759,(R Z7685 u111 111),(R u1 Z192 1)⟩,⟨(R u86 Z1103 86),(R Z5007 u15 15),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R Z1950 u40 40),(R (R Z5716 u42 42) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u104 Z2891 104),(R Z6697 u64 64),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4098 u15 15),(R (R Z7847 u64 64) u111 111),(R Z464 u42 42)⟩,⟨Z1317,(R (R (R Z5258 u42 42) u87 87) u106 106),Z1317,Z1317⟩,⟨(R (R Z2268 u42 42) u60 60),Z5830,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨(R u121 Z3040 121),Z6988,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨Z637,(R (R (R Z4474 u42 42) u102 102) u106 106),Z637,Z637⟩,⟨Z1473,Z5366,Z1473,Z1473⟩,⟨(R u104 Z2498 104),(R Z6166 u64 64),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨(R u124 Z3296 124),(R Z7254 u111 111),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3586,Z7576,(R u65 Z34 65)⟩,⟨Z914,(R (R Z4923 u15 15) u87 87),Z914,Z914⟩,⟨Z1782,(R (R Z5546 u42 42) u106 106),Z1782,Z1782⟩,⟨(R u117 Z2741 117),(R Z6492 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3803,Z7737,(R u86 (R u78 Z262 78) 86)⟩,⟨(R u86 Z1123 86),(R Z5027 u15 15),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u104 Z2064 104),(R (R Z5753 u42 42) u106 106),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2920 57),(R Z6761 u111 111),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z526,(R Z4230 u87 87),Z526,Z526⟩,⟨Z1340,(R Z5277 u87 87),Z1340,Z1340⟩,⟨Z2328,Z5871,Z2328,Z2328⟩,⟨(R u124 Z3097 124),Z7042,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4550,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u86 Z1531 86),Z5395,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2585,Z6234,Z2585,Z2585⟩,⟨Z3341,(R Z7342 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3641,(R (R Z7631 u64 64) u111 111),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z4943 u15 15),Z970,Z970⟩,⟨(R u4 Z1822 4),Z5571,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z6554,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3866,(R (R Z7767 u64 64) u111 111),(R u4 Z340 4)⟩,⟨(R u32 Z1187 32),(R Z5050 u15 15),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2121 121),(R (R Z5772 u42 42) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2939 121),(R Z6828 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4296,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1377,(R Z5305 u87 87),Z1377,Z1377⟩,⟨(R u78 Z2384 78),Z6022,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7115 u111 111),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4582 u42 42) u106 106),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1564,Z5423,Z1564,Z1564⟩,⟨Z2647,Z6310,Z2647,Z2647⟩,⟨Z3386,Z7429,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3725,Z7655,(R u68 Z163 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4969 u15 15) u42 42) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1871,(R (R (R Z5670 u42 42) u102 102) u106 106),Z1871,Z1871⟩,⟨(R u53 Z2820 53),Z6622,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3934 u42 42) u106 106),(R Z7802 u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1274 121),(R Z5215 u87 87),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2224,Z5794,Z2224,Z2224⟩,⟨(R u121 Z2981 121),Z6933,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z599,(R Z4376 u102 102),Z599,Z599⟩,⟨(R Z1418 u60 60),Z5332,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2454,(R Z6098 u64 64),Z2454,Z2454⟩,⟨Z3211,Z7190,Z3211,Z3211⟩⟩,⟨⟨(R Z756 u111 111),Z4624,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u32 Z1609 32),(R (R Z5469 u42 42) u106 106),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2691 u60 60),Z6366,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3445,(R Z7452 u64 64),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3539,Z7508,(R u65 Z21 65)⟩,⟨Z864,Z4696,Z864,Z864⟩,⟨Z1712,(R Z5530 u102 102),Z1712,Z1712⟩,⟨(R u53 Z2724 53),(R Z6448 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3775,(R Z7694 u111 111),(R u65 Z208 65)⟩,⟨(R u86 Z1108 86),(R (R (R Z5012 u15 15) u42 42) u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1995,Z5724,Z1995,Z1995⟩,⟨(R u104 Z2897 104),(R (R Z6706 u64 64) u111 111),(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4116 u15 15),(R (R Z7852 u64 64) u111 111),(R u78 Z478 78)⟩,⟨Z1325,(R Z5263 u87 87),Z1325,Z1325⟩,⟨(R u124 Z2278 124),Z5838,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 Z3085 124),(R Z6998 u111 111),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z641,(R Z4508 u102 102),Z641,Z641⟩,⟨Z1485,(R (R Z5374 u42 42) u106 106),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6182,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨(R u124 Z3307 124),Z7263,(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3594,(R Z7587 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,(R (R Z4928 u15 15) u87 87),Z938,Z938⟩,⟨Z1790,Z5551,Z1790,Z1790⟩,⟨(R u117 Z2745 117),Z6506,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3823,(R Z7747 u64 64),(R Z303 u15 15)⟩,⟨(R u86 Z1127 86),(R Z5031 u15 15),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u104 Z2076 104),(R (R Z5757 u42 42) u106 106),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u57 Z2927 57),Z6782,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z535,(R Z4252 u87 87),Z535,Z535⟩,⟨Z1349,(R Z5283 u87 87),Z1349,Z1349⟩,⟨(R Z2344 u111 111),Z5966,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨(R u124 Z3101 124),Z7071,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4560 u42 42) u106 106),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u78 Z1536 78),Z5399,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2607,Z6254,Z2607,Z2607⟩,⟨Z3355,(R Z7394 u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3649,(R Z7640 u111 111),(R u4 Z147 4)⟩,⟨(R u4 Z980 4),(R Z4950 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1834 4),Z5582,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6566 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R Z7779 u111 111),(R u68 Z361 68)⟩,⟨(R u32 Z1202 32),(R Z5193 u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2128 121),(R (R Z5777 u42 42) u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2943 121),(R Z6838 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4312,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1384,(R Z5312 u87 87),Z1384,Z1384⟩,⟨Z2403,Z6038,Z2403,Z2403⟩,⟨(R Z3180 u64 64),Z7128,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z734,(R (R Z4586 u42 42) u106 106),Z734,Z734⟩,⟨Z1591,(R Z5450 u102 102),Z1591,Z1591⟩,⟨Z2659,Z6318,Z2659,Z2659⟩,⟨Z3415,(R Z7433 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3730,(R Z7659 u64 64),(R u68 Z167 68)⟩,⟨(R u68 Z1016 68),(R Z4975 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1909 117),(R Z5686 u102 102),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2834 117),Z6638,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4056 u15 15) u87 87),(R Z7815 u111 111),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5221 u87 87),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2236 u111 111),Z5800,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u57 Z3012 57),Z6942,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4384 u42 42) u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u124 Z1429 124),Z5339,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2467,Z6114,Z2467,Z2467⟩,⟨(R Z3234 u64 64),Z7197,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),Z4636,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1617 32),Z5474,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2696,Z6386,Z2696,Z2696⟩,⟨Z3471,Z7457,Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3489,Z7466,(R u1 Z9 1)⟩,⟨Z791,Z4658,Z791,Z791⟩,⟨(R (R u32 Z1629 32) u64 64),Z5483,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u124 Z2703 124),Z6402,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3739,Z7669,(R u68 Z172 68)⟩,⟨(R u53 Z1041 53),(R (R Z4995 u15 15) u102 102),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z1919 u102 102),(R Z5700 u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2857 u87 87),Z6674,(R Z2857 u87 87),(R Z2857 u87 87)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4076 u15 15) u102 102),(R Z7827 u111 111),(R u65 Z428 65)⟩,⟨Z1302,(R Z5228 u87 87),Z1302,Z1302⟩,⟨(R Z2241 u111 111),Z5812,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6967,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z628 78),Z4402,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1447,(R Z5357 u102 102),Z1447,Z1447⟩,⟨(R u104 Z2491 104),Z6134,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨(R Z3258 u111 111),Z7234,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3574,(R Z7538 u64 64),(R u65 Z27 65)⟩,⟨(R Z890 u22 22),Z4716,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R Z1738 u42 42),Z5538,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2732 53),Z6462,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3787,(R Z7727 u111 111),(R u65 Z219 65)⟩,⟨(R u86 Z1116 86),(R (R (R Z5017 u15 15) u42 42) u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u104 Z2007 104),Z5734,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 Z2904 104),(R Z6730 u64 64),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨Z517,(R Z4200 u87 87),Z517,Z517⟩,⟨Z1331,(R (R (R Z5269 u42 42) u87 87) u106 106),Z1331,Z1331⟩,⟨Z2299,Z5852,Z2299,Z2299⟩,⟨(R u124 Z3090 124),(R Z7021 u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u78 Z680 78),Z4524,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1498,(R (R Z5381 u42 42) u106 106),Z1498,Z1498⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6206,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3323,Z7283,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3615,Z7597,(R u68 (R u65 Z65 65) 68)⟩,⟨Z952,(R (R Z4935 u15 15) u87 87),Z952,Z952⟩,⟨Z1808,Z5558,Z1808,Z1808⟩,⟨(R u117 Z2751 117),(R Z6532 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z329,Z3830,Z7759,Z329⟩,⟨Z1143,(R Z5037 u15 15),Z1143,Z1143⟩,⟨(R u104 Z2081 104),(R (R Z5763 u42 42) u106 106),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z2932 121),Z6796,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z544,(R (R Z4275 u42 42) u106 106),Z544,Z544⟩,⟨Z1369,(R Z5292 u87 87),Z1369,Z1369⟩,⟨Z2350,Z5986,Z2350,Z2350⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7085,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4567 u42 42) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1553,Z5407,Z1553,Z1553⟩,⟨Z2613,(R Z6282 u111 111),Z2613,Z2613⟩,⟨Z3375,Z7414,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3675,Z7645,(R u4 Z156 4)⟩,⟨(R u4 Z989 4),(R Z4958 u15 15),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),(R Z5661 u102 102),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2807 53),Z6594,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3880,Z7789,(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R Z5206 u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R (R Z5784 u42 42) u106 106),Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z6880 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4346,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1391,Z5320,Z1391,Z1391⟩,⟨Z2412,Z6058,Z2412,Z2412⟩,⟨Z3200,(R Z7144 u64 64),Z3200,Z3200⟩⟩,⟨⟨Z743,Z4600,Z743,Z743⟩,⟨(R (R Z1601 u87 87) u96 96),Z5462,(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨Z2665,Z6342,Z2665,Z2665⟩,⟨Z3424,(R Z7443 u64 64),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3498,(R Z7483 u111 111),(R u1 Z13 1)⟩,⟨(R u1 Z814 1),Z4672,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),Z5493,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u124 Z2707 124),Z6414,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R Z7682 u111 111),(R u1 Z176 1)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5003 u15 15),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z1946 u40 40),(R (R Z5710 u42 42) u106 106),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z6688 u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩⟩,⟨⟨Z440,(R (R (R Z4084 u15 15) u42 42) u106 106),(R Z7843 u111 111),Z440⟩,⟨Z1313,(R (R (R (R Z5248 u42 42) u87 87) u102 102) u106 106),Z1313,Z1313⟩,⟨(R (R Z2265 u42 42) u60 60),Z5822,(R (R Z2265 u42 42) u60 60),(R (R Z2265 u42 42) u60 60)⟩,⟨(R u121 Z3037 121),Z6978,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z633 78),Z4418,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1470,(R Z5362 u102 102),Z1470,Z1470⟩,⟨(R u104 Z2495 104),Z6154,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R Z3263 u111 111),Z7248,(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3581,Z7567,(R u65 Z31 65)⟩,⟨(R u86 Z901 86),Z4732,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5543 u42 42) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u117 Z2738 117),(R Z6482 u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3795,Z7733,(R Z250 u14 14)⟩,⟨(R u86 Z1120 86),(R Z5022 u15 15),(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2029 u111 111),Z5743,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2916 57),(R Z6745 u111 111),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z522,(R Z4220 u87 87),Z522,Z522⟩,⟨Z1337,(R (R (R Z5273 u42 42) u87 87) u106 106),Z1337,Z1337⟩,⟨Z2320,Z5862,Z2320,Z2320⟩,⟨(R u124 Z3094 124),(R (R Z7035 u64 64) u111 111),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4540,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1504 32),Z5389,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2576,Z6226,Z2576,Z2576⟩,⟨Z3335,(R (R Z7291 u64 64) u111 111),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3632,(R Z7624 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z967,(R (R Z4940 u15 15) u102 102),Z967,Z967⟩,⟨Z1816,Z5565,Z1816,Z1816⟩,⟨(R u53 Z2755 53),Z6542,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,Z3837,Z7764,Z334⟩,⟨Z1153,(R Z5042 u15 15),Z1153,Z1153⟩,⟨(R u57 Z2099 57),(R (R Z5768 u42 42) u106 106),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2936 121),Z6820,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4288,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1374,(R Z5297 u87 87),Z1374,Z1374⟩,⟨(R (R Z2370 u14 14) u42 42),Z6002,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7108,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4574 u42 42) u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 Z1558 32),Z5417,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2634,Z6302,Z2634,Z2634⟩,⟨Z3382,Z7425,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3684,Z7650,(R u68 Z160 68)⟩,⟨(R u68 Z1004 68),(R Z4965 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 (R u68 Z1862 68) 104),(R (R (R Z5666 u42 42) u102 102) u106 106),(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u53 Z2817 53),Z6610,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),Z3884,(R (R Z7795 u64 64) u111 111),(R u104 (R u68 Z379 68) 104)⟩,⟨(R u121 Z1268 121),(R (R (R Z5212 u42 42) u87 87) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2217,Z5790,Z2217,Z2217⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6910,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z590 68),Z4364,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1400 32),Z5329,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2423 u15 15),Z6086,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3207,(R Z7167 u111 111),Z3207,Z3207⟩⟩,⟨⟨(R Z753 u111 111),Z4608,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R Z1605 u87 87),(R (R Z5466 u42 42) u106 106),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2679,Z6354,Z2679,Z2679⟩,⟨Z3430,Z7449,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,Z7492,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),Z4688,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z5508,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R Z6438 u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3761,(R (R Z7686 u64 64) u111 111),(R u65 Z202 65)⟩,⟨(R u86 Z1104 86),(R Z5008 u15 15),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1977,Z5717,Z1977,Z1977⟩,⟨(R u104 Z2893 104),(R Z6698 u64 64),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4104 u15 15),(R Z7849 u111 111),(R (R Z466 u14 14) u42 42)⟩,⟨Z1319,(R Z5259 u87 87),Z1319,Z1319⟩,⟨Z2273,Z5831,Z2273,Z2273⟩,⟨(R u121 Z3041 121),(R Z6991 u64 64),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨Z638,(R (R (R Z4476 u42 42) u102 102) u106 106),Z638,Z638⟩,⟨Z1474,Z5371,Z1474,Z1474⟩,⟨Z2499,Z6170,Z2499,Z2499⟩,⟨Z3298,(R Z7256 u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R Z7577 u64 64),Z35⟩,⟨Z917,(R (R (R Z4925 u15 15) u87 87) u102 102),Z917,Z917⟩,⟨Z1787,(R (R Z5547 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u117 Z2742 117),Z6494,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3806,(R Z7738 u111 111),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u86 Z1124 86),(R Z5028 u15 15),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u104 Z2065 104),(R (R Z5754 u42 42) u106 106),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2921 57),Z6767,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z529,(R Z4234 u87 87),Z529,Z529⟩,⟨Z1341,(R Z5278 u87 87),Z1341,Z1341⟩,⟨Z2330,Z5954,Z2330,Z2330⟩,⟨(R u124 Z3098 124),Z7048,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z688 78),(R (R Z4553 u42 42) u106 106),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1532 78),Z5396,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2598,Z6238,Z2598,Z2598⟩,⟨Z3351,(R Z7350 u111 111),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3642,Z7633,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z4944 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1827 4),Z5572,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2761 53),(R Z6558 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3868,(R Z7768 u64 64),(R u4 Z345 4)⟩,⟨(R u32 Z1190 32),(R Z5052 u15 15),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u121 Z2123 121),(R (R Z5773 u42 42) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2940 121),Z6829,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4306,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1378,(R Z5306 u87 87),Z1378,Z1378⟩,⟨(R u78 Z2390 78),(R Z6028 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3158,(R Z7117 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4583 u42 42) u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1566,Z5424,Z1566,Z1566⟩,⟨Z2648,Z6312,Z2648,Z2648⟩,⟨Z3390,Z7430,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3726,Z7656,(R u68 Z164 68)⟩,⟨(R u68 Z1012 68),(R Z4970 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1874 53),(R (R (R Z5671 u42 42) u102 102) u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2821 53),(R Z6626 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z3935 u42 42) u106 106),(R Z7809 u111 111),(R u1 Z396 1)⟩,⟨(R u121 Z1276 121),(R Z5217 u87 87),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2225,Z5795,Z2225,Z2225⟩,⟨Z2999,Z6934,Z2999,Z2999⟩⟩,⟨⟨Z618,Z4378,Z618,Z618⟩,⟨Z1422,Z5333,Z1422,Z1422⟩,⟨Z2455,(R Z6100 u64 64),Z2455,Z2455⟩,⟨Z3231,Z7191,Z3231,Z3231⟩⟩,⟨⟨(R Z757 u111 111),Z4626,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u32 Z1611 32),(R (R Z5471 u42 42) u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2692 u60 60),Z6370,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3446,Z7453,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3540,(R Z7511 u64 64),(R u65 Z22 65)⟩,⟨Z879,Z4702,Z879,Z879⟩,⟨Z1718,(R Z5531 u102 102),Z1718,Z1718⟩,⟨(R u53 Z2725 53),Z6450,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3778,(R Z7696 u64 64),(R u65 Z212 65)⟩,⟨(R u86 Z1110 86),(R (R (R Z5013 u15 15) u42 42) u106 106),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z1998 u40 40),Z5725,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u104 Z2899 104),(R Z6710 u64 64),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4190 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1326,(R Z5264 u87 87),Z1326,Z1326⟩,⟨(R u124 Z2285 124),Z5843,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3086 124),(R Z7000 u64 64),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z644,(R Z4509 u102 102),Z644,Z644⟩,⟨Z1487,(R (R Z5375 u42 42) u106 106),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6186,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R Z3314 u96 96),(R Z7264 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3595,Z7588,(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,(R (R Z4929 u15 15) u87 87),Z940,Z940⟩,⟨Z1796,Z5552,Z1796,Z1796⟩,⟨(R u117 Z2747 117),Z6518,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3826,Z7749,(R Z306 u15 15)⟩,⟨(R u86 Z1128 86),(R Z5032 u15 15),(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R (R Z5759 u42 42) u106 106),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u57 Z2928 57),Z6783,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z538,Z4258,Z538,Z538⟩,⟨Z1358,(R Z5285 u87 87),Z1358,Z1358⟩,⟨(R Z2345 u111 111),Z5970,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨(R u124 Z3102 124),Z7072,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4561 u42 42) u106 106),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z5401,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2608,Z6258,Z2608,Z2608⟩,⟨Z3357,(R (R Z7396 u64 64) u111 111),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3651,Z7641,(R u4 Z152 4)⟩,⟨(R u4 Z982 4),(R Z4951 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1838 4),Z5583,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2784 117),(R Z6568 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,Z7780,(R u68 Z365 68)⟩,⟨(R u86 Z1221 86),(R (R Z5196 u87 87) u102 102),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R Z2131 u106 106),(R (R Z5778 u42 42) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2944 121),Z6839,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4314,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1386,Z5313,Z1386,Z1386⟩,⟨Z2404,Z6042,Z2404,Z2404⟩,⟨(R Z3181 u64 64),(R Z7136 u64 64),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z736,(R (R Z4587 u42 42) u106 106),Z736,Z736⟩,⟨Z1592,(R Z5452 u102 102),Z1592,Z1592⟩,⟨Z2660,Z6322,Z2660,Z2660⟩,⟨Z3417,Z7434,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3732,Z7660,(R u68 Z168 68)⟩,⟨Z1023,(R Z4977 u15 15),Z1023,Z1023⟩,⟨(R u117 Z1911 117),(R Z5688 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2835 117),(R Z6642 u111 111),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4058 u15 15),(R Z7817 u64 64),(R u65 Z421 65)⟩,⟨Z1282,(R (R Z5223 u87 87) u102 102),Z1282,Z1282⟩,⟨(R Z2237 u111 111),Z5801,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u57 Z3013 57),(R Z6945 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4386,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u124 Z1430 124),(R Z5352 u102 102),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6118,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨(R Z3235 u64 64),(R Z7201 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4644,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u32 Z1618 32),Z5476,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u124 Z2697 124),(R Z6390 u111 111),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3472,(R Z7458 u111 111),Z3472,Z3472⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3491,Z7470,(R u1 Z10 1)⟩,⟨(R u78 Z797 78),Z4660,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5486,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2704,Z6406,Z2704,Z2704⟩⟩,⟨⟨(R u68 Z173 68),Z3741,Z7671,(R u68 Z173 68)⟩,⟨(R u53 Z1043 53),(R (R Z4998 u15 15) u102 102),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1929,(R Z5707 u102 102),Z1929,Z1929⟩,⟨Z2859,(R Z6678 u111 111),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z430 65),(R Z4080 u15 15),(R Z7829 u64 64),(R u65 Z430 65)⟩,⟨Z1305,(R Z5231 u87 87),Z1305,Z1305⟩,⟨Z2242,Z5817,Z2242,Z2242⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z6970 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z629 78),Z4404,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1450,(R Z5358 u102 102),Z1450,Z1450⟩,⟨Z2492,Z6138,Z2492,Z2492⟩,⟨Z3259,(R Z7235 u111 111),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3575,(R Z7545 u64 64),(R u65 Z28 65)⟩,⟨(R u86 Z895 86),Z4718,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5540,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2735 53),Z6466,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z225,Z3789,Z7728,Z225⟩,⟨(R u86 Z1117 86),(R (R (R Z5019 u15 15) u42 42) u106 106),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u104 Z2009 104),Z5736,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2905 104),Z6734,(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4214 u42 42) u87 87) u106 106),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1334,(R (R (R Z5270 u42 42) u87 87) u106 106),Z1334,Z1334⟩,⟨Z2316,Z5855,Z2316,Z2316⟩,⟨(R u124 Z3091 124),(R Z7030 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u78 Z681 78),Z4528,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1499,Z5382,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6214,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3327,(R Z7284 u111 111),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3617,Z7601,(R u4 (R u1 Z89 1) 4)⟩,⟨Z958,(R (R Z4936 u15 15) u87 87),Z958,Z958⟩,⟨Z1813,Z5559,Z1813,Z1813⟩,⟨(R u117 Z2752 117),Z6534,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z330 u87 87),Z3831,(R Z7760 u111 111),(R Z330 u87 87)⟩,⟨Z1146,(R Z5038 u15 15),Z1146,Z1146⟩,⟨(R u104 (R Z2082 u102 102) 104),(R (R Z5764 u42 42) u106 106),(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u121 Z2933 121),(R Z6805 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z546,(R (R Z4276 u42 42) u106 106),Z546,Z546⟩,⟨Z1370,(R Z5293 u87 87),Z1370,Z1370⟩,⟨Z2351,Z5990,Z2351,Z2351⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7087,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4568 u42 42) u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1554 32),Z5411,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2618,Z6286,Z2618,Z2618⟩,⟨Z3376,(R Z7422 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3677,Z7647,(R u4 Z157 4)⟩,⟨(R u4 Z990 4),(R Z4960 u15 15),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R (R (R Z5663 u42 42) u102 102) u106 106),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u53 Z2808 53),(R Z6598 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z3881,(R Z7790 u64 64),(R u104 (R u68 Z373 68) 104)⟩,⟨(R u57 Z1242 57),(R Z5207 u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R (R Z5785 u42 42) u106 106),Z2207,Z2207⟩,⟨(R u57 Z2955 57),(R (R Z6882 u64 64) u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4350,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1393,Z5322,Z1393,Z1393⟩,⟨Z2413,Z6070,Z2413,Z2413⟩,⟨Z3203,(R Z7151 u64 64),Z3203,Z3203⟩⟩,⟨⟨Z745,Z4602,Z745,Z745⟩,⟨(R Z1602 u96 96),Z5463,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2666,(R Z6346 u64 64),Z2666,Z2666⟩,⟨Z3425,Z7444,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3501,Z7484,(R u1 Z14 1)⟩,⟨Z833,Z4674,Z833,Z833⟩,⟨(R u65 Z1692 65),Z5494,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u124 Z2709 124),Z6418,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u1 Z180 1),Z3757,Z7683,(R u1 Z180 1)⟩,⟨(R u117 Z1067 117),(R Z5004 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1948 u40 40),(R (R Z5713 u42 42) u106 106),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z6690 u111 111),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4088 u15 15),(R Z7845 u64 64),(R Z461 u14 14)⟩,⟨Z1315,(R (R Z5256 u87 87) u102 102),Z1315,Z1315⟩,⟨(R (R Z2266 u42 42) u60 60),Z5823,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨(R u121 Z3038 121),Z6980,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4420,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1471,(R (R Z5363 u42 42) u106 106),Z1471,Z1471⟩,⟨Z2496,(R Z6158 u111 111),Z2496,Z2496⟩,⟨(R u124 Z3291 124),Z7250,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3583,Z7568,(R u65 Z32 65)⟩,⟨(R u86 Z903 86),(R (R Z4921 u15 15) u87 87),(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1765,(R (R Z5544 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u117 Z2739 117),Z6486,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3799,Z7734,(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1121 86),(R Z5024 u15 15),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u104 Z2061 104),Z5745,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2917 57),Z6749,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z523,(R Z4224 u87 87),Z523,Z523⟩,⟨Z1338,(R (R (R Z5275 u42 42) u87 87) u106 106),Z1338,Z1338⟩,⟨Z2321,Z5864,Z2321,Z2321⟩,⟨(R u124 Z3095 124),(R Z7036 u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u78 Z685 78),Z4546,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1507,Z5390,Z1507,Z1507⟩,⟨Z2581,(R Z6230 u64 64),Z2581,Z2581⟩,⟨Z3337,(R Z7306 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3633,(R Z7627 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z968 u87 87),(R Z4941 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z1817,Z5568,Z1817,Z1817⟩,⟨(R u53 Z2756 53),Z6544,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3854,(R Z7765 u64 64),(R u4 Z335 4)⟩,⟨Z1155,(R Z5047 u15 15),Z1155,Z1155⟩,⟨(R u57 Z2100 57),(R (R Z5769 u42 42) u106 106),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2937 121),Z6825,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4290,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1375,(R Z5298 u87 87),Z1375,Z1375⟩,⟨Z2377,Z6014,Z2377,Z2377⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7109,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4575 u42 42) u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u32 Z1560 32),Z5420,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2635,Z6304,Z2635,Z2635⟩,⟨Z3384,Z7426,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3686,(R Z7651 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1006 68),(R (R Z4967 u15 15) u102 102),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R (R (R Z5667 u42 42) u102 102) u106 106),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2818 53),Z6614,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,Z3885,(R Z7796 u64 64),Z387⟩,⟨(R u121 Z1270 121),(R Z5213 u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2219,Z5791,Z2219,Z2219⟩,⟨(R u121 Z2977 121),(R Z6916 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4366,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1405 32),(R (R Z5330 u42 42) u106 106),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2425 u15 15),(R Z6090 u111 111),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3208,(R Z7169 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R Z754 u111 111),Z4614,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u32 Z1607 32),(R (R Z5467 u42 42) u106 106),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R Z2688 u60 60),Z6358,(R Z2688 u60 60),(R Z2688 u60 60)⟩,⟨Z3441,(R Z7450 u111 111),Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,Z7499,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4690,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R (R Z5522 u42 42) u102 102) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),Z6442,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3762,(R Z7687 u64 64),(R u65 Z206 65)⟩,⟨(R u86 Z1105 86),(R Z5010 u15 15),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1990,Z5718,Z1990,Z1990⟩,⟨Z2894,(R Z6700 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u78 Z467 78),(R Z4106 u15 15),(R (R Z7850 u64 64) u111 111),(R u78 Z467 78)⟩,⟨Z1320,(R Z5260 u87 87),Z1320,Z1320⟩,⟨(R u124 Z2274 124),Z5833,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3083 124),Z6992,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z639,(R Z4484 u102 102),Z639,Z639⟩,⟨Z1476,Z5372,Z1476,Z1476⟩,⟨(R u104 Z2500 104),Z6174,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u124 Z3301 124),Z7261,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3591,Z7579,(R u4 (R u1 Z36 1) 4)⟩,⟨Z928,(R (R Z4926 u15 15) u87 87),Z928,Z928⟩,⟨Z1788,(R (R Z5549 u42 42) u106 106),Z1788,Z1788⟩,⟨(R u117 Z2743 117),Z6498,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z281,Z3808,Z7739,Z281⟩,⟨(R u86 Z1125 86),(R Z5029 u15 15),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u104 Z2066 104),(R (R Z5755 u42 42) u106 106),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2922 57),Z6780,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z531,(R Z4248 u87 87),Z531,Z531⟩,⟨Z1346,(R Z5280 u87 87),Z1346,Z1346⟩,⟨Z2339,Z5958,Z2339,Z2339⟩,⟨(R u124 Z3099 124),(R Z7052 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4556 u42 42) u106 106),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5397,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2601,Z6242,Z2601,Z2601⟩,⟨Z3352,(R Z7361 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3644,Z7634,(R u4 Z144 4)⟩,⟨(R u4 Z976 4),(R Z4946 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1828 4),Z5575,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2780 117),Z6562,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3873,(R Z7775 u64 64),(R u4 Z346 4)⟩,⟨(R u32 Z1191 32),(R Z5053 u15 15),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2125 121),(R (R Z5774 u42 42) u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2941 121),Z6835,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4308,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1379,(R Z5308 u87 87),Z1379,Z1379⟩,⟨(R (R Z2395 u102 102) u106 106),Z6030,(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3175,Z7124,Z3175,Z3175⟩⟩,⟨⟨Z732,(R (R Z4584 u42 42) u106 106),Z732,Z732⟩,⟨Z1568,Z5429,Z1568,Z1568⟩,⟨Z2649,Z6314,Z2649,Z2649⟩,⟨Z3412,(R Z7431 u111 111),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3727,(R Z7657 u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R Z4971 u15 15),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),(R Z5675 u102 102),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2822 53),(R Z6628 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4054 u15 15) u87 87),(R Z7812 u111 111),(R u1 Z398 1)⟩,⟨(R u121 Z1277 121),(R Z5218 u87 87),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z5797,Z2230,Z2230⟩,⟨(R u57 Z3010 57),Z6936,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z619,(R (R Z4381 u42 42) u106 106),Z619,Z619⟩,⟨Z1423,Z5334,Z1423,Z1423⟩,⟨Z2458,Z6102,Z2458,Z2458⟩,⟨(R Z3232 u64 64),Z7192,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z758,Z4628,Z758,Z758⟩,⟨(R u32 Z1612 32),(R (R Z5472 u42 42) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2693,Z6374,Z2693,Z2693⟩,⟨Z3469,Z7454,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z7522,(R u65 Z24 65)⟩,⟨(R Z885 u22 22),Z4704,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1724,(R (R Z5532 u42 42) u106 106),Z1724,Z1724⟩,⟨(R u53 Z2726 53),Z6454,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3780,(R Z7702 u111 111),(R u65 Z213 65)⟩,⟨(R u86 Z1113 86),(R (R (R Z5014 u15 15) u42 42) u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2000 u40 40),Z5730,(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u104 Z2901 104),(R Z6712 u64 64),(R u104 Z2901 104),(R u104 Z2901 104)⟩⟩,⟨⟨Z493,(R Z4194 u87 87),Z493,Z493⟩,⟨Z1328,(R Z5266 u87 87),Z1328,Z1328⟩,⟨(R u124 Z2287 124),Z5845,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 Z3087 124),Z7005,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z645,(R Z4510 u102 102),Z645,Z645⟩,⟨Z1495,(R (R Z5376 u42 42) u106 106),Z1495,Z1495⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6194,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3317,(R Z7269 u111 111),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3596,Z7593,(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R (R Z4931 u15 15) u87 87),Z941,Z941⟩,⟨Z1797,Z5553,Z1797,Z1797⟩,⟨(R u117 Z2748 117),(R Z6522 u111 111),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z307 u15 15),Z3827,Z7750,(R Z307 u15 15)⟩,⟨Z1134,(R Z5034 u15 15),Z1134,Z1134⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5760 u42 42) u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u57 Z2929 57),Z6784,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z540,Z4260,Z540,Z540⟩,⟨Z1363,(R Z5287 u87 87),Z1363,Z1363⟩,⟨Z2346,Z5974,Z2346,Z2346⟩,⟨(R u124 Z3103 124),Z7073,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4563 u42 42) u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u86 Z1544 86),Z5402,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2609,Z6262,Z2609,Z2609⟩,⟨Z3359,(R Z7410 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3671,(R Z7642 u64 64),(R u4 Z153 4)⟩,⟨(R u4 Z984 4),(R Z4952 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1848 68),Z5586,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6570,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R Z7781 u64 64),(R u68 Z366 68)⟩,⟨(R u86 Z1224 86),(R (R (R Z5198 u42 42) u87 87) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2189,(R (R Z5779 u42 42) u106 106),Z2189,Z2189⟩,⟨(R u121 Z2945 121),(R Z6847 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4324 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1387,(R Z5315 u102 102),Z1387,Z1387⟩,⟨Z2406,Z6046,Z2406,Z2406⟩,⟨(R Z3182 u64 64),Z7141,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z737,(R (R Z4588 u42 42) u106 106),Z737,Z737⟩,⟨Z1595,(R (R Z5454 u42 42) u106 106),Z1595,Z1595⟩,⟨Z2661,Z6330,Z2661,Z2661⟩,⟨Z3418,Z7435,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3733,(R Z7664 u111 111),(R u68 Z169 68)⟩,⟨(R u53 Z1036 53),(R Z4978 u15 15),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u117 Z1913 117),(R Z5691 u102 102),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2843 117),Z6646,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4060 u15 15),Z7823,(R u65 Z422 65)⟩,⟨Z1288,(R Z5224 u87 87),Z1288,Z1288⟩,⟨(R Z2238 u111 111),Z5802,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u57 Z3014 57),(R Z6958 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4394,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u124 Z1435 124),(R (R (R Z5353 u42 42) u102 102) u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2477 u64 64),Z6122,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3237,Z7220,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z785 78),Z4650,(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1620 32),Z5477,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2699,Z6394,Z2699,Z2699⟩,⟨Z3477,Z7459,Z3477,Z3477⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40659 ok40659)
