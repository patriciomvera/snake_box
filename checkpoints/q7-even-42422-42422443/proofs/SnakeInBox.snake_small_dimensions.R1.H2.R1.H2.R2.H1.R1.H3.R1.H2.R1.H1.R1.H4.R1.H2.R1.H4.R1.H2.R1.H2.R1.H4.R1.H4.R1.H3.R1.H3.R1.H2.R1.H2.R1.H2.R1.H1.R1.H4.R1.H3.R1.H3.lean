import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s33063 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506497) (lf 90117) (lf 90117)) (node (lf 2751782949) (lf 1144040758250029158) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 9371972927815693402198) (lf 56630687948871) (lf 56630687948871)) (node (lf 892971) (lf 1153009474932572172) (lf 892971) (lf 892971))) (node (node (lf 7379454317793767374980) (lf 3391851) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 16040468647) (lf 1144008871808598060) (lf 16040468647) (lf 16040468647)) (node (lf 130306155323589) (lf 1022398488668962828) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507192074417) (lf 8560226080294565445652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12013756563) (lf 1144008872412823596) (lf 12013756563) (lf 12013756563)) (node (lf 134702859460773) (lf 9298239976024551850036) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311441748119) (lf 1044959918186889238) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783975) (lf 999902482107170848) (lf 17114783975) (lf 17114783975))) (node (node (lf 1319053) (lf 138547525812302) (lf 1319053) (lf 1319053)) (node (lf 68723570810925) (lf 963882478497087564) (lf 68723570810925) (lf 68723570810925)) (node (lf 827491) (lf 140749300523056) (lf 827491) (lf 827491)) (node (lf 3178761) (lf 999917876880801848) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335431) (lf 3440975) (lf 1335431) (lf 1335431)) (node (lf 15637749925) (lf 8412526040109193527340) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 9298185953719744233562) (lf 5436416069) (lf 5436416069)) (node (lf 1958059) (lf 7969669057857863204878) (lf 1958059) (lf 1958059))) (node (node (lf 42334217674763) (lf 3252619) (lf 42334217674763) (lf 42334217674763)) (node (lf 3288702993) (lf 8043618184630142189620) (lf 3288702993) (lf 3288702993)) (node (lf 53331750412365) (lf 1044959917515800588) (lf 53331750412365) (lf 53331750412365)) (node (lf 9445818463007429755056) (lf 1153009475603660822) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1677910037) (lf 1144013270325116980) (lf 1677910037) (lf 1677910037)) (node (lf 12819259559) (lf 102261024473146) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061472918) (lf 1022408385615937568) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1007707) (lf 1153018272636338212) (lf 1007707) (lf 1007707))) (node (node (lf 4228046863) (lf 119853210615815) (lf 4228046863) (lf 4228046863)) (node (lf 1040447) (lf 8486529206778466173004) (lf 1040447) (lf 1040447)) (node (lf 134705812644005) (lf 891816086956720188) (lf 134705812644005) (lf 134705812644005)) (node (lf 3227925) (lf 1153040264479834172) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1613957) (lf 3277145) (lf 1613957) (lf 1613957)) (node (lf 1417261) (lf 918828887218683948) (lf 1417261) (lf 1417261)) (node (lf 8560262142083443769540) (lf 1144039658134208608) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 8389500973) (lf 1153009475066789902) (lf 8389500973) (lf 8389500973))) (node (node (lf 1187857) (lf 3359103) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 98962489589812) (lf 3557187619) (lf 3557187619)) (node (lf 132505178579089) (lf 1022435872199081998) (lf 132505178579089) (lf 132505178579089)) (node (lf 2007219) (lf 7969714100451206758426) (lf 2007219) (lf 2007219))) (node (node (lf 14563877013) (lf 1144016568389681159) (lf 14563877013) (lf 14563877013)) (node (lf 8120639529) (lf 8486484160886587736122) (lf 8120639529) (lf 8120639529)) (node (lf 119311374549144) (lf 1022413883442593828) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249050813) (lf 1153022670817132582) (lf 17249050813) (lf 17249050813))) (node (node (lf 8338730055520019054755) (lf 126452897726560) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1441185969646010416) (lf 119853210615886) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394278) (lf 138003609010238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 8560262135479863541828) (lf 3211559) (lf 3211559)))) (node (node (node (lf 598057) (lf 3375461) (lf 598057) (lf 598057)) (node (lf 130304007577765) (lf 1144008871808450604) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535388921925) (lf 9298240002412830916708) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735143) (lf 1153040261392826382) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456909) (lf 981879285692973100) (lf 11879456909) (lf 11879456909)) (node (lf 33538930286613) (lf 9371927873127721943092) (lf 33538930286613) (lf 33538930286613)) (node (lf 14698569875) (lf 1022435872601735188) (lf 14698569875) (lf 14698569875)) (node (lf 8389566565) (lf 140752387784730) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698373275) (lf 112159246712908) (lf 14698373275) (lf 14698373275)) (node (lf 94905178124557991190806554) (lf 1035930176930496570) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1794253) (lf 1022424878693253158) (lf 1794253) (lf 1794253)) (node (lf 141304291885296) (lf 1153030368069730352) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 125906229502117) (lf 125353252028516) (lf 125906229502117) (lf 125906229502117)) (node (lf 6778560579) (lf 1144046255204073550) (lf 6778560579) (lf 6778560579)) (node (lf 108807751456828358694338600) (lf 1022435876628267088) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178809) (lf 1153049062452035672) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 155659) (lf 3227973) (lf 155659) (lf 155659)) (node (lf 3288670245) (lf 1144046255204073477) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 1135024762164019286) (lf 127008023060679) (lf 127008023060679)) (node (lf 909355) (lf 1153018271025725452) (lf 909355) (lf 909355))) (node (node (lf 5033271307) (lf 3285391) (lf 5033271307) (lf 5033271307)) (node (lf 12819194023) (lf 9298185928430976794668) (lf 12819194023) (lf 12819194023)) (node (lf 13758931085) (lf 1022407284762116108) (lf 13758931085) (lf 13758931085)) (node (lf 141303419347153) (lf 6936669408524805292054) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3556941843) (lf 981883683873701940) (lf 3556941843) (lf 3556941843)) (node (lf 9002857885867424759972) (lf 9372080995515052818484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119311441649815) (lf 1022408385213284378) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023655) (lf 7969849211738563002400) (lf 2023655) (lf 2023655))) (node (node (lf 1548437) (lf 981902375571374166) (lf 1548437) (lf 1548437)) (node (lf 139100906021045) (lf 8412697194487219961932) (lf 139100906021045) (lf 139100906021045)) (node (lf 1876195) (lf 1022421581366280248) (lf 1876195) (lf 1876195)) (node (lf 3293449) (lf 7231979464182001549372) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 1400875) (lf 9371756731943835041836) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 9298194960918998990938) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 6936669404126758780942) (lf 2056363) (lf 2056363))) (node (node (lf 9887797121270128132100) (lf 3449251) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 7583703057) (lf 9297996781644673400884) (lf 7583703057) (lf 7583703057)) (node (lf 62127843434569) (lf 1022401787338113038) (lf 62127843434569) (lf 62127843434569)) (node (lf 1007735) (lf 1153024868766679062) (lf 1007735) (lf 1007735))) (node (node (lf 2214797333) (lf 981886982274367546) (lf 2214797333) (lf 2214797333)) (node (lf 16577454231) (lf 102262635085882) (lf 16577454231) (lf 16577454231)) (node (lf 8120901719) (lf 1022420480244023328) (lf 8120901719) (lf 8120901719)) (node (lf 2056411) (lf 7969840206738331500580) (lf 2056411) (lf 2056411))) (node (node (lf 270361) (lf 1035947770123173978) (lf 270361) (lf 270361)) (node (lf 17114325179) (lf 8855473095452583051340) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229092) (lf 1022435875286089788) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211543) (lf 1153029269497610302) (lf 3211543) (lf 3211543)))) (node (node (node (lf 319495) (lf 3440987) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 8412634126500250615852) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107537483) (lf 1144040757645852768) (lf 6107537483) (lf 6107537483)) (node (lf 16175177933) (lf 1153018271159943182) (lf 16175177933) (lf 16175177933))) (node (node (lf 5435957263) (lf 3473791) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 98964100202548) (lf 12550840499) (lf 12550840499)) (node (lf 131955422724240) (lf 140754333843470) (lf 131955422724240) (lf 131955422724240)) (node (lf 2056419) (lf 1153018271965249562) (lf 2056419) (lf 2056419))) (node (node (lf 1269787) (lf 963882479503720524) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 9371927876426256826426) (lf 12416622745) (lf 12416622745)) (node (lf 1558312547387064346) (lf 1022421580024102948) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 1720444884832141422) (lf 1153035864956862502) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 55528894308389) (lf 138546787385349) (lf 55528894308389) (lf 55528894308389)) (node (lf 1441184869865881632) (lf 1144034160575987790) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 62129454243941) (lf 1022425980218163268) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375405) (lf 1153035867104346182) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1384583) (lf 3506533) (lf 1384583) (lf 1384583)) (node (lf 130303739076749) (lf 9298122878036193493036) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 9372081021903331885156) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114734831) (lf 5903633724897170210836) (lf 17114734831) (lf 17114734831))) (node (node (lf 14027202705) (lf 1035922481221517356) (lf 14027202705) (lf 14027202705)) (node (lf 93091568025198314593337364) (lf 98964100350004) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5570600981) (lf 1022401787874983958) (lf 5570600981) (lf 5570600981)) (node (lf 7852564533) (lf 1153012774809681952) (lf 7852564533) (lf 7852564533))) (node (node (lf 12684894363) (lf 1144026463994478599) (lf 12684894363) (lf 12684894363)) (node (lf 9224218816401005428890) (lf 9372026955618059157562) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699612375) (lf 140752723427366) (lf 140202699612375) (lf 140202699612375)) (node (lf 17249059056) (lf 999917876343930928) (lf 17249059056) (lf 17249059056))) (node (node (lf 8412526040113556504708) (lf 1135032459483644004) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907571876035) (lf 981902372954128470) (lf 125907571876035) (lf 125907571876035)) (node (lf 132506789404873) (lf 124809469689944) (lf 132506789404873) (lf 132506789404873)) (lf 3359035)))) (node (node (node (node (lf 548883) (lf 3293511) (lf 548883) (lf 548883)) (node (lf 7046832169) (lf 139646903238776) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 1035947767908532314) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 109412288176133264657432618) (lf 8560262104693537964044) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403029131) (lf 3457393) (lf 10403029131) (lf 10403029131)) (node (lf 855780697633505422) (lf 9371981911925203976236) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 44535523139599) (lf 846753702403866636) (lf 44535523139599) (lf 44535523139599)) (node (lf 141303419314353) (lf 999883789738131478) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147957909) (lf 1080962875541815348) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424645268) (lf 918836585008037946) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 1022420479841370138) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 999913477223612448) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214813711) (lf 1035945571099918422) (lf 2214813711) (lf 2214813711)) (node (lf 12685058221) (lf 9298140910026889052236) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 1022435875017654328) (lf 1876069) (lf 1876069)) (node (lf 3244301) (lf 1153025970828460092) (lf 3244301) (lf 3244301)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11611234467) (lf 8043618180232095678508) (lf 11611234467) (lf 11611234467)) (node (lf 14564270279) (lf 9372026973210245202010) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 999883789201260558) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758505101) (lf 3219847) (lf 13758505101) (lf 13758505101)) (node (lf 16174686381) (lf 8043699249423435006004) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192781) (lf 1022413881966198798) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 1153030366324899862) (lf 811091) (lf 811091))) (node (node (lf 5972959257) (lf 1035930177802911802) (lf 5972959257) (lf 5972959257)) (node (lf 1107989974287270038) (lf 963872581281824826) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 6510288921) (lf 1022431475360464928) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347516) (lf 1153035864822644772) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6509830161) (lf 119855693889626) (lf 6509830161) (lf 6509830161)) (node (lf 4228358177) (lf 9298239989218691383372) (lf 4228358177) (lf 4228358177)) (node (lf 65427989127207) (lf 1044959920737026108) (lf 65427989127207) (lf 65427989127207)) (node (lf 3359011) (lf 1153035866567475262) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1368199) (lf 3318163) (lf 1368199) (lf 1368199)) (node (lf 90673421184014633310388236) (lf 9298077842039919706156) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 6107521035) (lf 138546787582048) (lf 6107521035) (lf 6107521035)) (node (lf 15906676909) (lf 1153024868229808142) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288604689) (lf 837764092583575557) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 963869284357554228) (lf 1466531) (lf 1466531)) (node (lf 745555) (lf 1022413882368851988) (lf 745555) (lf 745555)) (node (lf 1859763) (lf 7305766421785276301338) (lf 1859763) (lf 1859763))) (node (node (lf 6107127819) (lf 112156629106695) (lf 6107127819) (lf 6107127819)) (node (lf 33539064487979) (lf 102262635233338) (lf 33539064487979) (lf 33539064487979)) (node (lf 14967070931) (lf 124809469263908) (lf 14967070931) (lf 14967070931)) (node (lf 141304358953183) (lf 8560118009296671146032) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88255274414891845003001860) (lf 139646433230853) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624713411) (lf 138546787385422) (lf 13624713411) (lf 13624713411)) (node (lf 62129454243913) (lf 1044959921273897028) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522861) (lf 140752388145222) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1384581) (lf 3424615) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486540) (lf 8855419034664868462636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12249124497688531386380) (lf 1144040757646000230) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2089199) (lf 1153009475469443092) (lf 2089199) (lf 2089199))) (node (node (lf 1812127763) (lf 94566926450732) (lf 1812127763) (lf 1812127763)) (node (lf 99517816152213) (lf 8855464075059188760628) (lf 99517816152213) (lf 99517816152213)) (node (lf 1531287650483863572) (lf 1022413882503069718) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 16443547829) (lf 6936804522011184791584) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269909) (lf 9060483150) (lf 1269909) (lf 1269909)) (node (lf 4094124077) (lf 963882476215320652) (lf 4094124077) (lf 4094124077)) (node (lf 17047478486) (lf 1022420481317765168) (lf 17047478486) (lf 17047478486)) (node (lf 3227907) (lf 7010609525898806263864) (lf 3227907) (lf 3227907))) (node (node (lf 10847144904496058220550) (lf 1144039658738401380) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8412634141899923931268) (lf 1026938369496318038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080992019110461608) (lf 127558584352872) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 6862999537914772619308) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 1144034160576036954) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 5903633721598635327502) (lf 1941707) (lf 1941707))) (node (node (lf 11476885643) (lf 3391859) (lf 11476885643) (lf 11476885643)) (node (lf 1071961176731336846) (lf 1144008871808794668) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364581849158054887438) (lf 1022425976460066828) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9445818464107210014896) (lf 7010483406417541988374) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14429659287) (lf 98965107179572) (lf 14429659287) (lf 14429659287)) (node (lf 12819308695) (lf 918836586618650682) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571270) (lf 1022431474957811738) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 13872496543862660726840) (lf 140752387833888) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 4228128783) (lf 1135024762902249558) (lf 4228128783) (lf 4228128783)) (node (lf 1135011022429913260) (lf 1080976068271931468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280612) (lf 855787289937690684) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162383) (lf 7969930291925018607676) (lf 3162383) (lf 3162383)))) (node (node (node (lf 565253) (lf 3424599) (lf 565253) (lf 565253)) (node (lf 1532075) (lf 8855274919476792344620) (lf 1532075) (lf 1532075)) (node (lf 15638012101) (lf 1035953265466703968) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 7010483402019495477262) (lf 8389501029) (lf 8389501029))) (node (node (lf 5301739535) (lf 3441021) (lf 5301739535) (lf 5301739535)) (node (lf 132503030833297) (lf 918833288083767348) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901283135817486237712) (lf 1022421578547707918) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023669) (lf 1153049058022850582) (lf 2023669) (lf 2023669))) (node (node (lf 12416393367) (lf 1135009369605242938) (lf 12416393367) (lf 12416393367)) (node (lf 1515577) (lf 9298122885732774887482) (lf 1515577) (lf 1515577)) (node (lf 14564376776) (lf 1044959918857977888) (lf 14564376776) (lf 14564376776)) (node (lf 1711436585663037500) (lf 6789194543922755797030) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 87650737709102135901454371) (lf 1135026961187028999) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4094107697) (lf 9372081008709192351820) (lf 4094107697) (lf 4094107697)) (node (lf 108203214782563297027211302) (lf 1022424880303865918) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227941) (lf 1153049060707205182) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204817) (lf 3473761) (lf 204817) (lf 204817)) (node (lf 103915728511147) (lf 94564443078700) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504387) (lf 1035953266674679908) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 1153029266276384782) (lf 1957999) (lf 1957999))) (node (node (lf 10805715087) (lf 918828891043889196) (lf 10805715087) (lf 10805715087)) (node (lf 1482805) (lf 8486484157588052852788) (lf 1482805) (lf 1482805)) (node (lf 14698602707) (lf 1022421578950361108) (lf 14698602707) (lf 14698602707)) (node (lf 8389599349) (lf 1153029267081691162) (lf 8389599349) (lf 8389599349))) (node (node (lf 12550627475) (lf 1035940073407561804) (lf 12550627475) (lf 12550627475)) (node (lf 94905178124558541550665770) (lf 8855464078357723643962) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122610245066907) (lf 1022418281623388198) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445881521099734106302) (lf 1153024870511509552) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 99517413499043) (lf 1035953267547095140) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161633475) (lf 126451891093582) (lf 14161633475) (lf 14161633475)) (node (lf 62129454227529) (lf 124809469542470) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391797) (lf 1044957173300133968) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1646737) (lf 3260777) (lf 1646737) (lf 1646737)) (node (lf 12819243179) (lf 1026915279752134700) (lf 12819243179) (lf 12819243179)) (node (lf 14027432139) (lf 9372081028500401651824) (lf 14027432139) (lf 14027432139)) (node (lf 13577312605488510992432) (lf 999902481301864468) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161191059) (lf 1135001672419213319) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1035926878395613236) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1022425977131155478) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147479) (lf 1153022670414479392) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805747853) (lf 131950321729614) (lf 10805747853) (lf 10805747853)) (node (lf 68723570860077) (lf 1135019264605536332) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556703776) (lf 1022435874480783408) (lf 193520556703776) (lf 193520556703776)) (node (lf 3416479) (lf 7674701319752812838968) (lf 3416479) (lf 3416479))) (node (node (lf 15503515811) (lf 126452897874022) (lf 15503515811) (lf 15503515811)) (node (lf 1630279) (lf 1135024762163822678) (lf 1630279) (lf 1630279)) (node (lf 1080992018976014504) (lf 140753059471464) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3375425))))) (node (node (node (node (node (lf 90119) (lf 3522881) (lf 90119) (lf 90119)) (node (lf 3288670247) (lf 131950321795184) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1035945570093285462) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909411) (lf 7010501415318493364236) (lf 909411) (lf 909411))) (node (node (lf 1138699) (lf 3457387) (lf 1138699) (lf 1138699)) (node (lf 12819243151) (lf 8486529189186280128556) (lf 12819243151) (lf 12819243151)) (node (lf 114912724033677) (lf 1022399588180606988) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303419363537) (lf 8560262109091584475156) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161240211) (lf 837768495663366196) (lf 14161240211) (lf 14161240211)) (node (lf 134702859460757) (lf 9372026952319524274228) (lf 134702859460757) (lf 134702859460757)) (node (lf 122610110881991) (lf 140752723296278) (lf 122610110881991) (lf 122610110881991)) (node (lf 17114783959) (lf 1153024869437767712) (lf 17114783959) (lf 17114783959))) (node (node (lf 1548449) (lf 139646433083397) (lf 1548449) (lf 1548449)) (node (lf 11658900734477227950124) (lf 9298122895628379537484) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 843875) (lf 140754334122032) (lf 843875) (lf 843875)) (node (lf 3211529) (lf 8560262128882793775160) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597575) (lf 3457359) (lf 1597575) (lf 1597575)) (node (lf 12416589993) (lf 8486313016404165951532) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 9371972930014716657754) (lf 5973286981) (lf 5973286981)) (node (lf 1859787) (lf 999881590177972238) (lf 1859787) (lf 1859787))) (node (node (lf 9887652990688889487364) (lf 3375481) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7583703085) (lf 837768493180338228) (lf 7583703085) (lf 7583703085)) (node (lf 62127843434573) (lf 140752723214348) (lf 62127843434573) (lf 62127843434573)) (node (lf 974965) (lf 7969786155846221561878) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 1144013269854748679) (lf 2214797335) (lf 2214797335)) (node (lf 12819259543) (lf 1026922976333381690) (lf 12819259543) (lf 12819259543)) (node (lf 9076798001593970114710) (lf 1022413883174158368) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007675) (lf 6936804524210208047140) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580436119566) (lf 119855827910746) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 8523341883) (lf 8855464088253328293964) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 936852083230507068) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277077) (lf 140752388063292) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1105927) (lf 3342681) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 7896125292435443646508) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 1080990361923141728) (lf 1663051) (lf 1663051)) (node (lf 7315497005) (lf 1153011674090078222) (lf 7315497005) (lf 7315497005))) (node (node (lf 1140973581) (lf 3383707) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 1026919677798498356) (lf 3959840803) (lf 3959840803)) (node (lf 131955422757064) (lf 124809469083662) (lf 131955422757064) (lf 131955422757064)) (node (lf 2023651) (lf 999887088541499418) (lf 2023651) (lf 2023651))) (node (node (lf 12416458905) (lf 1144016568994218042) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 8855419042361449857082) (lf 8120639513) (lf 8120639513)) (node (lf 14564262040) (lf 1022418281489170468) (lf 14564262040) (lf 14564262040)) (node (lf 16980549821) (lf 1153024869840420902) (lf 16980549821) (lf 16980549821))) (node (node (lf 1351717) (lf 131950455947360) (lf 1351717) (lf 1351717)) (node (lf 1441185969646010400) (lf 1035947767908483150) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 8781695141208057757862) (lf 1044959920871243838) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227943) (lf 1153040265016705092) (lf 3227943) (lf 3227943)))) (node (node (node (lf 79791760605869320014184452) (lf 3391845) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511117) (lf 963864884700430380) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 9372026978707803340900) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927759) (lf 1044957168870948878) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940557) (lf 981879282806915079) (lf 14026940557) (lf 14026940557)) (node (lf 31339638464533) (lf 1026919677798645812) (lf 31339638464533) (lf 31339638464533)) (node (lf 981902380672499858) (lf 124809469132820) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1024117) (lf 1153049058291286042) (lf 1024117) (lf 1024117))) (node (node (lf 981886983751221386) (lf 1135019265209892940) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 9224227824150620029098) (lf 9298194943326812946490) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 2072795) (lf 1022425978204897318) (lf 2072795) (lf 2072795)) (node (lf 141304291885296) (lf 7969930285327948841008) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 6641602578041397330052) (lf 125352379449351) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6778593349) (lf 138546787582030) (lf 6778593349) (lf 6778593349)) (node (lf 108807751488355205487591464) (lf 124809469624400) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3277113) (lf 140753059430504) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 286731) (lf 3293509) (lf 286731) (lf 286731)) (node (lf 3825541157) (lf 1144046255204073479) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 1144031961552978006) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 7010609501709550452748) (lf 811083) (lf 811083))) (node (node (lf 1812062219) (lf 3375473) (lf 1812062219) (lf 1812062219)) (node (lf 11476983951) (lf 9371972904725949218860) (lf 11476983951) (lf 11476983951)) (node (lf 15906480269) (lf 1022408384273760268) (lf 15906480269) (lf 15906480269)) (node (lf 141303419347121) (lf 7010456384819777716246) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3556974613) (lf 1026919680013271092) (lf 3556974613) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 918836583800078394) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415255) (lf 1022413882771505178) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023639) (lf 1153025968949411872) (lf 2023639) (lf 2023639))) (node (node (lf 1548429) (lf 117656804655190) (lf 1548429) (lf 1548429)) (node (lf 12685107373) (lf 8486484170782192386124) (lf 12685107373) (lf 12685107373)) (node (lf 1892579) (lf 1022424879901212728) (lf 1892579) (lf 1892579)) (node (lf 3326217) (lf 7674701321951836094524) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335443) (lf 3260753) (lf 1335443) (lf 1335443)) (node (lf 3959791659) (lf 7527109346167288709164) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 9371981937213971415130) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 7010456380421731205134) (lf 1663147) (lf 1663147))) (node (node (lf 9887797121270329483268) (lf 3473785) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11216124826914660876304) (lf 9371783757939645825076) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192783) (lf 1022405085873045518) (lf 62128917192783) (lf 62128917192783)) (node (lf 974947) (lf 7674701301061115166742) (lf 974947) (lf 974947))) (node (node (lf 3825410069) (lf 102263507648570) (lf 3825410069) (lf 3825410069)) (node (lf 16577257623) (lf 1135009369000886330) (lf 16577257623) (lf 16577257623)) (node (lf 66526963769431) (lf 1022421579755667488) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056379) (lf 1153024869706203172) (lf 2056379) (lf 2056379))) (node (node (lf 270353) (lf 1080983766262743130) (lf 270353) (lf 270353)) (node (lf 2089151) (lf 1035940072535146572) (lf 2089151) (lf 2089151)) (node (lf 8707908163813707907236) (lf 122058407960636) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3277079) (lf 7969885257028256448574) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3473755) (lf 581639) (lf 581639)) (node (lf 33538393350157) (lf 8486421102795223040044) (lf 33538393350157) (lf 33538393350157)) (node (lf 5167996939) (lf 131949449314400) (lf 5167996939) (lf 5167996939)) (node (lf 16175177901) (lf 1153022669206519822) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214731789) (lf 3506559) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 1135006070466002996) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823225868432) (lf 1022401787740766228) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 2056403) (lf 7010609509406131847194) (lf 2056403) (lf 2056403))) (node (node (lf 3959644179) (lf 981896877879017548) (lf 3959644179) (lf 3959644179)) (node (lf 101716906541208) (lf 1026922976333529146) (lf 101716906541208) (lf 101716906541208)) (node (lf 1558312547386998810) (lf 1022424878559035428) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 14093884496544902529086) (lf 999917875672842278) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894341157) (lf 138547391594592) (lf 55528894341157) (lf 55528894341157)) (node (lf 1597507) (lf 125351037239374) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1022431477776384068) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440941) (lf 999917877820325958) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1646727) (lf 3539301) (lf 1646727) (lf 1646727)) (node (lf 6936768500368374268044) (lf 981879283209945132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12249124497688531386436) (lf 9298240003512342544486) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1974511) (lf 6789077440436839301140) (lf 1974511) (lf 1974511))) (node (node (lf 1204243) (lf 1035922481355735084) (lf 1204243) (lf 1204243)) (node (lf 93091568025196665124454420) (lf 1135006070466150452) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5973254165) (lf 1022405086409916438) (lf 5973254165) (lf 5973254165)) (node (lf 958517) (lf 7969786161343779700768) (lf 958517) (lf 958517))) (node (node (lf 1319067) (lf 1144026464598868044) (lf 1319067) (lf 1319067)) (node (lf 9224227823600260169882) (lf 1135009369001230394) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14967062742) (lf 140754334040102) (lf 14967062742) (lf 14967062742)) (node (lf 17249042672) (lf 1153040263674527792) (lf 17249042672) (lf 17249042672))) (node (node (lf 8412526040113757855876) (lf 1144039658134208517) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 125907840311491) (lf 981902374564741206) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404841) (lf 1044959922616074328) (lf 132506789404841) (lf 132506789404841)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 139647037456504) (lf 7046897705) (lf 7046897705)) (node (lf 1035945575462789254) (lf 1080983764853325914) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1958125) (lf 140752387670028) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 3482023) (lf 10403045515) (lf 10403045515)) (node (lf 1071961176731369638) (lf 1080958476622889004) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523106831) (lf 1022420478901846028) (lf 44535523106831) (lf 44535523106831)) (node (lf 132506789224625) (lf 1153006177068728342) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 810731505810817156) (lf 98964099989509) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12819308723) (lf 8412634134196832010298) (lf 12819308723) (lf 12819308723)) (node (lf 122609976533143) (lf 1022421579353014298) (lf 122609976533143) (lf 122609976533143)) (node (lf 13872496543863466164312) (lf 1153035864554209312) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 4228128795) (lf 117656670634070) (lf 4228128795) (lf 4228128795)) (node (lf 139100905971885) (lf 9371927886321861476428) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971941) (lf 1044959920468590648) (lf 59930430971941) (lf 59930430971941)) (node (lf 3260685) (lf 999906882032795708) (lf 3260685) (lf 3260685)))) (node (node (node (lf 106501) (lf 3473749) (lf 106501) (lf 106501)) (node (lf 12550774955) (lf 837764095133827116) (lf 12550774955) (lf 12550774955)) (node (lf 15638012103) (lf 1135026961187274842) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 1153006176531857422) (lf 8389533805) (lf 8389533805))) (node (node (lf 13758734477) (lf 3375485) (lf 13758734477) (lf 13758734477)) (node (lf 16174686377) (lf 918833286473154612) (lf 16174686377) (lf 16174686377)) (node (lf 62127843418129) (lf 1022418280012775438) (lf 62127843418129) (lf 62127843418129)) (node (lf 811059) (lf 1153035863883120662) (lf 811059) (lf 811059))) (node (node (lf 5973155865) (lf 1035930177937129530) (lf 5973155865) (lf 5973155865)) (node (lf 1107986675349635222) (lf 8412679170193105797178) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8120901705) (lf 1022435873407041568) (lf 8120901705) (lf 8120901705)) (node (lf 1711436586065756220) (lf 8560262117887677497380) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10805772432) (lf 119854821228551) (lf 10805772432) (lf 10805772432)) (node (lf 4228325425) (lf 9372026965513663807564) (lf 4228325425) (lf 4228325425)) (node (lf 57731273252903) (lf 140750105632828) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424547) (lf 8560262132181328658494) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1630343) (lf 3375457) (lf 1630343) (lf 1630343)) (node (lf 90673421238059478307651596) (lf 9371864818334892130348) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 139646433427552) (lf 13758980291) (lf 13758980291)) (node (lf 16980484301) (lf 7674701296663068655630) (lf 16980484301) (lf 16980484301))) (node (node (lf 5436088337) (lf 837764097616855084) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 9298122882434240004148) (lf 1466515) (lf 1466515)) (node (lf 680003) (lf 1022418280415428628) (lf 680003) (lf 680003)) (node (lf 1728691) (lf 7674701303260138422298) (lf 1728691) (lf 1728691))) (node (node (lf 6107389979) (lf 112159246516300) (lf 6107389979) (lf 6107389979)) (node (lf 33539064487963) (lf 1135009369001033786) (lf 33539064487963) (lf 33539064487963)) (node (lf 14967070923) (lf 1044959919126413348) (lf 14967070923) (lf 14967070923)) (node (lf 141304358887647) (lf 1153022671488221232) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88255274414894044026257412) (lf 139646903238752) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14161584323) (lf 139646433230926) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 140752723673156) (lf 66527500755017) (lf 66527500755017)) (node (lf 3244337) (lf 999917878491414608) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646725) (lf 3457383) (lf 1646725) (lf 1646725)) (node (lf 8707709974640019669132) (lf 981879284820557868) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124496039062568972) (lf 9372081023002843512934) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974385) (lf 7231862348601457147924) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 94567060668460) (lf 10134659219) (lf 10134659219)) (node (lf 103916265447589) (lf 1026919679140855860) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 846759199962005526) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7674674284960909033504) (lf 2023543) (lf 2023543))) (node (node (lf 12684845197) (lf 125353251864654) (lf 12684845197) (lf 12684845197)) (node (lf 8389107771) (lf 112156629123148) (lf 8389107771) (lf 8389107771)) (node (lf 53332287299617) (lf 1022421580829409328) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260675) (lf 7674692312553558081592) (lf 3260675) (lf 3260675))) (node (node (lf 1324114368224616454) (lf 1080990363332509798) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 1026930679425286276) (lf 1035945568885276758) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8855486620552901755048) (lf 17181687907) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3522875)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 7527082324569524437036) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 8486529214475047567450) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 6936651389728249266190) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 3424627) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176328683662) (lf 9372080991117006307372) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 12322920481182758551566) (lf 1022431474018287628) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8892402629997261095088) (lf 7674566193072293806102) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14429642899) (lf 1135006071070359604) (lf 14429642899) (lf 14429642899)) (node (lf 16577454265) (lf 9298077849736501100602) (lf 16577454265) (lf 16577454265)) (node (lf 8191327264458147414166) (lf 1022435873004388378) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13872496542763149099064) (lf 1153049058693939232) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1812127759) (lf 1144031962022789206) (lf 1812127759) (lf 1812127759)) (node (lf 1564735) (lf 112158239883340) (lf 1564735) (lf 1564735)) (node (lf 107598678076771388835266596) (lf 1022421581634715708) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3244303) (lf 999913479102660668) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1155205) (lf 3473751) (lf 1155205) (lf 1155205)) (node (lf 1400971) (lf 837764096744439852) (lf 1400971) (lf 1400971)) (node (lf 14564335817) (lf 1080989262411497568) (lf 14564335817) (lf 14564335817)) (node (lf 7315693645) (lf 7674566188674247294990) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961593089371192508422) (lf 3473789) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1080961228892078224) (lf 9298077846437966217268) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 101553901350691461298454544) (lf 1022424877082640398) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056437) (lf 6936696432321592819738) (lf 2056437) (lf 2056437))) (node (node (lf 14563877015) (lf 1135009369739460666) (lf 14563877015) (lf 14563877015)) (node (lf 3825639465) (lf 9371909862027747311674) (lf 3825639465) (lf 3825639465)) (node (lf 119311374549144) (lf 140752723378208) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249050869) (lf 8560081975002093977638) (lf 17249050869) (lf 17249050869))) (node (node (lf 11208532131) (lf 1144034161046044762) (lf 11208532131) (lf 11208532131)) (node (lf 4094107681) (lf 117654187327566) (lf 4094107681) (lf 4094107681)) (node (lf 135805324288167) (lf 936853182742134846) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 1153030369411907652) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335889) (lf 3490145) (lf 335889) (lf 335889)) (node (lf 95119232770189) (lf 1026915279751987244) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504331) (lf 9298194966416557129828) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 1153030365788028942) (lf 7584211047) (lf 7584211047))) (node (node (lf 11879456911) (lf 94566926106668) (lf 11879456911) (lf 11879456911)) (node (lf 31339638579237) (lf 8855419039062914973748) (lf 31339638579237) (lf 31339638579237)) (node (lf 14430134467) (lf 1022424877485293588) (lf 14430134467) (lf 14430134467)) (node (lf 8121131109) (lf 1153035864151556122) (lf 8121131109) (lf 8121131109))) (node (node (lf 14698111123) (lf 1080976069681348684) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 1026922977675739194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245001371) (lf 846767996055027750) (lf 122610245001371) (lf 122610245001371)) (node (lf 9445881521099197104318) (lf 7969849220534656024624) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125905692565667) (lf 1035953267681312868) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 1144040757645852750) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738601) (lf 1044959921408114758) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424565) (lf 140752388227152) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384601) (lf 3309929) (lf 1384601) (lf 1384601)) (node (lf 11879669903) (lf 1080958476085887020) (lf 11879669903) (lf 11879669903)) (node (lf 13758980293) (lf 1144052852273938552) (lf 13758980293) (lf 13758980293)) (node (lf 13577312605488510795824) (lf 1153024868632461332) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403111059) (lf 1144008871808172037) (lf 10403111059) (lf 10403111059)) (node (lf 134702591025317) (lf 9298194940028278063156) (lf 134702591025317) (lf 134702591025317)) (node (lf 103367511405016791359471638) (lf 1022431474689376278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 7010609512704666730528) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894357) (lf 131950455947342) (lf 12684894357) (lf 12684894357)) (node (lf 4094074925) (lf 1144026463994495052) (lf 4094074925) (lf 4094074925)) (node (lf 1585320401054597152) (lf 1044959919931719728) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3514795) (lf 1153025970560024632) (lf 3514795) (lf 3514795))) (node (node (lf 15503515811) (lf 1135033558861054054) (lf 15503515811) (lf 15503515811)) (node (lf 56630151028807) (lf 1144031961552781398) (lf 56630151028807) (lf 56630151028807)) (node (lf 909421) (lf 140754334580840) (lf 909421) (lf 909421)) (lf 3408193))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (node (lf 3825541159) (lf 131950456012912) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 9298194958719975735382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007727) (lf 1153011673955860492) (lf 1007727) (lf 1007727))) (node (node (lf 1006739467) (lf 3506539) (lf 1006739467) (lf 1006739467)) (node (lf 16040583345) (lf 8855464070661142249516) (lf 16040583345) (lf 16040583345)) (node (lf 15906513101) (lf 1022401787203895308) (lf 15906513101) (lf 15906513101)) (node (lf 141303419363505) (lf 140752387735572) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 7748434236364146507923) (lf 918833288956182580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1135006070466347060) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653084887) (lf 1022405086678351898) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089207) (lf 7305766425083811184672) (lf 2089207) (lf 2089207))) (node (node (lf 12684796045) (lf 139646433083399) (lf 12684796045) (lf 12684796045)) (node (lf 103916399665325) (lf 9371909871923351961676) (lf 103916399665325) (lf 103916399665325)) (node (lf 811075) (lf 846777891659677752) (lf 811075) (lf 811075)) (node (lf 3227913) (lf 1153040264211398712) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 15637815465) (lf 810742498980167724) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 8855473103149164445786) (lf 7047028805) (lf 7047028805)) (node (lf 1859755) (lf 1153003977508569102) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 3408249) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 62125695672337) (lf 8486340042399976734772) (lf 62125695672337) (lf 62125695672337)) (node (lf 44535523155985) (lf 1022398488803180558) (lf 44535523155985) (lf 44535523155985)) (node (lf 958547) (lf 1153018271696814102) (lf 958547) (lf 958547))) (node (node (lf 3825410071) (lf 918836587491065914) (lf 3825410071) (lf 3825410071)) (node (lf 12013854871) (lf 1035930175722340410) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 1022418281220735008) (lf 1777753) (lf 1777753)) (node (lf 2072827) (lf 1153022670682914852) (lf 2072827) (lf 2072827))) (node (node (lf 1288063580436086798) (lf 1026940570734198874) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1564859) (lf 1026932873280389196) (lf 1564859) (lf 1564859)) (node (lf 134705543946405) (lf 1022431477239513148) (lf 134705543946405) (lf 134705543946405)) (node (lf 3293461) (lf 1153049060572987452) (lf 3293461) (lf 3293461)))) (node (node (node (lf 122887) (lf 3359067) (lf 122887) (lf 122887)) (node (lf 33538124898317) (lf 8043699245025388494892) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 126451891093600) (lf 5302231115) (lf 5302231115)) (node (lf 16175177957) (lf 999890386271125518) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214731791) (lf 3408255) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 1035926877187457076) (lf 3959840787) (lf 3959840787)) (node (lf 114912656949392) (lf 1044959917650018318) (lf 114912656949392) (lf 114912656949392)) (node (lf 2023635) (lf 1153009475872096282) (lf 2023635) (lf 2023635))) (node (node (lf 14563942553) (lf 112159246368844) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 981886981401952314) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1794139) (lf 846766896543399972) (lf 1794139) (lf 1794139)) (node (lf 9445872513900345131196) (lf 1153025969352065062) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 29140078338083) (lf 8926462048) (lf 29140078338083) (lf 29140078338083)) (node (lf 1441185969645944864) (lf 119854821228622) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 9076870067985174806694) (lf 140752723623998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309863) (lf 140752388128836) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187975) (lf 3424613) (lf 1187975) (lf 1187975)) (node (lf 130304812916909) (lf 8412679162496524402732) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928820162629) (lf 1135032458745413732) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735119) (lf 140752387686414) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879587985) (lf 1026915281966759980) (lf 11879587985) (lf 11879587985)) (node (lf 33538661720085) (lf 1035926877187604532) (lf 33538661720085) (lf 33538661720085)) (node (lf 5973368901) (lf 1044959918052671508) (lf 5973368901) (lf 5973368901)) (node (lf 8389566517) (lf 7969732118148251156512) (lf 8389566517) (lf 8389566517))) (node (node (lf 10805797013) (lf 1144026463994478597) (lf 10805797013) (lf 10805797013)) (node (lf 9224227824150620029082) (lf 1080966173204283450) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2072781) (lf 1022431475763118118) (lf 2072781) (lf 2072781)) (node (lf 17249059068) (lf 999913478297354288) (lf 17249059068) (lf 17249059068))) (node (node (lf 8412490009117514285188) (lf 125353386246244) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6778626117) (lf 139646433427534) (lf 6778626117) (lf 6778626117)) (node (lf 108807751488355205353373736) (lf 1044959922079203408) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309881)))) (node (node (node (node (lf 548875) (lf 3342661) (lf 548875) (lf 548875)) (node (lf 7046766629) (lf 138547391594616) (lf 7046766629) (lf 7046766629)) (node (lf 963880284776317062) (lf 9372081014206750490710) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 811051) (lf 1153024868095590412) (lf 811051) (lf 811051))) (node (node (lf 2885804043) (lf 3408241) (lf 2885804043) (lf 2885804043)) (node (lf 12819161231) (lf 1035922480349102124) (lf 12819161231) (lf 12819161231)) (node (lf 8707800064226900869260) (lf 1022413881831981068) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057660081) (lf 7674539171474529533974) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10182836929063844724740) (lf 1035926879268028468) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002839869819446395028) (lf 7896125300132025040954) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122609976631495) (lf 1022418280818081818) (lf 122609976631495) (lf 122609976631495)) (node (lf 66528440295513) (lf 1153029267484344352) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 846764701211852940) (lf 1026938371845161046) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139100906021037) (lf 8855419052257054507084) (lf 139100906021037) (lf 139100906021037)) (node (lf 1859779) (lf 1022425979412856888) (lf 1859779) (lf 1859779)) (node (lf 3178765) (lf 7969849227131725791292) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 3959775267) (lf 837764093925867564) (lf 3959775267) (lf 3959775267)) (node (lf 13490512069) (lf 1080983765390327898) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 7674539167076483022862) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11610988683) (lf 3506553) (lf 11610988683) (lf 11610988683)) (node (lf 11879686313) (lf 918833285265195060) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412305) (lf 1022407284896333838) (lf 53331750412305) (lf 53331750412305)) (node (lf 974931) (lf 7969849206241004863510) (lf 974931) (lf 974931))) (node (node (lf 5972893717) (lf 102263641866298) (lf 5972893717) (lf 5972893717)) (node (lf 855785096216887446) (lf 1144016568389845050) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6510288969) (lf 1022424878290599968) (lf 6510288969) (lf 6510288969)) (node (lf 2072701) (lf 1153025969217847332) (lf 2072701) (lf 2072701))) (node (node (lf 794657) (lf 1080983766396960858) (lf 794657) (lf 794657)) (node (lf 4228358201) (lf 9371981929517390020684) (lf 4228358201) (lf 4228358201)) (node (lf 9003074083391570215076) (lf 124809469460540) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3359007) (lf 1153030369009254462) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1171591) (lf 3490139) (lf 1171591) (lf 1171591)) (node (lf 33538124849165) (lf 8855355984270085161004) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302214723) (lf 1135039055815114848) (lf 5302214723) (lf 5302214723)) (node (lf 16980484325) (lf 7010609502809062080526) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 3539327) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1144013269854961716) (lf 12148170899) (lf 12148170899)) (node (lf 1728595) (lf 1022405086275698708) (lf 1728595) (lf 1728595)) (node (lf 2056371) (lf 7969840201240773361690) (lf 2056371) (lf 2056371))) (node (node (lf 6107127827) (lf 981896878013235276) (lf 6107127827) (lf 6107127827)) (node (lf 1531963) (lf 1035930175722487866) (lf 1531963) (lf 1531963)) (node (lf 12765696388194831515674) (lf 1022431475628900388) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832141374) (lf 1153040263003439142) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 88253503491431971867082756) (lf 138546787385351) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4765294659) (lf 131948912312398) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498665) (lf 1022435875822960708) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457325) (lf 1153040265150922822) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1187973) (lf 3359079) (lf 1187973) (lf 1187973)) (node (lf 8707709976289488486564) (lf 8412697176895033917484) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12248998395249496195084) (lf 9372026979807314968678) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17114718439) (lf 1153006176934510612) (lf 17114718439) (lf 17114718439))) (node (node (lf 1543675923) (lf 1080958477495304236) (lf 1543675923) (lf 1543675923)) (node (lf 101716973740197) (lf 1144013269855109172) (lf 101716973740197) (lf 101716973740197)) (node (lf 1531287650886631492) (lf 1022407285433204758) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 16980549861) (lf 999895885037305888) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094669) (lf 117656804573262) (lf 10403094669) (lf 10403094669)) (node (lf 1548349) (lf 1144016568390189114) (lf 1548349) (lf 1548349)) (node (lf 139652943790294) (lf 1022418282294476848) (lf 139652943790294) (lf 139652943790294)) (node (lf 3162371) (lf 140752387964976) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 125907840344261) (lf 9298140915524447191126) (lf 125907840344261) (lf 125907840344261)) (node (lf 132506789388489) (lf 140751984681048) (lf 132506789388489) (lf 132506789388489)) (lf 3440955)))) (node (node (node (node (lf 1138821) (lf 3375437) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 1144052852743716988) (lf 11342766245) (lf 11342766245)) (node (lf 1035945575395639430) (lf 119854821277786) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941731) (lf 1153002877996924942) (lf 1941731) (lf 1941731))) (node (node (lf 11476787339) (lf 3506545) (lf 11476787339) (lf 11476787339)) (node (lf 1071953479747289230) (lf 9372026947921477763116) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12322920481182758551622) (lf 1022421578413490188) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 141303419117745) (lf 6789122477532624715798) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 1237015) (lf 98964972961844) (lf 1237015) (lf 1237015)) (node (lf 12416606359) (lf 8486421110491804434490) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068439) (lf 1022424877887946778) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872496543863466164280) (lf 999917875270189088) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 2214780943) (lf 117656804851798) (lf 2214780943) (lf 2214780943)) (node (lf 16980091061) (lf 1026932871938179148) (lf 16980091061) (lf 16980091061)) (node (lf 57731139018789) (lf 140749837197368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293453) (lf 1153029269363392572) (lf 3293453) (lf 3293453)))) (node (node (node (lf 172037) (lf 3490133) (lf 172037) (lf 172037)) (node (lf 11611234443) (lf 8412553061706957799468) (lf 11611234443) (lf 11611234443)) (node (lf 14027399365) (lf 1144034160576233562) (lf 14027399365) (lf 14027399365)) (node (lf 7584194637) (lf 6125039686479826386958) (lf 7584194637) (lf 7584194637))) (node (node (lf 7527046280383705464964) (lf 3391869) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 8412634130898297126964) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192721) (lf 846754801915494414) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 999917874599100438) (lf 679987) (lf 679987))) (node (node (lf 10268893333) (lf 1080966174076698682) (lf 10268893333) (lf 10268893333)) (node (lf 1107989974287171734) (lf 8855401027962940342330) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120901657) (lf 124809469231136) (lf 8120901657) (lf 8120901657)) (node (lf 1711436586065690684) (lf 1153040262869221412) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1335331) (lf 119855828107354) (lf 1335331) (lf 1335331)) (node (lf 4228325409) (lf 1135019264605880396) (lf 4228325409) (lf 4228325409)) (node (lf 108203214782563847118798918) (lf 140752723607612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3178789) (lf 1153040264614051902) (lf 3178789) (lf 3178789)))) (node (node (node (lf 204807) (lf 3408225) (lf 204807) (lf 204807)) (node (lf 90673421238057828838834188) (lf 963864884029276204) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 1144052852273938528) (lf 14698520779) (lf 14698520779)) (node (lf 16980484269) (lf 7969849201842958352398) (lf 16980484269) (lf 16980484269))) (node (node (lf 5436219409) (lf 837764092583575559) (lf 5436219409) (lf 5436219409)) (node (lf 12550824099) (lf 981883681256456244) (lf 12550824099) (lf 12550824099)) (node (lf 679955) (lf 846758100450377748) (lf 679955) (lf 679955)) (node (lf 9224480056518695862450) (lf 7969849208440028119066) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50031738707987) (lf 1026932874152804428) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576115739) (lf 1144016568389992506) (lf 34638576115739) (lf 34638576115739)) (node (lf 14967070875) (lf 140752723410980) (lf 14967070875) (lf 14967070875)) (node (lf 141304358756543) (lf 7010609521500759752752) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 88255274414894044227608580) (lf 139646433230855) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 13624729795) (lf 125352379449422) (lf 13624729795) (lf 13624729795)) (node (lf 66527500754985) (lf 1022431477910601798) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309873) (lf 8560262142076933308496) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253521) (lf 3506535) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 9298140892434703007788) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531337228) (lf 1135039055815180400) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 62129454063665) (lf 1153018271562596372) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10403094675) (lf 1135001672419213317) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447573) (lf 9371972909123995729972) (lf 103916265447573) (lf 103916265447573)) (node (lf 48934106488855) (lf 1022420479572934678) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7969822190140798730272) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269901) (lf 126452763508814) (lf 1269901) (lf 1269901)) (node (lf 33539064504365) (lf 1026932871938031692) (lf 33539064504365) (lf 33539064504365)) (node (lf 193520556769360) (lf 1022424879364341808) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293443) (lf 7969840217733447778360) (lf 3293443) (lf 3293443))) (node (node (lf 1384615) (lf 1080990363466727526) (lf 1384615) (lf 1384615)) (node (lf 1026932878448541828) (lf 1080981565830070358) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1049465172316979368) (lf 17181728990) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309885)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 8855464095949909688410) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 7010438366023221690382) (lf 1958115) (lf 1958115))) (node (node (lf 7453250302387237781643) (lf 3506547) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1450033) (lf 7527109350565335220276) (lf 1450033) (lf 1450033)) (node (lf 12322920480632667160590) (lf 1022435872064864268) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9445818464107209818288) (lf 7969714098252183502870) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 963853893275631750) (lf 1135006071204577332) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12416508055) (lf 9371864826031473524794) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571222) (lf 138003608715290) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1024123) (lf 1153012775078117412) (lf 1024123) (lf 1024123))) (node (node (lf 4228079639) (lf 119853210615813) (lf 4228079639) (lf 4228079639)) (node (lf 516155) (lf 1135019264605683788) (lf 516155) (lf 516155)) (node (lf 130307766132901) (lf 882808887701962812) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178773) (lf 1153035866433257532) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1220741) (lf 3490135) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 9297996777246626889772) (lf 12550758563) (lf 12550758563)) (node (lf 15638077641) (lf 125352379449440) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 7969714093854136991758) (lf 7315693613) (lf 7315693613))) (node (node (lf 9731956875) (lf 3506557) (lf 9731956875) (lf 9731956875)) (node (lf 1466419) (lf 9371864822732938641460) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461164236816) (lf 1022425976594284558) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2007267) (lf 7010483408616565243930) (lf 2007267) (lf 2007267))) (node (node (lf 10805780629) (lf 1144016568389681157) (lf 10805780629) (lf 10805780629)) (node (lf 3825639449) (lf 981886979791339578) (lf 3825639449) (lf 3825639449)) (node (lf 14564376728) (lf 140754333990944) (lf 14564376728) (lf 14564376728)) (node (lf 141304224719037) (lf 1153018272770555942) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 11476967587) (lf 1144034161180262490) (lf 11476967587) (lf 11476967587)) (node (lf 4094042145) (lf 117655797940302) (lf 4094042145) (lf 4094042145)) (node (lf 128108608413863) (lf 1022431477373730878) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 8560226106682844512324) (lf 3309861) (lf 3309861)))) (node (node (node (lf 335897) (lf 3514795) (lf 335897) (lf 335897)) (node (lf 103915728511141) (lf 1080958476085739564) (lf 103915728511141) (lf 103915728511141)) (node (lf 981896882577490058) (lf 9371981942711529554020) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523751535) (lf 1153035863346249742) (lf 8523751535) (lf 8523751535))) (node (node (lf 14026940559) (lf 94567060324396) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 981883682867068980) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430134419) (lf 1022425976996937748) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 8560262112390119358490) (lf 991349) (lf 991349))) (node (node (lf 12550627467) (lf 1080976069815566412) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 9298185936127558189114) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 1022420480646676518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9408965512754617893054) (lf 1153025970023153712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436579) (lf 1080989263820882020) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 131949449314382) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 140752723689542) (lf 66528037642281) (lf 66528037642281)) (node (lf 3473717) (lf 1153049061915164752) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646745) (lf 3342697) (lf 1646745) (lf 1646745)) (node (lf 12819243175) (lf 94566053838892) (lf 12819243175) (lf 12819243175)) (node (lf 13758980237) (lf 138001326563388) (lf 13758980237) (lf 13758980237)) (node (lf 13577312604388730732592) (lf 1153025968144105492) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013723795) (lf 1144008872278605868) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 9371981916323250487348) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104419007622332438) (lf 1022435872735952918) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523800663) (lf 7674692299359418548256) (lf 8523800663) (lf 8523800663))) (node (node (lf 1319061) (lf 8926462030) (lf 1319061) (lf 1319061)) (node (lf 8389107765) (lf 8043744298613848326220) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401054597152) (lf 140749300326448) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3547567) (lf 1153029269094957112) (lf 3547567) (lf 3547567))) (node (node (lf 1892519) (lf 1135033558995271782) (lf 1892519) (lf 1892519)) (node (lf 56630687899719) (lf 1026938370838528086) (lf 56630687899719) (lf 56630687899719)) (node (lf 893027) (lf 1152999579327774732) (lf 893027) (lf 893027)) (lf 3440961))))) (node (node (node (node (node (lf 286727) (lf 3178821) (lf 286727) (lf 286727)) (node (lf 7046766631) (lf 1135039056419192944) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 9298239994716249522262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 909387) (lf 7010555458514021908492) (lf 909387) (lf 909387))) (node (node (lf 1812045835) (lf 3539307) (lf 1812045835) (lf 1812045835)) (node (lf 16040468623) (lf 1026915281094344748) (lf 16040468623) (lf 16040468623)) (node (lf 14027432077) (lf 1022405085738827788) (lf 14027432077) (lf 14027432077)) (node (lf 141303419347177) (lf 5903651740395191353366) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1220629) (lf 981883683739484212) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 1144013269855305780) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 1022407285701640218) (lf 122610110881943) (lf 122610110881943)) (node (lf 16577781975) (lf 7674701306558673305632) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220749) (lf 139647037456462) (lf 1220749) (lf 1220749)) (node (lf 12685107381) (lf 981896875395989580) (lf 12685107381) (lf 12685107381)) (node (lf 811043) (lf 1022420481854636088) (lf 811043) (lf 811043)) (node (lf 3260681) (lf 140752388030520) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 15637881001) (lf 9297969755648862617644) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 1035947769116541018) (lf 5973352521) (lf 5973352521)) (node (lf 2056395) (lf 5903651735997144842254) (lf 2056395) (lf 2056395))) (node (node (lf 81000834017446539126980612) (lf 3424633) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583703081) (lf 837768494790950964) (lf 7583703081) (lf 7583703081)) (node (lf 53331750412361) (lf 1022399588314824718) (lf 53331750412361) (lf 53331750412361)) (node (lf 958515) (lf 7010609507207108591638) (lf 958515) (lf 958515))) (node (node (lf 5972893719) (lf 102263641718842) (lf 5972893719) (lf 5972893719)) (node (lf 12819161239) (lf 1080966172667134010) (lf 12819161239) (lf 12819161239)) (node (lf 6510288983) (lf 846764697520144416) (lf 6510288983) (lf 6510288983)) (node (lf 2089211) (lf 7010609514903689986084) (lf 2089211) (lf 2089211))) (node (node (lf 1318945) (lf 1035947769988956250) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 9371972922318135263308) (lf 17114325179) (lf 17114325179)) (node (lf 9003074085041039229124) (lf 972880880249536572) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3162391) (lf 7969876249829001691198) (lf 3162391) (lf 3162391)))) (node (node (node (lf 188423) (lf 3391835) (lf 188423) (lf 188423)) (node (lf 33538393350181) (lf 918828888426643500) (lf 33538393350181) (lf 33538393350181)) (node (lf 5167996995) (lf 1135033558256894048) (lf 5167996995) (lf 5167996995)) (node (lf 16980517101) (lf 1153012773601722382) (lf 16980517101) (lf 16980517101))) (node (node (lf 3288473615) (lf 3441023) (lf 3288473615) (lf 3288473615)) (node (lf 1482931) (lf 1080962874132250676) (lf 1482931) (lf 1482931)) (node (lf 131955422757008) (lf 140752723230734) (lf 131955422757008) (lf 131955422757008)) (node (lf 2023603) (lf 7969786158045244817434) (lf 2023603) (lf 2023603))) (node (node (lf 14564139161) (lf 963882479369502796) (lf 14564139161) (lf 14564139161)) (node (lf 12416622761) (lf 9298140900131284402234) (lf 12416622761) (lf 12416622761)) (node (lf 1558312547387064394) (lf 1022420480512458788) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 2089087) (lf 999913477626265638) (lf 2089087) (lf 2089087))) (node (node (lf 55528357404707) (lf 9060679776) (lf 55528357404707) (lf 55528357404707)) (node (lf 1441185969377509408) (lf 1135026961187029070) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1908841) (lf 140754334236734) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 999913479773749318) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253511) (lf 3457381) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 963864886311043116) (lf 103915460010125) (lf 103915460010125)) (node (lf 44535388872717) (lf 1144039658134372452) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 1153049057485979662) (lf 16175194343) (lf 16175194343))) (node (node (lf 14027071633) (lf 1026915282100977708) (lf 14027071633) (lf 14027071633)) (node (lf 93091568025198314593337380) (lf 1080962874132398132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5973368853) (lf 140752723279892) (lf 5973368853) (lf 5973368853)) (node (lf 958565) (lf 1153011675298037792) (lf 958565) (lf 958565))) (node (node (lf 10805797005) (lf 1144026464464650316) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150619963546) (lf 9298239979323086733370) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16913219788) (lf 1044959919260631078) (lf 16913219788) (lf 16913219788)) (node (lf 141304291885296) (lf 1153035865627951152) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 8412526037914533249156) (lf 1135032459349426276) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681079912863791333380) (lf 1144052852273938510) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 140752723771472) (lf 132506789404901) (lf 132506789404901)) (lf 3326265)))) (node (node (node (node (lf 286739) (lf 3162439) (lf 286739) (lf 286739)) (node (lf 3825606697) (lf 138547525812344) (lf 3825606697) (lf 3825606697)) (node (lf 1035937878814244998) (lf 1026940568519573594) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 614443) (lf 1153025967607234572) (lf 614443) (lf 614443))) (node (node (lf 9597722763) (lf 3441009) (lf 9597722763) (lf 9597722763)) (node (lf 16040386703) (lf 9298194935630231552044) (lf 16040386703) (lf 16040386703)) (node (lf 44535523139655) (lf 1022418279878557708) (lf 44535523139655) (lf 44535523139655)) (node (lf 141303419314385) (lf 7969687076654419230742) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 12147925139) (lf 1035926879402246196) (lf 12147925139) (lf 12147925139)) (node (lf 9002857884217955877012) (lf 8043699252721969889338) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976631447) (lf 846761398985261082) (lf 122609976631447) (lf 122609976631447)) (node (lf 66528440164409) (lf 1153030366995988512) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 2214813719) (lf 1035945570965700694) (lf 2214813719) (lf 2214813719)) (node (lf 16980091067) (lf 981896877006602316) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1022431476971077688) (lf 1859747) (lf 1859747)) (node (lf 3195149) (lf 8560145037491505184828) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597603) (lf 3375445) (lf 1597603) (lf 1597603)) (node (lf 1417387) (lf 7896044227642150830124) (lf 1417387) (lf 1417387)) (node (lf 14027399367) (lf 9298239996915272777818) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 7969687072256372719630) (lf 1941613) (lf 1941613))) (node (node (lf 11611021453) (lf 3187075) (lf 11611021453) (lf 11611021453)) (node (lf 11879686289) (lf 7896125296833490157620) (lf 11879686289) (lf 11879686289)) (node (lf 62127843418185) (lf 1022408384407977998) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 1153025968278323222) (lf 974899) (lf 974899))) (node (node (lf 3825475609) (lf 1026922978548154426) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270054) (lf 8043744288718243676218) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8120967257) (lf 1022425977802244128) (lf 8120967257) (lf 8120967257)) (node (lf 1711436586065756268) (lf 1153030367264423972) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 6509830169) (lf 119854821228549) (lf 6509830169) (lf 6509830169)) (node (lf 4228358193) (lf 1080976068808933452) (lf 4228358193) (lf 4228358193)) (node (lf 1892455) (lf 1044938474623098940) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 7969930293024530235454) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1237127) (lf 3539291) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307651620) (lf 918828890037256236) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107553867) (lf 1144046255204073568) (lf 6107553867) (lf 6107553867)) (node (lf 15906676941) (lf 7969840194643703595022) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957261) (lf 810742499852582956) (lf 5435957261) (lf 5435957261)) (node (lf 1532083) (lf 963869282746941492) (lf 1532083) (lf 1532083)) (node (lf 712787) (lf 1022407285298987028) (lf 712787) (lf 712787)) (node (lf 1859795) (lf 1153024869035114522) (lf 1859795) (lf 1859795))) (node (node (lf 3959644171) (lf 112156629106693) (lf 3959644171) (lf 3959644171)) (node (lf 34638710399003) (lf 1080966172667281466) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388194831515674) (lf 1022435873675477028) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1720444884832075838) (lf 7969822198936891752496) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88255274378863047984037892) (lf 138547525812320) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13356277955) (lf 8053850190) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 124809469526084) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506477) (lf 1044957172629045318) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1253509) (lf 3408231) (lf 1253509) (lf 1253509)) (node (lf 8707655931444491223180) (lf 8486484153190006341676) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827885064449117683724) (lf 1135033558257041510) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1958119) (lf 6789122476433113088020) (lf 1958119) (lf 1958119))) (node (node (lf 1812111379) (lf 1080958476085460999) (lf 1812111379) (lf 1812111379)) (node (lf 101716973740181) (lf 8486529193584326639668) (lf 101716973740181) (lf 101716973740181)) (node (lf 1531287650886631444) (lf 1022408384944848918) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16980549813) (lf 1153018272367902752) (lf 16980549813) (lf 16980549813))) (node (node (lf 12684845205) (lf 119855827861582) (lf 12684845205) (lf 12684845205)) (node (lf 4094124085) (lf 9372080998813587701818) (lf 4094124085) (lf 4094124085)) (node (lf 17047478490) (lf 846773493613166640) (lf 17047478490) (lf 17047478490)) (node (lf 3195139) (lf 1153049059767681072) (lf 3195139) (lf 3195139))) (node (node (lf 1324080283297005574) (lf 1144039658134208519) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 918844288368394372) (lf 9371927891819419615318) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461640) (lf 140752723837016) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3473723)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 1144052852877934716) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 1135026961187078234) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 5682272792713718054926) (lf 2056429) (lf 2056429))) (node (node (lf 13624270987) (lf 3359091) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176731369614) (lf 1135001672419835948) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12322785372643846045710) (lf 1022424876948422668) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 9445818464107210014928) (lf 6936696430122569564182) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10256777027746147745798) (lf 98964099989511) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 8855355991966666555450) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 1022425977399590938) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466033208) (lf 1153040262600785952) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 4228128791) (lf 1135024762768031830) (lf 4228128791) (lf 4228128791)) (node (lf 16980091053) (lf 1035940071327137868) (lf 16980091053) (lf 16980091053)) (node (lf 107598678076773038304280644) (lf 140752723574840) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326221) (lf 1153030368875036732) (lf 3326221) (lf 3326221)))) (node (node (node (lf 303109) (lf 3359063) (lf 303109) (lf 303109)) (node (lf 1400995) (lf 8486340038001930223660) (lf 1400995) (lf 1400995)) (node (lf 14564270277) (lf 9372081016405773746266) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 6936696425724523053070) (lf 7584194605) (lf 7584194605))) (node (node (lf 1171471) (lf 3416479) (lf 1171471) (lf 1171471)) (node (lf 132503030833321) (lf 8855355988668131672116) (lf 132503030833321) (lf 132503030833321)) (node (lf 101553310987325458780586000) (lf 1022420479036063758) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 111830139851395718072385586) (lf 140752387751958) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805780631) (lf 102263507845178) (lf 10805780631) (lf 10805780631)) (node (lf 1107989973884518550) (lf 963872582892437562) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 103972048137830297584074776) (lf 138003608764448) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675347516) (lf 1153049058962374692) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2617548835) (lf 1135026961791287386) (lf 2617548835) (lf 2617548835)) (node (lf 4228259873) (lf 1144026463994839116) (lf 4228259873) (lf 4228259873)) (node (lf 108203214782563847118798886) (lf 140754334220348) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195173) (lf 140752388079678) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204805) (lf 3440993) (lf 204805) (lf 204805)) (node (lf 97318390292645) (lf 981879282807193644) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980235) (lf 8855473108646722584676) (lf 13758980235) (lf 13758980235)) (node (lf 15906480301) (lf 1153025967741452302) (lf 15906480301) (lf 15906480301))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 12550824083) (lf 8412697181293080428596) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022420479438716948) (lf 6107619411) (lf 6107619411)) (node (lf 2007157) (lf 1153025968546758682) (lf 2007157) (lf 2007157))) (node (node (lf 50031738707979) (lf 1026932871938015239) (lf 50031738707979) (lf 50031738707979)) (node (lf 32439015923739) (lf 8486529196882861523002) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698569883) (lf 1022413883576811558) (lf 14698569883) (lf 14698569883)) (node (lf 9445881521099734106334) (lf 7969840213335401267248) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063587) (lf 139647037456480) (lf 99517145063587) (lf 99517145063587)) (node (lf 14161600707) (lf 1144039658134208590) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 1022435875957178438) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375413) (lf 1153040265822011472) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384593) (lf 3228009) (lf 1384593) (lf 1384593)) (node (lf 11879669927) (lf 9371927868729675431980) (lf 11879669927) (lf 11879669927)) (node (lf 114912724082885) (lf 1144046255204139120) (lf 114912724082885) (lf 114912724082885)) (node (lf 13577312605488510992464) (lf 1153022669609173012) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013707411) (lf 1135001673023848492) (lf 12013707411) (lf 12013707411)) (node (lf 134702859493557) (lf 8855473082258443518004) (lf 134702859493557) (lf 134702859493557)) (node (lf 12618104419557713788998) (lf 1022424877619511318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147495) (lf 999900283083882528) (lf 8121147495) (lf 8121147495))) (node (node (lf 1548443) (lf 126452897726542) (lf 1548443) (lf 1548443)) (node (lf 68723570860085) (lf 112158239735884) (lf 68723570860085) (lf 68723570860085)) (node (lf 193520556769312) (lf 1022431476434206768) (lf 193520556769312) (lf 193520556769312)) (node (lf 3326211) (lf 1153024871048380472) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 126452763656294) (lf 1368227) (lf 1368227)) (node (lf 1026932878649892996) (lf 117655798022230) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992019110232232) (lf 17181925598) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 810742497369554988) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 1026940569861783642) (lf 7047028807) (lf 7047028807)) (node (lf 1958091) (lf 7674521152677973508110) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 3539315) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 837768491972378676) (lf 3288703017) (lf 3288703017)) (node (lf 1712209) (lf 124809469067276) (lf 1712209) (lf 1712209)) (node (lf 9445818464106941382832) (lf 999887088273063958) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1253401) (lf 1144013269854748677) (lf 1253401) (lf 1253401)) (node (lf 16577405079) (lf 981886979388588090) (lf 16577405079) (lf 16577405079)) (node (lf 9076770979996205891734) (lf 1022407286104293408) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1040507) (lf 7010555471708161441828) (lf 1040507) (lf 1040507))) (node (node (lf 4228079631) (lf 119855693693018) (lf 4228079631) (lf 4228079631)) (node (lf 8523341883) (lf 1144026463994642508) (lf 8523341883) (lf 8523341883)) (node (lf 134705812644037) (lf 1022424880169648188) (lf 134705812644037) (lf 134705812644037)) (node (lf 3195157) (lf 999917877149237308) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1351813) (lf 3227993) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 9371783753541599313964) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 1135032458745249888) (lf 15638143177) (lf 15638143177)) (node (lf 8389501005) (lf 999887087736193038) (lf 8389501005) (lf 8389501005))) (node (node (lf 79174434898054) (lf 3539325) (lf 79174434898054) (lf 79174434898054)) (node (lf 3959857203) (lf 981883680853704756) (lf 3959857203) (lf 3959857203)) (node (lf 132505178579145) (lf 1022431474152505358) (lf 132505178579145) (lf 132505178579145)) (node (lf 2007251) (lf 7674566195271317061658) (lf 2007251) (lf 2007251))) (node (node (lf 12416393365) (lf 1144016568860000314) (lf 12416393365) (lf 12416393365)) (node (lf 8120639541) (lf 8412697184591615311930) (lf 8120639541) (lf 8120639541)) (node (lf 119311374549144) (lf 1022408385884373028) (lf 119311374549144) (lf 119311374549144)) (node (lf 17249050861) (lf 8560118003799113007142) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013838499) (lf 125353386082400) (lf 12013838499) (lf 12013838499)) (node (lf 3825606689) (lf 1135024762163740750) (lf 3825606689) (lf 3825606689)) (node (lf 9076870068535266394310) (lf 1022435875420307518) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 1153035866970128452) (lf 3162407) (lf 3162407)))) (node (node (node (lf 598041) (lf 3539297) (lf 598041) (lf 598041)) (node (lf 97318390243469) (lf 94566053691436) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1080989262948466788) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 999917874062229518) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805715085) (lf 981879282806915077) (lf 10805715085) (lf 10805715085)) (node (lf 33538930286629) (lf 9298140896832749518900) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569923) (lf 1022431474555158548) (lf 14698569923) (lf 14698569923)) (node (lf 8121131061) (lf 1153040262198132762) (lf 8121131061) (lf 8121131061))) (node (node (lf 14698111115) (lf 112159112495180) (lf 14698111115) (lf 14698111115)) (node (lf 94905178115550791936065562) (lf 9371972912422530613306) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16980336845) (lf 1022421580158320678) (lf 16980336845) (lf 16980336845)) (node (lf 141304359002353) (lf 1153029268558086192) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 99517413531813) (lf 1080989263955099748) (lf 99517413531813) (lf 99517413531813)) (node (lf 5167947843) (lf 1135039055815114830) (lf 5167947843) (lf 5167947843)) (node (lf 108807456308923179341512744) (lf 140754334302278) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522869) (lf 140752388292696) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646761) (lf 3359083) (lf 1646761) (lf 1646761)) (node (lf 11879637135) (lf 1135001672419639340) (lf 11879637135) (lf 11879637135)) (node (lf 14027432133) (lf 1022395190134030348) (lf 14027432133) (lf 14027432133)) (node (lf 141303419363561) (lf 1153030366190682132) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 14161207443) (lf 1144008871808172039) (lf 14161207443) (lf 14161207443)) (node (lf 103915996881045) (lf 1080962874669400116) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 124809469149206) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798679) (lf 7969840204539308245024) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894349) (lf 9060679758) (lf 12684894349) (lf 12684894349)) (node (lf 8389107757) (lf 963882476886474828) (lf 8389107757) (lf 8389107757)) (node (lf 1859683) (lf 140752723509296) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 999913478834225208) (lf 3383707) (lf 3383707))) (node (node (lf 1384489) (lf 1144040758115811430) (lf 1384489) (lf 1384489)) (node (lf 56630151012419) (lf 9298185951520720978006) (lf 56630151012419) (lf 56630151012419)) (node (lf 893003) (lf 5903624713299868942348) (lf 893003) (lf 893003)) (lf 3473729))))))
set_option maxRecDepth 524288 in
private def p33063 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1240fc8b710a9125e24b90f7212a2ba456490fd0c5e1864309871d103e2ae43278af30dc21cbc3bcc8b50ef22154864481fa15a2c1c42d856915a22b2422290710efe207c24a8fe507f23fa457c50718e3a41c287ec4ab09422bfc3248ab8a1ef42b4583885b0ad22b44564872b1232162c2c686d115f210542008ddd0eaa15541b55095a15a2c1c42d8919122a196639583a90ce2425224bc85b215a2c1c5648ae90e56246448a85fb0c0e196432f866315fe2be41d4858b0e021d6424b90958c5a156c22d8459212a0daa24bc58b0e3a192c32486870d16289455c85bf052e0dfc25083f9016e1cd424b88b31186207a834c58320d142b685688470ef22314422877f116643ec58282390e560e84806836d21ed43563bf9071916641c2860c6fb0cc21d22856d0c106da42b284ac2d5212942b687d8b050e3e43543a788c10efe22cc85650879166421a87ac4010b69422e85c908aa18343d4860453d8a7a3fda87dc38f21f308e439590f7859e0e941b150f582c22b7429e81490e3e13442a750f381b602fa860c2390e564302878c5f121df088c1a550ed8a260cda875c43901011e1e3c380628e9f1c7c3a747e590a21f923adc72b07521d6a874c5bd0be9439e3bf87c8a0bb197482e50e58d8e0d8a871c65d0e914386335869c9107220c30850df8e061d5a86ec71d0dfa1d3284ec72b0da60b5416b909d0ab9436e3bc88b4a1b3128c33d507b8e42112431f907aa1af22cc39850d58cca2b22869c2390c59434684d862ca19f11247fb505d8e4242e482e908aa19b1cac11c83a90ce20d8c363875ca19708e41c590c78cae02cc138505d908a1d243bf86a320b9430e4618844a1171c842a585490c0e422a3a7c3a10e9d3fd638f874e90b7216c7fa856315b93fd642d8ae90e42430c55c8449218a3fd442d8ae9108a211c3bf877910a623148638aff096243260d68578a18f1d7c58383a1217e2b22862c4490e420e3c8168af30c763fd41f288450efe205423584a11591430e2b2885aa17f19943a7485b90b62ba485f81ad02d63c6285fc85b160a1cac85f8f1903063e8c1bf8a25046643061678368a17f06b457450bd878a22d445b87faa1731c7446088c50efe1de445988472171216e85d872b0eca1dac3348fe68ef71dec42d50bb87521d9285cc54b0a9217fc352872e8a7b113c56445398a7201f429e50b78e560ea43ae50718e6a1cbc1bf86e1144a41c457950b5908a1dfc445867a8a431c2c19b451b8a421b1428d50b38e3e1cbc858d06d215f1c7c37d86610e9516e62c185b8a15b1b8c39950ab8c7e1ce63718738a1531d7c3ac50a787521d62852c3ab0eb1428e3bf887f0c21213632582b104d9200e3bd884c898f18fc38f84c70e5e22cc3bf88451182200a263c44f0cca1c7c35186a50e92131c2a350a1916e211a84fc45b213b1164018509b88ae114c01850998e92131e2638846a12f026c1ec81030061425616b8030a12723143bc88472123113c7fb508f854619e2846d06b118d422e3568748a11316342c78030a10f1b8c39850858dfa1d22841c8931035420633c907f916a22dc446507d9fde222a83dc8c50ef2211c460877f11661cbc3528546a0f3197483bc71f0e9541d6151867aa0e71624376864d0b5141c62c48651208141be059826ea0db415c460506b915221c2440c8810c2141a620085b8907721cc449883aa0cf18444258893110541960598272a0c7133c27b50618c66417e38e872e8e931c7c3a4505d91661cba82dc8451186205282cc84520af230c459505581e6044a3c3c8890f0d414e16986d501fe0cc2188c3cf081d0c1e01f82150376079a07cc3070d820c4207bc0f901ee1b52828c2c906c5413e385811ca09b0b1c1984fe98e123fa2282c4ff0a0a1b52825c03d027e0202824c1bb03ca078c378830aa08f06ec0f2504380a6410a822d0410c5a1ca40b1504387aa1032820c72b046618b281cc22f207108660288219010140fe1178657207b1154316503b885e132281cc66f052940de0298433010140d678d86751e2540ce2c587270e021b52818c16502d20c3a3dbc43d0d1e17da201c8b10f6d00360a181b280030034001800100c6100c3c0880f915e203a39bc71d0fd21fc43bf877b116621342a4854b0d4a17fc39b502f8d6a1532816c7250c9a1bb43a2502b887a0202814c81d0c221dec4425027899e149c27b502591861fa2811c8c310a5131e3bc88c48987130c03c84c69fd73fac2ae5021894215e2804c5810dd218f4804501f85920c3a80ec84509a20f943bf882f09d9406e29385748b4f16242d350198e161b52401c71f0cca113c3a486ad0a8d1df63be8802a02f054c1b050159fde214a809c6e50c820e04398500d8e3e404a3f5c71f201a1dfc45990030fd61de446290138e9a1d3c35185fb0e61400e1ad86a720054046462900f916e1faa806c71f0fd223041ad900b8d5e1d32804c1cb0b35401e0d6833f078540162508574a0070d743008730a00310e42fb4fff8e3e2114423877f0ef222cc462872f0bf61d227fec23306cd3fee30888c5110322dc4404ff98dbe0cfc38b4ff78e423fd626885469fe71c840a9835c9fe31fe47f7c8c311813fb6320837f0e693fae26f84e100613fa62c5866f03fa17127f3c7050eb93f962228401092917c603a807b057517be2f7807f0be1) (ReplayFast.packedGroup 6 0x10560298414881f014c207440d80a61032209c05308251d6639387588eaf1c9c3ab475d8e4e1d727f3c7271fcd079601f81e486d71cac1b5455d8e5215720e0c58f03810f6e2c683da8b8b162c2e2411d809e047205fc04d017d02d601d80b4822700f408945a98b1216a22e1c58b0b8517062c585c08b7f162c2df41e3807e078a0f5c03f03d5079e01f81e683d300fc0f443f180820fc21f7c04107dd0fd602083f487e701041f943f780820fda1b1c72b06c50d96395836486d31cac1b450138e3a404a2d5c5890b5516b62c485ac8e8b1c943a25151809a4542898c03f226144b6325912ca2cf0de40a987371fe5381612582471c091db63b68012a2cb025c31651639cce06447715161882216341eb86d4a2bf1b54082809ca2bb1b548adc4db09ba00c28accf031f3a15cc7d0409d8c4a188c04e9088a2af3c0c7bb83bf1eb145561ec845d004a138a8a9c6610b6d454606e914f812e02fa13bc27904ee0cba8a6c239074a0a5a8a5c04d00a20a528a4c63d0396093a8a3c0530a3545162c7862503ce09ba8a1c4450942126a898c0690042079a782cf051c72124c78350e7809e014419b47f38fe6201489848b59fde218240fc81f116912ee38e84ba8fd3439c3f450d78dc218e438e90d6a2831b8431c87318e3a1cc289fc7dd0f9b224c3e6513d835a34ea399c71d0e65096612c862ca2770e9c88f505789ae152225dc73120ae12ea89cd1391f1d208e4498822a27316547c45137874242c289ac55502c542c638e90b10e6144ce15f82e6a2632334857512f85ce219e43388930fb944b601d803f056208bc137512b90ca22a43e551298c421a72893c2011acd43f687e8062a24b09ec141836aa247018c87e80aaa24319ac11c83a50535447e3348758a23b40943fc4845908a230c429857490e3416c235482190e222a4410511b835a3c6288cc89310cd445e33085b48f0b22843c28062a017402c031502380c6408c0e651158dc218e42c0830d0616070c1b685990e62444e43288a91171443e09c80808f4f22bc3d34899916e226435b479f91621e7a882ca2906ee28fa87fc063014643f63c78782a1cb1ba444dc8a911361ada3ecc8b70fb120fe450883e8f3322bc3cc483b8dfe13dc41d85b48f1f22c43c74ddf828a03940404d6b9bf635ac2d98ddea1ab039c04050a787ba13b2843c063039e408e2018782a0171e1445088289ffb0ae404047b991421ee2489c9ed13e20202460c147010121fe115837906b921de15888738cd60a5a41cc125026613e2397cff70dc617fc397454f86ba194c2a7482581ce06cc03e84c890370e2c7fe473f85ae0b5484d47358e4e19c485346538fe6201442746178af211be811884486cf08ac11681cc814302841b38aa708de2b7430b8b050ca643fc57446178c2e0db42378add0e4218bc39a88b5116e215439f47798be21d2e07281b28e7f2b2457490fd2191185e1b38aa7215a2c1c050861b0c2e184c1d485e3a1ca1d6224bc8a9107111be1b38aa70c36125a1b3c367160a194c55c846f088a2b22237c367160a1954512822b0c9a2bcc2c086531572191c57f87230c5e2b2432f84a30c2221fc4618861102a222c33d86e707ca166c124846e89a7217441244c7900a1fca1b3c4c706ce289432b8ab90c961c8c0509105117622cc45a8893118622dc411884510aa134c56e844921a9134e55c8aff15d2130c56484a10af2111432f849b0aaa064476d44c786ce28942698b07220a22cc46188c10bc6131c56e873f0d5e0dcc1cf910e8e7f192c57f865d0ef1131e32b84c71571178e1b38a250c962bfc2698b070cae2ae488288b31186230445c88a9113619743288af30dc202842f18add098f131c56445e3899a2bcc2c08ab90e46245426c84df15a20fd437e83e50e961adc1aa85571db11356449887289a7028430b86130e0a1d5a1b3c7230c5e0de4843822b06f21c8c3f488c106ce2c1c1d1900b06b10d9e05086170c261c1485240a18e7e0d9c58280a1144a192c3b044bb91821fa40e3c71f0e961abc1ac40a186ce2c1c8568aa704560de488288b9115220c445d88931036219c317891712261b8c88986070c061974330866515fe19243228ab915e60f9423585970b3611cc0678429041a071c05085e310ee21ec450885110521e243ba84bb00c614c427684d309aa004a889c8b311861fa41b38b07215a2a9c38f91130d5e0e8c1ac511391820d9c58390ad154e1de638f839f0e950d9e1b3873f16090d9e5748ac921fa0d9c55387792209421e4619086a22321542bb510f8e46186430b855d029244141ad910da04a22ca885c679053a0a4a884c8b3220f230c3f4884506e640be391839d02a6216c1ad860f205d4416391862f0e5e1cd4370837915e61944512510389ae151a880c72321ab054c2a550c581d2132c84ac07f0575216e1ce8ff286cf2ba430d849715ba2b242278619212a2c1438e885b0eaa18bc30990fd06ce43142a543678c32186c84a8b050e3a18bc30b814906ce0db43bc8734a18b4354422509595d2125c56e8721215a2c1c42d872b071e4254329864715722bfc22484b1218a1d541b381490a961dfe42281ad0efe214c2bc5095871e42b4583885b0e5644043aa8753212944062b290ffa18a2ae287bc72b0e8a1b041b150958c5a1b441b15071a11218b224bc4970ac6)) (q (ReplayFast.packedGroup 6 0xb3c36a52558dea48921b0c84f1006131c4658360a4a7072c3748598a4a3054c914436187463fd43a686090d5e0d82927c6e30e6549363778744a4971c1444bc671112d492637b889aa48f18b40fb909aa48b08bc1385243845e0a5a920c6f10da948fe117862ca47b032c055523b82a60d7a91cd091164d48de0e582e6a45b0e9c91650b78ce242da8fdc6e323f548d61f2859aa467078418751e9870e0b248f452318dc6417a917c38720a12b1e55b84a1158d48561c39214a45b08e439a85e30d8e48ae0bb836aa45313442a452278c7e48928c6c6f12319489682f906d0e99488e32792218de2169a305c60b0a8d487e1b5817706c5487629484f8a43714a4276521985920da290bc1e10b5148561648364a42742e43a652118dca1cca907c18f03263ab2906c07f00f6150a905c6d922e1482639b835a8bc719c411c85e2a40f05142a1920580f206ca901c77b1159480603a84caa3ff0e8485f51978716465a75aceb5032a397a8d3c4cf234d47c633290bf094247c48a151fd83c219442d651fb8c7e45b486751f98bfe417a1aec37104560d728fbc3390e2d47d637e852723e71d3480a8576a3e306642bc51ef85921b528f6c6e30a4e47ae399881f0aed47a611c8368a3cf10a4109900ba01612e28f2c80311961d32849c6652125478e31c86e120bd47868bc9144a3bf08cc82851dd83b209b28eac6f523aa433a8edc6f5239313448e451d98dc61bf429391cda39a15da8ebc64106fe1cc28eac803119647428e9c6eb113547263718fff8e5e3ffc2a388c5239147461d0874ca39f14ac2bb51cd90aa214c86d8fef20be17ec3a451cb9fde151c8e4c6070e91471e88c8596a38b171c1fc85bea387200c2a451c182c20da28dfd06d0e6146f60df81e2a3770f3c20651b9a2e212848a988bca36f1cc4886835aa36b22f48d9c77b222946c631d85270dce133c1f284ed08d6420c4195093a1261d228d7c18f1d5d46b611d80bd052d3c3e7898f0f092639028d5c8bd20bd46a63719170a34f14a427b51a591521c4c42ec85d11450fb632783ed0b4d468e19c8308a343200c3d9517f8c9a45fa854c3e52151467e86d88a4a33b051c2a1519b844e17ca8ccc6db0b961c528cbc23306d1444611385f690eb1cbc888483d889e135c43788752142134c41e854d093a066c27e51958f061f140f7519384720d8a8c8d1890a95463e2e590498c764122854d0a9219d46360f08308a317231485090cea313416439851878c821cc28c2c213040a227a397d0a121b61cba8c1c3e50a4e133c37384eca303045c3d38776a2ff1bb42d3517d812643ca8bdc093017d437e33890dea2f311bc2bb51778b2e45d62769173906a21a28b8c63f20bd45be82c873291431284450516da0b2417a8b5c52f0ae9459e0c88578a2a71dec2ba514589ae44ee2248546a24b39040cb8e24a247424488bd0c310a644560d68576a20708740f550f5844a17ca859c44f0a8d42a627688311091429636e852f0e254196224854aa0af18fc859504987ca165a80bc52b0e253d367a685b31f99400e29487129fdb00cc8914feb8e3a445232cc2390cb1153e391854e9fcb08ac8b348c38b12451241dc58310751cbe38e872e916f1ca47f548b1807e4122457c71d200522a637f90f48bc71c9c2f148a78e46405a450c6631fc9227e2c19152913b1c9c89d48978e4e4292449c72b224922462c1911691131c7c82b4367806e0d9a43fc72310fd221e3909102910b1c747f648798cae4192436c72721510d76391835c8b2f16042cb410d806a04322dac5830b69074e01b81d2839f00dc0e741d1806e07420e6c03703990f9e01c83e6814f00cc05340a9806602a2051c0330145029601980a4815700cc0554117808e045a05dc045017507c602481f083df01240f741d5806e07520f9c04903e510160258404880f012c203474d8e3e1d322dbc5830b6d205e45b881690c722dc43147b191861ec23c4c8c30f112176461886c906f230c41b47ad91861eb23b9c8890ee51eee44487ba8f2722243c9482b911221e2404c88910551dc64508770900b228440447c391421f0a3d0c8a10f411f7e40287de8fa320143e847af900a1eba41ec85d107920d642e8834903b217440e48839126220a43ec893112106e645481b890cb22a445347db91521f6a418c8a91061203645488648fef1fdc406487b8fee21f2421c7f7108520b63fb882c90271fdc409485190a221ea3fac8510fe91f5642887d48f8b21443e247bd90a21ef23b7c8b10edd1db6457876c8f7f22bc3df46b7913e1ada3d9c89d0d6d1ec644b86b68c23221c308478b910a18420dcc7b303711e263d881b880c71e2c03147838f12018a3c0c78300c51dde3c0806280271ddc00947738ee6004a3bac77500251dc63b880128edf1dbc009516987ca18ec3738473013e09cc0e1859a908f0e8c0a9835b0d6a1c7c1ae860f0d5e182483b88c5116e211c2a650bf8e3e42fa1acc72306b10d86391836086b71c8c1ad435f8e460d7a2a5c7210a95151e39085468a931c842a4454d8e4215322ccc5810b31166e2c0859aa29f01348a7511f8e4e447a879c04d21e5206e395881a90ef08bc43b475b8ce21d6a86fc72721bd413e027904ea0ab00f482a431180a60c42842c665210941463959050a08f085482347b7844e1eda208c0530821) (ReplayFast.packedGroup 6 0x376669d8d97077e35fa67fcdd91bd213d467f539985621a629cbc3e5080237229cac84f098e0d6a9c9c43d0d264e4607484c8a71f057c0ad8030a42f197437a9076a1d31bc490b4cc9886643a22cfc0470b3e38924f1c6130c360a5a2d2c6510b4d167e0248e470096396c664831d1c96167c37892e91cc2278c219842d1cce169472c49e38de20124723804b1cb6245c72c90e91cce16964f18e4309d60c1470a459f8096396c2cf92e91cc1167e82a8e150096396c2758e59085a415470a8cc90096396c1e789170b3e1694733538d89d639829c5c0e7098943a610d90e893c71c442ca89e2922f0f3c1f945a599920124723831d1c961c4448b84eb05c6396472185a507e54ba609d8509086214fa664d2e91c8204dc0248e470096396c6648cc7064e0cac192831d20a6145c08e52e98092391c193831d1cae0ed472545178a22145c36a52bba09e4ba282ac13520a90d8e0dd81e285ab135c95d423d85aa08f41b153898b5a08842d353878c9e0fac2d6532d8cae09ca84ec6db265922de369909c847f18ac11e823f116d4d261f29348a70b089c0a1834aa6374c6c45153358c72172c99a53838a5e21d29c0c38924994dfe4518716a6fb0eec38b537b8dfa135c7ff46a1a37e1d2234fc6a10c261a7a454c58311514de609b811ca6ef417c82c90b2a6eb2114859537388de45aa9b8c6f90a564dbe82f919f0e25459e255844f0cbe18cc82f88bb116622f441190c30ef6126c8b3854a8ba308342e8536d8ad21d729b5d3590ced469632f85830b9e469284ec55d08b642729b4c5d70e25495e3959256a6cf231c4328712a6cb3fbc86053638ebe1d12997c63d067e072c9975361a65616629afc71310ba16d29aed0770c120d62273c7db10ca226c17484e70e2d4d6e38a935990ca223a9abc2a3049d44ce19f9132a6ab0b3c1b1508f8c6e423a9a9c46b093e1a5a9a8c5e70cce1a5a9a7c71109d94d3688c884aa697207423953498b2e11ac40ec81d10d107ae11081eaa68f10e41fb53458cba0e7c96a5343a1664d0640188bd0e714cfe3938705267b0b1c36a533b903a225299cc22b06b14cde2e3829d0cf14cd646488c7223221942cc87152347070c8d15315853a4c5298fd31f11914cce0f0865104d9218e431888ca57f4afc46353318bae4cbe2cc932b0e294cb62eb8596a657218c45251c7a38e22aa994c145264f039c0d953259fde41da991c2cd021e0c2a990c5c90b2d4c7e43e8678a63b0454826531b9fde1d2298cc6e5262f0ddc3985315838609b290bc651242d41f683e867681fb03fc07e86d4a62719bc14952ed82764bb2245c6130c3e123223ec48b08fa18b2988c2d5047a0da2987c033019e1dda986c2f902254c2e21f85f50b5a17dc32285f4a6131bc42d653078cda1d7297fc7830faa0aaa25ac4b5223517662b98fde8ba3012401b81b70ba207c43df87b50eee17640e752fd835a3c5a902c0e909953a1600781ee9c2705140d947798f22029225ad0df096a051490292fe896b4bf433984b504820a8c3bc8f6c896b3f6c25881811fb63f7c70984ab096a02ac3c8878d030605f40b587a10f323e8c7428ee125b604b40778e65021a0364170800d1f0d4c162f881b294cf14bc2938a66a607195c91f530180fa06ca97fc1450a814bf63398824a5f7409497cc7f907853f8e33a8fe28ba300dc2e885c9210d42063199080a5ef107c3c252f58c661b941be8730a5e71c2433781fd0b810cd630c862b04d90cb619a86c706594b0609680ed09ea045a06bc0d72581040608086d4837f06fc0f352f18b42079a977c10d0012028a976c50902394bae18f83150da94ba619286d4a5cf1ef43ca52e58b460fca971c1d125c307c496fc7bf0f691e963de87a4a5bb06dc0f852db810a02ea96cc08f01ae02fa0e3cfef204a071a96bc6d10d860cca96ac72325a6220c3f788c9038d4b4e35586b325a341dc967d01106b14b3610e81e6a103420482f52cb843e0792964c0e5001943ae02090eaa58f168c1fb52c595520dc451352c386f60dbc51e52c1811e02d295fc8650e294a962938c3ca5474a8c95252bd94660dfc5a952bb8df214ac27b529586e64a5295cc5fb20ed4ade3d888a2a56b444c2cb52b38d5e0d62958c13f05ea0d2a739c035007200dc73952af840607ca956c4271bc94aae3c188510bc94aa662985cb18814a9e03b807506954a961b98a3aa5470dfc1b88b6aa5431b743758b06a53f456c28e529d8df642bc8468890a53721944635299836e073294bc25f03c94a561b88a6894330dfc1b9837d14314a4e020803b09194a468b48c3aa51f0e84946c1ad25173fd4944d0150af14a1e2508be0a4df08cc93786c106d1071616081c505d549de1679276a50b133c2775283821a1e7c3d44e39833638e2940c239245d496e92d874106c949fe36c8732a4bb1b8c8c3525b859e0e9c92d925c86cb0b3c1d38364a4fb149c2bb527b8c7648d293cc2bf06de0d6a93bc3a524cd49d62248472a4e71bd43a645e38752178a938c8570aed49be32a838d0e8949b616783a5243d49ae0fe8336a413054c904526981f60472933c23906d5487e11c921ea4cb08cc1c58362a4c71d1c2b75261919622f47fa874d0bf61a8c82f520986e60e74904525f964e128458b525d8e0a0e9c3ac525b8c420daa457c373115d496632a8744a4af))) (q (q (ReplayFast.packedGroup 6 0x321c2e68d310d2a130a234c003072e0e0c00886550d7a15943a28ccd08d216242c683f51a5a1894120817504e2321c2e68d310d2a481421d93ac8b9b119c06780aa88d30e0c1cb818d015a000c2c486550aca16341fa862527e21b3c36893d908d20414844806b00ce150a234c5390a0e34d21c1c6550d7a0e5c31286d1030205f4139827127d60394006830a8023000c32a86bd072e159431293f10e8a16242c582410e5a1e443ca87a10fea17342ea827304e24fcc9f5801102d611a2008c2d90baa16242c683f50da2162c35e8d291a5a321c6828d39070605c42128ccd06162bc40498cab01862ea400893ad08ce051c2a1843b1a612ea60908ceb06324e92578caf1021a04849e58cea95e303ac0769089009e33aa2eac175030234122e6c7910f42000c32a83970e5a17340c080ad030e34a466680ef0baa34944f2c2e1025604322eac1490c4a4fc42ea939b27f209b22eacccd01de34a43ca87f50f221e8412082d9070604341a781211a560c6467545cd8b9a05240018655072e18941388c8708d34b2423445cd829219541cb8625013e09cc13893eb08d20be4964818c88d31954312839704e209cc9f5858b0b121af43a293f30da2000c2b2858d07ea4fc4185932302fa34946948d2d1a720eb469585890b160ac41418ba9013a276c4f285cf13bd000e2c486550d7a0e5c2b2858d07ea158c31293f10e8a162c1208cf127e62bc413993eb000605c417c810f08d236c46888d9f1926361c01c842501964fbc09782130f221e1402480431aba09fc04e44698caa0e5c3128af104e633c49f586bd0e8a15942b1800305f216242c683f508d20eec6c54469876209041cb8cf10b16162432a86bd0e8a4fcc3128af104e64fac2b28563000605c417c85cd056211a20d7c791035e1e122e6c3bb1b2511a601c85890b162ea421283bb191e34346c480cb010e09f40518d590f2201241038785035e30ec61c85cf1879000e16c858b0b124fcc0d3858d07ea1b4435e8241031a4f6c1858149278a0ac46728003192e10941d88c9504fa1734062828318fd000e2c4858d07ea4f6c001846907623362234c7690eaa338a001c0cb02920a742c4858d07ea162c09480030f221e3c3d0810d000a03b41d893fd1752109423485d50f014ff66dc85dd863233da001c1290196052414e85890b1a0fd4051808300060024042810d0f460ec49fe85dd18af0a0c65d45dd8b12162c5d4842508d21e1c2eac5d50bba315a9fed0f3197133966508dd119ca032c9fe80ab08ce130c6f253fd82521e443d0810d01da0ec468083191b8517366408c8b0252012410387870f4604341d880ed192a0c64641401181561e443d08805021a00140088fed07ce176c2e68baaa78b162c2c493f31b62335c64982b10b1216341fa8d9f053a162c5d48469278a2e8461c84670a5e36946d4843b24094f162c4858d07ea367c5d485cf278a2e8c29784671b5236940a390b58876150a234cba90b12162c62c8c1f174a317c274865b08921534233846921694fee43e884a9753162c5d483e5175e4f862e48baa9753175c2e583e517512bc62c585890caa1af41cb874519e24fcc2b2858d07ea18949f886d102ea02b40c3825f061e4f849fd93f915e2333c1dd8db11b3e2bbc2ca8d4695df16242c58aee95e316242c58d871b26350c9d082e515df2bbc57985cf15e14fee66b86bd0da20c3c9fc83bb19a54fe636786d104460d2c0338139020a42229f0c39719e2097c312884ca24f4f846e884211bc934fe69f91271aa54fd61729298a7e71a442f74cf18b12195435e83970aca16341fa862527e2187436786d10b1609c41368175015a061c9fa8cf12762088418585f500d642240828319052533d6098812919c133c69f98cf519e20ef46684cf199e201fc03d821f0a86362c9fbc4eb1b2133c636885890b1e1af40f3830b27ee0ef4685818f19e14fde1de83b1063235ca9fac62527e21b3c36885890d7a0144183908906160c740824cf5a7b636c46b88d871a22335c6cf821101a24e6c09480ef084a0b6408687a30f0e01240238d5d063a33d29f9c6d10b12163c35e83390616079c03f807b0a860eec66b8d9f09d636a29f8c03f007609ca9f7c0cb27db021c05153eb8b12163c96653e98282150a9f3c0d5018e32fa9e4d3c915f1333e9f38cd705be333a9f3c2e105c6351a9f2cda50ae636a269fc20d040e34fa9f1c039006e352a9f0c429084a372a811c1b720454f7e06580d319354bbe3cf92eea7bb12241fa53db806a00e466d53d9a75a33329ebc2f927354f566f285731bd54f4e33a92fe9aaf355c6bd82031acd355e10882071aad4ea621893a89bd334d46f1cde30ae637a29e8cce10ae6337a9e7c69323354f3603e807f06954f2e02780fb21114f262e48afea78f16242c582270bea01f41a5539b8b12163c9cd4c43a78a30e42eb8c42a78b172c2e78c3aa78740943eb53c18b2a34b267cc04b008e33e29dfc139277b1b0c367858b0b1a103c28f53bb9bf24ee66f787111b2d4ede21f85f4a76b1d543b453b3867e2ad29d8c5890b1e08840f351778c760f948bb53af9ba613ac6f753ad9a5a13ac69953ab8b1216341f953a98b1616342818410a74f37bc6f385731a754e961ce8d2aa747364c1df8d7aa743350c2ca8d8aa73f038c262539d8f7e1dda9cdc21f03cd) (ReplayFast.packedGroup 6 0x3bd6384926a9dd73bd41d983b51dd53d3e2e78c5c9deb3d3c1db8ef4a9db03a415d44e387b2138aa75c29321e60a6a2ddc3630b7616a2a74c029017d2ea60288ba8a9cf02fc148538987de4e242fb85a6a9cb536c03f843903c616a2129c63704a520f63318401107a16e2a71c72109a222629acd3590e25538614d94df81b60aeaa6ec6dd2349536e2d6938903c543761d090dca9b3423c851888aa9af089c21985f8a9ab192c34e51dd846247720ecc2c703b25312a69c1fd285a0cdc197802d29a304e408e54cf83fa1c24979832f0b8e0ce438a54cd8cde0a4c99b85c0a99708e482854c99e063b3c0c88e50a98f19ac158864b0d3209b42e381c3213d531611b81f70381427e31c86e10b310b3636982cd213e1572a61c2c9232d530698f86f50772175c95fd2bf242d52fe988919703c952f6323886d0d721d12a5dcf711f1e4f34a5cc2270bf14c7e32e8631242e175c98f54b786de18c4a5b87e9295552de0e5822b26ad442e33792f303fa171c885549d91661824a4e54b5845e192c31654b382a63fd43a686090c0e1ab42a7542d9fd250b497952cd8cae4cb49668270a6b74d6c33c50f78caa08cc87b54b18fa222fa8dfd1bf20ed52ae15f837526713fee38f8ffaa70f189ca5540a9840202a2177c13f05dd4cbe374932ea2c3014c8b0530b87224e1a0e3c371038d1a8637a86a089f714a427d52d3844e4c2a951c60325a542a639692a291871b9c85448b18c2a230a10ac215116152260939488890710d424150d5809e4352a00c12b28014ffe06693fea483162492040a78192029a9fac20127e94dd619c9374a3331bdc8cc41b98b0e06e23c4c5870f1152460709490a8730884a1c54838442520a978c22125e10c6e09a831aa81f10dca07529984024a6284ec631213911a630a8468a61b04fc98648a98cc622a29a8c64526a149be1c6926ea5b7030c96d5297843a4a5a8c2c6fb2309227e37d889e91231bec448486d8cd221b244ec7051139167e022859e922f10b448b54af886e4eaa983c701260d47f637891fc862310b41885047807e411aa56c5e70ed13fee2c18ffb215d52ae080809b02c552a61d39354a8f30b34a3c54a7a1361cfc0ac8368a94b1fc4401854ca2671b7c89954a38562432aa50c75f2059527e1589244a93b40941ac549b8bda0fb29c3c6f103c221e49c38235046200c4166810f061d49361c9924ca93350ac2df52d18bf6180496854978e121712a4ac43f0a8543b67f481fd21d9230611188c0a92719bc2e15491843a097c15d548f844a17e2a46c42701aa1ddaa45c43b0a7d50e621c9438a91313d40788116a90f011c0938784a443078c91081e4839f06dc0e7428f84760a3c8b2548581ba45ea963c439258d520e2d181e6a90304cc3c2547f8c961a6aa3ec02307dd120e02080e30906020401183f0a8af038ca2b502b844a40aaa3dc09b013218b2a3cc2cb006151de06e84c4a8eb192431654738c7e112423550d5826e43528f7c72b23dd51c61be833f2282467c8cc5041a32e4104a37c15d02b24222a36c44508d51aa62c6858b0d9e1b0c28c8299885e103a148c2990c420a42308c6ab0d521842a35c5830cb6428a9c6ce59271a3852a34c8bb28cf44642cd53218c624c82a32d0e3202a15eaa31c0d922f5469637f85292349518631993188d431b643504e5f9cbe3f4c2498fca9077172c41d545f8a260472420c787108214daa2ec78f2845516e32285a8a8b300b42065457890602d2080c1030201514e0429452a8ab01ec03b81b2a8a7030c052425b84b618b2a28c1b703dd513e21d8080a89b117c052544b8ce6130aa24c5b303e5511e21881450a0614eaa22c791014a510e22f83eea883021c06790fd284950fe01280bea87b037405f4275828a150a135c26b0c3609d2a1dc7090be950e62d185f4a86f051ca0b543588720fcaa19c0d9017d16960f185a503cd50c60a3942f887e14faa16c433081949061639240a8570f3c21683eea853120c2625427886e14eaa12c0cf08ce0292a11c087014950860a2941f81b206caa0ec0fd0239506e19183290da90c6e079811c86270c6c18986d4a833088481b5417844e0d2a97bc04b25ed505600a801d01010bee17d82ed0da94bbe3c792eea82701d403c8542a8230f441f8540f89120fbaa06c2270be90bbe08982ef05fa1b52a05c507280d502621d813b0a0e14ea972c43925c90d8e10a8362814f021423380a6a80f04ec93444fb8df2133c36e8717114620dc27d54058db21cc20e3c39f0456071aa01c3d307e94b9e2b38177205909ee13d82870c5902a605492e72531500607782e302194ffe12480a6a7fb168418353f98276141c08e53db809246529ecc02f03cd4f2e28780ff02394f1610081b703a14eb6113821f0b5146ee21691baa05703a481553a58072108c3c3537599e20ed46cd532389ea3402902c3b7076235c26dfc27d066134366868d71077e361a6c4cc9b0ae63272686c3bb077a35b2678c3bb07623622672cdbf0ae636f2671c0932111336668d85731a3111a63128468999f013c02892d6987713449ba4ba9809a0a6a578cd8f0feb15cc6c84795999e350c6c382e519a517560628cbe88d309cc9f58270870719d46984011999a04b469940038caa1af41cb87450c4a16242c682410aca0fd40018011070634b4234818704e2)) (q (ReplayFast.packedGroup 6 0x575688b9228aba3010401f85aca36746cc456558d86f654f20eec1dd2a3549c629795ee925b1b74ac6492b8ed61c9c32a83972ba224ac2978705125a2c5c58784d1222a215c9388b130dda547caec833f153949c62eb86312bc524b6382876b2ba224ac29786550e4e24b4a8f9271067e57bc55052718ed61bb4938492d8ed65744495852f2baa1dacae8892cab1b0f948ba954a925b5634495c0030caa1c9c495892d16221c14aee95272bc953fe39394feabdf577c88a55ed867e57aeaec95e990ae4452af2c6dd167a2d3c551833f2bca2194ac28b4d0cda1c9c11783ab03fa18b4935829b055e453aaf3d0d91641579642490ceabc71b7442c8857223220c4432859909de1c6c0e182e3020e0ce407c8a9cab1b12c4297958d2bc306b42be558d90b25634aefc4d110aa428489d55dd967a2d3c5a5954b2bb7560c4305271835a14bc93895d98dba20c4432871b0e2e171c35690a7a14e169aaebc26b030e03e2aeacb591686230e26888c2a33b4f348ce55d3835a14bc8bc55d18ed60e5cae7c233295154b6267952ca43b133c90e491f858e247aae6c29d2aa5572e117924329d64b640dd826eab9322e441884ecab8f05848f4477589aa198c44185b7089a1dd40f755c582361374082534fa0920f949a755c38bce4bca924c583249156bead784ecaa8f172c5d641e183c24c24aa39232ab5b22cc86195acab830cfc54c55bf827243baaded50716f556ee87486912aa556dea1585a6a21341648f142cb8596421e31186d4924710ac42042cd86e64422165c2cb0599247e1c8918c896751e436a44af8dc61c7424cc4cf2a650cee30686b306b108b611682a329564364566422d845a0afc1618acd088a12ba116c3590c12183c11684af09320cec01a803705d512663078609009601144c284a3093112be48f8923159a128c86c82a92b6d0cee84383c1078a19ec259833b067a12bcadd5087854e0aa4adb84af0cea4124843833d2b771e143bb87910eda028c1ef8472a10f0f0c17381a9210d56de23595b708e156e61b995a0ab6f0f7c051876d0f1956d60e185b9853a09ba27ec4fd0b7204540f68336a99b07e4a6655b38c9e1232ad8c4290f0956be2e383dd0b4d56b68488b2c935b070c13747a58f4a04324d5c9ab135a2b6ca938c1cab570dccad4c6e32213442439955a78386093a84ec71309ca4272ad2c5c725e5568e02880530b8922de32d88b6ab431cc481788b2ab3f4c2c5d7516fa2de424291cd1e31166430c91c559d867e53daacdc6e3168a134482f88b3218642cc594559982c2530aacac4d12b29565e3199230ab2b544c2a45593859e0daaac8c1bb0665563e37b85b6ab1b2cfc88c954aab170e9c1c244b38966032c33d860708e15626077810cab0f00d401c84f0ab0b173c37b8714a9ff1624a8e91fd0ca219c411794feab07430c86755819166430c914557f84660e2ca54557d900655ee0a99506aaf3054c1ce9278aaef02dc24c55758cbe19e2ab9c22b10b554ce2c19532aae30e741ac556fa04a48ea3bac7c50ee9531616894c4aadb0e740a9956ba0ca55a63299278aacf08ec11b8030aacb128ca365173a2e6166aab1c2c70611558608384eea9371bc4a4d550b82a61fc4401950aaabf18f42cb5275873a52aa40ec81d24e954861ce95208f6713b441a87b2aabb190c1b786dd03960f9489988670b35556e2c186631105556695b94f6aaaf085407c555589b21b52817d0c3204a40baa8bc5c70b96545aaa9c3910de247f487481e1246646349d6843904d602bc825555185a600c2801c6dd20054d66115836f049e44fc89947bda6b2423a254d2f318550d9e31885810e46197c22786770a9a12a442587832232220c3de83670b3153de36e94f6a437133c90d55318dba54c2a9dc65f2a750ba6174871b09d651b2aa5c3e5213944462d485ad2a964442aa7c36f226555360fe832eaa9750ac7f455498e1207f419954d7a5e6535c7f4554787ba041c27850038df2400aaa2c5a90b5a0894a158fe92001550e03e954180f617e2a9fc6370b3221ac40687d1111e093c3048678aa7b18dc0e585d726621664357912eaa77128c33b55398cbe175c31883e509464274431c8630ced54de11790c6aa6b0b1c8fe90e92a3e46349d68709200154ce37f889aaa63160c37b94e2aa5f19b438085c0aa5b14a4277552b8452220aa94c10b05d1139e36e84e6aa4f4c2ca8f50678892419aa92c2a307894e1e9c381010c5a08ec0b155238ce20eac7f3552189a2054c224854e88c7118c33d551ba612546c2d4551fa3fa43a492083d32a35487637c921caa3b47f4874951b88720fbaa8cc02d02c548ce3789232aa2f4bcc639551583ee53aa81ec6492079544e0a49276aa230e2c87c550f86da43e2a86c38721f1542ea838be6aa1304e4a0b40e181c202d2833d06720c9477e1e8845c870b0e148ef550789a2113c2a650d98cbe436245bc5cf0cf108fe11f88b706d1318663a8c610b9631aaa82c5d718dd499e1d49266aa031b9c1f2950120c9540e88c908322d14cc63189330aa034d342cd54ff87a218b2a7ec3d107e953ee37386310bae13441f284490b2e4d342a641dd83ba00c2a72d4db29ca0fbaa7cc3d107dd53de37c85290e2d53d62e381c30b5153ce029840b006153c62e794d8a9df1724639531382760472935c1fd2625) (q (ReplayFast.packedGroup 6 0x1ccc1b98649117222cc3ed90c3220e4a44535913301660ac411789aca0e3158483853898a7252ac7c68529159d4a4656a9091158141c636e91d700264a4445990c320e14c76598959d154541c61d587050c9219a4393931d059e49dc11c90e7029205740ac94eb245207dc4cf909b20e14c769c48b3ca5231b748eb88b3204a0dfc115885b073a52ac56a40138ac2004a3bac5291f190b3643284970a520b32226c39126e50ceeab3862c80271d7c94880132a4e305a166d31d29ed004e9489491059a2cf4535888507560b1c45990251172219441888bb09aa4464320822b06e626844ce871d05b2117c36e839d10fe0cec1ac814b029e1ad435782c3299e30445e086632146113400987730fee1e8ca9a85350a66043427883e70b9616642db82010ee954d643288310dba13bc38b834302194c7619c931d09f10b3636e82cd110a0dfc45990c3204a55cc9c442cd859a28caa93c75f14fe52445a983710456054c42d95218ca648a2a7ec3f9080253f2a7fc5cb188d53f67f48c46a9c7153c5e854dd8dba4d3c8cc54bba3ae417c31f8a46a9230b241c383d0a5230e449b99290a71342445905373856254da2a7c44f02a60e742a74f99822a3e622a6c4d12142538c1a9854ca5231d7c2b35249886a0fda91fd0c322a5468e5888b4b22f20f94ae4517996a6478c5a5502989a2428486d90650a9a47e45ce4fa795822b3ca1694dd15c93e6619c904c983745e48484b89867257624a6d17924510d9e3b5856506cd252e2559373212124ae19f958c8a0b08bc43c44fba92a10fcaa043d18752464a1b3c92b0a0a0d9c5cc89ab17190d9e495876b0e4e1b741b3852f13562e24376864d09f62ac41b782bf067e19c44a5871b114a1f6417381c30b5a16a4a1584391fd24e245c583d10f7a253c522494b8b8e173c9798b8a89f71b741b3852f0e0a252c4a68727058e549c52287bd1716548c1d581fd1fd243b477a832f07f22df408a833909f52e26495876b06ce26ac36e8b890bae306c558836f067e54f452283ab072e0e74a5d4c1b971218c42eb852f0dba1bbc1ca82c72bd22034432859923461c6a4d5c52f10bd0446163811106920c2a4a8c66d0b7d217e42f9114929f1954001923e90bf215485092508e77070c083830e86cf1c8c39386dd170e134438283670dda193433895230756217c52386370456253c5cb873b2921253e11582a30c6e0dc49798fe90b8e50ac2d681c326b24d5c55987cb058e2194876900316fd217e32686ed0b121c8c1cb9535045e2acc316836f057e110c2a388490fb649248998b9703865514935436789a2253c4a887270dba2e542eb86310ce2217c29a8b73073a054c32f957b1096213c43e84c70cf249e415382a906cd217e5ca85d70dba217c5238371054654fc3de81c303962e5c55994d70dde0e54ab1485f8c62175c26886dd0caa000c1cb822f0c5a110c2a3884b1092446441888650b3213bc38d81c3020e0ce419f80f915651cee2278b728a0b24ac3b5872710be306c93887052a460eac282873b14e20dc44d54f898e823e624d5c64d0dda1624297839d035a15dc42b95d906720cfc8298adb072a41349fc8f8c8e771dac282864d0dda164460d92710e0a14bc39395ed135514163b5892b183649c41d5852f183a0f942828a7106e2557456d8395073a3e247c6843707ed14161d595230ce21dac393865500060e5c117862d29fa0e743b58f891f4e1cec1b785390a0a0b1c56d4dbba05251b260dc92b0ed6304c60d911114f5306e2248655072e08bc1ce81532ad64194573884b29fe4464841929090bf24ac60d8dbb0a5e12c4a9083710546217aaf0c87d10b15486938892d096214bc3b587270dba29b4376864d0e0a15d442b88312bb20ce419f8a1d072a0b1c920830b270f1334ab0485f873a06b42be83c50efa217a6ddcc1b0c6a24ac391938714d60a8c115839d0756130c5e0865f094611146dd47bd8cb6173c37b87bca70f306c495876b0e0a0eac867884b2232552c8888671069a1c9c53c85890dda19349c384c314b20e740a995e2a9f71bb4a78c64d0b5952462c1865b29e1444611583712a41306e3b5865500060e5c888852f096249c44968c1b0dda15d431a872710b2420c43e8671045e18b4221846b08e20f7404f85a704e2171c14e867c983712c460d93ad90b2578260dc6350e4e420c43e8671045e18b42218471013e09c414e867b0cfa196c2e392f3183524b629786dd2a96175c49691190d5a22ac38951118ed60e5c001865512561c9ca7d87052bca303c376953515aa0cfc33883ab045e18b4a9a8ad506de268c1a69387073a3dc49d692a7279a412c006914f22220634a489242abcb54e45e054fb8ed60e5c001865512561c9ca7d86ed2a6a1c141a68727073a054cab5867107564e1c26195e3158153ee38280030caa0d34393839d02a655aca7d8ae30dde19c41d5938709862f2caf1c4a31da536ee6dd90a3111643628a9c15320c924ae3b586dd125657748a98b11162e2c3c515852f09a2445442c885710fa20c427683dd2bc6423c32f8b0aabc7171c2eb917f1625454eaee95e30a5e454caf78b42a2a7578c297892b2bba18d425895e514620a8caf391531129579e33d867d0cb6171c9798b40abcb49c4af1c92b2bba2cf45198b4f0546433c31a884b10fa579aaeed0fb0ed5) (ReplayFast.packedGroup 6 0x303c32386551826305c535444789ce2b5437787470ed2191c4d18b870e4a1b74163844714d656ec607863b07ca191c392866b0562253c1178443066a09c40e1809f269648d2223c4e715aa0b1c3a38769073e08ac1b88447099a1ad4267835917d2131c38588cd0daa42bc2c58c108897569c18444478cd61cec0e3844710c220bc451858b0b123044a6e8c0e888f1b7437a8371073e183416182c50c8608ac2738ad5058e26844ce899f134641dc96a88c70886112c223862d0ee608ec11b87a32a6a14a45f4870b22b9305e151931e970f004c5c38bc189a21f7e0a983610a911ade0f086dd0dea1adc3ef86dd00261bd48e88153205223123efc39f182e0dcc31f91bf0e7719945e046b780261bd45ce91c9170d07860099247257a2e7c60c8b5503c20e54ab68aec83c3004c5cf81e1205a31041f286b70e8a1bbc576833f06de4c9235bd02d1882191c32a8c4f1502175c1b88fa5268e3e520f0cc1903c22bb435b8a8106de1da439282b10cd6253ca5183348d6f0afc1b7833f0ed2191c268872100262e7c36e955d18821bb4ae18c490b061bdca9886b7114a1f7c38a94f5226507863b486471832004c5cf86dd0dde0b1caa28a8102a6134483288491062078462083e50c76540439d84f0aa8b004c8888b9ea6a718ec1f284490cd2191c867884b2232420c9a99048a9974d1c1fb84350d2d4d4e2e39352a937200c86753259eee3e549e683f6a57b491c951d24b25271d7c1b352478026159a8f2c32115460df45a95075aad64af26f6c66520ed182e44d90a10c15183638f860c8fb318dc83a45a9857e0dbc391833f0df214a426786dd29ee22943ec8899226616042c18ded1b4e070c6208c490ed21cf42f385a8a3b71d9429c86dd17f62bb45aa84cf0a521be419f8723057e37b4aac4889a3ca2222009c56500250a260b092768027004c3b28289248e1bd429c91db17f215848e48be8a48f004c3b2853917f614a42b0856d1fbd476e29485711fbd45be5fa8bf914c619746fd50e797f2475c5314feb8cba18cc8df4f87a64a22ca6f9d0db0e650cee37b866306750a262b0828893970e5c9b947eb8e5219ac81f46278e9a231480790db0c4e475c1ae8b528c4f29fc51983730fd5139e1cf86f50e3e139a306c60d0d6e226c26388c726b9139e19f82bf06de189c273860d8c1a4a8a313c39f118e49ca2dbd4ab15010cee2e585b68513159400982890676189c93689ca8c4f0c84313433b86760a22387c6f50a9b19748df433b80261b7419d89cb0e1e0e6c1d094cb18aa0db42a6470f80260cec4e5856f0eca0e947db433b873a15bc3b28df30676189e3138c1718aa2f44354c15306c255ea313c6dd0c66153432e86a08513004c144870e8a9b30648b78bd286430dcc1b78aea8513004c354864905120c8430f854d0e560e9492343218512004c35486490e160b3c39583a524ee3b7c873946e85130a247c380130ade153422b86230c3e18ac31389cb073a1aa432487650e1637cc7db833b1f460e6405982b10d3a09bc34c9151052a0c849fe81f722b93e1e00989cb05121d942b7866b1bea37dca5a83992ad63e8a76fc66b21a53b667d08f951cdb13ac73d4dfb8c820dfc8df49d388724eaa144c013051254344e5cb3d16a6476c5aa428980260a24387cc4f1826476c626454d93ae273c8ed89a28a3319aca5a447d8a3a146c26d840e86771b741b98c1718aa2f4437a874d089e1534462428980261aa4144856f0eca0e7422b861f0c921134ab58fb708f211ec34b869d05660ad419d83490e1e525481b851a867709f415a82b30b8e0d34163870b13a60ccc027811b023202040b190372936146435f8fa303120cec0a98e6d1dbd0cee60b8feb181d0a26226866b00261aa432482c70eca1c2c1ce856f05120d2438789cb06750a261ce866b00261aa432487651f6e11f414489d30d3a12fc13a8dd91bee18b223ec0130eca11f4ab149cb9396150a4e9c66b0c921c2c15982b504fa0ccc02781190102272ea4a84bf0d2d0a26335870b04ee0a2434c833302325252387c3191f6d0cee28e851b0d961b3c26e84db00a60cea354c9d31396476c4cf447d873a55ac3358649069a004c3b2870b0dba3e1c7db87110e1e11f40bb8db71b6a551223ec6490cd60e747db956b2b1a11f434e847f0d523b6431681831b6d11f633586490e160acc15a827d0666013c08c847d0d524e4c6fd862c88fb19249498697206e43ac28c848d0d961b3c23e558daad619ac324870b04ee0a2434e8333098211fc08c81b31db155ae1b9956786e229fa76cc39d22ae062473681531832305c5358bc10c8219948df4e6d9cda13ac76c55638ade3f7aaa2c62d28f60a240b180fb06655506393867121a554fe0b09214aa7b14a47d055278e4e19c481f40138ac2004a8b6d16d2121004e00994e386ce492a948c865200526b638287588027492c2b0875f135a004c5a983a9139e272c32486690e4e491e11c927702ba0564a759089248d004e4d6875f182e004c5758649252229fc059836f056208bc13794a3838644cc3eb90252af14a46009875f135a305c268822b15d60dbca718c16935b15844d6507194c6567450f49ad935a41c400986dd2a4e1ccc94888b321864244a51552786da0df49b98a1ea9472964a518b20a52329aca518b3c935b0dcc83880130dba))))) (q (q (q (ReplayFast.packedGroup 6 0x412457145db87d2004c5cf84e715650fa60f08563059a0784acc8bcd0eca0b340f0872900261b742ed8bbb14c614e41f4887f16620f945a98bf918aa0e7c29494c11f8631349a3864b29963f8433394fe87d30e44163951f231a47f487486512a3a1bc4ae88709068e0d241f485f70046020415c955294c72f3441d81e10e521c2c26c92410026176c5dd82cd07221d9436e8a6307ca2e1c5ca837318aa53046264b95969e53045aa4b87845e192c33582b1299609c47af8181077a3c322edc2cd07222f343b280130dba2e5429c8b870bb63e8437a839f0a522fe49138b7e972b0b341c88bcd03c21ca426c870b24821b7400982cd172a1c2c0f084d90eca20ec7c88a6307ca3e54a15934707ee10dc28f83191341298e36e8c3f14c631025cac765173e2e545ce8b110dea450431c839f237e22ec32e911917322fc611794c6979b07842b18bcd24952cc600986dd06e62cc4267852923452f36166839113aa1daa5ddcb1106e62e724eac64b075608bc158887725b209c24e8c003182126867d08fa50e223dda43fcb4b06e630fa3abd34707ee10d434d46278c56116422d93f1006116de57384a315810f2e0e387c8859b305c1e581e1059a1d5a1efd10d10fd0b3616683cb070e20ec2db85390eca1b741ef8bf918aa133c29486f924e6189c7da88c7092e219427b84f920060fe40cd8fe91cc2311c1468f4c87bf16dc16683cb070e20ec16c836d00261b74a5d8bbb117222cc4188fef204a49cc5aa89d5173e27445fd822b06ba0d640a584cf0a521be40a782c307be54d22dbc3cb03c216dc3abc289073116de0f084d90e521c2c92083cb070e0b3441d85b68c4f1bd431345b787960db400986dd177616dc3ab8b9d13422d4a3abc0130dba475c32088bb116622fc88c90831fde1df493983c1173e31045e983e50b3611143ab4bbb948e29fc5408a638c7e49522dbc0130dba16dc8eb9179173a268662a8bd10456112e321844a8b6f004c36e88bb117222cc88c88311fde40949398b55173e310411585b7269d20ee1ce83a116a90b36166828903c10f7e3ce84ed07be1db20eed5d103b91d5e1248472859b07841e582cd0ac60e62166cbcb0e0a0f2c0f0872900261b741ca82cd148e29fc5319171099e14a445c883110ca13b480183e50b8e29e492085510ead0b3616695228eaf133435f86dd214e184c322876b0ead0cee0bb855c859b0f2c1ca8bcb03c20b1c38287290756534c166833b0aa2490219dc6dd107645c445d88b909aa125c432833b067253dc4d08bf286770cc4197811503da48745dd8bf306762fc241dcbf917a2311c61f84cf0a5253f4331883a859b004c36e8b9d16fe475c26786f9059a22e25e5c1e10d6f15a4a91454d89b215a42ae43cba1f2305c1e54535807e00f4187444b8cca111496a43cb889641d41e586dd00262c445a9917111663fbc51986f50742485c2a685348bb714e4a9e8b308a9b45c445d91190c8642c45a692f32b86171c35b43cb889641d40f080130dba0e7c27383cb17961bd483a85db148e29fc53d863f0a992f2e3a387650dea1b7429c953d22dd176e37a872909b21c2c29a865d05464c7c6fd8bcb24822baa29acc4d1bf619945e643cb889641d41cf86f500261b741e58a4714fe18fc8df866514b10f2e22590750dba004c37a839f0e8e1d946248643079614e47d0852917f2439c85888bb17e6446497995c30b8e41245f843cb8dba004c37a839f0e8e1d94624864309ce078439484f309b21c2c7c78bcb07ca3e54a15934707ee0fd47cb8fa500f2105c21a843700520f2c02585db0b9602d47ce8fa1080e383429a880f261d2f2e61f8dfb0cca2f2a7c7d2412b862bac8588ae498932e746fd866516e5112e2258c178ac60782608c6ef267d2fd629c8f8d1f1614a45fa84a317752fa63388774933f4094a5547758e064db22dbc6b506b1112e4cf86dd089616dc8b888b910ca1dd45f481e12a4615a41ce931c8eeb1dd45f4c39d16a92e1e29c953d17f51dd6163839b03c21c14a91856929a60e745a68b310dee133c16645b7873a2d4a225c99f20ea078436e877522e222e44598865204a112c5c38be9075616dc5aa4be9a0ea07847c887652a4615a498e938920e12e1e5768aa3143e548c1d585692711112e36e899f03c241d43ba91711166409445c88651176446422594f717d2412438a86af170e0eac5aa933915012e1e7c88b871f1e1d943b593070bce15a45f84be98e52171c9798b8707562fec62484d90e1649049544b878e523e443b287052a4615a42a88bf3248226868cc8bf088970b1c36e899f03c241d43ba91711166409445c883111761f3488c863f067226841d58b5515021d9411583590d6a4d3c62086f1061605f48ab829d089526861638f910eca1c14a91832f209a15a418d95568eeb3154a9183ab0ad214e43ba8bf8933f41d40098b11173e07840099523075615a429c8b7f0a520e747c6499d8cc23fea45ac38921f1078645a81e1071e491a2d3c6670b4d22d687c81e0888f420c88c85810c7654ac8b441e1888e0e840f04773a132433a223c447167a07843b9866516411dce0098b110dea462c83b46b7a0922d2a223c1e109ce111c5e08ad4888f111c1ca86b68e77485c45a954a888f078435b8bc1088d169e2f394990b4d111e273839f15aa1bbc223902d0e8a) (ReplayFast.packedGroup 6 0x1c5c1dd87329f331bc45ab8c5c98cb14bc610c1ad10e92d8629786ef24961dac8da8b6097ff141c29c4b61912e1bc436b86c123521ccc1b6837307a22c4c8eb844d14692d7637b86330b9e4dba44bc6f10dde2d8463486b916ba225a5b1c43b27212d7637886ef18ca004c297876b035a2d8c5ae85770de21bbc632801316c231a433483ab035a1ae43ae852f10ae3e640a98c210ad22ffc26786f916993e6642987ad10aa403c1ce835d03462a2405b82b124852d8e37786f116c252446344b618de21bbc632801316af1bd42978b24969b1b5c35c849710ca13e47cc87169683173c2e48c6485b70b6c5984b25835a0e848f94b15a19e4d348e44aa592662d8c5a68aa50ac62d02552cb25266e448a51bc6e30a5e1bd48e64933969a06b49098b150ac22d049c18b609263484c58a893112660dfc1be8a37154a4c2c5ab91e31166430c2b08b4121222c92909d1a9117a1dec9098b24a66f14bc5b05213969a40860d69020a35741ec930874d10061ab489d50b981ca0aea845d0b92116484c7fa88030d4617ec8d553358126058a999c4931d654cae73281951d6d4c9619f86df0e29406e250901aa63b1bf487152bd895618cc2ba881f20bd4ae637a8748a5533fd439788c4a4f71a6c34f86470ec9408e1009022a4a710dc020804d01b62302926cf6b1cea13ac7af52479e1a3c5c2758e70a38f46642e591c6a46b171c2d551a18e42451426b91a0a44f427c88991e2a43b08bc1588391266541ce22488828b8341cc1b185c098230e8c6084bf584022fd2573c58915cd3b7e3958edea3f31b9c91a51db8d6e50b281fc729207d40f6394903c9bdb1bf46f651c98dce49ea4a7c725129d41263739048a38b18f492951b78ebe52f287bc38d21ed46963709334a3471124238512f8c7a494c0e5912ea31f18f42e59253265646628c6c63b226545e63838b96a2df0ac4ae549518e0225428b4c4ab1f5d221e8508886a13342648f1515d8c9a5742899c3e521b11fa63f48358a25701d426250e78b962d2c99590a4a133172c84c4dbb888a36ea86cc4a128d940a632d85cf2051429e32f84ab0ced427632d8676a133467c8525075816609aa838c64d0dda14bc36e883110ca4042828c3dd0b8e45fa814d36b21494046ad790a49ff718d486c4adb94e230e456d4fe1856251fa7dac36f05cd3e9e1e783f09f1f192c33593989f0f12ac33d4f4d896218d433d4dfb8c6a29425d8c4ab1761176e45288a321b63fbc2ed4c4fa1d24cdc9994c498db64da25bac4ab09622dd261fc4b115592e663338b98987319549264c178a5615d2608c847202252ca5fdc22f0cd60ac41494bf98b9e22a25fac1b725c517a6297801284c308bc14a425784ae098431645c38cce170a204c5e90e0e199c20485be8f6716041f287b283bb1bc40ee4bbba5a246fa07cc10701f120ee00f8bba8e3b199c41d45fd8e3a17f43018f8720bd2fce33382e8979b53cc2e24bcb8dba54b25ddc067022516ee35c85ba973319142f395b70b8512562228677238a12525cbc6470dda169a5cac237299920ee322883a970f08ac1bc82cd221a0d625b9c38920a2186c9c04b4b8dba463a38ec71d1132226c46288b90bb516d62e785b496631bd4871460b8e421d24463860b11892b9e2c585ef1bf12b96895914895c70afc11581cb06be4f0c1754acf874652aa559c6670e120ba244ec75f11390b6e2eb86310dea1b7446488c715664464432859905b61c52560c89b1092151a559c5d70b021bd438f86dd1192231c88c8865213a226a531c62b052d22c6812886090ff1bbc1ca87449077179c34c43df86f20f7c92e470f8c9609ba2edd2b920bd16de7f7902526b916a60af845b0ab913de325827087d3428486d91f90a950c862eb8c3885d31be429484cf092e219427b91c520050b361bc925c845b0fd422041e1973a2f442518c4c829f16dc5594013859a004c0f082cf029705848cb4013829e004c60b8b528027004c0a78b1102960fa436e9171233e4c720a7c14f029614e4166822d0caa0ba427385a917f50ba61f48aed159e1bd4267852915824214463849709ee0fe42008fe915c908b60a785db02960fa436e91db0dea0e7c273922715d5053e0a5814f059a0fa40f08729002619c492583ab129e1d7c22c942d045a0dbc174839d0026130c166839717e90ba636e8b7f17322dcc8d28b96845b3e9c573414f87d20b340f08729045e19c4925952307561dac43b912d05624b6414981f51162154ca5a414b8e160fa40a58aa3067e004c58881e109b20b3436e86b7045a45c45a98b2105d2053c3b48b4f205a54e45a542e98296078416686dd00262c4435b83e915460cfc1169171072e2d4a116cb550dea22e445988651fde1c542e392f3169a20ec857414b83c20fa40a585630641052e5e5883b182e052a0edc2d12aa1053e32a8729045e19ac158894f229609b4138814f060e4b6414a414f8006195439486ed03b61b54169862682972f2c17485db07d21b7438784e7057e315462791710c7e22ec45c88b3117e46dc88c9083104621f43ed90250efa052c0a7822c8e1f2bac5768ae70c7e1c3a174c7650bb61c2c0f084d907d20b3439486dd0c9619ac158869d0d32127c2e3887f067e139c15f8c5522e218fc45d88b921061f6c43282e917a521fe5758aed22e218fc45d8f8f2232)) (q (ReplayFast.packedGroup 6 0x22cc8128fef073e1e921a1c343060a0fa40a58639246222cc7f783de894f41b47fa43438dde129c3b2830506e60dfc1b6814b0c720d0c51d9231117644645f843e989fa129c0a583050c720fa445d88b32106430c5f29133212226bc5db43e987d20c125c3c527250926be2b08c3489fb052c18284fd0a67231486d91e289fb13f4182853307421d3c30387eb9fee200c93043dfa3fe43041ef8bd889fb305427e95c716a114ce2538c5289fb129c0a583050c721b5c1b984fd0a66568461a47a59fea1d3430492b28a670c140a58373228222cc8128fef0c721b5c1cf83730a6618247fa453389760d6433286b50fbe2f1227ec30506e6129c0a5863906861b5c35e8c53073e42c462292f30b8e14cc5cd87eb14fa2e1c3579224894f1ae40a5830517ea129c3d28c1506e61b048a088bb1172135424b95230ad22f3c5fb84cf0756534c622866308021bfc27e44a7860a052c5fa87a5184226bc4d982d90dae2f141ce8373228222fc3be81ad07860f1410788bd0ef6129a610c6b71841129e2bc82c3094e12b429887870fc60d12610cbf5060a0dcc0a59141035a22f43bd927d1176420c31c8561170244cc5de4bf597ea2ca43d28bc502c21b049334bf597ea52445a84bf58f4a052c182863923c622ec841913329222d142b08b188f4b2fd40a587a506092fd6182814b17ea44249284bfd8a921ad49044bf5a9222ca24f5d1892121104e1f2863b13d50c165fa86ef060a31ec1a18bfd16d6104c6198c5102a613442a4884f0f5e131c1d581ad06ba068c54b80b710ed104e377830518f6548c3778bf5060a31ec36086b90ad231445f18c090a72149c1d594d318de06b42008f091f56104c600c07926012ff63778305292231ea5fac6ef060a31ec1ce949116d5220e26883e509e1207689c8f268d5303b40909282860b1bbca868b6b060a2f8c354856118650c16377830502962ed440e8be30c761c7c2c08665088a428c44188611192412483b85c70df64bcc63749eb894236ea40ec6ef2a1a0e7c5b543058dde0c1454b822b2a1a2daa182c39106861bbc158864b060a30cc3008229029609b413881c3013e20748638bb4903b0f9440e91c8860b1bbc1828b6b070e1bbc1828b6b0d8208a48e043058dde08ac54b83910dde0d0c1158a970d7a0e7c5068a0f0d76146422c845b03b200c40a587eb176a2f8c15886010d820cd40e1830523f221847f78ded18124e3cae248af9fde47fa1a1c6ef115e31444f5834317c612ac8ff81ad25112d862938c08915f052c8f1834313d619744598fef115e3fd24f7c37316c927ae0a586ef18ea18e41a1923111663fbc5ee90bf115f0e841a148718c620f9422490cf096221c244bc65d1fe91e9631c86d722d91d263bd90c886871bbc3b5924b06850fa68f1814a8687052c3778c7b07d22db41a18c3518ee18c499b814923d10d0e2b0814b176e0f943778c7b18ee18c48d488bb21060d0a299d04922261cc21f4c6ef18f631dc0a58373228222ec4599083220e30d41f48561176d0fa631883e5068755945f2414b82961bc41a18c6707d222cc45e90c30ef630f40d6927d17fa1adc5ea9091183d0fa60a586f10686319c44b86d723ae3e6454383732b162d6a1a1c14b0de20d0ca868b5a86871bc40a5889706e60d0c46290db1f310d0e8ff8bd48297225c0a58013068648c42fd924f0dea14bc36b8a370e92231c432937c87bf0e9487c82f705890d0e0a588b31fde0d0637a91d08297052c0094301886608842fc41d786e61cca0a5c1d7029614bc44b86f10dae0c041a08b232372158458943418dae225c181c52f05850c062978b3f058706b41b991ea83af14bc6108896829714bc44b81d70de21b5c0a581ad10ea15dc42a90db23ae562c536414b835a14bc44b86f10dae15dc42a90db2352475c0a541d78de20b0c1cd88970dae075c3fd87f921b646a48eb8ba715160c040a494c30ac22d7c8838c2286031b5c86d91d72352403c4578b5f02960fa461141d78de22d8416186ef0eca0e6c4f589ef0b5e225c36081fd1fd20e9448b8b5f06e6075c0d581a90686552418092e906820efc299830307224934545828307be06449c645339e863e840f9853327390d0e16c86bf0d7a1aec35c82f705f63cac5fa8f4286030b647bb8f4106022fd479241d78de2225c16183a516be0dcc5b0839b0dae1b041e283c3053a0ce4aa481d72352475c3988ba7151618bc059822f072209c20ebc6f1112e0b0c1d28b5f06e62d8497985c71fd207f433786ef0eca27b435f86b9117222cc43291072006308c60085130232046c2d48bcd046e53140eb8295060240dc06c8f02858b1b0435c954c85871bc444b86ef0eca4a041618b5f070a0e1c545837f1f210b0e37892810dde1d9444b82d906e63e4417b830106060e447bd8f2d1cfa2a2c1a08343170e0b0c16287a503a14a061ce928116bd052e360814aa68f0ee433c414b82964ce62b08a48a66f560491841f583ea1a6434e843d0be947363248ede96c32d840094f99912e1b5c3994b6196c214bc44b86f10dae3e6437b8b5d239a318c37893372a1a2d7a99bc6ef0eca14bc44b8373249e22e445e88bf10ca1dec3be90a50b8e06b42be849f0d3e0a741ce83c4a39b1b5c44b852f0dee4732909c39f06e641dc8f9d06d249d47363308749146e231c462886521b6) (q (ReplayFast.packedGroup 6 0x76484b8eca8f9f26bc62988bd0c22312c3538b9718a2408c5a882bf15d21fc4a9187cf14fa27442a88ff318291f3e45e861118961a9c5cb8c5120462d4415f8ae9017a0af440087cf05464d5c1e081c306720e541844b978c661cc24d7c6af0c22312c46590788c23427c62886110c96232c8118b51172e0dbc574887f0ebe26bc6294b97a13e314430883970c96232c3f8886920462d4411782b1139609b45cd81c3239230f4a50921d18a62ba41cf8b97057e4d7284fc611117a408c5a88373228230f490e921115d14266574921d228230f25ddc7310d4e0d7a308ca7d0c2229f43f8902316a222f49258c53073e52ac5dd8ae90d4e475c628906f8c8e21fa308d02316a2232c45e861118a61d7c1668c508c23408c5a8839f0c2241dc834c665179d40fe811839d16a140f611081e4a04749dc81181611829408e87c838f18a20e1c57486e506da544453e864113d62f3a229c45323993eae75481951ca130168618fef0a96152430386ad20ed2fb63319068972f1bcc37d8b9718892efe83689afa3fe2f3a314c0910061188639495548c23188437d8c45179e199433792f30b161d1c11586af0eca1da4a56839f0e4a191c5dd8c3d0c5a131c31e84430c21188637d8c450b161bf45fb87470de61abc35189c7138a18a431092f31fd207f411b823b0b8e102c8ad8bcd03b61b5408d89af2a922ba419c8375295a44bc61e4bbb84560dc41ac48218ce61da224ec82109391ad635a86ad0d4a0dcc1cf8b4da5a22eeca4e8730910317a4629852718150c1605e803f007a0c320a5c45b08aa077205ec305002606b405e814b060a004c29484cf0df2220442b83ab169922060a591cf0609104e2c084128ddf1dec8584007800e0732247c0492045052e1828013017a1bbc925876b060a14bc0a591cb017a19c484c906f213e0c14297814b0b021bbc36b86c10d7a1ae45f681ad29a62efc60286f70b96198c8738fab214a2e0c45288ad08aa40fc324903d0ef6550453482290af62ce431e848f0e46220284fc3050a5e02f40a586ef23a2427c35b8c290dee172c8d990a4a13f02f436086b921da4c1a84cc0bd060a052c37782d90dae426484f863923c645b488488b8a13f0e9c2978bdb10be2caa84cc3050a5e448c84f830502960b6436b9099221314bc268883109da0f8c2778865118618e48f193830e5e22cc0948855111a430c8b592290a8e034c0778607021a1e8c40484b90bae19e41df871aa1330c1429786ef2132575284fc14b0dde212445c90912452478c84cc14902a648545954bfd82a62ff283ac39120e941be1d580bca093054c91d86b50a91405e32b906e9f8b1be420086631f553f0e06a92fe92cf1be480b42f78c96527a07cc5e90e2502f617b814b12ce0bf40a5896701f226bc18280bd175a004c6f6c6f72131259e37789af060a1b5c0a582f701f22ee42df80129157576c82445bfa0924464455852f214a1ab48bb40f98ac226bc3778967186e0bdc182814b0dae03e42df8c3692cf26bc182814b0dde37b44b34e6d8c724ad48f14ded86da134400985e9070e37b431c934310be2cb26f6c85f16dd259e4b3830500262f6e2f4912292cf0bdc4d7830502961bbc36b8be701f317a40098639246222ec45c91191062219484f90a50e36070c356833901f213ba2dfc36d227245022bec18b09190bf66f6904885ef0c140a585d7135e16fc17e857d17660bdc5f045bf82960c142e589af0b7e2f6c17e814b060a172c4d7857d0b7e0bdc5d645bf8de21ae433385c70b7e245c2be80bd02960c141f285e922123f0c29c85031f8915f6736866b060a171c4b38e6d05fa052c8f188bd0ef644243248697002617a424f857ca2131bbc3b24e6d82960c142eb89af0ac230c45f090910296442417e4967860a06b400945eb8df2469a17ec14b135e1bbca8b830485ef052c31c830523c622ec8419133002502f68e089af017a2e141829189163a052c3778bb90c724bcc2e383732006467ca0240bd935e47041829189163a052c3778bb90c72259c4b5876506e6501445d88b9223221948df814b0c720c1436b86c10d724bcc2e38597213e070ca6280bd2a920ce417b82fd1cda1c6a05ed2f30bd63fa421981fd0cce046408d8081179a0ad405e823b052946fe0a589af0dde47045dc8639060a462458e8373280a22ec88c91bf1726259c4b586f10d821afc5d985d7213e070c33794d71fd24bcc0fe94c52a92102c2198513023600c42fc823b08b601dc112855d22f60a528dfd1c1135e462458e86ef1772052c8f181531166430c8df51c1860a004c8e091d1860a14bc0a591cba36a478a8e0c3ab060a1bbc8c48b1b002617a48e0885f1721470635c866d0d821dd4a695189935e1bbc8c49491177146fe4d795bca3130c140a591e3227322f43bd9107802642c62f491149123172c44850a386e60e7c8df4fab8b964d7a7ccc6390bae478c7bdc65d0dea22ec45c88b310fa21947f786790e2a0ecc90b4deda22646a26ddc87d268d31be12a80cd049d308686191ca97eb07f45fd43438dea0d0a5f2c5c707d114ce29990c0935f0c144d7801286870dcc8a088b31fde0d0a4d7cb57060913f637a8b31253631221f4d2f315490f7e1b9914086870e7c3a64305aa1a0d0c1ef814b060a0fa48a088b31fde47fc59443df860a052c1f483432282) (ReplayFast.packedGroup 6 0x412650085cb142540fe0d683c8a067487c1cc4c7ba8de0da2634c5890b1631a463985cb18f5408e36186d1066209f496b5019a782347a7f2d3e51a513f4637f91a09ef70ac41374f4fa9de31a26ddc3751a8d35fe6a982491941343663481cb1535338e1718d4e977f1da45df4c5f99a213ac6ba4bbf8b12162c2f78c5f177d31de6aa8d7f0492328a63acd551b2e0b8c6734c6da74634e262fc58b1bf2317c2eb85c918e1317e2c4858b1e9e319a629c6d10d7a0c342c4858b1bf235546cb8ce705c62bf2628c6c30da20a0c13f832e989f03cc04e4c4b84e205e4622cd0d1a5234941dc8d22987b16242c7825d17ef08740f243839a720e0c6914bdd9b6a365c1dd8d3a977f2efc5818bdd16d21624631858b18da185416685cb17ee1da49c04bed83962a525dfcbdd16d22efc3b382d90b12318c2c78003152a07a41bd81cb071e351a5dfc5890b162efa5eec5890b162f745dfc5ef177d2f765f6876705b22f742c48c630b1e000c54a81e9039630b63a08d468fd308ac15f83bf076a1fa48a44bed96062fb46168bbf072a1d9a5dfc58918c6162c5df8c6c985b16242c585ee982b0afc374822b0396452489f82e697ef1d8c5734bed97ba1624631858b18da0b342e585ef1b612f761b88373152a000c63c4bcf81f6338a5dfc2cd0b9637e25ddd413087613225d7c43d07bd2bf65838af50b962bf25cdcee71c0209247774b658026056a5aec64128092d4682c924e8f7b23944f089d90dba1ef257fc6f50dba17a4610937e95d317a438b4a9383b6406253ec6d916b9281686d91a894073f6c7e884931cc927be7e38f470b6617dc7ec49d18e06136425749c7a1822a924d7c6652571227e33687012b4514fe033806b0a7d20068b18f1a8f9f1b64319865d0dea1f3c40083ad075e4d6a400c7cf0db218cc32e86f5242e4afc6dd88c88f9f18cc36c8f7b28091ece01f94188d4f1bdc87344af809e014c291435392f625e401842cd859a49b45b242cd895e31d416688b31fde1a9c1a98c76859b281450191e3249e46a41668c5f06ee2ebc549930b15fd1cde37387b2895f12bc2b18c2c8d6706b478a46a7a49612bc61685630ed5134e09c926886a70e7c1a944af895e2ebc86790c310a6134a257c565095d134e0ad902117b912be3598a93095e2bfc63a837d09a6493c45990c32afe1a9a359c4af15fe31d41c0876b2496134a353cbfd16c9134e63b83a10d4d12be63a84d3152612bc5b2949118ee0e841bf86a6895f31d42698a931fca0e6c1bc822b02a61cdc25790488d4f31dc8f9835289a7134c0a494c302a62d92269cc7509a61a9c2a58803117a48c2353c44f17b9134e5028a030c7218fcacf8c5e895f200c45e884f098e12bc927836d26aa27ba257c229045e08e45498b650c820de45dd4353a17e2f721a8d0af211a227a165c5c711510766353873082bf1bfc5f6415b83b230542b0835118a2408c5a88b9b0c7e056c5749319116640941ce94ab14fa134c1a88c5106a6076460a86b717ee548c8118b51173618fc0ad8ae9263222e415f87290aa612bc622858b0a321daa0adc2cb138a271c0ec8c1502b6057c84480bd06a231441a9933f0ab2548a165c1d9182a1acc2a8835118a20d4c05e82cb0b1a4cfa165c1d9182a134c1a88c5106a61acc5e78751173627144e382cb17ee02f439482c7267e49048198c3d07ea311420a9396896702f4394862308b612ca359c35118a2548c1a946118e52421c2ae42cb817a1ca426c85690e060b2c2a6435183b20d42306c4cf0dfa1832269c1d9182a134c2b18c5089a7492c1a941fb83f6525a0a5c4df09c218640a544bb89a2474a0eccbcf03b2200c811957b16a111d631b94d888db11d42ff846c87bf162c2c485f486a7271c4e283df0c7e18e43208b9b187a29f41a9930b15d10d4e8118b5107be314c1b9839f0d6a18e461e835318960afc372860d0df6570c62243dfa0462d441b98c5320462d441cf8c5320d20d4c6258c530e5a408c5a883df0452183c1158a7d0c960ac425d88b318a63fbc8578c450cd6076426987650d3a127c7f481fd07f20a54abb8bce8977408c5a8822b14fa4c6484c435398a6408c5a886330cba0d4c53e844784560de41cf83df89760f7c35392ce87bf41dc35184ba86a7314c8118b5106a62ba45df946086a7314c32e8633138e0b1c1a988bb10fa0f7c32890e90b8e573433c43df8c66314c39686730ec20d4c4598fef058e02f432e8391187a1b848118b5106e60e7c8518db71b6a42bc37e8c4517ee535c7f485172a910d4e8118b5106a60f7c61e4353938e271498591a9173507660ec8c51117a1844625863320462d441b9873883b30d4c5cd81d915d21fc48118b51073a49e40a9855f18290d4e8118b5103b22ba4ab683518ac630520ecc1d90fe2408c5a8835114fa08ac1b8903f06b10d468118b51073a184462589d1072619542b18565182a2e6c22481d90c22312c44a87f120462d4439188a722a608a4304884b189e111c61e41d98c22312c8118b510e461acc3e781d906a20d4c4008c510ac6159460a8b9b20ce197c5e74801a0462d441b981d9a0462d441ce81d88f9f312c3198635100231420ecc6a70c22312c45e89af18a62e5c62881d90f9e274631a88018aca2e6a0ecd02316a20afc57489c7138a08ac1ab8a7d0ce20eac4e88393129e)))) (q (q (ReplayFast.packedGroup 6 0x364a62ec1cb18b935fe6a986d10d7a0e546d8830f049a061c6504c5d8db616fc2b28abc8aff0fc40fa85650afd314e21f8a908aff07d42b1857e975b1b9c2df457f8b1a16241fa8b650c2a07d435e8745000621fc1c792a11ba6162c2bf83e5176e294c5d68abd0dee4cba2bfc57f0b12162c62e8c6718462d7c57a86f70e42134415f92b72149310630e86150d321a746ec8c2d844e2eba548c22507bd0fc60fa83f1177e30b4620869515212bf60d68b649523060400189ff0c4a1b442c4858b0d7a05d40c5818706d22d941878afd0f2a46747f28bf706f62a42620c6150d7a062c3a24c2d83ea000c1f889ff177e185435e8c2d0d2a1d1443f817703123104877813900ce01bc8244c418b8e314a616c1f50b121634616856507e930b631185890c2a162c2468c2d210e2e9a616c1f5177e171c30a861d0d2e000c1f889ff0b12162c7bd90fb0e82428c5fb8a910b2a093464b4bf795160dc45af49ff8b12163c5fb43f183ea2efc2e386150c3a1a641f889ff0e82162c0018a910b1216342b2908707ea0f946ba8c970496367a4ffc61503ea18742e38bbf0d361a641f885890b1616343a08487210e06041fa83e51aea34b4498c3bd1b3d0fc60fa8bbf0b8e185430e86990006189436885890d7a2a2c6338c4107e224c43a0817506d22d7c0c0818706e23114187919d0a5e36a21f8c58903ea0fc4001858f03ca07a403d821f03660e5462249318c3a18542e38bbf03ea1a640018589151624c46a08c89049630b2498c0030b122a2c4988c8d048e1d046494931849209343a08d7087e307d40018bbf0c3a162430a858b0b1e01e403b81e50bea24c46bf869b01c6130407383f1151631040d68ffc87e316242c6807907e2163c001807703ca162c548901913fe0ef41df93a1254e419c1ca8d46a0cf165483c4f7b9a9a32242338d4a9aff0ad45df493180f2162c2c480770bea07d40018bbf20ce35fc545893101ca03a469c8f7b188124c630e86151261419e03c858b0b1201dc2fa81f500062efc30e86151532419c498c69b126235ea833c0790b16162403b85f501ca03a469c8f7b02b535fe03c858b0b1201dc2fa8d7f01ca03a469c80131ef701e42c5858900ee17d4a0993d49aff1b6c03c858b0b1201dc2fa81f500062efc30e86150d3635ec260893114a616fc54049318b12163c03b80e303ca35fa217d10507020de455541f58eca07d42178df883eb24c40fa8bbf0b12162c11385f520ce10fc7bd93f3030e339a7bdc227175e3dea84cc36f16dd425e1be837315553dee30e86151ef5419e2c4858b044e425a7bdc7650d3924c62c7858903ea49b449883471ef6079417982f7177d3dee0fa926d12620d1c21786230b1218542c58f7b20ce4ac484c85f5175e10e4246909f15362dbc5dc83712147324c6cf84671b49427e3118615091a16242c5909f1a8e324c6cf8da508ce294c1248d7127e636d284fc37306fe28fa84ccca11aa636c41268a9b06e628fa833c1f5085e419c3b2858b0d7a42649698df8a13316242c58437281a37e2833d26d03ea24c41a3842f0b12162c83387651bf2425e21c85f4a0cf1d9467350498d861b3c36886c90d7a457c13f904185060cda7bdd26d1262189430a839104e5339e9d78ce6926307d42178bbf0c4a18549cd93c71ef60e644988a191b6123f689688fc9ffb321c69182491a3d08760f282f304e107d60fa821d0eca37626ddc6f728e133a66748ca9032a3412667cd071a160924642421d83ea10bc5df821d199d34360568272999f333c69c86911a75333e68683bb1b261a446cb421d977e0ac410e8ccf0da21af49368399060a0c340b7810f030a314404e4d0d9b621a446da49318b122a6c4988b0883eb07d48118c69826e1d2a0facbbf0eca07d4361861d0c4a1b4419981370366036414a4c4b86d60e620fac61d0b1218542c581f492632dbc6868dba843b2efc10e93eb2762412210ecbbf0b12163c498821d05620792498c6d10d7a24c4185842f0c4a162430a858f18d2312c81e4c699b2635ec1dc8db092632efc30e85890c2a163c61e8391207a24c24ffcd410b2a35d2499c5890b1e00fc10e8ffd03c9244e2c5858d0a121042217c5c7177e412421789330b12319c2e389130eca4eea489c58912662efc2e3842f204604ec4ff8c69056a244a634c61d0c2a10ec84c49ff85662efa499cbbf20ce0acc2c5909718e22efc2e3842f13fe419c6348ccf204624cc30e86150eca1a5c62993b901d204d4a2749338b1627fc30e86230da2162430a858f187a08740f2909f06e64104499509f8eca36d284cc7650d2d425e2e5815b085e419c8118765212e06b409b8d3aa12f1d2c89e5067a0ce2efa4ffc9ff0b962842843d547176d41e61248c96a0cf171c824c6150c3a24c2548ca990b962a42217c5c70c2a2efc30e842f12631d9434c442f98d21d94833858b20922efc2e386150c3a1a5c07482230c4a162483c8db506fa0dcc2178afd063248bc49885cb16d941e661e8d550b2a374c834c435275510be5df85c70c2a187434b86c30d9e1b442c4858b0d7a0db41be8afd069214d4040843b085e37bc28f8880a0cf2efc2e386150c3a1d9434b85890b1631748338ddd0b6635a418b831d04fe371468181a1198d419e2c489f113da03a411186c30da21b242c586bd085e244c46093bf22c1) (ReplayFast.packedGroup 6 0x24ce1a785dd848217721fec9331a5a04543c78d1507fa325c62b92c91ae9315e0668c5727d924ce68a83fd192e0d3c08a878f27de090462b8d750bbb088c07482bb0d2a374a1fecd1507fa17746ba8933236603bc08a879f021a0b64172939b1a9524ce0a1834f01c600ec08a8403025a04846e68cf70876086486a8d61043e352c0bf8d9f048e4fd22eec34f007603bc08a879f04461774086812d0242373467b843b21a917762c78589252e352c17291b287fb34b468a92d922790d3e01a89331ac201245d785dd1aea080c63d8d2d0252372c1a783fd25fe0ef41208c571b3e325c31186150afa05cc06b8d15227b064465d4c7b8bba35d408a8baf0f1e468462b93ed02d6345262bc5890b1e090412492cb1a95177608a8403126635845d7878f227a32ec8c48c97010a177469680a3048227fc63d8d4a8bbb44f465d81991b72315c2ee5189a27a32ec8c481731a2a05fc0c88d2ca313163c2c492971a9604543cf8d9f05ca05d40c08d151a5a03bc8c4513d926635845d7919b07fa44f469681291a9608048ca519b809a088c08a878f0b12163c01f939b03ca4a5c16c8241192e4bbc9f681211a2a2f3c67b513d822a100c4998d611a96060464b8c7b8306367c12693f4975f372c06780d3192e0604696493387fa372c49980d5019235d413f8cba87fb105c1fe493392660c7467b8121062e36e463d80350c3a18943c387ab237e474414b8197283e34b2499c3171b720c7467b89331aea09fc8d34933862e36e42c482091a960c1c17983af1b3d045630e8625022a0c7418b91bf19ee36e414b8197033a34b4a318d14881f103c6e447a9882e1b0c36886c90b161af46e6841d277a44f21fec5890b160ff23aec0c1017d0ff6a069126869f16242c586730cea17bc6e841159ac21f04361861d0b12163c1fe8319022a1d746e9834f1ba2081c0f781b71a96087c0f280030ec90d3e30e8dd30c4a16242c593f3052504563e085890b16045402e8129025a34b46e694471b9251246e8843f2819045618c8db90f8200d42c4858f022a1ea46e88913233e07bc0db8d4b007e4e6c10f81e505e60e146cf834f1976031c0618932869f013c2c5858d179e34541a78aa50b66372428984148f531ea409c804f00921f045d794511a952ebe11385890b1e00fc0408baf082e372c3c080cf01aa24ce64b92971ae9045610182071aea04546e847a98272013c2c4858b00f21ea41008203040e352c6ba8dd11266466a3d4c0c100f201242c4858b0f02244ca068dd087fb358402487c10f5200d436186d10d92162c35e8cf7066e0484076811709e6315c6ba820323a2472c03c80c122c21e046e483fd255d472e8e581b31976065469651d1824203b408b84f30d861b44364858b0d7a01f40a391611b9a4b046e451cb836634b40c7917b1a29315e62b8195259234b28dfc27d063a09fc6dc8cf7234f068465d519f8092081c3c04c7b8092011c6b0831d19ed016602c811f025e1d2c696405980b231ec10280490b12163c8ca89ff252e090464b80330f021ddc3c787bf03de002e00580a2a32b01246a593e3036e465263dc5890b16105c6e9919f082e449c07486950991244e20b8c7b083e1f864898dc884c71b4435e8c3d06164faa08ac5890b164fcc6e94059840a469c6a581b7237e35d402c87bf03dd01663da91a71a96016465d80c30192325c6e5811523a234b40608dd30d2a4c1208ac24104c64a6416f8d9e80b3474469687b5022a1f848d38d4b00b208141418db9075a0d146cf82e302f6336a08ad1a71a960cfc08a929919ee0a846ba91cb1a5a47461da80c518ae36e28e5c0c1238304dc0d951a7a34e35d48dfc0d1019a0ee46968c97236705fc6cf51a786721b4435e8c3d27d6367c18583bb1a5a04f43a54115867207b408a92d6a343060464b519f844a1a442f95189825204328b1c3bf1ae944f68b08dc8a273093494c5133840a07ba658c0c501a232c2686c6250c2a3432678ccf126ea361a891c21b175d44262e585c905994126824818f0322329a882c61d0c4a2ea283fc67920fe2e5a84fccd3077e3342672cce51a5541e60a2874aa0cf0c14490504999d6066c6555019807a163c2c6809301ea00c2627c6d10b12163c35e830506120c2c94b8c4e9acb35946ea4f7b9ef610ac2148de09ef74ab46f54d659bca16cc6b24d7f88be0fd262ecc5d1bf135a631c86e128d2478a63dc42508563732636c58b0b1a103a62fcc9d09d6320262ecd690b663772620c22329d92fde6fc8dd30b2a35525f6d0191a712efe62f8d789163318c5f68b028aff18943688c7a87e316242c5843d279d0da68e288b1295507d60fa8bbf0c2a1af42bf83690e8a060c62043698afe0fc462e83690b7f10fca4a807b07bd0da62c683f10afe31742c48bbf0d1e50d40fa8b650006163c81e86250da21d042b28c6d02fa05c47f2836917ee35fc0c385be9aff294c1b88b1c8b7f1b9c1f285bf1ef635d41238a9898db1b442c486bd061e4a849e3879515ea2c1c2df8abc98bb187430a8bbf0d3607d45b28c5d18da37ac2f490fb16da0dc43a08db098db10ec2a18147028a31b262ec0030b1235fa2bfc3f103ea000c5df858913fe15fc3488b6518ba35fe54c8a8b0db616fc2b28a5298bb354c2c48d7f18ba319c0e58b0698bb2d942c48c5d15ea14bc19f8deb233a)) (q (ReplayFast.packedGroup 6 0x52bc6998133024e3494675853708be415416c82f50152093469443839a7234c42148ccd1522321c067838311de04ac0968d2524a634ca477c9131a3e09fc69081b71a72083401b827f27b634821c1cd311522321c0678ccd1a7210a44898d1f041a00dc02680410c3a189430a83830d363ff413788ef12662f3c67581210b1216346bf8fec926723bc6438ccd1a0a4fb43c88785025a24ca548c58d0b124f72499d4af1a6524c66928d390e2224c2489cd391226349410990691a6210a42c4858f0b1a52bc69981330e2224c494b89ff190e09041fa8917019e117c697804b1fd924c630e861507061a6c16649139a7241a469885890b1e163410f939b27ae079416c82f3199a52bc699812d27ba00d412084290c4a18546438271019e4bbc8cf827f1a4120fe113904a8fc3162c9e48aee862318742c486150b1617bc548869c8177001405d85f306211e361c881e48623162c1888d2f09261e3205dc0050b1202ec2f989171a5d1ede2c489171ba902ee00280bb0f1a05f44e990691bca107c1fc861d016e18943db8dbd0fc20a6c18e81a119f51f866de8d8f0fc20ecc6bb47e19b1e337c6f286d10b12162c35e82631a9a0c341718ac51586172c56447b799be1b442c586bd0f6e09f46b292c91b1e098c6a6830d05c62b123dbc0351bca011405b8d7727ce0844a578de1025a1e143c887a98b1216341fa845f0912514c64d46298b12162c3144799883a52023c6d0691a6118a634990f4817700142f980c90b1216341fa845f0912321c04280a501761e322f9c00518024eaa29bc5890b1a0fd2218c7550add02ee3cc80ba881f162448b434f8dc239b208ac13724d1016602780fb086100160028cdb0b16373c20784f30a6e37341a785131b92012c20e8171031205f40c38d151b3e34b464b81310066032c02c93ef0f2220fc3c2800f0ae6372c6e981151b164f5c18e87b71a7d177636186cf009e014c28f4537881e373c283834e882307340ad440f800a336c18d834f99ee001466d817d069e34b21f8c43b27d10d3e0028cdb031e065468a8091197507362c4858b188505fe079908882e703cc9fc40c78d1e17ba048c04d20310166120824d0496352c4ff8d74801f17a429b4005800a02446c58107041e082c6ba82631a95001606380911b1604ac0028cf701da016464b8173021a2ebc00741738122362c2c4858f05b20b8c1708d4b1b3e099c0f44059800a33dc0768047018e372c0488d8b0256041c01a85890b1e033c007810d05b20b8c6a58263276207a46ba8dd1224e0fc2007c0ed008e372c0488d8b025600d42c5858d0f3a1e8c3d38787082e106c6e4841109e6045a002c0c71b9602446c5812b006a013c0bf834f0f4601640028cbb008a1e04201840f1a960b8ca00810d1a2a03ac00781cd0862325c12681728863163c2c6803b0c51103e0638dcb00b205fc0488d8b0256001465d834f0f46041c36886bd081e0b64185810d01de05dc68a440f8122041c1318d75008a362c09580350b12163c9d881e91ba20fc612093d2800b031c6e58059069e1e8c0bf804f0122362c09580350b12163c1f88d75000a352c01f8bcf1a2a03bc08682d905c20c1c9d881e91b3e35846e8824104ce467c64b878f07f900161a787a307e235d40638dcb00b205fc02780911b1604ac01a82e32802043468a8005001e2f3c3c0803b0806325c12481cc87e3024462840598122362c06a80c91aea32ec02c83f0869f031c5d7834e87e309fc6b0434f818e372c0bf80911b1604ac01a861d0c2a1e1c0258049008a37246b08cbb069e10c42198dcd1ba209fc3888d750d3619d4166434f806a031c6e5817f0122362c0958787009631b46e4417f882e109c20d87e11b99031e0488d8b0256041c01a86d10d7a04541a78d1501de05fc16c830d021a098c3d18d7507e232ec02280c70f0e0efc69680e70366051409b87a887e3024408386d10d7a05fc18682631aea0c2c6c585890b1e03741df8d2d03660e4403d81e482ff02446c5817f1a5a458c0bf8d2d0122362c20783f11975103e1da82831b710fc60bf8d2d069e064468a417f8122039c0bf91c1204505fe2ee8d4b069e345407780911b1604ac1f8810d0f461e4c6ba817f192e09241fe417f9aea02446c5817f081d17761a78d1501de02446c5812b07e204343d18793020e16242c7826303d235d412083fd192e099c207c3b91b3d0ff604380cd01450fc61a78d150122362c08a812b020e00d42c4858b0b1e163417182e11a96367c13181e7276207a41338d7500fe37441208c97019a4fb43c892f7081d0d3e1a7816b1a590d3e0488d8b076a0efc6dc8d7504fa01646b041158b12162c0ff8213041e37446ba8693087a17ca048c091022a34b41fe8d7502ee24c20b9c1771b3d05a61378398822b02446ba83fd069e04543c7816902ce367c64b824b019a315a048c3fd022a1e7c2c4858f07e2325c01d8091252e05cc6a58d9f05ca059c6968129021a03ac0769089009e33da1f8c34f022a1e3c63d83f1197602142ee80a287e331ec499834f07e237441fe81150f3e466c6a5820d206234b4094810d01da33dc489827f232a3582818c6d10d7a050c81890ee98f70d3c07483fd018645ec65d493387fa0b649cd8d4b05ca367c49980cb02d234b2499c34f07fa04543c7893318af028c04294851975) (q (ReplayFast.packedGroup 6 0x2a665892d915dd02462c4858b018d002620d8786800b107c3c34001800a52bc00289d3000a41a405481a70b12163c048800103fe05fc6f5800904224e6c0f28d7905e6000c94b81b105ee1dac9d3417f800a16242c693dd000205fc1038091015206bc054800102fe083404881ff042208740029069034e16242c7831d05ea4e9c2b98d4d03ca30f400182f70ed5087631285890c2a163c6a0821d27350bd618b80a9036235240cb8cec836316242c781e5187a0bdc20841af835e355c6778195032e32bc1418d5e835f0c746ab831d1a7e30f46ae83b10632357a0bfc00103fe024405486250b1218542c7817f273607941798db1035e09c41d88dc3063234040ca8283198906be0548091000205fc9cd82f31b6216242c79297077a35ea0bfc0a91a7e0c5c18e8dc3032e3402004cdeb041a353a000c091000a41a47bd80a9008216242c680011bc237ac06981af00124f749eb93ab07ea32740b8807900fe117c68d818f284633f43cb817f105a062468684bd0ce619d415d8d78801300043db8dd701221fd4054800520d237840698deb1ef616242c68cf519c200d497b87810f221e7c1fa845f0912002464e41af800a162448b80910672103c4988001193a02a400290691bc2034c7bd87f50a6e117c9d581b11a3606bca1141b1800a41a47bd8001081e3274048833912621fd429b845f0152378406985890b1e01fc0b88cf50f021e3c055824103ca353c126817727c900060548001036202a40008091000a41a47bd87b70fea1ea409885890b1a174401a87810f1e0fd400290690f6e02a42b98de30262010436186cf08be122464d82f528a6155465f804d179e147c2b545d1815200042b98091000a41a47bd87b70fea04c419c85890b1a4f741fa8af71262326c22f81cda8ba1e02000c0050b1216346bf800520d202a42c4858d0fc200148348f7b01221ea43db80010fea02a409883391522103c49881cd0f02018c3c7882d2846174466e81711a2d17468348baf27ae4eac57b817100f201fc25e84931a0e32a433986751a160aec13f82410ba234225d7ccdf199612f42498675194a45f466841cd8fea02a409883391262018c416884310f60732548c00520d23dec04887a90f6e00043fa80a9026216242c680350f02018c3c7879f105a210c43d800927ba07360548131000a41a42c58c9b193212f424986730cea31fc64680db04460aec13f800f039a09040018c8b080217442f08d69188d00260548005284648f4052945301060024086837b275601e405f8ca902ee32da000c7f5015204c419c800520d201042c4858d27560fd4035848927be24c43c080630f1e20b425b8dd51936508c68c80a528a6000465f84f5179e33ea498c035006e00cc5d78c808feb24cc18e8cf88fc34f749ef47a9800a162448b80a9000a41a46f280d302623dec2c4858d1bb6012c2078ca100661e043c793ab07ea01e422f80a528a6020c05f8cc4881f2a440024091800a16242c6840f01221ea49ee8ca08f5300142078091015241a42c4858d07ea122464e8c9b191e1c442b9815a881f1b0c36885890b1e07fc3d48211042608341038d6d1a8635640f38c3d04c6014413f840f1b7d1ea60ff85890b1e364c1078205041635ec6b38d5300a209fc0f38c3d04c6408c207c171189d02463d480a9126200148348f7b012237ac6f28d930152032c01980050b1216349d583f5122e01e403f845f1bb6012c3cc8fed10524e8c12084bd0ce60aea048c00520d202446c787a90152032c01989311ef6103c6c6804b25ee20a42c4858d27560fd403c807f08be3fb425e8241054619cc15d8d6c81231ea405480cb006624c400285890b1a1f843fa8ce107ea245c22f8dd725ee1e440484af799be05c468c47e18f5202a4498800520d23dec20787e10feb1c440ad47e18fc2375a3d4c0a9126200148348f7b0b124f543fa93d10f5236443f089171bad1f8610980a9019600cc002804b25ee1e4401987810f3e16242c7858d27560fd403f845f014a3fb40048241021a079467147a98152001483493d5019600cc361893100821b3c2c585731b1e1c4410982f50f6e375497b87910a4e1ea49d58cbf00d62f3c3f0851f1aca300a3dbc40f00090bd6054800520d2032c66c87b7010e00cc2c4858d25ee1e4417a47f58152032c0198931000a41a42c4858d07ea245c22f817119b2021c05287910fea4bdc6eb85731ba91fd657b82130fe9310e11390ea81230294a2980871982024468d4baf99124f5c6474af7842608346c793d71a9905fe027817e95df03440658c8c9267012c0248d628a6f14dc00249318262244e0978d908bab034c2ea47e18d861b4414683308be737ac9918dda87071a543b541278e821daa05dc58b15de1f8488485d715ed02a62f980bb000a16242c68cab286a41a469c89131a3e083401b804d008234c42148383295e34cc0548d231262035409387b9290e33ac0799089011e3ff418e8d21253223be16c9054824f024468287910b1216349ee83f5190e117c04393fe815334c405480cf190e023c87940a99226347c13f8d21036e0e0ca578d33012234e46988429041a00dc02680410b1e16340548c87011e00c40798ceb024e4f6a054cd210092341469c8d310852347c10680370b12163404380a90f021e3c17ad44d07e902a668280871a42) (ReplayFast.packedGroup 6 0x23dc48185d111a5240e273801691ef1e5c00b803b007e242c4678905045e44b432b826f071a244414e88f712050e4e47e87970c5214d41c4839311a6239448a833915c923de1cf931e8c53005c47b8597120e246c038806f0c520b641a581cb007e249419f837b1e45249601f833f0e823c92314c629123715944af46298c5214d42b289048c531b6c00b86f50aca24141c48925073e0b1c3a68305118e0ce44328715233218a248ac017073e1b6c00b86f50e9a231c4328ae8920f1e5c2cb856512a918a62e392f312b1165e47e8797002e158c314891521f6241c48d90cf109220c4425911909a21b7400b86f50e3e16041f2863b162a2d2c2cb88831136171c16e892e920f241c2738928925f4bcc48649158f2e278448a89b1162a072c490c5d111e1246e49784e7121523f600b88f7941a1bd45b285e9164a005a46dd0130e620de44814899808e4602416c9fb11d224343dec1cb244d1ea68029015135d1dfe4bc912d11b519e635690e28b5b19142d6464f8b0243922dcd12d13b9154e31987388a6f066c74f44e99d7a38e474c42c5835a0e7478241f5a72a152200cc77f2121005e936801703ea284449f84e906da006416c82c506720e5450a924f117222cc43290c329ee266c3108bfd1375006600c807100de005c508892106960cfc037803d008201cc73b8f7d09d6150c7c244e9803249b400b893f0a6a24841b78921142201bc038834b067e3dda1aac5e90aed0b1649082c720cd00669368017127e2844037803f00e6150c2f487690eca23f43cb837113da1d0429a8f290396248200bd26d002e006200dc5610989005e00b801502c61554a914019a4960064936893700360b34037806d007a01040388073058a28343cb85f913c2150c4e292f313ee1724264897d09563ef47ea84eb1d010b16416801ba25a1d7c4788a0d138a0dcc320925d0dc622e424b801b13ee25f48b689b10d6e264c37f85270802418a00cd26d003217a4009806f00e6150c3af912d0dba00f401f804100e2548c1d5801b09d21924162893911ee27ec39185830dee14dc1639309060a279c2fa83390b9618f48e3871706aa3a0a29bc93911ee0dc403780710a6d13a62f4801300de01cc2a1803f008201c4274893911ee27ec4b183710dee439c4f38645261214de1a5839912360cfc7ba44e98dba13a490591d711ad13a600985e90dba22e445e88650ef615dc0d384e9058e0c1419c94f70e2e159c37b8569131d13a601e803b07320632162c06d0756548c2f4912d0ce2005401f80410c92006c27485ab017e0b12274c03b008224c491888b3117a430c3bd8575093e123422185531fee269c6f689a4858b192401d80410d1e1a44531848c80370eac036801525e607f434894e6803349b436e806f00da00ec020807100e60b1449a952307561c142a180130bd213a43cb8a070032256c3d4864f1fd2574481d86c1091a43b48214019802e005400c801b23720d4a274c7230dba00f4020807100e617e44ee92f30b0227cc37b85cb214a3a0c7e083559dba3ecc45284e906aa2262162c01324da01b401d801b008201c403982c5109222e4acb85370bee17e43cb8fe923b640ec4db84d1219e151c4b184432b6514de93682c51172565c447885700de01cc2a1852f0a6e175c76e803b1c22021c01e8e8301de00fc79980411f8201bc03885770aea04a4a1287910f420434a0082d906963e0a29bc03f00824bcc2dc862f0c6e16ac47289e70e8214da2dcc52f007600fc4cb879713b21ef42e7865b045e19542dc8678932f01c403989fb13ce1bdc81487a90962258a162c06f00e6150c43282c5128f1bdc2e790a4858b14bc36e82c5128e171c2eb92f313b21e5c4fd49478756548c038807312ce1c6c19c89470bee2a941ce8fb2928f01c403992f31fd207f42fc832d0f2e144c4cb42c580e201cc1d595230a5e1b743199231257a22f43bd857509622bbc4b3871b067225d49798fe903fa0b142fc832d2ba2144c327894695df01c403985c70bae4bcc4ec87a912b12b961638304871b0e3429b4a91914613a43d849d391724972498c6390c822392416c72d0ed51fce36c93708fc31b9c8bb47a9807e010432787a88f6f47141ba8ae48f5317dc2d546218e1602f416386208f2f1bb48ae4629872a14d22eac7f3295517461cb85368a6b02f416385348a6f08bc32a93f089130144026862b0c3e0a6a207c42d1f4d0bd60d691ec843b18ec9a4420d80020f7467341b19a6613ac66641af9a66333427580008153317c00040598196031402c93df18fe02a46419485031e3212054c0cb00b202a49ef80c71942031463f827f191605fc64c85b3036201345e781ae836300042c4858b007e27642ca8c88835f032c02c8c8500b2032c05480c518fe0a0c0c98c9480b3034c02c80a90baa062c6d28283076236f202cc0a9018a06bc0d8827d1972083402c81931951083665c8197194d06c606281af036205fc65e80010152031c662858f0b124a5c6568595195e16cc106861d0c4a331c34a8c4100060a6c1d58762841b330466285890b1632cc3888c58836303140d7817f197a000405480c7198a163c2c49297195a165401d80c10b1610ec10e820d195e16cc4ed81b0843b03140d794091985083602881b19182408a0d7c08f21e602a20bfc58b0b1a0a62063c43d0c51)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4722431d10910c64c82231c65d04560a8c1cf8371038e094c96a888b08c5183637582bf0c19298e3378239074a07f493b829ba9d6024c14d4a1580fa4802508c63509624272506c63f26824512503d5a313f1193e15f864e93f71b9c3758af293ef088c10f826a93e7191c334875f0d2d279607689e493db00cc066878693d7033ca11482d86ee20b2222c0d30e2e1c4c22291e68c07181c3018ac093cf470c1e549e1a9360f2a453c2c706110f2e1e588cb24e622f44f043cb919649cc3f889e7217e0f2c7fa86090e9a1abc45349e7919642fc93987f106da1e941c78b2893c342fc3a68ff50d4617ec82f8be293bb0e3c2b343cba1f22ca2129c22b0cba0a8c1e58252820f041c19c830a933f14bc808492b887a132a3f4c6e903961fa449588f1076e267c3eb49d98e4241ca1f6c0e927260fb426449d19e6e3cbc2d98f1c921b0e1c48648a99152423484249c58b463b9a4ddc4d12b0d0bae175913f04a926de1be921093630df41b98a9c87fb033410190fd07f915fe9fa82e50f761e8c4694015802a15fa259c015096526be00a8a92934f00545e6423f802a08fa0edc01503b5269600a94f29337005486a4997802a529a4c9c0152615263e00a947891830054460497d802a40aa4bcc015253d25d600a915a92e700548af409d802a02724b1c0151bbd196600a865892bf005484d495b802a422210cc0150431256600a9036806300540184081802a02024aace0d04923caa49fc09b08b9243600a857f1219224e11c872b29d60a6c1498093012e1a2c44986d104f524e626f84d9082924de89281a103323a82481c64b120523f637388fc8013012c00444bb8e4212ea3c5c1430f151e6602587988fd30dc43f4448f806e123a49ac6db1f8924c637189ea925f1b8c8b6492b86ea3052494c6dd2435220e373888291db0dd447649258c765402469c12111a5248607789e4871b02f41c6491b86fe2d7248ac20128a100fe3af803e88a71634229491185a65712088c0bd0221243605e91ee921702f499f4309817a0c22187c0bd061d0c2e05e830a920f15a44e846bb817a4bc2177c6bb0d7a1afc35c82ee920b02f48d249038cd645ba47ec75f26a523de01395ca91e30afc7da48ed8dd22b8a313c6190c4d169e32285a691d31b7c49548e58c6e4d5a470c6db26611bc6378951a91b71bd495f48d78c6a5592112c015087e08946ef48d381da04321e9c3d3286916f62de9160919f4f2c95d48af817a4ff2004c0d30011226e78c8fb703323992416d0db201e0afc98c860106b11f3e19b832f01fe5342299c1ad0a6512960a983612201126e0cc81a11d351116098812f0e2d02e622284a50172126a3dbc06700ca06ca3cbd59720da4c72191c3230da90c3605e830c8f174a9c0d9477f81b200323b1c13927964baa2fcc01520a6434217dd151017e132426280950cd651d20e6c033039907ee10f86d505f64bc42d085f9281a199c0fd473f8066033c3c146cd88020b52350c1ad2512225a328c6f50df6309a314c035006637fa2e8c6f90a56312224ac65f10fa208c25184948b730eac5fa4597896245148618853182d0da6374837504561edc89783b306d1157e00a86cd0e7e434a29ac22b06e255c2299c37129560cfc97d44e58bd22d942938b36872712c42518b20871b0e2480f4343874a19ac11c8292860b19540dec26b04e206f40f342db802a013c88740738dc64642038c62b091901be7ac8e09049a3c82036c6e9246d01068c6905b212100fe32386690d3100f641a878a807719748474017a026444c8044015807a005c16d803b007e14cc4598fef135e00542e392f312e9005600b82db00761bd401f88b31fde1d341cd88b910ca22ec88c803d0db214cc2c0801504821cb438f955f0e2a1c4c19c84e511360af4a678305105900fe16d80150c8200ec36c873106da43e429a88da807b0054120801705b600ec36c86f50e5a1d1c036803d008201c48eb88b9116621947f78b31218249cc4d7806f0b8e1c54389833f076614944b9803f0ec60aec926403f8c8a00fc02095c326122432037c03f00824bcc4f989d90c8a16aa00ac2db0076005c03780150f9e171c2e78072802b01bc00b82db00761b6437a803f008223b41c6801511ca16ac98485c70bce233c474833f0e2a4d94451401580de23b400b82db007601b400a83430a6623a40fe88d3017e44821c6c06f11da0b6c01d86450c920e3446b82fd0b8e172c039d2f311d101be16d803b00e201cc896839300de195c328895b071a17e417e85cb25e627ca037d12d0726005c3a382db0e5a1d8c117803b0db21bd438f807100e64fc41b6806f071a17e48a088b31fde4bcc86089f280df01bc01e803f008201c42d591fd0b8e0d2c488833f1cee1c546ca8f7d1e4a0b745484393845e005c16d803b0cba18cc1c993f106da1a821c9d12d002e0b6c01d86d900e201cc32885f91f32005c16d803b0f9e173c97989d8871b16e4472403b802e0b6c371803b11e2475c45988af12f900ee16d86e3007600fc117912d059a18cc1c691a90e62257c1b6932c871b0b6c89682cd0c66005c32e822f117622cc43e8fef2182225c4fb839b22150b6e31488fd1242165c31488fd072623dc00b86f50f2e17441c688e505b6235c31488fd002e157c47090930efd0b6e16d80168ba323f42cb86290726) (ReplayFast.packedGroup 6 0x226a510ca210a0e3462198c1db0661240e3398bba8d430e8435047cf8da61f3a41ec027120514de0a485368dc318e437044638c6a118a37fc6ff1079328610092dc97a7048465041cf8402073a4f7c5af13dd17e657485f8920b1bdc48241cd819607324d3c707134d265e315899689472f4c2518b9e9a3737040c98d1c9a333f6c7f18f6c9a173adc770819b1cc91c6e38d8d0a8c27184c30d82929a2f0d8c8de832e9a2b3e6c7bf83bb1e210ab615782ad0101343678c8ee1031e3ada685d3e117493426595836f1595341e0bb8caa83eb13440fa4d01889201ca67ecfab1e0533ee75281971eb933e606280cb1bf932c66588f1299db11542b54ceb8d7a1b44367897299d341246744ca799da33ac0c88ca699d738b40c78e1e99770de4552480186422002655ccab197528866758a21031e32b466386751d7133be6778ed7032e3a4a677c193235d32e665c8cef1c6606547494cf7844246f2677c191031e3892676ce9b1c76066c75f4cc7998e3b22675d0351ddd338e7838e9b033a3afa038c61b00e132fe2aa8566991b061c642495b8da21b3c4ad4265886e53e212cc26504b1316e62d8c8c995f185431282729893185431282709743242c953471b8bae173c5d04719995e32fa351c7190d461c6a134c6310db64d84624425b84d2096a66ed5e10cf5316e6718f7907623dca5a0c6330c6e37ea2d2cb412a0a316a015c027005506fe2d281bf19b9338e1da83bb1f1533860cb81951ca532fe65f8e69024a39ba61fc673029e12ac61f4cdf8ad2058a646cf071de60eb477e4c57805254625f6cbed1ffa075a628c00104d632346b88d7b14923502274cc5709d100ae015816292b704144ad45f78bee17bc11094f08937387c24d8eaa89d313a46288e2703423a1a657c129195d33762c786d4865b0eac1964cdb88060742668c0d9238133367638ea3033a3d6a665ceef1c9206547524cc79dde063c7524cc5896212ac4a24cc38ae63da249bc9371cae3c2c0ca8eae9983033c0618e5c96eb3a3c0cb8ed4864319cc5ba832102b531b60698c6c997f04ac09481211d292d2e0268b4a816b505405a4c5798a2315c0cc81971c2d32ee7778f5907763d4a659ccb31c7532e67628e4103363a82659c49b1e0d32c672e81951d6532be09781231cd531b60628e5c8643173c1904b7598da175c5ba40e3886a038a64ec6330db241fa071c0e319391b868a086e1256932ae14e8caa995b3b6c789818f1d6532ae8ab83bd07723be2654c23b22ca0a520f7c5f7113e02020dac1b503dd329e0ca8e8c994b09240eb4a35849228d2650c0ed022d3276a0a9456800b012c0024c9b81c6132a2a0c13b0a81326627a8990992f0514a134c8f88425102645c7550ec9321630a862309190bc605e82f10da9038612f80e0990701240228e3499033204641821104063cfa641cc811e72081c7a84c81840a084c1078f3a98ff3d041018f5298f7084cad84aff89a22bfa4f3c4d113cd31b616684b109562dda62fce371d76066c74b4c579d163af40ca8e2a98a331440cf8193033a3862628c4e90322063c70e43238a020c8a29bcc4f0a6e063c7114c4f9d8614dc71f4c479c923b240cd8ea4988339242498f60982f38542498e7e92ab082c1078f2080df01bc7028954982b180c3054bfd886a132a1acc70110d907661bc822b0c8207641ac44a5889212925fac63510fa420c23590510ced2f3e05e858b0e124cf22afc6e520ad0756368855e83a748a482c925c80b71d7c61c400b91a61e8c3c987bb03aa074c02d800a8133024c04c8296881b0364a74840c975f038c21a9428975306ec14080510872168c823825712be50425aec0fd26f10a6e93b8239075619c414d499f873a44040a9956890731b744cf44f990720f0c091813109f114de0c8853694bb128452e4a6d896229b25a5c0db01012bd62d181ea95d3013c028832c9517214c2bb44138cbe104a544c1532a4248ea543c05104360202542cf9524923e72541c6e7203a419253cc6e70dd62bd22ecc5d91fb529b62518a5894b73e4c73c84eb1f3d219e0368867201129261268a358b2a075a1c9c39324be2d3a1c9c393162212ac5854a219d923b6c33a8ee28ddf186c3098ba88d4b3a440ca8e308bfb17fc352854683af2a1c2fe839b03ae2a2c53c8b5d0dde232a473c6f526491ad61d18153211517f65438a211512075c54586f50db2239c51a92130d6a0e7c33085fd0bb62a0c15e94ce91cf075c4738a8a944328842b28a4894432a1c0eb8a8b14f217a43d48a5a83af29e40eb8a870ac62ba453641d79512075c53681ad27062a1a0ebc56114922a2454281d7146a54fc510837d14b62d2c571c85520412a160eb83a7146929964328ae283af548c543924b035a2f3c536856914ca296c8e78baf10aa2a1486d875f15121b640eb4bcf93562a1a5e6d2fb24f12ebe25581ad24961d443a9856914ca14ac2bd885910ae13545fc82e915052d769398a869697436c9274af7874206b48fa4aef857e0dbc1ac44b388b212ca40fc579103e1ce2574c4d12ba642cc52d490d82d63bba473cae9118a436c47386f50db22bbc536937b1ffe1ccc53284cd0e1624341be8a2095df482c99c4ae9a182298c5414369857e0da2572c5c923892b8e36e8ae8958317a44a64a93abbe45aa33ec635096219f2548c3e522ea)) (q (ReplayFast.packedGroup 6 0x24ca003cdc9000200e402c93d119b23534077810d0f461e7c3dd800704162bc2003c0070f01334e9fb8cd29b53314451a83bd1a3d3576111869529d90ff600080391b5234446e08c931a8e35c46ae8423049201241fe4d4f9492353268fccaf0002162468f4d4d9a9e15cc6a642f380020f7436186cf0d92162435e821f05e606fa6cdcc51077a28d600085891926351c51a8db0999f05d42c48c51077a00046d484eb19ad1fd690283bd1b3502a600080390fea367c3c0878f015202ac0e68cce990f016469180cd190d373e65f8175190934e600083dd0c46185469c4d899b12321a6e6c00107ba18542c7821f244105a63128615273605a24a4c0010b1225241f2898c99d3013c6744d9f9b3e000250cca1925864b126e0cd29026236a2489cdc1122634ca65ec04b008a32f26e5c5890b1e4ec41c8903c9b93000421084231bc1370e18c8ce899eb1b0c364805104fe0c74675401199ea004269cc7410d49347e68f8d29190e292469c4dc1826604c46924dbf80d6019426549c18c8e4d8a4dfc15b137e172c4e04c7797ee31dc0eb45418c3a18542a04dbd8c3a18546de869887bf01ac03483de9b7b30b434e4d6d8e163464287904c94ab35b42958a4314d2142c52a4d6d952e297c2858a4e9aaf04eca458d569a93124c6b645418a0e1502574c52715d131fe6a48c7e8a831ce42a04db99d1206547144da5890e4e7a6cfc4190846375a6cace4d1d4e066c7654d938e160cca6c8c207000931d6816830495cf082c1098f3681772b9c63a80ba9b1f01fc03b84c49b1b504c2ec461b8c3644a2443c8871f3d362e9d8825a92f3146c0298978924708444914ac7846225d20a7c14f187e2b1a0dec657037935fe0e5863d04a935ee37a833f057e0e7c2db92f89af30a8c31b8cdd99ba15e2545cc211515259e7c48fd6910f3e6c2b98f008fe7259c3f988a50bfe221a6bbc5c707f235d64a88aa4976312845d84d6d8836402a631cbb31506318a134c1c30bae09a242ec85d2b09359e163830c98c316946304d658db21c4a6b1c665242507e633781f90b8935860ea83d0927f0f5449f4d5f88b611642448030892b18d424a4d59a2821cc432081d6993b173c64e4d57a85e1a5a6a9c66b056253526a5c6190c3e1a5a40ec81d1ea9278e4f190e095d314bc5de433195d20cc26a4c205041e3cf26a0ccf901863902642c00107ba32125b0c52f16c1285650a93269a431b444ff830e994b149c6524ce39a42338a652c52f17012dd6297852715a127de5ba8ec11e12067474e468d8d1a27dc756819b1ca927de0ce819f1c410d2e4fb826b05f20d2a2ecc5d91e31207640e8f27194a382a53dca7b1a823c225b1cb631e31350e21a94f89a8329ec760819f1c791a367178ed503423a3a13dd1510d1a09ea69bc08f03ee00c2697c0e7001924ae163830a8d2703a4349892a9a5b149c5694d219a42064c0c78eaa9a433b4c0cb8e8c9a3b06440c78e1a96eb483c5ba4a7b94f63b540c88e5494f7064c0cc8e2e94db291c5368a7a993710f464d43f587ee0fd403f93d887db0fb42614d19817a4cf2431c65b10c5070632081c099df1b6492a4cad8dea4c6c38a464f8e46193a3d4c52f0f51111e320844683b3403c86d81d8989f1d9465c4c1580fa44aa5a8c37b15351d6659584a116351a0e341875893d7186430f869c926f4a1c5d9490385c6092450d4801a7662e92188c61d0c2a0c4434b4533873a14ca3f5c4d118290bee06e82fa8eb31a243164739887e10ec34d45fd8002109420c8dda8b5726fc1f289528b530e8425142b385660ad4040450b8c7e128440f448b835a0e8424544a38e5e1fac46286070e9d122e2bb877b24c10cee39c85fd0e6502c632484c10162122c34e432396a24242190cc2110a50a1e1d089e0838318e40eb4127824e07040018d1c8383049c311861513d600041ee857d0b12162c339876b038109962a685668383379c1908ae6824f07040938673072e18a212cc0db229e09ea0e0c6730ed60a1c39481c1024e41e44f582650a0e15a4191917d02c2156c49b82850c4209641cc4323995a32e42518283074233bc785426593d6070414384d9024e41e42d4833b21e618641328bbb009e142c2598177024e41e45dd85090a16226c627813b009e3f6c1d2812720f2240c1cc843f04ba16ac40042878ace0706339876b02ee049c0c181c10e06437c33885070eb20a0c65c41c182ee158409381830ce615bc0e0828301b60a1c8a78d19260618a20e0c5610ade060c44d8127030605dc0c485610ade2eec0278df7050a09e413e83230d82347412e9303038224444af4d1d824e2dee33986298be2504c84a8542894718a425184ab16f5346e36080bd2065313e142827d0b890cee26c833a96c7064c7db4a218c6641724f5c67316c6049a4e2c279050a18b2481c2ad07311a962be8566824f060c09346298962128a27dc4fb0c5206740cf8e248c5338cc0d08e9289f7395c757819b1dad049e0bb81270316288421f93e90ce6525427d81470276240c656862909622d92314cafd0c5114de29b86a5189d1c668238391060d07d60a981f48c531c643148f131dde39c477c8e011d8a3a844f5820f008e1e4464787a11e1a50044e243238a0e142c6fb83229443240c093817703062882093c673024d346668d8d3697774cac78c43238646) (q (ReplayFast.packedGroup 6 0x34ec6cb8df917ee016457392aa8153001c00880c7021e062c1c18d550151062e30a86bd06d502a600380a90021043e00880070312062c0bb80a9072a0ff2054c0a900020f741c18ce6802300440c1818102fa001c0b592c904c632bc642801501ca1b0c3648c690366515485c8ceb06221a44141833710da02762b1856e80230834008809d0c2a1af43a28563086233c204ec20d0ac6000c00386c3044609940c38171027e43bc087809d0506537c436856e84cb004430a86bd041a1d1400380030ac63484878875f0add08361328011002a001c1068411191633c219bc00107ba1b442c48309195e28646e990a31002361a132c00700220054106800107ba188c2088765066e061c0b88c8d12ae099429c43378b12163c19b92971b9e063219bc20d0822322c3b586c30c4a1b4418795bf066e373c426827f0be1104630e85890c2a162c34b8db51a7637e46308411274e351c1b993a904fa31745524011800e187430a801100061d041888b65274e525434b86288023001c0088189187a05dc10686d1061a130452a82b10ed51306368830d0c3a185464f420d8b12162c62993f3274e2d92008c1770316001c61e81890d861b4467a83fd072232dc1068d3f09821d940088bff066d004600083dd0c4618540bb818b031200e42c5858d00221a942b48b65082a3624672879f0996323c0c98d308997336468244c18446187431286150d2e5382106c5890b16314c9f9820c87fb33d436186d10d9256fc8208cea86d7000c6ae8744815303a421d88c0800f001c0548187031205f41fe8c4500060daa1fec007031202a435e85630b12162c2f789c10add02a6003817d015106fe21f93e88153001c00083dd0c3a188c31286150b1e02a40c3817104e206fc1f8853927d2323403f843f0e72159c910854d0ec22bc20dfc0a9188a001c0548187002a06fc312861504e20dae2c493d71b5106fe3128615030e09c40b886d10b12163c81e81bf185a448c184826f94320ff20dfc6150b12162c2f7861d0d3a06c6645826f1a56348c1d78d2881530624003c007240e02a400180070da216242c781b1241a0794187919d188906c605480070e820e548ce8dd88153001c36186cf0da21b2435e81b1015200540b58181037e1504a108972837f189430a818104e21b442c4858b0bde07a41878c768363001c05481b1037e15041b581e9189202b46e841e98da216242c78c9303d10dae00381bf0c2a18740d8869b0e7202a400a86250da21624187826d1b4a31da0dfc76b015231140d880a9002a001c0df8dcd189202b40ba8bff12b506fe30a86d1061e189448141b18152001c2c4858b087e503462240a9800e02a40d880a9000e06fc1b5818b02ee2d2a1b5c0070c3a18540a3876b0e72150a0dfc18b15e206c690681be815316fc003c6250da2162430a858f0152083400a8007030209c40d881af061607a41798c51146a0ee4669800085e716242c59455180217d20d7c6d1035e1e2c6e6830e8363189430a82710da216242c781b1061607a463b858f0c4a185413885890da20c2c0f480911a2106c630e86150ed6335c697869a800f02a46228007015206bc0d886d10006373418785650b124a9c9e684cb28ee0bcc0ba8da885e718946e1887284df48143fa8d72836302a40038003041a06bc2b286150c3a1a6c6e6862517464ed406b8296835f000c66b40078152311400380a90c4a18540d7817504e237346678d1e835f02a4106818d0c4a322c3b58169a5b221ca003c011041a02a400083dd0da202446e7816906164ec43ca81af16ca001c9f28d4d048e2efa0b4c20d015216242c585ef0eca275466b40a9841a15f464a817f1b3e062c0c18c87002205dc3a0800100721894368858919161dac1b58d130ace117c25f84c101522d2c38c8c8112661e043c78c4b0362000477584eb213d02a6643801100020f7431285890c2a0bcc0b4826f17da02a40ff83490101344e2b08d131696363c0df4b4b8c4a1b4430a826f1695344e312800107ba162430a82f304de2bf45f64c958e82187430a869b0ed5312e64a94231a2515f61068741012234e40c581830af92d2e1868a558c4a1b446458c4a8afb372c048800107ba188c30a857d06da187464587650eea2d940d686250c2a09bc6998ffd14a902ee368830d0175255e00083dd0d861b449eb813f044643bc657810f013a09fc1418b4b1a7e0cdc220945f1492347c00083dd0b12428c6e08dd312ae34926a8d3d718892e8e30a861d0d361894138800107ba16246288bed077a2e8a6a3c3b11b89344650c846899af1b442c4858f207a0c3c9e34cb78d861b3c36886c90d7a0c641418972993f1a5c05d45f1943217c2649cdcd061517c66948d11032232da188c07d062217c25d1cc8500020f742c4858b2146374c6d8871b174532265248dac920709b464444698da20c2c2348c8500020f746b88cd71a8e324c85189031b0d292600085891be2327c5248d509bab32142b34dd38002351c2ca8db09a4b00046d88c931a2210940e64cf199e234ac69283ad1a5137460ba895a9b93005450c4d55a7ae061c65eccaf194700042c48db51bf2328c5248d54991328646da4c7798a2286451a478d848e092c64441bf80020f7436186cf0d9216242c786bd0f1a06fa578c6250c2a09bc00083dd0b1231da3cfccbd04fe) (ReplayFast.packedGroup 6 0x2fa402d8539148e2904261852722d1057e1ce82a30c0a294c1d58671053a0dbc341927915de054c11486090c1e2914935829705262fa452580b703da016c5208401093a057a341c2a3204a1fe45279007148d1816151860514561a0c50d836f182229141cf8a41217e2314416856314a11a0e151868300b6150452284d10c0a1f7c5154605a1f60a8c5288b410c0a286c372837d14c644dc5254605847248bcae3839b0c0a2912341c4f30c5917465b2805b0a4e17442b18b8f0c5a2edc0d6885f129a2c640a4925a8ba3016c5b285270ce6158c31685d129c62e4a2e8c6f9099e06b442f91151582215c0a4886520e217445d3925b162519663b4902c8c5b016c1aecaf716c9073632e863706e208ac06382a306ba23941e0867b078a082c214812f039918960a489e6874f1b6437a8fea80b72dfc02d8b85035a2e041a088cb0ef632942bb41d386e2189202dc1d3074e2e0c1ca805a874f0e9c58681d30c5a290c1158373073a2e0448d88b307e2548c8128ff30aa22df2316c39100b50e9ea4881d396fe18b45c18659170a1a0c55783a7059e4994521837d24ee05240b081d316f91a0e5578b8306fa2c340d6839d105a1fec1e1833f17011966557862d17061b941be8659161a0afc1cf8b4d0dea2e0232cd5110c5a2e0c5578a43202622cc7f783a1217e2dc2316caaf16fe2e043168b850cb22c3402d83970a66290a02dc3ab00b519661c783a900b518b65c0833f0ac62bfc5be4629912e3fc4312438589a22a2a02dc6290c5a2e0402d8b0d070a54fc521837f17062dcc8db836680b70dc41b98a43170630e42b1805b06cd18b63168b810a7217a47c646298c5a18a40d68b7e8c5b0e7487c8b0c8c532abc3148efb06f60dbc52195cf161918a6557862906f60dbc5218b0d02d6206a314cb81155e0cfc3c58f708c4b06b4a92462384560afc1ba8a888b834a6c85244818cce179c2e04105873e2e4a07bc0f7020911de2408477066d186e36c936e852b186c14a46218636063230ecb631dc10cbe360832e89ef05d427b46158bba1a72308c37f14611836253915110ed182e0a986e3057e0ddc39880731166183cab746058cba4aa2301c39f06de18322fed155066d169e37687090b4d17e699d8470800300046b6427b800209ea178c00105e117ce00086828be3000468c45dd800227122dfc001283916d60008ba084b7000412d45ab800232a22c7c00116b916360008ba88b170004467458980021d8a2bec0010bf1153600091cc84af000412b42fb80020bea0fdc00103f5150600086208a3300044d7451780023b7a265c00128f513060009540895f0004a9344a780021462147c001051d040600081008627000418944698002145a07ec00101f9111600092ba8823000492b43fd80024c0a1f8c00112150f7e000865881ef000407b43838002414a1b5c00120890cde000862c8623000436a42f3a0da225a137c8a30889099603a80be84c719ac7f0420d90ba083212cc65d094e154a106c6f70419094e05b92428447000412c420d8cb616d20f4ceb51e2906fe653828319c506c61938260835f0004a0d418b86de35ea0bfc04d1a6d043e04f8d40818f0dc412940bb8d8a1f3a054c4771a8502463358892802b00543054059806a323a00ac6050c0500463738a90800f04dc99340038b2a276a000c0010f6e001a000c00700ce01ac2a1800707be01a42c785890022000c0f28053009e019c032806b0002177404887410aca16ac4a480b50be6347c00a8dbf0d2a366a00ac0010b123f946a78d888023001c033806b0a8600440488383000e016404881b10029024600385dd07be014c028804f0b1637bc6818c5d1932377202cc00702ee01346744011800e004400a8c8b220900561ef8053009e1b0c36785890b1612bc29f8cff132a26344c885cb1be100461ef8053009e16242c585dd274e262c4df85f2800f162430a858b0d7a001c0088015030e062402c80030e8a27fc9f9800319110166003801500b20e0c6fa40598022061c0544015802205f40088015030e02ea00ac0150022001c30a86bd037e06243a2809100b10056008817d002a00440c580bb83123544312861504e216246d44015831602a4048801481531b4435e86cf000e1b0c00881710c22375200ac18b0c4a1854008818904e2163c2c4903d0b1617bc00a81710c3a1b446de869d0612448c1f8826e8023001c0548011017606040c1800313fe185435e87450b1616249f9800107ba41e45248a5a81770044054818b018e060c00a92c904c602ec1c1810e818f062c00880a9000e1b0c36786d10d7a031c642816b0c22159a008c0a90da216242c5817f0022000c0c0820d03d231441878a350f1a075c2b281af0f2a28945118a1f0d4e286a0d7c003035d083617980a8802305fc31286d10b1218540c58271002207a4628830f1b9228d2008c17f0c4a18540c5827101521b442c4858f207a0c3c0088091270a3724234418b830202a20bfc1830151043e64283368177098c65e40a9800e2d940d68d3480b337a45b240119bea001e003801100b205f40c1818101764b241318caf018e328a02cc0a9000e004405d805903122f7205dc6950706000c2b290c480b302a400382630c2a02ec00880c702fe17f43cf861d204601642838d5680b3098c05d86732776244c000803907ba)))) (q (q (ReplayFast.packedGroup 6 0x1447238201006e013c712812300a6396c033806500d201ac2bf809304821e8c05a8009090e3972055c0511c8e013c712806700ca01a403580ab1c2a043467c80d118da002c0708e430afe090424380b481c3007424380e0821b0b640278e250156385446987a3006a048c0028e4b00a6396c0288e4700463644733810f1c864b940868e58821f0b640278e250156385446987a30f7600d409180531cb60144723806700d2167c10081b72272074400487871bfa164472e841909063962055c2d9009e389409180051c96014c72d80511c8e008c03582f91c8605bc0878dfd049a44e424787b908321e4472c94430155043e02781a7021d05be0d3804f19f2043e0b68cb8800b013c7128245000a043c0c98e14821f09746fe8033048a014c72d802304ca3904087816f083e10647338e5925ca50d47218591036905be1228051009e391c7128125032203c41dd8e3302de3942132c06702f639441dc874b001509760bc818505be3902002c02100d20b641328e4303c60014133825f1ca20ee4005400580d20b6401082651c86078c1228051009e391c1028e25024a014c72d859f1bfa00cc1778e1517a60b843d58e5104ba002c06689ed000a106473394831cb10bbe16c883a85bf0eec7284265809e0b8c16f8e151ca205ec0b78cb8848b013c71280531cb613d473084f30a7d06f641d8e14836b014472381b7009e38940da8e1510760b649e287b50f7e44ca0dac2e303271aa45e94191840a2262086c4eb1cc2051ca4a409385ca234a037c2f906c5002e049800b1dde04340378c47023b036409e81b2821b002c77781831cea002c777806f0126311c752877f1ea63d644f2879d0f4e2f4c279800b1dde01bc75280931d92311c06c942103663dac03e9489081a3d82049c00b1219023e06f8e1280f7050418d80f320aa413c28085f080df01bc0b58ec880df04dc66891c100f24c9c7b3808f1c92037c70492db02fa39d403d879b0f4201bc0c18f58811f31047b6945f0a26516203dccd11c923d740b5819f1d9101d621e8a8680df248418c8f528017069c03a8cc702e2064470481a700ea331c665808f1d4a3db4a428f6700f6024c3ae804705de39d400587850f0e1e443d188d305b215540bb8f5905ca0dec7908fed0b9a117c7af92e707e9002e03a8ea5035a064408e81a719963db466394851ece01ec049875d19f60bbc0bb81b51ede3d6473a80ed1c1236046be8193021a1e8c122845f08ce06f47af8f2100de10e41fb8591001509163c98809015612dc25e80a5048a197c0448474837b117c23392c71ebd064e0ff81931ede06d6103828d1e79064e7ac8e7505ca3c8416c9437249a168c57a81bd258d064603a81a725b2332a08ec075034e341c663408f806a00cc73a816d1c1101ee213841b08423dac7b08f5f0a0646ea03acf6d035a0fb47b5807509e6143c28a85131ec201ec73a8035023a107402582ef011e17a4420411d8196031470492d91c91023e03a850f07d6360c0478f5318fe084c4aa8f6f115e0464222408f9b0604e42c4831d017a3cf410394171edd01ee6c185f120a901d61f58d83023a01f403a8f6705f60fac08e8139032101d61f5811d027201d40148265032101d61f5811d00ea01ec7ae819303323b248bd8e4880f70fb47b5842701a60fac08e81391ea60c6c73a803500f6013c17783271e7a31fc02487830f0a1e1c3e287910f46023c0c8ce4903220daa047ce7505de06d4013808f0126382476493ed280256241208f2105b2078a0dac1b500610fae07d80f312220faa1f6cf6d0a0e0fae925857086d73b240d38d0685df360c098812f024604a47b58f531d4a39d4079831b063e0c5417785010621035e8a884a701ad0b5e1f5802704660e2c98882d70cae0fb41b586c3047a432c364847b08f243cc43c81bb15fa1af2367c5731f011af68658c690166159418c845f048242ec6418e711c023c347748f131df21084102812b0d791b261c5856121960fac11e9311004e43cc2b2816b26e60ea42b7876717751b0e1c5817126211af66608fec87db0e2c1f590cb050a08f21f5c3eb05af0b5c0ac919687d70e2c4cb90cb0cae1cac1f585dd10350fae059838b04664b344cb90cb0cae1cac0ae803126e617741f59193091a1b041f6462d8c5a0e7c35e88c50d86150455c882d0ac62ed2361c70b0d7a23148508b8f0d6a2ed439286c306de2ae42f884cd21662dda361cb8f0d7a231480788468d7b0e7c85f8b768c4b0e6c31246a58c8e1d7c43f45db80d651f22e9c5cf0b922d6a1fdc3fb0ba64a722dbc5650dea0e7c2ed833f06de0afc36f85b7169a1f5c3fc8a752a9e0f0432b80b3045e56d22edc6f5073e2b7c36c92130bb62b5433090a52b4a2b62341c641230e52c41274609809e451a0e6c463039913fe27f85388c0b0eac935455983120c322a9c3730aa5127631a953a882340b492c81d68537196c64e415f854618145298671053a057c515914d053649dc531809303da292c208805b093a0584522449d8dfe2902208c29b03ee08e4a5483ab24961c1446c8be912ea29145208a4708221b5c39e916714a1057e151860514a60eac925867302be2fa4149c367149d057e151860514a60e740af8a1b05260fc4a9183ab00b602ec0f681fd1496290420086ff148a156449c8ed085270eac3398153148a) (ReplayFast.packedGroup 6 0xe6c4bf898124e6231486d891b1aa62372048c09d0e5a1d941f6809100ce01940d9804d0eaa013c2aa84e881230fb404e875500ce01940d9872d0ed6014400f801d009a013c274809102c50b1665d88ea837b007c00e9134813b0fb41fb809d0eca1dac0de875500a202420dec93b0eca1d544e7806700ca014c02681b3058a260204ec3ed037a1d7c04e41ef8dea2c920dec3ed0aca1da40f7875516ca33140de440b96621bd42e041ef80ce0194034806b13861da444f81ef13ea15944ae802300d60fbc353917f13bd0fde1fb840a881b222c7a6440b87da1da43aa815b059a06f4255897e837b019c032804d009e06cc0de43f7941e1d7c04e83ec8077071c445803a87db548c1fb83ed12e226044c38067009a013c035840b0a7625b48ec85271d69102e033806b0a8618221fbc04d00a20fdc205875f13ae261c206867f0d2211148a58261047224044a183710e823e6a206c053130e01442e18a01081a107c7e38445894215944b5441f80a201342d98e4509263d1a206c053009a3f3c73184931fb1102e1f6898712e2014c4bd889f12ee01a4035805113de159466243f78e8e0fb43b4897100ce014c028806b0a8625fc37a852f0dba3d2c7e583df12ee43042d9936687db2d94029804f00ce01ac2a1851b009a397c1f5c5e90a4e26521efc05300a2199ca4b43d3809a013c2748cb9191614da1e8c65f1f0d0dae533837109c90d96577834485bf02f44c78310846b195c19b8235158d09162ac830883ab1bac24c414fa3ca07540d682df073a0bc41b7836b029e0dac17882df06ca1dac25a414f8ad215840a78539098634b412287551fad0dae50c836d13aa07521b2c36f16010756178836507423424332856103aa2ec494641d585e20d941d08d090cca0754250928c83ab0b7c1b781d486cb099458442df85e22aa459591e5035a0d9416f82650cca0e8494542df8d6e0f441788b3905be2c6c8f2870514320d9459581ad06d62d9c29c83d30af63f4c7eb88590ea6208c24a88a115490f4e2938b3887a30bc459c82df1636479450c8b2b09860dae80d8859104622842dc8aa486cb15843ac42f186e60df4178856115390bc6178909707420dcc1be91e524c21dec8108a9e85e30dcc1be8a9f05be26c48f282efa0420b86502885485bf12bc50c4287a2e222ec45988bd10463fbc3bd91f084cf1ca422a86570bba54da0b4c22f056205a417b4265a12e426212ed097161108f632582b104c206ec13641d594320db40ea93731575075650c836d26e626c20e6c8af06210286255865f1af1026e0e68b0501362bcc2b1856502b62b7455c80411591026e0e68b05013640b40508aa70ac615941cb8add1572444451241cd81420b7c55340a18136028448c90ad160e1d6c2f1873507be13041b6838f0e062b745828ad119da283455c409b9232026c51282e1154e0b5c55c81d504ce2b748c581cc83ab026c51282e1154e099c56e8919160e07543af815b059a0b5c55c8871219e2bcc177884a83ab2c1404d8a2505c22a9c48c81d505ae2ae20eac26502b5026e04d82cd03aa2ae411e8b070ebe2c140ad825d110908f60ea8ab904ce0a1c56e41d585e2075458382e1154e0e3c11e41d585e2026c16682e1154e19a4050891904720ea40ea922a85e3026c16682e1154e028448c82f1160e19a46b042f184ce2b741708aa7039a2314850853c847b1d1c3b2409b8ce61da4178863704820b84553826715ba028448c867109820ea41e883650886026c11e86c10d8e07540a48ab9187e477c2a58ac929b6212c32f8af310fa125433b85c915f10bc633982e1154e0e3c3b542e185c2056a177c4b10c6a099c56e84490142420c43e91a308d6027c1ee917f0b8e19f414e82a3144a0e5c92242ed9096232433c854685c30b7c58282e1160e06b43af82cd04ce2b740a992292186214c2bc84ab15910b861338bc115b90b7e1b982672b522b72133c15b0ac6158455c8b0504cb46a412ec8bd0ef6408456442459e1220947d741cda182298c57c41bd9966338424d41b5982630c45a181ad0315064e53b8533169105be25886a0821f037c0d9410d8cba0e7c0e6908e81c31c2c88581fd1fd219bc5ca823b0816269c0ed811b1de902ae31f8d00812711a429040098b460f4c178400580120014728804f02ee32e2004c00503063942002c0091c8206040048e4102fa37f41b680531cb60144723804f1c4a008470a80ab1c86024c0029131290640b473385b32926243c1be89fc800b008c03583f31c2a013c71282d911a61e8c41580511c8e02ac72180051c960bb409080091c820db40298e5b00d2167c2c892330b46399c10385b3083e27b42ef800b016b19cc85c40ab849a15fa049ce590012390403584eb04ea3982004c04f1c4a008403481230156002472181e3226209040498dfd19f220ec70a80b51cb2019c03584eb0a86398205ac0531cb60144723859f0b46399c103841f1fda117c2ed40938156002472180690042078c12f83bd00150026055804f1c4a048c0298e5b00a2391c0338069006e080405a8e5901c220ec70a857f012609043d180e300123972070c0511c8e02ac0278e251bfa09342bf81bc816b01447238201006e013c712812300a6396c2cf8419016a37f467c824d0f0215fc3c78e1527de05c471940b5816a3854055883a816b)) (q (ReplayFast.packedGroup 6 0x49ba159c2b30a8a0aee1b3876885670acc2f483970aca40b487b83a918c50ace3a3876921ee189493742ad88de408214ac75f249500ee32e803a852311242588bf484870de41158682847f06b41ce83c3105a1fea0e9c39d03a5083631986d917f21004437906b041a436c4478b97077222da11ac05307f9089636c87f283d30ba442b400380060b7a0eec0030469038600180e083b7000c16b41c180060aca0dec003055906de0018c428323000c112416d800620fa0b1c0030965052e001814a822f000c28c4113800608fa04ec00303b5024600181dc811b000c31340818006264a035c00312f901a600190ea80cf000c4ba40658006258a029c00312bd00c6001803080a3000c040404f877a01366618f6280871b3c7bf4023a28a12c4422401f8956207a00dc669066d001619085748007006c0338003264e01340278537000a007c2b19262803f006c0028747009a013c3db8c4e803b2994463401b8036155400d92630009006e0a4800500360e8402780050006127c02980230a36007c37e801d0e9a232c3a489a2804714940028003093e2d942ba88531fde301493989b4803f0014001849f1312301442990c91315007637e8888800b01a400280430046000c34a806700ca0144026804f011a2d940d9801d05221d541f581e8803b019c03281b30ebe007c00e890700d5023603390b480d7058c1e94043808601a600d8003142626f44eb849f0bd230ec4c340238006019403584c8804304940c8401b80060194035801a8007019c03280910486000c162898680070244001802100d2008c046896f0d6a2884a898926811b02441218069009a014c0464023809a014c01180690122090c2b28981011b15bc50140698ac2008e04880030042008c4a98cc50d41008e04880030042008c1a886350cba014c028897109623d247e48069053a19ec4458fef1fd243044bb40698cba01440269039052225dc1cd90af0b6641f2011c0910006008403280690576002c15182cb11b9008600f801d0042008c1658352808700140338065009a013c0d98bbb037a32e2002c3a909121bbc26040038122000c14a80050086261c24486ef0a2e0e7c49340058122000c00280438e0a447a002c295130e0a5400186730122014c011804d009e01ac0028eaf1f623eb420d80431cfa045c22f811307de3ea2021c09d05b2000c0488fb100a63eb420d804d000a03240288f45009e3abc04682950ce6010c01a812111a63edc3d188091b221e1c0cd84b91f72080c76b845f0c7e002c67786810aaa070204ec00301223ec40298fad0836013400280c900a23d140278eaf011a0a543398043004201a404e9351107639f401a812102da12e46a48827040608043c7800b1e5a514c0f1825f1c1d05b60278eaf009a00147db819b1dae46ac2aa89a90abe242208bc0c90972209c3c7819b28a63b5c0b68e0e813b008c03591311e5a02741f98fa8813b01447a28201006e014c7d6804d000a013c7578043079a027441d8e7c8227119c0c38e0e813b106c064812100c63524371881320ae1012046c295000619cc048806700a60144021801f00460134027806b000a2604323887f013a045c089913107e639cc1ef8eaf1f623d147d68e7d1e5a3ea4064841b01da04840db8201079a018c3c08d490ede204c23083e508ca0234202899d13e10f7e4c0809d0c8e122428b8927073e261a14ac0030122014c026804f000a0a540d093331d610a567d884931f590276323811700d201ac44f85f513e5000e048806900d6027414a8003113e0d444c0864713e6045c2fa435181220b2a001ca170006261a165c06700ca0b160d982c4852b0274121898714260244026839b00a20b140d3866b1aa60a54480829d12360dfc85e42c5809a014c7878005009e32c40ca84931d61090e048924a838326d44b0907b21821d343798a06813b0e6c04e800312fe49cc46290a10aca158c4a290cf12dd000e048864710fe045c035802307e6007c0338113009a001402980030926305c7dd84eb0a863f32001c3df0005045e43f8021004640b437683970aca5392001c02300d60fcc8988fbf1e62014c7e4804d000a0144034806b0bea3f741fd8002813b02440268005073601a4035809d217e232446284d5022e0b2c0e089e907be17d41fb89fc8383436c88c8091073601a403581c104860f7c2fa4243a1b6014c02885c313b645041b68bf1074a0b120e0c6d909aa1c7c048804d000a014c028806900d616bc2fa83f706a20fec7e4849107da35640298051004201a40e081e503ae556c12189d087f7124c2d98f4886a30d4494e43f78b9622441a8c4931fb90b2e1a88a0e822f0e6c85f88c909aa024408b8a0f05961b741fd42cb81224d444fe864500a2013c19c833f123a0b1c6c983f70596266208bc09126a20e6c85f88c521b6045c4fc86d907f60ce448d833f11d6247c48743fb8c8a199465685c70cd61a5a08bc11706a30e6c85f88c521b602446a9888511e5045e322839b217e231486d88c710ca232426a80910db2045c3328cad0b8e0fda08bc091230a0e6c1fd86fb0c8a4d442c8804d000a013c1fb85c711524a746b2835109260ffc0998eb3264a107c79894391f7e045c40391a907cd045e3d387bf1d0a045a20fd3c525be24521fbc05300a21a7c6b58d4b0bb90fb60488d52813b) (q (ReplayFast.packedGroup 6 0x22f43bd91fb167a408458f40d7835a0282056c45f16d62d1c5a987591525027e88b914480ef06b47fc92030af50136295848a80871b9c8b984ec802b005432a80430ce601343b4887e809b1c143388397009a010c3398725002a159432a951f0bde158c2f8822f066e0f64a8f9403022219cc261807708ba02b41389523037a13fc286844080ef17c411785fc809b0e5c00a8565008619cc380866d03fa54bc2e2942b086647f4a5c948f0602575a00ad0fb008619cc1cb804d002a2d942b28563013e40b41b3809b171e2d14258836f0ce2253c03b839d07563e2a054c53917d6149c4b3409f809a158c2b2801516ca010c339804f171e307c4fd863509620f944318671184e253c22195a50439013e2b1809e802b013400a85630152013c61140a98086158c60c8565172624b461a4077808619cc1cb8655015245fc3498c9b248901362a280430ce60e5c03b804d205a0d9c027404d80ee2d9400a80d70bd2045c42f804c822f010c5b280771296045c5618671129e110c021894b133e2c8a08bc671129e110c03b85e909a2010c2eb8117067e1a8c45290a10a8d045e03b8b650bd2010c4a580d70ce60e5c55681170a0a1bdc1344117845e2ab456280b30a0a4b3438081f906024bca06bc07716ca005402180d7125a252c5eb40d7808601dc2a2809f8ce6538a03cc4b1219211bc8a94077802a026c03b807916b6045c6334079813e171c04d8b65008619cc1cb8565205a013c8bf8671129e110ca7c80a900f201f49e680d70962051a06bc99f1631027e03b809b013e035c2b2804f022e2c6206bc5651749027e03b809b16ca010c22f84490c6a12c406b888d112a205c3bd847108d6027c1ee816d2ada2d6a0b6c3970caa49145b28545009e45fc3388693129e05b40da81bf127e3fa20dfc18d20aa06fa0dac1a70af105b68bf8693072e40b437682af008619cc2fb807d279a051e0d98c5b276a345206bcb650136010c31a8077045e429c33e8a11053a2f5402786052ada2a9203bc09b16ca005402183970c6201dc06b81c3162a010c3188397002a2d9403b86e70136035c0e18599101a223c02190a70aca2dda06bc22f00860e5c32a887904e609b404f829d01ae2c645db81178ce2253c221899e81af112425885f90cf901de2e385c901ae070c438807681af17242e386310b222c54979871b2a6e0a745ec807fa1224fec1e84077845e21e49798baa809b159458e4015809a00542b18b4516ca010c03b8565163101de32e844910e20bb41488b5a802b013404d8563008619741cb8655057e2d9403b807f089218d425882ed210621f414884711e9a27ec04f829d04e208a44ec86b10d56005203fc5650c5901de0218b650e8e19cc1cb836f009e1da460f856506a212c41f28a84809b158c0218747072e19540278077072e013402140778dba1bd432e824100ee18c42eb807f15420cfc11788e1262a4d6a03fc39f09ce1cec2db8ab080ef2cfc2738ad6809f010c33983970cb1013637a865d0e8e19cc3b485e915fe1dcc2b2902d09fa2002021cb65036a19ac02181b51f1e010c0da875f1396013403f8077056e131493d404d836a010c3af8725009a013c158860d24f5013e4e5875f072e1954392822f129e0ac4136927b01ae02a411e826122fe079c18b804e809b06d41cb82f6808706d41cb865505721d7c34880430a72481ca4a813b02821c2c0888147022e0134174818c822f08c4168959104d9013605680b30a721c2c906872500ce013401681170d82158c0b6942b134a0f549db8d8b0b5905b62b78522822f0e5c32a872506220ccc37686bb19921d5c19a83da809b019c3858725013a045c19986ed19923fa49db4043836a0ae40268042815f0b1c05e831b0b7e0c7c185404d8d221954163839723ba04442b18565017a1a3c3af8725009e05b418782f7015e02b40c0825b060a0e6c18980670ada221c0268ca505762202182d14f10ed05b60c3834a809f24ac0c382f6808706d415c875f0d1e1a44021804f02d90ba61cb817505ed05b61cb90fb02da0ba42b1856d0772221a0b6c3970e1605b403f85ed08660c1428f80ad0da6019c0fb833282db158c2b7870b0a3614742b286d306660de4664404f8d221a3c3af83970caa1c943c593cd254e05b42b1804f031a1594056856f110e43ec1dc870b0a3614744bc83d70462117419b43b9809a2dd41b784e486f3169c385847c809f0e5c11784f6809b013c78a4043aa12158c0da82b90d22010c66881b12485010e15c81b50d221a3c3af83970ade221c02183b906f20efc02643b987723bb21bcc57307723d92021c0431ded0ae60da82b9087a354a15cc2b105710d4e0d68ee485730ae42b284c529a90ae661c839700ee0ae40578c7486a318b458c43218bd22db2174c18105ed0b7e83895e883bf0d1c0ef88a685af17a446142cb8e4a17c49c3892a803b1bd400e9272858b1c2c2f842bb8bd22784159c52717d506d62b28563072e06d416682b304822e341b381ad187240b456d8c1d067e0f945d686a70b8e30944a8942b1efa1e2c78641b5856609042b1876915b649b40da82cc85670e5c16685e905660aec2b2885f0bd2151458b88c316b20d9c81642bb8aca0b3415984d105760b148ea8b68858b12948a990c310a624dc8b542bb97661f7c58b42b3859a151415981490576) (ReplayFast.packedGroup 6 0x1946ad81f10f82012402b8cd5006a161408a8d0f01de1dbc0438181192101961938d9900f6349c03281151a1e33440cf8cb480cb01ec69383271b320c746c2805719aa00d402a85850b0613cc2848da1009601946ce8419080e203c3bb80c11c25019621b806501170ecc6b74065842e019203dc3271b320c741da8d8480bf31f410282130416356c6d78d45064a0cac0e6405d8406081c6b781911b5d015e63e807a80ab161c2c1805d00aa349c094812f024633546c28cf3063a41546ad92e10b0e160402b405580aa369c096817d19a9015e16c82f90115015602b805500ba161c2c2858300be33cc0908cd5024a356c0f887c102ca0542092c05f19e604946c2812119aa0c5c6cc8165033a343a0a8cd0f01e21dbc043814d82f23242075c1651a1d022e0e88d4480bf015c02a805d0b0e16142c1814d196a017c07580fb01e6343c66a808b02561dbc6c287c1063a047e0f88d5a80bf017c02e811f18fa161c2c2858326f24bb482784f30a0236842f8840710221f140f88150829b017c02e811f18fa16142c180d9287e4de4976904f09e614046d085f1080e20443e2814d02a3356c18e8d8520aa04ac66a414d8b0e160c0f8414784f6130c24282228217171ca2d4109874218a2055c65b26b501ce270803080db0e7c1158371089501060598bfb060e0ac4117870e802f13442c88a790082117c084807300da2b344c2898317ce054c0a8814d0c722cb40ed8a610702404c0e587bd002e22ec45c88b307c60f843e687db2186151c3078d7f229231bc05282110f221e143b8810b038901b6039806d008202ac848410980da01042b292290157200c45e8147015645045f3844f133e010c5b740ab8146076c1be8b508147099412e406d80da01ce2b2804080db028c036807316d218c45b7826512622cb2039c04103b602ac0519277029201cc54a810914c101ce0a486390702404c03988bb0c1e113c3e6914905462f82084d507100622f497a40ab8146010463c8be703b62a6c93b814914c6541c639884b22322b92051cb030c6201b4555859114f22b3487d84d126ee2c22036c0a3008202ac03681090546159454d4109814613440848a2904560dc42a78acc822f1fe40e9410981460424ae0836f150240bc3fc903e82130104051806d073a52da036c59114f2117c5818a951162282c504863d00da4d64166406d86d208ac1b782bf09a21604390829f054205b4433806d07c60f843ee87d702121f3481287b1021635fc1af81bd022e05543c887c302ad05b6150829f06d218f41d9833d295604243f783e328cd02ae1a6842f0b2229e431c95a08147164453c80a30c7256e2051c0151612054c1ce950b24f1010e2a68453047249dc33583a508ae0564a8a80308083028c02084d102da112400a804304660e2c055909107ca212c0dc90832a06235c3258c788157028c021801502da134402082cf232e052483281b917cd010e0b68041014600540da8b6f008624f41208941015506e61f286e9109621244019119106222f48e484f105ca42aa0dac0a30086010437481bf0b2606e445981b5002a4c5c5dc41bf8372028c0208861239206fc00a8bb8837f0ddc86b41b98082028c91f8015177218e430541578ee207243c4410984560dd415f81cb0c7a134437487850eee1e443df81bd021206fc12a87cb0f922034327902506be055c0e4859b03720f843b641c98b6207ca0dfc117014906f61158375057e072c31e86e911da0bac0ab80a4822f0dd40438451022d06d6ab680408147028c0b6c0430b8e4bcc84340a3808601040da80a30b0241944928a83109220c40b68882814706d40208043162a0f94268863b08921ba42c080a308e62064418888309da05b616e84bb0e1a2a62051c8fb11fe0f9431d8449014611acac188148147021c0e486e90852033c05187910f0a05b4ac1882e81570f9431d84490dd20df439880ab117622e488c908310624724239947302da07240438429019e43fa0dac04103962c52021c8ab008601040da8b1d176e06f45dc87bd2a22294a0dec01511d2294a0dac631036a182c5dc41b5802a0da452940439156010c2f48bb6808722ac5cf896512d2134402086e900862ee431c937723c6489c1a788750e5e22e40e483e310aa20c42ba84ef01a6042c805404392ca25a426886e9002a294c31e81cb238a010c430886910d60f8c1f090c30ef620d43e890910a8e13bc3078451021604242bb857501a612e48058829104e1dc43c782c10f125094101825082db13441f28883025a13b20a3d1e31611010655e8aed00822b3208bc4d104560afca52835e81af0054539404f809e548a056c563252502862588a92809f045c925804f0142035c2b4929301ae15a408b80ac81af013c08b924b01ae2cac3af8b2681af492c08b804f01421d445b284a101ae2ce45b3852b035a15ec42c8857104622845f98aa481af2d94250924b022e013c05087510ce21d7c59a80d71046228455281e920362d9206bd24b022e013c0508b650a564eb2050c2cd0ebe2daa027c04f16ca028400a8a3b01ae2ca2050cb65096218d49258755022e19c459581ad2192197c050885919ba28f4411829d04a6450a027c6732496013c3b54117822e004c0ad8117aa46045c1778b28822f051c2b486d9022d051e37184e5236a45c208bc63f20be))))) (q (q (q (ReplayFast.packedGroup 6 0x1768dd831b1db1003e7bb820b001d015e781805f0a0e144c7cb805700ba018c5b2400f801e3caa031cfa1083a012c781813122b232ac030847f1db101867bb8e7b006a1a4c0748fa51342084c3c188511db249245fe85910ce6179202ecf0300c20c647c8819900b901867818057031a0c6407d80611f22066472840618aaa43e499a405f81960314706805da5b2394202bc50f1b6e01561629054809304d40798db7040a084c1058f431f4a3cac457858a805f108c215841d005e3e547d28f9708fe103c14c86930e3a130a007cf771b6e081410782131e863d640078fa480730bec728403782d63b3a017c41d08463e5c1e78f948043008407980f504fe09f427d402183220f7476c4009801200bc6ce84350072349c23f938a801f4b94016858c801336cc0048cf3001e349c6d580210aaa065c2188d988043003c693800900be33ca007c02f1b3a003c6d38145086e150a007c00919e6003c693802101da03c40758cd48043003c6938da300ae00840b58d0e804301240048cf3033a066c6cc8cb5084e1dfc6c2800919e6060464880cf004200da024c0350066053466a400f9b46109c2b9805d19aa00d4024805700aa210c007405d801233cc0c7805c80af00bc6ce800919e613cc27a91bb1b4100be2c28581005e01846d3842309d60f9c66a805700c2369c2758cd502fa00e4693406180c2368c21d806304ea349a031c0610072368a030c5850b0200bc21083e708ce324403081811a4d01862c28581005e10841f3846719220024679817500bf063c687405d82e2343a02bcda308ce061c6484039801233cc0c781951a1e521465a402f80720024679880b100e1f140178d2700ae105c0308423084210946d38da31b5e017c66a805d01ba065465a405f801233cc02385870b0a03b43b68195010650f465a405d8b0e160c0a08a87023d015e0178d270fee00e4024c00919e6011c02a8195032e32d46cc82831ade03440318203006f0a346ad402f900e00e401b8da709d600bc66a403790161f1401b88050f221fdc4038039001233cc02380550b0e16149948da31c26030407280d901be018c6b78cb5192201741078209014e02146ad8d851a8a09043b6806f01da335201bc5830846108421284191b4e368c6d78da1028a039c03a87b31ab632846a2402f801233cc02385870b0a05e40b28c911a1e021c078876c801300dc6ad800902720c646cc802f1b3a01240ff8207040636bc6b7806901ca036c69381991969012602f8cd5006a00bc6ce8009006e356c02480571b4e01542c3858303e21efc3e28065043e01ac6b7807b1b46109c98787831922032496c8cb480f710d407482da80d70024032821f0b0e160c01b8d5b03e21efc02f8cd5006a00bc6ce83191b32012402b8da700aa52346d1843513360edc69340658b0e160c01b8d5b03e21f04201802f1b3a002409c80571b4e16046a281cf04820194213842b1b4636bc03582271ade038c1248c9080cb161c2c180371ab607c43e084030b0235140e78009062a017c18787c710f61f1466a8035005e367409c804900aa1e0c06081b71b5e177c15295bf1add017e00480371ab6161c2c1858101e6415498682d91a8a0804971402f801200dc6ad802f19aa03cc0328201261a3512017c05709d6369a004c0571b4e002466a802f09d63672017cd85006e356c10285870b0607c43e084030012335403d8d451256015c6d387c710f6017c6d784390b46520c01783f280f7161c2c082e303a1002602b8da71b0a161c2c180371ab608140f887c710f6017c6d78c7d00ca367482a8439114e002411085a3287501962c38583006e356c0f887bf0092015c6d380550072108c3bb817d030e349c0658c9080bf160c2c08711042610ac2f04037864e366418e8d85064a015c6d380550b06160401b8daf0e22084c21585e110f621443f38345076a0ecc16c8d271ade415409b80e5042e335402882e31a8a085412f8c9109d6367421684351b42368c025873e806f0c9c6cc831d1b0a022c032811b023201ac6d1805f0a22136c6d080370192033c65a817f1921017e02b8da700ca04640358da3084e13cc02f821b064e366418e8d8506560c9463e85870b0a160c2c082c5062241544578cd51a8a0b8c0e887b5101e101c6d083b512b203946934065863a3614195832500ae369c63e8065062217c445790551a8a33541718b7516c90196195832518fa1afc07f8065006e368421985bc80cb0cac63e80651b46034c2c78d2680cb086c21e899b1a4e031413f8cb4806f015c6d3841d0096017c18e8d8500aa31f42c3858100ca36742c688a71a8a415401b8cd50f020b8c66d406580ae369c20e804b00aa16142c18039274a018c3f18813080e14a4275834511de335202fc21b063a36141958327064a31f402f820b041e1afc07f8d451ade06ec140807b00ca345c0f2859d04ee15f419b814b22a901ee2878daa80cb095c04684e280af04ec02b80651ab60c746c2805f04261404a178dae80cb015c63e82050402081c0328d851a8a36bc38585010a120c5421f81fa80cb08141038d85286236ba02bc11500f6161c2c180651ab607c43df87c10092015c66a80350b0a501c68780ef0ede021c6488d2719aa00d409d8055262600b4a078d9d2916368c06984210eed01ee03d81158a0e36aa03dc5870b06) (ReplayFast.packedGroup 6 0x4426b856301da06b488a885f0ada253442b8b1d1e2a052483882c902fa5154a5f838c81db0e5405e80150ac627049498a4d001e0dc49368b1681d713cc5b2835d0aca14e4056852b0022135c2b180eb157a2adc94986692bd2191c29586f9002a20c443290711252429455a808d0b2a3cd2075cb6506ba14ac04f8010815b00442798597009502a6817811680231594054856301de004405480eb002a158c0568c1f14e62e3c16684b1230646c4419860710fa1f62056c0ad0ed103ae2b1875f1726308c5708c35072a1be40768b490e4603aa008d24b002103be16c8020802302a42b18b930022008457040118152158c611801514ee0e5483784cf1862149c8c183e5002212c4419800f2106093423640a98ac603cc61a80ef01e602a407d924a80cb0194a5540fb857e00542b180fb0ac630d207dc75f14e6034606882cc8153159427980ef01e603ec00a85630a4e29cc61a809b171e14e41b8875f072a0b3425882a3015243147ab40fb8c9a21fc04d40ef81de03ce37c852b099e0b7a078c03f0c9a158c5a48aa1252621fa077c4f30ac62d1461a838f0ac615ac86640eb8db614ac26791830e6e004441a82bd01d503b636d852b072a0b242679183002220d4075c1c3115a47dc18440e98a562c92073c5630bd20aca072caab007e2db2060c6ed0c9a0302071cb190c5a2eda034ca6d00d229042558a4c813b18ac30f845b08b2545404e8d5f09c20c4206fc0df07420e7455540df807e03761d0839d16d9036e05e809a81af19cc3b540ab896206b405540d398f61de2068c535223a074a067c65b28d61032066c5831fa1032e46589c681930afc1d1835a818312042dd8b98807f00fc5b240ab8c2e44ea01fc03f05b202ac3c582d9233a17a40d680ad1e2d02ae01f80ad035a0cfc77c92070bd23e12045c6f7015500fe0d680c9007e00542b1833f0bd20b641bd80c10115032606482d9071e17a40659207067e1e2c7ba40cb8bd20b6419f80ca8193005406440cb81963bc2064c1ad007e03242b181928197467477f40c9867e0b6400b80a516be17a4060c64d0dda57aa052c36f02a60e745e6403f867e00fa010c02121f62d1459f80a516920cfc06080150c8e1d7c3348a31011a072c79285e9233a3cd2052c33f0dea0054518918f17ca4cba01fc3a10039008601080a506d2171c01f92f30192309c0538c348193171c14a92f32212309a01fc021014a0da42e387e9039618f447493590b96062c14e84a9007e4bcc61240a5869a0292010c34d004103160af8a4c818719ac30a40a5814a2b5a060cb4515422cfc5a188e9002a28c2055c5cf015502be2e385cf07d1029e1cf85d481270b1c5e78fe903fa024c05d4021814a035c00a833f06de0e7453581ad03160f0c53b87fd10ca46645379523052a0082052cb3f183e303c299801503ad023e2f4802f8dba1bd401784d115fe0af46108339061620bcab0408d83d6440c34c408b83ae005c53b40878a8202ba042c5c70ba60fa2041c623171d01a62588a5c800b1bd426890930bd22bfc36e8c21070a00141da806880f71da400740758742225a010c7010e4e0eac7f481fd25e6535c19680212a860e0ca2f406f8cfe1a1c19b4051868e0d24028406ba1d206dc8fe406993c209ba032c39b1359018e11d85ab051e0a5a00dc727003501861a08b1880bf1054116405d8bd2306a02cc3991432003a02bc0bd062624aa02ac36f047d01062268040809715942e840498e5a0bc2023c6cb03b900e636e89fa806f09ac40e40358e86346a017c7210fd5008635c832e801f003c010805f1e05008600780211d5200bc72880c303360124706402fa5b2003c6db8e0d019e03347ce81471eb1003e01c8b65005e45640078e5100423aa40cd8036805f3e8c24f80391f4200bc73d8ed909d610d45d7847f098a2a14073902d197e0632007c0391f4236dc0078417084e0bec7ce400f96ca00e4023915901b200e47d080211d5200bc73d943325b200a40418e0d1db2012c01a81ff001e050c0284035806a521ca22404b81b24c02023c039005e36dc17d84351db100e601c8afd1e0500e60a280391f3a0084754802f1cf6048401a804702d606047678e0d0336033c7d18e51288e1d2c3bf8f9700163ddc20d820f0f0e01543d584f317a500e621d804b1d9e00847548db7033600e2025d3290042521467e402f805e059476780211d52066c728811d005d01260b38ece805f3c0c0108ea902e2063c76740219f4600bc02b8f7700c23b3c024850702e64fe473d812b288e3e5c02594091f3a008402a808f1c1900867bb8205041e084c0078f431eb23e940108f9480ab016464b8f94809300bc02480551c1a033c0038f9c809301247068055830200ba024c0491f2e144c02e404980c23b3c043803300ae3ddc7d08133005e04dc9e58db70096107402487990f0e1e0c3c887a310a24fb4052824108be015473d8ed92802562479582d9258e0fd41b185e91f4a16447a185b30bc1015602a831a8093015c7bb8049001e3b6202bc3191f22015c7288061033e3b3a030c16b005d015e668802f80ae00bc26983191d9e3e4403092d90c4101860cf8e50805f01947bb8f0316ca018c8ac8fa1005e04c402b805f0636063496c84870b3e0efc0308f5880cb015c2aa856a80c7502c031817325b20632031d40b2991)) (q (ReplayFast.packedGroup 6 0x26e209cc009165504de0048aca826b002454b413380122ed2098c00917c504be0048c08825b00245b5412b80123132094c0091399049600489c882470024619412180122d1a08fc009185104760048aea822f002462a411580122d4a082c009173903fe0048bd081fb002460640fb80122dba079c009180d03c60048bde81df00245f340ed80122ee2075c00918f1039e0048a9a81cb002447c40df801223d206dc00916cd035e0048bc681a3002461b40cf801230ba066c00918d5032e0048398818b002458440c180122b4a055c00915bd02a60048a26814f002457d40a18012159a04fc00916f1023e0048b90811b002455d408380122c6a03fc00914e901b60048a6880d3002453f4065801228f2031c009151d0166004876a80970024ab3403fa2a250f4261803f04761ca42f9403fa2a250f4261856f04761a2400d403d872254da01cc6850d16132a011c00901ad00860048058803306b41708578802b005400c8e07048e380a00cc24d04963c7a00acf271eaa0924705401181fa4c4a004c5650032004400480150042293c526803f0ebe41bc50d40218022002400a856316ca00843528039013629cc47e956d03ae008c51d4039802a158c01f85e92bde2872010c019001200542b18a71059a01a45494019804200fc00480150ac62d945398a5f09560062010c021001200542b18a1d143e13442b280ab1435008633980210aca00f45b284d1015600e201ec011001200542b1836714e500e60088009002a158c1494021817a002400a85630aca0e5443f84110c5e2d94010892d10e229ca010c673001200542b18a45018a01fc520401196ca00440108009002a0e841e588030ef642448588a5e8043004400480150ac629ac5ab8a72802f0cf4a9440118012158c00a8a77150213442b28a532276430c42990b1153100262b28b65002e00442b18021072a43ec0048b2f01ce2fac1b8800f252600e2004c395009640b4047808d0bd200240f780f08013012c1ca902d011e1da48bc808d0ac61c940048b93020a2e2c32890af058a231c26690708013012c1ca902d011e1da48bc8563001200f46158663179100f62b1806d0cc22f0a004c04b072a40b40478769011a190c1b8822b0dba17a41ca864d017a1c9438582c509b61bc403281c30012093c3e58831010500263858643072a0dc4004822b0e461b742f48725053a19ac11d80630b560cdc18b8443007a0b2a046c563171e02345a2408f8c9a158c39286a525262e3c5a282cd0c8608ac1b882a3058a136c37881c3049e1f343ff81d280970e542b1804b0d4a023c0278b0e811f158c391822b06e2003c9498b8f183e0b342098bc48097158c392808f00961334162408f968a2c3c5a487a9163d012e2b1804b171e023661a806d1789012e2b185e9009607bc5c9404b8bd207bc2f4856318461f8435385c7095100e60f78bee8043158c010809b00724a8c570403996ae026a010c563007e2fac01c8563007e008402590fb1689012e2b1803f009645e461380a70ebe30d2025c2bf007e034201cc563007e0084816838f0312060c5a282bf01a2158c01f804b0fde420c5c7864300720f7486c8bc48073158c01f804b004200548bf94fb0bda070c1b18cf7007246742a1813b1b25012e567924b186900e611586eb06f61fbc3f687cd0fb6093c47883bf248d005e87d80170072012c04680df13c102360258039002e4444072404b802e444400b8b6500721344025808d154a2db405082d716d2169c5af404b8096212489d404b90ca20c404680bd09a2012c5b4864716da0b5c37b883916bd012e151804a811b02f4268872513c244ec1cd839f1006024c065408397120b2a01ccb65002e11242688547109e131c93880390e0a21b4352839b013652ac027406580061374048404b8962190c22487210cb6033c33d8229045622348509065212205245968389243100e605582cc8047158c4ee94a0802f008c00b8039072a012c3a3808f01c5012e1ca80bd16ca012c5db8b1913820dc405482cc80970e5405e8b6500962c744e08b1712962c2a025c9ab16c900e65b2809b13562a72011c01716ca22d404d85e9035a306c5564017a1f6188c01f8b1880232d941ae80110096008c01c8565007e13cc00a801714ce230c527401796ca0d7402580230072072c1bd801709e61d7c29c866905b2191c00a8591011a149c794818303960d4a00bc03905b2005c0084039807e00e404f8565007e01942b18ba529420e3c0418b1880cb00542b28a4e807300fc16c8011002a117c01c81d7153252841c780c114761bac54682bf019900e60089145109e131c1bd80db0ebe19a401c94a1071e0194027403988be45144248831109e131c07584f30ebe14e43348647007e0b643908015011a00e49528c59170e075415f82dd009e0e3c79440eb807e0b6400a835901820e6ca55889d16b5036e01f82d9002a036c384848118cd036e0088721228a212401f82d909ae31c487d8b6d057e4a84a99409f8aca2eda011cb6506ba0044025803f0045012e04f809b16ca0d74008809f01b603ac1ca89c1004713cc166804b0a4e008a075c4f30a722d9429384f301d6158c2b686b281d72d941ae8011013e15940d3852723c22eda056c3712ae5027e2b28b6506ba004429580ad01d6027c1ca84f30a722d9429586f906ba) (q (ReplayFast.packedGroup 6 0xac41578111036634f477c809300d617bc78d808507422da2026c04d0dc60eb41d7839b0e52001400c8049017a0dcc1b68093154a05a41d080dd16d218cc045404d80320dcc0268b6d0dc60134002807106e60db49b9806106e6056c1438b28809b00640268071000a01241b9836d01022d7c8f188b9106221941638541020e2cea040d0e90102171c2f38061154a18fc37b85e90c35013636c8071000a01241b9804d21d202042f3806120ae2a92026c08300920dcc5b2804d0a822cca041c63919dd01c600c8373010601c45b49273118a436c8d4856100c101c631980830db20dcc00c804906da417c45c88b3106221947f792170bd201c4051408386e600640248b6d059a1e5c2a0809080e71ca40888086800b0dfc1b980051472006451f959711663fbc03a400586e60dfc519801906e60dfc51f800514561b8c1438a2c800b0dcc1bf8a330ac20dcc1bf867311aa006451f88d100e60014854401986fe0dcc00c80b306e60dfc00c8a33035a28ec9c18561146100661b9801901060182038c2c7020d00661b6937300e20dcc5a7837f1472012400c816d168605cc040923916b105ce8fd806082db15841c9401982da2d0c2b0801900c105b60d685790e5e2152023c4dd00a6011a0b3c04f00c102ce0278a2a80e305b41b9808300c201243718167093e0db40b984ab2b2e22cc86185610166195c0408b23163e01c47fb829d0886181c2469081122e171c2e48d7482e715843198b3d125e2c820b3c16d0dc6059a0b6c37301060184319837f145a24bc2b0807282cf0dcc041806106da195c39384af045e54dc33883370886418414e8633117622cc43e90c30cf6197c7fb8b1e80930dcc1be8aa306e60df402481ad2706026a0a5c5510be1041e5e5810729ed04be41688c506ee1e94886900c8123024459b8373025d042e0488b37025e0dcc08595a917d5042e0ad8bbd035a024459b812f06e6142c2b0805a81230a24085856b0121007e319801e8217042c462950f0295024604890b680e302cc863907500e2070c1ee8d688297436c927812e8217302c8608a631805038685090db067502c6aee924a81231b1c1d4921e81070dcc027404980922a82030cb190106024458e80e100c2150402d90dd118a436c46382c701622c5c0858b1322820db44828ab31549042e0a5808301222c7407080610a82016c86e88c521b6475c51580b1162e042c874406181222c7403080831362052c6f988c482971b8c041410b8b8e179c5528091163a430494888c681c32c3c04180910b522c72058cb0b01061b8c04880b1163902463828b0b0216016c58c8b11035a059c04881e924f902460418b110216016c58c80e1161e14ac3938aa5041a24d458b8b130c8a05b419f8a9d0be2138426f814b012208ec00d416d8216016c58c8b110a56020c20086f90db21c5c451883720c5059e58c810b00b6020c334866d162e2a941068b0a82172c640858b0f16223194041410b8106042c58b8b110dc62c642f492bd1615042e3818b11035a19a43ba839b1632136439380830be22a740a7833f07861fec86d89b681c3135c8598849092e089416a86cd1aed02c632f863320c222ec459887d1fde225c84290c10736016c0708aa4805b050c0b980d102da2d241b9816715c2003c1c88a7702160a743358c35005a1a6425486451846172c058402d82ce2b84068816d16920dcc007839114ee30d448d88b910ca1b64085829d058e05cc2e380b11846570c61586f70e261c542928339077e00b4a1c830d030a05ec5cd402d81a205b45a48373001e05cc0b38ae1017a16b417f802d248d02c60b38ae101a205b45a48373001e0e4453b8c35123622ec88c86d902160a7432081730dc216641ee81c301620bf45c940b18cd60b1c32480b10d3a091425f8050821705d4615816715c20b1c61a817302da2d240b38ae1017a034436c891b0dee090c45c81c310ca05e419c91990e2a042c611417981a21b640b68b490486070c0b3824515c105d60b68b4904560344320816715c20b1c0b9837324ba22ec45c87cd10ca093c0e1824506720d2461a94f700162fbc20481c082e703440b68b4906e6059c5708c310c661da42a9800f11760e4443e8a77054605cc61592f30b8e55d45e4417381a205b45a4816715c230c41b98769001e0e4453b82a3053630d20b3c16714ee05cc1c580d106fa05920b9c0d1169230d419f80551831059e0b388b3204a05b493a8b4882db43e41c58a6318560e1c570817301a229dc1b6816d0fb6274a0b9c0d1184636ec61a416da1f20e1c570838b02da03441be8c3114ee0a8c61a829b14c630aa0b6ca7701a2191461a891b117221940b686450a2e49dcae194c502ba056461580530dee477c91a932482db29dc0688c35123622e4432833f06fa1b9416c81c306c60b9c35793250b8e19ac28b912122a2050c34b4167a0260342016c0d1030605ac007837306fe0df45a48a7729862b82012c02d004a046c19841658286003a051cb3b01f6028c5a48561163a46a445d8a7d154a1c1c33784951659028e07d86d92b5a4182039c3730c21000e39480730005012e0258a3306fe0452025c3730095002600480a2829f00240a7415f80122ec20abc00916c105560048f4e82a300240f0414d801228620a3c0090b4905160049294828700243b241418012) (ReplayFast.packedGroup 6 0x2dc0b4813480332d9400a8003005200140d6839d07e2133404c86e3249e22e445988bd117e20c4812877b0efa561c1e183c5060656ac0d6839d178a26cc16185790a6214b425680b2802b2d9401480030132005400c81ad0036026c02e8136803706b40529579067e1fc4abe8130803306b4095839d0e4e035c055812307560dbc299833f00fe0f0c08380eb02fa05e40c587ff01b6047c0f684d50b8e198cac74015835a0264095800300520e741a68727000a56ac38283ab2a4615ac01b8339004a005400c833f105a2f145718b8e80332afc2858ab0802b548c2b5812b0756035438280050e4e03cc01a805300360064065823b1df650cc66f94551b2a078c08c8c69021e005201bc0d52b5600140d6839d00aa0f0c55f87fb0a1607645588035003100a601480038132000a014c03f075200fc1cd802916ca06b404c803700d62d1201bc037011500fe04c803f02561c9ca88817b009e01843828fe7006a15aa01fc03f0052026400c804100861904acd4041a4da059a01fc02916ca06b40209511007d010604c812b1fce15ac06a870500522d940d68727009e018401a803f8032246c01bc8bd0ef60d5201ac0eb045e062c0208235008e405c0c885a102020b4c08d80f680532d9404c81ad005200d406b813124ee05245604035806e00d487c8bdb070e02aa01bc12324ee010c0a48133055a419201acbdb14c6010c08f808f0dee12842f48076805306b4096812100ba04e2013c0570299000ea9185552a46000c01387550472564a013d22d0007548c2b481930e4e492c3a8875516ca000c0cb92d90ac200344fb831b031a02740a580ca801b055c57482ef1949000e9258b652a461d542b4800303261c9c0d39455006a334496c80d92866453c2b0816d036600a4013809500fa04f4037801b07de03c40ae81e51ace053c0658037007e00340ab403f999a0ecc7ba4035aa46492c5b287550ea215a40c98727007e1a342c780bd029e027401a8ecd1f1a067c727403f834e055c5748005032900365b28ae9194a028c2854003a496548c5b28003032e00342a885b48007548c3aa80bb0efe158401f87050ad2064c0958727013a49dc06a8003017e453c014801b00de476c078815d0c26017c18e821900a20132001c12b02be46b42da92a709be000a05dc569012a0a2c05f80bb0b69013609f804c832f548c0cb87552495065ea918569032629ec0ab8ae9000a06b40cac5610a1632920c9c6b70a7101360a780cb009a06320c7c619044606020c2c1431a1906068a88184819b09049368020813b1c141d580eb013902c637e80cd24250266011924a807300e404c409d845e1ca40b681590302041c0c580db25b223dc04e86bb031d012633980b0807300e40244043808601220c8c263009101be03780488037006c024407b8ce601ea0c7c70f0091010602080488187030c024418b8c1a01220c4c9e30091061e3398a14830b27ac024418190e601220a8c67302a105fe2a6804882fb16e4024417b907a01220bccbfb009105d69b9804882e719cc800416d894e01220b4c8770091057e15a804882bb1a2c02441598cd60122095c6690091041e325804881e7192402440f18c8a0122075c2b10091038633985ee81bb1a7402440db8d36012200bc6eb002d00be297802e81ab08dc06a4093817a024a012c70b004903560139514819f00140b240b3841e1e0c10787d50fca0d9411582aa809301245b286e3000a1ccc45e877b016501ae37180050e6622f43bd81ad0aee14c42bc88bf0efa0f141e1820f00d503362fd9224809b4b64026405982a6182c1bb82bf0c0217fc1af86530a95012602480cf00b2036c0a9812b2452430c42980b3a1620b3202cd2770292012406780b101d60e844f340498ac2012407580f10cca04ac0af928e809301242b4805921bd0126059804901d502ce07880f30cca1bf41d09077118e125c05985eb059902ce07983f908023fa406640a386d62d92048c1ad0229022e002927e810f12c4255809e810b3edc73281a11d6d020e00282f481030014007404d98be34746dc4045800a493c45e877b008a020400c804d0ac2294c8108a608103011400c804d150101164598fef074242fc52c83a1117e1df445e877b11661eb47f788b910621b8c00281ad091601d486483c3078a14c4296874d01aa083c35682ab2b0e1f4c02292fe80e30014927401d870e003a00cc01d00322a042d48a6a803300740d6800500e2238c46f802d07420064930848b249e14c4296877b117e15e43be83c3078a083c7e14071800a038446281ad249e4e0c45990c31fee181c3a78a9880d7035407088550af2109c03587af0dc6493c8fd8323117212e4418882913761e14022d487008a069200ec01d16ca06b4038938314bd01c60028323003901ae42788bf0675007600e804d8d6e2d940d68289000a01ac0268b6480d747b4517404d8dc6299c161401d803a012602c924a803b00745188a730bd21b641618a6a803b52445398a6b035a001450e833f00aa28c400e83c9053a0d0c93b81f702ba05640188453148a142c52b401d800a1fec86d927e800b543c002401985e6565a002c0050032128c00e401996ca0dcc00c804d005a31945b6401d96ca0dcc002804d168a00741dd8a36800b0eb41d783b10736001400c8049017a0dcc1b681430016)))) (q (q (ReplayFast.packedGroup 5 0x19747fa88cd0efa231c24b83c507860aa415382a301ca037c034806d0dfa149c267902709f2519420d87870cea1f8c2058344801f002432e83a10e8e2084010801f0a823fd44638865092e002c1b8804b028a1bf481383f91fd2018c4a381348017007c00483a10e8e003c151802d06da0534410804b0016225c0d68025119a3c2c3be8283078e0b1c0398cb9067205c4185402d805a003c0048109022900b60078009074200141d3810902b5007e004801f005a0e840908005074e2d12016c0090b52002400f802d0012007c048402d8012003c32e874f119a1df41d082a3078a0db4002814d00960024017812c803f0e8400f804500fe054c4f3401f874219741518637088e00ec0e380c708c60dc411587f9111600cc6089345078a0f043ec8141011206a40d580d2801f011403240098002003c004800500f60e44022838724ba22fc3be88210546002c0128b6516f6074c19092fc801f045c00784ab01dd003e0048821022e06b4007801f01f60e7401b802d1e263c2c69e939304f20a1478d92f308ee488c0aa40379042002c151803d01cd00b6012874b0722044200fd50d0011003e004950d001d002600080370012007c06280fb001e0e7415f856103ea00b200fc037007200d400f8aed16aa01642b0802c803f00d42b081ad006e002401695a9003e2cb201cc633006e00245b281ad0962207a01bd511007200dc022403980922084a8880cd01cd003e0008039007e003c01a84b1008220840d68fd7030e3c5a020c52701f9003e01a8039096200044108041035a512c78985410012060c0074041800200e401a80fb00f2034201fc0010a72049c03d803f001100e60008116806b00e401a800101d900e601c80610512000401a8b9300e222cc86180392b2a018201cc001006a2edc01c8abd067e01545cf4039800200d401c8a530722033a01cc001006a2edc36c80050456461c459902510b62e4c2a0805b000200d40418b9e806b49b4030839f006a00e402d803f8a82028201ac03500c204bc04d8aad0dea358a01cc061006a1b8c05840358e8e49b40718035011a139c0304035807200d4047403982661bd4082854101d2016a01bc023019900d6a86806102a60d84abd809e8053021c0a84025a8aa02d200dc15901d606c40b44019888e011200ac133093a04c2001c5c721d2051a000c029073a000c00a8b65035a006400d812307e217a4012814907e21c9c1d595230ad613fc28780011e121dfc3464025824617a404c812b0e4e492c1d5952301aa15ac27f806700723b5200dc01916ca005401483f1099a054c04c81ad073a2b042a4884f0f5e131c0d180ad0756) (ReplayFast.packedGroup 4 0xcda004c001028615bc88d8b64800b000c0ac80f318ae00ac2658031020603d40bb8001000605940ba80268007000c002800907420962001c00b002a00740908009000602ac2738122801700240058075118a403c46387db119221f4411801d00061d1c0a7807b1042049c007856102de00d2007c4f307421974009800f022a0474092812901fe03241ab80170ac200d4014944b093a02e47fd89231fad0056004865d0e9e232c3bd801d0742441c4f381530259003e08e8aef0229002e001800b0012544400785c7002a173c00c92f3014d006627380ae801f0e840078015813604b4301810a801f485c463886511ce400c060400380160e440ef800f0046007c001400f8012002ca88801907220e8432e8ff51192231443e90a1025a04c4abd812304ce003c00a401f80120e846e380928007000c0b991fd01c1000e00580090742008c0018fb8803b54440054019801600241d09217118e219400786dd0dea03e2007c5c725e6000a005c00b2a1a0064007800b00120e840548135067e1b7c53188db0b9e018a00cc01906da43e400540198016008c00e80cc801f002c0228023019a0e1c040400b80121974005801900121d1c410802105b2002c00f83a10cba15047fa88c9118a23343e6887d201e1df40078025035a01a4094810c804b)) (q (ReplayFast.packedGroup 3 0x226c5dd800902c2155c00d81af017a0082004c0010286001c5dd800516ca15840048c1502761762004c001000a050c0038bbb1136000c004855d06520e940b1801b0041002639486bf0d8a13642df400780020014394814300062d9400482830302001c2b081850aba1afc36284d90022002e0068fde800f001c5b2400996ca1874003d17b290a3632002c009000215bc0a1800300160014042800718d20622002c001028615bc0058df700060284079800f0c3e004c68580430009004e001800718d20372007c001000603cc0a18df702fe030c00280071a15002e00081430ade37dc0019433012a056404b80a101e6) (q (ReplayFast.packedGroup 2 0x1c2b8854124da00040058009000a1ca40a18003004200340c7816c801b000c00d8cb88017000400380050e52050c00181610ab605b40104009800a060c000816524da053a003c001000a001c0b58009030615040b28113029d00260008007000a481c2b0814300162d92003c001000a1ca40a18003000e) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33063 : (runProg 6 (evenMask 217) (s33063,get4 s33063 0) p33063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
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
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h42 h47 h64 h78 h87 h91 h96 h103 h106 h110 h112 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u27 := (R u91 Z1341 91)
  have u46 := (R u110 Z2348 110)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33063 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3618,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z973 4),Z4708,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,Z5806,Z1782,Z1782⟩,⟨(R u53 Z2725 53),(R Z6792 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3803,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u87 Z1162 87),(R Z5177 u112 112),(R u87 Z1162 87),(R u87 Z1162 87)⟩,⟨Z1962,Z5958,Z1962,Z1962⟩,⟨Z2892,Z7161,Z2892,Z2892⟩⟩,⟨⟨(R u65 Z430 65),Z4188,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1332,Z5413,Z1332,Z1332⟩,⟨Z2219,Z6226,Z2219,Z2219⟩,⟨(R u121 Z3036 121),(R Z7450 u47 47),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u110 (R u78 Z693 78) 110),(R Z4548 u103 103),(R u110 (R u78 Z693 78) 110),(R u110 (R u78 Z693 78) 110)⟩,⟨Z1518,(R Z5677 u124 124),Z1518,Z1518⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6491 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3351,(R Z7724 u47 47),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1012 68),Z5082,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),Z5826,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2745 117),Z6912,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z238,Z3854,Z238,Z238⟩,⟨(R u32 Z1196 32),Z5332,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2032,Z6022,Z2032,Z2032⟩,⟨Z2911,(R Z7201 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u4 Z548 4),Z4310,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1378 91),(R (R Z5535 u103 103) u112 112),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,Z6298,Z2240,Z2240⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4623 u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5693,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨Z2601,Z6541,Z2601,Z2601⟩,⟨Z3415,(R Z7762 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1076,(R Z5127 u103 103),Z1076,Z1076⟩,⟨Z1865,(R Z5842 u112 112),Z1865,Z1865⟩,⟨(R u53 Z2762 53),(R Z6945 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z334,Z3880,Z334,Z334⟩,⟨(R u57 Z1244 57),(R (R Z5366 u103 103) u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2072,Z6082,Z2072,Z2072⟩,⟨(R u121 Z2934 121),Z7302,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4419,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 Z1412 32),Z5561,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R (R Z2293 u112 112) u124 124),Z6354,(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,⟨(R u110 Z3200 110),(R Z7587 u64 64),(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨Z859,(R Z4656 u112 112),Z859,Z859⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5725 u103 103) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2661,(R Z6592 u47 47),Z2661,Z2661⟩,⟨Z3500,Z7810,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3775,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1115,(R Z5147 u103 103),Z1115,Z1115⟩,⟨Z1925,Z5858,Z1925,Z1925⟩,⟨(R u53 Z2817 53),(R Z7030 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z372 68),Z4158,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1300,Z5396,Z1300,Z1300⟩,⟨(R u121 Z2128 121),Z6150,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2951 57),(R (R Z7396 u47 47) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4504 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1473,(R Z5578 u124 124),Z1473,Z1473⟩,⟨(R u110 (R u78 Z2383 78) 110),Z6418,(R u110 (R u78 Z2383 78) 110),(R u110 (R u78 Z2383 78) 110)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7672 u64 64),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨Z908,(R Z4682 u124 124),Z908,Z908⟩,⟨(R u42 Z1720 42),(R Z5749 u103 103),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2690,Z6654,Z2690,Z2690⟩,⟨Z3581,(R Z7848 u64 64),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3635,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z982 4),Z4717,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R Z5814 u124 124),Z1799,Z1799⟩,⟨(R u53 Z2729 53),(R Z6828 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z182 1),Z3823,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u87 Z1166 87),Z5181,(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R u110 Z1968 110),Z5974,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z2899,Z7178,Z2899,Z2899⟩⟩,⟨⟨(R u42 Z450 42),Z4284,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1336,Z5417,Z1336,Z1336⟩,⟨Z2224,Z6242,Z2224,Z2224⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7456,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z697 78) 110),Z4592,(R u110 (R u78 Z697 78) 110),(R u110 (R u78 Z697 78) 110)⟩,⟨Z1533,Z5681,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6498,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3357,Z7733,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1023,Z5087,Z1023,Z1023⟩,⟨(R u4 Z1837 4),Z5830,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),Z6922,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z253 u14 14),Z3861,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u32 Z1202 32),Z5338,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2036,Z6038,Z2036,Z2036⟩,⟨(R u57 Z2919 57),(R Z7256 u64 64),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4390,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1386 91),(R (R Z5539 u103 103) u124 124),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u42 Z2245 42),Z6310,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7526,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4632,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u87 Z1594 87),Z5698,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2608,Z6550,Z2608,Z2608⟩,⟨Z3424,(R Z7775 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3737,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1088,Z5132,Z1088,Z1088⟩,⟨(R u53 Z1879 53),(R Z5846 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2782 117),(R Z6981 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3884,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R (R Z5370 u103 103) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2081 u103 103) u112 112),(R Z6100 u64 64),(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨(R u121 Z2939 121),(R Z7342 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z599,Z4480,Z599,Z599⟩,⟨(R u91 Z1423 91),Z5565,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6366,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7622 u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z879,(R Z4665 u112 112),Z879,Z879⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5731 u103 103),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2667,Z6602,Z2667,Z2667⟩,⟨Z3527,(R Z7822 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3782,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1121,Z5163,Z1121,Z1121⟩,⟨Z1943,Z5862,Z1943,Z1943⟩,⟨(R u117 Z2834 117),Z7038,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4170,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1311,(R (R Z5400 u112 112) u124 124),Z1311,Z1311⟩,⟨(R u42 Z2145 42),Z6170,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2955 57),(R Z7422 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4511,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1498,Z5583,Z1498,Z1498⟩,⟨Z2439,(R Z6446 u64 64),Z2439,Z2439⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7679 u47 47),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z915,Z4688,Z915,Z915⟩,⟨Z1741,(R Z5789 u112 112),Z1741,Z1741⟩,⟨Z2698,(R Z6678 u47 47),Z2698,Z2698⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3649,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z989 4),(R Z4726 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,(R Z5818 u112 112),Z1815,Z1815⟩,⟨(R u53 Z2736 53),Z6876,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3829,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1176 87),Z5186,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1981,Z5989,Z1981,Z1981⟩,⟨Z2903,(R Z7185 u47 47),Z2903,Z2903⟩⟩,⟨⟨(R u78 Z478 78),Z4298,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1340,(R Z5525 u112 112),Z1340,Z1340⟩,⟨Z2230,Z6254,Z2230,Z2230⟩,⟨Z3072,(R Z7476 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u15 Z707 15),Z4604,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u78 Z1543 78),Z5685,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2560,Z6514,Z2560,Z2560⟩,⟨Z3375,(R Z7740 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1056 117),Z5107,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1853 68),Z5834,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),(R Z6929 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3868,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1212 87),Z5355,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2044,Z6054,Z2044,Z2044⟩,⟨(R u57 Z2926 57),(R Z7277 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4402,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1390 91),(R Z5552 u112 112),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u42 Z2255 42),Z6326,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R Z3180 u64 64),(R Z7556 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u32 Z778 32),(R Z4638 u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u32 Z1609 32),Z5703,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2622,Z6562,Z2622,Z2622⟩,⟨Z3477,(R Z7786 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3756,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1099,Z5136,Z1099,Z1099⟩,⟨(R u53 Z1891 53),(R (R Z5850 u112 112) u124 124),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2786 117),(R Z7000 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4133,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5387 u124 124),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z6122,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2943 121),Z7363,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z614 15),(R Z4487 u112 112),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1452,(R (R Z5569 u112 112) u124 124),Z1452,Z1452⟩,⟨(R u110 Z2322 110),(R Z6390 u47 47),(R u110 Z2322 110),(R u110 Z2322 110)⟩,⟨Z3243,Z7641,Z3243,Z3243⟩⟩,⟨⟨Z888,(R Z4669 u112 112),Z888,Z888⟩,⟨(R u65 Z1692 65),(R (R Z5736 u103 103) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2672,Z6622,Z2672,Z2672⟩,⟨Z3534,(R (R Z7831 u47 47) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3787,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1126,Z5168,Z1126,Z1126⟩,⟨(R Z1948 u46 46),(R Z5867 u124 124),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7081 u64 64),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4178 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1322,Z5404,Z1322,Z1322⟩,⟨(R (R u42 Z2161 42) u46 46),Z6186,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u121 Z2981 121),Z7434,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u110 (R u78 Z685 78) 110),(R (R Z4528 u103 103) u112 112),(R u110 (R u78 Z685 78) 110),(R u110 (R u78 Z685 78) 110)⟩,⟨(R u32 Z1502 32),(R Z5654 u103 103),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6454,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3321,Z7688,Z3321,Z3321⟩⟩,⟨⟨(R Z941 u27 27),Z4692,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1761,(R Z5796 u112 112),Z1761,Z1761⟩,⟨(R Z2714 u124 124),(R Z6702 u47 47),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),Z5074,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),(R Z5822 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),Z6902,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3835,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1180 87),(R Z5191 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2000,Z6002,Z2000,Z2000⟩,⟨Z2907,Z7193,Z2907,Z2907⟩⟩,⟨⟨(R u91 Z529 91),(R Z4304 u124 124),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1373 91),(R Z5529 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2236,Z6270,Z2236,Z2236⟩,⟨(R Z3077 u64 64),(R (R Z7487 u47 47) u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u15 Z713 15),Z4616,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R Z1548 u96 96),(R Z5689 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2582,Z6533,Z2582,Z2582⟩,⟨Z3382,Z7754,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3719,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5111,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u68 Z1860 68),(R Z5838 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z6937,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u15 Z290 15),Z3876,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1224,(R Z5360 u124 124),Z1224,Z1224⟩,⟨Z2053,Z6066,Z2053,Z2053⟩,⟨(R u121 Z2930 121),(R Z7292 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4414,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1394,Z5557,Z1394,Z1394⟩,⟨(R (R (R Z2289 u106 106) u112 112) u124 124),Z6342,(R (R (R Z2289 u106 106) u112 112) u124 124),(R (R (R Z2289 u106 106) u112 112) u124 124)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7567,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z833,Z4643,Z833,Z833⟩,⟨(R u32 Z1617 32),Z5707,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2639,Z6570,Z2639,Z2639⟩,⟨Z3491,(R Z7796 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3761,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1104,(R (R Z5141 u103 103) u112 112),Z1104,Z1104⟩,⟨(R u117 Z1914 117),(R Z5854 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,(R Z7015 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z365 68),Z4144,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1288,Z5392,Z1288,Z1288⟩,⟨(R u121 Z2121 121),Z6134,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7376 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4494,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1469,Z5573,Z1469,Z1469⟩,⟨Z2334,Z6406,Z2334,Z2334⟩,⟨Z3259,(R Z7651 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z895,Z4674,Z895,Z895⟩,⟨(R u65 Z1703 65),(R (R Z5744 u103 103) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2678,(R Z6642 u47 47),Z2678,Z2678⟩,⟨Z3564,(R Z7840 u47 47),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3797,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u87 Z1157 87),(R Z5172 u112 112),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨(R u110 Z1952 110),Z5871,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R Z2881 u64 64),(R Z7134 u47 47),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4183,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5409 u124 124),Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z6206,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3002 57),(R Z7443 u64 64),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z689 78),(R Z4538 u103 103),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1509,(R Z5661 u103 103),Z1509,Z1509⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6474,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3331,Z7699,Z3331,Z3331⟩⟩,⟨⟨(R u87 Z956 87),(R Z4700 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1765,(R Z5800 u112 112),Z1765,Z1765⟩,⟨(R Z2718 u124 124),(R Z6710 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z976 4),(R Z4710 u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R Z5808 u124 124),Z1787,Z1787⟩,⟨(R u53 Z2726 53),Z6797,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z175,Z3806,Z175,Z175⟩,⟨(R u87 Z1163 87),Z5178,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1963,Z5962,Z1963,Z1963⟩,⟨Z2893,Z7165,Z2893,Z2893⟩⟩,⟨⟨(R u65 Z431 65),Z4258,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1333,Z5414,Z1333,Z1333⟩,⟨Z2220,(R Z6230 u64 64),Z2220,Z2220⟩,⟨(R u121 Z3037 121),(R Z7452 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u110 (R u78 Z694 78) 110),(R Z4549 u103 103),(R u110 (R u78 Z694 78) 110),(R u110 (R u78 Z694 78) 110)⟩,⟨(R Z1525 u14 14),Z5678,(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6492 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3352,Z7725,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1013 68),Z5083,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z5827,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2747 117),(R Z6914 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3858,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u32 Z1197 32),(R Z5333 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2033,(R Z6026 u64 64),Z2033,Z2033⟩,⟨(R u57 Z2914 57),Z7233,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4311,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1379 91),(R Z5536 u103 103),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,Z6302,Z2241,Z2241⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7512,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4624 u112 112),(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R u15 Z1569 15),Z5694,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2602,Z6545,Z2602,Z2602⟩,⟨Z3417,(R (R Z7767 u47 47) u64 64),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z88,Z3732,Z88,Z88⟩,⟨Z1081,Z5129,Z1081,Z1081⟩,⟨Z1871,(R Z5843 u112 112),Z1871,Z1871⟩,⟨(R u53 Z2763 53),(R Z6958 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3881,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),(R Z5367 u103 103),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R Z2077 u103 103) u112 112),(R Z6090 u47 47),(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨(R u121 Z2936 121),(R Z7304 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4420,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1413 32),Z5562,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),Z6358,(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨(R u110 Z3203 110),(R Z7596 u64 64),(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨Z864,(R Z4660 u112 112),Z864,Z864⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5727 u103 103),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2662,Z6594,Z2662,Z2662⟩,⟨Z3501,(R Z7811 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3776,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1116,(R Z5158 u112 112),Z1116,Z1116⟩,⟨Z1928,Z5859,Z1928,Z1928⟩,⟨(R u53 Z2818 53),(R Z7034 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z373 68),Z4159,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1302,(R Z5397 u112 112),Z1302,Z1302⟩,⟨(R Z2131 u106 106),(R Z6158 u47 47),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7397 u64 64),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R Z651 u79 79),Z4506,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1495,Z5579,Z1495,Z1495⟩,⟨(R u110 (R u78 Z2384 78) 110),Z6422,(R u110 (R u78 Z2384 78) 110),(R u110 (R u78 Z2384 78) 110)⟩,⟨(R (R Z3312 u96 96) u124 124),Z7673,(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨Z911,(R Z4683 u124 124),Z911,Z911⟩,⟨(R u42 Z1726 42),(R (R Z5750 u103 103) u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2691,(R Z6662 u47 47),Z2691,Z2691⟩,⟨Z3585,(R (R Z7852 u47 47) u64 64),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3639,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z984 4),Z4719,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R Z5815 u124 124),Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z6839,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3826,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u87 Z1167 87),Z5182,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u110 Z1970 110),Z5978,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2900,Z7179,Z2900,Z2900⟩⟩,⟨⟨(R u42 Z456 42),Z4290,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1337,(R Z5521 u103 103),Z1337,Z1337⟩,⟨Z2225,Z6246,Z2225,Z2225⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7460 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u110 (R u78 Z698 78) 110),(R Z4596 u112 112),(R u110 (R u78 Z698 78) 110),(R u110 (R u78 Z698 78) 110)⟩,⟨(R u78 Z1534 78),Z5682,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6502,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3359,Z7735,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u53 Z1032 53),Z5103,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),Z5831,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),Z6923,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3862,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1205 u23 23),Z5339,(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2038,Z6042,Z2038,Z2038⟩,⟨(R u57 Z2920 57),Z7259,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4394 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1387 91),(R Z5540 u103 103),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2248,Z6314,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7530 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4634,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u91 (R u87 Z1597 87) 91),(R Z5699 u124 124),(R u91 (R u87 Z1597 87) 91),(R u91 (R u87 Z1597 87) 91)⟩,⟨Z2609,(R Z6557 u47 47),Z2609,Z2609⟩,⟨Z3427,Z7777,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3738,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1090,Z5133,Z1090,Z1090⟩,⟨(R u53 Z1881 53),(R (R Z5847 u112 112) u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2783 117),(R Z6991 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3885,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R Z5371 u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2082 u112 112),Z6106,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u121 Z2940 121),Z7353,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u15 Z611 15),Z4482,(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5566 u112 112),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6370,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3233 u64 64),(R Z7624 u47 47),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z882,(R Z4666 u112 112),Z882,Z882⟩,⟨Z1659,(R (R Z5732 u103 103) u112 112),Z1659,Z1659⟩,⟨Z2668,Z6606,Z2668,Z2668⟩,⟨Z3530,(R Z7824 u47 47),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3783,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1123,(R Z5165 u112 112),Z1123,Z1123⟩,⟨(R Z1945 u46 46),Z5864,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7042,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z387,Z4172,Z387,Z387⟩,⟨Z1313,(R Z5401 u112 112),Z1313,Z1313⟩,⟨(R u42 Z2151 42),Z6174,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7429,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u110 (R u78 Z682 78) 110),Z4512,(R u110 (R u78 Z682 78) 110),(R u110 (R u78 Z682 78) 110)⟩,⟨Z1499,(R Z5584 u124 124),Z1499,Z1499⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z6448 u64 64),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7681 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z916,Z4689,Z916,Z916⟩,⟨Z1744,(R Z5793 u124 124),Z1744,Z1744⟩,⟨Z2699,Z6682,Z2699,Z2699⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R Z4728 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1816 u103 103),(R Z5819 u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2737 117),(R (R Z6882 u47 47) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1177 87),(R Z5187 u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1984,Z5990,Z1984,Z1984⟩,⟨Z2904,(R Z7187 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R Z490 u106 106),(R Z4301 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1368 91),Z5526,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2233,Z6258,Z2233,Z2233⟩,⟨(R Z3073 u64 64),(R Z7478 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u15 Z708 15),(R Z4610 u124 124),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1544,Z5686,Z1544,Z1544⟩,⟨Z2573,Z6526,Z2573,Z2573⟩,⟨Z3376,(R Z7745 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3712,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5108 u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1854 68),(R Z5835 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),(R Z6931 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u78 Z274 78),Z3873,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1215 87),(R Z5356 u112 112),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2046,Z6058,Z2046,Z2046⟩,⟨(R u57 Z2927 57),(R Z7282 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4404,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1391 91),Z5553,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u42 Z2256 42),Z6330,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7559,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R Z4639 u124 124),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u32 Z1611 32),Z5704,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2623,(R Z6565 u64 64),Z2623,Z2623⟩,⟨Z3481,Z7789,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3758,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1100,Z5137,Z1100,Z1100⟩,⟨(R u117 Z1903 117),(R (R Z5851 u112 112) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2787 117),Z7003,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4134,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5388,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6126,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2944 121),Z7364,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4488 u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1453,(R Z5570 u112 112),Z1453,Z1453⟩,⟨(R u110 Z2323 110),Z6394,(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3245,(R Z7642 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z889,(R Z4670 u112 112),Z889,Z889⟩,⟨(R u65 Z1694 65),(R (R Z5737 u103 103) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R Z6626 u64 64),Z2674,Z2674⟩,⟨Z3547,(R Z7834 u47 47),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3789,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1127,(R Z5169 u124 124),Z1127,Z1127⟩,⟨(R Z1949 u46 46),Z5868,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2859,Z7087,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z415 65),(R Z4180 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1325,(R Z5405 u124 124),Z1325,Z1325⟩,⟨Z2189,Z6193,Z2189,Z2189⟩,⟨Z2999,Z7438,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z686 78),(R Z4530 u103 103),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1504 32),(R (R Z5656 u103 103) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2472,Z6458,Z2472,Z2472⟩,⟨Z3323,Z7691,Z3323,Z3323⟩⟩,⟨⟨(R (R Z942 u23 23) u27 27),Z4694,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R Z1762 u106 106),(R Z5797 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2715,(R (R Z6705 u47 47) u64 64),Z2715,Z2715⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),Z5076,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),Z5823,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6907,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3837,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1181 87),Z5192,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z2001 u47 47),Z6006,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2908,Z7196,Z2908,Z2908⟩⟩,⟨⟨(R u91 Z535 91),Z4306,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1374 91),Z5530,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2237,Z6274,Z2237,Z2237⟩,⟨(R Z3078 u64 64),(R Z7488 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z716 15),Z4618,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1553,(R (R Z5690 u112 112) u124 124),Z1553,Z1553⟩,⟨Z2585,Z6534,Z2585,Z2585⟩,⟨Z3385,(R Z7756 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3721,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5112 u124 124),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u68 Z1862 68),(R Z5839 u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2759 53),Z6940,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z304 u23 23),Z3877,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R Z1234 u96 96),Z5361,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2055,Z6070,Z2055,Z2055⟩,⟨(R u121 Z2931 121),Z7297,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4416,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1405 32),Z5558,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6346 u64 64),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u110 Z3196 110),Z7576,(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u65 Z840 65),Z4646,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1618 32),(R (R Z5718 u103 103) u112 112),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2648,Z6577,Z2648,Z2648⟩,⟨Z3493,(R Z7802 u64 64),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3762,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1108,(R Z5142 u103 103),Z1108,Z1108⟩,⟨(R u117 Z1917 117),Z5855,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R Z7021 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4146 u103 103),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1290,Z5393,Z1290,Z1290⟩,⟨(R u121 Z2123 121),Z6138,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2948 57),(R Z7387 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4498,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1470,(R Z5574 u124 124),Z1470,Z1470⟩,⟨Z2336,Z6409,Z2336,Z2336⟩,⟨Z3261,Z7655,Z3261,Z3261⟩⟩,⟨⟨Z897,Z4676,Z897,Z897⟩,⟨Z1706,(R Z5746 u103 103),Z1706,Z1706⟩,⟨Z2681,Z6646,Z2681,Z2681⟩,⟨Z3566,(R (R Z7841 u47 47) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3799,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u87 Z1158 87),(R Z5174 u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u110 Z1955 110),(R Z5872 u124 124),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z2883 u64 64),(R Z7136 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4185,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1329,Z5410,Z1329,Z1329⟩,⟨Z2213,Z6210,Z2213,Z2213⟩,⟨(R u57 Z3010 57),Z7444,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z690 78),(R Z4540 u103 103),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1511 32),(R Z5662 u103 103),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6486,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3337,(R Z7704 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u91 Z958 91),Z4702,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1771,(R Z5801 u112 112),Z1771,Z1771⟩,⟨(R u53 Z2721 53),(R Z6712 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z978 4),(R Z4712 u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,Z5809,Z1788,Z1788⟩,⟨(R u53 Z2727 53),(R Z6805 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3808,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u87 Z1164 87),Z5179,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u110 Z1964 110),Z5966,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨Z2894,(R (R Z7171 u47 47) u64 64),Z2894,Z2894⟩⟩,⟨⟨Z436,Z4266,Z436,Z436⟩,⟨Z1334,(R Z5415 u124 124),Z1334,Z1334⟩,⟨Z2221,Z6234,Z2221,Z2221⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7454,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4551 u103 103),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1531,Z5679,Z1531,Z1531⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6493,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3353,(R Z7726 u64 64),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1015 68),(R Z5085 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z5828,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2748 117),(R Z6916 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3859,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1198,Z5335,Z1198,Z1198⟩,⟨Z2034,Z6030,Z2034,Z2034⟩,⟨(R u57 Z2917 57),(R Z7237 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4374,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1381 91),(R Z5537 u103 103),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z6306,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7521 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4626,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R u91 (R u87 Z1590 87) 91),(R Z5695 u124 124),(R u91 (R u87 Z1590 87) 91),(R u91 (R u87 Z1590 87) 91)⟩,⟨Z2606,Z6546,Z2606,Z2606⟩,⟨Z3418,(R Z7768 u64 64),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3733,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1084,Z5130,Z1084,Z1084⟩,⟨(R u53 Z1874 53),(R (R Z5844 u112 112) u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2780 117),(R Z6968 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z339 4),Z3882,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),(R Z5368 u103 103),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2078 u103 103) u112 112),Z6094,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨(R u121 Z2937 121),(R Z7306 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4472 u103 103),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1418 u27 27),(R Z5563 u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2295,Z6361,Z2295,Z2295⟩,⟨Z3206,(R Z7604 u64 64),Z3206,Z3206⟩⟩,⟨⟨Z869,(R (R Z4662 u112 112) u124 124),Z869,Z869⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R Z5729 u103 103) u124 124),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2665,(R Z6598 u64 64),Z2665,Z2665⟩,⟨Z3505,(R (R Z7816 u47 47) u64 64),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3778,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1117,Z5159,Z1117,Z1117⟩,⟨Z1936,(R Z5860 u124 124),Z1936,Z1936⟩,⟨(R u53 Z2820 53),(R (R Z7035 u47 47) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4166,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1305,(R Z5398 u112 112),Z1305,Z1305⟩,⟨(R u42 Z2138 42),Z6162,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2953 57),Z7406,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z679 78),Z4509,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1496,(R Z5581 u124 124),Z1496,Z1496⟩,⟨(R u110 (R u78 Z2394 78) 110),Z6426,(R u110 (R u78 Z2394 78) 110),(R u110 (R u78 Z2394 78) 110)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7675 u47 47),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z913,(R Z4684 u124 124),Z913,Z913⟩,⟨(R u42 Z1729 42),(R (R Z5751 u103 103) u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2692,Z6666,Z2692,Z2692⟩,Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3641,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z986 4),(R Z4722 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1813 u103 103),Z5816,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2732 53),(R Z6847 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z187 1),Z3827,(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R u87 Z1172 87),(R Z5184 u124 124),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1973,Z5982,Z1973,Z1973⟩,⟨Z2901,Z7182,Z2901,Z2901⟩⟩,⟨⟨(R Z461 u14 14),Z4294,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1338,Z5523,Z1338,Z1338⟩,⟨Z2226,Z6250,Z2226,Z2226⟩,⟨Z3060,(R Z7467 u64 64),Z3060,Z3060⟩⟩,⟨⟨(R u78 Z699 78),Z4600,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1535,Z5683,Z1535,Z1535⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6506,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3372,Z7736,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1041 53),(R Z5104 u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1848 68),(R Z5832 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),Z6926,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u78 Z262 78),Z3863,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1209 87),(R Z5352 u103 103),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2039,Z6046,Z2039,Z2039⟩,⟨(R u57 Z2921 57),Z7260,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4396 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1388 91),(R Z5541 u103 103),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u42 Z2253 42),Z6318,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3158,(R Z7538 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4636,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u32 Z1607 32),Z5701,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2611,(R Z6558 u47 47),Z2611,Z2611⟩,⟨Z3460,(R Z7781 u64 64),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3739,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1093,Z5134,Z1093,Z1093⟩,⟨(R u53 Z1883 53),(R Z5848 u112 112),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u117 Z2784 117),Z6992,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3886,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z5372 u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2083,Z6110,Z2083,Z2083⟩,⟨(R u121 Z2941 121),Z7357,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4484,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1447,(R Z5567 u112 112),Z1447,Z1447⟩,⟨(R Z2320 u46 46),Z6378,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7626 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z885,(R Z4667 u112 112),Z885,Z885⟩,⟨(R u1 Z1663 1),(R (R Z5734 u103 103) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2670,Z6610,Z2670,Z2670⟩,⟨Z3531,(R Z7826 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3784,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1124,Z5166,Z1124,Z1124⟩,⟨(R Z1946 u46 46),Z5865,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2843 117),(R Z7067 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4174,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1316,(R Z5402 u112 112),Z1316,Z1316⟩,⟨(R (R u42 Z2157 42) u46 46),Z6178,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u121 Z2977 121),(R Z7431 u47 47),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4520 u103 103),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1500,(R Z5585 u124 124),Z1500,Z1500⟩,⟨(R (R Z2450 u79 79) u112 112),Z6450,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3317,(R (R Z7686 u47 47) u64 64),Z3317,Z3317⟩⟩,⟨⟨Z917,Z4690,Z917,Z917⟩,⟨Z1750,Z5794,Z1750,Z1750⟩,⟨Z2704,(R Z6685 u64 64),Z2704,Z2704⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3671,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),Z4730,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1817 u103 103),(R (R Z5820 u112 112) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2738 117),(R Z6900 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3831,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u87 Z1178 87),Z5189,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R Z1998 u47 47),Z5994,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2905,Z7191,Z2905,Z2905⟩⟩,⟨⟨Z493,(R Z4302 u124 124),Z493,Z493⟩,⟨(R u91 Z1370 91),Z5527,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2234,Z6262,Z2234,Z2234⟩,⟨(R Z3074 u64 64),(R Z7480 u47 47),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4612 u124 124),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u78 Z1545 78),(R Z5687 u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2576,(R Z6529 u64 64),Z2576,Z2576⟩,⟨Z3378,(R Z7747 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1059 117),Z5109,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1857 68),(R Z5836 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2756 53),Z6933,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z277,Z3874,Z277,Z277⟩,⟨(R u87 Z1218 87),Z5357,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2050,Z6061,Z2050,Z2050⟩,⟨(R u57 Z2928 57),(R Z7284 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4406,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1392 91),Z5555,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u42 Z2258 42),(R Z6338 u47 47),(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7560 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z811,(R Z4640 u124 124),Z811,Z811⟩,⟨(R u32 Z1612 32),(R Z5705 u124 124),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2634,(R Z6566 u64 64),Z2634,Z2634⟩,⟨Z3488,(R Z7790 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3759,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1101,(R Z5139 u103 103),Z1101,Z1101⟩,⟨(R u117 Z1905 117),(R Z5852 u112 112),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2788 117),Z7004,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4135,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1279 121),(R Z5390 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6129,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2945 121),Z7365,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z618,Z4490,Z618,Z618⟩,⟨Z1459,(R Z5571 u112 112),Z1459,Z1459⟩,⟨(R u110 Z2325 110),(R Z6398 u64 64),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3247,Z7643,Z3247,Z3247⟩⟩,⟨⟨Z890,(R Z4671 u112 112),Z890,Z890⟩,⟨(R u65 Z1698 65),(R (R Z5740 u103 103) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2675,Z6630,Z2675,Z2675⟩,⟨Z3550,Z7835,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3791,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,Z5170,Z1128,Z1128⟩,⟨(R Z1950 u46 46),(R Z5869 u124 124),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2878,(R Z7117 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z418 65),Z4181,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1326,Z5407,Z1326,Z1326⟩,⟨Z2198,Z6194,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7439,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u110 (R u78 Z687 78) 110),(R Z4534 u103 103),(R u110 (R u78 Z687 78) 110),(R u110 (R u78 Z687 78) 110)⟩,⟨Z1505,(R Z5657 u103 103),Z1505,Z1505⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6462,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3325,Z7692,Z3325,Z3325⟩⟩,⟨⟨(R u91 (R u87 Z948 87) 91),Z4696,(R u91 (R u87 Z948 87) 91),(R u91 (R u87 Z948 87) 91)⟩,⟨(R Z1763 u106 106),(R Z5798 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2716 u124 124),(R (R Z6706 u47 47) u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3603⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),Z5080,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z5824,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6908,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z225,Z3840,Z225,Z225⟩,⟨Z1182,Z5328,Z1182,Z1182⟩,⟨(R Z2003 u47 47),Z6010,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2909,Z7197,Z2909,Z2909⟩⟩,⟨⟨(R Z541 u79 79),Z4308,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1375 91),Z5531,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2238,(R Z6284 u47 47),Z2238,Z2238⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7500 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4621 u112 112),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R u32 (R u15 Z1556 15) 32),(R Z5691 u112 112),(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨Z2599,Z6537,Z2599,Z2599⟩,⟨Z3412,(R Z7758 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3722,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),Z5113,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1863 68),(R (R Z5840 u112 112) u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),Z6941,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u87 Z310 87),Z3878,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨Z1235,Z5362,Z1235,Z1235⟩,⟨Z2056,Z6074,Z2056,Z2056⟩,⟨(R u121 Z2932 121),Z7298,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4417,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1406 32),(R Z5559 u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R (R Z2291 u106 106) u112 112) u124 124),(R Z6348 u64 64),(R (R (R Z2291 u106 106) u112 112) u124 124),(R (R (R Z2291 u106 106) u112 112) u124 124)⟩,⟨Z3197,(R Z7577 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u65 Z843 65),Z4648,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1620 32),(R (R Z5722 u103 103) u124 124),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2649,Z6578,Z2649,Z2649⟩,⟨Z3495,Z7806,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1113,(R Z5144 u103 103),Z1113,Z1113⟩,⟨(R Z1919 u103 103),Z5856,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2808 53),(R Z7026 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4148 u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1296,(R Z5394 u124 124),Z1296,Z1296⟩,⟨(R u121 Z2125 121),Z6142,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7390,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u78 Z633 78),Z4500,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1471,Z5575,Z1471,Z1471⟩,⟨Z2347,Z6410,Z2347,Z2347⟩,⟨Z3263,(R Z7659 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z899,Z4678,Z899,Z899⟩,⟨Z1712,(R (R Z5747 u103 103) u124 124),Z1712,Z1712⟩,⟨Z2684,(R Z6650 u64 64),Z2684,Z2684⟩,⟨Z3568,(R Z7842 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3800,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u87 Z1160 87),(R (R Z5175 u112 112) u124 124),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u110 Z1959 110),Z5914,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R Z2885 u64 64),(R Z7144 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4186,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1330,Z5411,Z1330,Z1330⟩,⟨(R Z2215 u47 47),Z6214,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u57 Z3011 57),Z7447,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u110 (R u78 Z691 78) 110),(R (R Z4542 u103 103) u124 124),(R u110 (R u78 Z691 78) 110),(R u110 (R u78 Z691 78) 110)⟩,⟨(R u32 Z1513 32),Z5672,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6489 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3339,(R Z7711 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u91 (R u87 Z961 87) 91),Z4704,(R u91 (R u87 Z961 87) 91),(R u91 (R u87 Z961 87) 91)⟩,⟨Z1773,(R Z5804 u124 124),Z1773,Z1773⟩,⟨(R u53 Z2722 53),(R Z6730 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3632,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z980 4),Z4714,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,Z5812,Z1789,Z1789⟩,⟨(R u53 Z2728 53),Z6820,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3809,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u87 Z1165 87),(R Z5180 u124 124),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u110 Z1965 110),Z5970,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z2896,Z7173,Z2896,Z2896⟩⟩,⟨⟨Z440,Z4282,Z440,Z440⟩,⟨Z1335,(R Z5416 u124 124),Z1335,Z1335⟩,⟨Z2222,Z6238,Z2222,Z2222⟩,⟨(R u121 Z3039 121),Z7455,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u110 (R u78 Z696 78) 110),(R Z4552 u103 103),(R u110 (R u78 Z696 78) 110),(R u110 (R u78 Z696 78) 110)⟩,⟨(R u78 Z1532 78),(R Z5680 u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6494,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3355,(R (R Z7731 u47 47) u64 64),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1016 68),Z5086,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),(R Z5829 u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2749 117),Z6917,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z251,Z3860,Z251,Z251⟩,⟨(R u32 Z1200 32),(R Z5337 u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2035,Z6034,Z2035,Z2035⟩,⟨(R u57 Z2918 57),Z7248,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4380 u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1384 91),(R Z5538 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u42 Z2243 42),Z6309,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7522,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z758,Z4630,Z758,Z758⟩,⟨(R u91 Z1592 91),Z5697,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2607,Z6549,Z2607,Z2607⟩,⟨Z3422,Z7771,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3735,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1087,(R Z5131 u112 112),Z1087,Z1087⟩,⟨(R u53 Z1877 53),(R Z5845 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2781 117),(R Z6970 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3883,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5369 u103 103),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R (R Z2080 u103 103) u112 112),(R Z6098 u64 64),(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨(R u121 Z2938 121),Z7338,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4478,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1422 91),Z5564,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6362,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3211,(R Z7620 u47 47),Z3211,Z3211⟩⟩,⟨⟨Z871,(R (R Z4664 u112 112) u124 124),Z871,Z871⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z5730 u103 103),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2666,(R Z6600 u64 64),Z2666,Z2666⟩,⟨Z3506,(R Z7820 u47 47),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3780,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,(R Z5162 u124 124),Z1119,Z1119⟩,⟨Z1937,(R Z5861 u124 124),Z1937,Z1937⟩,⟨(R u117 Z2833 117),(R Z7036 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4168,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1310,(R Z5399 u112 112),Z1310,Z1310⟩,⟨(R u42 Z2140 42),(R Z6166 u64 64),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7410 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4510,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1497,Z5582,Z1497,Z1497⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6442,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7677 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z914,Z4686,Z914,Z914⟩,⟨Z1735,(R Z5752 u103 103),Z1735,Z1735⟩,⟨Z2693,(R Z6670 u64 64),Z2693,Z2693⟩,Z3587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z987 4),(R Z4724 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1814 u103 103),(R Z5817 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2735 53),(R Z6855 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3828,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1174 87),Z5185,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z1978,Z5986,Z1978,Z1978⟩,⟨Z2902,Z7183,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z472 78),Z4296,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1339,Z5524,Z1339,Z1339⟩,⟨Z2228,Z6253,Z2228,Z2228⟩,⟨Z3062,(R Z7473 u64 64),Z3062,Z3062⟩⟩,⟨⟨(R u15 Z706 15),Z4602,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u78 Z1536 78),(R Z5684 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6510,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3373,Z7739,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5106,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u68 Z1851 68),Z5833,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,Z6927,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z268 78),Z3866,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1211 87),Z5354,(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2042,Z6050,Z2042,Z2042⟩,⟨(R u57 Z2922 57),(R Z7264 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4398,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1389 91),Z5551,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u42 Z2254 42),Z6322,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7551 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),(R Z4637 u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1608 32),(R Z5702 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2613,Z6561,Z2613,Z2613⟩,⟨Z3467,Z7782,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3741,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1098,(R Z5135 u124 124),Z1098,Z1098⟩,⟨(R u53 Z1885 53),(R Z5849 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2785 117),Z6996,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4126,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5383 u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6114,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2942 121),(R Z7361 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4485 u112 112),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1450,(R Z5568 u112 112),Z1450,Z1450⟩,⟨(R Z2321 u47 47),Z6382,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7638,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z887,(R Z4668 u112 112),Z887,Z887⟩,⟨(R u65 Z1689 65),(R (R (R Z5735 u103 103) u112 112) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,(R Z6618 u47 47),Z2671,Z2671⟩,⟨Z3533,(R Z7830 u47 47),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3786,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1125,Z5167,Z1125,Z1125⟩,⟨Z1947,(R Z5866 u124 124),Z1947,Z1947⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7071,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u1 Z392 1),Z4175,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1317,Z5403,Z1317,Z1317⟩,⟨(R (R u42 Z2159 42) u46 46),Z6182,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u121 Z2979 121),(R Z7433 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4524 u103 103),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1501 32),Z5586,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),Z6453,(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3319,(R Z7687 u64 64),Z3319,Z3319⟩⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z4691,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R Z1760 u106 106),Z5795,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2713 u124 124),(R Z6686 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),Z4732,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,(R Z5821 u112 112),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z6901,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3833,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1179 87),(R Z5190 u124 124),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1999 u47 47),Z5998,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z2906,Z7192,Z2906,Z2906⟩⟩,⟨⟨(R Z517 u27 27),(R Z4303 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1372 91),Z5528,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,Z6266,Z2235,Z2235⟩,⟨(R Z3075 u64 64),(R Z7482 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z711 15),Z4614,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨(R u78 Z1546 78),(R Z5688 u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2581,(R Z6530 u64 64),Z2581,Z2581⟩,⟨Z3380,(R Z7753 u64 64),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3716,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5110,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u68 Z1859 68),Z5837,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),Z6936,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z281,Z3875,Z281,Z281⟩,⟨Z1221,Z5359,Z1221,Z1221⟩,⟨Z2052,Z6062,Z2052,Z2052⟩,⟨(R u57 Z2929 57),(R (R Z7291 u47 47) u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4410 u124 124),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1393 91),(R Z5556 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2267,(R Z6340 u47 47),Z2267,Z2267⟩,⟨(R Z3183 u46 46),(R Z7566 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u1 Z814 1),Z4642,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1614 32),(R Z5706 u124 124),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2635,(R Z6568 u64 64),Z2635,Z2635⟩,⟨Z3489,(R (R Z7795 u47 47) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3760,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1103,(R Z5140 u103 103),Z1103,Z1103⟩,⟨(R u117 Z1907 117),Z5853,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2789 117),(R Z7008 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1280 121),Z5391,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6130,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2946,(R Z7369 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z619,Z4491,Z619,Z619⟩,⟨Z1464,Z5572,Z1464,Z1464⟩,⟨(R u110 Z2328 110),Z6402,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3258,Z7647,Z3258,Z3258⟩⟩,⟨⟨Z892,(R Z4672 u112 112),Z892,Z892⟩,⟨(R u65 Z1700 65),(R Z5742 u103 103),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,Z6634,Z2677,Z2677⟩,⟨Z3563,(R Z7836 u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3795,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u87 Z1156 87),Z5171,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1951,(R Z5870 u124 124),Z1951,Z1951⟩,⟨(R Z2880 u64 64),(R Z7127 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4182,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1327,Z5408,Z1327,Z1327⟩,⟨(R Z2210 u47 47),Z6202,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3001 57),(R Z7441 u47 47),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u110 (R u78 Z688 78) 110),(R Z4536 u103 103),(R u110 (R u78 Z688 78) 110),(R u110 (R u78 Z688 78) 110)⟩,⟨Z1507,(R (R Z5660 u103 103) u124 124),Z1507,Z1507⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6470,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3327,(R Z7696 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u91 (R u87 Z954 87) 91),(R Z4698 u124 124),(R u91 (R u87 Z954 87) 91),(R u91 (R u87 Z954 87) 91)⟩,⟨(R Z1764 u106 106),(R (R Z5799 u112 112) u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2717 u124 124),(R (R Z6708 u47 47) u64 64),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R Z5081 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),(R Z5825 u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2744 117),Z6911,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,Z3841,Z228,Z228⟩,⟨(R u32 Z1193 32),(R Z5329 u103 103),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2030,(R Z6018 u47 47),Z2030,Z2030⟩,⟨Z2910,(R Z7199 u47 47),Z2910,Z2910⟩⟩,⟨⟨Z546,Z4309,Z546,Z546⟩,⟨(R u91 Z1377 91),(R Z5534 u103 103),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2239,Z6294,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7503,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4622 u112 112),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u32 Z1557 32),(R Z5692 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2600,Z6538,Z2600,Z2600⟩,⟨Z3413,(R Z7760 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),Z5114,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),(R Z5841 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2761 53),(R Z6943 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3879,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R u57 Z1242 57),(R Z5365 u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2068,Z6078,Z2068,Z2068⟩,⟨(R u121 Z2933 121),Z7301,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4418,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 Z1407 32),Z5560,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6350,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u110 Z3198 110),Z7586,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4652 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1623 32),(R Z5723 u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2660,Z6582,Z2660,Z2660⟩,⟨Z3498,(R Z7807 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3764,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1114,(R (R Z5145 u103 103) u124 124),Z1114,Z1114⟩,⟨Z1924,(R Z5857 u124 124),Z1924,Z1924⟩,⟨(R u53 Z2809 53),(R Z7028 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4157,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1299,Z5395,Z1299,Z1299⟩,⟨(R u121 Z2126 121),Z6146,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2950 57),(R Z7391 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4502 u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1472,Z5576,Z1472,Z1472⟩,⟨(R u110 Z2382 110),Z6414,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3292,(R Z7666 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z901,Z4680,Z901,Z901⟩,⟨(R u42 Z1717 42),(R Z5748 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2689,(R Z6652 u64 64),Z2689,Z2689⟩,⟨Z3570,(R (R Z7847 u47 47) u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3801,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u87 Z1161 87),(R Z5176 u112 112),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u110 Z1961 110),Z5954,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨Z2890,(R Z7157 u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z428 65),Z4187,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1331,(R Z5412 u124 124),Z1331,Z1331⟩,⟨Z2216,(R Z6222 u47 47),Z2216,Z2216⟩,⟨(R u57 Z3013 57),Z7448,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4544 u103 103) u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1515 32),(R Z5673 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2507,(R Z6490 u64 64),Z2507,Z2507⟩,⟨Z3341,(R Z7720 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z970,Z4706,Z970,Z970⟩,⟨Z1777,Z5805,Z1777,Z1777⟩,⟨(R u53 Z2724 53),Z6733,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3617⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33063 ok33063)
