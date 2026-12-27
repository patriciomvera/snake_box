import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s25029 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136348368306220) (lf 90117) (lf 90117)) (node (lf 127004935774371) (lf 9298239963929923944478) (lf 127004935774371) (lf 127004935774371)) (node (lf 1695823) (lf 1080990361923141722) (lf 1695823) (lf 1695823)) (node (lf 974899) (lf 13153894432) (lf 974899) (lf 974899))) (node (node (lf 7379454317793767374980) (lf 117656804606038) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 1008901980485500974) (lf 105015105904783) (lf 105015105904783)) (node (lf 118211661586583) (lf 127558583386144) (lf 118211661586583) (lf 118211661586583)) (lf 3547567)) (node (node (lf 12013723795) (lf 927837185984806940) (lf 12013723795) (lf 12013723795)) (node (lf 34638710399019) (lf 1080977167783411766) (lf 34638710399019) (lf 34638710399019)) (node (lf 1892579) (lf 990876589812301836) (lf 1892579) (lf 1892579)) (lf 3473723)) (node (node (lf 33537050976269) (lf 1117024657037197340) (lf 33537050976269) (lf 33537050976269)) (node (lf 15369543875) (lf 9150611983537613340730) (lf 15369543875) (lf 15369543875)) (node (lf 614443) (lf 90169885884436) (lf 614443) (lf 614443)) (lf 3473785))) (node (node (node (lf 1204359) (lf 1135002772669693998) (lf 1204359) (lf 1204359)) (node (lf 7046832169) (lf 126450682740780) (lf 7046832169) (lf 7046832169)) (node (lf 15101190289) (lf 9298276031209849946212) (lf 15101190289) (lf 15101190289)) (node (lf 8121131109) (lf 990893084231794726) (lf 8121131109) (lf 8121131109))) (node (node (lf 42333143932939) (lf 138547525812314) (lf 42333143932939) (lf 42333143932939)) (node (lf 11216124826914660876304) (lf 7896134300734210031662) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272279) (lf 15235072038) (lf 15101272279) (lf 15101272279)) (lf 3178773)) (node (node (lf 118208171548823) (lf 126450682740764) (lf 118208171548823) (lf 118208171548823)) (node (lf 9224227823600260169882) (lf 1026943867054456886) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563847118798918) (lf 104463000387596) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359)) (node (node (lf 17044242358287) (lf 927828389891850270) (lf 17044242358287) (lf 17044242358287)) (node (lf 127008023109831) (lf 1117004865827717196) (lf 127008023109831) (lf 127008023109831)) (node (lf 9224444023323630321834) (lf 84672461881366) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3539327))) (node (node (node (lf 1351813) (lf 963872583899070522) (lf 1351813) (lf 1351813)) (node (lf 3959775267) (lf 1026933971449659436) (lf 3959775267) (lf 3959775267)) (node (lf 6107619411) (lf 1044959917515800588) (lf 6107619411) (lf 6107619411)) (node (lf 66527500640313) (lf 127555160834096) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 81605370723245044590043142) (lf 1117024657909678192) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12685041829) (lf 8486511175887282241582) (lf 12685041829) (lf 12685041829)) (node (lf 6107586587) (lf 16845865020) (lf 6107586587) (lf 6107586587)) (lf 3244321)) (node (node (lf 5973155865) (lf 1117004865827602460) (lf 5973155865) (lf 5973155865)) (node (lf 4228341807) (lf 918836584605384762) (lf 4228341807) (lf 4228341807)) (node (lf 66527500754985) (lf 990876589946519566) (lf 66527500754985) (lf 66527500754985)) (lf 3391845)) (node (node (lf 104464276209806) (lf 9150422816960100646942) (lf 104464276209806) (lf 104464276209806)) (node (lf 1646789) (lf 8855446074954330406990) (lf 1646789) (lf 1646789)) (node (lf 16980484301) (lf 118757322850326) (lf 16980484301) (lf 16980484301)) (lf 138547391594524))) (node (node (node (lf 598057) (lf 1026932874152804428) (lf 598057) (lf 598057)) (node (lf 1433647) (lf 1080987063388209196) (lf 1433647) (lf 1433647)) (node (lf 14832672917) (lf 1022435872735952918) (lf 14832672917) (lf 14832672917)) (node (lf 1711436585663037500) (lf 990910678028714046) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 3288473613) (lf 1116979577059786780) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 1026922976333217846) (lf 34638307581975) (lf 34638307581975)) (node (lf 745559) (lf 6493893502061884063756) (lf 745559) (lf 745559)) (lf 3178801)) (node (node (lf 102815008776331) (lf 126450683035676) (lf 102815008776331) (lf 102815008776331)) (node (lf 104466222612656) (lf 8486466146488078221370) (lf 104466222612656) (lf 104466222612656)) (node (lf 136904835899561) (lf 14765113358) (lf 136904835899561) (lf 136904835899561)) (lf 3375473)) (node (node (lf 12013838499) (lf 9298122870339612098590) (lf 12013838499) (lf 12013838499)) (node (lf 1495254455082893380) (lf 9298167937122211463254) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 16040714415) (lf 108861986488346) (lf 16040714415) (lf 16040714415)) (lf 1026907585385365534)))) (node (node (node (node (lf 155655) (lf 95666571755566) (lf 155655) (lf 155655)) (node (lf 1035920284480454790) (lf 963865983540641836) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893197967) (lf 1135039055815114842) (lf 13893197967) (lf 13893197967)) (node (lf 13651122103079349665842) (lf 1802272) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 1812062219) (lf 1026938371845161046) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 1116988373153005614) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108004270019068054) (lf 1022408385884373028) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 3227913)) (node (node (lf 1220629) (lf 1026916379263352860) (lf 1220629) (lf 1220629)) (node (lf 11584834534455803985946) (lf 1008923970718318646) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 57731139018789) (lf 120955674558476) (lf 57731139018789) (lf 57731139018789)) (lf 3350935)) (node (node (lf 10478020867438799912972) (lf 837756396002181150) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 8412634141899923931268) (lf 9298194943326812946490) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056429) (lf 101165002326036) (lf 2056429) (lf 2056429)) (lf 3391869))) (node (node (node (lf 1335435) (lf 8926216246) (lf 1335435) (lf 1335435)) (node (lf 12416524455) (lf 927843783054671916) (lf 12416524455) (lf 12416524455)) (node (lf 16175079629) (lf 1022395190134030348) (lf 16175079629) (lf 16175079629)) (node (lf 8121147495) (lf 8560145025396877279270) (lf 8121147495) (lf 8121147495))) (node (node (lf 80999653353768227677749252) (lf 1080987064797626464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16174686377) (lf 963865983809404974) (lf 16174686377) (lf 16174686377)) (node (lf 123709622509769) (lf 15235153968) (lf 123709622509769) (lf 123709622509769)) (lf 3293461)) (node (node (lf 963853893275631750) (lf 918836583665713180) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860061) (lf 1135030259721961526) (lf 68723570860061) (lf 68723570860061)) (node (lf 135805324288199) (lf 118756651761676) (lf 135805324288199) (lf 135805324288199)) (lf 3277145)) (node (node (lf 2080595983) (lf 1026907583170396190) (lf 2080595983) (lf 2080595983)) (node (lf 8486466157489772093574) (lf 9150666036628746534988) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7584194605) (lf 10066591766) (lf 7584194605) (lf 7584194605)) (lf 95666437472284))) (node (node (node (lf 319495) (lf 1008908580172857402) (lf 319495) (lf 319495)) (node (lf 11745452171) (lf 1026938369496236076) (lf 11745452171) (lf 11745452171)) (node (lf 1728707) (lf 137998239006734) (lf 1728707) (lf 1728707)) (node (lf 136905775456473) (lf 107764488110136) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 113810124955787) (lf 1135043454599921784) (lf 113810124955787) (lf 113810124955787)) (node (lf 12685090965) (lf 8486529190285791756334) (lf 12685090965) (lf 12685090965)) (node (lf 16980386013) (lf 1022435875957178438) (lf 16980386013) (lf 16980386013)) (lf 3309861)) (node (node (lf 12416393365) (lf 1008919572671741980) (lf 12416393365) (lf 12416393365)) (node (lf 4228309023) (lf 8855355991966666555450) (lf 4228309023) (lf 4228309023)) (node (lf 66528037642281) (lf 855761998686978062) (lf 66528037642281) (lf 66528037642281)) (lf 3408231)) (node (node (lf 53328528777241) (lf 8486421095098641645598) (lf 53328528777241) (lf 53328528777241)) (node (lf 1908937) (lf 9150666037728258162766) (lf 1908937) (lf 1908937)) (node (lf 7584211023) (lf 846761396367786010) (lf 7584211023) (lf 7584211023)) (lf 783713205641134110))) (node (node (node (lf 1384583) (lf 963883578881130574) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 1080989262411497516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120960373522580) (lf 137999044313114) (lf 120960373522580) (lf 120960373522580)) (node (lf 139104127525053) (lf 127556100358206) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1187983) (lf 112155286667292) (lf 1187983) (lf 1187983)) (node (lf 93696104730988573316399126) (lf 927853678659469366) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 712735) (lf 6493920523659648335884) (lf 712735) (lf 712735)) (lf 3309873)) (node (node (lf 102265185853578) (lf 1026943867054456860) (lf 102265185853578) (lf 102265185853578)) (node (lf 12617973936) (lf 1008908577555562554) (lf 12617973936) (lf 12617973936)) (node (lf 9150666052579048063144) (lf 82473304375316) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3482023)) (node (node (lf 8338730055520019054755) (lf 1116979577060278302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758980237) (lf 9298194958719975735382) (lf 13758980237) (lf 13758980237)) (node (lf 13577312605488510992432) (lf 792723697592205344) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 8925921324)))) (node (node (node (node (lf 286739) (lf 963865986829303854) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 1135002771930857516) (lf 2751782949) (lf 2751782949)) (node (lf 1071970524325265550) (lf 8855473106447699329120) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2023603) (lf 101166076067876) (lf 2023603) (lf 2023603))) (node (node (lf 13624254603) (lf 1117010364258517078) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 7896044228741662457902) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1777753) (lf 15235055652) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 1243008891927830532) (lf 1135002771930857500) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 103916399648923) (lf 1117010363385823286) (lf 103916399648923) (lf 103916399648923)) (node (lf 128108474179749) (lf 90169349013516) (lf 128108474179749) (lf 128108474179749)) (lf 3342661)) (node (node (lf 34636831121435) (lf 1116979577059901470) (lf 34636831121435) (lf 34636831121435)) (node (lf 98531217821732469624815622) (lf 7896134317226884448332) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2056431) (lf 107762072190996) (lf 2056431) (lf 2056431)) (lf 3506557))) (node (node (node (lf 1597603) (lf 126450682740743) (lf 1597603) (lf 1597603)) (node (lf 15637749925) (lf 1026922976333217836) (lf 15637749925) (lf 15637749925)) (node (lf 16175079569) (lf 124803965255692) (lf 16175079569) (lf 16175079569)) (node (lf 974935) (lf 127554489745446) (lf 974935) (lf 974935))) (node (node (lf 79174300680324) (lf 1135030260326170720) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 9298122879135705120814) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 1044959920468590648) (lf 15101272265) (lf 15101272265)) (lf 3227927)) (node (node (lf 2214797335) (lf 1008908577555300380) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 1135032458745249846) (lf 16980091067) (lf 16980091067)) (node (lf 9076870068535266394278) (lf 666610812324053006) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3440987)) (node (node (lf 4228112407) (lf 1134993975837900830) (lf 4228112407) (lf 4228112407)) (node (lf 7047028807) (lf 8855401038958056620110) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 91269531746326) (lf 8389501005) (lf 8389501005)) (lf 102263641554972))) (node (node (node (lf 1368199) (lf 1080966174076698682) (lf 1368199) (lf 1368199)) (node (lf 33538124898317) (lf 123151745499180) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832836819) (lf 1022401787740766228) (lf 14832836819) (lf 14832836819)) (node (lf 136905708339416) (lf 127555697705016) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 7600770206283894702214) (lf 837756396002066460) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 103366442500244) (lf 9150620984139798331438) (lf 103366442500244) (lf 103366442500244)) (node (lf 6510305359) (lf 15235481688) (lf 6510305359) (lf 6510305359)) (lf 3309863)) (node (node (lf 1269787) (lf 117653784674332) (lf 1269787) (lf 1269787)) (node (lf 12819226783) (lf 927843783860142138) (lf 12819226783) (lf 12819226783)) (node (lf 128108608659657) (lf 91268994875406) (lf 128108608659657) (lf 128108608659657)) (lf 3228009)) (node (node (lf 10625756950164884652056) (lf 927828390697353246) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 6107553867) (lf 1026938369496268886) (lf 6107553867) (lf 6107553867)) (node (lf 909391) (lf 90170288537626) (lf 909391) (lf 909391)) (lf 918821194462494750))) (node (node (node (lf 1384581) (lf 1008919575154917454) (lf 1384581) (lf 1384581)) (node (lf 97318524510351) (lf 1135033558256893996) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973401623) (lf 16845586458) (lf 5973401623) (lf 5973401623)) (node (lf 1139548160517701820) (lf 127556503011396) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1543675923) (lf 123151745122332) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 1035940071326974006) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 193520556769312) (lf 81373255860236) (lf 193520556769312) (lf 193520556769312)) (lf 3522871)) (node (node (lf 18143888236557) (lf 1135030259721961500) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 1116994970223067194) (lf 13624729795) (lf 13624729795)) (node (lf 9150666052578913616040) (lf 990876590349172756) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424627)) (node (node (lf 10773348921001831055364) (lf 9150593953745941037086) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15906480325) (lf 1026943867054456922) (lf 15906480325) (lf 15906480325)) (node (lf 16175145137) (lf 828759092217905184) (lf 16175145137) (lf 16175145137)) (lf 113258623778860)))) (node (node (node (node (lf 1204357) (lf 1026916381478387758) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 117653515976748) (lf 3288670245) (lf 3288670245)) (node (lf 13893214353) (lf 9298240000213807661152) (lf 13893214353) (lf 13893214353)) (node (lf 1859763) (lf 118758262374436) (lf 1859763) (lf 1859763))) (node (node (lf 11476885643) (lf 125353251864666) (lf 11476885643) (lf 11476885643)) (node (lf 62125695688749) (lf 8855274920576303972398) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691792317210438467608) (lf 1022425978204897318) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3211535)) (node (node (lf 84022336846697872777953286) (lf 117653515976732) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9224227824150620029098) (lf 126450683035702) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1044961022799544484) (lf 96766418878476) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3260743)) (node (node (lf 2214846487) (lf 8264925058224903012382) (lf 2214846487) (lf 2214846487)) (node (lf 127008023060679) (lf 8855401037858544992332) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859755) (lf 127553281785876) (lf 1859755) (lf 1859755)) (lf 3408255))) (node (node (node (lf 303109) (lf 138547391594550) (lf 303109) (lf 303109)) (node (lf 1400875) (lf 1135009369000722476) (lf 1400875) (lf 1400875)) (node (lf 1080987069697327248) (lf 1022420478901846028) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 16712130775) (lf 107763951239216) (lf 16712130775) (lf 16712130775))) (node (node (lf 1171471) (lf 1117018060839911524) (lf 1171471) (lf 1171471)) (node (lf 12550824099) (lf 1080959575597465646) (lf 12550824099) (lf 12550824099)) (node (lf 16711884953) (lf 1130511271226540092) (lf 16711884953) (lf 16711884953)) (lf 3277083)) (node (node (lf 3825410069) (lf 963882476215304220) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 1135039055815114806) (lf 34638576148527) (lf 34638576148527)) (node (lf 1908841) (lf 990874390923231246) (lf 1908841) (lf 1908841)) (lf 3318163)) (node (node (lf 105014032031887) (lf 837756398149779486) (lf 105014032031887) (lf 105014032031887)) (node (lf 13490512069) (lf 1026933971449757774) (lf 13490512069) (lf 13490512069)) (node (lf 16980517101) (lf 103364159832086) (lf 16980517101) (lf 16980517101)) (lf 125353251864604))) (node (node (node (lf 598023) (lf 1135009369605242938) (lf 598023) (lf 598023)) (node (lf 90673421238059478307651620) (lf 136347495645228) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14832787605) (lf 15234924564) (lf 14832787605) (lf 14832787605)) (node (lf 136904768684216) (lf 118759872987196) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1140973581) (lf 1008893184392282140) (lf 1140973581) (lf 1140973581)) (node (lf 34638441930791) (lf 918836583665713206) (lf 34638441930791) (lf 34638441930791)) (node (lf 794703) (lf 15571116136) (lf 794703) (lf 794703)) (lf 3408175)) (node (node (lf 50031738707987) (lf 1117010363385823260) (lf 50031738707987) (lf 50031738707987)) (node (lf 12819341489) (lf 9150512904345811009594) (lf 12819341489) (lf 12819341489)) (node (lf 136905372803301) (lf 104463134605326) (lf 136905372803301) (lf 136905372803301)) (lf 3457387)) (node (node (lf 1335331) (lf 963857187716382750) (lf 1335331) (lf 1335331)) (node (lf 13893198019) (lf 8412724221582542372950) (lf 13893198019) (lf 13893198019)) (node (lf 16175194319) (lf 101165404979226) (lf 16175194319) (lf 16175194319)) (lf 963857190736281630))) (node (node (node (lf 1646737) (lf 1080977169327194190) (lf 1646737) (lf 1646737)) (node (lf 131404458762415) (lf 837765192095285294) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311441748119) (lf 124807857881120) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260675) (lf 14765719640) (lf 3260675) (lf 3260675))) (node (node (lf 5570224147) (lf 138546786959388) (lf 5570224147) (lf 5570224147)) (node (lf 2039993) (lf 963883575726948406) (lf 2039993) (lf 2039993)) (node (lf 843875) (lf 693631310576697356) (lf 843875) (lf 843875)) (lf 3309881)) (node (node (lf 33537051025421) (lf 1135032458745249820) (lf 33537051025421) (lf 33537051025421)) (node (lf 97926681079912863791333380) (lf 8855446063959214129210) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 909411) (lf 846758097832902676) (lf 909411) (lf 909411)) (lf 3375481)) (node (node (lf 56628540203047) (lf 9298185920734395400222) (lf 56628540203047) (lf 56628540203047)) (node (lf 15906480269) (lf 1135030259721961562) (lf 15906480269) (lf 15906480269)) (node (lf 958547) (lf 12348489760) (lf 958547) (lf 958547)) (lf 123154228576300))))) (node (node (node (node (node (lf 155653) (lf 138547391594540) (lf 155653) (lf 155653)) (node (lf 127005338427555) (lf 9298275992726942973982) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302181903) (lf 1117019159478976602) (lf 5302181903) (lf 5302181903)) (node (lf 811091) (lf 13288128544) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 1008923973201428566) (lf 1138699) (lf 1138699)) (node (lf 131404458746023) (lf 1026916379263418414) (lf 131404458746023) (lf 131404458746023)) (node (lf 135804116066455) (lf 811040) (lf 135804116066455) (lf 135804116066455)) (lf 3383707)) (node (node (lf 14161207443) (lf 963865983540641820) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399003) (lf 1117005965339246646) (lf 34638710399003) (lf 34638710399003)) (node (lf 1859779) (lf 84671790792716) (lf 1859779) (lf 1859779)) (lf 3506491)) (node (node (lf 10478020867438799962132) (lf 1135039055815114780) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 13758963909) (lf 9298185936127558189114) (lf 13758963909) (lf 13758963909)) (node (lf 13355938164704931299370) (lf 91269397528596) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3187075))) (node (node (node (lf 1335431) (lf 102263507337270) (lf 1335431) (lf 1335431)) (node (lf 7046897705) (lf 131948911968300) (lf 7046897705) (lf 7046897705)) (node (lf 16174932113) (lf 9298240003512342544486) (lf 16174932113) (lf 16174932113)) (node (lf 8389566565) (lf 101166210285606) (lf 8389566565) (lf 8389566565))) (node (node (lf 24740957921293) (lf 1026943869269082208) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702697) (lf 927837186790375470) (lf 11879702697) (lf 11879702697)) (node (lf 14564384969) (lf 16845684774) (lf 14564384969) (lf 14564384969)) (lf 3195157)) (node (node (lf 118208171532435) (lf 131948911968284) (lf 118208171532435) (lf 118208171532435)) (node (lf 1548349) (lf 1035951066443415606) (lf 1548349) (lf 1548349)) (node (lf 108203214782563847118798886) (lf 990899679556829196) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178841)) (node (node (lf 34636696870935) (lf 963857187447685150) (lf 34636696870935) (lf 34636696870935)) (node (lf 7896134315035445444742) (lf 1135019264605634636) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194661) (lf 828744798566613014) (lf 7584194661) (lf 7584194661)) (lf 136348368306183))) (node (node (node (lf 1613957) (lf 102263507599418) (lf 1613957) (lf 1613957)) (node (lf 3959775243) (lf 1135020364117164076) (lf 3959775243) (lf 3959775243)) (node (lf 6107586627) (lf 15234859020) (lf 6107586627) (lf 6107586627)) (node (lf 13872496543863466164312) (lf 103366441533496) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 96216999387275) (lf 1117024658043895920) (lf 96216999387275) (lf 96216999387275)) (node (lf 12685041813) (lf 8855446057362144362542) (lf 12685041813) (lf 12685041813)) (node (lf 50033349713947) (lf 15235268670) (lf 50033349713947) (lf 50033349713947)) (lf 3277089)) (node (node (lf 10268893333) (lf 1135019264605519900) (lf 10268893333) (lf 10268893333)) (node (lf 4228341791) (lf 8265060181606887161914) (lf 4228341791) (lf 4228341791)) (node (lf 66528037642341) (lf 84671925010446) (lf 66528037642341) (lf 66528037642341)) (lf 3424613)) (node (node (lf 104464276177038) (lf 9297996769550045495326) (lf 104464276177038) (lf 104464276177038)) (node (lf 14564270277) (lf 9150593980134220103758) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 14765178902) (lf 1957999) (lf 1957999)) (lf 138546786828295))) (node (node (node (lf 79791760605869320014184452) (lf 1080976069681348684) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994343) (lf 1117015860944044076) (lf 34637904994343) (lf 34637904994343)) (node (lf 120960776290500) (lf 15234940950) (lf 120960776290500) (lf 120960776290500)) (node (lf 208915598835772) (lf 118760007204926) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 3288604689) (lf 1134993975837704220) (lf 3288604689) (lf 3288604689)) (node (lf 65424633159703) (lf 1035930175722176566) (lf 65424633159703) (lf 65424633159703)) (node (lf 745551) (lf 78074720927756) (lf 745551) (lf 745551)) (lf 3211569)) (node (node (lf 837756402512576650) (lf 131948912263196) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12752224440) (lf 8855401027962940342330) (lf 12752224440) (lf 12752224440)) (node (lf 136905372803273) (lf 127552879132686) (lf 136905372803273) (lf 136905372803273)) (lf 3408241)) (node (node (lf 11476983971) (lf 1008893184392773662) (lf 11476983971) (lf 11476983971)) (node (lf 1495254455082893324) (lf 9150611998930776129622) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1080995317645164718) (lf 118757591285786) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1080950781048127518)))) (node (node (node (node (lf 155659) (lf 837765197128482862) (lf 155659) (lf 155659)) (node (lf 1035923583082487942) (lf 95663551791148) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 16040714439) (lf 1135043453861691482) (lf 16040714439) (lf 16040714439)) (node (lf 2056439) (lf 15570108448) (lf 2056439) (lf 2056439))) (node (node (lf 9597722763) (lf 1035945571099918422) (lf 9597722763) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 1135002771930923054) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 9076770979996205891734) (lf 1022413883442593828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3260681)) (node (node (lf 10182728842672787832836) (lf 1035923578652311580) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11584825526706189451290) (lf 1026938369496236086) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 107598678076773038304280644) (lf 9395503116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3547567)) (node (node (lf 1302559) (lf 963857187447603230) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 1941707) (lf 990895282047123476) (lf 1941707) (lf 1941707)) (lf 3416479))) (node (node (node (lf 1597579) (lf 123154228576310) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 963872580610506796) (lf 15637749927) (lf 15637749927)) (node (lf 15101173905) (lf 1022398488668962828) (lf 15101173905) (lf 15101173905)) (node (lf 8121147479) (lf 104464745218086) (lf 8121147479) (lf 8121147479))) (node (node (lf 81000833945388945089052676) (lf 1117015861816655968) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16174686353) (lf 8265105211006091182126) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930391) (lf 16845766704) (lf 136904298930391) (lf 136904298930391)) (lf 3326229)) (node (node (lf 963857191877664902) (lf 927843783054671900) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 68723570745373) (lf 1035953265466703926) (lf 68723570745373) (lf 68723570745373)) (node (lf 128108608413863) (lf 1044956069225103372) (lf 128108608413863) (lf 128108608413863)) (lf 3342681)) (node (node (lf 4228112411) (lf 1035914782559354910) (lf 4228112411) (lf 4228112411)) (node (lf 1646665) (lf 9298276018015710412876) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 90170020102166) (lf 8389501029) (lf 8389501029)) (lf 95666571690012))) (node (node (node (lf 581639) (lf 1026922978548154426) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 1080981565829988396) (lf 12550758563) (lf 12550758563)) (node (lf 1728659) (lf 1022425976594284558) (lf 1728659) (lf 1728659)) (node (lf 136905775456441) (lf 108863999754296) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 113811198697611) (lf 86864371630108) (lf 113811198697611) (lf 113811198697611)) (node (lf 12416491669) (lf 8855464071760653877294) (lf 12416491669) (lf 12416491669)) (node (lf 16980353229) (lf 15235334214) (lf 16980353229) (lf 16980353229)) (lf 3162407)) (node (node (lf 14563877013) (lf 1035941170838618140) (lf 14563877013) (lf 14563877013)) (node (lf 4228243487) (lf 9150503897146556252218) (lf 4228243487) (lf 4228243487)) (node (lf 108807751488355205353373736) (lf 120955808776206) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424615)) (node (node (lf 53328528777233) (lf 8855355976573503766558) (lf 53328528777233) (lf 53328528777233)) (node (lf 15638143177) (lf 9298239990318203011150) (lf 15638143177) (lf 15638143177)) (node (lf 7584210991) (lf 855768595756744730) (lf 7584210991) (lf 7584210991)) (lf 86865042718725))) (node (node (node (lf 1646727) (lf 963883579015348302) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 1117018059967332396) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120960776175764) (lf 1022435873004388378) (lf 120960776175764) (lf 120960776175764)) (node (lf 139105000063196) (lf 108864805060676) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 11879456909) (lf 113254932512796) (lf 11879456909) (lf 11879456909)) (node (lf 1515577) (lf 963882476215304246) (lf 1515577) (lf 1515577)) (node (lf 647199) (lf 6936642381429482881036) (lf 647199) (lf 647199)) (lf 3408183)) (node (node (lf 102264984453258) (lf 1035951066443415580) (lf 102264984453258) (lf 102264984453258)) (node (lf 1597507) (lf 1026922976333479994) (lf 1597507) (lf 1597507)) (node (lf 8855486620552901755048) (lf 693635708623208468) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3539313)) (node (node (lf 1351717) (lf 1134993975838195742) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 9150666042126304673878) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657386792662171696) (lf 828752495148040224) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 102263507337260)))) (node (node (node (node (lf 548883) (lf 95666437832750) (lf 548883) (lf 548883)) (node (lf 3288670247) (lf 102258474139692) (lf 3288670247) (lf 3288670247)) (node (lf 13893214409) (lf 9150621011627589025888) (lf 13893214409) (lf 13893214409)) (node (lf 2056403) (lf 103365099356196) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 1117010364392734806) (lf 10403045515) (lf 10403045515)) (node (lf 1450033) (lf 837765194242801710) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 16845668388) (lf 66526963769431) (lf 66526963769431)) (lf 3244301)) (node (node (lf 1220755) (lf 102258474139676) (lf 1220755) (lf 1220755)) (node (lf 103916399583387) (lf 1135024762163740726) (lf 103916399583387) (lf 103916399583387)) (node (lf 1062977070778040516) (lf 7010510422517748121612) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3162439)) (node (node (lf 2214846491) (lf 1134993975837818910) (lf 2214846491) (lf 2214846491)) (node (lf 98531217821735768226848774) (lf 927853679464792140) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1958091) (lf 108861583835156) (lf 1958091) (lf 1958091)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 131950321729590) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1035930175722176556) (lf 12416589993) (lf 12416589993)) (node (lf 1080987069697327304) (lf 1022407284762116108) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 974903) (lf 101166881374256) (lf 974903) (lf 974903))) (node (node (lf 918813498284261508) (lf 1135030260460388448) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1532083) (lf 1008901980485795886) (lf 1532083) (lf 1532083)) (node (lf 16711950553) (lf 12348842040) (lf 16711950553) (lf 16711950553)) (lf 3277079)) (node (node (lf 3825410071) (lf 1080966172666970140) (lf 3825410071) (lf 3825410071)) (node (lf 16980091067) (lf 1117019159478976566) (lf 16980091067) (lf 16980091067)) (node (lf 8781695141208057757862) (lf 81373390077966) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3473755)) (node (node (lf 4228112399) (lf 7527109338470707314718) (lf 4228112399) (lf 4228112399)) (node (lf 5973286981) (lf 9150548944137946316878) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 96767089967126) (lf 8389500973) (lf 8389500973)) (lf 117656804573212))) (node (node (node (lf 1630343) (lf 1080966174210916410) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 125351037190188) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564352197) (lf 81370504495124) (lf 14564352197) (lf 14564352197)) (node (lf 136905708339384) (lf 104466221613116) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7600842263877932630150) (lf 927828389891653660) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 101167016476820) (lf 9298194936729743179822) (lf 101167016476820) (lf 101167016476820)) (node (lf 794715) (lf 16846094424) (lf 794715) (lf 794715)) (lf 3375405)) (node (node (lf 32437673631771) (lf 1008923970718318620) (lf 32437673631771) (lf 32437673631771)) (node (lf 105015911243935) (lf 8265069188806141919290) (lf 105015911243935) (lf 105015911243935)) (node (lf 136905372803303) (lf 96766553096206) (lf 136905372803303) (lf 136905372803303)) (lf 3359083)) (node (node (lf 10625756950164884652048) (lf 8265069173412979130398) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13893214411) (lf 1080981565830021206) (lf 13893214411) (lf 13893214411)) (node (lf 909359) (lf 91269800181786) (lf 909359) (lf 909359)) (lf 927828393717252126))) (node (node (node (lf 1646725) (lf 1008919575289135182) (lf 1646725) (lf 1646725)) (node (lf 105015240155303) (lf 1117024657037197356) (lf 105015240155303) (lf 105015240155303)) (node (lf 48934106488855) (lf 124805710135328) (lf 48934106488855) (lf 48934106488855)) (node (lf 909375) (lf 118760544075846) (lf 909375) (lf 909375))) (node (node (lf 1812111379) (lf 126450682658844) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262794264) (lf 1080976068271767606) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101305049) (lf 6124994649384040972300) (lf 15101305049) (lf 15101305049)) (lf 3178809)) (node (node (lf 33537319477275) (lf 1035953265466703900) (lf 33537319477275) (lf 33537319477275)) (node (lf 8338874188302428700867) (lf 1135009369000984634) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 909421) (lf 84672327663636) (lf 909421) (lf 909421)) (lf 3473779)) (node (node (lf 15369281699) (lf 9298167906335885885470) (lf 15369281699) (lf 15369281699)) (node (lf 13758931085) (lf 1035951066443415642) (lf 13758931085) (lf 13758931085)) (node (lf 1085498367919587504) (lf 846773490995822624) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 117656670355500)))) (node (node (node (node (lf 1335429) (lf 1080959577006932014) (lf 1335429) (lf 1335429)) (node (lf 3825541157) (lf 6040240172) (lf 3825541157) (lf 3825541157)) (node (lf 15101190345) (lf 9298276029010826690656) (lf 15101190345) (lf 15101190345)) (node (lf 1728691) (lf 14765293604) (lf 1728691) (lf 1728691))) (node (node (lf 13624369291) (lf 131950321729626) (lf 13624369291) (lf 13624369291)) (node (lf 62125695688745) (lf 9150422825756193669166) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900403601495359512) (lf 1022435873809694758) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3244303)) (node (node (lf 84023517438318590189256710) (lf 6040240156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9224227824150620029082) (lf 131948912263222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1062975421309026468) (lf 101164465455116) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342663)) (node (node (lf 34636831121423) (lf 9297942726354516951070) (lf 34636831121423) (lf 34636831121423)) (node (lf 118211393151171) (lf 1008918473160212556) (lf 118211393151171) (lf 118211393151171)) (node (lf 2056395) (lf 693636808134836246) (lf 2056395) (lf 2056395)) (lf 3441023))) (node (node (node (lf 565253) (lf 138547525812278) (lf 565253) (lf 565253)) (node (lf 3154485291) (lf 1026932871938015276) (lf 3154485291) (lf 3154485291)) (node (lf 1080987069697294480) (lf 1022421578413490188) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16577781975) (lf 108863462883376) (lf 16577781975) (lf 16577781975))) (node (node (lf 81604190059559036492267526) (lf 1135032459349426276) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12550824083) (lf 1116988373153300526) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930377) (lf 1130522266342981692) (lf 136904298930377) (lf 136904298930377)) (lf 3490077)) (node (node (lf 5972893717) (lf 112156226453532) (lf 5972893717) (lf 5972893717)) (node (lf 34638576148511) (lf 1135043453861691446) (lf 34638576148511) (lf 34638576148511)) (node (lf 62129454243941) (lf 82472901722126) (lf 62129454243941) (lf 62129454243941)) (lf 3408225)) (node (node (lf 105014031999119) (lf 8264979101420431556638) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646791) (lf 1080977167783510094) (lf 1646791) (lf 1646791)) (node (lf 16175177933) (lf 104463671476246) (lf 16175177933) (lf 16175177933)) (lf 126452897726492))) (node (node (node (lf 204817) (lf 1135009369739460666) (lf 204817) (lf 204817)) (node (lf 90673421184014633310388236) (lf 138546787336236) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14832836805) (lf 16845537300) (lf 14832836805) (lf 14832836805)) (node (lf 2072827) (lf 1044956072446328892) (lf 2072827) (lf 2072827))) (node (node (lf 2214731791) (lf 1026907583170199580) (lf 2214731791) (lf 2214731791)) (node (lf 34638441930775) (lf 927843783054671926) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510207007) (lf 16846225512) (lf 6510207007) (lf 6510207007)) (lf 3440943)) (node (node (lf 50031738707979) (lf 1135024762163740700) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819308721) (lf 9298086856935755857978) (lf 12819308721) (lf 12819308721)) (node (lf 132506789388489) (lf 107761669537806) (lf 132506789388489) (lf 132506789388489)) (lf 3506539)) (node (node (lf 2617548835) (lf 8265105202209998159902) (lf 2617548835) (lf 2617548835)) (node (lf 13893197963) (lf 8486511197877514797142) (lf 13893197963) (lf 13893197963)) (node (lf 16175194287) (lf 990895282449776666) (lf 16175194287) (lf 16175194287)) (lf 86870344810526))) (node (node (node (lf 1384601) (lf 1117005965339246599) (lf 1384601) (lf 1384601)) (node (lf 131403519221903) (lf 918829986595913774) (lf 131403519221903) (lf 131403519221903)) (node (lf 135804250415303) (lf 124809065988128) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326211) (lf 127557845188696) (lf 3326211) (lf 3326211))) (node (node (lf 10134659219) (lf 95661135872028) (lf 10134659219) (lf 10134659219)) (node (lf 16711622825) (lf 113255738097718) (lf 16711622825) (lf 16711622825)) (node (lf 811075) (lf 6125012663782550487052) (lf 811075) (lf 811075)) (lf 3359035)) (node (node (lf 18143888187405) (lf 1080990361923141660) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953940559313576148996) (lf 9150593969139103825978) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909387) (lf 972858889278324756) (lf 909387) (lf 909387)) (lf 3408249)) (node (node (lf 88858040197222780681601030) (lf 9150620975343705309214) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 121509793800333) (lf 1035953265466703962) (lf 121509793800333) (lf 121509793800333)) (node (lf 958515) (lf 120958896013344) (lf 958515) (lf 958515)) (lf 125353251864620))))) (node (node (node (node (node (lf 548869) (lf 138547525812268) (lf 548869) (lf 548869)) (node (lf 783718705347707014) (lf 95661135872044) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12322920480632667160590) (lf 1135033558256894042) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 14496235552) (lf 811059) (lf 811059))) (node (node (lf 1006739467) (lf 1008923973335646294) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 1035923578652377134) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108004270019068102) (lf 1859616) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 3178761)) (node (node (lf 12013756563) (lf 95663551791132) (lf 12013756563) (lf 12013756563)) (node (lf 11584834534455804051498) (lf 1135020364117164086) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1859747) (lf 792710503452639244) (lf 1859747) (lf 1859747)) (lf 3522875)) (node (node (lf 10478020867438799962124) (lf 1135043453861691420) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 125907840344261) (lf 8855473085556978401338) (lf 125907840344261) (lf 125907840344261)) (node (lf 1958125) (lf 96766955749396) (lf 1958125) (lf 1958125)) (lf 3219847))) (node (node (node (lf 1597575) (lf 113254932594695) (lf 1597575) (lf 1597575)) (node (lf 11342766245) (lf 136347495350316) (lf 11342766245) (lf 11342766245)) (node (lf 15101173961) (lf 9298276032309361573990) (lf 15101173961) (lf 15101173961)) (node (lf 2023543) (lf 103365233573926) (lf 2023543) (lf 2023543))) (node (node (lf 42333143965709) (lf 1035951068523839584) (lf 42333143965709) (lf 42333143965709)) (node (lf 11879702673) (lf 9150512897748741242926) (lf 11879702673) (lf 11879702673)) (node (lf 16711885015) (lf 1022418282294476848) (lf 16711885015) (lf 16711885015)) (lf 3227925)) (node (node (lf 711652314142883974) (lf 136347495350300) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 33539064438813) (lf 1080987063388209206) (lf 33539064438813) (lf 33539064438813)) (node (lf 108203214782563297027211302) (lf 107761535320076) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3211609)) (node (node (lf 2080595991) (lf 86867458834462) (lf 2080595991) (lf 2080595991)) (node (lf 8486430125394151096454) (lf 8855446073854818779212) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389533805) (lf 855766396733489174) (lf 8389533805) (lf 8389533805)) (lf 138547525812229))) (node (node (node (lf 122887) (lf 102263641817146) (lf 122887) (lf 122887)) (node (lf 11745452195) (lf 117653784674348) (lf 11745452195) (lf 11745452195)) (node (lf 6107586579) (lf 16845471756) (lf 6107586579) (lf 6107586579)) (node (lf 13872496543863466164280) (lf 990896383974686776) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 113810124972175) (lf 1135039056419192944) (lf 113810124972175) (lf 113810124972175)) (node (lf 12013838485) (lf 9150593962542034059310) (lf 12013838485) (lf 12013838485)) (node (lf 1558295504352788506) (lf 15235317828) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195173)) (node (node (lf 12416393367) (lf 963883575726948380) (lf 12416393367) (lf 12416393367)) (node (lf 34638307647519) (lf 8412634134196832010298) (lf 34638307647519) (lf 34638307647519)) (node (lf 66527500738633) (lf 792711602964267022) (lf 66527500738633) (lf 66527500738633)) (lf 3457381)) (node (node (lf 855771350710796430) (lf 7896125284738862252062) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 15638012101) (lf 9298167932724164952142) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 127553416003606) (lf 7584211047) (lf 7584211047)) (lf 138547525812252))) (node (node (node (lf 1187975) (lf 1117004866700378188) (lf 1187975) (lf 1187975)) (node (lf 26941189316623) (lf 1135030259721961516) (lf 26941189316623) (lf 26941189316623)) (node (lf 120960776290452) (lf 16845553686) (lf 120960776290452) (lf 120960776290452)) (node (lf 208915598770236) (lf 1044956072580546622) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 9731956877) (lf 3624239132) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 1116994970222805046) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 745503) (lf 5682263784414951669772) (lf 745503) (lf 745503)) (lf 3244337)) (node (node (lf 86871821664394) (lf 136347495645212) (lf 86871821664394) (lf 86871821664394)) (node (lf 12752224432) (lf 9150548933142830039098) (lf 12752224432) (lf 12752224432)) (node (lf 136905372803241) (lf 675621310113693716) (lf 136905372803241) (lf 136905372803241)) (lf 3441009)) (node (node (lf 12013854883) (lf 1026907583170691102) (lf 12013854883) (lf 12013854883)) (node (lf 12249124496039062568972) (lf 8855473100950141190230) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974385) (lf 14765211674) (lf 1974385) (lf 1974385)) (lf 1134993976576671774)))) (node (node (node (node (lf 286731) (lf 837765197262700590) (lf 286731) (lf 286731)) (node (lf 1035923583015338118) (lf 1008901980485435436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13893165199) (lf 8486529217773582450784) (lf 13893165199) (lf 13893165199)) (node (lf 2023651) (lf 91270471270436) (lf 2023651) (lf 2023651))) (node (node (lf 10403029131) (lf 1080981567239487574) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 7527109347266800336942) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1108004270018969750) (lf 1022418281489170468) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 3293449)) (node (node (lf 1243006692703223812) (lf 1080959575597105180) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11584834533905444192282) (lf 1035945568885194806) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 107598678076773038304280612) (lf 7231862344203410636812) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195205)) (node (node (lf 18144022454295) (lf 86867458752542) (lf 18144022454295) (lf 18144022454295)) (node (lf 98530627489893313900199942) (lf 9298239979323086733370) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941675) (lf 103364025614356) (lf 1941675) (lf 1941675)) (lf 3441021))) (node (node (node (lf 1335443) (lf 123154362794038) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 102260621656108) (lf 11879653541) (lf 11879653541)) (node (lf 16174915729) (lf 1022399588180606988) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 118758396592166) (lf 8121147447) (lf 8121147447))) (node (node (lf 81000834017446539126980612) (lf 1117015861950873696) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1080961229026295952) (lf 8855401021365870575662) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709622509721) (lf 1130506872911527992) (lf 123709622509721) (lf 123709622509721)) (lf 3162391)) (node (node (lf 963857191810515078) (lf 963872580610506780) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1423171021246398492) (lf 1080989262411497526) (lf 1423171021246398492) (lf 1423171021246398492)) (node (lf 135805189808295) (lf 14765096972) (lf 135805189808295) (lf 135805189808295)) (lf 3359067)) (node (node (lf 34636696838159) (lf 1080950779504148510) (lf 34636696838159) (lf 34636696838159)) (node (lf 4899528773) (lf 963883575995449422) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 7305658333195195957270) (lf 7315693645) (lf 7315693645)) (lf 9060139036))) (node (node (node (lf 1171591) (lf 1035930177802911802) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 1117010363385823276) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 15234875406) (lf 14430134467) (lf 14430134467)) (node (lf 136905775325369) (lf 118759604551736) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 113811198828687) (lf 783713199668314140) (lf 113811198828687) (lf 113811198828687)) (node (lf 12684927125) (lf 9150611976940543574062) (lf 12684927125) (lf 12684927125)) (node (lf 138553499295948) (lf 16845946950) (lf 138553499295948) (lf 138553499295948)) (lf 3227943)) (node (node (lf 14564139161) (lf 1117005965339246620) (lf 14564139161) (lf 14564139161)) (node (lf 12819325103) (lf 9298077849736501100602) (lf 12819325103) (lf 12819325103)) (node (lf 132506789404901) (lf 9529720846) (lf 132506789404901) (lf 132506789404901)) (lf 3457383)) (node (node (lf 10625473221738958618640) (lf 9298077834343338311710) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5302231115) (lf 9298276019115222040654) (lf 5302231115) (lf 5302231115)) (node (lf 909415) (lf 120956614082586) (lf 909415) (lf 909415)) (lf 86870478733342))) (node (node (node (lf 1187973) (lf 113258623877198) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 1135032458745249836) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1761367) (lf 124809334964250) (lf 1761367) (lf 1761367)) (node (lf 139105000063164) (lf 118760409858116) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 1187981) (lf 117653515894812) (lf 1187981) (lf 1187981)) (node (lf 1405154423445192728) (lf 112156226453558) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (lf 3424567)) (node (node (lf 837756402512576650) (lf 1080987063388209180) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4765294659) (lf 1035930175722438714) (lf 4765294659) (lf 4765294659)) (node (lf 9150634525732254580904) (lf 6493947549655459119124) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3359091)) (node (node (lf 55528357437477) (lf 8486511167091189219358) (lf 55528357437477) (lf 55528357437477)) (node (lf 121509793849485) (lf 9298239994716249522262) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175194289) (lf 11006148640) (lf 16175194289) (lf 16175194289)) (lf 102263641554988)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008901982968873006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 112155286749228) (lf 3825541159) (lf 3825541159)) (node (lf 15101190349) (lf 9298194964217533874272) (lf 15101190349) (lf 15101190349)) (node (lf 2056371) (lf 107763145932836) (lf 2056371) (lf 2056371))) (node (node (lf 11476787339) (lf 1135024762902249558) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365801) (lf 8264979110216524578862) (lf 26941189365801) (lf 26941189365801)) (node (lf 66526963769417) (lf 1022418281623388198) (lf 66526963769417) (lf 66526963769417)) (lf 3260685)) (node (node (lf 1253525) (lf 112155286749212) (lf 1253525) (lf 1253525)) (node (lf 105015911276699) (lf 123151745499190) (lf 105015911276699) (lf 105015911276699)) (node (lf 1062977070778040484) (lf 91268860657676) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211591)) (node (node (lf 18144022421519) (lf 6862972508620426952734) (lf 18144022421519) (lf 18144022421519)) (node (lf 118211393167559) (lf 963882476483821644) (lf 118211393167559) (lf 118211393167559)) (node (lf 1958059) (lf 118757188632596) (lf 1958059) (lf 1958059)) (lf 3359103))) (node (node (node (lf 106501) (lf 136348368306230) (lf 106501) (lf 106501)) (node (lf 15637815465) (lf 1080966172666970156) (lf 15637815465) (lf 15637815465)) (node (lf 1008919579920498832) (lf 1022408384273760268) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 7986798647) (lf 103365904662576) (lf 7986798647) (lf 7986798647))) (node (node (lf 112159649513604) (lf 1035953267547095140) (lf 112159649513604) (lf 112159649513604)) (node (lf 1466531) (lf 1026916379263713326) (lf 1466531) (lf 1466531)) (node (lf 15101272217) (lf 15235219512) (lf 15101272217) (lf 15101272217)) (lf 3293463)) (node (node (lf 5972893719) (lf 1116994970222805020) (lf 5972893719) (lf 5972893719)) (node (lf 2072765) (lf 1135033558256894006) (lf 2072765) (lf 2072765)) (node (lf 9076843046387410583718) (lf 675618011578810382) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3490139)) (node (node (lf 87421577519247) (lf 7600896314765679738910) (lf 87421577519247) (lf 87421577519247)) (node (lf 7047028805) (lf 9298122896727891165262) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 990893083158052886) (lf 7315497005) (lf 7315497005)) (lf 8926216220))) (node (node (node (lf 139271) (lf 1116994971095728186) (lf 139271) (lf 139271)) (node (lf 33538124849165) (lf 126450683035692) (lf 33538124849165) (lf 33538124849165)) (node (lf 14564352149) (lf 124804502126612) (lf 14564352149) (lf 14564352149)) (node (lf 136905708208312) (lf 107764756545596) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7600842271574581174406) (lf 963857187447488540) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 103366039732372) (lf 9150666020136072118318) (lf 103366039732372) (lf 103366039732372)) (node (lf 6510272591) (lf 1859804) (lf 6510272591) (lf 6510272591)) (lf 3457325)) (node (node (lf 50031738724379) (lf 1026938369496236060) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015844126878) (lf 8486430117691059191866) (lf 105015844126878) (lf 105015844126878)) (node (lf 132506789404841) (lf 101164599672846) (lf 132506789404841) (lf 132506789404841)) (lf 3391851)) (node (node (lf 10625756950164884619280) (lf 9150512888952648220702) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13758980291) (lf 1117010363385856086) (lf 13758980291) (lf 13758980291)) (node (lf 7449731119) (lf 6936768489915630878746) (lf 7449731119) (lf 7449731119)) (lf 963857190602063902))) (node (node (node (lf 1253521) (lf 1026933973664432206) (lf 1253521) (lf 1253521)) (node (lf 97318524477583) (lf 1135039055815114796) (lf 97318524477583) (lf 97318524477583)) (node (lf 5839052823) (lf 124806381305888) (lf 5839052823) (lf 5839052823)) (node (lf 210014640652350) (lf 14765572166) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1812127763) (lf 131948911886364) (lf 1812127763) (lf 1812127763)) (node (lf 1515689) (lf 1117004865827602486) (lf 1515689) (lf 1515689)) (node (lf 15101296856) (lf 7010438364923710062604) (lf 15101296856) (lf 15101296856)) (lf 3227961)) (node (node (lf 15944730714125) (lf 1080989262411497500) (lf 15944730714125) (lf 15944730714125)) (node (lf 1613893) (lf 8412724206189379584058) (lf 1613893) (lf 1613893)) (node (lf 893027) (lf 792714901499150356) (lf 893027) (lf 893027)) (lf 3539315)) (node (node (lf 1026913085091496068) (lf 8486529181489698734110) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611405) (lf 1080987063388209242) (lf 15906611405) (lf 15906611405)) (node (lf 974965) (lf 972874282441244704) (lf 974965) (lf 974965)) (lf 8926216236)))) (node (node (node (node (lf 1597573) (lf 1116988374025961518) (lf 1597573) (lf 1597573)) (node (lf 7046766629) (lf 123151745204268) (lf 7046766629) (lf 7046766629)) (node (lf 16174932169) (lf 9298194966416557129828) (lf 16174932169) (lf 16174932169)) (node (lf 1126035161941164210) (lf 127554355527716) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 7453250302387237781643) (lf 136348368306266) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62125695672361) (lf 9297996778346138517550) (lf 62125695672361) (lf 62125695672361)) (node (lf 103972048137830297584074776) (lf 1044959919260631078) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 3260687)) (node (node (lf 84023517546404981246148614) (lf 123151745204252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150619963546) (lf 136347495645238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 990895281510252556) (lf 1892455) (lf 1892455)) (lf 3457357)) (node (node (lf 2214846479) (lf 837756396002263070) (lf 2214846479) (lf 2214846479)) (node (lf 127007486173379) (lf 1026932871938129996) (lf 127007486173379) (lf 127007486173379)) (node (lf 2056363) (lf 7010456384819777716246) (lf 2056363) (lf 2056363)) (lf 3473791))) (node (node (node (lf 1155205) (lf 918836587491065914) (lf 1155205) (lf 1155205)) (node (lf 3959791659) (lf 1080976068271767596) (lf 3959791659) (lf 3959791659)) (node (lf 1080987069563076752) (lf 1022425976460066828) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 136356019618006) (lf 118759067680816) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 81605370651179753903570950) (lf 1117019159478976519) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12685090995) (lf 1135002771931217966) (lf 12685090995) (lf 12685090995)) (node (lf 136904298930329) (lf 138003474776124) (lf 136904298930329) (lf 136904298930329)) (lf 3178785)) (node (node (lf 3825475609) (lf 1008918473160097820) (lf 3825475609) (lf 3825475609)) (node (lf 4228341815) (lf 7600977394952135344186) (lf 4228341815) (lf 4228341815)) (node (lf 66527500755045) (lf 693632410088325134) (lf 66527500755045) (lf 66527500755045)) (lf 3490145)) (node (node (lf 87421510402190) (lf 8486340030305348829214) (lf 87421510402190) (lf 87421510402190)) (node (lf 14564270279) (lf 1117005965339344974) (lf 14564270279) (lf 14564270279)) (node (lf 16980484325) (lf 107762206408726) (lf 16980484325) (lf 16980484325)) (lf 136348368306204))) (node (node (node (lf 335889) (lf 963882479369502796) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 1026943867054456876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832836757) (lf 124804636344342) (lf 14832836757) (lf 14832836757)) (node (lf 2056379) (lf 14765490236) (lf 2056379) (lf 2056379))) (node (node (lf 3288473615) (lf 1035914782559158300) (lf 3288473615) (lf 3288473615)) (node (lf 31339772698647) (lf 102260621656118) (lf 31339772698647) (lf 31339772698647)) (node (lf 794655) (lf 639588115048153100) (lf 794655) (lf 794655)) (lf 3457327)) (node (node (lf 85232590831888008332066826) (lf 123151745499164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685090993) (lf 963872580879171642) (lf 12685090993) (lf 12685090993)) (node (lf 132506789388457) (lf 108861181181966) (lf 132506789388457) (lf 132506789388457)) (lf 3539307)) (node (node (lf 11208532131) (lf 8855401012569777553438) (lf 11208532131) (lf 11208532131)) (node (lf 927853687049044106) (lf 8855446079352376918102) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911055) (lf 103364428267546) (lf 16040911055) (lf 16040911055)) (lf 86870479028254))) (node (node (node (lf 1646745) (lf 1135020364855738446) (lf 1646745) (lf 1646745)) (node (lf 105015105904807) (lf 927837185984872494) (lf 105015105904807) (lf 105015105904807)) (node (lf 119311441649815) (lf 15235514400) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 15571058792) (lf 3416479) (lf 3416479))) (node (node (lf 10403094675) (lf 837765192095219740) (lf 10403094675) (lf 10403094675)) (node (lf 16711622809) (lf 1008919572671742006) (lf 16711622809) (lf 16711622809)) (node (lf 811043) (lf 6493947545257412608012) (lf 811043) (lf 811043)) (lf 3391803)) (node (node (lf 33537319477269) (lf 1117019159478976540) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940561512800755716) (lf 9298167921729048674362) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 909355) (lf 120956211429396) (lf 909355) (lf 909355)) (lf 3424633)) (node (node (lf 88859811084653856798556166) (lf 9298194927933650157598) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130306960629901) (lf 1080989262411497562) (lf 130306960629901) (lf 130306960629901)) (node (lf 974947) (lf 12616957984) (lf 974947) (lf 974947)) (lf 125353386082348))))) (node (node (node (node (node (lf 90119) (lf 95666437537838) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 837765192095219756) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13893198023) (lf 1117024657037197402) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 127558113624096) (lf 679987) (lf 679987))) (node (node (lf 1812045835) (lf 1026938371710943318) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1080959575597170734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 972895731106496662) (lf 2056224) (lf 972895731106496662) (lf 972895731106496662)) (lf 3211529)) (node (node (lf 14161240211) (lf 1008901980485435420) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 117653784674358) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1876069) (lf 846753699786391564) (lf 1876069) (lf 1876069)) (lf 3244349)) (node (node (lf 10478020865789331144716) (lf 86865042833438) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 15369609413) (lf 9150620990736868098106) (lf 15369609413) (lf 15369609413)) (node (lf 1941731) (lf 990893083023835156) (lf 1941731) (lf 1941731)) (lf 3375485))) (node (node (node (lf 1204363) (lf 117656670355510) (lf 1204363) (lf 1204363)) (node (lf 11879653543) (lf 138546787041324) (lf 11879653543) (lf 11879653543)) (node (lf 16174915785) (lf 9298276037806919712880) (lf 16174915785) (lf 16174915785)) (node (lf 991351) (lf 990896382766727206) (lf 991351) (lf 991351))) (node (node (lf 42334217805837) (lf 1035951068658057312) (lf 42334217805837) (lf 42334217805837)) (node (lf 16174686383) (lf 9298086850338686091310) (lf 16174686383) (lf 16174686383)) (node (lf 14564384921) (lf 11811971120) (lf 14564384921) (lf 14564384921)) (lf 3277077)) (node (node (lf 7895918115861830975622) (lf 138546787041308) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 68723570860077) (lf 1117015860944044086) (lf 68723570860077) (lf 68723570860077)) (node (lf 131407277777095) (lf 108861046964236) (lf 131407277777095) (lf 131407277777095)) (lf 3227993)) (node (node (lf 34636696870927) (lf 1008893184392478750) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466154191170060422) (lf 9150593979034708475980) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194637) (lf 120956345647126) (lf 7584194637) (lf 7584194637)) (lf 86870478536732))) (node (node (node (lf 188423) (lf 1008908580038639674) (lf 188423) (lf 188423)) (node (lf 12550791339) (lf 1008923970718318636) (lf 12550791339) (lf 12550791339)) (node (lf 1761491) (lf 1130488178395004942) (lf 1761491) (lf 1761491)) (node (lf 13872496543863466033208) (lf 104465953177656) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 96217938911371) (lf 1135043454465704056) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685090981) (lf 9298167915131978907694) (lf 12685090981) (lf 12685090981)) (node (lf 15101305037) (lf 16845930564) (lf 15101305037) (lf 15101305037)) (lf 3227941)) (node (node (lf 14563877015) (lf 113255738097692) (lf 14563877015) (lf 14563877015)) (node (lf 4228309039) (lf 8486421110491804434490) (lf 4228309039) (lf 4228309039)) (node (lf 66528037642313) (lf 828740400520101902) (lf 66528037642313) (lf 66528037642313)) (lf 3359079)) (node (node (lf 53328528793629) (lf 918821191442595870) (lf 53328528793629) (lf 53328528793629)) (node (lf 1777865) (lf 9298194954321929224270) (lf 1777865) (lf 1777865)) (node (lf 925807) (lf 792718200034033690) (lf 925807) (lf 925807)) (lf 86870478651422))) (node (node (node (lf 1253511) (lf 1135019265344110668) (lf 1253511) (lf 1253511)) (node (lf 34637904994319) (lf 1035953265466703916) (lf 34637904994319) (lf 34637904994319)) (node (lf 118761350267028) (lf 124804904779802) (lf 118761350267028) (lf 118761350267028)) (node (lf 1711436585663037500) (lf 14765506622) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 11879456911) (lf 102258474057756) (lf 11879456911) (lf 11879456911)) (node (lf 93696104730989123407855638) (lf 1135009369000722486) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 712783) (lf 666609712812425228) (lf 712783) (lf 712783)) (lf 3260721)) (node (node (lf 102265185853586) (lf 138546787336220) (lf 102265185853586) (lf 102265185853586)) (node (lf 12752191664) (lf 9298122885732774887482) (lf 12752191664) (lf 12752191664)) (node (lf 9150666052579048063176) (lf 6789077440436839301140) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3457393)) (node (node (lf 12013887651) (lf 1080950779504443422) (lf 12013887651) (lf 12013887651)) (node (lf 14832738507) (lf 9150621006130030886998) (lf 14832738507) (lf 14832738507)) (node (lf 1657386792662171752) (lf 127553684439066) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 95666437472300)))) (node (node (node (node (lf 548875) (lf 963865986695086126) (lf 548875) (lf 548875)) (node (lf 1384489) (lf 1116988373152940076) (lf 1384489) (lf 1384489)) (node (lf 16040714383) (lf 8855464099248444571744) (lf 16040714383) (lf 16040714383)) (node (lf 2023635) (lf 96768029491236) (lf 2023635) (lf 2023635))) (node (node (lf 11476770955) (lf 1080981567373705302) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 7600896323561772761134) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1108003719927611542) (lf 1044959919126413348) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3326217)) (node (node (lf 1243008891726479364) (lf 1116988373152940060) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105016045559963) (lf 1080981565829988406) (lf 105016045559963) (lf 105016045559963)) (node (lf 130307766132933) (lf 990882087370522636) (lf 130307766132933) (lf 130307766132933)) (lf 3227973)) (node (node (lf 18144022454287) (lf 1008893184392396830) (lf 18144022454287) (lf 18144022454287)) (node (lf 98531217785703672605851654) (lf 9298276008120105762874) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1958115) (lf 104463537258516) (lf 1958115) (lf 1958115)) (lf 3473789))) (node (node (node (lf 1597587) (lf 125353251864630) (lf 1597587) (lf 1597587)) (node (lf 12416524453) (lf 1008908577555300396) (lf 12416524453) (lf 12416524453)) (node (lf 16175079625) (lf 1022401787203895308) (lf 16175079625) (lf 16175079625)) (node (lf 974951) (lf 14765309990) (lf 974951) (lf 974951))) (node (node (lf 81000834017453136398098436) (lf 1135030259721961477) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1466419) (lf 9150548926545760272430) (lf 1466419) (lf 1466419)) (node (lf 136903762043033) (lf 1022435875017654328) (lf 136903762043033) (lf 136903762043033)) (lf 3211543)) (node (node (lf 1677910037) (lf 102260621656092) (lf 1677910037) (lf 1677910037)) (node (lf 1548475) (lf 1117018059967332406) (lf 1548475) (lf 1548475)) (node (lf 9076870068535266394310) (lf 127552744914956) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3391835)) (node (node (lf 2080563215) (lf 1116979577059983390) (lf 2080563215) (lf 2080563215)) (node (lf 5973286983) (lf 8265105228598277226574) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 990883187553255446) (lf 7315693613) (lf 7315693613)) (lf 102263507337244))) (node (node (node (lf 1237127) (lf 1035930177937129530) (lf 1237127) (lf 1237127)) (node (lf 837765199679471754) (lf 1135024762163740716) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14430134419) (lf 16845488142) (lf 14430134419) (lf 14430134419)) (node (lf 136904835801273) (lf 14765457464) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 6420178585566483398790) (lf 86865042718748) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 103366442500260) (lf 8855473078959908634670) (lf 103366442500260) (lf 103366442500260)) (node (lf 6510305367) (lf 1044959922616074328) (lf 6510305367) (lf 6510305367)) (lf 3260711)) (node (node (lf 972878684850667668) (lf 1135020364117164060) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819325087) (lf 7896134307331279798330) (lf 12819325087) (lf 12819325087)) (node (lf 136904835916005) (lf 90169483231246) (lf 136904835916005) (lf 136904835916005)) (lf 3539303)) (node (node (lf 87046200935750735069642768) (lf 7896134291938117009438) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 6107537483) (lf 1008923970718351446) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 10335027226) (lf 7449927727) (lf 7449927727)) (lf 837756401169678366))) (node (node (node (lf 1253509) (lf 113258758094926) (lf 1253509) (lf 1253509)) (node (lf 105015240155307) (lf 1117019159478976556) (lf 105015240155307) (lf 105015240155307)) (node (lf 5973401671) (lf 138003474497562) (lf 5973401671) (lf 5973401671)) (node (lf 139104999932092) (lf 14765555780) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1450129) (lf 6040158236) (lf 1450129) (lf 1450129)) (node (lf 11511308765289750265880) (lf 1008918473160097846) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510288929) (lf 990873291277369356) (lf 6510288929) (lf 6510288929)) (lf 3473719)) (node (node (lf 18143888236565) (lf 1117015860944044060) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 1080966172667232314) (lf 13356277955) (lf 13356277955)) (node (lf 9150666052579047833768) (lf 6936669407425293664276) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391859)) (node (node (lf 10773096719422698307588) (lf 8855446048566051340318) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14832738501) (lf 9298276023513268551766) (lf 14832738501) (lf 14832738501)) (node (lf 16175177905) (lf 11140382752) (lf 16175177905) (lf 16175177905)) (lf 112159112134700)))) (node (node (node (node (lf 1138821) (lf 1008901983103090734) (lf 1138821) (lf 1138821)) (node (lf 7046766631) (lf 113254932594732) (lf 7046766631) (lf 7046766631)) (node (lf 16174932173) (lf 9150666047623862812768) (lf 16174932173) (lf 16174932173)) (node (lf 1859795) (lf 108862657576996) (lf 1859795) (lf 1859795))) (node (node (lf 13624270987) (lf 123154228576346) (lf 13624270987) (lf 13624270987)) (node (lf 26941189365777) (lf 8486340039101441851438) (lf 26941189365777) (lf 26941189365777)) (node (lf 66526963769369) (lf 1130506871703568422) (lf 66526963769369) (lf 66526963769369)) (lf 3162383)) (node (node (lf 1237015) (lf 113254932594716) (lf 1237015) (lf 1237015)) (node (lf 105015911211163) (lf 125351037190198) (lf 105015911211163) (lf 105015911211163)) (node (lf 8707908163813707907236) (lf 6936768482219049484300) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227975)) (node (node (lf 34636831121431) (lf 783713202621235230) (lf 34636831121431) (lf 34636831121431)) (node (lf 127007486189767) (lf 8265105227498765598796) (lf 127007486189767) (lf 127007486189767)) (node (lf 1859787) (lf 14765162516) (lf 1859787) (lf 1859787)) (lf 3383707))) (node (node (node (lf 172037) (lf 136347495350279) (lf 172037) (lf 172037)) (node (lf 15637881001) (lf 1116994970222805036) (lf 15637881001) (lf 15637881001)) (node (lf 1080977173958426768) (lf 1022418279878557708) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16712130791) (lf 104465416306736) (lf 16712130791) (lf 16712130791))) (node (node (lf 112159850864772) (lf 1080989263820882020) (lf 112159850864772) (lf 112159850864772)) (node (lf 1466515) (lf 1035923578652672046) (lf 1466515) (lf 1466515)) (node (lf 16711885001) (lf 16845832248) (lf 16711885001) (lf 16711885001)) (lf 3326231)) (node (node (lf 2214797333) (lf 1135009369000722460) (lf 2214797333) (lf 2214797333)) (node (lf 1564735) (lf 1117024657037197366) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 6789077437138304417806) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291)) (node (node (lf 105014032031895) (lf 7896044219945569435678) (lf 105014032031895) (lf 105014032031895)) (node (lf 7047159881) (lf 1008919572671840334) (lf 7047159881) (lf 7047159881)) (node (lf 16175177957) (lf 101165136543766) (lf 16175177957) (lf 16175177957)) (lf 9060433948))) (node (node (node (lf 204807) (lf 1116994970222804999) (lf 204807) (lf 204807)) (node (lf 59927477723149) (lf 131948912263212) (lf 59927477723149) (lf 59927477723149)) (node (lf 14832787653) (lf 124809334915092) (lf 14832787653) (lf 14832787653)) (node (lf 1121531562716496056) (lf 108864268189756) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1187857) (lf 86867458637852) (lf 1187857) (lf 1187857)) (node (lf 103366442385556) (lf 9298276001523035996206) (lf 103366442385556) (lf 103366442385556)) (node (lf 794711) (lf 2056412) (lf 794711) (lf 794711)) (lf 3522861)) (node (node (lf 50031738740763) (lf 1080981565829988380) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819341497) (lf 8855364999165921312826) (lf 12819341497) (lf 12819341497)) (node (lf 136904835915977) (lf 103363622961166) (lf 136904835915977) (lf 136904835915977)) (lf 3441003)) (node (node (lf 10625756950164750401552) (lf 9298086841542593069086) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 13758980235) (lf 1135024762163773526) (lf 13758980235) (lf 13758980235)) (node (lf 16175194343) (lf 96767358402586) (lf 16175194343) (lf 16175194343)) (lf 963857187447488519))) (node (node (node (lf 1384593) (lf 1080977169192976462) (lf 1384593) (lf 1384593)) (node (lf 105015240155279) (lf 1135043453861691436) (lf 105015240155279) (lf 105015240155279)) (node (lf 119311441748167) (lf 124806918242336) (lf 119311441748167) (lf 119311441748167)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371))) (node (node (lf 3422740499) (lf 136347495268380) (lf 3422740499) (lf 3422740499)) (node (lf 1515673) (lf 1135019264605519926) (lf 1515673) (lf 1515673)) (node (lf 827491) (lf 82472767504396) (lf 827491) (lf 827491)) (lf 3277113)) (node (node (lf 33537051025429) (lf 1117018059967332380) (lf 33537051025429) (lf 33537051025429)) (node (lf 11953832472922519257092) (lf 8486511182484352008250) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 892971) (lf 828743699054985236) (lf 892971) (lf 892971)) (lf 3252619)) (node (node (lf 1368103) (lf 9150611968144450551838) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 1117015860944044122) (lf 14832738445) (lf 14832738445)) (node (lf 958563) (lf 11811553312) (lf 958563) (lf 958563)) (lf 123151745122309)))) (node (node (node (node (lf 1138823) (lf 1135002772535476270) (lf 1138823) (lf 1138823)) (node (lf 3825606697) (lf 125351036895276) (lf 3825606697) (lf 3825606697)) (node (lf 16175079631) (lf 9150666049822886068324) (lf 16175079631) (lf 16175079631)) (node (lf 8389599349) (lf 96768163708966) (lf 8389599349) (lf 8389599349))) (node (node (lf 1155085) (lf 138547391594586) (lf 1155085) (lf 1155085)) (node (lf 11215841098488869093392) (lf 8265060175009817395246) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12691900407449987383320) (lf 11140882470) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326223)) (node (node (lf 84023517546408279848181766) (lf 125351036895260) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9224218816401005428890) (lf 138546787336246) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731273252903) (lf 103363488743436) (lf 57731273252903) (lf 57731273252903)) (lf 3490125)) (node (node (lf 4228128799) (lf 918821190502891550) (lf 4228128799) (lf 4228128799)) (node (lf 127008023044291) (lf 1080976068271882316) (lf 127008023044291) (lf 127008023044291)) (node (lf 1663147) (lf 990876590483390486) (lf 1663147) (lf 1663147)) (lf 3506559))) (node (node (node (lf 1220741) (lf 927843786745823290) (lf 1220741) (lf 1220741)) (node (lf 3959808043) (lf 1117004865827602476) (lf 3959808043) (lf 3959808043)) (node (lf 1728595) (lf 124809334849548) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 14765391920) (lf 2039929) (lf 2039929))) (node (node (lf 81605370723237347941498886) (lf 1135033558995271782) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416606357) (lf 8412724199592309817390) (lf 12416606357) (lf 12416606357)) (node (lf 9150593986187843141784) (lf 15235252284) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 3211553)) (node (node (lf 5972959257) (lf 1080976068271767580) (lf 5972959257) (lf 5972959257)) (node (lf 34638576082975) (lf 7896125300132025040954) (lf 34638576082975) (lf 34638576082975)) (node (lf 66528037642343) (lf 7010456380421731205134) (lf 66528037642343) (lf 66528037642343)) (lf 3514795)) (node (node (lf 104464276209814) (lf 8855274911780210950174) (lf 104464276209814) (lf 104464276209814)) (node (lf 15638012103) (lf 1135020364117262414) (lf 15638012103) (lf 15638012103)) (node (lf 15906676941) (lf 108861718052886) (lf 15906676941) (lf 15906676941)) (lf 138546786828293))) (node (node (node (lf 598033) (lf 112159112249420) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 1035951066443415596) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564237461) (lf 1022425977131155478) (lf 14564237461) (lf 14564237461)) (node (lf 208915598835820) (lf 127555966140476) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 2214731789) (lf 1080950779503951900) (lf 2214731789) (lf 2214731789)) (node (lf 34638307680295) (lf 1008908577555300406) (lf 34638307680295) (lf 34638307680295)) (node (lf 6107619407) (lf 6124958620587021942796) (lf 6107619407) (lf 6107619407)) (lf 3522863)) (node (node (lf 102815008776339) (lf 125351037190172) (lf 102815008776339) (lf 102815008776339)) (node (lf 104466222612656) (lf 8265105217603160948794) (lf 104466222612656) (lf 104466222612656)) (node (lf 136904835899593) (lf 118756785979406) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 11476967587) (lf 9150548917749667250206) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 9150593984532266614870) (lf 1679437) (lf 1679437)) (node (lf 16040911023) (lf 104463939911706) (lf 16040911023) (lf 16040911023)) (lf 1008893186875850782))) (node (node (node (lf 1646761) (lf 117656670388310) (lf 1646761) (lf 1646761)) (node (lf 96218744414351) (lf 95663551856686) (lf 96218744414351) (lf 96218744414351)) (node (lf 135804250415255) (lf 16846127136) (lf 135804250415255) (lf 135804250415255)) (lf 3514795)) (node (node (lf 10403111059) (lf 918829986595848220) (lf 10403111059) (lf 10403111059)) (node (lf 1531963) (lf 1026933971449659446) (lf 1531963) (lf 1531963)) (node (lf 1876195) (lf 6936669403027247153164) (lf 1876195) (lf 1876195)) (lf 3440955)) (node (node (lf 33537319477261) (lf 1135033558256893980) (lf 33537319477261) (lf 33537319477261)) (node (lf 13758931139) (lf 8486529196882861523002) (lf 13758931139) (lf 13758931139)) (node (lf 811051) (lf 9932374036) (lf 811051) (lf 811051)) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 9150666011339979096094) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8707854107422429315212) (lf 1117018059967332442) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 12751192096) (lf 974931) (lf 974931)) (lf 131950321729580))))))
set_option maxRecDepth 524288 in
private def p25029 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16dc289475580a21d527c7c5ab0c463c0233bc67700293e360678095012f025c2d04f8b88b638fa7c4cd63031e379a7c3ce411c7a19047194f858b320934125861d089f113422780329f0716642cb809d1ded3e062e68522880f03a42048f8086e3101c1b883a49f03025c0684f7f8ab219427becf7d09ba134c4f54f7d97f213944f94f7b80a6121a25ecf7109793de66eb81711a313dde31c86549eeb18e4252865495a7174c2e68ad29e8f00ac1ed8f469ee7111c2334f7189b23dbe2698bbe897b2f142718bf887870ef41e18372897712ec25e4da782de05ec68044af895e121a6a5cdcd1b4e06846a54f6d803e00840b24f6b85f20b5a7b4c7e90fce0ce43f54f6789f2173c31a8f668f13188c11f86fb86821bea39dc4f10e761e227b3c1f90a451bee2e987948d071a0c37d4f658c4616ac33048b18a0222c236ac7690da9319e0ba8c669aeb371c6ba81751a093d8e6bf81751a1522c62a9863711613d8614982689ebf35fc76bcd0b02ea373a6e4c5d70be51e563308ed70f291c863b487209a0f33fc68381751b9133fe0b7817b19fd3ace1828eb30df511de23b861c9eab00fc0208f549ebb08fc19c83049eb71b743804f5984223272458c5d70a61227e45884d3113d3d5e31c8f2f895619423fcc5db054e17ca289c4ff0ab2144a2cec59d0ff23cba7aac2f905a53d4e3f884e30fe91fe62f887f89927129424247f9807e010c3098f5119261fd426987f8992700f40208c928e8b1da43a24c939956324c1298c449ea312cc2334f4f8b9a1482344c7770d12018a791c0631e4607ba7a6c7430efe1e3279cc14501013cae139820691031c8c356c7830d5912f625e80808edf1e2c3b786089013319416e8ca28b3b3cbc79588810c16202432a85f10b3a3aaa408cf390d6116766698cab0c26182c2ce8591009e0134028805318ca313c651828b199a122c132847310213d2e39286a38f0a1a8a440c431085a133466b4809901210c421184a5175d202632785f10aca2022435c86b09c62202404c4b901021644026859d00a20a2c0278cb7195631946278ca305ba09944044f4981e2046a5d7cf4909a613842718bae9e933d245db84e7179d3d2626b84d917593cd60a381249d973cd45fc46919d961a427a3c3a708213d1621880809e870cf41a38a9c9e633cc45734f4194b6138c5214f3f8f361bb63bf86ec8ee31dfc3b886088e4f1ddc3934f3d8d7a1a5e3c186969e771c9c79cc7770d812ed679c8bb517ad3ce627084e7177d3cde3c286909e6b13845f04f33867a3cc61a08a8a9e5f182c796c2f90ca53cae30585631e530f1c3284f278d221e143574f2589a62f42791c6c50d0d1bae37e86ea8d17018c34587288d8f1ddc3634f2181d202020b4c14d0101059e0b4802702cd2ed62718bb49e3f0aac15480809e3b176c1464edb8cb63b6a78dc0ef01013ac60aa8eb08e0b1c2c382474d8ed21d32770c5831dc21c0276fc33d1dbd1e563ca86fb0cea18041824f199d421e1a39dc78b0e7519b62dc866c9e2f0f140404f158d863c4e34580629e231b0437ac7770de93c3e118856e8df31ce437c4f0d8a5615b2341c6830da51d663ac85828cfb19f43c44f0b8cba091c1a6831c8e7b091c2d0472d8f2e1cb233fc67f0e793c2607f81649e0f03fc096448d85d60a4c1af44498892112c0194487891a183c2434f058ba618cc1a386749e070f6c1ec80329e03197c36f8eff8c5e173433a452589f2149277ec5010bba0e8431d85368eab140428282068ea71a0c3a985828db3160c13487550f161b62333c6670b061e1c3cb87528e6b19fc39a472f8f161cba1ebc3d707aa00ca77dc02f02c93be63a5879a9def140c28280328e3b1da438e4ef58b520f34779c0a707c53bc634187950ce93bbe2f48eed8f121e2c3b14eeb9cfe1d82774c5c70ce9363e6ff8d8f02f63482773c0cd048e0d4c14646df9dae1e52340c6810dbd1d2e3bf874a9dcb08ec14c82689dc7160c3998ee18ed21d6276fc2b106093b7611f82b106193b6e264866a9db31cb476bc7970f0d1b763b486dc9dab08142ef82089da70bc403186f70d171d7c3454ed186de0e92767c051044e09cc1024ecd8d463b2e3c286be9d93037c0e64ec785660c62762c03f02920202761c52b077e3ae2760c1dd03e93afe029837107a60e8a75ec5dd07a6168275cc0511d713aee0288229010100060068001043607ba75cc20900620e9a75bc053077e0202058c03d01611b163c286c49d6b089402881dd0411082e02882270415001e00780070002018c1c686850e271e0c3894425884a0202759c6830f0e199a758c30b1d5f181c2624ead8cb616f43364eab85f60bf40404ea9879202023b6cea90cce1e1c34186fb0eda0c142bf86089d5315d42bb8609060a1dc43bf86fe9d4f12cc27a475b8e3e160c33f875a9d4b134c6004ea38bc21042750c7970df53a7e1588633061a10e67458674886710cc03c84389d3b0334146425f8b6a097a74dc65d06620d3c336858d06313a6615982d49d2f13fc2894e958d621ddc34d4e93864a08f41844e9185f20b42747c157061919be32d866e9d1b13fc1c3851a9d171e6437ec78b0df9097e053825e9d13196c3364e878ba608ec33a8e858b061e643c587549d070ac41854e818572082273fc7970f2915a611f823d141d159e2b3807f0ad1) (q (ReplayFast.packedGroup 6 0x177c14443fd82c63f8c06743ed87fa0fb42d0507d8572092c18f46cb82160bb4354c6f90d51143e35686cb023207ec0c58261019d0fc628783f1071141ee06f8035008e03c434290798d4641ca83bc02d005205aa83ac17b015d41ce0bd810aa0e303cc0b7810aa0df1c6c35b506d80f612fa835ce3b0806354a834c0ef0879419e03a84bea0cb0fdc21e506381da10ea830c119002207ea1d4c3bf0751417e3078464a0bb11d46e0505b8a762f9a82cc07f00ee10ea82bc53b06f14156327856ea0a703fc79a50358b4a40d2828c3b10d11413e17a835e8d930fa41fc85a085df086c01c804702663c4a0ffc2370796193c2b8405d83b6016c02e86d10df21b240ff82ef0a7a07c2229c4530c39413620680d2a09700ac059468f8e9a1a3a7decfbd094210d2824c1050c39411e078810aa08b0894102504388fa04a2820c08d016540fe04280bd01563cdc34c50178216405c08d40bf810a02fa81ec09902d540ee04580e501a140e62fe8605206f19d4745ce8b060940d6777865e9e2f010c78b503389a62aa2818c44908cd40be26b84e117e140b62b986749e9b3d34285502b81ea0462814c0890179326e6648c9b0a3e333a813c44f09114096308861b0911408e39c879a9e4b076c0f74bd99e4a2f62810c3491359407e195901d8b66199280dc6df0cc9406636f8662a02f1a8c3575015811a0592809c0e5016d404630f86628d2b1a54353500f879e0f92806cf130e52126a805c5b10cc9402607f8126a00f07ac1ba851aa00b177431d83a10a5d400e1e58570a0030cd47444a3d8b6228f27ffc2b31f0a3b1a188c3110c393ff678185a08f17129422386391eea122430e82fd0f153fee2558ff09ff314e47b34ff78b66197a7fac5d3159d3fce31b8fee9fc70d347f14ff18c723fbe17c86549fdb050c0924a3d8b6628f27f5cef91ecd3fa6159831a9fcf093418e4fe58a7214c27f1c2471f853f8630187569e2b3c540e64fdf8c3e3d1a7eec2b1060d3f6e0a3812a9fb3111c2324fd780ea10f27eac2b305a13f4e18781669fa317842d04fcf856618727e6c7990cfa197a7e5c5ab0c46197a7e4c24b1f8f09342244fc5811e02c20c2c6bb03093f0e1978ec69f83153c7954f97869a3e5a7dfc6df0cc13ef61b783a29f7708ac2b84fb9888e118a7dbc18d1b75030e12480c30519122e092848a9f6b08ac10249ad935a139458d4fb386ee1c240314fb18b7a19aa7d7c2f90cb10e162df83851d2d3eb612382909f570bac1674fa98b7a3a5a7d3c093019d1dee33e877a8ccf0f343334fa59f3e19427d1c0ff1f4305140924f9f846e15aa7cec6210a7a19127cdc2370add3e66146828f048a08227cbc24706313e567058e050c8237e27c6c5b30cc13e06356867a9e9f131c1c384470942118a7a4c09301a10a9615282a301013d1e2d8865e9e5716fc1c38e969dcb0cc47564edd9e320c22758c0e901a917062e08e889d3f1704265866a8ccf08fc194866699ff35340cb8d3a8f2f08d42b5478b82020492374c0ff02490a8634386e90541124e24986428f0b08fc1864783846a15ba3bfc0e701a91df60268f8c8eef007c7a34775879e3ac23b9c33d1d3d1da627c8f808ecf05f467f475f808e3d223aec4f91e9d1d660288f2a8ea3172c772474786723b72285c4f70a15148627c852083e300e40f841ef807207ba1bcc03b06f10dde01d837686f700ec1bd40ad806a02b2054c035015102ae01a80aa815f00d4057411d808e047208dc0470235047e023811e8233011c08c410d806e043205dc045017502fe02280be817b011405e40c1808a03020fec04903f907fe02481fe83f701240fd4111806e04421bec03b06f9043e01b810e821700dc085438f80960e3a1c8c04b07210e36025838c8727012c1c9452389f2148a3a0c78b0e811cfe3cb87468cf31d7c33c46cf8ebe1b3a34ac75f0d291b9e3af86e68d3b1d7c34e47198ebe1c6238bc7770ea11c3e3bb870e8d9b1ddc36646b18eee1ac2352c7770d491c2e3bb87168de31c2c37846d78e161b5a38fc73f0e3d1aee39f86ba8eaf1da43ac47438ed21d9a39cc77f0ef91c463bf87428e131c24388472b8e121caa38dc7090e351ba639c86e88da31ce436846c98e721b22386c7850e1919de3c186768d971e0c36546098eea1822347c7730c11160e3ae85828d1b1d5c2c140638d1e018a343c68d00c51a1634380628cf71a1403140158cf6005233cc6790029143627b850c86e3014c1b843c38a060f0a79ac04f1e69167632d859c8cdb196c3364ed580a23b527c9c0eb01613b460298ed09dcf17847734f07809e3c1a763c65d1d8d3b061128ec09d8708ac7614f91811a02c2102c0510409081e028820684130144104420d80a208321d3c053074d0e9602983a48747014c1d143a980a60ea20fac04103e93a060288e808643197419040b5807a02d20f4c50503d10dce281837281a7013406945378a0214da093c04f024d04a60278128825b013c096412b809e04aa06ac04d01a9033e02680ce81a3013406840b3807a02ca05bc03d016d049602781248a2b13fc28a451989fe146229ac5010a6914ce28085328a631404298452f8a0214ba1c4c04307110c6632e83188637197418d431d8cba0c7218fc65d063d145e27f85168a3713fc28d46718cb619c2335c65b0cd5101e02684068a27) (ReplayFast.packedGroup 6 0x42c76681cca25f0fcc21a4087810e02aa896c23701010bc608c82f122571be435a51298b161042893c08501b202f2892c559224716dc2f94f11839a3c4417851218d7e075a88fc0ff0251447607d81bb024d41460259050a23700640108080a233005c00f80808d531aa40885117808e063478a5115801602aa889c6390c6e0e9a7d9c04b06da3eca888c2370ad9443e0cc90cca0e304dc8384091811e02442d0510d8a220e22874c03721d10e3e1b6851f071d442e0dc8fa6a213051c804510791a6138c46b5105888e123a204c409081e1682881c3ad06da0e341bbc3770e1a1c5213dc61f0cc109c6138827b0b414406239811aa1ff03b41f48091016543f6079810aa1f7094c05650f980f601f4295856e9e77073c79d8498a1ef1a1c37c82ec9e97042c7a58498a1eb00ac06941f18422076c0f850f3888e129423340058e323c4c002838c90f7038c43d50f1812a09c40694ea981de3aa2877c03b07663c4a3b3c76719ca05cc675507581be41d2876c4ef199d43ae0498ef69eb304e40854c8f825e03c408c4c8999123d6464750e99e261a9c08550e781ca022c06750e59e26190437b82f2a0b7021c0544be389fe14045f5905b17c5438e074808b21c30fdc0594c89843a085c6444f2383b63c8a86fc68521bb1a8c0884f0d8116034a4bac97519b13a962d18ea492eb13fc28089749103046c440849892eb3c344ba90db8a7e150c4b950d98d2e02ea86bc6bd0d5a046286ad0d3181a150c60850d38a7a14fc60750d1804e02ca867c40d07494336098811aa197012c0238c5ea0cb183430b848892f733646688641196925d627f850112f614f44ba50439e6e02a23d4c7a90f56020279fc3ef1e530f041c44f0d89fe1404384c977130214ec4be406380c61c241be4ec3878203b41f9843c9d731bf41834c3f987e05ec62b48bd81da419243dc6892191215e0768434906f18341e48f288f47310c0bd8c588d570f242f8868b81de10ea296c5c70c4e19d224fc4e109a62d7a24dcb5d09ae2da2157c3bf1e19002602380091a750436345849880b316142c6828c80af051c8214009809235440258d5d022e313c626849b001211f42408d5f055e07941598057041208ac1148d631aaa190441b8857117a18cc19e82e91e7e3bfa02bc04b1aba002423e887b1a9900260248d5100963574004849f028a051c75c8d551abe14ac3208d628013002402b849f022a016469987250d46043224fc7a3009235440258d5d189e3134296405980ae01640a38d4d1abe13bc24f449b8f4601246a8804b1aba002402b8c4f189a18fc8658d33021a1aac395849b1d8614b40a281470cb1126e0258d5d00ae0164236847d0936357a865c0fb028604a4861c481057e3dd23d1c7a3009635741de83b900fa119c223844b02511e8e03e804b1aba313c62680fb0f46355415f90c28f47012c6ae83bd00fe01f403c87a29e1b08ac786452d825200bc841852d074d1e8e0248d51009635746278c4d0f46082401681e52187120409447a39abe01246a8804b1aba013c6278c4d0a5614b48618d632106190409487a307320202240c4810906187243dc04b1aba313462784832106120430e846d1abe13bc0248d510012015402b83a10a56430c6b1887b0c8235540a28125057a0afc0c58d571a6607540be86bf0d46042a43dc05500ae016424e887b0e4e13ac864c6c103a93ae603e807b1d71431e1148208a18b03ec0a18128a18714ac2968650a183089c11a8534a17f0ae412583189f6b14dc7da852ea123146c1188e969f5703bc1b2490d8bde17b42d041c5809e01340e2490189c2241216fd091120e0b7c4868fab083e240285ec6330ce942ee31d8ffea173140431d8f2ea16f119c1fd8464a16716e4854c3331d113cbe223861c9db33b64262490b8cbe1dee3bd8642921342a42f348ff8f1e1d0c2f342df920a424448390a312221694484865f2122241c3c7878d0f0e1d3473f84e1120623fc21f860f2166242c3178eff05be14e429f8f2f121d42ce2e39091120e428c48884e1120642cc3c787430b4a401429c85e691ff424448390b30b8e428c48887871cfe138448185a5094242d448584f91dfe13d426388ff079e1d4c11c90aea16b0e8431d8484a1673eac48042df921213e43b4877105be23ea858c5430c853af62808ebca15f0cdc7e150ad8cea15f418250ab8c8a42a639c8764a14f18ec2974edb8b723b6a852c4c90cdd427e175836692134244483909f1212188c48890a38992427284fd09f122216f48488edb120d427e84f8904a143153c32b509f8c3e243c17c8f7509c2240a84ec3350cdd426e29c82930bd142661c385129d4b171c31385431d4a19d27e3c61b20fa3f1c18f4fab89c624123a2c79d0f361d14286c7390a1a19140f58faaa12f184416750958b4a1992849d0950f39282e19186649413424c2d286650cbe0cac30f8a0f141a12cc7f88a0909c2282a3a0c7410ec51dae36b876a8a1714ec28550958e8617a2849c5a50cca424419584d3141542462698904a11f169432f508d89a62a4a819c4d72065422e1c384689fff19747ff4ea59dd6179a3a7cea518211bc67b381f90e9e1bc41745089886610f407484108207040408186490c39421e06d818f0399421609490838206040430e508181160394058469f8e361a7a83fc2450406))) (q (ReplayFast.packedGroup 6 0x47e474b837522b515e62eb92048aeb1dbc2ba857923ca197a7a5c5c71e953b161198ec4a43f01d4156521d87360dca90dcfe3156548661a391eaa42f0c941825215847a10e2172c1f90dfe1bb417251c989c2291a0e9c53f0c5a1d2c39c852305b219120e8c0cd2391016e0e8805b03a50a263c7878d0e9a1ce41445213a10604b28e4c5e1200a0e84751917507a60a341e482a720d10a268e482d90a4509161228288a4231fe4143822b1f3148162db9204a41f171c8be50a986663b1c2c690a8a37708f41e691baa05b07e4291476f8ede1dc43cc878d205948368b6816aa41714042b38cd8a4130d0429650378682174c11f9036a40f0a6484952058a9a17ca901c2a7050d480606681c2a3ff204408f425b83d6096a778c5d31de147f62db8e96a05b40b432f51fb8a7a1da28fcc949200a25aa37dc327047a16cc37d4edd89c2276a331cedd0cc547de2a18c0ca3eb0ca4331448d8a7e472424685e8a3e7089c15651f19cb2397c3208e4285830b0430e51ef808200fc16a5195828646528f6c3a10c7617747da4e858b9a3a1236cc4f90b9e07e436c4bcf89d22f3a292c1f90a4947ae2e98674a3d3171c2d28fbea3cf174c8f2cef10f0d40e637f91e48c1340e430487710e0a47963cd90aca07315fc81c4bb78b8e3efa4e9c9d309d613945db51e3838606fc04980d2a3c3355c0ce8dfca033406433a49d393c6138c4e9473d8bb61cf28efc4e316a5477604280d9015921c62718870a3b738246cb817b1a5947666ab81af1b710c4e18985a0a37f45b48df4cf9830233e23adc75b22b5475e02180410a350a261018288893b0ecc24e51d58c6e14ba333c5b10baa199a8e9c6c70d26416a367c05100a614da0fdc1fb0d9e1aca8dbc5c5236d47461e783e2a39f296460191cd83f21d42103c1dd040d148e2e2853f0c52148a8e5cf3d039d472629f86290c89434603a90d0a38f1d2c7b35153a2a61d828e2c6290a41470e0538d1ca38313142c08308a37f41240b547418e82179a7f2c6dd0e8609a42f481f71fc946f684081c084bb029c2da825c9b17362c68e817b1bf546ee2da87569a8f06046fd4d379a6e368c0d78d469a6f06640ce8d369a6335940d78d30a37317242f551b78a7e17a28dac543184946ce4fe89b103f2266a8d8c7430bd546be1e784c4a35b024405951ab81d602da6f9c5cb0bd1345e68b8df29df700ac77d4dd586a6465a6e3cdc702f2341268bcd1702e237528d4c053073e00ca771cee30989469e0768f90a34b1cfc3b051a3809e01340e151a1a12215bc74b519f819a07028cec24706a60c828cdc3cf0b061d5c38287330ee9466668f8ddd2137023405a46ef847e0ac40fc82e504d21b743774531828a049a144c5df0512426c2985197848e3b1a8cac0fb024d10ae2be8674884b10ac212402d805a41f2849c5c70b4614b42a19092805b00a401681649d5f174c11f83410eae1c043998eaf061942ae85585e8a047408c29646d78dae1e4a7dfcfbf0ce93d162178f44a31f0d441b25185846a46128bec5a5231d3d2e2d28f4aa2cf08d48b35079826e41e27d9c3ad1f65001602580048d9704e43654f858cba3e1221cc63308711aae1db917c893f0eec355449b893e126a83dc13120f5421e09e90869fdb03ec7f646f18c6a1bc27dec3c11f7940e62bc9038860b0ac418250bd8b8e42f28c9c1390221462609c90fca1f7038487d438f876a0e3a880c135220141ce09b9072a07f036481f5055846e41527cec6291f3945a60a39188a27308c489c43f187920fc28a8c3bf22d144de1999150a063044c818511d82864472886c3c5221943c611591369e4b084479240bf81b202fa51ec22d03e923f62d28a3c8ed318bc3b4475f825e1d7a3aec62f0eb91d66113875885bf0b7c47e4f0d81ce43c2004c045001103960728f0c86e30eec1b84ed187723b42760c0411d8146462f080cd052110e619e84391dbd0c1611e833d06093a1627c8e851dfd463e7e690bca2cb0adc8b24f4b9f7e42f209dc13b1e9546362b98577206d05a61198168a097412c1c4518b846a15c28c4c47f0251461e07680b6a30b3c7c2b75139878a44e28c1c1b51e9114d631d8534a3033a5c0fa409781ce034c8788096a2ff12ac243517d844645ee0a08688a2f303ac7c8517781ce3e9a8bac5950b3e10428b9c6911d91459e2f890691d1a15c2355c6ab0742459a8b8c0ed07ee4102373c6e70d8545be07480d29d5308d4754516d813602642d0516b81de08d42f882aca2d3149c20583a4a2cf17c43c1513f81da44fa8b2c2b50065458e01881f4a08b0774822516181d210d28afc5d907a645762dd85a08dd716c41e783e085d30ac417486eb06093f3e32e8fcea2b70f341f051599dda17aa8abc60f0ca9455628185010c2e1834242906787760e92147c07920cd0a1e1478595050d454e27c85c50ea519c62de8670a2a33b1c2c68670a29f154c32c514d864e24c2285c5a30a15452e1538f1ca29308fc3b95047825e411a24ecf130e521272824c1072091451e04291469d1b16fc746514781b202aa8a2c3b51e25450e1de8080a22f04c488b50d3a1a61d3a8a0c3bb081a0e8a89fc3f3016544f678986c3039d438607690e0a063009c0108019005a40c289dd06f072144e6288856ca26f14ac104513582ea021a899c3bf074d435e86b81cca263) (q (ReplayFast.packedGroup 6 0x3c480b442b8c7648da1c4c4c31831097e1b7838880b30cf4316825f00b213b421585811dfe13042698f7109ae3df4602923b17ad160612f805908561e6437e84d3244915de2d385ea8aeb171c2f344fd81be3c5227dc4d312cd130e2698c08898348642698abc885748fc2c9832911de134c02c430d89a6258a0e8c6e70399043e2ec8ffc80b3016419e810f0a5a1e6437e825f03a2299490b897083a3043c02c833d0c3e10ac7a5415b826a22020acc46308ca0e0c3a34059867a043c1f284c1067a043c29687990dfa1e742e3825f0562016447c823d0b521dcc747815b02b207443ab83cf07a2250c20a894e83a3097c3df87c309f613f40e84059867a14b43cc86fd04be016415892170dda14b43cc86fd02aa0c342c085770e5e1e6c39c879d0e863d0426284e1087e17e452784e5094242d44c98a7106a21232260c33d021e0f94087825f244d0f9630f920e83a319dc35e805b1905043e0e8810f247e0ca42c988f483a3043c0e883e5247e10ae194859311e10f96158862d067a187c215923f0652164c21488e883a3043c91f83290b2623ba087c25f021e306412f8c09130629d40aa823d0ee613842e685d117da308c91e8bca821f097c304810f12e2097c532815522922b1c11e877309c213942e685d117c227cc60a923b1789043e304825f00b20f94304825f067a18b40e884c10f3a1e6437e92170aea485c087923287cb23e40aa91491422463c272899283a3097c02c833d056208f40e8918f07ca1e6437e92171d1e238a1f2c33d1dfe138c27084e513c2275c91e89fc83a30f9411e80591222055419284e10ee6330455881d1154d0f9631682b1206e48648a483250f3a1e6c4bc84f70c4216bc3b884c307c9182637f825f14b5130633a8eff0ba2130415386088dff097c37f87990dfa488a37fc25f00b218b490c8abd231e27ac17f92288c1315e420f8bc68aeb10a44a144c1883e2a9a215cf470aea13043c38e7f1d4210aa2c9c327247d15ee2c983fe87cb174c11f875684bf0f94269857b067a097c02c90a50c123a944b4460987ca01642e090a50af624f412f85a7067a14b43ce87430e3a171c2de84e112a61dbc2f3457b87ca0cf412f852d0f321bf402c84d3242e3a948528ead14b90f9619e825f0a5a1e743a1871d0b8e016485285c107ca257449d85a70bce3a9429c853f12be25842de8e9706ea456c4a3900509ae25421f2c33d04be15ec75283e48af7016475643e587ca0cf412f852d0f3a1d0c2e380590b822e742d385e70a7214fc5fd84d91edd0f9619e825f0a5a1e6437e921700b24294528425f80b2429433683e504be134c4b6425f87ca0164852866d0b82134c5d2825f181e29842d68621056218b419e84d3047a0c9427186ff087213843048bc1092217345ee843f216a304212fc0590b8242943368ba50b7a097c53043e580b219b481c8ead17f9097e11e9217064a16d405384390e0215ec38e86d507ca401c12f503980b219b42e08b9f12c6295c2d6823d242e0c9405384390e0215ec7eec71d07c53dbe5dc900509ae2f42629c62121611bfe310862d047a485c19280a708721c0437f857b0e3a1b5439c83e504be142432147c581c63c523e0c04f02423d123a3c1150101043e2e887c50f7e1f0c3e0833d056208f48dd830d1d1e13dc27c84fb09fa056c0ac897912fe19e42bc86c30d4e0aa47a2805b021e045462946ed94b61d1c50840598646016491f83350dda134c52d46ed8646016491f862d056240dc2768335047a10e42e685d109ae134c7b78f7d17ae2af491d8c0483a32b4c8f682b52171016619a83230c5a48fc02c81d085cf0edc34441d186460ac481b8ac714ca08f421c85cd0ba230545e28bf91efa13841a881d117c1055e2748bd680b30b9c191923f0c5a0ac481b833500b2296c376815702a2055448890d913251bb619a8323247e0b9c02c8a5b05620cf4183870509c21e842968eff1fba111c25090b514e101661738323247e0cd411e84390b9a016437684e509c227f491e89e080b30c8c11e84390b9a171c2e182e7247e0cd437684e11fba111c25090b515a6308c0668351054e01649084fdd883e2fb2376c323247e0cd420f923485cf0c8c316923f066a0b9c19e8a430ba219d43cc86fd1fb90b9e191833d056218b481c86ed247e0cd411e84390b8e17342e88aa717962efc5e384e5176a275c22384a10c76122408b82e705d6490e153835106cd3f7619183051fba23e2920c4890c763b4291fc62d0c3e3b7a91ec447094242d291dc35103a148e60aa91aea46f0e84247523594b63024917c23d245d48ce20f894e9fbb0cf47ee830502aa296a8fcd1f909c2139c4a351f992a2138c4a24aa78ba62a9a76fc2b1067a46343308edf23f148c66c68d7f02e605fc6b9904119e148be2e384388b17162c2c985f2830b061438146838d060972916c1791a152a9e2e88aa6885710ac186522b86d23b3c1b1522992ce062c0a981671bba0c9452d518f854e463a913c33d0a5a1e6437e922594b6488e90b8966a293174c8a4522189d62efa5b1cb6f09c22d8a902c249018e0a3286cc351233d1b8631d848881430f3477a91b90bce0f8c1108539014a0284853829f07161b8486c8404891b171424651f9a31a3efa76fc7870afa3a8476f474782aa1d1a853c5df214d1dbe2d385390a7e) (ReplayFast.packedGroup 6 0x42b62808505218d3286650851f199541d666c8cc50a123242839c15f02c23bda7fec3cb1ff9315662a8c5182f605c46284fff846e309a7fec2351825319e79b907498ab319c62a4c37994a32341298c369f13086c10f8c8a9f03183432a43a78a02140c23e83a69eb73244654825318853c8627f850514793be600590729d2719541e587969d1703fc8754e83878e10ea613c3c91825307e2c685950be5306e8f78ffe982f037c09b817b0399301e1e38f2097ef37b468582531bed2fae6218c5902f632125e4c3b51f012ea62528650974f16c430f853f11fe3d1a2b1c5630aca0202422c585225121065d38849108a138425088409217187c4854ba789a621125c5cf891c152dfe2a991d487470ef402b847d005e0e8a59bcb3709ae13845fa4b3797ba134c5e94ad5809e014c247487990f221dc0194ac784ae02a2539c2bf217127fe02991429303134c26e89e8915b0acc5bf4185864a029c0c28e928737301c269839b13fe139460347358b9e22b21cdc57d07362602381c327047a0d042b9c5d30f290e6e5398c0707362e2c56a8c2709c62f242b98415175115ce3818735064a2b1c91c86730ae52b561928c0702aa3a7c5d480a7066a4662563c23d064a48e42da860323350e6e7f1839a94c70cc4852439b8736309c461c34f2151230611982ac8737301c531862309c6307c5e482b3118623041a7832f1f862dfc85f859f049a3f240af84e100662fac1cd838106e5298e56a8b371e0a1e6433e8ff714e51dbe11e876e92df3bfc77c87688e3f0eec1d346d985260a1a2bec57d17ed0b9631a82e48afb1b6460d8a6312de15f438f8e9f158e2e9a5bdc3db01921042593c7870cc91b66531896f164e1b645bd81550b660c9c11e8c171d051db630185f70bfa18143b64c178e0a1e4c3324c138a0213fc2b64bdf8b6247425e3cf5d0f0d1e563ca8bc70bf63a2a5e3c6750bea1e52562c32706091e7e19e90bc8afb1b645bd8bc7158a305c3cf857d1dd119862d28660978718cc8564ac594c62fdc4888c1b0db22dec4b78703864e16cc11e87030f2205544f8c6610bf60c2a456c339098607e47ad82688db31b6419782b323ae0c6a114d045040a08a416748ab846207d236ccbf723c6298c45688ab09ca138c27089f117862f7c0af91e51d3e2e9c2da83cf088e2c9c198866d069e305c85f8f031ffa37547e18c13158a08e414c86d8a3cb13944f8896f09c22f7c2718bc323c6298c60d832b23ca399c1878e5ca3cb306c8f184cd07a6111c7fe8c130b9a18bc8f2896f203e298a8f1cfe3158a0d1c59351d7869e27c42728bf68afb18cc59345738c0e17e42be85731d6546ee0df80930385463e020803f05a542ee15991ef217544b64db8059134542c602c8b068c5726e402c89a48423012410844938c56124a7a5c5c91e95421e3b1867d1e8d41862eb8fb4849f077c1275055865e059a81cc32f069e0d8a691c32f063d343e69185091a1d408e71c85091c1d405e702817f1a51401e02c8aec9ffb17741d0842b036a10427b8c6271ee13f4602c8af8966b2cd43a94fcd8a7a1d727d8c4d716cd3e763c7878d0e9a1ce48fd82d91f393df657d805916a13dc68118c529edf13645a84aeb95f210545754f5d9cfe3c12714c1f91c513d2e2a185e69e832dcc791c059163d2cd602c8b349e33016453f4b0596b601645824b39971a016459c4af780b22bda770c34b068e233a76fc325144d3b6e02c89269d1f01644d84d4793863f8c4cd4c8389a62592610c3271dbd30562718b1c98232a2419e8a9a97af138c4ea4bc7867a2c9a4fdc53b13f52f167828b10974b03cc5c4c13722612e1e3198ede93cb13744f24b8580b22c5a5bfc32f0635242e31485a50a7e242a5bbc99b0532264a5b6c34915c92d86775867496ab24bc5a3c05912352b8e29f853b18412a5e259865494670ef41d349bd81fe05b6049816c909f0f2489647538ea6213a426c0cd1d46106c1d3475396da1d4c2708b608ea71d4c2718b6c8ea721344de8753174926f65e28b54909b213476d8ba4909b2db45bb8b85146616a4264884c8ea72e145c485a50ea5213e4de84e516d921363a98b85178e3ec427a8b7f092212ac5c3862718a6150c48447538ea60cdc5c28b89178e21348be8ae2909b21345c4475397122f5c54b8753109b187c6084753978e2134427865f0f0e1cb45b684e316aa03342f0841521b2070c5a3815102420f3c26286030ea608e4146841b05492f5e5c48bd718233fec5c34bd797ae3c145714bd78c3e3f325e5c447094a12225e3cbc70b8e2e125e3cb6d0ba22d5420f8b7789a62dda5e2c41f174b2ddc2698b6c8423084479146cd8d621b348304b9d810a02ea563c3cf0b6a3bca553c0b52136093418f4a71848e3f42001c15b0006043252dcecd0221293e07890e88eaf0f3c3ab46eb8e3a1baa4fec4ff24151cf632e873c92f305ec6a3495f82e6421a4a1c3cb20a924462dc90008e8b18843a248818a9a3caa3b8d1e301ce070a172c2b105ca130a39bcee10985034e094802701a51cc61e384348aff1cc439b87710e0a15fc18546e780fa1b9a3e1c17b207d1efe11683688edf0a4c12e475b82a243623a3c5bd23ad02862e480a08dff033475146ed879a1d6a373c075086d182619491f51e32130a2c9d083024916061ba85391f51130e1588f5c8983)))) (q (q (ReplayFast.packedGroup 6 0x1b8c2b8801b0916005c3bc85710926187c21f864520220c9c0374645891615c4313803f00861e3439c86430c8a124417584670c36463a21fc61f0ada189c01f804309c63d1c270878d0f0e21a439c872d0c861244233843f235e1d6c3ea448b802e15b42b88041008614e428c87810dca107c245478189c6138444388690a86107c446456d807e010c2b647798fea1de400b84e3083e1fc23bcc0170082010c03880730ef214642b787f509c613843f8923d0fe51de63fa87ff0ff613843f9803f0086124c2b8877909223dca3bcc5430b8e16b4313890918a51b8e85180168ae3005c01f8043113a1384448856d888e12842334493802e0a7e14f84c7187a1054245cc4118990a7e14f84a110e10a7e01f804310be13847b9885c802f005c2b8882900b201be7f18842803720e402c8fe310b1005e436806f00e6005c2b884d3003612fc22384910c42189c14f86430f021de43a68e7f09162294280863b105601647e7884689173bfc3ae876909ca0cdc1c581f71f261f7a14fc5390a7a4014452401b807e010c2708f731105005e00d806d00e6005c14f88b8802f006c0368073002e0a7c4514017803601b40398017053f435c21e401d8c4e00fc021861f1fbe1e3439c86430926124423384470033134c43f4017853e006c038807310c21b8c00e856d0ff600f400c8017091622ec33688990f720cc4053884b02d635ba245c62700de006430f8fdf0f1a1ce4321849309b212444438875088e18ec1d0923b09151b8e036807308790a7e00d806d00e614e421e801d8086010428c88a311720a9c26c887509ba20bc3f080591dce212a00dc29f0ae214e40208e8d116a006c81a80411d1a1b9200dc5390032005c00d801d0dc6150c2718879206b16ec3fc48b58ae214e40208e8d082e1b94270889f110e22dc802853f1169227e29c85430a7a2234802874e8dcb226c2a18898853f0a7c20b886c8dc7138c43a429f853e15c62be84d311390a7e020807100e63a342b8829f1152134c44d429f8082387401e8d2f1d3e227c2e3862707be098430f908f206a1e3412980e104320a7c39c86e50dc619143638f37000202b286bc041008643362db851a9af335e41ff4f6b866a3daa69ac1a51a6941be30784689af30f4c21d4d6f82aa340a675cceb1af205c46b74f93819a45d48c8474790961d1c42c4f3f905e1d1c41c4ef78b5616cc3fd4edb895613d2438c85d09c2217a436c871112e1364436487189a621c2626c87f09ce21b2620c4e109c621a261ec03f00861284235486f8b4a3c023eac4e50fa91f6e3ed84e509d621ba3edc7d309c61f723eac7db09c21f5261dc0e723e5097e1dc825e9873057c15d919c986b03a41dd840d21ea0e92619c18d0262435a408c8110399115622a861c930b3b6c4c24c2da00a1d4a614c92d0e37138449746b9864224c233cc92b09c624ba190c4d3125d076e1fb84cc82bb32041ba861708cd0156642801580be320406f80db2416313461487970eaa310461a9225187a0db428f8015185a015461780f5031a05741c8906f219905769128475187901566409225187a0db479f8c2b033211d489d875e802b037c626920b0f2e310406d8c290eaa30d49128c3d0a3e01540268e8b0029015664084ff0a0201040ae88b4802b313406f920b01b630a43aa8c350f2e31049128c3d0a3e0134640860d0c2e166430c84ff0a0230bc00a803f0286015461c831f0ea60c0c61d81bb223a12146038193045a27d40aec5091865015600a803f1dee313406f920b01b630a43aa8c350f2e31049128c3d0a3e32047908c330a120d6461785990c3213fc2808c3b064206443a989f5018e0d04564401581be3134617920b01b630a43aa8c350f2e31049128c3d0a3e035c64085990c3213fc2808f211866142400a921918760c843a9833d1655005662680df2416036c6148755186a30cc0ed8c810f2e310461580f302de489461e851f06da015402f803b004e020c7c98c3b0322005433c871b0d720e3c1c884df02b93e4e30c81bb1f420b4a626c0db1f263132912c40d2447140428190669f273e4c9055219837609dc067479787921e5a908c36d071907ee0fd8118a417038c6545121a0e21a8c35f805a9917083c110821d19153be679b86a31df202aa0ebc0e303ad1a5606f90710d2a021a885c3b11e25331608886a3224132066628c8119a9322e27f850503ea322a636c0e72215021e0b8808698af31b40b78c569def013c77b51fb827e04c46304c998096012464c4caf827a32ba86ac91900b224b23c4d0d50af9130609784c08b5f16bc1938788a3eb100426c89d2a3cb32844454a4f825e293a3cbc4ff0a021e5a8bdc3af22f51e5e2f88796a3c7251c270894498bf478c237847118bd478e664847518c10e9e1de83a6a3af052c1e384bea1ab13fc28090d49def03ec77b50cf8776433a8e8c0ed07ee02da79fc04d1e7d1c7e28085030e3d1d5611382750ea9464e35f86a32325442e13b910aa33306d47d34f9381163e4a8a1c2551e49074607181d1053d44a61158c26a1d714f429d839a9ddb17a477686609d27183427f85011d26194a863c5010a0a089c1044f3f807e1414281809301fa00ca63cc6bd03991bbe27f8505147a0b3a31ac6350b9e0ce43774c7398e631e2640c4ff0a063cfa639cc730a3e3202650cca119b1) (q (ReplayFast.packedGroup 6 0x1d0428548aba3621e72454c07d1fad2296118823705a5228e2708bf8913f1294250857c913b17342e38ff490170b3c15a82048d9b03c47ac41fb865e202a006c2130d9a1a6c05d800b001a07ea44dc19705b6047a44cc0f508e21ee244bc0d923961ffa1b0c361112308b4167488d877610348b048879d5a196c17c8fef0ca6114422e861d05ae0ad445546078c0e0c1a331c1550cc5220e1e78ed91e8d089606281c2840f0894103487f89de38f243cce95224d21de14c8df290eb0e040898032806300c4438c44906e521b616e881290d318e42558f7e886f03b421b4865811a058a431c0eb0559208e210841b0fc1158625586390ca219542af856105fa218c210882290c745fc210807090c3108420d885f8fc23dd242ec035007616c48074017802e301a42cc0171d15215600b90728ac7005c2b14851802e27fa0acc01702b1043e00b810e8f83005c3e0484f802e46a2212c0170849212e00b8f44908f005c8b24169802e05a2421c017230920fe00b8ea8907b005c7e44839802e3f1a41ac017204d113e00b844e854b005c1524833802e3e12417c0171f0512ee00b84ba9057005c78f4829802e3c0a1ebc01707ad112600b8448904f005c75d4823802e3ada019c0170065020600b808084230eb4108481f9452290c19488ea87bb30441a3834115c9026e04d83dc903b16ac3108fcb1f3a3c0240dc6170c1e184c9094819802e0f1c78d41ad99fe06b40cd8da8823304cc08c47e98b661fa22b6c13d0ad9205606f8ef8902703d4619480f809645ea405c2b31835084601c8210900f168c7a548038cba29c2172c33905c91f9e07987e690030eb490840cb87b6032a13ac27518751136226921c8fff03645ce47fb8792459a3fac03b1f651fce2d3915a83671fcc6ff81b31a991fce0cf819d1ab1198e19486628fe32f1c7a347ef831e34e23f5c447094a1192323c13f027a191a3f4c23d064e27c23f3c1771eb115562aa8dc88fc3005c75547df880e0354068843b086a02542ed915c8f7b005c42747b9831a046a3dacd1b1a5e190469447198d3a1c6405e800f07191ebe1b683ad06f51e060ce81ce8ef300d406c867a8e8f44fc870846a8e6b111c31c8c928dff197415990b8891f01e403b856e86a703342f083531f59080e00b85e10c760e8429b86ff16f6080c781844f0246123a37dc4e709d62762043c0df010d1b9601b803519cd191631c8ba88c3716a411d829904b116be6c6817b1a3d15ce015802f02d515b60b8818f1d911466074904c887f024c0b54333934e0cf44dd429f836e3e8a01fc171007d032e12480cb013901ce00b807283c3005c07780739d5205a43294071802e013c79c406f82ea4622036c2db191d010e168822d008307840fa403f806a037c88b403d82f605bc67e4019847e1cd200bc01700e6010c2e98019007e010419a87b905ae0bac01e862700da20cc79f87e90c42168c2a18299215501b6039804300320d1c02c88510fd6481c3a3403d802e1ee432280430ba6200441a885500de485200bc29f007a01cc00b806d008201c41568e0e853f006403988c5053e010a01ec01900e62314021803d053f0a64401403d8032010c01e83331a32200c11d8255053e010a199c06d00e6005c03882ac80e724440398323003200fc02082d71d3220e417c885900b2231a039c911008601cc11d829f8ba600643dc883908722162039c01900e619b440140738032200c19180430ba60ccc3f5823f08721fa2021c019002e207c4888043002e006440f881b0b8e1f9c14f833300e50a7e00b87e71036171c021803f00823a64039c807242a202a021c019002e207c01f804106463a64403880b00b2191440e401d868215ca00cc0190f0e39fc14f8017003a10fc40a401d803a005c2698812803b00643c38e7f1e0a134c4144019808600fc039801d1f96423c30f851921e60a7c00c45198082219474688b880e70a7c00e85e500da01cc1ef843c887f3c14415429f853e10fc00e85a50a3213843da87f50656199228cc56d007e010c7a386650c3e0c8c448861b23dd10fe3c38e7f0ada1464782843f104d146600b880f09c2204a21fcf05087d0076372801d0ada1bea00ec6e50ef20e6c2d78041008622a400e85390a32136445b84d7113e21da3bcc6e5007e010c87986fb911a138444d461b8c363d42372c01721ae1ee437287bd0fcd1b962d790d70f7216c42e986e50ff6212c11d87de8dcb435c3dc87790c461bec372832b0f5d1b9631186fb1eca1e1c73f8f05104516be2d787e10dca1fba2ebc5d716fd1de600b87b90f020c8c3bc8ef70fce3da42b9c23f0ae51e0601f804105ae1e043f447e18b5e1ffa3c0c2f90f0116be00b80410b5e206c4318e8d116e188c37d87b910a116be86b80170f7216bc3dec8191016201c31186e28b5f435c2d985d3047616bc20b87bd0fbf0d043eac3270f291ef641f84e3108516be43085af10791ee601f8041065e3a623c0c03f0082200402c87791d321faa3bcc32f0fd51d6e2e3834922f91b9620b8f528dc718cc61045e98b8e17a2322c03f00823daa2b8c047149d124e31b85530ca1122e0b8816f19e1005e00b803f0086124c7a8861b1eaa005a00cc48b0031124e2458017008600fc87980198032220a245c4d709c2225a21fc4e1105101be19287bc80370a3476a8286802f) (ReplayFast.packedGroup 6 0x34d669a8d4b1a8606546d04da7a04639026b6c3c70879352e0c7818d1a7533ae0738072988334046fb47ef99d631043f78d4a99cf339c7044d1d9b2e38240b78de49a0336140b78dd699f3150c47049fb93f63f1a674c13319f12a9e1598aa682f305e46748d1d02e2376a674c1731a0100f66b6803d02e233a26cfc5870b2e0ffa020c04105a10dfe1eb837f10e1362e85f831b1d01010602082d69ae3211c1684d6ba17e00ca67cc2dd001933be15a82d299d731046cf4ce79b4e35c40b88cee8ecf1d9c6758ce719f235aa6b6c03d1ad9315610f87f498a301fc836473b95c63eb42d2873b0cc930be62a8c3118573144615816f185d071e0e389f488ab0b0c22a4d09846a3042680c17f1a0105e66fd8d0902f237326bed049061e48326b3ce071a5605fc72d49799ace25e46be4d679b1605fc0be8cee92f325e468447098bca1c226b2cd671ac91c2686d8708838f071c7d64f1182de2e92787d11f038521c643880329d9b3b348384c1d828e447a571cae3236a30726d1c13d1e2135de1e58f0e99db00dc01d803519d935966d18d65026635da4fdc53b0a862cca4fbc8150d7d27d64fd89f70a7e27d27e3cb311656242c5974e2185b60b8471049fb8a8627ea6f5c08918f135660238d589acf04dc6b34509826247fc0e6437d8432087c6f540af876a14241be80ae9b5b02140ca8ec91e361afc14c9042817f021401a8689017e1a4c14c80a88ef3035c21e4063807214241da8062817f1de434b80be9ab3012c0248dac8a1f143c379470f80a2089c040437d86fa1a4a0d6c1ad1ab237fc0ca8dba86fb1c3c1be4fb5806e437a7b5c2231ed53eb67d6857c9b4704e409b812f1b453ece6558ca90c3930460268c109a8b01440404d059aa640fc68c4ce199c2351406c8d049acf04f40988d669f5b14fc8fb4cc5826e33125c0c22d04660b4a3f4c5a50bd61d8c37e867d1eca19843fe861f0fd22e02670c0df01b63382776c3cb097d2d862d2861f1dd90f162e38575161a2d8212fc3c506de097c2a783a49af335e421e4f4d9eca188c7a64fa585ba43da7cec21f0d5304e435482f28773014c1dc80809f3304dc0e64a6f8a8614ec53740af84a602ba66ec0dd01c2337208ec0f1023905160a2911e9f0b37140ca8d6298f302f434b8c789f0736647aa8dc494b704dc52d8c169eff012c8854f6b876e4392133c2671e353da645481249eb303b421e4f55897e11b426043bd877a11f47a9c147097d3d2e26984d91e8b3df45de436185ea0d8279fc33d068229fa79dc1bb1fd93ce60db8fec9e3f0b1430e42139c46084c7194ecf83ba3b3a059c6c901653c6e0e68f3d017526164c289369e0704bc16d806d1df344ac1764e819fce00ca6cdcb1d0736473c55d476799d605fc3b34d3da17e0d3c0164d079dce3e5c101835305463a02673c17702f2339a675cd0719d50036132800c9a6b34f40d48d349a7b34f40d78d9a9def086c10f8e0e9da3134c4a84c83990615f21bfc37f0065233676e87528b031384529433f8ace0efc76891a08677160419f833b11f516064668339119d0f862d387430e3a0f842c085e68fab08f43ea4bc39d4239fc158833d17851c0e2d98702887308f419384389dbb3fac7824ed9888e128c2334ebb81fa405200bc04d002d3ade1e090689d57024c04c828c9d530edc09f84ef02193a56288916322193a2e1f991869be703b41e0912e9b9304fc79d4d6f87be1a523dec0e9009a05343de4d418a223b02298c0ff0a6134e6078910e9a1b01ec90f4b4f89c62d3a67fc4e111dd324e49c84e1127531361828a4a9753138458d4a078bc22ea245ac8b5140d15ae19a856a9883045c6a5818d032a350261ec90913e130ee2708a5092a7254c270895c95672aac2708ab2986703345d74c21a2ae119a586c6330c5e18c45864b9d86a22e72608c0e70101301e6c48d7f1ae633c46c18d6902e221b25fcd1bb02d52f3e053898a830b134c50d41538686054c0e38184979708fc21c47339fba1cca5e3c051045602025d4c0cd1f312e76152836696ff134c4774b7b8b8e18cc2f58eeb1dd12b9629c8644872b18e41d083951f4929c607481b91f4e0d340b34a6d8842106c0404a6b84be1cd2534ca3114d22f3c4f14a6989ca3b72533d10709ca13ac4a348878cde1bec5d684e913a119be27084e509c6273a2b5c2f90cde3a242c388870c220b4422e86590c6e3ab4488909704620f242b54a5d868e0b7a199c3430665294e497833d1235293e12a85090ff9292626b8a2a80f301e403f82ac948b18e45e54a4385f20d8a520c5c7116f0c9445b4a3b867a2bf2518c4dd09ae134c4ec4a07940e0d1c5094a1f807600e401a8d0c940b281454a834715bd28161a0833d150127fe5a184d3168127c68e48a509213135c2698a4491d7274c8fa84d309ba2742463d119223605aa462c91d1173134c48d48b7847a16d48cd42818502101c2d048b586820cf450248618c76140479782b51f691ff645b87fd116a297452984e3148213844308a48916f22dc5298a6b143e01645188a6314da22e451d84c709c2292445dc4a109e922e630f8a1f0b62138c7a38a4109c21e34524923d14ce3c040e9841f14d122de52e88b589a6294a3a0c1f505ea1efa2e7c17d1a150c6e15d815f063514962e785248e2303f40b2450d8c421c44286450ba1d6))) (q (q (ReplayFast.packedGroup 6 0x34922b8c0e30262179445e83df07de15c486f8cf08ae3088407181310ebe15c435683b50d7a3b2469250df839a435e35e86bf0d5a3cdc88a811a9e4f35b407481bc9be304c40e64dcd826203d4408811a9b3f1d7c79391348f7303d43dc43f99362270c91789928423079476a403f99aa084401f83cb094a17940768ec320c63d641fc8cf98796129c8b14943a1be435a335c4471fa627dc1b3863b1285084601f84a50422179442284470cd611fc4fb8fed211635b406b915b1be119ae108905522c111a64ae826688ab335c22a403f894a11a401f8211094617948318f59200a3cac80a915b1b9911a601f84a3094a08442f280ed20c63d646cf90051e56469c88b403f807e08442348fed23b511a6252803f077a08442f2866b12163fb4234490b8bca1244741900512ba242a234c03f094e084466e86e922ae37c201fc21120aa1294108846908be39bc73e8e091b8638fc6968de5076a088401f4469894e128c68e81a508d23cac67c51658c3e3efa80ac0ff202919ae74f84330cd635b28b1d10b178e3bf28b0d119034a099a67cc8db19f23e0a234c3c70bca3d646b691db01d211a2422c567200641641158efc8cd719ac074884492bb1374272895c9217238448588e2838f071c39d490b921623723c0c0db0f01408e0af90229e9b16ac7a64899827e226244dc131113521de2d488768f7304c43dc46fb89c61bea40ac17b102926f60da89bc823b04bc08e4e9584623a5242cc04d10b111361ec844c8143169c0504fe58b963f92001c135000507861e381e0974f17145d3515d990e064c638515b9c12064c6f251579ac238240c78de4a25f0c3c1b34eeb9bde36c40ca8d5093ef0c440b3426791ae134c46c421184220b2413347bd9c06440c70042678422099c2f284a5088e062c3de8e8301d235b480283df211642041f4d1db0e1234bc7058d9913ee305a133c21107d208448ed818b06ae099a6a5c401200a1c247758d2e87d3469c1f4456d8386468c07f803284cf33747338d2d1b2e382471f82671ac111a666e8d4a84cf04dc13343e986ae0702108c4690ada08441f44de999ae335422a43e9894617940768f5907d2418c6cf81bd08fe11f46f48d790822163c7974d9f811602c26c3ce9f016d11a62f2856d088e3b0c23448e79b0e365c8c98e4e8adb15b410885e511ce35b4219806501d206f423f80fb08fa20bc22a8d798b22166c20848e7878e15b410885e5094a117c4738e83018a35e42df84470bca44641b381bb0856159c3848e7c91cf15b422f88e70422367c0de847f08a9239e2c4859b07fd15b610884a3031617941b3856d087a035c6f8456d99ce129425184a7088e062c2f283df2116239c2b681bb0856159c50fc7091f05239e2f28e830ad921e66fb8d191b0a1a546eb469191ee239c02c88e48adb33746f28e091b2e35847278d2d226a1a442b64211842206e41b34211a34e0842129c0fd065e05aa108c21104a641ac66e845f059a287c07e80090802062c0e1830f02d6020c66b8cd51b8638246b08e4f1c7e39bc22a8131017a087c23d869b0d120eb473a4253842241ac2008878842341ac66e912f038603f4187816b005215cc16182cd08be128c1a88cd71b86382471f8d2d1cde386c85c813104a60e941068e75042238ba43cc18b08da34b46cb8d611b8621e43af506b836e0d9a6a5ce091a9638fa682d06b1a0907460e681d10d7a087c34b8d1b0ffe355289fce371b660b6c719513b9b6613046c2512fa3b636ba741c0e91d0544ae23f81c2862319741884d879f32073409e8d868d3b1a743af511d8ebe1ab435e8f988d3b1abc3598f370d3a40be8ee82990ffd36be6d784d909a6251a133c08504cd36be4a484e312b90b6616d82d91b5d3bae81f8d6298ab36246c88c551b2537c66cb8e091a3a2e946f24de98c2a186422a437d86fa37a410d8df097b340bc5ec45e99dd23bac2f44b9b973613845cb503da18a06f2768d169037932f64a984d71da10d4e1488353207931be65e817318dd446e8bc89788af7168c2d487fc863b3f1418e41a58af6373c0d28da8a233382469681711bc9445e69a8dcca2170f2c8d08566a20f0be41b450f5a2f234d2872c3cb0f05437e0ce81991a75436e06f80aa8af7064c2bd50d79b5206bc6a64a6f94de1ff27e4c2810ef916be2d78dfc9ebf3d7c245c48b1f9235ca855ccf702f635a2670c21b042a383266eccdd19c141ce0bf817d19e141b627984329a97352c6e14e6b876a0ec4735504d826e04f46c4457b83323682229c58f08a615ea824c1c7209234ba7c2cf851c1541260bd8d98a087036c06f8ce2a06b38fc1328e2e8af71874228857aa04f05ec68c400d9bee35347fa8da9001a37ba811c161057200ca807d17906cd3fd66fc8da905ba37ba7f5c8e1119e01644684fe783c608126bac16f02fa377201ec03d1ae93b5e61785a107ea339a66ec0e319b9301e6038fdd1dad3f7e0ba81771a3d3f766038fd782de3f260bd8d029f8f34bc6cc8e0b0d2a379a2c2c131027a36da2bdc5850af53c0e6c18e2b1c463c0c6d84fb785c20b747234e819b7636c416c8db69cb70be41674e079c1239740b98de49bf702dc3b3407381d601ca6edc1970347373c6d481a31bfd37364fa8e7c832f37346ef81971b4137360c88fb69b5b01ac03384be9a9704c46968dad1ac1) (ReplayFast.packedGroup 6 0xadc79a82b5038203241bf41758bca001c1e390690996179400383c720d20fbc1fa88bd0d160d641ae83df01de0c8c24884a5088e129c22e870f22c63f1c77e8f2b0e763eb448587090396070406681c51fba30d40ba847f0246079c30e40bd837e3fd40d289a509a6269a01fc1bf0526065c1fc85a50cca1e3c3a185c70bd500360d48d48800f0cd401f8007001a0f1c22e85e5117a32040e880bd19b2310c64583b5190a318c83d8c58817b17941e388bd190200ec22d858f0b2e11b41d3885921120f7c6548cd91886321462c8ccb00120ed409b81d7017907462f28007078e00fc45e84ff0a020c8c24884a508ba02fc615873b13f902fe27f85010bca1c244fe400d8bca00fc003845b0b0e1404252910a800f00fc2f2800703a20034110803e807b2a5402c8a80801b1794003803f08b612940f2863b03fe179401f8007094a129c1088cdd108a3a341e5845b03ca02fc1fa803d0cd618ec14d818b07be117423683671aca0d448828daf208a149c0068d7d215607f46228c5b0d3a313a14dc1b703fe0d9a01ec5e5000e0f2c01f88bd007907962b385bf221500f601e85e5094a001c01f81e504430cd426641e5908a116c2538447079611742df83e70422442c848863b017e07fc31d8cdd06ce05d46d781e50c3900f62f284a5000e129c01f803d08fe0ef4110820920da35e42c942218bca211422d85bf11d6106467c4175988a31c4643915d18b6037c0ba8ba4807b179401f8007007a07461e588bc815f25344958059122d00f60c58007079600fc252845d03a2129c01e8dcf1afe36a47b18f54807b074400384a5079600fc22e85e5037e0d5c1a8803d01c63c9c2f283df015e3f7411590451d1a400a0e8c007007e129422e85e508fe0ef422d81ff03a237dc6e78e031afe37e46858e011ec603cc0258139043e03841d690e883a31794003847f094a00fc22d81ff03a1084622d884507ea424400b403d88ba062c2f2803d0422375c6c28779174907fe0ff82c7057a146c2c48f2e83a300fc22e845b0bca0ef41b381bb06a2337414d822103160f7c8268c551fae074214dc36703760d441de845d0bca0844110cd6d0866123c6bc85dd10c108461ef8878841303a46b641d1a09a3414104829d05360742104cced0012073478a86bf1e6e08441d68d5b041234920f3c3e707de3a0c20483730192079c01942119bc2364c89a8d2684131af435f86971e6e40ba0fed0271b09079660381fd03ca3b5476b40af9aca062c23682091bee342c07080ae841308246d98d191bae037c6e6420981c6084410481cc8423038c6b48da119ee1acc89a42098d7a1ab43af811b21ae03d467241fd84fa3f9a05fcefd08322f1a057cd7f1a16373c6cf8da88023004463481a9189100460c9819d188d001e01f84a50f8600442f287c5099a196c2199005080235b407480d70316116c22383c708ba22f423680af08fe0ef41608007017e2fdc53740af807e1f0c00885e5099a19a432d8433080235b407480d70316116c1e3845d117a11b479381c3061e102c00381fc815b1cec70540118f86062c01f845b094e111c25283c708ba179445e832308da0f7c79584cb015a10ec82c80d7041218ec10881fd002233dc6e28db31b7a319485580af058236aa008c5e5078e22f400842118c760ef429785350b22084422942098bca0c8c01f84a5094e116c3e18f2b099602b4741905907ea0f7c0c58447078e117445e849108da0884245847f077a048c0db83110d3e05ac0148209050e178c8b68c4518b605ec6d7448b878e11742f288bd179207f2110cfc709161cea056c3df03160f1c22e85e5117a12442368401200a088466e8d4b0f7a1cec003847d015908861ef818b078e11742f288bd081a088424581b51793287c056d0ab00230044056448b9f8e122c38447c3894e00fc25283c70bca22f43e18d6d0866035c0748401200a1f146338bc91fa606ca5e4cbc90349319e01f845b094e11744fa846d1c1602fc824847d1f051f1622d8fa909991f0e01f845b088e12941e3845d0bca22f41ef8f2b09961f0c3e288ea979311fc8ae85929217071c7e347c5864612442009005038e1ef47e38f8508fe27da0e3c1c70e111f0e79583df0bca11b4741840d200a0884824890a881711ec20591be83fb07f46d447bd8d26382a372cd390da31ab435e8c168d3b06bc34e469f9c06353420187bc8443179474184010f7902f60bd8c170f8a1afc14e8c66800f02fc0038d191c7638e405e8d52817f34bc73b8e71017a358a003cced1cd6088405f8007026e33c46c88d33017b2004042869f0179001e0048689000e19ec34d8713017a20046ad40bf8012364c69383791aba04dc05f46939a5e36643e18d628ae3062c66d819d033e358c3688e6883af39ac11080e3009633b4828867b0d0a1b0434987130e1a15c46928d9102f6075c05584db000d1b4674180e9081e3f22359cf370d7e305a2b8c36d20ae0e421bccd9302f6349a0fec6e5008e342c6bf8e0b1bee3804097875f044203845e440ad9b0a34640bd913a8023038c09883df0bca22f40088d2f1b3205ec86f401181c604c402385e5117a0fbc67683df044215c43598cf11b220ed434386850cf61b4479b870d0d5a046c0058011002602b487d83790532360429d8ec103fa360a359c131008e1d7c0bd86b3228a)) (q (ReplayFast.packedGroup 6 0xc1e05b91188537057c0eb828f1d3e410474f8b9b187a029c19a8d1e82bf254c18388170536075c6d6828f060e05840af8323069e3e4469e836306ca1cec019844902d213341ea83c285370c440eb830718a20d3c14d81c1028e005a188c30703ae36b442a857d051e2cdc765861f0cc21e3439c8f91062211468eb91da86231244266845108ba16bc18886250c86314c29c8f2b17b10c1e18381d70afa079c194849a8c031384584430783ae0c1c59b8ecb078e12fc0a381bf066e1802183c1d7175e15f40a883c7097e051c0a6830710930d4490043079d962cdc1838ab3066e172c1b3882d852602f22e7d2310302173a183c379060e079a40bc34f11591e5662b8c7c8e1336346fe816f1bb91596318862f17b508467bc8df683d31c2472e41d78ad607a41a8834f0f2a084440982ab052612e425b882b0e1e20b440b81d71091084665e84b904221e542b28851175e17642118417224a461c673845f207a0b3461e8bd91736013405385631a1e34aa428c7950ad6162e22a8bae8acb0f1c1b4864f05f6162c00b903d10a203b43b342118f2a0be425c81e903720f1c1a788730ae6231c2b286530b16444c1088bae90e71e542118bae90a30204428821110e527f66fe8d7510f336343f4c45d1cb918062d286650f0e39fc77490bd0c622c22183c5a50c020c1a3cac1e9069e0d4419b856b197a3b2c24d8ab3166e0ca411f85cb0b4a1e52300c5fb0c022eda183c6650f0e39fc750830716f242f456f42b99e1e07020f4c7e9234607a425c887883d32ebc3f48a1f078e1fa483480ef175e468c40c870f045a27f457181bf2376070c0af840d06fe092c15c81e895c7447c45649fda34627f40df91bb02d6041407e8b8093fb04a4862810113f929be1a38b24943f051c9008d0c93fb2e040404879855220623f4d1a306ce05145d780c5096e1f820a2c1c1028a070a185c7e9212a1e1c7508307061608f443c40dd81ba33a2061ced50185137e5e08bdd09be2fd24fdc6110ca527de5028e5293e315f47d690d29307169480d4873910a139c439421f842a087c70f40d9a08603646a64979877e43e45e3455d80fa01d421d455b8aba156c040492b89de373a485c4170bb2448c79448b184ee0d52325c2a722ed146e325861c834f373c6a681a71bfd122e2f6848a8a2f063c28b42258a5e0894534851b069e44da28dccbd0b822e6c61e849b064a146a112c52f121624ac5348baf069e05844bc8225218a48040e180b114d205840af8d3d116214641bf48b1997a2e6c61e88b1238525e65348161069e32f45d789790162089603a911f044924ae7038cbc921714bc24d8cbd1d960ca472e48f58a861d12473cf3d205122c64a98ecb065627c2409c813114f229c1958329145d229e532832516f921e650e833d145d218602c8b1490b30de41f485431acd21165a1805915dd204e4b8914d11e10cce199881313751fa63f48a6490270d2456f47e9847a2df460c8b290ee7171c3b947bd81de1ef23efc22320a11f1607687bc8f87036c5d247bda30e3f1436444739cf2370c2398e74891717bc245478586821e123d1c93313060c9c47a477986920d0c489475f9cba1cee704817f1a591c26704817d1b2d0cee19d87088e6343544ac47099dc20b7a359c70311d91a7e11680808a171714285469d81b631e2349c1411ed519ae123834d229519a67f786111d21170e1e083bb06e507162d981c48b270c9c3484591969a2bdc5d5446988d2280a2c4c6310c662c222b8cb6909c22d7a29ac42d084e02020efc1df045a4602297ce0909de39e228dcc3d230e470c65e451781b637aa245c0ed2359079e0f38b7c88f303a439844699d1e270a229c4530735115620b84cc88a724cc02c89228817401c5a043f996aa25921f4cb7500b22c821d3c63b20c10de65bc805916490af602c89a6853b247402c893085370d3c0df422181d21f7a059c0ed016508462ec841083ff3d0460541e780b22ca20f2c35506cd075e4588019114d02b626e80ac83a3070c18781bc83972bf40e3c4e3162907162d587fc817f134c58d40ad89a6279a01fc4d316e5001e003803f06460d7466a85e50a023a4c8728491078e22f4834845d1d3e13fc28080bf0f4602b20d4d0ab1b51065e0268cea82eb036c40940c98b4a3bbc84a40bd8b4a456484a403f8bca001c1e390691d3e129c05e803f0192179400383c70d1603bc3878efd22f20d6483484a521ca415479583df0316070c1f480fd065e10fa064c03f08ba179400383c720d20fbc1fa868b01de1c3c77e80bd22f20d641ae8323092211b425290e51e5602b4064818b038e15c2064c5e521ca0f1c8348f2b01de1c3c345840107be124450f90492156070c608840d041e0de478191031f6e27ec73840bd800e17941e390691d3e001c01f917906b20d7405e819723b634b47338e0901be067c47340bd800e051c0278819045a11fc23e90c1107e0f1c01f847922f205442f2868b20d20f4c20083df05260c8c24883f507de117428b84a5015a0c444fb89bd0316104434985c30fd22b8a01fc5e5000e0f1c8348e9f019205d40038359007e052c0d4403f800e0f1c06480ef0e1e0cbc003835d06b202f4191803e835334740df8468819305d4064819788fe1152064c007028e013c40c822d078e0d641ae85e50d1641a423e804f05a6) (ReplayFast.packedGroup 6 0x413c1af82f71e2d1b6e20b91868d07187c84746298c520512331c5f71dc519863c7871d0caf029c5ef4629869e3f0c197903906ca0bdc78682b88c0b4074808900b147d0a362ef828c8bfb13845a042fda4020bf48cf4145828a428c0af431d8b520c741e780a70e6517ee1e788b7064a05e22abcb5709c62dba262c059163505e62fb84c4828b05140bc85568b933b7457345578b922d9a131c26323d509b66fe8d1f02e237720bcc15f02f2051413643978bba0e5c2ab91d48b17130c38287a11e090ce686290850537183c233426d84da178420a80cd06a243649009187234641dc2b980ff0ada20a4755884d054629b414d8143051e363c19e84e116250a3e7918c0a84db09b414780590b1509b6259829b0b1617f41368155229109b619c823f114230142fd8ad3104607e405c865904da14e48e386da8bfb2ac42708abc8bf70ce415888a1180a208c32c85391ece1bc43a481170dfa06f40a887848b172c4c2708b1e851f195c5f7414582f2051420f815e83af1f8432a414582f2057c0eb8b6306520a3c58780590736162c55680cd082a0d440a28b9906ce292c6268293047a1a0a2c5c32909861c043a6888f09660a6c41186591ff22f9217ec0ff02d50bee1a087ae851f0a3c30f839b05f60a6c06685e106a2436420d81c301fe1ddc0b542fb8c620ca414785fb206e138455c428f86522e1c5d441d782be05e40eb85a505f6162c1478b6516ba187c847878f0e3a105459f8a2b079e3bca147c4e116e20bf414785fd0bba1d4a2fec5c7212a1e1c73f8ee909c20cdc56e8f051526436490080ff02d620b475542fb89660bec1958a2b05fb0cac2708a2c853718dc2ee8a970d9e208a0ebc2fd06520a6c27085fd0bc217740eb429b8652100414d87870e5a3a845e18b0715d61dd411e8a188bfb0ca431884e10bfa187c58e833d10a117f62708631065219848f48b870f1e0cdc79f86d52402467c20a80ff02d62bb450d876f1d550bf619484b305f71694210841b212a1e3c3a185750a72196441182fd05f601c402688c70379162e313863116c9148e31485218b8a14fc291852103ee0e2c7c9457f8a7e179a0ebc5a5003a18c455b828f157505e60eb81790afe162c270924305f2138c7e88bb28b17162c2fe4603970a2ffa2c5d24305f2162a2fed2431efa0be45de4179976a05e4331857f8afe13845a7457f90aa2d72262c6030bfa18142bf84c48cc7216427184e117662a8430f823f0682198a42ccf450b17139c451417982be075c0bc88a710b205e625984291306287c0bc8a470682138c5ca858b17a1291e2718aa8943f0ca45508bad172208fc1a085d30eda16c48cd49838966139c4c185b102f2287c2708aa2943f0ca411f834109c22bec5dc82b10c463aca4c1c4e11725230e545805915ad22b636f9010900f189c8f54555810220ac2aa458b8c46162a3bdcaa500b229f22c5c3290b15075e5da877b03ae2ed23f9c23f1d0917262708b7283af21640eb84e70b911ebe19e8a8683af1384273832903ae2bea2e4c4e1177510162e488070fe61ebc202477b8ef62f4c2718bb08ef71dec453cb4f16b9228e8588bd48ef71dec2718b070ce318cc338477b86522be45d6833d0c6605543bd4873960a2f3242cc4e110ab139c5a8485193063ba23bdc5a50b8e3ba47df87990bf63ae23aec3290b4a3ba400e87990cfa2822338c2b106520cf4333cbc3231a2c9a32bc4e11815190e1a385e88c0f0554300c607238116ae81691a510ed16267e1883d1f9d15968d285e68927148c13191b688833cac4b443c38c2219520afccbd0882057c8598441078630f42668b9b014e461c696444182be230c0af844117ba2f84523832b212a1e1c73f84931fc62aaa249cf05161111060af8fe302be1104451832b187511061a7832f09c22acc58a83471ca50c4672c84711b71057e24d815f062215f218ec4412471057e2b5815f093505e62ac8fae82bf3b2c249858902f20c740af856506a216aa249c17902be124c18e45898b1205e418e82a705f20d9a2c4c17902be16242d5857d00b22a043818a1c8b570ca47f985ab15022b042e69215141916ae194801d206e16c42d582b115de426459045cf8a7e2d82147c61f0cc21e3c3c6874d0e7214fc3ae846f0c8505e624d81790afa079c0bc857d0c3e0ca4147430b8f320c1e33e829b865242520bcc8a702f230645be8b290b8e4854532417982f20a6c5bc8b250e9e173490a8a608537126c2e3828f0bf60a6c0aa830a85372c5490a8a50851f2e1c183417985f205e20ebcbc30f0e42520bcc8a702be05e40eb8c1916f22c946078623170d075e0af81790c6e195c29c8ecb0b4a075c3118b7516422f0c59341d78b8e169447f866082f318dc850415f92a618040af81d70ece11740bc41d78c02057c0eb828f0536173a300c32f0b9f075c18ec31d0af9162e3b6866687ab187c3bd901082bf057c48881d7051e3e44228858b02bd0f0e20b8bae863b15c4188c059060f180458a415f82be254a14dc34f0639057e14d88c302bd0a6e0eb815f051e0a6c19185c1060e0c4405b81788623057c0eb829b06460c1c2e0828f08ba37ea183c1d702be0a6c19185c1051e314482083070afa19c48018858860f075c147815f05360c8c2e0904108ba173a14dc1d702be0a3c14d8e9f060e11747af828f1b0d))))) (q (q (q (ReplayFast.packedGroup 6 0x76c09a829082bb05741ae8319058e00540cb829192f60a442be43198f2e0572163c45d00a905760ae8587200105760ae8055002a065c2c785870be6321422e8cd919a213bc3c4415d80aa065c28084ff0ace005422e845522aa2eba02ac05523a20b1c0ae8f21149d0b1e02a8f210c320b4c1ae8054852332142778cd082bb065c7fe815c80ab0a448e88beb00a90a460cb8c270c3222920edc01503b505a607783c702d108760a6801683c31d4c479832712fd01560cb858f0b0e17cc4ba401589da13cc00a879701de0c6402a842f1d8a20ac790868712f6050c14841358596293a02ac2c7063200543cb84f309da1864280850500aa25ec1b1875903c204d483291550286224453641358f2e065c38f84110ca2317c09a8be3199d015618c801501de1e5c2798c8100760b2c0a482331d8a29b41dd8c9122aa1944862805518be32146688cd9043a3aa2163c319002a1e5c27984ed1e420d74343897b0522050c1ac832f058e10bc41542c782861e5c27681970822455420d82a5058d10460cb9195018a25d2148c797032e320401d850100aa419438f90c70ca2317c6448be7093a326a00ac197063210445648369032e0c642088ab30a0600542798587083e488c521858f0be644a464c842f182608c41078ac90d0e45542f284ed05220c3c0b381b7018a165c62f90d4852320bc1484503863210442188429016d10460cb84ff0a02159c8e8850308220da2281c1970a0213fc2b391d1059a1d5218cc4f302b90b1e1ee8cc28523185c30684890f2a0154640803b0a02140c166913310d6432c62f867b021a1ab463d8c610f7231aa0f0c1e10446085c64a41e19962085464e4197858e28cc0cb86190ddd065e5198233106e05341758293058e065c306858f0b32186428080ef078e42b40f0801706b60c6414888410f5a1ea431a87ba949f320427f8cbf19b2310c5278c9094a30f1c27990689467441c163c2c719a910461658754858f20dc22e860d058e10441638a328033208445f8019107528ce0cb863f0c1a185c30c8fb318b23e7465a475599020dd427f8ae2858f14042818837094a28cc32782c7032e32041ba84ff215a328483a89728ca319443aa8c98905f03ec3068617009e431441792250909005600a8c7501c230c2521ca43190121ae5828f89043232323cad1fb15ed1a1e5848caf18f5194602580451895165e640803b0d0e1be41798ca5186e0a820cbc19710d620da208c7970ca5065e0cb879514a1065e2b591d1185e140428188370ca2129451983c70c1a163c2cb8baf099a29a42088419097201340dc81970fc20d9a435c45d19a920de17c8f80826b32041d9860d0c2e122402a81350e3e317a09acc810076403409f81348cab3d0c798465189662bf430684ff0a02194432a8837046e05247cf841f0862212c8aa922300e2317c4354b09828204fc63b4b059f12329257ec61719020dd47a84af98df6273e4e784e113a11e568d3879495ef31ec09ac13518b910f603580650879275620c8413118d219607f8864936b27544d0c9b513412bae6378c7e93870c9419589c295c741d47ad87fc9593163c2c38fff0be52b06035806918252af67f682d29567163c2c385f31ffe0d9a102d04519de0812558c3ef09992ab66ef8dff02e2348216cc2d91ccd260e154853485b73a0416d8982955704cc09e8da8936b01644da43838706119a554c5b71479156e155882b0ab60f048fe4391827a05046fa421f87223812109cc5b188a05ec64341a78c2a0414906419b843e084a0c8c1a7033606446a14aa580fa01ec2b74aa19d7607a2543cd69032a34ca29bc5371a2d2a066d28cf502e2367253ec6330c4e26ba528cc3f18f927d67328e610c82391242cce2b1f6e36ea384c9f51cf505de384817710b235fa525c3f70865291e1fb885694870eb41d98cc8947f03f443249799a5e382c0b88de684db25e4136499f936601644cf49bf873626b402c89be877f29143228735077e01c2515cd8b02c200ca12fd0f304be1cd250fc037007636424c1c2e11c4525e64bc922d1b9d25e60b9817f1a05230e6fc8dd902e2346a1d2d1710301048e2b991a32376070c2438123081a0eec1d241779aea05dc6e745afa2f206062d790731a1606046bf48b7a086036468548a787823b62451cbf9037d223e0bd8d9490b305cc6b94855870e119a428c4d909a62ef2426cd971bca05dc72e483594b20a6455d482da3a214ba414d1d11a391f0615487c08ef71dec54747af8cda13323d0d0811ebd1e16201902881bb370c7178e4f1c7e03746b043919bc605c469443779ad605aa031c21d00c50b6671082d91b690db61b683ad06ee0e4223dc6270c6611ea1d2c63b07490c4e32e83128eef408c60d447b8c5e2cca001c047000511de23d84768e6703a4399448f92f214ac247476f8e4e4322399c40d0de104e609c813d1af5048e83b8835024605aa2a7c54f1d2d1cbe29f854315911bc61dd843a87d711941f584668c7b13445e94629853202f2301c60309da134c858849a8c07134c5ea45ab8c062daa262c4c516dd157e4618a9c870b157c1c245379b8e05cc0bf8cfc8a6714fc2d542298e5e46ba062c1450c520d3c8d1832f06363f0c126824b0066290c2cf85990b2a0acc7f18229018a18f42c440c5a3460e7429b85330822183c062916b06e6) (q (ReplayFast.packedGroup 6 0x111c09140a5898e0292114c5a50ae905e63f08659073a158a05dc0150cba1e2a052c4ed02f203142238ff1029e02ec09180a5085e212c41582f506d2490c1b38323066e08a42719011088a1dea114c75502aa15a418487050f261812052cff104520bec02c84e315d2029458042fb9fe208a42718557014a2cf2114c39b0f2a1e641838754814b187c0524123869e0acc1978fe30b920d947d58361055902ee0a78447083e1a7c536812301760ca40aa90110f0e1cb475086010ce60bea091c447216a3fc420f869f08f60e6c09182290b4a43640aa83dd15362d2c3a983cf09f23a1c51b414f8242045417b814e85f70cdc17a836705260a8c05e82fa817742d43a983e301762d221f1c61f174e3d1c3c7871d0cae28d2114c447216a3fc420f869f08f60e6c09190d907ba1d745a582290ea5048e20f8ff10736111c34f90b5024610443cc867d0e3d048e20d833707ba048c17e85e102420a9475540a5814a1bac847417987c605e430b84e509c626d230bc17907c6107c30b844709ca26fc30c87990cfa101484a461789ca185c270912c82f305e4337825f948a19147f6825e82f30f8c20d841f0842217c272817909c227120bcc4e502f2055427089b682f30f3c272840509c226dc4c589dd02f229021f1c3e30cde183637f832f0c1a45c477d81811fda419c24345c9802a10bc2188fcf0b92209617a82f710950f8e1f187d5888e1a7e00a842108363f3c2e485ff85ea0bdc53645c9865e17fc1b49097022a1a7a1f1c4e50b9213844e289df0b620f3c30f865f0f1e1c745e783e28b93108420d87e10b921962375c78f06ea1baa2e4c5c9065e441c3ddc115107d124e2d2908f0f1e1e1c3a687431cfe14b4782849312411ee627189d68f533cfc56e8f0515251e5e262839a8f2b138c3aa879f160503262e380c88f1313a45e947838b8e1734611450389ca140a3adc5a50b6224fa3accb4712c91c8648a805912811b7e4948935174e1d4a2c4cc290b1201642cc41a3867a29720c8c19109ca068a0c8c19111bd1a1e4b1867b89c2255a163d00b058d074e3438966834719ec4b1419191ae238c0e988e081a3064400681a3025a04ac013807501a119de8478f47139517ee0aa85fa86170e6c58e8b7106161e7a31ac183168242d40c34619937e29f477483bf133e186431545ff865e3f522fccb1d160e2e9c31a45df869242f22e4c32f0cd1101619584048b1309044b2456d8b1e15b227fd0bf1455111636f88068887067c77f4405865226221cfcb8f064a29da1cec115029d0e661a48a7e86e726941a38996848b0f3c2d384f90a7e17240aa8eae8487187c84787871cfe14b419b878d0e721e3c3a185a5002a40c42c48fc3065e0ddc307859f091a0dcc1ce8960848313844ac40a19efa187c84787871cfe1e3c3a187210e3a061c77a8ba714aa028479f852c830f187c847878f0e861c8438e8add03062d443f880a11525060e30f908f0f0e39fc3c68add09fe483a05dc61f211e1e1c73f878f0e9a1e342d290b50c4e14b419b84ff15e22b642908329003a29ea052c61f211e1e4435d87871d421cb43c687390f1e1d0c390871d1ee60424223818b09da0f3c2fc885d174e1d64122832902aa48e43ba8187030617fc2228443047e090412180a50c8e075435e86bf0d2e19dc38680bb080a016441242458c3e423c3c38e7f0f1e1d0c7b98115088e40c42d287530c7612141cf83990b8e138c2968adb066e0d1c54785df054a091490280328eb3187c847878f0e3a21743c886bb0f0e3a8473f872d0f1a1ce40c584ed216a189c3a9832902aa48e43008775030e060c22284430482090c052864703aa1af433b84ff10610dde1a78817065e05841bb475589c62d6238fd0950cc70cac1948a368bf30f3c2d2834f102e3f0c0a882390b8e1c7c2fc86628e3f0f3c2d2908f11063f843c746ef8b62279c1cd861f09d62eec2748bd3088e42d460090211e011a1e27288e28cf7259430f88d70ca31d6c48d41d38c3e423c3c38e7f0f1a15b4271852d088e234c85a81d28c6b2bec85a8b188c33138c30c90b51341186630f908f0c4e1e1c73f8ee90f1a13fc5d389aa845318bc4378ee90bf208a43cc4537853214da30bc4e113bd0c668ca83188a37005415f851a8c1b2a9c13645999236138448c459789da03122c7c4e509d225422c3c4e112b515b646b84e111a9055e27281568a0b27ac281c4e113c1140649a833d12490ff604983fc83a7233c0e988dc89ff1e7c0e98752893b213c85340c3816e46ac03b80c28347068c0cc819f150110462968eff217a2cca1afc485090e18ec55286e8850f3e6c3c1835e8187404c05a80b7050e00a406143bf93820cf44d7402b8c4e18c44ef400d80560efc0068dca877f064c0ce8d3e863306447af42c7a12a24fa148c4eb09d225120c8d0130321076e5868674832334d409590d1025903661df8f7480570cdc0c840258056009204fc09f01b104e60a081388143098405041978ada0702018c0db1e350096012803082fb446c703417b82fa0cb20aec17b14b504d62d987d480ab0a742be401599aa005402a81971582014c028804f0c1a185c27f850115aa36b462f8893110a2224445853d21da31ca02ac197002a2b040298051009e183430b850115aa13cc62f91e4802b057418c82c700aa00540cb85871d12) (ReplayFast.packedGroup 6 0x38d22fcce3f09e638f4238802b06e61eca2e8c45d1c7d173e8098d528b931afc35190468b3b036c00b8d528b2316440cc8db28b33420468c4591831606740c98d531bae03fc7d080930322058a2c7c131026e36cc7f68d848b1342046a945878e3e16dc8254569842a403210bc215042e3942281cd0b09de34a2280c23b05323f92264c5cb0a7e159481644b183ee07e477e8c2489573d5c43486390852167454b8a6b088e12ac28d8f728927013c69a44578ede126202fc05f039d110e6a882dd1a7510de25083a4883712d4258882a880f181479a43c5943a17ec58a43bf9fda34d21d2c02b09e90e7e6f78193033a374c1218d5085a7089c16942598b663e3436b825887330d8c1b483371ec10dce0278f7a86bf274c8f68a6886a717142e743198c3e189c8f443178cd6101c3644313862627142728b9486270c4c27680c512710c4e5ca84d3172d0c2e2a1862721520acc19b87450a590c2631c861685bf241416f84d3120d0c1e17c8f7485bf240448182df0f5623ec02c890f0956061c27a42fd8cc60e7a17dc329064a2012169d04510150b1e16390eb159e150c56842c7959a1cbc565428597ae27a2121c36318da0da2120c4f30055026e04d81a483af13844b141d383ae074c4ee41d789d213844f341d389ca1e220d4c1a312260d0447d41a79bfe06646dd4187896600aa0c1c37306960e62093c3bf06862db44e040d98b9618a2068c5390a7e30b205ac721125100ae264802a814b0e940bb40a1812645ba015c0a50056259c05084ed018a00ac0528ff1060e07fa050c02b014a028420a80b48143028401580a5016b48844f540a1814202d401580a5083e111c91e89eb18162e8c6048c050f06169c29f85750eca1d843a58e7f238a14b4221838b0356382c1af8dce816b3fc4050c0a50056055c4f5409b9f4e250a015c02b085e107c050809b08520294412924320723fec0a78f45105617441b38369066e0c8c05a86270c3e406205acba1163a2dc455d85b1079a15a43b687368143026c01580a5083e02d40508f7d09d618aa050c0a1030d02d621880d9083e2ef427589e88143111c2e4816681370284015841f014a13b404d80c523f1026e20f91f9104a107c0c1841f0852026c8e88f5f232a02d40688126816b0d3475880b4830f0cbc41c85c88137197477d8191013617b430e85ef06260c5c1b141838df63d120bcceb1050a0a02091cf6512e50286050802a816b34d409340a1885e10c4214817903ae1f8486286110c1e19641698e951ea100ae26380a1005602947f8893b12c625945d389611236016437f892e814300ac7f880a501422e7c1cd84c5060e1bba050c12300563fc422380a5016a062c183830b0c6a01640508aec816b048c0158ff1014a02d44f489a5138e183402c8186816b1b9c05a81a51fda229c21b8f5e824700ac91e84011fe2111c052869f0f2e111c236830b030601642fc8aec816b074c37489428057131c05a802b014a258c46b81a70b1225948fc824308ae048a0d3c9510c62258c2e3875b1236069c3c787870e8639fc2f58ee9052647e45298ee70345069e163832305f2441c33487bb0cb102d62c7802b89da0314052802b016a049e37d89d0816b02d4015c0a509da031409381a7005627a44e389e70c3e16c42e386770f1e1e1c3a18e7f0bd63ba414983370bfe0d9a0d3c1270842106c27680c5014a1f8432c8539152e271c4f386370b6215d41e28763066e19f45058362824f13b406281a722e23c1c4a1809314e2059407e8126834f0c640d240b58dce13b40628241034a3fb405a4127834e06a205ac1271ebe009c05a424183a640244a141d381d23d220d3c1b11b1d0646897836881b319147ba823701b1029605281910b0e111c7f881d3024626120c8c4c7014a069c0c882411fe20bec20f84e3015d0bee3ad845309c602bc20d8421247a1b7c17d90d906a203342f082fd2402009c75581210e1e0d4a17dc2fb0c3e016424988fa85f72504280897d121e0f3c3f94241834e029412285890b221d6c54b86590c6e14e42708599125a255c19e83c4832302942b683090322097c39a8f750ac20e520d3c0a5034e0bec122834f0eb6140c34382410b8e324c30f8f470f1e1d0c2f582930cf70cbc1b24503869e140c2c8c82323f1140e32c836306ce14e41918293019219ea0d3c0a5034e0c2620f8a66848b107c8fc41a78ada02ec0c840a5898e0c2405284ed034e03140a78ffb0b2209142718872848b13b40628ffb0836107c91e8a6d05ea2e742af8503166a091459c45038f062e3c2fd8a76834f0c2405285030f8a097c0d347c5976a140e20d84210a06217c0d3c4e508d1005600a81a6862700541894477802a11da19cc01506711ef600a8f1e891700542454795802a1ef23c5c0150f8902ce00a80b28efb00547e4477b802a42123aac015237d0b0600a82c085030054140473d802a483238fc01523591bae00a880284430054110410f802a043a364c0150e7919ce00a916c812f005404b466f802a457a32bc0151f9d024600a8090881300542044271802a09c230ec0151219120600a84808c3300548614617802a3cba302c0152105040e00a810287db00541f645a1802a1b222abc0150ef9111600a85a08823005430e4309814a0c1c18483e389ca1ee2184c7d50a060c1e27680c505f7))) (q (q (ReplayFast.packedGroup 6 0x414c6d9406d802638f471f845d1b0a01ec68c80df00da16442e48f9880f738fc02f91711bad01b602f8dd70026077471e405f80da037c06d805e80db38fc0098e3d08ba16447888d8480bf162468c40138006004c23684711b66465402f8c4103fa14c40c8886480bf000c277859103a22362009c4ef0922000c2c7859103a2276c0098e3b090e0ebc0368dc90932037c06d87231a32354c3898e8b207638e42008800802713bc0e8859100060e2c00988d8808b1adc356872b0d7a017c24c401383a21644277800313b612442c78ca71c7e01b46d98045148a15f422c8461091238e4312863b076627b424c815b0e4a004c07b80f90e1a0dec7e686210d1d01160228e3e80db38fc0018fed008b073c620400383a232ac0c58df7008a354c03d8db3008e04c40018e3d00fe346401a80df00da375c0498e3f09de11c4043888d0e6614641fa83e707de176c71c8445076609fc6e484990c521ca40cd8f12810f000c71e807b1bee13bc0e8848702bd01b60228d531bee01fc68c80df00da3cdc0018e3d00f636cc098818b03a203d40b8808707be223471d8811220101fe022858880db01146a980ab0d5e1afc0018e3d1bee01ec6d981310316346406f806d1c6605bc108807f023d05be6fb807b1b6604c40c581cc80db37dc68c80df0d7e01ec6d98131031618a40e640039bee01ec6d980451aa6000c0c58017029605346c28e3302de38dc03686ad0d7a305c2cc416f9b0a01146a98df7031607440dc8dd7188238fc0b7888d07be0fdc68c80df010e3cdc1d8416f80f636cc0c58e3b08ea130203dc07b1b0a174471e816f008a354c6fb84ef00f636140a181b5009a000c0c580e901020eac1dd8e3b08de372471f90e3042105be0228d531bee037c2cc40ab8116438471f407b808a354c6fb810900f6037c68c808b0e8e37dc00181470b3901ee03d80451aa606d46eb8df702de08da03dcdf7008a354c0da8ecd1bad011603d846d1bee02ac71f845d1b0a011406d818b040a44746d94205815601ec2368df71c7e11746c2804501b6062c23e845b1c7638e420183ad0e321b0c7cc407b815601ec6eb8205183a36ca102c0ab1bee38fc22e8d8501e2011406d818b171102ae6fb80451c7a04fc27787810d821c9c35f8f370d7a1a5c03d8dd71c7e036c0c581d1194e45c468c8085015602a444b91270b6a08ec2ea86ed07661264236815e808b01ec6eb8df701b601140c58e3f040a38f409f84ef22e234640fe862902fe38cc71a846103aa0b3471c86c31dee43ba102c07b1bae37dc0eece3f08ba073e8b881fc80ff0bac08b8df71c7e000c65582dd227e387c03f81fd040a09f414183ed213501fe6fb8e3f03a2117471e84ef02be2914243857d1f0e43c4157848f08c20774866407b817205440de807b071e37dc06d8e3f01f6050c6fb818b08ba118471e8e39025213bc1d9846d1b9101ee1c78df701b601140e88e3f00f6073c03f845d08c2383c719815f1c7a0e4471c8039043611b41d9810c871f05446fb80db03163614620838f0d460ec635f8f98871f36146fb813702a2310487e423783163e620e7cdf702e6183a079c2dd00dd01fe6fb845d10fd01ee0a88df71a0205cc1668e3480df04c4815404b88062002001c07f0006361403d804b1c7a05040378dd7031606dc0dc8df71b6638fc6a9847109de036c69c86ad22e21af40fe81ce8007012c71e806f1bae083c0c5807f036e06e46fb8db31c7e354c23884ef08c2036c71c83b3000501fe84f807a809737dc0378dd7009636cc03d8e3f08ba361409e818b22e234640fe85c91d91012e0378dd7009603fc02b406f80fe01bc1fb8e3e80ff01bc1ef815100f6062c68c8df7042204f48b9808680df054403d807700fe062c0e880f31aa637dc09e8435016e100468c8211224e17ec34c84ef1c7e38f422e806e81e7012c0e8888c80df36140799078809737dc0c5820f00f638ec1c78dd7046e34647bc8e3f00960ef406f8035027a44f478984ef0d4e38f403785fe846f08dc03b80b6871f38fc1c782371c7601dc82083b11bed0ef61d783ad1c7a116c71c43b19a32037c01a8db300f6083c0c58475076206e46a98403224e1a6c358880f1a7218121d8c07b1b6604cc175820f1c6e44fc77c889a871f01ec175906a846f38fc6fb83f71a320f7c71d807b041e04f406f83ef0fea38e203dc60d00fe074403d8a471c7d01ee719860d1d1601fc0e8818b1bee01ec45e8e3e80f7100411782371b4e38e41d88e0f007201dc03f807b104e387c0248e41041e07442f284172082173c8098dd71aa640a434d870b0e2e1a241c7854b026204fc71d863f1b660ef471e43b19c8207441da83b11c7238ec6f98ec306de242a306ce330c1a18a668c8df703fa05fc307c2c91c6918367198df71a32037c1178e0f007201dc03f807b104e387c02482371c82083c0c5860d1c7a183c1da8f8b1c71183e0c5820f1c6601dc03f807b104e387c024822f1c1e00e46fb8d1901be3c546fb813f026e38f42e88d848c1b04fc1db84ef2279047e238811e85cf04fc17346059c7a17fe22e8d848bf7036c473878083a3074471f45f984463dfa2e7c0df01b6173c68c41d183a213cc71e41d183a236cc02784910055074627681171bee38fc2c884f31c7a11c42fc802b009a007c1b990e10fb234640a2817f03a2) (ReplayFast.packedGroup 6 0x42cc5318391074e3e5c30882bb1ed212221d3c1831d490e968598a63015903e68598a6301f202b61c880ad17e903e6859838f066203e43088f97113a12442b5847b1dca298c1c881830cea1e7436e8d9b1ee20e5e4f28bf08723134c272807e871f1bfc531837f85663a6c534437ba32a3f6c40d846486ef0dcc54884e115250dce1bb837321462a721b9c37306ef423454a437395260dcc1bb8a9906f62a342718a8f174e48f43a9437b882a138c54743779526423454a84e3083e2a3a1b9ca9306e6134c54a437389da0dcc1bb8ffb15350dde0a282de86e72a6c1bb8373153212ac54884e913290dce2b58a9d132a0dcc3c38e7f0bbe29e21bbca9509ba26521b9ca0905bd0cee2768b36863b03a43be41dd87420772135c5950b1a03a42ab4267828e08fa12dc25b11c6099c3c38e7f04d6232c12d88e304ce1e1c75088cf158a3f8c468426b85be3c14467425b919624442b588df11c2171c2d48627119e3fac7f182df06763c1414c823b0f3a424c2f486d50dba1d0c46d853904d646e42bb85bd0a2a40fc12d426784ce0c7446f88d709c6107c469431d863a0d7e25982ea863b1a0c470430b8c8a111c7ba851b0fd5006600c841a860b006421b42fb8032341a055c019015507ee00c81fa85d700641d242e980322092120c019048100ae00c802a830f00640c342e5803213fa0b4c01902d10af600c8376854b00642ad42978032260a14ac0190eed0a2e00c8554844b00641124283803214d213fc0191ae101ce00c807284f70064438425d80320dfa12cc01910e908fe00c88188407006410142378032158a108c0192175056600c8158840b006421241e98032212a0d0c019108d059600c884282c7006441f4155803220f20a8c0191071036600c8f16817b006460d40a58032113a040c019054901ae00c883280d3006425d4067803220aa032c01907ad014e00c844880670064019405180320202016c0190fc1008630f85a50cbe1e3c3a185c50afd007e0aa87870e5a3a843004019803e00640288237042200843ec84e10fb9008600f802d0032054401080519d3e10f2010c4ed2152051200fc0210422007c3ee84e1046e1f62026c8ff04f5008601691a2803f084400c806700ca01a40358053003e1f8c463825c803f014c0268021003e05ac12e404d80a600b4108815100a201343f287cf0b4a171c194801d017a1b643e4405380320194035843b005a014c02691751f85013e05281e8805b00b4010801f009e02c61a7816a809f3db4016c15100ca007c0588f5f02a2019400f80b12232058c19a8151005a084400c8053009e117406c825d0fc61f1c24387d902ca131c3ee831d0fa1059610884d700fd0366108801902a21f3c42987ed10b60d4406c880c82c70544032801f016209b2016c21100320544032801f009a013c03481bd0fc60d343e4832f01621f1c15685368033006400f802102ca0064033806500d201ac8d1834f118d006612e82050f9a00640a8804d0f8e0cac80f87871cfe2f0c78287cf0cd61f22011c15f00fd0066488880500ca007c058804d003219ac4108053004600b41a788a110760d1c0b1827f074e138444a416382a2014468980a710ce389c20b84c7097900b602680190cd61f940298023005a0e9c2748894805b1f94402815100ca007c0588051009a013c13f84eb10fa105c43380a719be33cc0d08f6d19f500660a88053005a058c31f856b0bae1e9442d8821117e08fc40282fb107609fc3178f330032485c14182e9052e0a54380813305e61d3437b85251efe1da20b1c91105c900b612c835105d600b42b587e509ba22ca016c25906a20bac02682a700a2176c145859f0042007c0b18053009e0b9469a8ea3057a136401642eb84b20d4420f87da85cb20ec42d805911910af6026804f037a34d43e942af915614b2141c85b05ca22fa13fc821117e07e441d427d8532000a12cc051009a480a0a8c1510f4e13943db4151a34609740a8825884bb013402781bc84b30d3c1a887b105be45243d6423789420dca108c18b1eda08160268492840337fc0c98dde83fb2ddc50041dda47a111c2158147200a18ec2ee86cf07963bf411580810846106400b90891af20f641ed81dc83d709743b5857683bb211c20841d1a3da3bf41d083970402351409084ae839f1334231419b8b7e46820b7c5c50a7e159429040d9865603620adc8810735043e243844724823ee207bcdf903263762065c3bb20c5024604880ca80ab15ac02a856b1d3e24f447885b50afa0cc48598ead12da0c2c4b440ab8cb616e40874087880e11fc7ed407f91b200b44f9808713760ca403f898f0b8e48544d34087931e021c2be8fe3133201fc14c823b005a27cc46c832b015607ac30d82590da617d44d38e7f068e3ba2043c087005b15ac2be80f7066200b44c78fe3134e01fc4cc853306be27b207bc56b0afa0af44dd407f93de01fc4dd80f70afa056c043c9f3010e3f8c4cc4087931e2364195861f010e3e320adc07f216626ea07bc07f1376047c07b89da823f18e407cc4470cad03de27089e281570cbc1598e5a810f1e1c73f8f05134d01fe4c7807f13e6236419289a7060a1c143c9901c80ff15ac15e857c80f7057c46c406d9fda049415b82d080bf3b0c2ec88568007000c6fb40139022323a001c05f1bae004c71e800300da)) (q (ReplayFast.packedGroup 6 0x1ab48a8811d01b238941708e53063a47620ccc103000a0c4208dc00f009d040e14f8dfd0206377472e91d11a3e046c0028db9001e3634078812f031a042c34a86a107be1a5c3d78208823737740078d8d077a2132081c10308da00146dc800f1b1a03c4097819902361ab435e8dfd041e305c68f420fa2e23972104c3c71eb210cc1048d1f08020dc20cccdfd000a06646dc4103801e013c72e895322e2347c0028db9001e3634078812f1bfa040c10781991cae133c26a810b0d421a5c8938d57081a251a107cdfd000a36e40cc800f0dca3632081cdfd000a36e40cc800f1b1a03c423a86d1221d003e6fe83d30fd2003a060c29d00a1003e00283111cb236e46fe81990262397423091d11caa347c1d980df08ad00160028103001e03048ca82eb02bd0306027800f05d6040c0028952801f040c0028dfd001e03048628c1d1b1a44846ee41039bfa39742778e59078e0014276814708ba363409b845b143e3d4c15f8cc1183a04a43bd8ddd005e040c32690712226397c72186a70bf2395a060c0051bfa062c0c991091bb9003e0028c1d13f9001600280ed016e00141d3800f07ee3ee2002cdfd074e39642778243027e11b40078e55076612643918697000a395c1108d1f018210340748949230609b2060c2211aae4784893400f9bfa0e9c72c84ef0486003c1f983ef00e31d7c02a400f800a395c1b78dfd074e396409f84ef048622346ab800f0d7a1e0402783a508c21d7a007c2431bfa0e9c72c84ef23c201fc6ab80db000a395c24182210d2e40a40608ddd04c206dc14a89f6800b37f41d38e59027e13bc121846d04420e2c1d784990e461c943898f3710020e3472a800f00e2001439a857c80e337f41ef83f307de347c3af90da800b11b41d38e59075e08846fe813f09de12643918713071a0dac4008e5507261ca4038800501be036c68f90131aad01c61078541071e01c472f8003221a086470943a7874e37f409b8878874f11f472b846d0442397422e845b1b1a013c72a880121ba1c5215fc0df074e347a14fc4f31cb90886110824384823972110c2210486057c1d8824384420afc12184db009e096a121cdfd00fe064c7838ddc844337f41d682211cb213bc03f91e1033e064c7298ddd053e090a110c3ad0802330423e8e570806355c1e38220875b0eb41d8c2bf1b1a10046fe84ef1cba39641e38a470762347c6ab81b508f235bc6ee43ad857e013c02a42bf8fd20bac86283d7088e11b472c8cc1075a395c24184810c321ef415f857d23e21fec1b443ad87ae01546fe813f1fda062c1d784030932355c39381b50d820eb413643d79bfa0f4e2778e5d08ba39621ded1d11fbd0ec620084030746395a1c7ce4304360e3c70943ad83aa0e9e06d8e5d21c6355a1d2d1d11cb90e3e7218215044638946a08e5e86e3449c6ab4345875e0ecc72b836f1ca90a7617a87bf059d01f61a2807d00ea3cac2df83872122105c2b7802d053a12e461043458b7e0e1c8488f2b055f0f2420c8050853b16fc1c390911e560f2420c811500a108a6166836883f311fc30b41e38bca416202fc3f3078203b402f85871d85061e06d878481b30dbc8a883f121e214ac0f18371088901c61e080ef00e101ee11a80d880ab24740c3896d0b8e01ec4988055087223c203dc953023e23c403d8fe305bd01ee48e857d00aa187c0c3896d0cba14cc4b582b3217201ec1a2920e830f257403d8229123a111c14e82df03460abc4b581f9030e18e432b418780aa15f430f880712de1e6429c853d0cfa3d1c0c342af80f61bfc114429d845201fc33580cd1b5d08a603d829d0afa227c7f84187888224f2063c0c70452061c15784e312ca246c02c892f0c3e483c7f181a2855f138c4b341879b5e061c7538dae851b13342354229866a42946d740c7818e253c1c7863f045202ba123c34105320aba114c0c701f2253a063c3a5122e02bc1d3822905be0d340634229874a253430f9086818f091c2e383a5129a169c11485eb0a7214fc149894b20fe0a3453391f91872031c24e43a7874a253430f87f0874b36bc7fd91e2871f15ac4a6405580aa25c21baccf719c60654685431b86ea256c496831b12aa188c47686e312310c6e18d8957125a0e3c2ac8730871f16dc35987f905bd0c6e2e3892d06ea256c476843912310b9618d82e486ff168c47a4375a1aa15ac4ac433183ba42d215dc44b0576104217dc3d30dd503e6531837f21663b942b5838f0662298c07c83a505f60dd42698331069e42fc859856b0ace298c4f88dd5041a0e9c561874f164a0d1c71443a7a16615ac53189f108f60cc42e0857b074e0eb452f8b230532190a1d6cedd143a2bbc43b823b079e454a1d3ca630b8e13dc19885c1153e0f3c1598fc30a1a08e4346437586ea2c544f88bf31dba486a1bac3750e9e2c6c29e8edd1baa2ae21bac34f06360b942bd837516323a941a38fe3156d0dd631084d91baa0e9c22683750a150e9e57d84c915450bee1d280f9071e3b9419890b314c61ff41d384d317fa2c5c5fd853309b22ad417d8bb8874f0cc46068b21181e14cc6ea8abe874b15ac7728a630afa0e942698bfe874b03e42b590b30736298c2be838f0662134c58e8c030a76136476e8bbd05f62aea07cc56b14c603e41cbc9810af903e65318ee501f20e441cb40f9874a03e422383310b82) (ReplayFast.packedGroup 6 0x2bfa012c02501822c840198787123e01dc7fd8b2f017a1a0c59840bd8182428c5904033806603045904033923e01dc7fd8b2f1cfe00cc19b873f162e138c57f810f1506482457080f91662187c05e410f8406148c5954025804a26a205ed08f0f0e39fc3c687390f1e1d0c2d2832f1fc62a0c05e80c116423fec5978807066e08442468b2a8183134c58b40bd9616247c03b84e9135101de58584d7018900ce2e3852d1dfe19d45978b2b0c622c2c58b84d309c62c8457f820308420742012c4e5162d005e3368033002e0acc03b834f06c60d8417b82e90049029617b82f500a101de03b803314d10096141802480ef00cc20f8886806700cc763834f002e00cc159831f00ee10c4211842d216602f437484cd021d01de159829d017a0acc019831f1d8e0d3c374801700a201ae1dd8486806702f4159859f049a092c052806b01de08a4152805103ea170c16782d500660d6c07e8fe880d70acc05e806b053a07a2035c595056602f42c6806b03f218ec1128077018108962ca82b30b1a092c0fc866d049a0d0400b8283183e0da4888822505aa0964866422585963a5414641f9879217ca060c2b3018202f615990b3002e197417581151fb2185c558829a804b13341124017856602f474883c7056602f4168814d05aa08bc00b81e9004a197425f81f9009e0a5a05ec025078e052c05e805103d2108c475427b8b3e0934125827a817b0acc14e4025856619746ea834f1d8e0b942cf824d017a052c22f80250a3211dc15c40bd869e3b1c2ca90bf078e0acc16882d5029a05a411781e9002e07d489284bf225602f2114c233112101c6186805480bf00dc038803519e2287c62d805e80e300d401c803b0452349468882cd08c201c2114c3a7045200e401d82c51c2a46ac1fd8e1a858b03ac8bc82cd058a3f148d58005063e170440943a7807200ec1658e1505960e9a114c039007608a470a83a788c2386a114c055059a00141148461213a22bc19587f6845300e401d82291c290e367f68d1c870717942ae42979286096a0beca871a6105660e0800d00fd02ae154809a80f701ec154809b02b202ac8ed415982b20d648bc9081038246ac36d842911d5056603d82a9015605f404dc14b047d01ee17080ab09ea14bc2be82a7055605641ac835d065e0a5c08a809b028a3ee4502807b13e9026e04d807e852f3f640628a6882b302ac27a8225088e0aa4155815923561d7a055c911015613b414b845507262eba14bc911015613b42668417175e0a5c48880ab09da13341f78f728157244414b80ab071a01fc01184cd088e053c1c9838300cd0e9613381be8727129c2518066852f244412084cd022a0a5a055c2a70556062c055809b9fda026a1c7d177036502ae055818b054e45e48bb81b306b20602055c18b015634d47f680ab001a0d640bb40ab871a062c15382ab019e1dfc0148027012a02ac22a438d803200aa1c5c2e106cd0dce1b98bbb099e2ec21b9c4d50c790dc603f84d713b90dae27089c6868b10c4217802c84c700ac281807e83473cac1c385bf07fe0f24831415b865e001208fc4c700aa134c0ad8263098e24bc08f8cbc82b7131c02a88b9098e01545bf8633068a16cc1b582df03463c143ce87990e8619f47e58ff70bee187c743896512ee0f44795894d0a7201f443b815a86d7131c02a82631fc60c821a2c4c700aa132c27d42638996098c26384fb00a9098e263805504c60ac41938b7e85630cf415886330ccd098e26388c4848b134c02a41e59f8201f20eec3a103ba121a0edc4a10055048e02a852f0506133206ac0d50bb2155a01fc2f905c20da417c8261065e0c1c0ed803f0b2e091201fc2e1060e00fc89285d9175d00fe17082f906ce0cdc130832f0246076c183815f0ca61894191856b03ca098c2c5803e84c7134c58f41e5838a479c33241db85c20792091c32f0246098417082f903c9048e19783230ad6076c0918913124e1c0c47241238a72154c2ac856b119a130c38087050e9a1e4c7b3812312fd076e2b58307018a0b8417c8367066e154c2ac832f0646076c5868ef10f0e098c0e2866484c7154c29c82631ece135c5f442638e921bf42618fb083b709842a983450ba60c1c17c82e104c61d2c3cd8367066e076a1a2c307065e0be417080c503c9098e2a985590a720cbc19182e104c6134c2b58b1e84c70714001801d0cca1d4c3c3862f0ed239fc131434185c20cbc88342bf81e21b2a14fcd3504b5081614f82be832708143d141878326061a048c673012103ce0c680f2829f129c0a742bb8cba0aea037c18d00dd0c762218d5485c30aac15482e1062312dc25c805085c30be42f8865885b726c44ce8327130d0afe4898927064e239214fc29f06523b7a14fca1306562b9a0e7c4a3088e0f0420981ce852b0dcc194855e8503204c17e805909b22d6c1958a2884d72424192849a84870b6c42c42219c8e398c3208e688433164c4c2415782ae1412107c9c3132508263fe832506562e0a102c20506520c9453a4205946a0cac5c64199870e16fc84882048277189c1a088ad23d504be2698f6e823b420488c411b8942043a085c40f050209ac20441038bda1e52002c1031cb200142778dfc800b046c0cc81031cb200146dc800f1b1a03c40978cc10276042c26083b3076e0ebc1a286a10316395472f8e5707e2)))) (q (q (ReplayFast.packedGroup 6 0x34461440c78642015420a8678816b02d4063815b00d20c9c47440b582b6187c84787871cfe1e3c3a6863f016a171c3138675066e06a43bc825b0a46086407c81e082b70ec402c83bc81f3031c38d831b247a1ae200ec29301f217941f18a0f0b4a23dc0ad8127003a0d3c33d401d85fa007451b415b89ca20d207cc0f902b60a6416f4133842a04ca0adc0f90b520b7c49285c711563c1207cc5e501f2049c0ad829906de0d2c11d85cb05320cac1a48f0509d61e741f086dd04d210dc15884e1075d03e607c829902b70d0c54485c7065610e40ad837681f30d8415b80f906850d861b0832f07ba000c1ae8e67071e46f4556438fa01e363c22e820f045215f21b0c35900050ade002832b05fa0d241a783471e0a3f0c1d7879d0b2a1b7415b91cd06c218ec27082b086df00140018359071e067a15bc5a90dba14048e6836085630ac44ac4145869e0512158c3db056e2d9419482b116210ade1ed836f0f3219f415b436f978a3f8c55742b7a03e29320d0c2b7056a06841b7825c824f049c1cd42e581020d9a115c30f002d03e6195800480d32b644ff82e5072a01a43a980f9168a207421e4069872a179407c843b080a401477e83c904563eec120842100d10e562208b4881f303e45a5843b072a2d242ec82e122490e5607c8b4b072a27fa07cc44116920b941f280f9068e0dda07cc2e508760f9407c89b308861d4c101831309ae0314494444385ca0a2630f908f0512483a220c43b083e27fa21ec395169510ee59e84e316810e5625985e50bfa0c4c2238f750c722d042718b3d0ac20e5424244058bfa0c4a1b9c37309bd09ae1358004841f131c27681db0189018603086a9092a33120eac405041d04fe7f880d99b8614bc73c843b1cce06dc0dd84f51c1237946b0857d01b604fc66b846d03160d3c1a881d5007a1af436086970e4e061c24c8e75076e0ecc73e8e6f093e036481a443b8a5e048427a844708ca3ee419b83c104920d9c81c8081140909261648fab014907ee85b81aa813b092404e40bf817e07ea0abc0bf02ad0a5605f8294824702fc091428d817e0a3210cc0bf0431081605f8204839f02fc0e742db817e0b6a104c0bf04110a0605f8280841f02fc10741fd817e07f221bc0bf09610bf605f82fc886b02fc4394433817e2ce20f0c0bf03c107fe05f81fe885702fc4c24425817e157a147c0bf051d106e05f865483cf02fc0f34419817e1152208c0bf1025064e05f8192881f02fc40f440b817e351a1c4c0bf0711102605f8ad2880f02fc57343fb817e27821f9c0bf16b50fc605f899a87db02fc4d843e3817e29da1f0c0bf17990f6e05f8bee87b302fc50143d7817e2e3a1e9c0bf18310f4605f8966878b02fc47c43bd817e249a1d8c0bf126d0ebe05f8c0a875b02fc4f543a7817e2ca21cbc0bf15150dee05f8b7c86c302fc6124349817e2cea1a1c0bf15ad0d0605f8a00866b02fc5f6430d817e3022185c0bf13990b9605f8b4c85ab02fc50842c5817e264a157c0bf14c90a9605f8a38840302fc4fc41ab817e13320cfc201033e06ac6e7428787920a1a0edc0bf03b6133212cc0bf08d1093605f91b284970cbc00b424786462a8439d423d823a1fba108c211045e407c3c7874309c616cc11e8ae9247a3fec578841f15ea17342bf8af2847b08bc330901e8423076c11e8415042108f648d891509c6335c48b830b247a107c4928921174e248a117c247017e061450e822f142e105450a823d1446289c7fd8a25174e48f451042479432138450d423d830a2874117841f142d08be2718a1a8267011c0998fa4817f428c05f417989de223a085c10b02f107d60fa8e068453398c2778dfe844b13e42e6875683f707ec27583e3177d07ee3dc89ea8307049c30f85a50cbe1e1c73f852d03f63f8c0c141fb824e187c2d2865f0f0e39fc4dc879f1349049e1cb81272146280c197800504b60cac4c841278b8e428c50189c11322049c09a41f9869e40e433d81fb05ea304489541b18362067c6d441eba0a60baa026c5a5009907a61598abc83bf3fb47ec837a80ef3f8c03b820483a308b487f8863091618742f783f303bd05be1208a4a80d301a427a414d81ca0ab43379012826f05343278eec802704dc009411f817e047c2664153905a3d7a07cc34906862b6205fc0f90ad60cd42e0816f03f202fc26981d0817f054c0f48059122202fa0a9c1e900b201dc26981eb134a054c50d41eb83d201dc26984d700b20cd42e08911160e111c02c85a70b8e286c1928247047a07ac53f829306a2413c2198331140d07e60f4816f00b20cd42e08911164a171c0f4884500b20f1403b416f866a1704488816f16862da45bc857115be169c22391df03d22da431383310ea614fc76e837703f20e420b7c911066a170424d84d303d2189c2b587971682169c112879d1dd213743d48f4b066e26e4101816f0ea508962d385c703d215ac3a185750a72150c29f85ab0ea60f8480283cd1ef9084645d91f880ef03e485180550ad601da0fcc35102dd07d61fb876683d315ac0f490a3190507a607c856b214615f40f481f5064a134c52c41f589a62dc20f4c335000907462058ba0839715f450e8059145d043e7088e190c823872060c8510af902f67a581ca81230abc0d1407789a60fe2019c5e10121009658b8025165a134c2718b21083e) (q (ReplayFast.packedGroup 6 0xb60af807b08ba45c403590170a0600d40bf809f1b5238046f783b30265004e03d8359000a004c39d845d01de00b40b38351036e4094022c29d055900b61ad835918da004c002873b08ba01ec1a78f3912863ddc2438263024e127c0bf8f94802703f404680b11d75002e1ac800506b637e40058e4f02e605fc6ec91711a35002e1ad8cb71bf2004c68d80eb00b602bc1a7804518da06dc6aa85851b6e036c0e686bd0d5a012c725802d221e34e40058d890d3a100407c805705d6040c378405781561284065404b81b6073435e86ad080611d434e800b221d0116057805b06b637e46ec80451b6e06ec6aa80db01120434087869d2052413434d80fb218a1c2c02b846d1c96012c22f8e48821f100420183a31c9504361ad8df91c9a03de17584ef00a901161ad8dd900b601141ad80131a3632dc72783f709162942022cdf90262393444c84ef08e20112057c25b00b70d6c0098d1b1bf2062c04b8d55031e016c6ec409784ee439a02dc35b0316016c00990151a35004e1ad80131bf203dc0ce810c8027004c12d405b9b6e37e469b818d18da3762009c35b06a20d640028df902fe037c0c5812100b61afc79b810f04aa38448228e23009208b412b86bd0d2e1b0401a8cb719660cdc077916b055a394410b85ef0bda02bc17380971c9a355404d82670ffe449c8a38d891b6e0f3400982e31d0d04860c5835b1bf2037c1ac800502fe048415484ef1c9e393422e82671b1241346db80f12261048607784ed031613bc7278e4d08ba35b46c483df182e205435f410fa0b602a46ec8085021b31b46aa4101845a218a07fc05f030245e40bb40d986c6031e02f836681474204191826d01261c42035c3ef1d6d019e01380ce80c71a4409a842a80bf019c031805f1461019e02f806700f632f2033c0a306b2019c0df81c32376017c1ae83c71d0601ac0b180c7097e27ec1298b8081470d6403381bf22f2070c031835d0a5e047c03d827500d61ccc19781631ab2090c2818185006a028c06980c901fa10fa064c1790a05019e02f806306b2019c064832f183a14bc08f81b501fe45e428182b9218a3434454855d0bc20fd40bc8c870e79034e6fc8e050d26382a064c06300f60aa408f852f028e0322033c05f06b20704033814700d62ebc03184190a5d01ae035855c80cf0d640e0805f00ce04a4862810101a62e0460840d380be0d640e08c3300f1019e073805f054e019c20e80d2819308fc297406380be057c031406b819a3432031c35900fe067c78381a680bf018c02a807b00c60d747ba857d00d60d64197837903ce017c0ac829306460154840821f118619042e38b6080d7018c1ac835d06461294003857d0726128c25383d305ca187c3138ac314c2174c2d98a6f1f7d018e03180c906420324031852f23a2036403588a90aba0fd417d8167023e04547af406b81b2018c040806b1fda229a06cc0c906ba03640b1865901de14bc03182930646076c795807906de1c3c34581271dfa3e5405684ef0e11036668680c980f60e4c05ec11f0a5d018e05e835d06b20cbc18381db00c6047c0e09081155a230c7af845d059a087c28187fb12560f9c1fa897902e21904643827107b9031e07782ad04ce480205ec52f000e12941ac832f018e114c15480bd0749031e03d80c70735018e05e805f06ba3dd4031800707360cbc063c4d30989018e1ae8f7503b60f7c223805f22f20d6419182290a060fbc08f832f029e40c4233843f02c60b34004809f00c60a8c4ea8f4a80c7106c1ee8f95021e189c0e484ef07aa018c73640bda2f20d741ac807b017a047c063864b052d031e153877103ba082c0c5807b08da0b646e18e091a5a037c28440bd855201ec05e812100ce128c09140bd85560a9c8cc807b06b206cc12d405f817a0d64063805f00fe08ec0d9405f836a017a063d17906b20d747ba81a700fe070c07391bb0afa0154197814f06f2228c00381132062121c06383b8817b01ec02a405f86b205648bc811706ba0c8c02a815f00f6048481c83070afa0de400380d90afa079c02a807b20221e3439c829306f20d4c004846d02b2076c83b816500be14e4064405f8afa079c30f805f03963cac3da8f95017a28f41f480df0c5a043c629864703da06a40864165888e15f419881cf02ca1d4c591833d04410c8600380ac8237046c2718320850b107c142411b82360c8620f82688237046c27389d88237107c19083df03b6046a190c429138d0ade2e981fd83fa055c125825883fb0fc41f6834702ae0b141ec8627068207f477485a91155093603f84d30759055e17c8f7502ad07de0fb8efd0499097e200825f056e0c6e2718182856f100405f411b89423f647f6811a83bf1284522824103bd0ac632e82b30612060a134c26911d50a46338825a84d30c144e741b187860f2c4fd41a78362069a11dc0931e11075e06284e111d906a61db83b31e99056e1878004820b031407cc02d0635031e5c08f5f020a05aa057c07b083e0152016c0f9018e00b427380ae818f031c20f80f981f233fc0eb804d0b8e160409a402d818e107c236842f086200b401f82df24860a4412d40f989c20f42068c05509a60f4205ac0b5060e0c6a05ac0b5018f135c02a40b5868a2a5a026c32100aa013438d8ffb063501361908055076224d40638679083e24cc2e380b5009a) (ReplayFast.packedGroup 6 0x16dc02d82dd208a345401a80df00ba37c427e86bf07561a8c02886cd1b06052c71683b700d745ac718405d9946062c06a8eea80b700e402380310096002c5558013057e016c45b82ed0dea1b040e6819506ea05f401a80ab21ee357c1db916b1f09016e1558013001631b417686f30dea1ab4360806f1a0631c4764818b01a900e6018804b00162aac000822d06b6321c01c805d01ce31b41568dcf01ea016c03585b701aa062c77c811880d7039c7608a3d1bde00a40ec850f05d9016e10a805b1d8237ba02ecd0b006a22dc0238001045a004c005835b01de45ac1568e0b04460afc6bf80ab1c0a3e541db8ed28063012c005800100260d64002835b04c20d341a8827304ee00c402e80391a9a06bc16d405d9556017418e894305b500c65558da91a7633dc0428943006101760ca82db00620b740428d148097002c009835b01d6012c02e826104f209bc139827700d60c74555808118ca16840599041010634d4018408185ba06546518031010602ca02ec00100160174822880901010176000808b00ba3194040408b8202039420b901280bb0004025801322f20174040d16b03a10176627817518e1012e0058aab00020d6c6438da9007201ac080804b00ba45e46e78d3501ea046435a86f901023b046f7821505d90206005800106b6016c178916b1f2901ae1ac8005069a081202ec0010026002c1ac835b020202ac6bf804301e21b2c02dc223042a382c6f7854d040d012e075822d012e0534045834f049d00e67678ff480030d6400280011bda004c1ad82cf05ae0ad49158def00723fd47f681b70376373c0258d0b116e09548e9914280970d6c1ac9097000a004c00082d7059e0ad491580391fea012c7968e0b218a37bc159805b00ba11f470190c10a3e078202ecf9505d620b42be405b81d60d6c1ac909700020b5c16782b5245600e47fa8fed06a2012c7968143218a218c02880ab0f8210747ca80c08097050c0b1403986b20d6c16782b3040a0012000c01306b200141ad82cf05660004170809a80030d641ad82cf056a48ac159861505ae425c02d800b0096086c002813d0026025402e835500f2062c0e686bd0d7e1b0434b86c500021bd417682f30c7e00e4035809f03e202042838545036e1dec8c58d2f1bce358c28b8187080239dc345816f08fa13d204fc63f1a2a218c11a8e310a8e114a040c63f05ba07c4283854523163712035c0791e76342403582dd03e215146e2406ba102345201cc13d039a1b0c10d80391e2a0bbc02480091e7636c202ec35906b60b3c15982d700b6012c009800b000a0d4413b805d01023fb451f83ab00d502561ac835b022a0b5a035c009043600e409e8f150d0a00041ba405d84ee004c1ac835b05ae3fb414f405b86b2035c02d8c6d04ee017445880cf012a01aa02ec05b04ee0d641ad82d300b606ec13b8c6d01be002c025916b013e34bc67b8d151a060b7402e409fa102016e02d835122d60d3c0098359000a0d6c84b8f2d01370864026405b80b601ce009825a80bb03cc02e86b480b722dc06d818b00ae43d41ad81e880af062c627835504f21e2a000c6c51e6e095400080a88097016c009800b06b20d6c19b829301363384706804b054e0d4413b80731a9e027c0578dab02860b5a025c09b1c1a002c1ac800501620d3c05b805700f202c40c5800b027a004c0db81bb1ba2012c6a7903d0a2e1004201868b1c2e11f417540578162062c009800b05560aa405c81b70376015a05cc0b1069e026c706800b06b2001405bcdab05ba0812058c09b1c1a002c670805b00260d54039824b066e0a4c68680af1a9e039c63680cf1ba2009c43681251b5502be05c809f1b563fb43748dd1031e012a04fc049027a0b740ca83ed135a1f2c6d185b30c4e027c78a409b86b209cc1ad82d2811303bc156405b86b20d6c02d8227015d01ce06d809b012e353a02dce0d0016016c17f813d00260d64002835b045e0b746d580b106aa062c0db81bb1ba2012c6a7903d12be022428b80db00e6100420180eb1c2e015c23e82a905d64162058c35906b602da02dc01300160d641ad80b11c1a08bc16e8dab00b602de1a88fed05ad016e11782dd1b5604f4002805b069e3fb46c0817b0e0e1a94088405b845e0b746d5813d06aa06dc0dd8dd100b6145c2718a2c81630d6c1138359015f09cc405409f8a8e17a202dc0051a9e0cb438386c700b63c940ec922b1aa1026e6f680df1a2101ce35f80731e6e02a468840738d7e3cdc362805b00023c940ec80a92456345202dc21b03dd015e09e8d4f1ba2012c28b8143080601441dd8e16809737446a787c31b01004e0258359002609b4002805b01d601ec1ac833705263f1405b8e8d00ae01ae159831e80970d64009826d0096025c0bb807b000a040478583bf03a9016e1ac801304da012c04b817700f600141ad8f75232a34d402d81011e16075202dc115059e425c1e181b100e5015e0c982fd21260822025c359002609b40bb804b210240f2025c359002609b470383f703b500b6276804a8027004c276802d00970c14062402d80260d641758167062a00b414e809a805b0d642d7401381fe31b403d8359066e004c01680050526091c7f6894308ba45c4131901702fe36a4238837107f6268c2d28b7a805b004c636800b06b200141ad8351036e0b4c01691a70ebd))) (q (q (ReplayFast.packedGroup 6 0xb14053805a809302fc1f683f1068e18cc8f5879d0dba01240fb87510589016e0ed8d2c809301241e783ac8093012410085ad00b6163485782c50092080427b82ff07da18cc743840a80b701e415b83f080930024024805b00f210240fe408b89c20fea018c5e50061005608d80148113107c00a408584560052041c0b500290206125801480fb0e2c00a403f807e005203dc5e5033501e618b8014802f005c00a40098012005203bc5e5058d01d62f2873280e70a2c00a4071885a0052037c419002901b678e801480d70a0c00a40678bca3a0a032c5e51a19018e2f2807880c310a400a405d846e005202dc5790029015e8a7801480a7144c00a40518bb20052025c5bb002901262db8014808b17942f1404388460052020c41d002900ee20b8014806f17942b3402f884e0052014c12b025a01d40334019850a049a00bc009220d005600a84e5005d005600c8015007600dc01484ed005e005c0628b01082a084200ac03b003200a427680c50942010432e82b30612083c7ec8113088e118c00b839b0c3e42e41a788171fc60cbc15e91a7002a0a1c1c0865f1ace1e1c7ae82c680330064014404180520c1401d802909da041201dc02f0052138418289dc806f138c0174029815a00dc0144039869e0cbc007867a806f0d3c009c32f0cf603bc009402980520e6c01b8378805300a422386390cae01c400b803716f219c4592403789a600ba014c02f006e00a403f4015802e00540e240378676057a017c03717ea00bc19d4037805e074c276802f018a258a017c02f088e2c6c00b863314ae16cc32b86ff1fc6258c31c889d15720cac1cd834722c900be5b78b1b002e19c44b14015802a23f2014c4cf13b9002e0058368804f0c1407c4019860a1a1a00ace8d004e064c0178031098e00641b9803107ee3cac263811f0052009c00c83871d1a16fc03e85dd006e119c09b801504260b0200ac2d1002a07d201bc07d0bba00c41fb84c7023e00a401385bf0c261d547af40319d1a07cc7958231070e16fc018908b08d6184c2258053079601941ff80ed011e0c440288d77096a3af42ae40319d1a07cc7958231022604540328199012100a601383871e56064c0148e8d005f0b3400240298c4a14e400b829b092219241ea839a804f3a340f980191e560e1c2df865d004e3f040f283a900521924818806504f611147f185e280530cbc74681f3004e3f0400c8f2b03ca0ea415d825d070e019432b85bf02a202341ff84c706e5009e32e80191e5616fc0148551004e14a475f85270cae0554222402780323cac1c3832f006200bc01382bb022640c413f906f098e04da018ce8d070e00640f9832f056609ec12e831f02c2074a014ce8d1e5608c401440199d1a3cac11880190cba0acc37f830900530f242b74019888e0e1c7468019005218e43de90f2805300c47468f2b04620e1c2b78ed9059a00a2018c0191d1a111c31d82c10053064c00240199e9e111c1c38e8d0b7e005c2cd80190346064c014854f073600148088379059a1e441fb885518b619fc622849109ba057427840298032182c2238f2b1d1a16fc75a8029067e35dc242402988da3a347958231070e18fc25290f3070a045416582cd00a232b465c8cbb192e035c01d8141076601242b4401988da0e1c1ef807d07421474666836d198d005e1c480190682005c7fd839b05d612a4256843303f2005a00cc4e50619005e19a84e10619004e0048001232e0acc022400f8002003c1b1800901de2302007c0091baa013407c80050326003c18385c700c5003e002804d03260c0c180877300ed0026004805f00320baa005c00106c5002603d82e105520aac0008363002e0bdc05282e902d20a0c1e0828d009a0864007400186b60d64002801300020d3c02680f91eea0862000c07300520d641ad818b000222c47f68fd480030d6401480010316010a000c0390012062c00080291d9e004c005835906b63fb402081390062321c6518c5b19a6036c10a80368083051c03640318052062c7f68039006206746bf40318052062c7f6800b06b200e413c804b000208b41ad80411d9e004c018819d1c0900c60c58fed027200240188037042a0e7a01bc0611f6900c601b81391bde034c10a851100623802025c78b116d00e60c5800100523b3c116801300160d641ad8d4d189e354409e821500960d347f680411a66021c6af803900ae22da025c02906b2010e1ad8fed1faa0d5201cc03700121a4c6b185111ab600c61d98fb480530004116803100723194021818b0052250c021c00b0072010c6d88215009236a40258cf701be00d40188aab000208b40098359000a073427e86bf0d820eac79b86a300b634ec042869d228e10041ef80ef22d6371435587df076a37046df8fbd1b79016e6d48c6d182236843f38d69029603dc6e0402981ce0ab406780d500522aa2021c031208a000201cc031000241140058039042a088c018806a807300e4025800b155600041ac835b00ba3b04021805b05ba3454037818d1dd631b46e9406f81be00d464f8047000208b40098359000a0d6c6f884fd0d7a1afc1d586971e6e01bc6a880850ffe449c8a380a9158e17541e682510b061a041cc406f822a304202dc001006208b407782ad0bde016a02ec031000208b40448039008e00c4025800b1556000411680130556) (ReplayFast.packedGroup 6 0xb3401182c90a06087c461892b028205c47008ded0436009c03a8e030fea023c02f8002804f062c02c4007805200f400f8049000e26f40dc8027006208a48b8807501d20284281848700b6036405284130626029c45a4031804e00f4018801e804f001c0668067137a01d400dc487175d001e2b99077006e006c1a8804908ba070c0cb8c1d011a001c0c0401b806e012401e801f03560fbc83b809120620fd40b580990066078c1a880d900360d7400284d9004d00de024803d003e06ac1f780370062012401e801f03560fbc0c5809120620fd439e80190bba070c06c8383067229cc7b94037a0ee083402481ab031600f400f804d22e20fd4018809120621cf401b81150032036415c8249039e011201bc03d006e013c064805f1a9a382c6f7800304ca01da018c04908ba013c02f8007006209f4819404d80f616fc1e48e96809301348d38048809b00f43af804d065e007a026c52f007a1d7c00384508093014488c818b00c500f602a818b007a057c17c8048807b111c02a804d031600640e0803d00ca001c31c807509090196032803d00aa0b240af818b00910196032804d1ebd012602480d880cb01540c5804d00c7420402cc01903810156026800c80a301e400a404d807a013400c818b1fa500c61978323116a00c2026c2f9018e00f617c800a807300541758087034d008e00391d6804301bc5d7401f8afa079c2be8023065240443c38ea10e5a04ec02c804d002a00e4422803d003e21840e3835100421dd451d80090472033403640238afa187c01c80691e8e1e3c2d8804d0046111c00a8b6909c62d4c1988753174e3c041128051066e08e40048e9d1409013601c818b009a15f400689bd10ca21140e580a71a160674671404d8316059c01c81ab047900e62be81e70c3e00e456f8b6909ca0054011804d241e0a242718a050ea6080c5a9404d80722da401d91de8073013401c401f8afa079c1948861003e4042026c57d03ce01341998a0510c200860af84e300b228ec1018021164501361948318807315f40f3832920221e1c3968ea10072181c43040398afa00ec51d8059038d009e007840f06560c941f9401d83720362008c0270022062c01c805f003a0d8a01cc0110322062c00e8010804f062c00881eb034d00767d181a6801f007465e800f003a00e44a884e7004d00e6007801d09c613840448944804f02244a3401d807200740078080803b003c00e83f8801f009c65e802701f2003c1a7856c801f0154026806500c6025c1b1800f0466005460881b2812f009c19780f8809b015401384ed009a15b202ac055004e15b404b884880ab009c8fc404d85be009c001829903ae23ba013c307004e00e6269830500a9009e0138039002a026c4b2861f0ca1009e0268759004e091204dc30501a1025e07c8c390252051c175408ba3b600547f681ac80b7016c6df84711ce501e60c5838d047900a60b3800c8023062c006c01522ba003417580150022021c69a401180223fb403c401180220c1400640118022420467380f9056600a4045810b0b1a348a014c0112102339c07c8fe30051004600a81a5001a021c015400d8136025c00880790152027c7f680150146003453481ab088e3dcc30b81fb07d6068404e83548153027c03c8fed002a028c8ab81ab07de0a6a051c079013e3fb48408f5f017a015204fc0790022021a04bca6911d6025c04d811f002201e404381ab1fda00543d0844706622154006803b06ae3dd40a980371f5a2e2a04dd15b0029025e534815120fa01e40088fed00163e8405d8e990cae021c37f90310e8244e482f8f2b0355004600a801111d61034309860b002a25745348485012e00ec0038aeb08ba07d204bc1ab19ad02561f781aa8003036400081908123321c2778cd2811f03840718d0a8083010400a81a50082005417a894301d208741fe80a5078240c2020c04103160062021cda909de3702020c04300820292045cddb037e0052041c00906c901fe84080a3030101e60d28014803b03e431c80828033005403c834f06a20cdc2e3801d003210440af807f011608bc5178bcb1419022e2d285c7026a0ddc56f82990c662b942f4407f882201fc1bd9215074d01fe1e282af1ff6031200ec34f06a2000419b801c80f300541a7835100020cdc024801d800600742e3852d0f3219f403c8059045e0a6409a842480f30ddc14c8683054901262768015069e0d44000833700060c1c07c826b0646171c018829906ee48bc09a8396806308bc31990bd0f321bf4524875d09860b5200cc34f1ff605140134015802a00641348af904be0124263801915f23b6c018801500320c6c13440198092105400c405b88de417200cc049048201e400c836b0625006603c8049002a48f40ef89c900b6006203cc04900f20d7c00c4079802a00c431f81830062187c7a3878d0e721e3c3a1871d09c2217431380310c3e00542e385a5009213b41828e090bce1f5c32385490a8e21ec2f54015802a012202dc02100610126024803100b60a444d240498722012401889b91fc6265c01f82b114d101261c889b9134a27a40188fe3132e3c143cc867d0c3e3fdc4c640318062055c12c403181020124185824d098e055c1ec82ff07da18cc159840b065e00c41a391eb06fe080202dc4d300fd01261d6808b07be01241a680c304b6)) (q (ReplayFast.packedGroup 5 0xc01080130002001c001806f001612947a54003800a000c8d3800d000e004400a8009036e036200ac2c923b50026002800320ee00340c58001001200540e1835123b6335c06e82c32172083200ac00d000e007400140118026000c8d3800b000e11440068001002200fc1a890328027002c00680070002000c2b98013012626f40dc816b002200548a0801708e6180a00bc1ab07de40c200ac003020e121c37090ce8027002c0068007000a004c164835705ee0ae429780951ee5004e00380d9000615cc005800d000e00040db852f0356012c01d8071005e0e7403990670035002e0068007003e0c1c0af40058006002c84d81810026000400b8003001a3ce40dc800480270004041400b800200ec00b80071e96007a002c007001a070c0058005040a0104140401185f201f2006c0030022059a003c241005a000c00380fd001a004451f816d0115004600a8011001b00a400180010109001e001800100c2426c8ed4003800e000c41440079ebe000e0038003005611740034003801a000c00082f5000e052403581aa80070064840802300260424012800b064640443c886bb0312001c22e821f006a001c22e8013102e18fc00f802500160b3400c8001092a125c004837d01b2000c0478bf703760a840238042804b205c009863f003e001c22e84ef043d008e00988170c7e007c26981fe8027006440b800708ba04540118027004a00c400f8013019a19c426c8b5880630004018401380260dda012c0250065009e000803f004e007a019c001084a00c632c80e900b900960008351019a01f41f084d9003d008e0008023069200fc03e8351072d008e0038461102e11740188023004900c600c800106a2033403e8c15160500960008a8900ae01f40298a85066e3e3c0124023800200fc018801e8033205c0e0903d066e0d44183801f0032008c013803189a62c72013c0270ce23c143cc867d203e28da013c02707ad008e81e8023060e205c00f8001000e06ac0ff803b09a210d2011d03d03820cdc1a88007102e00041838019003e008c30f8609035600ec0974023860e205c31391eb0f3219f40118407004f134c1474023840a404200cc817060e0a542128377002640443c3872d1d42181c78c40138ce22a22003c013218a001c0064013803204740de8117022604fc7688012803300547f6823c8003006400080290cba00341208039048e056a00cc00109da03141828000802734746f48e06800f04740de4001800e004c00a800d00320c3c00280011f4601fc4a140198026005400880068027001c0c580190025001e003800d007a007c02481ab07be0fbc1fb826d1ebe) (ReplayFast.packedGroup 0 0x7800300020202001c0070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25029 : (runProg 6 (evenMask 217) (s25029,get4 s25029 0) p25029).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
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
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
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
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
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
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6109 := (m.poolC false [9, 15] [48] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h46 h47 h63 h64 h78 h80 h86 h90 h91 h96 h104 h106 h109 h128
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u26 := (R u90 Z1288 90)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u61 := (R u63 (R u57 (R u53 Z3116 53) 57) 63)
  have u127 := (R u63 Z3211 63)
  have good : Claims4 f s25029 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4178 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z947,Z5052,Z947,Z947⟩,⟨Z1977,(R Z5828 u109 109),Z1977,Z1977⟩,⟨(R u57 Z2922 57),(R (R (R Z7467 u64 64) u80 80) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4592 u109 109),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,(R Z5215 u91 91),Z1169,Z1169⟩,⟨Z2230,(R Z6342 u80 80),Z2230,Z2230⟩,Z3339⟩,⟨⟨(R u65 Z427 65),(R Z4773 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1449,(R Z5460 u91 91),Z1449,Z1449⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6775 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3594⟩,⟨⟨Z669,(R Z4898 u78 78),Z669,Z669⟩,⟨(R u106 Z1746 106),Z5574,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2735 53),(R (R Z7094 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4248,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),(R (R Z5097 u86 86) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u104 Z2065 104),Z5860,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R u57 Z2948 57),(R Z7584 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z237,(R Z4644 u109 109),Z237,Z237⟩,⟨(R Z1208 u32 32),Z5259,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2269 106),(R (R Z6446 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3412⟩,⟨⟨Z526,(R (R Z4808 u78 78) u91 91),Z526,Z526⟩,⟨Z1499,(R Z5488 u91 91),Z1499,Z1499⟩,⟨Z2634,(R (R Z6855 u64 64) u128 128),Z2634,Z2634⟩,Z3684⟩,⟨⟨Z716,(R Z4955 u91 91),Z716,Z716⟩,⟨Z1808,(R Z5684 u109 109),Z1808,Z1808⟩,⟨(R u117 Z2752 117),(R (R Z7187 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4388,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1041 53),(R Z5142 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u57 Z2095 57),Z6022,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3072,(R (R Z7687 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨Z306,Z4710,Z306,Z306⟩,⟨(R u90 Z1319 90),Z5293,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u47 Z2308 47),(R (R Z6568 u64 64) u128 128),(R u47 Z2308 47),(R u47 Z2308 47)⟩,Z3471⟩,⟨⟨(R u4 Z566 4),(R Z4846 u78 78),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u63 Z1568 63),(R Z5524 u109 109),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2675,(R Z6928 u46 46),Z2675,Z2675⟩,Z3776⟩,⟨⟨(R (R Z755 u80 80) u111 111),Z4976,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5734,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2787 117),(R (R Z7286 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R Z4042 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4490,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1129,(R Z5174 u86 86),Z1129,Z1129⟩,⟨(R u106 Z2180 106),Z6214,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7787 u46 46),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4748 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1358,(R Z5425 u91 91),Z1358,Z1358⟩,⟨(R u63 (R u47 Z2413 47) 63),Z6719,(R u63 (R u47 Z2413 47) 63),(R u63 (R u47 Z2413 47) 63)⟩,Z3545⟩,⟨⟨Z639,(R (R Z4878 u78 78) u109 109),Z639,Z639⟩,⟨(R (R u96 Z1654 96) u128 128),Z5554,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2707,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2707,Z2707⟩,Z3826⟩,⟨⟨(R u65 Z845 65),Z5027,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5800,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u117 Z2848 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4196 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),(R Z5064 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u104 Z2007 104),(R Z5833 u109 109),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u1 Z186 1),Z4600,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,(R Z5219 u91 91),Z1177,Z1177⟩,⟨(R Z2238 u111 111),Z6350,(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3353⟩,⟨⟨Z440,(R Z4778 u78 78),Z440,Z440⟩,⟨(R Z1471 u61 61),(R Z5474 u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2576,(R (R Z6789 u46 46) u80 80),Z2576,Z2576⟩,Z3613⟩,⟨⟨(R Z678 u46 46),(R Z4907 u86 86),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1761,Z5579,Z1761,Z1761⟩,⟨(R u117 Z2739 117),(R (R Z7127 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4338 u91 91) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),(R Z5104 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u104 Z2070 104),Z5954,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3001 57),Z7603,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z249,Z4658,Z249,Z249⟩,⟨(R u96 Z1226 96),(R Z5277 u109 109),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2273,(R (R Z6490 u64 64) u128 128),Z2273,Z2273⟩,Z3418⟩,⟨⟨(R Z543 u91 91),(R Z4814 u78 78),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1510,(R Z5492 u91 91),Z1510,Z1510⟩,⟨Z2647,(R (R Z6877 u64 64) u128 128),Z2647,Z2647⟩,Z3729⟩,⟨⟨(R u47 Z720 47),(R Z4960 u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1816,Z5702,Z1816,Z1816⟩,⟨(R u53 Z2757 53),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R Z3982 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4396,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5159 u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6044 u80 80),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3086,(R (R Z7711 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨Z322,Z4724,Z322,Z322⟩,⟨(R u90 Z1326 90),Z5298,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u106 Z2386 106),Z6634,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3495⟩,⟨⟨(R u68 Z586 68),(R Z4852 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u63 Z1572 63),Z5528,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨Z2684,(R Z6937 u80 80),Z2684,Z2684⟩,Z3786⟩,⟨⟨Z771,Z4997,Z771,Z771⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5747,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u53 Z2809 53),(R Z7297 u80 80),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z4056⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4518,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,(R Z5179 u86 86),Z1151,Z1151⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6236 u80 80),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3204,(R (R Z7796 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z4756 u78 78) u86 86),(R u104 (R u68 Z367 68) 104),(R u104 (R u68 Z367 68) 104)⟩,⟨Z1367,(R Z5443 u91 91),Z1367,Z1367⟩,⟨(R u63 (R u47 Z2420 47) 63),Z6736,(R u63 (R u47 Z2420 47) 63),(R u63 (R u47 Z2420 47) 63)⟩,Z3550⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4883 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z5559 u109 109),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2714,(R (R Z7052 u64 64) u128 128),Z2714,Z2714⟩,Z3830⟩,⟨⟨Z859,(R Z5033 u109 109),Z859,Z859⟩,⟨(R u104 Z1954 104),Z5809,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R Z2881 u64 64),(R Z7399 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4130 u86 86) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4220,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R Z5071 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2029 u111 111),Z5843,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u121 Z2938 121),(R (R Z7521 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z208 65),Z4610,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1181,Z5226,Z1181,Z1181⟩,⟨Z2242,(R (R Z6398 u64 64) u128 128),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4782 u78 78),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1479,(R Z5478 u91 91),Z1479,Z1479⟩,⟨Z2602,(R (R Z6805 u64 64) u128 128),Z2602,Z2602⟩,Z3641⟩,⟨⟨Z708,(R Z4918 u86 86),Z708,Z708⟩,⟨Z1789,Z5654,Z1789,Z1789⟩,⟨(R u117 Z2743 117),(R (R Z7151 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4351 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),(R Z5109 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u104 Z2076 104),(R Z5970 u80 80),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u63 (R u57 Z3011 57) 63),(R (R Z7632 u64 64) u128 128),(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4666,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),Z5283,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2279 106),Z6526,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3425⟩,⟨⟨(R u4 Z551 4),(R Z4819 u78 78),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),(R Z5497 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2661,(R Z6886 u80 80),Z2661,Z2661⟩,Z3737⟩,⟨⟨(R u47 Z724 47),(R Z4964 u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨(R u4 Z1828 4),Z5721,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R (R Z7226 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4406,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,(R (R Z5165 u86 86) u109 109),Z1084,Z1084⟩,⟨(R u106 Z2163 106),Z6106,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3099 u122 122) u128 128),(R (R Z7732 u64 64) u128 128),(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨Z329,(R Z4737 u78 78),Z329,Z329⟩,⟨(R (R u90 Z1337 90) u122 122),Z5304,(R (R u90 Z1337 90) u122 122),(R (R u90 Z1337 90) u122 122)⟩,⟨(R u47 Z2403 47),(R (R Z6686 u64 64) u128 128),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3505⟩,⟨⟨Z599,(R (R Z4868 u78 78) u109 109),Z599,Z599⟩,⟨(R u96 Z1587 96),(R Z5534 u109 109),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2695,(R (R Z6970 u64 64) u128 128),Z2695,Z2695⟩,Z3795⟩,⟨⟨(R Z781 u32 32),(R Z5004 u109 109),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u53 Z1885 53),(R Z5790 u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u63 (R u53 Z2820 53) 63),(R (R Z7319 u64 64) u128 128),(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩,Z4076⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4526,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1158,(R Z5185 u86 86),Z1158,Z1158⟩,⟨(R u47 Z2196 47),(R (R Z6292 u64 64) u128 128),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R Z3208 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4761 u78 78) u86 86),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),(R Z5449 u91 91),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z6747 u64 64) u128 128),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3579⟩,⟨⟨Z654,(R Z4887 u78 78),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5563 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2718,(R Z7064 u46 46),Z2718,Z2718⟩,Z3837⟩,⟨⟨(R Z888 u26 26),Z5039,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 Z1962 104),(R Z5817 u109 109),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u104 Z2904 104),(R Z7423 u80 80),(R u104 Z2904 104),(R u104 Z2904 104)⟩,(R Z4146 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4230,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R (R Z5093 u86 86) u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u104 Z2060 104),Z5848,(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u121 Z2943 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4626 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1186,Z5231,Z1186,Z1186⟩,⟨(R Z2264 u42 42),Z6422,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3384⟩,⟨⟨Z514,(R (R Z4804 u78 78) u91 91),Z514,Z514⟩,⟨Z1495,(R (R Z5483 u91 91) u109 109),Z1495,Z1495⟩,⟨(R Z2610 u122 122),(R (R Z6828 u64 64) u128 128),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3647⟩,⟨⟨(R u47 Z712 47),Z4930,(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1799,Z5676,Z1799,Z1799⟩,⟨(R u117 Z2748 117),(R (R Z7172 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3882⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4362 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1023,(R Z5113 u86 86),Z1023,Z1023⟩,⟨(R u104 Z2080 104),Z5990,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z3028 121),(R (R Z7666 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z281,Z4682,Z281,Z281⟩,⟨(R u121 Z1279 121),(R Z5288 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2284 106),Z6540,(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3446⟩,⟨⟨(R u4 Z560 4),(R Z4840 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,(R Z5504 u91 91),Z1564,Z1564⟩,⟨Z2666,(R Z6913 u46 46),Z2666,Z2666⟩,Z3756⟩,⟨⟨Z745,(R Z4971 u109 109),Z745,Z745⟩,⟨(R u68 Z1848 68),(R Z5726 u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2781 117),(R (R Z7256 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4414,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1098,(R (R Z5169 u86 86) u109 109),Z1098,Z1098⟩,⟨(R u106 Z2169 106),(R (R Z6166 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R Z3104 u122 122) u128 128),(R (R Z7762 u64 64) u128 128),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4744 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1346,(R Z5419 u91 91),Z1346,Z1346⟩,⟨(R u63 (R u47 Z2409 47) 63),(R (R Z6710 u64 64) u128 128),(R u63 (R u47 Z2409 47) 63),(R u63 (R u47 Z2409 47) 63)⟩,Z3538⟩,⟨⟨Z618,(R Z4873 u78 78),Z618,Z618⟩,⟨(R u96 Z1634 96),Z5539,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2703,(R (R Z7008 u64 64) u128 128),Z2703,Z2703⟩,Z3806⟩,⟨⟨Z811,(R Z5021 u109 109),Z811,Z811⟩,⟨(R u117 Z1909 117),Z5796,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2835 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩,Z4088⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4540,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1164,(R Z5208 u91 91),Z1164,Z1164⟩,⟨Z2219,(R Z6322 u80 80),Z2219,Z2219⟩,⟨Z3323,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4766 u78 78) u86 86),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u96 (R u90 Z1433 90) 96),(R Z5455 u91 91),(R u96 (R u90 Z1433 90) 96),(R u96 (R u90 Z1433 90) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6764 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3586⟩,⟨⟨Z660,(R Z4892 u78 78),Z660,Z660⟩,⟨Z1735,Z5568,Z1735,Z1735⟩,⟨(R u53 Z2726 53),(R Z7072 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3858⟩,⟨⟨Z935,Z5045,Z935,Z935⟩,⟨(R u104 Z1966 104),(R Z5821 u109 109),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u57 Z2917 57),(R (R (R Z7443 u64 64) u80 80) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R Z4162 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4182 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z956,Z5054,Z956,Z956⟩,⟨(R u47 Z1995 47),(R Z5829 u109 109),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u57 Z2926 57),(R (R (R Z7473 u64 64) u80 80) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z175,Z4594,Z175,Z175⟩,⟨Z1173,(R Z5216 u91 91),Z1173,Z1173⟩,⟨Z2235,(R (R (R Z6345 u64 64) u80 80) u128 128),Z2235,Z2235⟩,Z3341⟩,⟨⟨(R u65 Z428 65),(R Z4775 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1450,(R Z5461 u91 91),Z1450,Z1450⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3595⟩,⟨⟨(R Z675 u46 46),(R Z4899 u78 78),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R u106 Z1749 106),Z5575,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7106 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4314 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),(R (R Z5098 u86 86) u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u104 Z2066 104),Z5864,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u57 Z2951 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z242,Z4650,Z242,Z242⟩,⟨(R u96 Z1213 96),(R Z5260 u109 109),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2270 106),(R (R Z6448 u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3413⟩,⟨⟨Z532,(R (R Z4809 u78 78) u91 91),Z532,Z532⟩,⟨Z1500,(R Z5489 u91 91),Z1500,Z1500⟩,⟨Z2635,(R Z6859 u46 46),Z2635,Z2635⟩,Z3725⟩,⟨⟨Z717,(R Z4957 u91 91),Z717,Z717⟩,⟨Z1813,(R Z5685 u109 109),Z1813,Z1813⟩,⟨(R u53 Z2754 53),(R Z7191 u80 80),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3963⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4390 u109 109),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1043 53),(R Z5146 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u57 Z2100 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3073 u64 64),(R (R Z7696 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z310,Z4712,Z310,Z310⟩,⟨(R u90 Z1320 90),Z5294,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2313,(R (R Z6598 u64 64) u128 128),Z2313,Z2313⟩,Z3472⟩,⟨⟨(R u68 Z574 68),(R Z4847 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u63 Z1569 63),Z5525,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2677,(R (R Z6931 u64 64) u128 128),Z2677,Z2677⟩,Z3778⟩,⟨⟨(R (R Z756 u80 80) u111 111),Z4977,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R u68 Z1859 68),Z5735,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2806,Z2806⟩,(R Z4043 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4498,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1134,(R Z5175 u86 86),Z1134,Z1134⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z6230 u64 64) u128 128),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7790 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4749 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1361,(R Z5426 u91 91),Z1361,Z1361⟩,⟨(R u63 (R u47 Z2415 47) 63),(R (R Z6730 u64 64) u128 128),(R u63 (R u47 Z2415 47) 63),(R u63 (R u47 Z2415 47) 63)⟩,Z3546⟩,⟨⟨(R Z646 u78 78),(R (R Z4879 u78 78) u109 109),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R u96 (R Z1655 u80 80) 96) u128 128),Z5555,(R (R u96 (R Z1655 u80 80) 96) u128 128),(R (R u96 (R Z1655 u80 80) 96) u128 128)⟩,⟨Z2709,(R (R Z7036 u64 64) u128 128),Z2709,Z2709⟩,Z3827⟩,⟨⟨(R u65 Z849 65),(R Z5029 u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5804,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R Z2857 u127 127),(R (R Z7391 u64 64) u128 128),(R Z2857 u127 127),(R Z2857 u127 127)⟩,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4198,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u91 91),(R (R Z5065 u86 86) u109 109),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u104 Z2009 104),(R Z5835 u109 109),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u121 Z2935 121),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4604,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1178,(R Z5220 u91 91),Z1178,Z1178⟩,⟨Z2239,Z6354,Z2239,Z2239⟩,Z3355⟩,⟨⟨(R Z462 u42 42),(R Z4779 u78 78),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1472 u61 61),(R Z5475 u91 91),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2581,(R (R (R Z6792 u64 64) u80 80) u128 128),Z2581,Z2581⟩,Z3620⟩,⟨⟨Z705,(R Z4912 u86 86),Z705,Z705⟩,⟨Z1765,Z5581,Z1765,Z1765⟩,⟨(R u117 Z2740 117),(R Z7133 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4342 u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),(R Z5106 u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u104 Z2071 104),Z5958,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3002 57),(R (R Z7604 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z250,Z4662,Z250,Z250⟩,⟨(R u96 Z1228 96),Z5278,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2274,(R (R Z6492 u64 64) u128 128),Z2274,Z2274⟩,Z3420⟩,⟨⟨(R Z544 u91 91),(R Z4815 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1520,(R Z5494 u91 91),Z1520,Z1520⟩,⟨Z2649,(R Z6879 u46 46),Z2649,Z2649⟩,Z3732⟩,⟨⟨(R u47 Z721 47),(R Z4961 u91 91),(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1818,Z5705,Z1818,Z1818⟩,⟨(R u53 Z2758 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4398,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5161 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6074,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3087,(R (R Z7717 u64 64) u128 128),Z3087,Z3087⟩⟩,⟨⟨Z323,(R (R Z4733 u78 78) u86 86),Z323,Z323⟩,⟨(R u90 Z1328 90),Z5299,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u106 Z2391 106),(R (R Z6650 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3498⟩,⟨⟨(R u68 Z587 68),(R Z4854 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u63 Z1573 63),Z5529,(R u63 Z1573 63),(R u63 Z1573 63)⟩,⟨Z2692,(R (R Z6942 u46 46) u80 80),Z2692,Z2692⟩,Z3787⟩,⟨⟨Z773,Z4998,Z773,Z773⟩,⟨(R u68 Z1864 68),Z5748,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2810 53),(R Z7298 u80 80),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R Z4061 u91 91)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4520,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R Z5180 u86 86),Z1153,Z1153⟩,⟨(R (R u106 Z2188 106) u122 122),Z6274,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R Z7802 u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4757 u78 78) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1394,(R Z5445 u91 91),Z1394,Z1394⟩,⟨(R u63 (R u47 Z2421 47) 63),Z6738,(R u63 (R u47 Z2421 47) 63),(R u63 (R u47 Z2421 47) 63)⟩,Z3574⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4884 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1659,(R Z5560 u109 109),Z1659,Z1659⟩,⟨Z2715,(R Z7053 u80 80),Z2715,Z2715⟩,Z3832⟩,⟨⟨Z864,(R Z5034 u109 109),Z864,Z864⟩,⟨Z1955,Z5811,Z1955,Z1955⟩,⟨(R (R Z2883 u40 40) u64 64),(R Z7400 u80 80),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,(R Z4134 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4222 u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z976 4),(R (R Z5088 u86 86) u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u104 Z2057 104),Z5844,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2940 121),(R (R Z7530 u64 64) u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z212 65),Z4612,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1182,(R Z5227 u109 109),Z1182,Z1182⟩,⟨Z2248,(R (R Z6400 u64 64) u128 128),Z2248,Z2248⟩,Z3375⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R (R Z4799 u78 78) u91 91),(R u106 (R u90 Z476 90) 106),(R u106 (R u90 Z476 90) 106)⟩,⟨Z1481,(R Z5479 u91 91),Z1481,Z1481⟩,⟨(R Z2607 u122 122),Z6809,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3642⟩,⟨⟨(R u47 Z709 47),(R Z4919 u86 86),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨Z1790,(R Z5655 u109 109),Z1790,Z1790⟩,⟨(R u117 Z2744 117),(R (R Z7157 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4354 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),(R Z5110 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u104 Z2077 104),Z5974,(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u63 (R u57 Z3012 57) 63),(R (R Z7642 u64 64) u128 128),(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨(R Z277 u86 86),Z4668,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5285 u109 109),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u106 Z2280 106),(R (R Z6529 u64 64) u128 128),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3427⟩,⟨⟨(R u4 Z554 4),(R Z4822 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u90 Z1533 90),(R Z5500 u91 91),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2662,(R (R Z6900 u64 64) u128 128),Z2662,Z2662⟩,Z3738⟩,⟨⟨(R u47 Z725 47),Z4967,(R u47 Z725 47),(R u47 Z725 47)⟩,⟨(R u4 Z1833 4),Z5722,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),(R (R Z7237 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4408,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1088,(R (R Z5166 u86 86) u109 109),Z1088,Z1088⟩,⟨(R u106 Z2164 106),(R Z6109 u80 80),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3100 u122 122) u128 128),(R (R Z7740 u64 64) u128 128),(R (R Z3100 u122 122) u128 128),(R (R Z3100 u122 122) u128 128)⟩⟩,⟨⟨Z330,(R Z4740 u78 78),Z330,Z330⟩,⟨(R (R u90 Z1338 90) u122 122),Z5305,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u63 (R u47 Z2404 47) 63),(R (R Z6688 u64 64) u128 128),(R u63 (R u47 Z2404 47) 63),(R u63 (R u47 Z2404 47) 63)⟩,Z3527⟩,⟨⟨Z602,(R Z4869 u78 78),Z602,Z602⟩,⟨Z1593,Z5535,Z1593,Z1593⟩,⟨Z2697,(R (R Z6981 u64 64) u128 128),Z2697,Z2697⟩,Z3801⟩,⟨⟨(R Z782 u32 32),Z5005,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u117 Z1900 117),(R Z5792 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u63 (R u53 Z2821 53) 63),(R (R Z7331 u64 64) u128 128),(R u63 (R u53 Z2821 53) 63),(R u63 (R u53 Z2821 53) 63)⟩,Z4080⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4528,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1160,(R Z5187 u86 86),Z1160,Z1160⟩,⟨Z2198,(R Z6298 u80 80),Z2198,Z2198⟩,⟨(R u63 (R u47 Z3231 47) 63),(R (R Z7826 u64 64) u128 128),(R u63 (R u47 Z3231 47) 63),(R u63 (R u47 Z3231 47) 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4763 u78 78) u86 86),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5450 u91 91),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u104 Z2491 104),Z6751,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3581⟩,⟨⟨Z655,(R Z4889 u78 78),Z655,Z655⟩,⟨Z1706,(R Z5564 u109 109),Z1706,Z1706⟩,⟨(R u53 Z2721 53),(R (R Z7067 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3839⟩,⟨⟨(R u90 Z899 90),Z5040,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u104 Z1963 104),(R Z5818 u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2907 u128 128),(R Z7424 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩,(R Z4154 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4238,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R (R (R Z5094 u86 86) u91 91) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u104 Z2061 104),Z5850,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u121 Z2944 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4634 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1189,Z5232,Z1189,Z1189⟩,⟨(R Z2266 u42 42),Z6430,(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3385⟩,⟨⟨Z515,(R (R (R Z4805 u78 78) u91 91) u109 109),Z515,Z515⟩,⟨Z1496,(R (R Z5484 u91 91) u109 109),Z1496,Z1496⟩,⟨(R Z2611 u122 122),(R (R Z6838 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3651⟩,⟨⟨Z713,Z4935,Z713,Z713⟩,⟨Z1802,(R Z5680 u109 109),Z1802,Z1802⟩,⟨(R u117 Z2749 117),(R Z7173 u80 80),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3883⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4364 u91 91),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1027 53),(R Z5132 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 Z2081 104),Z5994,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 Z3039 121),(R (R Z7672 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z302,Z4686,Z302,Z302⟩,⟨(R u121 Z1280 121),(R Z5289 u109 109),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2285,Z6552,Z2285,Z2285⟩,Z3456⟩,⟨⟨(R u4 Z561 4),(R (R Z4841 u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1565,(R Z5506 u91 91),Z1565,Z1565⟩,⟨Z2667,(R (R Z6916 u64 64) u128 128),Z2667,Z2667⟩,Z3759⟩,⟨⟨Z748,Z4972,Z748,Z748⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5728 u109 109),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u117 Z2782 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,(R Z4032 u78 78)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4416,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1099,(R (R Z5170 u86 86) u109 109),Z1099,Z1099⟩,⟨(R u106 Z2173 106),(R (R Z6168 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7764 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4745 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1347,(R Z5420 u91 91),Z1347,Z1347⟩,⟨(R u47 Z2410 47),(R (R Z6712 u64 64) u128 128),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3539⟩,⟨⟨Z619,(R Z4874 u78 78),Z619,Z619⟩,⟨(R u96 Z1637 96),Z5540,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2704,(R (R Z7015 u64 64) u128 128),Z2704,Z2704⟩,Z3808⟩,⟨⟨(R u1 Z814 1),Z5022,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1913 117),Z5797,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2836 117),(R Z7358 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩,(R Z4090 u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4543,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1165,(R Z5210 u91 91),Z1165,Z1165⟩,⟨Z2223,(R Z6330 u80 80),Z2223,Z2223⟩,⟨Z3327,(R (R Z7848 u64 64) u128 128),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4769 u78 78) u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1438 96),(R (R Z5456 u91 91) u109 109),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6766,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3589⟩,⟨⟨Z663,(R Z4894 u78 78),Z663,Z663⟩,⟨(R Z1736 u42 42),Z5569,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2728 53),(R Z7077 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3859⟩,⟨⟨Z938,Z5048,Z938,Z938⟩,⟨Z1968,(R Z5823 u109 109),Z1968,Z1968⟩,⟨(R u57 Z2918 57),(R (R Z7449 u46 46) u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩,(R Z4166 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4184 u86 86),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u91 91),(R (R Z5058 u86 86) u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z2000 u40 40),(R Z5830 u109 109),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2927 57),(R (R (R Z7482 u64 64) u80 80) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z176 1),Z4596,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,(R Z5217 u91 91),Z1175,Z1175⟩,⟨(R Z2236 u111 111),(R (R (R Z6346 u64 64) u80 80) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,Z3351⟩,⟨⟨(R u65 Z430 65),(R (R Z4776 u78 78) u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1469 u61 61),(R Z5462 u91 91),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6781 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3596⟩,⟨⟨(R Z676 u46 46),(R Z4901 u78 78),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1750,Z5577,Z1750,Z1750⟩,⟨(R u117 Z2737 117),(R (R Z7117 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4327 u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z999 68),(R (R Z5099 u86 86) u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u104 Z2067 104),Z5866,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z2999,(R (R Z7596 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z243,Z4654,Z243,Z243⟩,⟨(R u96 Z1216 96),Z5265,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2271 106),Z6450,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3415⟩,⟨⟨(R Z540 u91 91),(R (R Z4810 u78 78) u91 91),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1508,(R Z5490 u91 91),Z1508,Z1508⟩,⟨Z2639,(R (R Z6862 u64 64) u128 128),Z2639,Z2639⟩,Z3726⟩,⟨⟨(R u47 Z718 47),(R (R Z4958 u91 91) u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1814,Z5689,Z1814,Z1814⟩,⟨(R u53 Z2755 53),(R Z7193 u80 80),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3966⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4392 u109 109),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5157 u86 86) u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2102 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z3074 u64 64),(R Z7701 u46 46),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z316,Z4714,Z316,Z316⟩,⟨(R u90 Z1322 90),Z5295,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z6626 u64 64) u128 128),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u68 Z580 68),(R Z4850 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1570,Z5526,Z1570,Z1570⟩,⟨Z2680,(R Z6934 u80 80),Z2680,Z2680⟩,Z3780⟩,⟨⟨(R Z757 u111 111),Z4993,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u68 Z1860 68),Z5736,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4044 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4502,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1135,(R Z5176 u86 86),Z1135,Z1135⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z6232 u64 64) u128 128),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R Z7792 u46 46),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1363,(R Z5428 u91 91),Z1363,Z1363⟩,⟨(R u63 (R u47 Z2417 47) 63),Z6732,(R u63 (R u47 Z2417 47) 63),(R u63 (R u47 Z2417 47) 63)⟩,Z3547⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4880 u78 78) u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5556,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2710,(R Z7038 u80 80),Z2710,Z2710⟩,Z3828⟩,⟨⟨(R u65 Z851 65),(R Z5030 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1949 u46 46),Z5807,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2859,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2859,Z2859⟩,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4200,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z969 u91 91),(R Z5066 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u104 Z2010 104),Z5838,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2936 121),(R (R Z7500 u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z206 65),Z4606,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1179,Z5223,Z1179,Z1179⟩,⟨(R Z2240 u111 111),Z6358,(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3357⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4780 u78 78),(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1473 u61 61),(R Z5476 u91 91),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2582,Z6798,Z2582,Z2582⟩,Z3633⟩,⟨⟨Z706,(R (R Z4913 u86 86) u109 109),Z706,Z706⟩,⟨Z1787,Z5582,Z1787,Z1787⟩,⟨(R u117 Z2741 117),(R (R Z7136 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4344 u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),(R (R Z5107 u86 86) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u104 Z2072 104),Z5962,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3003 57),(R (R Z7626 u64 64) u128 128),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z251,Z4664,Z251,Z251⟩,⟨(R Z1231 u86 86),Z5281,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2275,Z6496,Z2275,Z2275⟩,Z3422⟩,⟨⟨(R Z545 u91 91),(R Z4817 u78 78),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R (R Z1521 u26 26) u32 32),(R Z5495 u91 91),(R (R Z1521 u26 26) u32 32),(R (R Z1521 u26 26) u32 32)⟩,⟨Z2659,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2659,Z2659⟩,Z3733⟩,⟨⟨Z722,(R Z4962 u91 91),Z722,Z722⟩,⟨(R u4 Z1822 4),(R Z5717 u109 109),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),Z7220,(R u53 Z2759 53),(R u53 Z2759 53)⟩,(R (R Z3992 u78 78) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4402,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5162 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),(R (R Z6098 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3088,(R (R Z7726 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨Z327,(R Z4734 u78 78),Z327,Z327⟩,⟨(R u90 Z1331 90),Z5300,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6652 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3501⟩,⟨⟨(R u68 Z592 68),(R Z4856 u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u96 Z1581 96),Z5530,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2693,(R (R (R Z6945 u64 64) u80 80) u128 128),Z2693,Z2693⟩,Z3789⟩,⟨⟨(R Z779 u32 32),Z5000,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u53 Z1874 53),Z5750,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u63 (R u53 Z2817 53) 63),(R (R Z7303 u46 46) u80 80),(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩,(R Z4064 u91 91)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4522 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,(R Z5181 u86 86),Z1155,Z1155⟩,⟨Z2189,(R Z6278 u46 46),Z2189,Z2189⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R Z7811 u64 64) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4759 u78 78) u86 86),(R u104 (R u68 Z373 68) 104),(R u104 (R u68 Z373 68) 104)⟩,⟨(R (R Z1415 u26 26) u32 32),(R (R Z5446 u91 91) u109 109),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2454,Z6740,Z2454,Z2454⟩,Z3575⟩,⟨⟨(R Z651 u109 109),(R Z4885 u78 78),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u1 Z1663 1),(R Z5561 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2716,Z7056,Z2716,Z2716⟩,Z3833⟩,⟨⟨Z877,Z5037,Z877,Z877⟩,⟨Z1959,Z5812,Z1959,Z1959⟩,⟨(R u104 Z2895 104),(R (R (R Z7410 u64 64) u80 80) u128 128),(R u104 Z2895 104),(R u104 Z2895 104)⟩,(R Z4136 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4226,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R (R Z5090 u86 86) u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u104 Z2058 104),Z5845,(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2941 121),(R (R Z7545 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z213 65),Z4616,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1183,Z5228,Z1183,Z1183⟩,⟨Z2259,Z6406,Z2259,Z2259⟩,Z3376⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R (R Z4801 u78 78) u91 91),(R u106 (R u90 Z482 90) 106),(R u106 (R u90 Z482 90) 106)⟩,⟨Z1485,(R (R Z5481 u91 91) u109 109),Z1485,Z1485⟩,⟨(R Z2608 u122 122),(R (R Z6817 u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3644⟩,⟨⟨Z710,Z4923,Z710,Z710⟩,⟨Z1796,(R Z5672 u109 109),Z1796,Z1796⟩,⟨(R u117 Z2745 117),(R (R Z7166 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3880⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4358 u91 91),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),(R Z5111 u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u104 Z2078 104),Z5978,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u57 Z3014 57),(R (R Z7651 u64 64) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z4674,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5286 u109 109),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u106 Z2281 106),(R (R Z6530 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3428⟩,⟨⟨(R u4 Z555 4),(R Z4823 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 (R u90 Z1539 90) 96),(R Z5501 u91 91),(R u96 (R u90 Z1539 90) 96),(R u96 (R u90 Z1539 90) 96)⟩,⟨Z2663,(R Z6902 u80 80),Z2663,Z2663⟩,Z3739⟩,⟨⟨Z742,Z4968,Z742,Z742⟩,⟨(R u4 Z1834 4),Z5723,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),(R Z7244 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4410,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1093,(R (R Z5167 u86 86) u109 109),Z1093,Z1093⟩,⟨(R u106 Z2166 106),(R Z6110 u80 80),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3101 u122 122) u128 128),(R (R Z7747 u64 64) u128 128),(R (R Z3101 u122 122) u128 128),(R (R Z3101 u122 122) u128 128)⟩⟩,⟨⟨Z332,(R Z4742 u78 78),Z332,Z332⟩,⟨(R (R u90 Z1339 90) u122 122),Z5307,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨(R u47 Z2406 47),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3531⟩,⟨⟨Z609,(R Z4870 u78 78),Z609,Z609⟩,⟨(R (R Z1605 u91 91) u127 127),Z5537,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2699,(R (R Z6991 u64 64) u128 128),Z2699,Z2699⟩,Z3803⟩,⟨⟨(R Z783 u32 32),Z5009,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u117 Z1903 117),(R Z5793 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2822 53),Z7333,(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z4086⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4530,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1161,(R Z5188 u86 86),Z1161,Z1161⟩,⟨(R u47 Z2207 47),(R Z6302 u80 80),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4764 u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 (R u90 Z1431 90) 96),(R Z5451 u91 91),(R u96 (R u90 Z1431 90) 96),(R u96 (R u90 Z1431 90) 96)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6755,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,Z3583⟩,⟨⟨Z657,(R Z4890 u78 78),Z657,Z657⟩,⟨Z1712,Z5566,Z1712,Z1712⟩,⟨(R u53 Z2722 53),(R Z7070 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3841⟩,⟨⟨(R Z913 u86 86),Z5042,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u104 Z1964 104),(R Z5819 u109 109),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u57 Z2914 57),(R Z7429 u80 80),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R (R Z4158 u86 86) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4242,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z986 4),(R (R Z5095 u86 86) u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u104 Z2062 104),Z5855,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7566 u64 64) u128 128),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨Z225,(R Z4638 u109 109),Z225,Z225⟩,⟨Z1195,Z5233,Z1195,Z1195⟩,⟨Z2267,Z6442,Z2267,Z2267⟩,Z3386⟩,⟨⟨Z517,(R (R Z4806 u78 78) u91 91),Z517,Z517⟩,⟨Z1497,(R (R Z5485 u91 91) u109 109),Z1497,Z1497⟩,⟨Z2613,(R Z6844 u46 46),Z2613,Z2613⟩,Z3675⟩,⟨⟨(R u47 Z714 47),(R Z4952 u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1803,(R Z5681 u109 109),Z1803,Z1803⟩,⟨(R u117 Z2750 117),Z7179,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4374,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5134 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u104 Z2082 104),Z6002,(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R (R Z3050 u91 91) u127 127),(R (R Z7681 u64 64) u128 128),(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z303,Z4699,Z303,Z303⟩,⟨(R u90 Z1315 90),(R Z5290 u109 109),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2287,(R Z6556 u46 46),Z2287,Z2287⟩,Z3469⟩,⟨⟨(R u4 Z563 4),(R Z4842 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u63 Z1566 63),Z5521,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2668,(R Z6917 u80 80),Z2668,Z2668⟩,Z3762⟩,⟨⟨(R (R Z753 u80 80) u111 111),Z4974,(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R u68 Z1853 68),(R Z5729 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2784 117),(R (R Z7271 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,(R Z4038 u78 78)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4478,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,(R Z5172 u86 86),Z1100,Z1100⟩,⟨(R u106 Z2175 106),(R Z6174 u80 80),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4746 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1349,(R (R Z5423 u91 91) u109 109),Z1349,Z1349⟩,⟨(R u63 (R u47 Z2411 47) 63),(R Z6716 u80 80),(R u63 (R u47 Z2411 47) 63),(R u63 (R u47 Z2411 47) 63)⟩,Z3540⟩,⟨⟨Z621,(R (R Z4876 u78 78) u109 109),Z621,Z621⟩,⟨(R u96 Z1643 96),(R Z5551 u109 109),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2705,(R (R Z7021 u64 64) u128 128),Z2705,Z2705⟩,Z3809⟩,⟨⟨(R u65 Z840 65),Z5025,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u109 109),Z5798,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2844 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R Z4092 u109 109)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4548,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1166,(R Z5211 u91 91),Z1166,Z1166⟩,⟨Z2224,(R (R Z6334 u46 46) u80 80),Z2224,Z2224⟩,⟨Z3331,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z418 65),(R Z4770 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1439 96),(R Z5457 u91 91),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6767,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3591⟩,⟨⟨Z664,(R Z4895 u78 78),Z664,Z664⟩,⟨(R Z1738 u42 42),Z5570,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2729 53),(R (R Z7078 u46 46) u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3860⟩,⟨⟨Z940,Z5049,Z940,Z940⟩,⟨Z1970,(R Z5824 u109 109),Z1970,Z1970⟩,⟨(R u57 Z2920 57),(R (R (R Z7452 u64 64) u80 80) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R Z4168 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4194 u91 91),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R Z5059 u86 86),Z966,Z966⟩,⟨(R u104 Z2004 104),(R Z5832 u109 109),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2928 57),(R (R Z7484 u46 46) u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z180 1),Z4598,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R Z5218 u91 91),Z1176,Z1176⟩,⟨(R Z2237 u111 111),(R (R (R Z6348 u64 64) u80 80) u128 128),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3352⟩,⟨⟨(R u65 Z431 65),(R Z4777 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u61 61),(R (R Z5473 u91 91) u109 109),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2560,(R Z6783 u80 80),Z2560,Z2560⟩,Z3601⟩,⟨⟨(R Z677 u46 46),(R (R Z4906 u86 86) u91 91),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u106 Z1755 106),Z5578,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u117 Z2738 117),(R Z7124 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4334 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),(R (R Z5100 u86 86) u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u104 Z2068 104),Z5869,(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u63 (R u57 Z3000 57) 63),(R Z7601 u46 46),(R u63 (R u57 Z3000 57) 63),(R u63 (R u57 Z3000 57) 63)⟩⟩,⟨⟨Z248,Z4656,Z248,Z248⟩,⟨(R u96 Z1217 96),Z5266,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u106 Z2272 106),(R (R Z6489 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3417⟩,⟨⟨Z541,(R (R Z4811 u78 78) u91 91),Z541,Z541⟩,⟨Z1509,(R Z5491 u91 91),Z1509,Z1509⟩,⟨Z2645,(R (R Z6868 u64 64) u128 128),Z2645,Z2645⟩,Z3727⟩,⟨⟨Z719,(R Z4959 u91 91),Z719,Z719⟩,⟨Z1815,Z5690,Z1815,Z1815⟩,⟨(R u53 Z2756 53),(R (R Z7198 u46 46) u80 80),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R Z3976 u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4394,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5158 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6040,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3075 u64 64),(R (R Z7704 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z321,Z4722,Z321,Z321⟩,⟨(R u90 Z1325 90),Z5296,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u106 Z2385 106),(R (R Z6628 u64 64) u128 128),(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3491⟩,⟨⟨(R u68 Z581 68),(R (R Z4851 u78 78) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u63 Z1571 63),Z5527,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2683,(R Z6935 u80 80),Z2683,Z2683⟩,Z3784⟩,⟨⟨Z762,(R Z4994 u109 109),Z762,Z762⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5745,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u63 (R u53 Z2808 53) 63),(R Z7295 u80 80),(R u63 (R u53 Z2808 53) 63),(R u63 (R u53 Z2808 53) 63)⟩,(R Z4052 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4508,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1137,(R Z5178 u86 86),Z1137,Z1137⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6234 u80 80),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7793 u46 46) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4754 u78 78) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1364,(R Z5429 u91 91),Z1364,Z1364⟩,⟨(R u63 (R u47 Z2418 47) 63),(R Z6733 u80 80),(R u63 (R u47 Z2418 47) 63),(R u63 (R u47 Z2418 47) 63)⟩,Z3548⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4881 u78 78) u109 109),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5557,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2713,Z7042,Z2713,Z2713⟩,Z3829⟩,⟨⟨(R u65 Z854 65),(R Z5032 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1952 104),Z5808,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R Z2880 u40 40) u64 64),(R (R Z7397 u64 64) u128 128),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,(R Z4122 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4218,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z970,(R Z5070 u86 86),Z970,Z970⟩,⟨(R u104 Z2013 104),Z5839,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2937 121),(R (R Z7511 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z207 65),Z4608,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1180,Z5224,Z1180,Z1180⟩,⟨(R Z2241 u111 111),Z6394,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3359⟩,⟨⟨(R (R Z465 u26 26) u42 42),(R Z4781 u78 78),(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨Z1476,(R Z5477 u91 91),Z1476,Z1476⟩,⟨Z2598,(R Z6802 u46 46),Z2598,Z2598⟩,Z3635⟩,⟨⟨Z707,(R Z4914 u86 86),Z707,Z707⟩,⟨Z1788,Z5584,Z1788,Z1788⟩,⟨(R u117 Z2742 117),(R (R Z7144 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4346 u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),(R Z5108 u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u104 Z2073 104),Z5966,(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u63 (R u57 Z3010 57) 63),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨Z254,Z4665,Z254,Z254⟩,⟨Z1235,Z5282,Z1235,Z1235⟩,⟨Z2278,Z6514,Z2278,Z2278⟩,Z3424⟩,⟨⟨(R u4 Z548 4),(R (R Z4818 u78 78) u109 109),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u90 Z1527 90) 96),(R Z5496 u91 91),(R u96 (R u90 Z1527 90) 96),(R u96 (R u90 Z1527 90) 96)⟩,⟨Z2660,(R (R Z6883 u64 64) u128 128),Z2660,Z2660⟩,Z3735⟩,⟨⟨(R u47 Z723 47),(R Z4963 u91 91),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨(R u4 Z1827 4),Z5718,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),(R Z7223 u46 46),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R Z3994 u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4404,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1070 u86 86),(R Z5163 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u121 Z2125 121),(R (R Z6100 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3098,(R (R (R Z7729 u46 46) u64 64) u128 128),Z3098,Z3098⟩⟩,⟨⟨Z328,(R (R Z4736 u78 78) u91 91),Z328,Z328⟩,⟨(R (R u90 Z1336 90) u122 122),Z5303,(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u47 Z2402 47),Z6682,(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3503⟩,⟨⟨(R Z595 u80 80),(R Z4857 u78 78),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1582 96),Z5533,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2694,(R (R Z6958 u64 64) u128 128),Z2694,Z2694⟩,Z3792⟩,⟨⟨Z780,Z5003,Z780,Z780⟩,⟨(R u53 Z1879 53),(R Z5789 u109 109),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z4068⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4524 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1157,(R Z5184 u86 86),Z1157,Z1157⟩,⟨(R u47 Z2194 47),(R Z6280 u46 46),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R (R Z7814 u46 46) u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R (R Z4760 u78 78) u86 86) u109 109),(R u104 (R u68 Z379 68) 104),(R u104 (R u68 Z379 68) 104)⟩,⟨(R Z1418 u26 26),(R Z5447 u91 91),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u47 Z2461 47),(R Z6744 u46 46),(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3577⟩,⟨⟨Z653,(R Z4886 u78 78),Z653,Z653⟩,⟨(R u65 Z1689 65),(R Z5562 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2717,Z7058,Z2717,Z2717⟩,Z3835⟩,⟨⟨(R Z885 u26 26),Z5038,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z1961 104),Z5814,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2901 104),(R (R (R Z7422 u64 64) u80 80) u128 128),(R u104 Z2901 104),(R u104 Z2901 104)⟩,(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4228,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R (R Z5091 u86 86) u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z2059 104),Z5847,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2942 121),(R (R Z7551 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4622 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1185,Z5230,Z1185,Z1185⟩,⟨Z2261,Z6412,Z2261,Z2261⟩,Z3382⟩,⟨⟨Z493,(R (R Z4802 u78 78) u91 91),Z493,Z493⟩,⟨Z1487,(R (R Z5482 u91 91) u109 109),Z1487,Z1487⟩,⟨Z2609,Z6819,Z2609,Z2609⟩,Z3645⟩,⟨⟨Z711,(R Z4929 u109 109),Z711,Z711⟩,⟨Z1797,Z5673,Z1797,Z1797⟩,⟨(R u117 Z2747 117),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3881⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4359 u91 91),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5112 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 Z2079 104),Z5986,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z3027 121),(R (R Z7659 u64 64) u128 128),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z4678,(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5287 u109 109),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u106 Z2282 106),(R (R Z6532 u64 64) u128 128),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3430⟩,⟨⟨(R u4 Z557 4),(R Z4824 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1553,(R Z5503 u91 91),Z1553,Z1553⟩,⟨Z2665,Z6906,Z2665,Z2665⟩,Z3741⟩,⟨⟨Z743,Z4970,Z743,Z743⟩,⟨(R u4 Z1838 4),(R Z5725 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2780 117),(R (R Z7247 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4411,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1096,(R (R Z5168 u86 86) u109 109),Z1096,Z1096⟩,⟨(R u106 Z2167 106),(R Z6154 u46 46),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3102 u122 122),(R (R Z7753 u64 64) u128 128),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z334,(R (R Z4743 u78 78) u109 109),Z334,Z334⟩,⟨(R (R u90 Z1340 90) u122 122),Z5310,(R (R u90 Z1340 90) u122 122),(R (R u90 Z1340 90) u122 122)⟩,⟨(R u63 (R u47 Z2407 47) 63),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u63 (R u47 Z2407 47) 63),(R u63 (R u47 Z2407 47) 63)⟩,Z3534⟩,⟨⟨Z615,(R Z4872 u78 78),Z615,Z615⟩,⟨(R u96 Z1633 96),Z5538,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2700,(R (R Z7000 u64 64) u128 128),Z2700,Z2700⟩,Z3805⟩,⟨⟨(R Z784 u32 32),Z5010,(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u117 Z1907 117),(R Z5794 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2833 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩,Z4087⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4538,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1163,(R Z5190 u86 86),Z1163,Z1163⟩,⟨Z2217,(R Z6306 u80 80),Z2217,Z2217⟩,⟨Z3317,(R (R Z7832 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4765 u78 78) u86 86),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u96 (R u90 Z1432 90) 96),(R Z5452 u91 91),(R u96 (R u90 Z1432 90) 96),(R u96 (R u90 Z1432 90) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6763 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3585⟩,⟨⟨Z658,(R Z4891 u78 78),Z658,Z658⟩,⟨(R Z1734 u42 42),Z5567,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u53 Z2725 53),(R Z7071 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3854⟩,⟨⟨Z917,Z5044,Z917,Z917⟩,⟨(R u104 Z1965 104),(R Z5820 u109 109),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u57 Z2916 57),(R (R (R Z7433 u64 64) u80 80) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4161 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4246,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),(R (R Z5096 u86 86) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u104 Z2064 104),Z5857,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u57 Z2947 57),(R (R Z7577 u64 64) u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z228,(R Z4642 u109 109),Z228,Z228⟩,⟨(R Z1203 u32 32),Z5251,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2268 u42 42),(R (R Z6445 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3390⟩,⟨⟨Z518,(R (R Z4807 u78 78) u91 91),Z518,Z518⟩,⟨Z1498,(R (R Z5486 u91 91) u109 109),Z1498,Z1498⟩,⟨Z2623,(R (R Z6847 u64 64) u128 128),Z2623,Z2623⟩,Z3677⟩,⟨⟨(R u47 Z715 47),(R Z4954 u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1805,(R Z5683 u109 109),Z1805,Z1805⟩,⟨(R u117 Z2751 117),(R Z7184 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4378,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z5135 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2083,(R Z6014 u46 46),Z2083,Z2083⟩,⟨Z3052,(R (R (R Z7684 u46 46) u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z304,Z4704,Z304,Z304⟩,⟨(R u90 Z1317 90),Z5292,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2293,(R (R Z6566 u64 64) u128 128),Z2293,Z2293⟩,Z3470⟩,⟨⟨(R u4 Z564 4),(R Z4845 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1567,Z5523,Z1567,Z1567⟩,⟨Z2671,Z6923,Z2671,Z2671⟩,Z3763⟩,⟨⟨(R (R Z754 u80 80) u111 111),Z4975,(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R u68 Z1854 68),(R Z5730 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2785 117),(R (R Z7277 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,(R Z4041 u78 78)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4482 u109 109),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,(R Z5173 u86 86),Z1101,Z1101⟩,⟨(R u106 Z2177 106),Z6206,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R Z7768 u64 64) u128 128),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4747 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1352,(R Z5424 u91 91),Z1352,Z1352⟩,⟨(R u47 Z2412 47),Z6718,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3543⟩,⟨⟨Z637,(R (R Z4877 u78 78) u109 109),Z637,Z637⟩,⟨(R u96 (R Z1653 u80 80) 96),Z5552,(R u96 (R Z1653 u80 80) 96),(R u96 (R Z1653 u80 80) 96)⟩,⟨Z2706,(R (R Z7030 u64 64) u128 128),Z2706,Z2706⟩,Z3823⟩,⟨⟨(R u65 Z843 65),Z5026,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,Z5799,Z1924,Z1924⟩,⟨(R u117 Z2845 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,Z4094⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4590 u109 109),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,(R (R Z5214 u91 91) u109 109),Z1167,Z1167⟩,⟨Z2225,(R (R Z6336 u46 46) u80 80),Z2225,Z2225⟩,Z3337⟩,⟨⟨(R u65 Z424 65),(R Z4772 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1447,(R Z5458 u91 91),Z1447,Z1447⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6769,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3593⟩,⟨⟨Z666,(R Z4896 u78 78),Z666,Z666⟩,⟨(R u106 Z1743 106),Z5572,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2732 53),(R (R (R Z7081 u64 64) u80 80) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3861⟩,⟨⟨Z941,Z5051,Z941,Z941⟩,⟨Z1975,(R Z5825 u109 109),Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R (R (R Z7460 u64 64) u80 80) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R Z4174 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25029 ok25029)
