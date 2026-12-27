import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s27582 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 783713205641134110) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 1135026961187029036) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 138003609256028) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040714415) (lf 140752388292696) (lf 16040714415) (lf 16040714415))) (node (node (lf 1646737) (lf 1135002772535476270) (lf 1646737) (lf 1646737)) (node (lf 105015240155279) (lf 8486484160886587736122) (lf 105015240155279) (lf 105015240155279)) (node (lf 14832836805) (lf 87970996731924) (lf 14832836805) (lf 14832836805)) (lf 2072827)) (node (node (lf 11879587985) (lf 1144031962157006934) (lf 11879587985) (lf 11879587985)) (node (lf 9224227824150619963546) (lf 9298194960918998990938) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1810651) (lf 792721505682587674) (lf 1810651) (lf 1810651)) (lf 3162395)) (node (node (lf 14832378011) (lf 837756400163045406) (lf 14832378011) (lf 14832378011)) (node (lf 56630151012419) (lf 124807724400708) (lf 56630151012419) (lf 56630151012419)) (node (lf 66527500754985) (lf 1153022670817132582) (lf 66527500754985) (lf 66527500754985)) (lf 3359067))) (node (node (node (lf 1204359) (lf 86870345056286) (lf 1204359) (lf 1204359)) (node (lf 7046766629) (lf 8412553062806469427246) (lf 7046766629) (lf 7046766629)) (node (lf 43435743043599) (lf 8117243009348296425484) (lf 43435743043599) (lf 43435743043599)) (lf 1153052362330144976)) (node (node (lf 13624270987) (lf 1035930177937129530) (lf 13624270987) (lf 13624270987)) (node (lf 3288719401) (lf 927853681478058060) (lf 3288719401) (lf 3288719401)) (node (lf 135804250415303) (lf 140750105313300) (lf 135804250415303) (lf 135804250415303)) (lf 1720444884832141422)) (node (node (lf 151734014066692) (lf 125353252028516) (lf 151734014066692) (lf 151734014066692)) (node (lf 8523341871) (lf 1022399588180606988) (lf 8523341871) (lf 8523341871)) (node (lf 140202699514015) (lf 846768000148668454) (lf 140202699514015) (lf 140202699514015)) (lf 3260711)) (node (node (lf 34636696870935) (lf 9298122870339612098590) (lf 34636696870935) (lf 34636696870935)) (node (lf 8486466157489772093574) (lf 1022418281623388198) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 8117450194722365145136) (lf 909355) (lf 909355)) (lf 3457381))) (node (node (node (lf 1613957) (lf 113258757996588) (lf 1613957) (lf 1613957)) (node (lf 3959791659) (lf 963865985822670894) (lf 3959791659) (lf 3959791659)) (node (lf 8191291231262545068174) (lf 1153035863212032012) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 2023651)) (node (node (lf 81604190059559036492267526) (lf 1035940073541779532) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12819308695) (lf 1144026463994839116) (lf 12819308695) (lf 12819308695)) (node (lf 5973401673) (lf 747685509140365334) (lf 5973401673) (lf 5973401673)) (lf 3293443)) (node (node (lf 1677910037) (lf 139646903238776) (lf 1677910037) (lf 1677910037)) (node (lf 1144019321196232862) (lf 124805308334094) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1859747) (lf 882809991307231294) (lf 1859747) (lf 1859747)) (lf 3375425)) (node (node (lf 122606218076311) (lf 1026916379263352876) (lf 122606218076311) (lf 122606218076311)) (node (lf 15638012103) (lf 1022424879901212728) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 1153029269363392572) (lf 2056363) (lf 2056363)) (lf 3424627))) (node (node (node (lf 598033) (lf 837765197128482862) (lf 598033) (lf 598033)) (node (lf 90673421238057828838834188) (lf 8043699252721969889338) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728595) (lf 140748226936846) (lf 1728595) (lf 1728595)) (lf 17114783975)) (node (node (lf 7600842271574581174406) (lf 113258758340686) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1405189058262794264) (lf 981902374564741206) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 122610379350171) (lf 1153022669743390742) (lf 122610379350171) (lf 122610379350171)) (lf 3293453)) (node (node (lf 10404224882845061103626) (lf 6862972508620426952734) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1613893) (lf 124809469149206) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 122060287508568) (lf 57731273252903) (lf 57731273252903)) (lf 3457357)) (node (node (lf 2617548835) (lf 112158239719468) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 124809469526084) (lf 13758980291) (lf 13758980291)) (node (lf 1957999) (lf 1153049060707205182) (lf 1957999) (lf 1957999)) (lf 3473789)))) (node (node (node (node (lf 548871) (lf 918821194462494750) (lf 548871) (lf 548871)) (node (lf 15503532199) (lf 1135032458745249836) (lf 15503532199) (lf 15503532199)) (node (lf 114912724033677) (lf 17181728990) (lf 114912724033677) (lf 114912724033677)) (node (lf 17248936113) (lf 140753059430504) (lf 17248936113) (lf 17248936113))) (node (node (lf 7379454317793767374980) (lf 918836587491065914) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 8486529196882861523002) (lf 105015105904783) (lf 105015105904783)) (node (lf 14765670596) (lf 96767761055764) (lf 14765670596) (lf 14765670596)) (lf 2072701)) (node (node (lf 1204243) (lf 1035947769988956250) (lf 1204243) (lf 1204243)) (node (lf 4094124077) (lf 9372081016405773746266) (lf 4094124077) (lf 4094124077)) (node (lf 1810637) (lf 7010555466210603302938) (lf 1810637) (lf 1810637)) (lf 3359007)) (node (node (lf 12684894349) (lf 7896125284738862252062) (lf 12684894349) (lf 12684894349)) (node (lf 98531217785703672605851654) (lf 124809335013468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 1153035864956862502) (lf 15638257893) (lf 15638257893)) (lf 3490139))) (node (node (node (lf 1335435) (lf 1134993975837704199) (lf 1335435) (lf 1335435)) (node (lf 11342766245) (lf 9371783754641110941742) (lf 11342766245) (lf 11342766245)) (node (lf 114912858300615) (lf 855771899526365196) (lf 114912858300615) (lf 114912858300615)) (lf 1153052362061512880)) (node (node (lf 1155085) (lf 1135009369739460666) (lf 1155085) (lf 1155085)) (node (lf 11879702697) (lf 963882478497087564) (lf 11879702697) (lf 11879702697)) (node (lf 122609976631447) (lf 990896377800671252) (lf 122609976631447) (lf 122609976631447)) (lf 14093884496544902529086)) (node (node (lf 47830836371475) (lf 1144039658604183652) (lf 47830836371475) (lf 47830836371475)) (node (lf 69823216705567) (lf 1022408384273760268) (lf 69823216705567) (lf 69823216705567)) (node (lf 1144036915530023070) (lf 828759099197292592) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522861)) (node (node (lf 1288063580368977934) (lf 9371927861033094037534) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 5436416071) (lf 1022435873809694758) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 1153035865627951152) (lf 1958125) (lf 1958125)) (lf 3457383))) (node (node (node (lf 319495) (lf 119855827861548) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 981880384332185646) (lf 12550791339) (lf 12550791339)) (node (lf 8781650092016033906830) (lf 140747017977870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1859795)) (node (node (lf 81605370723245044522893318) (lf 1135019265344110668) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12819161239) (lf 8486466157483194499150) (lf 12819161239) (lf 12819161239)) (node (lf 8120901657) (lf 855771900197453846) (lf 8120901657) (lf 8120901657)) (lf 3547567)) (node (node (lf 5972893717) (lf 1144052852877934716) (lf 5972893717) (lf 5972893717)) (node (lf 4094107697) (lf 140754333843470) (lf 4094107697) (lf 4094107697)) (node (lf 107598678076773038304280612) (lf 990896382364319806) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522881)) (node (node (lf 122606218043535) (lf 918836583665713196) (lf 122606218043535) (lf 122606218043535)) (node (lf 14564335817) (lf 1022425979681292348) (lf 14564335817) (lf 14564335817)) (node (lf 8389501029) (lf 1153040264479834172) (lf 8389501029) (lf 8389501029)) (lf 3375481))) (node (node (node (lf 79791760605869320014184452) (lf 927837189810274350) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 34637904994319) (lf 9371864826031473524794) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761491) (lf 1153018271159943182) (lf 1761491) (lf 1761491)) (lf 2023655)) (node (node (lf 3288473615) (lf 1144027564110495822) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399003) (lf 9298185951520720978006) (lf 34638710399003) (lf 34638710399003)) (node (lf 9224371956933029675210) (lf 7674728322658879438870) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260687)) (node (node (lf 12550660251) (lf 8043564129339985739806) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 1022425977399590938) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 17181687968) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3490127)) (node (node (lf 1017906985415508131) (lf 1026933971449659436) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 14698537163) (lf 1022435875957178438) (lf 14698537163) (lf 14698537163)) (node (lf 8523735119) (lf 140752388128836) (lf 8523735119) (lf 8523735119)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 927828393717252126) (lf 286739) (lf 286739)) (node (lf 15503581351) (lf 1144040757645852716) (lf 15503581351) (lf 15503581351)) (node (lf 8117504253868195217548) (lf 8117206980551277395980) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 15906709681)) (node (node (lf 1812062219) (lf 963872583764852794) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 9298194943326812946490) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12618104419557713788998) (lf 118757993938964) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 14020088513050675216444)) (node (node (lf 5570207763) (lf 1135026961791287386) (lf 5570207763) (lf 5570207763)) (node (lf 1548475) (lf 1135032458745413732) (lf 1548475) (lf 1548475)) (node (lf 140202699612375) (lf 8117423161029972967450) (lf 140202699612375) (lf 140202699612375)) (lf 3178789)) (node (node (lf 103364831690892) (lf 9371864810638310735902) (lf 103364831690892) (lf 103364831690892)) (node (lf 127007486189767) (lf 17181925536) (lf 127007486189767) (lf 127007486189767)) (node (lf 15638241449) (lf 1153049059096592422) (lf 15638241449) (lf 15638241449)) (lf 3408225))) (node (node (node (lf 1597603) (lf 1144001175226662919) (lf 1597603) (lf 1597603)) (node (lf 11879653541) (lf 918829989548884014) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 7231916387398939181068) (lf 114912858267791) (lf 114912858267791)) (lf 958547)) (node (node (lf 9887797121270128132100) (lf 963882479369502796) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 3959840787) (lf 981896877006602316) (lf 3959840787) (lf 3959840787)) (node (lf 135804116066455) (lf 990906273405468692) (lf 135804116066455) (lf 135804116066455)) (lf 9445881521099734106334)) (node (node (lf 10256777031044682629126) (lf 1135033558256893957) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 17114325179) (lf 1022424876948422668) (lf 17114325179) (lf 17114325179)) (node (lf 23623073880) (lf 846777895753318456) (lf 23623073880) (lf 23623073880)) (lf 3309881)) (node (node (lf 122606352326811) (lf 1035914783767707678) (lf 122606352326811) (lf 122606352326811)) (node (lf 5973286981) (lf 140754334040102) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1153049059767681072) (lf 1941675) (lf 1941675)) (lf 3441003))) (node (node (node (lf 1368199) (lf 126452763508780) (lf 1368199) (lf 1368199)) (node (lf 837765199679471754) (lf 9298185929530488422446) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12396576851988690042896) (lf 720660612304289806) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8389566565)) (node (node (lf 113811198713999) (lf 963883579015348302) (lf 113811198713999) (lf 113811198713999)) (node (lf 104465954029718) (lf 9298140911126400680014) (lf 104465954029718) (lf 104465954029718)) (node (lf 119311374549144) (lf 140748227002390) (lf 119311374549144) (lf 119311374549144)) (lf 3227913)) (node (node (lf 14563877015) (lf 927828389891768350) (lf 14563877015) (lf 14563877015)) (node (lf 175926021652528) (lf 124807857881108) (lf 175926021652528) (lf 175926021652528)) (node (lf 128108474179749) (lf 891820489096872004) (lf 128108474179749) (lf 128108474179749)) (lf 3227973)) (node (node (lf 8191210140627843104918) (lf 1026922976333217836) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 5302231115) (lf 1022431477373730878) (lf 5302231115) (lf 5302231115)) (node (lf 8389500973) (lf 7969885257028256448574) (lf 8389500973) (lf 8389500973)) (lf 3473785))) (node (node (node (lf 1384583) (lf 981880385338818606) (lf 1384583) (lf 1384583)) (node (lf 91277957943850287122169894) (lf 8486430117691059191866) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14698602707) (lf 1153025967741452302) (lf 14698602707) (lf 14698602707)) (lf 13872496543863466164280)) (node (node (lf 5436219409) (lf 1026938371845161046) (lf 5436219409) (lf 5436219409)) (node (lf 94905178124558541550600218) (lf 9371981935014948159574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 9224371956382669815962) (lf 8117504223624242528278) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227925)) (node (node (lf 12550627467) (lf 9297942726354516951070) (lf 12550627467) (lf 12550627467)) (node (lf 15369543875) (lf 124805711134758) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 1153024869706203172) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260753)) (node (node (lf 10773348921001831055364) (lf 1144027563506122796) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1679437) (lf 140754334302278) (lf 1679437) (lf 1679437)) (node (lf 2089199) (lf 1153042464174211142) (lf 2089199) (lf 2089199)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 981871589245796382) (lf 1204357) (lf 1204357)) (node (lf 3288670247) (lf 7527109347266800336942) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 990868890009632780) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 17248886993)) (node (node (lf 11476770955) (lf 981886982408585274) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 9372080998813587701818) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748167) (lf 990888681219162132) (lf 119311441748167) (lf 119311441748167)) (lf 1153060609606910172)) (node (node (lf 14161207443) (lf 1144034161180262490) (lf 14161207443) (lf 14161207443)) (node (lf 4228341807) (lf 1144052852273938552) (lf 4228341807) (lf 4228341807)) (node (lf 140202699612319) (lf 140752387784730) (lf 140202699612319) (lf 140202699612319)) (lf 3309861)) (node (node (lf 120958896783500) (lf 9298086841542593069086) (lf 120958896783500) (lf 120958896783500)) (node (lf 127008023109831) (lf 1022431475628900388) (lf 127008023109831) (lf 127008023109831)) (node (lf 1007725) (lf 7969849220534656024624) (lf 1007725) (lf 1007725)) (lf 3514795))) (node (node (node (lf 303109) (lf 102263641554988) (lf 303109) (lf 303109)) (node (lf 15637815465) (lf 8412643134799017001006) (lf 15637815465) (lf 15637815465)) (node (lf 122609439694991) (lf 1153024868095590412) (lf 122609439694991) (lf 122609439694991)) (lf 811091)) (node (node (lf 918813498284261508) (lf 1026932874152804428) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1540280) (lf 9298185946023162839116) (lf 1540280) (lf 1540280)) (node (lf 9076770979996205891734) (lf 140752253059092) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17249067261)) (node (node (lf 14429642899) (lf 1144040757645852679) (lf 14429642899) (lf 14429642899)) (node (lf 12819226783) (lf 1044959917515800588) (lf 12819226783) (lf 12819226783)) (node (lf 843875) (lf 891816091050360892) (lf 843875) (lf 843875)) (lf 3473723)) (node (node (lf 105014166282383) (lf 1144001175227400222) (lf 105014166282383) (lf 105014166282383)) (node (lf 7047159881) (lf 1022435874480783408) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 1153035866164822072) (lf 1958059) (lf 1958059)) (lf 3285391))) (node (node (node (lf 598023) (lf 138547391594540) (lf 598023) (lf 598023)) (node (lf 33538393350157) (lf 1144009971320422446) (lf 33538393350157) (lf 33538393350157)) (node (lf 14027448465) (lf 855771899660582926) (lf 14027448465) (lf 14027448465)) (lf 8121147479)) (node (node (lf 113811198828687) (lf 1035941170838618117) (lf 113811198828687) (lf 113811198828687)) (node (lf 135252682260630) (lf 9298194954321929224270) (lf 135252682260630) (lf 135252682260630)) (node (lf 12765696388745191374874) (lf 7010555464011580047382) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3178765)) (node (node (lf 972878685320454294) (lf 1035914782559272990) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 13356277955) (lf 124805308399638) (lf 13356277955) (lf 13356277955)) (node (lf 8707908163813707907236) (lf 1044943975939375174) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3211591)) (node (node (lf 10805829785) (lf 1144016568389681196) (lf 10805829785) (lf 10805829785)) (node (lf 6107553867) (lf 1022425980218163268) (lf 6107553867) (lf 6107553867)) (node (lf 1941709) (lf 1153040264614051902) (lf 1941709) (lf 1941709)) (lf 3375485))) (node (node (node (lf 1384581) (lf 1035923580867362862) (lf 1384581) (lf 1384581)) (node (lf 105015240155307) (lf 8486466146488078221370) (lf 105015240155307) (lf 105015240155307)) (node (lf 14698569875) (lf 999920073085517838) (lf 14698569875) (lf 14698569875)) (lf 1024123)) (node (node (lf 14026940559) (lf 1135024762768031830) (lf 14026940559) (lf 14026940559)) (node (lf 105016045559963) (lf 1026940569861783642) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605901) (lf 8560280124589605617686) (lf 68725718605901) (lf 68725718605901)) (lf 3162391)) (node (node (lf 120409073868947) (lf 7896044219945569435678) (lf 120409073868947) (lf 120409073868947)) (node (lf 8412634141899923931268) (lf 124807187529788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 1153040262869221412) (lf 1908841) (lf 1908841)) (lf 3473751)) (node (node (lf 1368103) (lf 1135024762163740716) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 140752723771472) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 140752388227152) (lf 16040911055) (lf 16040911055)) (lf 139647037456389))))) (node (node (node (node (node (lf 548869) (lf 837756401035460638) (lf 548869) (lf 548869)) (node (lf 10847144904496058220550) (lf 1144034160575987756) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 140752723869788) (lf 114912724082829) (lf 114912724082829)) (node (lf 17248936169) (lf 1153049062452035672) (lf 17248936169) (lf 17248936169))) (node (node (lf 1384601) (lf 1135002772669693998) (lf 1384601) (lf 1384601)) (node (lf 131404458762415) (lf 981886981401952314) (lf 131404458762415) (lf 131404458762415)) (node (lf 120960776290500) (lf 140747554865172) (lf 120960776290500) (lf 120960776290500)) (lf 2089211)) (node (node (lf 14027071633) (lf 1026940570734198874) (lf 14027071633) (lf 14027071633)) (node (lf 1126003273486385306) (lf 9371981937213971415130) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832853197) (lf 855771900465889306) (lf 14832853197) (lf 14832853197)) (lf 3195163)) (node (node (lf 12684845197) (lf 9297996769550045495326) (lf 12684845197) (lf 12684845197)) (node (lf 56630687883331) (lf 124807858618438) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500738633) (lf 1153024869840420902) (lf 66527500738633) (lf 66527500738633)) (lf 3391835))) (node (node (node (lf 1335431) (lf 86870479274014) (lf 1335431) (lf 1335431)) (node (lf 3825606697) (lf 8486340039101441851438) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551622) (lf 1153003977374351372) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1153052362330144944)) (node (node (lf 11476885643) (lf 102263507845178) (lf 11476885643) (lf 11476885643)) (node (lf 3288703017) (lf 9298086866831360507980) (lf 3288703017) (lf 3288703017)) (node (lf 119311441649815) (lf 882809985133166612) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529086)) (node (node (lf 151734215417860) (lf 125353386246244) (lf 151734215417860) (lf 151734215417860)) (node (lf 8523341855) (lf 1022401787203895308) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915530088654) (lf 855775199403425830) (lf 1144036915530088654) (lf 1144036915530088654)) (lf 3309863)) (node (node (lf 34636696870927) (lf 9371909846634584522782) (lf 34636696870927) (lf 34636696870927)) (node (lf 8486466157489704943750) (lf 1022424878693253158) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 1153029268558086192) (lf 811051) (lf 811051)) (lf 3359079))) (node (node (node (lf 1105927) (lf 117656670355500) (lf 1105927) (lf 1105927)) (node (lf 3154468899) (lf 9298122879135705120814) (lf 3154468899) (lf 3154468899)) (node (lf 8781587041621250719886) (lf 1153042460281896972) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023635)) (node (node (lf 81605370651179753903570950) (lf 112159112495180) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16577454265) (lf 9372081008709192351820) (lf 16577454265) (lf 16577454265)) (node (lf 8120901719) (lf 792721505414152214) (lf 8120901719) (lf 8120901719)) (lf 3416479)) (node (node (lf 3825410071) (lf 139646433427463) (lf 3825410071) (lf 3825410071)) (node (lf 4228358201) (lf 1022424877082640398) (lf 4228358201) (lf 4228358201)) (node (lf 1876069) (lf 891817190561988670) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 105014032031887) (lf 95665565057068) (lf 105014032031887) (lf 105014032031887)) (node (lf 14027399365) (lf 1022431476971077688) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 1153030368875036732) (lf 1663147) (lf 1663147)) (lf 3473779))) (node (node (node (lf 335897) (lf 837765197262700590) (lf 335897) (lf 335897)) (node (lf 1433647) (lf 8486421110491804434490) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 1153012773601722382) (lf 6107619411) (lf 6107619411)) (lf 17114783959)) (node (node (lf 7600842271574514024582) (lf 1135020364721520718) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 1515689) (lf 9298140915524447191126) (lf 1515689) (lf 1515689)) (node (lf 121510733439131) (lf 1153024868766679062) (lf 121510733439131) (lf 121510733439131)) (lf 3162383)) (node (node (lf 10404368998033136959498) (lf 7527055295275178770462) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530236715075) (lf 140754333909014) (lf 55530236715075) (lf 55530236715075)) (node (lf 65427854647335) (lf 140751985180760) (lf 65427854647335) (lf 65427854647335)) (lf 3408207)) (node (node (lf 11208532131) (lf 1135019264605519916) (lf 11208532131) (lf 11208532131)) (node (lf 14698520779) (lf 1044959921273897028) (lf 14698520779) (lf 14698520779)) (node (lf 8523735143) (lf 1153035866970128452) (lf 8523735143) (lf 8523735143)) (lf 3506557)))) (node (node (node (node (lf 155659) (lf 927828389891653637) (lf 155659) (lf 155659)) (node (lf 11745419427) (lf 1144039658134208556) (lf 11745419427) (lf 11745419427)) (node (lf 130306960629957) (lf 17181925598) (lf 130306960629957) (lf 130306960629957)) (lf 16040730801)) (node (node (lf 1138699) (lf 918836587625283642) (lf 1138699) (lf 1138699)) (node (lf 105015105872015) (lf 9298185936127558189114) (lf 105015105872015) (lf 105015105872015)) (node (lf 14765719748) (lf 101165807632404) (lf 14765719748) (lf 14765719748)) (lf 68727329366109)) (node (node (lf 1543675923) (lf 1035947770123173978) (lf 1543675923) (lf 1543675923)) (node (lf 8389107771) (lf 1035953266674679908) (lf 8389107771) (lf 8389107771)) (node (lf 2072797) (lf 999895884634652698) (lf 2072797) (lf 2072797)) (lf 3408159)) (node (node (lf 14832377997) (lf 8043699237328807100446) (lf 14832377997) (lf 14832377997)) (node (lf 98531217821732469624815622) (lf 15235530912) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 1153040263003439142) (lf 15638257865) (lf 15638257865)) (lf 3539291))) (node (node (node (lf 1597579) (lf 1134993976576671774) (lf 1597579) (lf 1597579)) (node (lf 11879653543) (lf 7896125293534955274286) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945547) (lf 140748226920460) (lf 122609573945547) (lf 122609573945547)) (lf 1153051262549885104)) (node (node (lf 9887652990688889487364) (lf 1144016568860000314) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702673) (lf 9298122895628379537484) (lf 11879702673) (lf 11879702673)) (node (lf 118211661586583) (lf 140750239547412) (lf 118211661586583) (lf 118211661586583)) (lf 141304358953183)) (node (node (lf 10256524826167014998022) (lf 1144039658738401380) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 69823216607263) (lf 1022413881831981068) (lf 69823216607263) (lf 69823216607263)) (node (lf 1144036915261587614) (lf 846773497706807344) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3457327)) (node (node (lf 88521357615255) (lf 1026907584512950302) (lf 88521357615255) (lf 88521357615255)) (node (lf 5973286983) (lf 124809469280294) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1153040263674527792) (lf 1941731) (lf 1941731)) (lf 3309929))) (node (node (node (lf 581639) (lf 125353251864620) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 9298140893534214635566) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 720658413281001486) (lf 1712209) (lf 1712209)) (lf 137455464104146)) (node (node (lf 87420906365067) (lf 1144026464464650316) (lf 87420906365067) (lf 87420906365067)) (node (lf 16577454247) (lf 963883578008715342) (lf 16577454247) (lf 16577454247)) (node (lf 12691900403601495359512) (lf 972865490509299734) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3383707)) (node (node (lf 5973155865) (lf 783713199668428830) (lf 5973155865) (lf 5973155865)) (node (lf 1441185969646010416) (lf 15235022868) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 107598678076771388835266596) (lf 122058542678078) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3547567)) (node (node (lf 122608365592727) (lf 927843783054671916) (lf 122608365592727) (lf 122608365592727)) (node (lf 15638077641) (lf 140752723607612) (lf 15638077641) (lf 15638077641)) (node (lf 7315693645) (lf 1153042463503122492) (lf 7315693645) (lf 7315693645)) (lf 3408249))) (node (node (node (lf 1106053) (lf 981880382318559237) (lf 1106053) (lf 1106053)) (node (lf 25841409253391) (lf 7896134307331279798330) (lf 25841409253391) (lf 25841409253391)) (node (lf 1794259) (lf 1153022669206519822) (lf 1794259) (lf 1794259)) (lf 2023639)) (node (node (lf 5435957263) (lf 981902375437156438) (lf 5435957263) (lf 5435957263)) (node (lf 33539064487963) (lf 9371972927815693402198) (lf 33539064487963) (lf 33539064487963)) (node (lf 9224371956933029675162) (lf 8117450180428713984022) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293455)) (node (node (lf 14698143899) (lf 8412499010814847860766) (lf 14698143899) (lf 14698143899)) (node (lf 11953940559313576148996) (lf 1022431474957811738) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777095) (lf 140753058922600) (lf 131407277777095) (lf 131407277777095)) (lf 3178833)) (node (node (lf 1351717) (lf 1035941170838618156) (lf 1351717) (lf 1351717)) (node (lf 13893197963) (lf 124809469542470) (lf 13893197963) (lf 13893197963)) (node (lf 8523735087) (lf 1153035867104346182) (lf 8523735087) (lf 8523735087)) (lf 3408255)))) (node (node (node (node (lf 548883) (lf 963857190602063902) (lf 548883) (lf 548883)) (node (lf 8486285992611741450374) (lf 138546787581996) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8707800064226900869260) (lf 1152999579327774732) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248919761)) (node (node (lf 2885902347) (lf 963872580610506759) (lf 2885902347) (lf 2885902347)) (node (lf 8781442908838841073806) (lf 9371981919621785370682) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788950) (lf 17181179924) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 14020088513050138345532)) (node (node (lf 1812127763) (lf 1135026961187028999) (lf 1812127763) (lf 1812127763)) (node (lf 16980091067) (lf 9372081021903331885156) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099679) (lf 1153025968546758682) (lf 122610245099679) (lf 122610245099679)) (lf 3195173)) (node (node (lf 120957017735308) (lf 7896134291938117009438) (lf 120957017735308) (lf 120957017735308)) (node (lf 118211393151171) (lf 1022408385884373028) (lf 118211393151171) (lf 118211393151171)) (node (lf 1049465172316979368) (lf 1153022671488221232) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3440993))) (node (node (node (lf 7158066364012550996100) (lf 1144001175831429150) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 9298077843139431333934) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945487) (lf 7674638245168773726220) (lf 122609573945487) (lf 122609573945487)) (lf 958515)) (node (node (lf 9887797121270329483268) (lf 963882479503720524) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12685090981) (lf 9298140910026889052236) (lf 12685090981) (lf 12685090981)) (node (lf 9076798002144061571270) (lf 122060286918676) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099734106302)) (node (node (lf 14429659287) (lf 1135033558861054054) (lf 14429659287) (lf 14429659287)) (node (lf 105015911243935) (lf 1022425976460066828) (lf 105015911243935) (lf 105015911243935)) (node (lf 23623073872) (lf 855785095008075832) (lf 23623073872) (lf 23623073872)) (lf 3359035)) (node (node (lf 88521357582479) (lf 9298194927933650157598) (lf 88521357582479) (lf 88521357582479)) (node (lf 7047028805) (lf 1022418282294476848) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 1153024871048380472) (lf 1958115) (lf 1958115)) (lf 3457387))) (node (node (node (lf 1630343) (lf 126452897726508) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 9298194936729743179822) (lf 33538124898341) (lf 33538124898341)) (node (lf 14027448525) (lf 1153006176531857422) (lf 14027448525) (lf 14027448525)) (lf 2023543)) (node (node (lf 96217938911371) (lf 981897977390645326) (lf 96217938911371) (lf 96217938911371)) (node (lf 135252682408102) (lf 8486529207877977800782) (lf 135252682408102) (lf 135252682408102)) (node (lf 1794139) (lf 8117306065240637866006) (lf 1794139) (lf 1794139)) (lf 3260681)) (node (node (lf 12416458905) (lf 963857187447603230) (lf 12416458905) (lf 12416458905)) (node (lf 175925887434800) (lf 124808529051668) (lf 175925887434800) (lf 175925887434800)) (node (lf 130307497435301) (lf 1044942876427747396) (lf 130307497435301) (lf 130307497435301)) (lf 3260741)) (node (node (lf 8191210140627843104910) (lf 1035930175722176556) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5167996995) (lf 1022438074443595838) (lf 5167996995) (lf 5167996995)) (node (lf 7315497005) (lf 1153030369009254462) (lf 7315497005) (lf 7315497005)) (lf 3506553))) (node (node (node (lf 1646727) (lf 1026916381478387758) (lf 1646727) (lf 1646727)) (node (lf 91277957943850287122169870) (lf 927843785873408058) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14430134467) (lf 1153030365788028942) (lf 14430134467) (lf 14430134467)) (lf 13872496543863466033208)) (node (node (lf 9731956877) (lf 1035945571099918422) (lf 9731956877) (lf 9731956877)) (node (lf 94905178115550791936065562) (lf 1135024762164019286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1810525) (lf 1153035863883120662) (lf 1810525) (lf 1810525)) (lf 3277077)) (node (node (lf 14698111115) (lf 9371729702649489375262) (lf 14698111115) (lf 14698111115)) (node (lf 13758963909) (lf 124806382223408) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 8117423166527531106340) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359063)) (node (node (lf 15369281699) (lf 981902372551442476) (lf 15369281699) (lf 15369281699)) (node (lf 51132727140421) (lf 1022435876628267088) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958095) (lf 140752388145222) (lf 1958095) (lf 1958095)) (lf 3539327)))) (node (node (node (node (lf 1335429) (lf 1035914782559158277) (lf 1335429) (lf 1335429)) (node (lf 3825541159) (lf 7600896323561772761134) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 140746883760140) (lf 1695823) (lf 1695823)) (lf 17248886961)) (node (node (lf 13624254603) (lf 1026922978548154426) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 7896134317226884448332) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 140749299908628) (lf 122610110881991) (lf 122610110881991)) (lf 1153060609606779068)) (node (node (lf 14161240211) (lf 1035953265466703877) (lf 14161240211) (lf 14161240211)) (node (lf 4228341791) (lf 15235022971) (lf 4228341791) (lf 4228341791)) (node (lf 140202699579599) (lf 792723705108496420) (lf 140202699579599) (lf 140202699579599)) (lf 3162407)) (node (node (lf 120958896832652) (lf 9371873817837565493278) (lf 120958896832652) (lf 120958896832652)) (node (lf 7896134315035445444742) (lf 1044959919126413348) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 8117423173124600873008) (lf 893003) (lf 893003)) (lf 3375461))) (node (node (node (lf 565253) (lf 112159112134700) (lf 565253) (lf 565253)) (node (lf 15637881001) (lf 8486430111093989425198) (lf 15637881001) (lf 15637881001)) (node (lf 131406606491847) (lf 8117423153333391573004) (lf 131406606491847) (lf 131406606491847)) (lf 811059)) (node (node (lf 1171471) (lf 1026932874287022156) (lf 1171471) (lf 1171471)) (node (lf 1507492) (lf 9298194953222417596492) (lf 1507492) (lf 1507492)) (node (lf 9076798002144061472918) (lf 17181687828) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 17249059068)) (node (node (lf 14429708439) (lf 1144040758250029158) (lf 14429708439) (lf 14429708439)) (node (lf 17114325167) (lf 140752723214348) (lf 17114325167) (lf 17114325167)) (node (lf 1876195) (lf 936852087324147772) (lf 1876195) (lf 1876195)) (lf 3506491)) (node (node (lf 122606352326799) (lf 9372080983420424912926) (lf 122606352326799) (lf 122606352326799)) (node (lf 13490512069) (lf 124809469362224) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 1153042463234687032) (lf 1859787) (lf 1859787)) (lf 3482023))) (node (node (node (lf 598021) (lf 138547525812268) (lf 598021) (lf 598021)) (node (lf 33538124849165) (lf 9372080992216517935150) (lf 33538124849165) (lf 33538124849165)) (node (lf 14027432137) (lf 972865489972428814) (lf 14027432137) (lf 14027432137)) (lf 8523800679)) (node (node (lf 6420178585566483398790) (lf 1035941172919189582) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1515577) (lf 1135020364117508174) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191309338) (lf 8117360108436166410262) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 3195149)) (node (node (lf 1269787) (lf 86869472018462) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1022424877619511318) (lf 13624729795) (lf 13624729795)) (node (lf 1044961022799544484) (lf 140750777221190) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3227975)) (node (node (lf 10805829777) (lf 963882476215304236) (lf 10805829777) (lf 10805829777)) (node (lf 6107521091) (lf 1022431477776384068) (lf 6107521091) (lf 6107521091)) (node (lf 16980484325) (lf 999920076306743358) (lf 16980484325) (lf 16980484325)) (lf 3391869))) (node (node (node (lf 1646725) (lf 95666438078510) (lf 1646725) (lf 1646725)) (node (lf 97318524510351) (lf 963872582892437562) (lf 97318524510351) (lf 97318524510351)) (node (lf 14832836819) (lf 1153042460416114702) (lf 14832836819) (lf 14832836819)) (lf 1040507)) (node (node (lf 10805715085) (lf 1135024762902249558) (lf 10805715085) (lf 10805715085)) (node (lf 105015911211163) (lf 9298185953719744233562) (lf 105015911211163) (lf 105015911211163)) (node (lf 8389369933) (lf 1153042460952985622) (lf 8389369933) (lf 8389369933)) (lf 3211543)) (node (node (lf 8043618172539877081226) (lf 8043618172535514284062) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1630279) (lf 138001327063100) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 1153042461892509732) (lf 66527500755045) (lf 66527500755045)) (lf 3490135)) (node (node (lf 56628003282983) (lf 1144031961552699436) (lf 56628003282983) (lf 56628003282983)) (node (lf 100344827939109294114947140) (lf 124809469689944) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 1153049061915164752) (lf 16040911023) (lf 16040911023)) (lf 86870344433694))))) (node (node (node (node (node (lf 90119) (lf 837756401169678366) (lf 90119) (lf 90119)) (node (lf 10847144907794660253702) (lf 1035953265466703916) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 112713566560397) (lf 140754334482524) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040927409) (lf 140752388325468) (lf 16040927409) (lf 16040927409))) (node (node (lf 1646745) (lf 1144009971790233646) (lf 1646745) (lf 1646745)) (node (lf 131403519221903) (lf 9298140900131284402234) (lf 131403519221903) (lf 131403519221903)) (node (lf 14765719762) (lf 990876586591076372) (lf 14765719762) (lf 14765719762)) (lf 2056411)) (node (node (lf 14027202705) (lf 1026940570868416602) (lf 14027202705) (lf 14027202705)) (node (lf 1126004372998013082) (lf 1135026961187274842) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353243) (lf 122056529362970) (lf 16980353243) (lf 16980353243)) (lf 3244315)) (node (node (lf 14832328845) (lf 9371783745845017919518) (lf 14832328845) (lf 14832328845)) (node (lf 56630687948871) (lf 124808529707088) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738601) (lf 1153025969352065062) (lf 66527500738601) (lf 66527500738601)) (lf 3440987))) (node (node (node (lf 1597575) (lf 1134993975837704197) (lf 1597575) (lf 1597575)) (node (lf 7046832169) (lf 837765196256067630) (lf 7046832169) (lf 7046832169)) (node (lf 12322920481182758551566) (lf 792721504743063564) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 1071986469257216176)) (node (node (lf 13624369291) (lf 102263642062906) (lf 13624369291) (lf 13624369291)) (node (lf 3288702993) (lf 9371873843126332932172) (lf 3288702993) (lf 3288702993)) (node (lf 135804250415255) (lf 936853181466918932) (lf 135804250415255) (lf 135804250415255)) (lf 1720444884832141374)) (node (node (lf 1237015) (lf 1135032459349426276) (lf 1237015) (lf 1237015)) (node (lf 34638576082975) (lf 124805308317708) (lf 34638576082975) (lf 34638576082975)) (node (lf 1004422578034032798) (lf 122056932065318) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3375405)) (node (node (lf 34636696838159) (lf 981871588239163422) (lf 34636696838159) (lf 34636696838159)) (node (lf 1646665) (lf 1022425978204897318) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 1153030368069730352) (lf 614443) (lf 614443)) (lf 3408231))) (node (node (node (lf 122887) (lf 117656804573228) (lf 122887) (lf 122887)) (node (lf 3959808043) (lf 9371909855430677545006) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297806) (lf 140752387670028) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 2056419)) (node (node (lf 81605370723237347941498886) (lf 112159246712908) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12416508055) (lf 8043744299713359953998) (lf 12416508055) (lf 12416508055)) (node (lf 5973401625) (lf 828750302433181718) (lf 5973401625) (lf 5973401625)) (lf 3482023)) (node (node (lf 5972893719) (lf 139647037456504) (lf 5972893719) (lf 5972893719)) (node (lf 4228358193) (lf 124809469083662) (lf 4228358193) (lf 4228358193)) (node (lf 57731139018789) (lf 936853186835775550) (lf 57731139018789) (lf 57731139018789)) (lf 3440961)) (node (node (lf 122606218076303) (lf 1135002771930857516) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564270277) (lf 140754334187576) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 1153035866433257532) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3506547))) (node (node (node (lf 598041) (lf 918829990421299246) (lf 598041) (lf 598041)) (node (lf 34637904994343) (lf 918836586618650682) (lf 34637904994343) (lf 34637904994343)) (node (lf 6107586627) (lf 7010555459613533536270) (lf 6107586627) (lf 6107586627)) (lf 2089207)) (node (node (lf 1187857) (lf 1135020364855738446) (lf 1187857) (lf 1187857)) (node (lf 1515673) (lf 9371927891819419615318) (lf 1515673) (lf 1515673)) (node (lf 121510733373595) (lf 7674701301061115166742) (lf 121510733373595) (lf 121510733373595)) (lf 3211535)) (node (node (lf 10671579283) (lf 7600842271570151194654) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 124805308432410) (lf 55530505183301) (lf 55530505183301)) (node (lf 108203214782563847118798918) (lf 122060555944028) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3440975)) (node (node (lf 11476967587) (lf 1144026463994478636) (lf 11476967587) (lf 11476967587)) (node (lf 13758980235) (lf 140752723673156) (lf 13758980235) (lf 13758980235)) (node (lf 7449927759) (lf 1153040265016705092) (lf 7449927759) (lf 7449927759)) (lf 3539325)))) (node (node (node (node (lf 286731) (lf 927828393583034398) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 126451891093548) (lf 127005338427555) (lf 127005338427555)) (node (lf 121509793800333) (lf 140753059471464) (lf 121509793800333) (lf 121509793800333)) (lf 17248919785)) (node (node (lf 1006739467) (lf 927843786745823290) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 9371972912422530613306) (lf 131404458745999) (lf 131404458745999)) (node (lf 1761367) (lf 103364830920724) (lf 1761367) (lf 1761367)) (lf 14020088513050675347548)) (node (node (lf 1812111379) (lf 119855693889626) (lf 1812111379) (lf 1812111379)) (node (lf 68723570860077) (lf 9298194966416557129828) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353229) (lf 1153018271965249562) (lf 16980353229) (lf 16980353229)) (lf 3490079)) (node (node (lf 14832607393) (lf 918821193455861790) (lf 14832607393) (lf 14832607393)) (node (lf 98531217821735768226848774) (lf 127558583844968) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257833) (lf 1153042462026727462) (lf 15638257833) (lf 15638257833)) (lf 3318163))) (node (node (node (lf 1335443) (lf 1144001175226662917) (lf 1335443) (lf 1335443)) (node (lf 12416524455) (lf 8043699246124900122670) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 1153011673955860492) (lf 114912858300559) (lf 114912858300559)) (lf 974965)) (node (node (lf 9887797105876965343236) (lf 1144016568994218042) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 97318457376912) (lf 9371909871923351961676) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804653068487) (lf 936856480001851412) (lf 135804653068487) (lf 135804653068487)) (lf 141304358756543)) (node (node (lf 84023517438318590189256710) (lf 126452763656294) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819325103) (lf 1022418279878557708) (lf 12819325103) (lf 12819325103)) (node (lf 6241853521) (lf 855780696961564720) (lf 6241853521) (lf 6241853521)) (lf 3522863)) (node (node (lf 88521357615247) (lf 9298185920734395400222) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047028807) (lf 1044959919260631078) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 1153042462697816112) (lf 2056429) (lf 2056429)) (lf 3359083))) (node (node (node (lf 1171591) (lf 125353386082348) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 9371927869829187059758) (lf 12550758563) (lf 12550758563)) (node (lf 5436465229) (lf 8117243010447808053262) (lf 5436465229) (lf 5436465229)) (lf 8389599349)) (node (node (lf 96216999387275) (lf 1144026464598868044) (lf 96216999387275) (lf 96216999387275)) (node (lf 16577454231) (lf 9298122896727891165262) (lf 16577454231) (lf 16577454231)) (node (lf 14564384969) (lf 990879889018814486) (lf 14564384969) (lf 14564384969)) (lf 3178761)) (node (node (lf 10805780631) (lf 837756396002181150) (lf 10805780631) (lf 10805780631)) (node (lf 175926021685304) (lf 124805710135316) (lf 175926021685304) (lf 175926021685304)) (node (lf 130307766132933) (lf 1044939577892864062) (lf 130307766132933) (lf 130307766132933)) (lf 3178821)) (node (node (lf 7010483411371519295630) (lf 963872580610506796) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 15638143177) (lf 140754334220348) (lf 15638143177) (lf 15638143177)) (node (lf 7315693613) (lf 140752388063292) (lf 7315693613) (lf 7315693613)) (lf 3424633))) (node (node (node (lf 1187975) (lf 981880385204600878) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 8043708259921224646714) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728707) (lf 1153024868229808142) (lf 1728707) (lf 1728707)) (lf 66527500640313)) (node (node (lf 3288473613) (lf 981902375571374166) (lf 3288473613) (lf 3288473613)) (node (lf 94905178124558541550665770) (lf 1035945570093285462) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9224371956933029609626) (lf 8117459187627968741398) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3178773)) (node (node (lf 12550627475) (lf 8486285987109820284958) (lf 12550627475) (lf 12550627475)) (node (lf 11953940561512800755716) (lf 140754333941786) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 135805324288199) (lf 1153012775078117412) (lf 135805324288199) (lf 135805324288199)) (lf 3211601)) (node (node (lf 10773096719422698307588) (lf 113257751363628) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14698504387) (lf 1044959921408114758) (lf 14698504387) (lf 14698504387)) (node (lf 7449731119) (lf 1153040265150922822) (lf 7449731119) (lf 7449731119)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963857190736281630) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 139646433427500) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 87970325626892) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248919729)) (node (node (lf 9597722763) (lf 963872583899070522) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651726) (lf 1135009369001230394) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12618104419007622332438) (lf 990882084149297172) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 114852565098911132447113276)) (node (node (lf 3422740499) (lf 1135026961925505114) (lf 3422740499) (lf 3422740499)) (node (lf 2072765) (lf 1135033558257041510) (lf 2072765) (lf 2072765)) (node (lf 140202699612367) (lf 999920073890824218) (lf 140202699612367) (lf 140202699612367)) (lf 3227941)) (node (node (lf 120958896832666) (lf 8043708244528061857822) (lf 120958896832666) (lf 120958896832666)) (node (lf 127007486173379) (lf 1022413883442593828) (lf 127007486173379) (lf 127007486173379)) (node (lf 909421) (lf 1153024870511509552) (lf 909421) (lf 909421)) (lf 3473761))) (node (node (node (lf 106501) (lf 95666571690028) (lf 106501) (lf 106501)) (node (lf 15637749925) (lf 9371864819434403758126) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967695) (lf 8117360102938608271372) (lf 131405666967695) (lf 131405666967695)) (lf 974931)) (node (node (lf 13758472331) (lf 981896877879017548) (lf 13758472331) (lf 13758472331)) (node (lf 12617973924) (lf 9371927886321861476428) (lf 12617973924) (lf 12617973924)) (node (lf 8191327264458147414166) (lf 140751984590868) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9445881521099733975230)) (node (node (lf 10671546515) (lf 1135033558995271782) (lf 10671546515) (lf 10671546515)) (node (lf 140200551866543) (lf 1022431474018287628) (lf 140200551866543) (lf 140200551866543)) (node (lf 23623041104) (lf 140749837697080) (lf 23623041104) (lf 23623041104)) (lf 3391803)) (node (node (lf 105014166282391) (lf 9371981904228622581790) (lf 105014166282391) (lf 105014166282391)) (node (lf 5973352521) (lf 1022424879364341808) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 1153025970560024632) (lf 2056431) (lf 2056431)) (lf 3506539))) (node (node (node (lf 204807) (lf 8926461996) (lf 204807) (lf 204807)) (node (lf 33538393350181) (lf 9371981913024715604014) (lf 33538393350181) (lf 33538393350181)) (node (lf 114912858316945) (lf 792721504877281294) (lf 114912858316945) (lf 114912858316945)) (lf 8523817079)) (node (node (lf 113810124955787) (lf 981897977524863054) (lf 113810124955787) (lf 113810124955787)) (node (lf 135252682408086) (lf 1026933972792016974) (lf 135252682408086) (lf 135252682408086)) (node (lf 51133398278171) (lf 1153011674626949142) (lf 51133398278171) (lf 51133398278171)) (lf 3293449)) (node (node (lf 14563942553) (lf 981871586225520670) (lf 14563942553) (lf 14563942553)) (node (lf 1597507) (lf 15235530772) (lf 1597507) (lf 1597507)) (node (lf 1062977070778040516) (lf 972886381901316166) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3342661)) (node (node (lf 8191210140627843072142) (lf 102262634922028) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 6107537483) (lf 140750239850558) (lf 6107537483) (lf 6107537483)) (node (lf 1941733) (lf 7969930293024530235454) (lf 1941733) (lf 1941733)) (lf 3187075))) (node (node (node (lf 1187973) (lf 1035923578652311557) (lf 1187973) (lf 1187973)) (node (lf 91277957943849737030778894) (lf 9298086856935755857978) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14430134419) (lf 999917874062229518) (lf 14430134419) (lf 14430134419)) (lf 13872496543862660726840)) (node (node (lf 10805715087) (lf 117656670634070) (lf 10805715087) (lf 10805715087)) (node (lf 94905178124557991190806554) (lf 1144031961552978006) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241869901) (lf 1153040261929697302) (lf 6241869901) (lf 6241869901)) (lf 3293461)) (node (node (lf 14698373275) (lf 7527109338470707314718) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 138000521756720) (lf 15369576645) (lf 15369576645)) (node (lf 9076843046387410583718) (lf 1153030367264423972) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408215)) (node (node (lf 15369314469) (lf 1026938369496236076) (lf 15369314469) (lf 15369314469)) (node (lf 44535388872717) (lf 124809469624400) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 1153049061244076102) (lf 1958063) (lf 1958063)) (lf 113258757996549)))) (node (node (node (node (lf 1597573) (lf 1035914784640122910) (lf 1597573) (lf 1597573)) (node (lf 7046766631) (lf 7896044228741662457902) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139599) (lf 7231799293808627335180) (lf 44535523139599) (lf 44535523139599)) (lf 15638077617)) (node (node (lf 10403045515) (lf 1026922978682372154) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365801) (lf 8043708269816829296716) (lf 26941189365801) (lf 26941189365801)) (node (lf 135804653084887) (lf 140749836845076) (lf 135804653084887) (lf 135804653084887)) (lf 1139548160517701820)) (node (node (lf 115459056910483) (lf 1035953267547095140) (lf 115459056910483) (lf 115459056910483)) (node (lf 8523341883) (lf 138004279394403) (lf 8523341883) (lf 8523341883)) (node (lf 122609976598687) (lf 846766900637040676) (lf 122609976598687) (lf 122609976598687)) (lf 3211559)) (node (node (lf 1302559) (lf 8043744273325080887326) (lf 1302559) (lf 1302559)) (node (lf 8486430125394151096454) (lf 140752723410980) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 1153025970023153712) (lf 892971) (lf 892971)) (lf 3391845))) (node (node (node (lf 1155205) (lf 112159246352428) (lf 1155205) (lf 1155205)) (node (lf 1400875) (lf 9298086850338686091310) (lf 1400875) (lf 1400875)) (node (lf 122609439662223) (lf 1153025967607234572) (lf 122609439662223) (lf 122609439662223)) (lf 679987)) (node (node (lf 25840603750411) (lf 1035940071326973957) (lf 25840603750411) (lf 25840603750411)) (node (lf 1540260) (lf 9371981929517390020684) (lf 1540260) (lf 1540260)) (node (lf 9076798001593970114710) (lf 720660612841160726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 7895918115861830975622) (lf 138547391594616) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 17114325151) (lf 124804099375118) (lf 17114325151) (lf 17114325151)) (node (lf 1892579) (lf 122058408460348) (lf 1892579) (lf 1892579)) (lf 3522875)) (node (node (lf 122608365609119) (lf 837765192095219756) (lf 122608365609119) (lf 122608365609119)) (node (lf 14027399367) (lf 1044959919931719728) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 140752388030520) (lf 1859755) (lf 1859755)) (lf 3359091))) (node (node (node (lf 204817) (lf 139646903238700) (lf 204817) (lf 204817)) (node (lf 90673421238059478307651620) (lf 7600977394952135344186) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027432081) (lf 990879888481943566) (lf 14027432081) (lf 14027432081)) (lf 8523800663)) (node (node (lf 7600770206283894702214) (lf 1035941173053407310) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8120639529) (lf 9372081009808703979598) (lf 8120639529) (lf 8120639529)) (node (lf 104576584816600607743361050) (lf 999895884366217238) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244301)) (node (node (lf 50031738740763) (lf 1134993975837818910) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 1022425977131155478) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 122059750637648) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3260743)) (node (node (lf 88521290481808) (lf 981896874993221676) (lf 88521290481808) (lf 88521290481808)) (node (lf 6107521035) (lf 1022435875822960708) (lf 6107521035) (lf 6107521035)) (node (lf 15906676941) (lf 1153042463637340222) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 1253521) (lf 95665565057031) (lf 1253521) (lf 1253521)) (node (lf 105015240155303) (lf 9298122885732774887482) (lf 105015240155303) (lf 105015240155303)) (node (lf 14564352197) (lf 140752387686414) (lf 14564352197) (lf 14564352197)) (lf 1007707)) (node (node (lf 11879456909) (lf 1144031962022789206) (lf 11879456909) (lf 11879456909)) (node (lf 1126004373065261226) (lf 9371972930014716657754) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14832853197) (lf 140752387751958) (lf 14832853197) (lf 14832853197)) (lf 3227927)) (node (node (lf 10805797005) (lf 8412553054010376405022) (lf 10805797005) (lf 10805797005)) (node (lf 56630151028807) (lf 124807321747518) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 1153049058962374692) (lf 57731273498697) (lf 57731273498697)) (lf 3211609)) (node (node (lf 56628003266595) (lf 1026940568519524396) (lf 56628003266595) (lf 56628003266595)) (node (lf 100344827939109294114947084) (lf 1044959922616074328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718415) (lf 999920078051573848) (lf 17114718415) (lf 17114718415)) (lf 86870478651422))))) (node (node (node (node (node (lf 155655) (lf 918821194328277022) (lf 155655) (lf 155655)) (node (lf 11745435815) (lf 125352379449388) (lf 11745435815) (lf 11745435815)) (node (lf 121510062301381) (lf 127558584352872) (lf 121510062301381) (lf 121510062301381)) (node (lf 17248936145) (lf 1153049062720471132) (lf 17248936145) (lf 17248936145))) (node (node (lf 1646761) (lf 1144009971924451374) (lf 1646761) (lf 1646761)) (node (lf 96218744414351) (lf 9371927876426256826426) (lf 96218744414351) (lf 96218744414351)) (node (lf 14497235140) (lf 140747823333396) (lf 14497235140) (lf 14497235140)) (lf 2056379)) (node (node (lf 7674638256168252850316) (lf 1035947767908483077) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1548349) (lf 1144034160576233562) (lf 1548349) (lf 1548349)) (node (lf 16980353229) (lf 140748227035162) (lf 16980353229) (lf 16980353229)) (lf 3277083)) (node (node (lf 14832607387) (lf 7600977379558972555294) (lf 14832607387) (lf 14832607387)) (node (lf 98530627489893313900199942) (lf 124809066578008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282196222757367775272) (lf 1153030367398641702) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3473755))) (node (node (node (lf 1204363) (lf 1134993976442454046) (lf 1204363) (lf 1204363)) (node (lf 7046897705) (lf 9297996778346138517550) (lf 7046897705) (lf 7046897705)) (node (lf 12322920480632667160590) (lf 846764700271607820) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 1153052362329948336)) (node (node (lf 7453250302387237781643) (lf 1135009369605242938) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11215841098488869093392) (lf 8043744298613848326220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631495) (lf 972881979022753812) (lf 122609976631495) (lf 122609976631495)) (lf 1720444884832075838)) (node (node (lf 47830836387863) (lf 1135032459483644004) (lf 47830836387863) (lf 47830836387863)) (node (lf 69823216705583) (lf 1022407284762116108) (lf 69823216705583) (lf 69823216705583)) (node (lf 1144036915530088606) (lf 140748629737510) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3457325)) (node (node (lf 1288063580369010702) (lf 9298140884738121613342) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 4899528773) (lf 1022431475763118118) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 8117504237917893689392) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3424615))) (node (node (node (lf 188423) (lf 119855693643820) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 8412697177994545545262) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125265038) (lf 990869989521260558) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2056403)) (node (node (lf 81605370723245044590043142) (lf 1135019265209892940) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16577405079) (lf 8412679181188222074958) (lf 16577405079) (lf 16577405079)) (node (lf 8120901705) (lf 846764700942696470) (lf 8120901705) (lf 8120901705)) (lf 3514795)) (node (node (lf 3825410069) (lf 1144052852743716988) (lf 3825410069) (lf 3825410069)) (node (lf 4228325425) (lf 140752723230734) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076773038304280644) (lf 972881983854805054) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473729)) (node (node (lf 122608365592731) (lf 1144009971319816236) (lf 122608365592731) (lf 122608365592731)) (node (lf 15638012101) (lf 1022424880169648188) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 999917877149237308) (lf 1941613) (lf 1941613)) (lf 3252619))) (node (node (node (lf 598057) (lf 927837189676056622) (lf 598057) (lf 598057)) (node (lf 26941189316623) (lf 9298077849736501100602) (lf 26941189316623) (lf 26941189316623)) (node (lf 6107586579) (lf 999895883829346318) (lf 6107586579) (lf 6107586579)) (lf 16577781975)) (node (node (lf 1140973581) (lf 1144027563976278094) (lf 1140973581) (lf 1140973581)) (node (lf 1531963) (lf 1026938370838528086) (lf 1531963) (lf 1531963)) (node (lf 122610245066907) (lf 1153025968278323222) (lf 122610245066907) (lf 122610245066907)) (lf 3244303)) (node (node (lf 10671579275) (lf 7895990176750040891422) (lf 10671579275) (lf 10671579275)) (node (lf 11953832472922519257092) (lf 1022424877887946778) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108203214782563847118798886) (lf 140752253616220) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3457359)) (node (node (lf 11476983971) (lf 981897974504865836) (lf 11476983971) (lf 11476983971)) (node (lf 13893198019) (lf 1022431477910601798) (lf 13893198019) (lf 13893198019)) (node (lf 7449927727) (lf 1153042464039993412) (lf 7449927727) (lf 7449927727)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 927828389891653639) (lf 548875) (lf 548875)) (node (lf 15503515811) (lf 1135033558256893996) (lf 15503515811) (lf 15503515811)) (node (lf 8707854109071898132676) (lf 140754334580840) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 15906709713)) (node (node (lf 1812045835) (lf 927843786880041018) (lf 1812045835) (lf 1812045835)) (node (lf 7010555477762724118670) (lf 1035930176930496570) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 104464342564884) (lf 48934106488855) (lf 48934106488855)) (lf 14020088513050675347516)) (node (node (lf 3422724115) (lf 119855828107354) (lf 3422724115) (lf 3422724115)) (node (lf 8389107757) (lf 9371981942711529554020) (lf 8389107757) (lf 8389107757)) (node (lf 122610245099727) (lf 1153024869035114522) (lf 122610245099727) (lf 122610245099727)) (lf 3522847)) (node (node (lf 14832607373) (lf 9298077834343338311710) (lf 14832607373) (lf 14832607373)) (node (lf 118211393167559) (lf 17181728928) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241481) (lf 140752387883046) (lf 15638241481) (lf 15638241481)) (lf 3375457))) (node (node (node (lf 1597587) (lf 1144001175697211422) (lf 1597587) (lf 1597587)) (node (lf 15637749927) (lf 8412634127599762243630) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 7010555458514021908492) (lf 122609573945543) (lf 122609573945543)) (lf 958563)) (node (node (lf 81000834017446539126980612) (lf 927853682350473292) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959840803) (lf 8412697194487219961932) (lf 3959840803) (lf 3959840803)) (node (lf 122609976533143) (lf 990899676335603732) (lf 122609976533143) (lf 122609976533143)) (lf 140203773386943)) (node (node (lf 10256777027746147745798) (lf 126452897874022) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819325087) (lf 1022421578413490188) (lf 12819325087) (lf 12819325087)) (node (lf 193520221225040) (lf 140749300826160) (lf 193520221225040) (lf 193520221225040)) (lf 3309873)) (node (node (lf 105014166282395) (lf 9371972897029367824414) (lf 105014166282395) (lf 105014166282395)) (node (lf 5436416069) (lf 140752723427366) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 140752387964976) (lf 1941707) (lf 1941707)) (lf 3391851))) (node (node (node (lf 1237127) (lf 126450682658821) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 1026916380605972526) (lf 12550758539) (lf 12550758539)) (node (lf 5436465225) (lf 1153003977508569102) (lf 5436465225) (lf 5436465225)) (lf 8121131109)) (node (node (lf 113810124972175) (lf 963883578881130574) (lf 113810124972175) (lf 113810124972175)) (node (lf 16577257623) (lf 981897976518230094) (lf 16577257623) (lf 16577257623)) (node (lf 14564384921) (lf 122056529330198) (lf 14564384921) (lf 14564384921)) (lf 3211529)) (node (node (lf 12416393367) (lf 918821190502809630) (lf 12416393367) (lf 12416393367)) (node (lf 175926021685296) (lf 124807723646996) (lf 175926021685296) (lf 175926021685296)) (node (lf 130307766132901) (lf 140750240350270) (lf 130307766132901) (lf 130307766132901)) (lf 3195205)) (node (node (lf 8191075032088930599054) (lf 981886979388424236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1663051) (lf 1022424880303865918) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 1153049060572987452) (lf 8389501005) (lf 8389501005)) (lf 3449251))) (node (node (node (lf 1253511) (lf 981880382318559239) (lf 1253511) (lf 1253511)) (node (lf 61026049777679) (lf 8412643141396086767674) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728659) (lf 8117423154432903200782) (lf 1728659) (lf 1728659)) (lf 13872496543863466164312)) (node (node (lf 5435957261) (lf 1026938371710943318) (lf 5435957261) (lf 5435957261)) (node (lf 94905178124558541550665754) (lf 9298194958719975735382) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224362949183415074970) (lf 1153030366324899862) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3195157)) (node (node (lf 14698111123) (lf 783713204634501150) (lf 14698111123) (lf 14698111123)) (node (lf 13758931139) (lf 124805576917028) (lf 13758931139) (lf 13758931139)) (node (lf 128108608413863) (lf 1153018272636338212) (lf 128108608413863) (lf 128108608413863)) (lf 3244369)) (node (node (lf 88255274378863047984037892) (lf 1135020364117164076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14698504331) (lf 140752723689542) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 999920076843614278) (lf 1958119) (lf 1958119)) (lf 3473791)))) (node (node (node (node (lf 1138821) (lf 981871589111578654) (lf 1138821) (lf 1138821)) (node (lf 2751782949) (lf 1144052852273938476) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 855760899175251980) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 15906513073)) (node (node (lf 10403029131) (lf 981886982274367546) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715618958) (lf 1144016568390189114) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 122610110882003) (lf 140748628738068) (lf 122610110882003) (lf 122610110882003)) (lf 141304224522429)) (node (node (lf 10403111059) (lf 1144034161046044762) (lf 10403111059) (lf 10403111059)) (node (lf 1564735) (lf 9372081023002843512934) (lf 1564735) (lf 1564735)) (node (lf 122610245034143) (lf 1153042461221421082) (lf 122610245034143) (lf 122610245034143)) (lf 3260709)) (node (node (lf 990895282853200012) (lf 927828392710619166) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 127008023044291) (lf 1022424878559035428) (lf 127008023044291) (lf 127008023044291)) (node (lf 893027) (lf 7305766433879904206896) (lf 893027) (lf 893027)) (lf 3490145))) (node (node (node (lf 172037) (lf 102263507337260) (lf 172037) (lf 172037)) (node (lf 12416589993) (lf 8043708253324154880046) (lf 12416589993) (lf 12416589993)) (node (lf 122609439695047) (lf 1153018271025725452) (lf 122609439695047) (lf 122609439695047)) (lf 974899)) (node (node (lf 13758505101) (lf 981896878013235276) (lf 13758505101) (lf 13758505101)) (node (lf 12617973924) (lf 1026932873280389196) (lf 12617973924) (lf 12617973924)) (node (lf 9076798002144061571222) (lf 122060555386900) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9408965512754617893054)) (node (node (lf 118208171532435) (lf 1144040757645852677) (lf 118208171532435) (lf 118208171532435)) (node (lf 140200551866527) (lf 124809469067276) (lf 140200551866527) (lf 140200551866527)) (node (lf 827491) (lf 855787294031331388) (lf 827491) (lf 827491)) (lf 3440955)) (node (node (lf 122606352326807) (lf 1134993975838441502) (lf 122606352326807) (lf 122606352326807)) (node (lf 7047094345) (lf 1022431476434206768) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 1153030368606601272) (lf 1958091) (lf 1958091)) (lf 3539307))) (node (node (node (lf 335879) (lf 9060679724) (lf 335879) (lf 335879)) (node (lf 26941055082509) (lf 1135002771931463726) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448521) (lf 846764700405825550) (lf 14027448521) (lf 14027448521)) (lf 8121147495)) (node (node (lf 113811198697611) (lf 1026933973664432206) (lf 113811198697611) (lf 113811198697611)) (node (lf 135252279607446) (lf 9298185947122674466894) (lf 135252279607446) (lf 135252279607446)) (node (lf 12765696388745191374922) (lf 1153012774138593302) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 3326217)) (node (node (lf 14564139161) (lf 1026907583170314270) (lf 14564139161) (lf 14564139161)) (node (lf 4765294659) (lf 17181925396) (lf 4765294659) (lf 4765294659)) (node (lf 1062977070778040484) (lf 122059079548998) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3162439)) (node (node (lf 8191210140077751713934) (lf 1135009369000722476) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 5167996939) (lf 140754334236734) (lf 5167996939) (lf 5167996939)) (node (lf 2072813) (lf 1153035866567475262) (lf 2072813) (lf 2072813)) (lf 3219847))) (node (node (node (lf 1253509) (lf 1035923580733145134) (lf 1253509) (lf 1253509)) (node (lf 97318524510375) (lf 8043744288718243676218) (lf 97318524510375) (lf 97318524510375)) (node (lf 14698569923) (lf 1153040261392826382) (lf 14698569923) (lf 14698569923)) (lf 13872496542763149099064)) (node (node (lf 11879456911) (lf 117656804851798) (lf 11879456911) (lf 11879456911)) (node (lf 105016045559979) (lf 9372081014206750490710) (lf 105016045559979) (lf 105016045559979)) (node (lf 8389369947) (lf 999920073622388758) (lf 8389369947) (lf 8389369947)) (lf 3326229)) (node (node (lf 120409073901723) (lf 7600896314765679738910) (lf 120409073901723) (lf 120409073901723)) (node (lf 15369609413) (lf 124806919094328) (lf 15369609413) (lf 15369609413)) (node (lf 9076870067985174806694) (lf 1153035864822644772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599)) (node (node (lf 1026913085091496068) (lf 117655797940268) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 51132727140365) (lf 1044959922079203408) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 1153042464845299792) (lf 17114718439) (lf 17114718439)) (lf 126452897726469)))) (node (node (node (node (lf 1138823) (lf 1035914784774340638) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 8043618181331607306286) (lf 3825541157) (lf 3825541157)) (node (lf 44535523106831) (lf 7674521151578461880332) (lf 44535523106831) (lf 44535523106831)) (lf 17248690353)) (node (node (lf 11476787339) (lf 1035930177802911802) (lf 11476787339) (lf 11476787339)) (node (lf 3288719405) (lf 8412643151291691417676) (lf 3288719405) (lf 3288719405)) (node (lf 122610110881943) (lf 882808885621522452) (lf 122610110881943) (lf 122610110881943)) (lf 2089087)) (node (node (lf 1243006692703223812) (lf 1035953267681312868) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 4228243487) (lf 124803965157388) (lf 4228243487) (lf 4228243487)) (node (lf 140202699579551) (lf 855774099891798052) (lf 140202699579551) (lf 140202699579551)) (lf 3227943)) (node (node (lf 17044242358287) (lf 963857189729648670) (lf 17044242358287) (lf 17044242358287)) (node (lf 8486466154191170060422) (lf 1022413883576811558) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 7674728336952530599984) (lf 909387) (lf 909387)) (lf 3424613))) (node (node (node (lf 1351813) (lf 113258623778860) (lf 1351813) (lf 1351813)) (node (lf 3154485291) (lf 8043744282121173909550) (lf 3154485291) (lf 3154485291)) (node (lf 8781650092566125297862) (lf 1153029266142167052) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 111830139851395718072385586)) (node (node (lf 43433863667727) (lf 1035940073407561804) (lf 43433863667727) (lf 43433863667727)) (node (lf 12819308711) (lf 1135019264605880396) (lf 12819308711) (lf 12819308711)) (node (lf 1777753) (lf 1153006177068728342) (lf 1777753) (lf 1777753)) (lf 3260675)) (node (node (lf 1253401) (lf 138547525812344) (lf 1253401) (lf 1253401)) (node (lf 140200551768223) (lf 1022399588314824718) (lf 140200551768223) (lf 140200551768223)) (node (lf 1859779) (lf 140750106132540) (lf 1859779) (lf 1859779)) (lf 3350935)) (node (node (lf 87421577519247) (lf 981880382318559276) (lf 87421577519247) (lf 87421577519247)) (node (lf 14564270279) (lf 140754334122032) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 1153025970828460092) (lf 2056395) (lf 2056395)) (lf 3391859))) (node (node (node (lf 335889) (lf 139647037456428) (lf 335889) (lf 335889)) (node (lf 90673421238059478307651596) (lf 7896125300132025040954) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 941365585509941392) (lf 122056529264654) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986798679)) (node (node (lf 7600842263877932630150) (lf 113258624122958) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8120639513) (lf 8486484176279750525014) (lf 8120639513) (lf 8120639513)) (node (lf 12765696388194831515674) (lf 1153018271696814102) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3260685)) (node (node (lf 50031738707979) (lf 1144001175226777630) (lf 50031738707979) (lf 50031738707979)) (node (lf 8338874188302428700867) (lf 1022431474689376278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1892455) (lf 140751448309840) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 1335331) (lf 1026932871938015276) (lf 1335331) (lf 1335331)) (node (lf 13893214411) (lf 1022438074846249028) (lf 13893214411) (lf 13893214411)) (node (lf 16980484301) (lf 140752388079678) (lf 16980484301) (lf 16980484301)) (lf 3441021))) (node (node (node (lf 1384593) (lf 95666572296238) (lf 1384593) (lf 1384593)) (node (lf 97318524477583) (lf 9371909862027747311674) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832787653) (lf 1153049057485979662) (lf 14832787653) (lf 14832787653)) (lf 1007675)) (node (node (lf 14026940557) (lf 1144031961552699399) (lf 14026940557) (lf 14026940557)) (node (lf 1126004373065261210) (lf 1035947769116541018) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 16980353243) (lf 1153049058022850582) (lf 16980353243) (lf 16980353243)) (lf 3277079)) (node (node (lf 12684894363) (lf 8486340030305348829214) (lf 12684894363) (lf 12684894363)) (node (lf 56630687899719) (lf 138001461280830) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498665) (lf 1153018272770555942) (lf 57731273498665) (lf 57731273498665)) (lf 3277145)) (node (node (lf 10846892702916925472774) (lf 119854821228588) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 100344827939107644646129676) (lf 124809469722716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17114718383) (lf 1153042465382170712) (lf 17114718383) (lf 17114718383)) (lf 783713205506916382))))))
set_option maxRecDepth 524288 in
private def p27582 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d403c82ac9ea314a46b447a18f761e827a7c5e30ac91b463e386d100d13cce79980689e9b0dec2214f3580d23cd40f64f4b8ca2172429b82bb057207ac18385490d1e3d263cf87cf0fbd3d1e1a08bd69e8b053c044427d84fa084a37cc7d50df12fc60a98bf08f7f1f743df863e9e8713dc75646d38da601a2377c7d70ddd3d0603480ab0db61b3a79fc10b02593cee18e8f3a9e7b013c02882d88f831f3c3e0863e8dc71f5437146a98cb6178c25c837b0d523a942b24e8f8cbe124474785649e770c6452d46db8fae1b6a79cc15517e304040444bb1981e2ec42b08bf09e6f0c3c1858838920b040c0444903920a240c0444f358e261b3a369c6d3023e1ee43794f338da21f1c3b747158f8e1c52798c0f901113cbe0ab80889e5b090418682f09e5717d414a4f298286052c2494f2385e23c8c26f4f2785b20b4c08b814f02793c961ae835909053ade34185ff1d6d3c8e39e874b0f153c8634186610bee1aca78fc5331ca7394c3c04e318d0238c278ec10103b91dde3e787769c1b11ac70647698f321da278dc74b0e791ea63dd87a89e330a7c13947338fce1ccc351c67b0d4618dc1764f179caa1f6272dc67f0636057478882ef0b4a396a78ac46309ad3c4e33f815d09b53c4618d8e209e1f1f743c846c38fb61b0c3c885329d2314e47484f0d8cb6178c3504f0b84220a4a784c0f701b93c1e2dd864909dd3c161c285649d471b2c7514f0388a6110a780c30f053e0d3a77fc3df081d3bf61e380889df70f8c23584fd09dd3be63438e17060538661898e189def114c2074e198d0e177c70c47018faa1c0273fce7f00d1385e34385c3049a093c70b47318f1a1cc277ac46309253bce2ec86209de317d431347b38f66169a777c5f10d613b161f48ec49ddb17d41484eeb8cc61ac2774c6c30fb53a6633e83d50b9e3a62773c2490b893b9606c84449dc70ddc20742ff82d20bfa770c7e90f013a8e33e84db09b2167c75146a78cf61a9a76fc3991c253b7618986870a16175c34e4edb8bd21a9a76cc6790ba20c3c14f86931daf0d3c3cbc7db0fba1d0a365c6790fce1fac36586c30fb21e0c76b46c78d8e1e5a76bc4db09b2166c318868c9dab05a4769c32f1da31a1c18242ff8d0e0cbc17f4ecf8d0e0bfa75cc5d11d721a82766c46d08de00ca765c687066e1ada764c23905593b1e335813b05b112ee33582d8896b12ec32184b49d8b17cc2e24ec387d60f9c0194ec18cf61a3475fc72d1d7b19ec32d85e30d4515a629c85689d7714f42fc83990cce15da75cc72d0d253ade19a86b29d6b0cec3594eb38a7a150410947ad8d961eb42d34eb18b4e1f643f487ac8f131b1c3c44eaf8b9e13e4756c67b1d561a34722c7d90d961e043f38e449d570f642f4867b0c5a18c43508e5109ad3aa63ee87829d4f0f941f080329ca339443c14ea58f4e1fb2751c6350d413a8629f854100653a7e32e86a09d3b1f843b0c7bb0ec13a6e23484b89d331fac36187830fce1b2c3ec84f90d1a18c426b4e978cf61a8a745c687065e09247454e958cd604ec16a472d9d0e1f9a364c6c90e591b1633d86c48f4f1f3c3d34e93848a09c23d7c7af0b4d3a461c285689d1f1ea43dd87788d8b08fc19086c48e57169c3c387bb0f651b1635487ef0d8a1cac14f82709d1b11c43358513027612f2350c67b0d413a2e0b483049d131e04743c7e90fb13a163dd872a84eb19ec122832704ea1aa4741c72b0f761fba740c0e301c2009c03e813c9cff1ee43694e7d8c96046416a4e7b86b20e72202c0410136101405c4e7988e213aa73bc66b0279384e3348e129ceb125c24e864a9ce7078c0fb4d5980a60d6c1ef839a9aa7350c1d68d4c9aa335446ac83a71aa535461d683b31aa139c60f382509cdf0eec1de840e886f10dc7084e6d80a208b404444ad87c61712253c4ad094e192a735c05307820222734c53d0d0619843254e6782fe0af2732c18905791c4e3eb87129cc7054c0ee47578faa1d5a730c6791cbe136c17787810c661b2c3ec86949cbf19e4399873b0d961b1c3ec878909b2136c318859b0d29397619280bf034d396e31e84dc8f7b0f2c04447378fb21b2c39987bd05da168c31f45978b2e167431f82ed0f821f3c39b4e59897e14c272bc601089138a623886851c5213c41f6839c9cab1fa43994e538fd21e3a728c6c30fd5393e09d81d69c2b38542784e4d889a14ca2aac53b0aa9392e37e87c70dcd3926335864a9c8f07ac14d825c9c8b19ec2f483d90d4218d426b4e438fe60d3c3a4c6c90e91390670e878e9c7f1a4c2ce82ec9c7b1a14238850f07d213a271dc68508e2143c1f484f09c7314ec1bb855c85fb1a1c17e4e338cf638e239ac67b1c661b2c3ec8e2d0e6a1b0c3f58e398d4a1a9c31685950d1d38b617786331c5938de3f58e358fba1cd2719c67b0e661f9c17786370d4938c628586989c5f11342974e2d85e216743474e2b8cf61e043c186cb0d861f643f5868d0b2a1a82713c67b0d4a1fac361878307aa174c713863909ad38a61f4847109e1389e33d85eb047e1a8c712c5a70fd61ebe3ee87ae9c4719342e7868e9c4319f40ae82f09c3f0a7c2f5832106961a8c3a08e1d8fd21f9a70dc5d1061e1a4a70cc5070d39385e2778e1588ee11e40194e138a7a17ec10885769c230d6c1d14e0f8cca1ada706c4ff09d1382e1e883850845) (q (ReplayFast.packedGroup 6 0x15c27f3c4690905033612580cd05293f966af8d5b083e31827f1cea909ad3f861b3873f00d13f7e33787738ee61f227eec509081d3f6e6b18d5b091e334231fc7890c7d3f6604e80da9faf3ba43e54fd582ae13427e9c44b08453f46327857b0ce13f3e18883029f9b12443bb87849f97092417e4fc99f8e136a747c09d01c538267478e089f8f3a2434a4fc587d211ac28084e89f87089c10d87ce9f83042c7dfc12f0df21afa771c5dd1dc53ef604e80dc9f770fa47064fb989ea0f543d94fb789fa3ed623584e89f6713d47a74e539ca614c27d8c4fb1f5f173c3464f2d8bba3cb27d6ce890d211f5622687d49f5719347d4c5cf09f23d6c7d3ce890d193e9607c80e09f471d9c3c34fa18bfa3baa7cfc4c31c013e763c88ea909b13e6624d84d09f171b1c2974f718bbe143434c4f5b88c613e47a7c3d509ad3d2e1ec84d69e7f0f5426d4f2d86ee1552760c5cf09f63b02793c4c30cdd3c8e12282f48d6317f43584f158eca3c163bb84909d7303dc0704eb5847e1eaa220c5b70881362e6c585611bd93a3e6de866d1c013a1e1ac839e9d0309ac3d541298af619ba093c12702521af435f46a98cf61aa271fc6791e9538b633f8f229c5319e475c4e1f8cf238fa616c2411859386e0268f989c2b14e47474e0b9e7a3c9a2ccc6851c29165e2cc859697e319e471647e98cf6387a3eec65f1e091b162f586c484eb17ac13a47d780a638a23eac5e51c151f3e29c8f8a8f9b1a0c7b847c78d063ad2182c68706091f160238f3e8f8714e47a747bb8d063d6a13ec05104f91ee611b8bf08f6f19ec74347b58cfe3cb23d9c67d1e291e8e33c8e1a8f3b013c74042f18cfe0bc22a3c5370a8d159629c856483df00e40f741f1807207c20f6c03903d90da601d836886cf00ec1b3436b80760daa057c035015d02c601a80b0815700d405540ad806a02b2059c035016504be023812e825b011c0964131808e04c2095c0470255030602280c0818b011406240c3808a030a064c0450191031e02280c68403012410042038092080a0ffc04903fd048e01b812286db00ec1b6420580920812090c0370241047e01b811e8713012c1c4438b80960e2a1c3c04b070d0e36025838c8d4b19ec35245678a72159a3ccc7dd0f391dce3f487a28ee31fa43b947098fd21c2200ac7b900291d4e3dc87528e431ee439047178f721c5a36fc7b90dbd1ba63dc86e88ebb1ee43b8475b8f721d723a8c7c70ea11c7e3e3871e8dfb1f1c37e46f18f8e1bc23a5c7c70eb51ca63a587288e1f1d2c387477b8f321dea386c7990e191eae3dd87b28f3f1f3c3e647558f9e1e7a39fc73f0ea91d7e39f875e8f1b1e343d5472f8f1a1cba391c78d0e451c663c687188e9f1f5c3a747038fae1c0a35ec7d50d791c6e3ea871a8c7f1f1431f47b18f8618fa2d3c7b70b4d1b5e3da85a68dab1ec42d340698dae01a2367c6d500d11b3636780688d7f1b3403440158d7e0052360c6c100291cf639e874b0fe63a5a3c1c32902ba0bbc31e867b05e2169431b85a11d2e1fac3ee878309bd3b6e33d8eda85db19fc17642f58cfe0bd2177c67f05dd0bce33f82f28d1b19e434646958cf21a52349c6790d25388e33c8e2289b719f426d44df8cfa137a26bc67d09ad136633e84d889bb19f426e45498a6e15222a5c5370a950d6e029835a9f1301347c44f5f8d063d7a784c04d1e113d7629e8f5c9f07114c7c14f7f8bb23dfa777c6831ddd3bae3418eea9cef013c73b4e7b80a639ea7cdc5e91d3d39e63428e78886f014c21b4e73845239ca109c05104250e7e029839e8747014c1d1439d80a60e721cdc05307350e8602983a09c23014c70846b58d061ad2359c6830d651ac634186b08d6f1a0c35b4e0f8d06383a0fbc03f03ed13b634284ec89d71a1427544f18d0a13c2274c68509d113be34284ee9c1b1a14706469b8d021a6a0f4c54103d10d7e29f835e81bf013406f40e3809a038a2bbc53d0aed04f6027813c81c3013407040db809a036a06ec04d01b902e601e80b88aaf14ec2ab455b8a76156a2bac53d0ae915ce29e85728ae314f42b8437980820de2180c68706010c0e34383028ab314ec2ac455d8a76157234ec6810d391a663408698885301342144efb8d0a3bea783c6851e0d3ace0288eb2985b0c340ae8e5f1c41095612c825518591af635e80149f33036c04f80a10b893e5e1cf853f06ba192a7cac64b023a3e3a7c9c5bd049e09343258f9188e611d40194f8f8b7a16ec0538ea09f1b066c0ca809701713e2e2f18566885303e42168f8886b710a41ad839c9f13028406e442587a211342124f8798e2099c6c24f8588d2121a7c1c5f307be11127c0cd4318b2107c6a24f7f8be6114c3134f7d8be611643134f0f864e3df23edcf0f0fb53df62f587338cf21cca7bdc6510b921a3e33c868e8e4f1eec3934f7980ee01d40ee4f7785b60ad27bac5f30c453dce38081608d2319e4348427183f20a6c1384f7186623d7a743c46309b11cce3478e870e651d9e3dd87669edf0c8418e88609edb1f643f3c7e90fce1a827b5c7e50e920d2a75fc6791d7e1a3a7b4c4990c953d9e01f8f6586220af27b1c5b90c4d3d8610b8bac860b09ec14083049ebf17c43594f5d8bde15ca7adc51f1ddd3d6672a87409eaf01042438489097e13cc2974f5588d6140424447818f021fa43c7852e9ea7) (ReplayFast.packedGroup 6 0x34b4267804100ce35141d483b71a86353411c8e6a80cf0164696861d1aa602bc1f880591a5a0e9402084cf00a602241188d1f0456348c0f0849918523534032806100ce323c87181230afa1bb4379871b0dbe080405682630116023462c843101bd02be02c8d2d074a01042678053011208c468f822b1a4607841ac83790a8643ba02cc0af1a860ea402c8d448dc300ac05c456d81e642aa02cc0591852438424cc3a51a9a354c1db83b31a8a350407f84091a96117a153c11f0de21b9a02cc059054d0d8e085811e854f02bc6a941dfa1d243646a3405980b2347c11a90e91a8e133c1d28b7d16fe02bc6a183a71a8211f42a8864b0b26199c26840afa1d2351c26783a5015e128426840af899e43a46a383a516fa2dfc325849909a1016602c8c8e80b7047c00580aa80b3016c02c8257099e02bc0f781df1a860e9c6a08efd009e01346648c590216023487b41ef80ca0184006801121e9077e02c805b099e014c12b80af1dfa350403281df0de6048a0efc06100ce1b7c38b80b306ca07ba057c06500ce08bc69181e1024615b40f6405b84ae01940308067074a35346a983b31a820d64647805b0dba02ac059800b001a0fc408f83790de6150c38b81ee80b7323c03290fe80b3095c02c8d4d1aa60edc1d98d451a8203e462c808d06b243a46a383a521ee43ec647810b0a8633241bc84a308aa3fd202cd1031a820ebc6a280f918b2023412b806121f201fc8818d41075e351407c8c5900b200441d38d4304ae019c1d281ef0a860d9402d855f0ade02bc691405b80fe164a02cc08d074e350c12b806100ce02ac36e86e10db21c54397805903be07ba02cc3a71a86018402d805900ce0d8c35e81df83be0784691856f0426098c153510384ae440c005808d18b203e46a290e91a8e01940308481191e352408f83f70de61b7c059510384ae01940308c8f0156440636e90ff8de2048a87ec2c70c9543ee030806721ee00440f790f98e2a1b7405550f780ca018464790f5815643ce840811ea1e3043408f40af80c2019c133808d040202bc36d871ca1df438c64744cf899e351c874c3b51a8a0ee487450ed8dde047a871c06500ce07c42b681228e231c6c388456d8e321bd2267c4cf21c635141d78d410752350c74383b71a9a15b45be8b7f21d711f432550d7811a435a873c6db0dc9438e87190e11aa6352e2178d4aa1c7133c8718d4521ce35041d990e9a1c23532846c11f211a04b2873c4cf21c635141d28ff521c2354a872c07d08bd438e1d283a9075e350c7fa8d40a1c318646a750df811a031286bc0c321ae1b9286ec11302c604b437e8704a1b70e9420d83a9076a350c6a383590736436624d8d4aa1af1b6c05650d582c61c0436c50d3812a03cc06e46a39c3a395435150d18c820b5a867ce97219b38dc17650cb87d2145c27850c985720af4863c23303ed43160808e629dfb010477e50c39cfe01a437f875f025e004c1c350ab812a02e23e9c77b0fa542a685490aaa1831964860509d86164272860c4c3092142fe2ca8e96a17b3d242a350bb8c6e0bb285cc091018542de10c8204a16b19a42bb50b38bd6091439950b1876a2fda857c237055942b68548a1321570c2c4ea50a9861e0c2454a50a79f2212da852c65b1d7a3a943e14e8787763a1a851c79f0fd94286140909f81ee0ab284ec30913f1426e2848484a1331a9c7208532a12f174434950958d0e3922849c0f501c142462fc820f0aed423e08f908d8dde1bea845c5eb1d2d42260cf8c58a10f09248285085844239fa841c64d0d21420636f86f2a0ff0cb41248ed08eff39fc3bf507d8caa1a923bfc77f099541ee1969048a0f31974352507784220b6281dc15d207541d61919068a0e7173c3495071822e04f2837c6350b3e135a836c31f1db141ae18f823f04e5412612490491f9541a63f887e30d4e1a942ca862d0d19419e0ae831b20b940ee185831b207541961b09063897e121a830c66506621aca82fc5b91da141761858bf0a0b7195482350558f161e2478d87f120a941662fc8667073215c282bc5a505e9415619486a70d4a168431b82f4a0a70cac2f586a68f8f19942ff87c6a0a30c4417e504f86223b3a826cf9305f9412e1ec85ed084d41260c38ed08d933b0c2e245a78d92169a823c68d0e5a1a92822cf93060540262fc9008a08717443464fc78b9e3f1a820c6cb0d493ad62f68eb484e702fc2f68272a07f02fc2f68424a07b19347d8503b9cbe0bba81cc3df0a4940de04081dca06b169426f5033853e0d2a818c469090940be74484da9bdf33dc2478deea05b1b1c3e9502b86463b6a814c59b0d19409e0ba8ef8a04b05d480d50238612090417850218c02171280fc6a51c8214c280ec48902aa0f14268501b87c6140c27750199fd61a42799cf3308a1405e3c487f10d49405632a864d1ed9404e2e486510d191436286869ca023130c7298fb8a01f027c071500d849a402e1278ecca0130e6421f4fb787c63eda800d0010a61401e2e8830f0d1d3db671584d70b36167c7b6868ca00b0c8c3525003898614c2800c7910f1e3ba470e868d1fff16543504ffd9c3a135c2cf86a09ff71e2426c4ff9897e19ba7fbc72d0d1d3fd61ac839a9fe713f42358ff186ee12227f7c4fb1f6211347c5cf8b0fc53fb678b82ee9fd71f8c36385309fd317dc33083bf079a))) (q (q (ReplayFast.packedGroup 6 0x3d7a90ac17102da3a82142c28501ee386a909c3d107f535361de839c852f02046a6428f852e16e41475211865e413a8c4c14d231204f423c84e8a41f1f843d0854aa41b03d47de5189829a46048c484eea41711c428884e8a41319348a252078bde15c2902c3850af638527b0c10b1ec1480e0a08362a40312bc09e51ff8baa155a8fec08300fe0772876d0ed0eb147ee08d864aa3f30fdc8fbc08d23ed38e62ee8e38a3cb09b48f251f781ce02b28fac6ff025d47ce0f081fea3e30d5c1d38366a3df0efc04451ed812246828f5c1a3234147a60db81dca3cf10f40dd90d2a3cb15841024f99877e05547cc477d805a444c10944cb899643b43be51e38aa2164a8f0c3bd085e0e6a8efc3c1073d47760ab91db879a13428ecc2c7057147560aa91d482631bf409851d782160504246908ca3ab03d40dd81dca3a7102422f51d182160504378811ea39f03bc1fa80aca39b023c05651cb8cc6146c8c751c987520e1a8e3c23b0111471628091c388d613ba8e0c15501ea07728dfc15503b93d860a08f60a37b06c40ee51bb811a039c06151b9a1de04f28dbc6ad0d7546d60a884d0859b0b343254f61823e1bb437c8f60a3670efc1cd51b18586192a419c46b09d520be419882f011146be1e484d0a35b00640108088a357005c00f8088a0e30704838510b80fa020488551a98792040c22f51a78476164a04dc5f90ae5026604c809b0b8941c624f9070a34b15441bc51a384da03028d0c41f0185467e0cf8267018146760cf90b8a33700dc3695199806e05241da86d2a32f0d5c2b08388a32b070c7ec507182a241c28c9c4690979464601e80fb011110b621684350b89463e2fe86b6a31b19343474fa18a363e828c5c51709d10a1613d82850b8946260e09070a30f123c096440381fe100c04d80b8a30b054424f813c8e330784391871903da0a7c0ff51838072051402383b921094606254811902793e2621c8f88a2ff10f41cd503782aa40dc2be475b842600a406d41f1842e07840f8463f887a3ef2001c75b1cfe000c1c341158226045431f84dca2fb117c8bdc5d9082d45e61dd843d1fe91ef608287bca2ef00ec1d88e7ea2eb02440605173813a3a828b8c05121a145be5a58149170d45b60a3811ea2d705047b0c10b02552e6e09a8f8e97272e4c7b08b9aa2d303cc04a80daa2cf023c0554b93844208745c94f3583c23cd28b2d1650d99016e36886cd0dba1bbc02d51658dde048a8b1c6f3023d458604a80de975b45845de821917594586112821d173d31ae1df8c6a85e71eac39c82f2a2bf039c73f515d8096011c5ae4f598c82192429e853f097212dc217839c98ff118c26c4c6b8a7a14fc24d839e880f101c1e1837896931c6c35f494397d62fec2478b60896305cc0b78032859f17f42908e0e80cf3d641a74055808e015462740578b5216c414a4055809631cc5a48b4709560124631804b18e62d245a3805700aa053c0a8915d18d631dc2b7866d18fd015602b80550092318c0258c73009e2d2416782c51f2e31ac2b78c7f0cda134463b405780aa0124631804b18e6013c5a482c9059e31c47cb82111e4212c202ac04b18e60f0463f83bf18ee0124631800700aa015c624811f0dea1cc4162806718d521f61f484448963250c190887c895712ac258864aa2bb02141cf835d059e192a73bce770c95430623190c0a2b703f40828412a2b317648abc45d01f610523c6c0f51fb1075e027804d03ad161e2c3878d0de9455623184dea2a70cc470747e78fce1f22775c6b91dd545460e38528a29f14f43339148a29b121c2068484a2971ba4383514988d2192a8a3c65d08c618aa7e3cf5b09f23f1a8a2cff70d41450623191408c5713dc7b646298c5616a431447dd8a721f728a1c14d0279450627b913f8d1a3a247a5513d8cb213dc2618fd78d1a3f5c337513b8cca44ba89ccfd70ce544de1cc8667096544d6774868ea2670f4421151318e5a3b6a897c6870c9544b63f6879f0cdd44ae11882aca253147409d84b48ee719ac16a45658cde1dcc2b25127820a0ab2892c5890bde1882775c5f11dd51ec63d587b0a2470f1c1bc5121863a0904867511f89ee3d2c88ec7890fc61a4a88dc3851c29446634191178cca192a88ac5791e59444e334864aa017438c8058302a2230f8c1f68378a21f056c39a510d8a120ddc796848b09120f34885c46909a11e663cc87caa2130554883c10303b9441670e8e96a20711ac2808484a1ff05d477d50fb8ac2381a87cc47120354136343904ca1ef067c86b50f584da07fa877c1190c9543a670186be883316a42db8412882310642d78410a1c7093418150e1874e0d5c86dc11f0dee0d9a86cc561040142ae01480b89c071be438d812b03fe06746c5c26301b5111e2ea8592888311042234d53810613426a6c07d09a1352e6c58e029a3f04ac5bfc01103fd1cfe235850102d613aa397c3c107411c5632184848def1cfc37b457d82aa1342267c14921e112661608d9283bf19a42fd82110ae502be10f8039008e050c73f408b8292042c247812e80cf19b4170405980c2019426790e91a8e01646968067020a03dc07e8d4518b230a41d483af011a350c6a090db0902323c6a481df07ee02b436e86d90de21b8c08f80c30212042c0ce813d1991019e02c8d2d00ce35041d983af1a9a18746a2406780b2) (ReplayFast.packedGroup 6 0x2d41f28414a09702fc8254ff78b3a3fda2b8c5ef0cce16242b853098bde4c221cbc3970aed1cae29c85e70e55105e020803d082d4c262ea9308a62b0f2c22f5313848a1eb2180c3130601498e1208e5187a2498a3dbc7b71ca23a7a988ce7305ad18ee334863a86570cac74b530f862a1a72986cee50b860a52985c0bb05314c262c486228f5b17b41e887aca5370f6494d53078cca1ace35986b50bfa1492782cf050fd94c162f59208a60717542aa530184160b4a85fd0bf0d194bfe1058f08a5fb17a4350527f8a7249fa787c30d0482174478752e1a5c20aea97dc66525d94be60ca819b012e05ea97bc0f501b94bd633584710276144c25b52f38a2249d273cc16b1cf14bc618e8734a5df37246e7866d1b6513b61f484ec8d33175c35c869889db145c2764e798a2639e2976c5f10d6d13c6238851109e14bae01f82bca4171a742d7920aa5d314548c752e78642422a835c29f20d54b962eb869ca5c7162482c52e183ea07cc1094e4f8672393a96fc15d20aa136296ec5f308a6189223bcf0708ee13ba96dc6691eb94b660ba907ea5130c449304ee78bea3b9a908c1692421191e11582ac88eb14e41ec927e88e712dc25a86470c9211d4239805325114b5e28c92c6a5ab145435852d38f2e0d32968c6650d653b46332833d1ebd0cde28c833702ee3b42967c5890c493b2e331851f1d954b3605f8c74a19f14640b590cea5970c6c178447788ee11e4944d2890b8949ce2ec845324e54af618892bca593114c1ef841285d70bac26f52c7867a383a962c33d2587147c70741cf839a1ab40e752c1867e4afe290918ea57b0cd47e552bb85ca0ae295cc5f70ae14ade2258440a55f198c2ff92ae947325ac1678a38a55f147c95752b5866e4a92959c0f51c354ac62ff92af867e1ada956c31b063225ca955c5390bca0f643d552a98cd20b4a723c58903bd155e2ea86251c8e155a953c6470c92486a7c9c66b1f254a960b4904e8b4739542d152a38b76192a31dc5f90ae1168e2d1863b05d94a861f484eca53f04940fc82d886d315141b4529d807a064a769c1771da531e60cf8c78a53717b43d5529983d6097294bc05100a615da390c1ff0e421bfa381c70302c14a560ad84d88ad30dec2b443fd87aa0ff2949c15b20fd4a46743843ea51f078c109528d897e19ca945ca1b143a4164511505f8662417c8a95259866249623e0c5390f811b0639186c0a513092c1238032a0ef0ce483b52878632091417842718cd209c2942c2e502660562941c5390bca1eaa940c4710c9549fe2f287ac8aeb19a42ba527d83be2c0a93dc4dd0b4a0bc293cc66904220b5a286c5df0a191f0632f87c0a4ef17dc3308572a4eb17fc19d8e0ea4e70f7c20a5269a4d2260c18c8970a4e300bc0bd526fa3f605ea936c309140149ae4c1830912b949a618d831f144d12b62ec84aca4cf020c03e82aca4cb03f405c52638ba61eaa768ced10b72170c35b864309e149861968fca872f014c1cb8032a0ef19a483b525f809e01340ea4f0985223c2414c525d8056037292dc0dd051d0c060b48300a4b30bf42dc8e0ea4af104420a80411d4d49568a985b91da93b963008ee4866709241998ed09fc73a7c2318fe30fd509c62f7862504e23d72929c211248e0b64169802f24a3053c09e524f842219a40ef82d3249b15e416d867084e717b414f823f04e507a6123820b03d1492e2e486510a91492632a864d0e861d047748e1d217e1a3a1f7d02f096213ac276847907de00ca817c47707da13a22d3c3d509f240bc809427387b2169c13942f38cfe0bca91bc7d90b4248da716c15d0d4e1a942d0859f0c6a38b2923ce1303be41161e0839a9f930f5427c8fc88e531ca43f24ff79fee3a5a093c047024d045623381149c4b1a1c82246a98a721aa22dfc67b1c4902962df80a480030eac0004719843e1c62265c14909953e4e3438f929f2f014c7cb51e5843a47928f5c0eb23d51df6759877ca4131954904519f8122467a87bc0e721ed42a634490a8a18705148614905809e2412922c14721e147b607591eca34303ac8d051978766465a921c53b0c95461e0a29186a1af039c86b50d9843a4362920c21f03d93f4632b8fd0a3c708d48f1450d862a14328d2c155235d462e1e391a48c7f0fa48c541c5838a18fa3eec5e50fb944962ea9124a12319a484850df81ce437a91fc23103ed3f0e32d8fc28f9f196c3e747c582821f123e1c65b0f851eee33187ba84fb08ac13e47cd8cca1f3202ac04500a945860799160859f0cf4167523d8bbe14327fac3bb1fe90d6e1de835a9cf70eec73d4e73807e39ca91dc60101b20a62712c5391c4a3af2052d1fb014a05ea91cc1db03b2022291bce5505d9433e1f1850309d916762ca859d219d3cbe11b8f2e8dc31b841bc51f5877a10bc1d051e3878e478a861c48f022604ba001c087010242ac0fb40018096123c8618003000247d291ac047028a1b42919c55503ed48c628e84b4a45f014410780329f7b03e421981c51f7948b62d78444a4571804221522982961b423a8c03b0ea21b4400483669fb303dc7ec52278b72170c2244025804a0de23dec2390f79489605280a30b89488e04c80b8a44300c40fb521f820a117a90ec43301f2117a90dc5f307be48662ec85c482f305e401943fb8b9e0f5427c83fa920b053448252178cc6)) (q (ReplayFast.packedGroup 6 0x2a3c32a935515223a648024c038b9e13d431a862d1f4e3eca600c4f51d3241a435287890c6a3eca384c7910f1e3aa470e8fb30c6a1a9225bca8f03aa298c60084b70f223ba460144b7819e25fc0ea8a6309ea30047298fb914f2198c7d984610d0614c429984bf0896113453885fd0a36472c35c84b7062e2a44092903d0fb21c240d480bb088a16ec8a44e538f121f8c601d03d0d722a42600c1d514c613d45478c0114e23e848088a789803033c4bf81d514c613d422685330f2a1d9c81f91c69447489493741d5980207521c9c6b91525075651181d50d722a441c987e30d8e14c425f8509090a11a472941d583aa2a4c067897f14e240ac1ec85e90fe23f8c3638a790a6211a42efc4bf213507561ef8c031526033c4bf850909a629e4293865d1aca40143f587f11dd21b1c1c985331522112c2ef81d52479300e51184690cd6300c5488681247a142493981891712192a601c6890d75288e28480cf12fe134c6018c051c0a288c5498529064617641ef8ddd068218042e282791efd288e7b88a910a12359c76c851b0f8e288a98dd0812405288e53880cf12fe288c05f909318f53b6606793070f8e0c5c5118ed913a54ade04e817aa463107c67951c78f8e288a8c9c3cb238d44a62f48fe29ca7464c53c44258a5e0dec95b40cfa46229c4212931b019e29e454784c322523ee427a8e529c63175c35c8e30a6372a041f485171c1948c60678a79225211349188a8109ea3ee4770878f232614ba918c425246211ac0b584ef261b16bc987523189fe10928c9c4c3151d44a62868425952244a421287d9072510968c98a63084a2a4c0678a791dc238747dc8f9b150229c47eec46b1fb9464e5489129084a2a4c0678a79214e2a048a38eab0ca229c47278a88a25313ec27b8a631502429e0b58efa9fbb05ac86544259522109474ac33d25f5109654780cf14f2130c21285210a3229c454087599ca64d72381c78f0a61109627d84f7084a298a239d00713a510968678a8086b7195435040cf88e62a441ad80cf15250d6e28f8eea819f2a3c2398a91019e0d6c246819d1d2a2a04212850d8a1a298a212c6550d421fac75483d90fe21b1c3f7876709ea11342128fb31c5e136c211846508ce131c048838b0e061d6274ac47326862a42239ca8f1f762a4c1ad86550d421fac77487ed0f3e193474a8a6308d211cc2898a8109ee404c7ee44738c9a11cc2e48fdd951214242414e959d2a2a4c7ddc5f125893a560678eaf26462a02727c5d507be0ddc2298fdc9c4f13dc809438f8bae38c2067ca710a3a227c45082cf1526081c51180cf062e0e3c5318a8f0caa4b9c3f58ee9207a2a447138fbb1501389e27a8e2713a50e3e538866b0a3a142471e8a8108d20e3c600c4f717ff1434548438f98022ffc32541d583121052067cec7019e08b474a40cf827619ac28e91930cd604ec16a88a1113e14741c78e4f03aa033c17280889c9f19ac09d82d502a64db2103c13b0cd6147430080d90672393c0ea9231261a082c103931b214e44a4051838f052a1ee416a531b82aa02241df83c908814c3619c8ec6a4630364300810302024c322f0cee90d2511ce34684f71f6e2a021c9c7a313a50d6e2f0835b144617ac9628a9286b70d6c105835b048e4abc54985e914e203642f0833905310d6e98d92af152617a453880d90a3a178444f88a10cd60ce409d81d524620e3c1ad84450b860fac14a8f39214d0d6e9578a930bd229c4450889f01b24c6c09d851d06720754918838f0cd64dbc2f0845906b602241c98155052a185c239531ba6de4abc54985e914e20aa41c9820726390e4e9578a930bd229c406c851d113e22841258247244e0e4c98d536fa55e2a4c2f48a7101b21474727536d83b60222918c51d246211041e4815508b202229b5cfb909ea3b843c79002a6d310fc22180d90a4d4d9e2eb85d914cd3cd631286290bae1aea68fc2171e691c7e37e871f1a3d4d9604680c09e5f0f14020804d01ee3cba369c149021a1b4a77bc3df1ded4d8e2618feea6c300543838160a6bf0c4415c4ef388a617cc7795021849240829aec4631e954d6e23a87d8a6b3042c8cd535787aa1eaa9aac315267d38b61948e2c88eb19f423a4ee78d0e3b9a9a9c6810c9512b634284aca3d702448f5519f81d2467a967c5d5259d4b262ec92c8a1d3012487447998af61e647e853518b123cb29a7c767207d4d361e4845ea573198495c534b88a610fa9a4cea90f65482e2828315241515662c485589caf036472b5213889a484a9a3c7910a5d4ce60489338a11b042c8465345848a0bb27f6c30b1fda1a4298cc66726314d0e2828e78a64b480c65047998f324c929a0cf490d194cfe28592e4a67b0d641bc50579c6a3aa482b533b819e041a99cc19f21b94cde2f98442a66b0f2414b845ea2671134899533386c2121a967c5ef259d42fe27b84fb13b93fe63e587c91dd2387485f44839e5a0ddc2bc8ff909051b262f986c8a6631404419532f8bb2116c1b98625079a122a82bd05709bd4cb629b85cb26514cae1bc8488a2230f1488853298cfe17ac12287aaa26f147489b5327878a1222992c64f0b96152298ec6012639101614b8404a647140473c4e2d8f0638dc71653219e361fcc39d878908c63a5c2cf84dea63f17d4149531d81b20a4a98dc16500654c661cc84bca62f) (ReplayFast.packedGroup 6 0x4ece2e784fb0d254ec60fb82baa75f4e5415d53ad85b60d4a7b5cf6b1ef54eae90a8302a753190429e854105aa09f486853a7a7260b5a9d2c4f516114d0627b84fb15693c1e2a0853f1e0d151e9a08546a74716ac0c4818b0d394e8603d80730c82192432281811f294e7e0c5840ea73b08bc759539b8c82192432281b5035e3e52783c4b11e0d4e66320828104fe0b4a9cbcb7916ee0d245b953958a76150491f5393836a07729c8c64922e70f142424fdf822e45ca2b3c6570c9e15ec7ef8566a71f14ec9c2538d87964d2a9c5c5b10b72188a826d2eb20994e2608090ae9e630f2479853878ba24632916c5a924594e162349094a7070c2c349534788c64052921c579260540b66fc8df3083e31f2035c06f00e613440358053009e11a433584bc9e6f198c238937c8b430fa42d04f03889a0e5a24bc66308d24df21cbc4f721224d1a035c497111e17cc24b888f1e0622a481688990bae222c0288021003e01ac0118e991e6e1f647708f5b112a146c24e8397115a44b678680ce9e6f173c27b8f370d2542467548ee91f6618c4990502d892e223c03780730a1e1342781c497111e01bc03984bf0bae222c2858699115a229426886550a1e147444c880509ea11ca2ebc5f300a601341ef8f02892f01bc03984d1093a125c45285d7205a19344548681248540b6037807309a222942eb84bf212222a47f7888b1e5a15e481688ad0caa44b49a9502d8af222949bf8511019e226432b84f70cde40b429850918bae14ec037807309a21a0473a45d7913a01bc03984bf0bae22a432888a509a242443ef87d90f3e38749a988ad26fe033c094c65702514d4e2f4835aa1232274328802300e2404c7bd84f7060e226428888ad03ee195497e87ed0f3e3ddc33945d7a6a622b435c937f083601c403985931ee2175c2f89090a6a72274028804f097e17a49c08497093a229432786550d421fb43cf867305b643449a9538180de01cc268537f8bee198494b536f8be616bc21586209dcb3b949b78e56805f00bc1cd4f19847e3c629bec04f00a612f29bdc5011c794de62478cfca1bb051486e51ef80a647ba20bc5c30b62105a1acc3df08120d6422153778a2a49d2985c1f926154dd633e911f0c724a6a9b9c30d04824dc619385eb0e6516fe2f182410ba616fa990c4f91f5d415e235850103a916862fe844885eb118c990905705ea1fac2d08e968f9f3af475287cea6df0ef41cf536d8af21f729a7c6330d1d3a4632f8e90a5471a1495144f18d0a11c433192a309e1445e783868509d613bc1f491170a55101620281929527141434dc3150d3503561f580d50891168e33f868f0fc21f642d18a929d6314dc2e48eb11ef54d2e29e853b0b250ff62e784f907f94d0e18a92e4a19b0904186831d0e671ccc9a1863321994d0e74b862d0e654cb62e5865109f21a5236bc5370b960f4436b53238f121fc43c58f1b1cc14c7629d824b1d9a4462989c23503ed44162f58f010f2e1d04316910487c30f8444f530d86e2122294fcffd0fb21e8a940c25716493a462f28e909d030f6426d426f84de3a02937c0970065405e80b84daa46f1a149404ff784823c8e18482ec8e7b18f431a83270e7a3c8a2cec63d0c6a18c4185831d0b3a3fdc91b868e851f10f4147524b807e0aea90fcf611de9316e6a38c5b034a332a902c5e5240948361ef934a84e70c7c1394a9182ba2a428e3c57b0fb93c5e2bd8f269cbb0c343da8f171ef51c2e0ae83d91cba1c2c7548e3509be18f479145658cb20e142f285648f2f401c3cb8f009e4f19647935129860e498275ac5371d69444633f9312a177079412850b3881e063c20950918c42487c311464781ee09fc323508f835a4832834c0e118bd31d66b0909318e93a362bc837b25711f5e97a8e8d077e1f5a81dc57b0f8515962bd8564865717ac195501f84c203b412e501b843e492a80cc30b14d93ff67708ffc9db3195476c4eb58b9a3ad2804c3d126593b661858f7b0fb2387476c4fa79de649cc7bf80fd1d912d265a482049ee719548024f4d8caa3b6618e86a49cc30c747064e598bd60c843534e53a6320e64804909102723b0a706c6a70d4a168485d4495a53e1252549c24525352a4626c863d20752a261858e60950302140ee4a7982d6406a538c10b0282423a531c327061642ca4e9c30b0d2125fe185901891433dcc376489f8bb23b9a3cacd471b32176e9338f1c8a1b4d3c3ca4067a0460c2414f806689d30f6489444738646407a1c9c5fd087d07561f4851509d1033e0ea8a810a0211ac23980cf15221944544848913a60ddc2e8830f14c613ec44f8692819f0e4c25f80cf0a190e4e0ea91031501033e0ea8a810a0211ac45084ef02b6176c239862d0c62033c4bf839314e238f428a8a7915260c8c35287ed0fe21ddc363870d092214d40d3844b01762ffe2f98f4c8727113429a8393071d22860ea8a810a024c322edc1d5150214042358e0d090a12242ed911088e711cc5319355152213ec7d8889f8fc61b1c0ea8a810a0211ac72c84848727033c1c9897e8bb707545408501096f176c98743938f1e3874815839288e712dc5ff8377151222840ea8a811df6227c1b9836102de05cc7508fb70d0a440c73a84730b921f843d0854b03d63f5415d4a8f897e440a25bc1d51eaa2a020eac0cf12fe075453184b71526)))) (q (q (q (ReplayFast.packedGroup 6 0x2b642bd8ada8027052401b83a90ca2404c90787df0442466403480130222043c3af83890f8247225adc53b0a7e0f1c28483788d3b1a740034695861a1a5234ec44b0d3a2a763b6818d16cd1a7629d854115390ece1bd844b000e14ec2a084f307661a743b68a9d831243223dec6490a7614fc8b983788edb16ec29d85ab0a7e10549c883788d3b2d9434e84f3089616ec29d85ab0a7e10541bc83c50a5a2e1a34ec4f30b7616cc05d844b088601042d585410a7e1ef40c18b590d3a1db44728b81096205944cc81a517162df45cb8b8e8edb16ec2d980bb0896110c2a0853f153a12c427b876c953b16ec2d980bb088614ec29e807300e2014446e859317f91db60c18b7911aa485480c43b389e616ec1bd85b30176112c22180410c9216ac2a0853f02b60244277852d0eda13ec27b8a9d11aa105498b803302122d9c0c48b5b076646825b3c53b0a8243223b6c4f30c9216ec0ad84ef06f616cc05d844b08861db49e58ad08edb14b427986490b76056c27783a901d613d4228809102b616ec1bd85b30176112c22180eb0ed61db437186db23da47ac056819d02ba2d6c5b38b2f166e2cec5cbc6ad0a512d9e2de818927460c0c53a4b5b833a4f545c38b8b169f127c2924b43861e272a204c53b0a7e0f0c2044b3197ea107c5f545478ca217242a347bd809e045c5c0471d8c9214ec29f83c727911c4e87380aa8767452c0b1439d877e4eda1bfc04f00a612e213fc1130259080e03880732695009e85f89e2800f2d3c00380271782088c10f83b2800f080c5ed80271782051c0038b5b0216047c13f80f127522ed213fc10b008e2f6c0138bc1028e00dc29e853f0dda1bcc37c8e7f074a0ea45ec839f03db1234097400784062f6c0138bc1028e00dc027837f073a1bcc13f80071686011436686db0e261c745cb9245023e2d9c084801103da2e0459891f704b64f343de8bc69703150429f803d24dd1c761018bdb04fe00dc1bf80271782051c0038b43008a1b3436d839d0de6013c2a0853f007e0ae408f8109021a00cc5b3809716622f7c8fb4007873a1bcc02780271782051c0038b97007e3f7c8788b66800f0e74379871d176a080c5ed827f06fe013c0138bc1028e00dc922811f16ce001c0088fdf0d9a00f43898b3104ae07b238ec027178249145b381bf27323f6213fc0271782039407880eb01de2ed45a18b311702434404a81b3174609fc06d439d84061c741ce4bcf845609fc759439d84062f6c1bf80271782051c01b85b30b5639fc0258049008a2f645d18b43073a021c1e08eb304fe18921cec03704062f6c1bf80271782051c73f80451686012c5ec853d0a7e0e7421e8be086ff0e941da83a927c22f72101c0271782051c01b8be306fe2d9c08682bb023e4e5437686f3176a1b8c7cc8b43008a03a473f853b068e2e045e7810304064e4c5ad919f1ce62e8a101c155029a080a7ccc02705764e545da8bc10a76150407c834717022f3c0dc81dd010607da7cbc08f01da02aa1bfc37f17012f8e113822317c618745da4027804e2e027acc08d0155009e013837f8c920dfa6c5c2812329009e0138b67021a1bbc0904bdfa79a1ef60c38bde8e3b2f6c07580ef16862cc49cf8b80804f192437d8027058a0afc5ad8bcf22d606845c08b6706ff06042444203874a1904322853d17ba0eac7ac93de811706cc0ee40279746022c0138be080c703bc366402785822f3c38e853b0a7a080c031814917022f747cc81b7230a2f64013837f17c60f348d3437fa3ca15845a1820501ea362a101c2c1179e1c7401b853b0a820dfc7cb87bd17c6080c0f090c7172d080e87a820303fe2d0c2b082630392038421e8bd88f7b0dfc1608bcf029e013c024871d047642dc5cb81e121ea07fc5a1826304ca072406d8bb5002e02548d58b31074a1ef436650b7847614ec2a0803f01124e341d28bdb0d9a03c491f8bb486ff0dfc7cbc21704320ece5cb939517690dfe0728081009214ec29e86cd0766469c5f1408b9746012438e86fb006e1904322853d16b60504085916b025e12349f28bb50432022c9f3808101ca4f8c7cb86cd16862f64133837f216d022e0a0810b025e123432086450a7a02140ab8f9717ba022c5ec53e38c82191429e808101ca03e47cb93e30d994f9e0ce81dd17014f960ce90c517014e9e024821d0d9943460fc90d102020b6c32093a6a1a30b6c0a690d08f7b03bc0738bdb168601343de53e397b60ea45ec43b3874a0ecc1d693e1a76e2f629cfc5bb0b564e7c2b653df9f2e2f629eec21b03fd4f6e0b38ea0a7b3390c75e53d7809a014414c53d596b2067c5a050b18a12117a5fbcbf717cd2ff69ea8b8297e72ff41dc83b717e52ff68588bfc880f14ec29f840697ef2fdc2b08ba6a7ab2dc42b08b8c97df2fbc606520f8b921944907901287670ecc1dc8bdc97df2ebc2b08bee97cb30345f2854517394eae2de93aa838f071c18153d38372398a9e7c3cd279d4f4611d938ca79f08e49a553cd96620fdc5ed53cb8a76150418a90c8a78f14ec29e823b278d4f268a68378a78f0f1c2c953c58c92121a940cb7325022dba109c22f04254f0e1158eb2a7830ea48cd53b5829a4ed29dfca1706122a629dec29306814eee0a69392a74f4e9c1694b95972a15145da440988120de29dcc64909114ede29e853f09460e7a9dac1012725) (ReplayFast.packedGroup 6 0x2d2a3afc6490a7614fc025804717062d641dd93b727911c5e5c68717272a031a38bc04d008219241e1840701f21c5c119808902ae121238bc53d0afe2e0c1d68409164a00d429d8b77272a39cc5b98b7101da2d2c0a381230dde4e9a059c64909090176009805d171d02c629d853f06f20fc459280410ebe1bcc36f8717016602c4076800d16e649047978b768ebf2d2c026920316b23f7c0c9472388120f0c30e86eb164a2dcc076853b0a7e0de41f893d116962ddc0a3910101651bae29d854126264a0234ec379097316ec2d59156887f150429f804d012a12e202ec00700ba10fc0818155234a07745a386410c9214f40dd81b3097a15fe2188e7a887f0f1424087bd008216ec2d5843f082912e625c8032887f03ec2d985bb0c92150429f857d168e013404a8033097203740be811d276e127c21f44b98c9206cc0d6811c8767013432481dd04fa06cc08e41ab878e020a02ec05d000d020e324853b0a7e426c1bc405d8a7614fc02e83790c92426a02ec081010a2d1c0ee81bb1811004e003801300ba001c0d5853d083639ec59880bb0c9214ec29f8083090a14240c583792742020404291e8810714f420d8e7b166201042dd853b0b5614fc1e2848106f210540be8649083616ec2778083023a16ac20a80fb0a8214fc98b8033237e19040de8f3c8357001c3248407090a06ac081841b081214f473d83b300e214ec2a081f70c921214081815503ba0144320917127a22e4c25c81bd05b112e60228b61166e2fac5aa8c0701ce0eb4087440d828242321d9c649090a055405d80410c8219147ca827d80d207720d5c3c302060554204827d0356077213ec04f02aa02ec0208f8f0afa04dc0ee4083836e2d3a02ec53d083639ec5c1841f170a2e2c29d853f07860de41f88409164a47dc36e86f1080e19245a584850326480c8388b588027001c29e801300ba2e0c73d8083085e2e2a041c53b0a7e0eec1bc853d1d0e39ec05d85b30b762e142228c6b095e2e1c5ac8083081a14b45c4408387e22c948fb86dd23a22d2a02ec0070a7614fc02e83c308120de41f880831666435c0ce810304fa2d740a681dc84fb47dc36e86f124062d42041c3c30812040c20380bb0082020c02986410c92191424293b71f29020e02987c100d305949ed405d800e017429d854116b60ecc3b6405d80ba02ec2d985bb0c9216f429d853d00d2110c5f68b51153a062c3de83f102fa06249d184ef16d22f24181827d01062b64067830d13d509f656b89e9061a29ba041c037076e03ac022857f08a23ccc3b5814102921b8c5ae8be9217206745a78bea80d316cc2dd86490a7614f429f8e7b077611141bc8c6b2135017605d85b30b76192429d853d0a7e2f9c73d83bb1d0e11141bc8c6b095e0fc45af8b53229a480c59a86f30dbe47da009c007002601a4041805d0b760dec2d980bb088616f429e8b5304fa2f4425c869d17ee2e9c14c826d14751a761628b5f034a3d8225ccbd117864ebc1a38bb684fb16ec2d980bb088614f42a080c704fa2fdc9d7853d11ba040402087b9078a1924242818b2736398a063c5b30b56189202ec6490a7614fc1e1840702060de41f8805d21ae06743af405d8812011459c83ad00ba2cac0748225018e12e40a681ab220d12e62048b21163e043e0a09358818f03a41e1840900822c8c0638b21233a1b9c378810e818f2c8c048822501d20eb408180450176013c482814d1f1e042458f919b028e2cb4736823316522c9c13381e1018a4364061c7230dd501762048b39078601040638b23012212e434e805d01861b9c378810f1642013c3dc8b2d028e2c7a34ec4090206010434e826327862ca42b0826d165e4eec59184b90176190432486450a7a2cdc0de881f1f29031e20480c703622cda34ec4090176010459184b90122032437386f1021e2c840278f8f0212047c58f44b98206068c0cf8b2f27762c82063c40702061f02041c08301ce03a425c84090c3a2caa041c53b0a7e0f1c1bc83f101061b7437391f70972101c08184090c3a2cac34e80c7033a1f06324875f83ba1b960aa84848d3b098c133939d1651020e29d853f078e0de41f88083033a435c25c84090c322cea087d203163d020e37880830016023425c840902422c7a041c10f0a7614fc1e3837907e214f406286e50db602b425c810303ba020c2c944b9966a14ec2a083b38312044698982bc821f14ec29f83c706f2098c9ce810f174e099c5db823916b616ec2d5841501f60ab2087c263273a102430e810f006a2ca41338b2a821f04440818263273a01145cf83891742088c08791bf17510e260818e628223040c02282670c3a04447318bb28223086c08791bf1771043e1d5922880d314ec29f8b85078610241bc8b2507e200d404680e7015a1b7436c86e3018a098c034939d16e2099c30e8b7280d31bc40228b8d075a2d2c9018b5900d22ddc0a382270da101a61628b7104da0b045be401386f6011405d80070c8216cc2dd86490a7614f422580eb0752110c1d9869d171212045c38b5b171a004c5a58b59097205242479359158e15fc56440138d3a001c1d98b89089616ec1bd85b30176110c5ad8b8d09022e1c29d853d00262b4c5fe82c516ee19b456a4013800e112c2dd837b0b6602ec22183b30d3a2e245a5850b09022d6c5c68b87163603ac022853d0026)) (q (ReplayFast.packedGroup 6 0x4b2400e893d007e38e449085c900ea00f4020807b11be3d0c48684fd07c645f420845078032007401f8e39007a010403c807b0bea4b242838921127a237c2e48f43121a105c9a58c0c8a0f00fc71c801d007a010496485070e3a193432a88cf0cde12fc46548cf8c9a1f2c774868d09e62082465c03f1c721c743268041091613cc34687df0fb21e7c70e8f2726a61db67c288ce8a0f1954020892511c6193c9a987ed0f3e19bc79384bf1f0a23e200ec077008201ec283876c8033006400e88cb0a12208603b804100f61db200ec019003a1bac4a3401d8032205c494801d122e0f544a0864f008213e492592eb05b60c1c9968fc70fbe1f6447e879f1dc211a426b84870c6a4a3240bc03f00822b1a20bc4fd082e12b200ec01909fe00744a344ff88d6010427f401d8032007422688e70f7b140419ac077008201ec2458e3d09a100764a0903d0fc61b1c27d80410a5e12fc51d40198032007419a92c100ee01d40208821091629bc2358469102e204c0ee87bd0a16209a537c041090e208600e807700f61344403c33b23950cd603b804100f60cd200ec077007e010403d8a6f003a2a74403846909a2122c279882111ea237c486935d0f121f8c8098ac712412086537801d0c9a010403b807b100e11a4268848b09e62a7401f8821119e234c26186591f5622bc71c88d72496404c16d9138904329bc00e8a9d100e1184234804100ee01ec268848b09e62082563c5d50ab9208632692eb24960c1c16d86910fbe1f643cf8ee11e9623ac406c4c30cb219ca403ca6f003a006403b804100f6121c24484bf09a24abc410880d0c9a3fbc2848806953b010451d807700f64bcc2684a6f808229bc23584ff89fe1222537c04114de2a74234850b09112a76292927494df01dc020807b255e1344285848a803b006403b804100f6209c471893d255e0cfc26888f9091613cc537891126ba1e143bb90c1070a24cc00e8f2094df010451dc46b090d178627d85e0914711847ab47fb88c6447a3dec01909ee1ef43d187fa8f7b13dc23180190fb23b847ad84d9100e056c284929c8e4301047aa43358c86198c26884868033067403b807503ba0064279833525d60c1c3de833b030e492c16d85010a1228ec39088a310aa24344f5c31b18591c864f587209477229c488831b02ba340a390c64d0e4127ae02087e30fca1b1c3a4853120060d3425f831b090e11a444849058b9e3f223e0c19f199d1ef62858019a4ea0674020848b1ef20cd403b807b09a2067400c80170a2205ec94e433580ee010403d83350edb122c268846909111dae3218488866b0cd4824475f9a064224664472386363e0237fcc1904ae32522b6c56d0dfd0a3e06c92272475007619d927503be384c108801d0c360a3a390d03d208620ea00ec33b00ea005c00e81df0422491c30d92af24b51c762e485d110951c66326913c8e2f0234073871326c91bd633592368dd70c5497546e580a2013c32182d88d3b014402685c30b6e0a622bfc3bb267915b601a804522bd12e6191831b145110fe30f8b8e8863098c1564409800e0d849e24407886214f429f8d4c870f0d5c1c343b38e4204aa13ec00706c24ee20d5d081239902ce1d68e7e816303dc6c54083801a07fa034c23b1df9017602580491749004e1ea831d0b7d001e003805d00d202c40098083016603d40aa81dd02aa013402080f5078a022410a87bd0b7616ac29e81b3037610fc20a857f22ba187c5f58b61180e2d5459b8bbb075a03b4087408380d2001c2038481002602c40c58083010a021c1dd8bf301ea013402085410a7e0ecc0ee8033036606ec069915d12863acc5d58b3717ea2fec5b08c0716aa087401a80ef02923f02009c0690026001c0d584810316020c0408085274210240ee41ab8356192437241ab83562cf40ee819d04fa013c7b08b3e84fb06ac0ee80410c821924322827d097206245cd8f9489731ef40208649033202d4750811d081306dc5a241ab8a7614fc040869c8163001c0098069016206ac1e393c70a7e14ec1bc853d0902055425c8593045e077420481bd1689102632082d28163001c1e3853b0a7e0de403480410b7616ac07a80b1081212040aa8415087e0772204c1ab000d02c630c805c80d301740098007168201a430d93c70e46001c02e8013168201a41e3934b16ee2dcc5c28b4b028e14fc29d83c706f2013402085bb0b561504117823516e22dbc0588b870902105404a80330212047c38c86f4816301245b980f1169600dc25f83b50e3a1bac68f406980d2187c1e18409080e1c5c5b78649250202c424240c7863a033a034cb8d170a0edc5a58069164a03bc063856d028e05245bb8f2f170d15b638b8b6f179e2dc40f08049171a088401c80410d9a1bbc2b690f116c915b65e78b7101ee01342a0853f013a3f7c0198b59021243a2034cb4b00d204fc0a0814916b22e1c1e284d1093e2e2a034c04d0a7e15040208095006604245a58b85171a1c5c5b782210c921d7c0788b73179e2dc40f0806904c61dac08f86ed0e3643645c183bb276e45342b6476b96de2f3c5b881e1021202540798b4b16b2380c376811e80d3013429f85410082025401980f30c92458406d876b00d204723b5c5b30b7614f40e4813725211d7e5c6871716de08845c283b70ebe013429f85410082025401981092336) (ReplayFast.packedGroup 6 0xc64185918d0fca1d2492582db0699007611f8017061e174400d8f670cf2205c01e831f0632200c44d82cf0a6e3dec44687e10fb21eb494d8889003a225a01ec817053e005c18785d1007a46347bd8920807b1f943a483350695006e20b8019110a217414f8733082e00644428f6711560c6400b830b021e492a00bc03f1eca1bac45386eb00322204975924b060e0c6416d80170fd20d2a00bc6eb127a005c00c88810632205c492864f118e172c27e924b05b64bac18382450e8a1d0c3a0879f1c6a44447e882ed11c624cc31b86710ce615e4261905911f1005e00c8f530dd6031c4928417128e1764409803d080217c431292eb0d06006400b801b00ea17141888250880300fc0208b95177901d62008820807b1bac06380750bb224f400c8881007a010496488e3124a15e430c8411082613cc1e783e31222216433e8eb50f0e1f447a584610c6a214203ac6eb082e251c409803d00824b24471801700ea006406f8881107631a405f8ed1104d20ee00c8f5290271bac00c88810fd30a7c42c476d834a330a399c817125117766ca8c3704b635ba27ec5370a72249427e893289ff0fdc6cf44178bba13fc20b865525d60c1c19a87e88e434b9c14f8e42882f105c375893c8bbb4bac20b831510b113fe975841700320c5444044178032205c7b3841710e6218476c887a882f105c40b8f670b9e17ac27f884b113608fc18685dc89ff105c7b385cf0ca213fc531883689ff13fc3288f0f047e17ac33d8eb107aa1c8444b45598caa19ca27fc30725d5105e27f883b007e010420b855d007a0104964871d0e4220fc7a1884689ff00fc7b285d1007a01042ac888925921c8427f45598ba20c3412093710ab1177619387328ab3006401e804110ca3dbc96487330bd2219a283c30d0e6513fe4468f43112d13f62ea803f0082156220bc5d910750c0672a8e1d06523832087c2db1ed5031e01f80410bba157203dd3231f6501e6023810e80ef19447d8401d807a01041f1850322f5006600c804100f201ec00e84170a86141c32a864f018e1db42bc8593107613fc463830126a622bc03b848b09e6410c3ef879f1e4e13f203bc07700f6210a27fc01d018e01e403d84170a861db42c985790a0e193c00c865500ee010427f8821116a13cc4098891090e4d4c2688edf115d204e32a846108d23ff445887c91e4d1db600e80c7082e141c32780190caa01040ef88bf0af63c343f6879f0cde3c9c25f84fd9f0a22c2063c6eb018d0cd616d924a818f031c27e8579082e141c2bd876d102601dc020807b09160cd426890591211204e283841709fa15ec2bc80c703be140448447bd808e3efa3b6c4170a0e13f42bd8579119615ec2bc8019207a1f6470e935311cd13f606380190a0e195420b876d0f7a4d4c46984ff09fa238a3dec0c70032141c32a84170eda3c3435287bd08d613fc40984fd1265204e03b804100f6228a3dec3170032242440e831d112d1db632787ed0f3e3c9c3b688eb08d222423b6c46b11210c0632780410fda1fac3cf8ee90cde404c25f84f30915031e283801909ea031c18084bf09861db49a987f10d8e39323b6c0410ed90c0606380190a0e1ef427a83010dd6238a180ce2f1c824d4a063c0c7062e0cb440940c789ea105c283864f0a8601e403d8301018e164c45c80190caa493a45cc0190a0e195403b804100f61f247fe84611147121c421cedf09a1031e409801910863ecc3c487f11e1a077c06348438032141c32a841708c2077c42188911e1a031a448c7ed0f3e2142063c0c70031210e2838417003215ec06348139026006420b85070caa1a943f687eb0f3e3aa471a8fb308c218f442885790af6077c42148518c9e0104831866e90873fdc06743018032141c32a884306021a92421c4f507aa1fac754929309b50c0600c8f0d06012076124907f1dbe0844334923b1c150c0612487bd09ea00641ea84170a0e193c32a832320fe056c26d87850f3e493c49983011039204e3de86eb10b11ef600c84170a0e193c7578fa91d323c343de883f10a23b7c42147bd8032141c74c8f0d1d5e1ef446d81df0af213f23dec4170032169c0ad85070c9e3a6478684f5202a3ea43de881320fe22441868e2d1dbe2072448c0191e1a3b7c06748138032141c32a900510251ef620b85a702b6006474c8f0d0a0e193c7d483330b3a033c76f88908a0f105c00e801911861bac49e84fb0ca2404c3ec8e1d0a0e113446f87bd121a3ea478688f51dbe24b23dec01d1186141c22687bd11bd141e00e84170dd624f446184fb20261f8c36387d91dc2208428388a31f65141e280890c882f105c40b8920882f205c20b44fd8caa0104326903d0fbe1f643cf8ee10cde3c9c25f848708c211ac2348fb311d5105e27e801d003201e403d88b9082e164c37589250c9a40f43ef87d90f3e3874793935311de3b7c46b44fd8af2105e020803f0ab6248400e88b9082e1bac4924417a07a1f6470e80191e1a077c48e401d80321a7c00e86bb0032007401f8e390a0e15e427e8417124a15ec465c1df1265105e00c850709fa193432a8579007e38e446588cf082e1c7442588fd11ad105e01f804117ca172400c85f5082e234c42388fd861e17a48a248cf803215e446785c90af63d0c473c1df11b5233e00c88d70e3a3d0a465c03d00824b2227ec03d0082))) (q (q (ReplayFast.packedGroup 6 0xcac284846108d20ccc27983290fe21b1c80143299f3619542798f0d0d421a942f583170e0624545688b01149641245428329072a269a381c65509860d6e7fe87028667195427988fb15c62aac7d987890fe2229c97e835b1e1a0c5c56685eb15de290c8248a7d25be0e544d0432b8caa140423485090c9a22fc1998aa711da173c81e87d91c3a4d4c1958ac514ee4b9c185831d147e3afc1808adf072a2672199c4f30665230e9218f26872b08441ca43338c9a1954261900086570ccc4ce832b20f628fa199c16906664b9c51f48bf8c9a1954230862a917b148c7cf48b9a64e121245ac66b0cd23a1a458c08f02c122be085916c9157039c8b341c581ea0712451c0ef239921ee0d18716802f11c428780168e3f3fec34646a78d1a1a94353878920dd0ece113901a8017086438f86e70182002c00683b28e7706f478e43958bf242d41ca80d906720a641258247006604d483b468d8e761fc483e868d1d7a2c5445586a70bd617a443a468d8fe241f43f184f70d191cee45392e50fe21a9432e86a71db641f475e873b060e383418980cf14e6228c43d42ef8c7a0bba453c50b114d1a36352865d0d19229e3f890790fe241f427987e30d1b3af476d86a50d4e18b42ca85eb0d1a229a455c7f120f1229e43a8b1491473b7c53d487b8bd6289243acaf314ae3b7c56d45a38632168a427cf8322d249ca2d1c30b0b45206e114928e8fef0c2c72f92868e2746ec04687128967392c8dd42098412163496d4017a0b23aec117820f073219a42fc929710f612cc98c813902a2212c00b84488fbb0f7c8ad80f71d0e110a3cdc67d26ad07562e781d48eab35f46ba85611ad91aa6185831d1d2e1fac71a8ee90d2218fe3198e1e860b0c4418245a58fba3a947cd43ff88d21aa20eac03500760f5427c83fe82f314149a1403980724d544984039914e18fc48381d50fc21c9c42785d102f2236401a803904c2090411f80cf10ea169495e8ead126d18fe0ea87e10e4e213c2e88035007222bc1308241047e033c96c887483ab213c2e8863f120e11ac28088af09120754349891b06ee22aa31fc84f0ba218fc067830d114518fe42787a30b4b0c44427803b006e13e445e830f03aa327c1bb891a83ab17247bd8f49116905e60bc88bd0b9e229c01d8035007213ec0ea87e10ec21c9c1ff85a504c2213a0eac179117a13ec2e788a70d2505e645885f30076001c3aa8907095a114c2ec83df114e1fdc279840f06ee0dbc2358efb123618fc0ea81790b9222d440d8937019e0c043cd475588a60f7c453884f0ba222c42798ee3123622d43aa87df114522d601c803b0ca2152a458c0390076393c907891a915f0c1c3fb830d019e140444048ab89f622f2453c30f109d228e27b86929137044c0d081608847197c1c285e507b2118c78a8422802f005c7984897802e4eaa448c0171e0d223600b931c9113005c91c4885802e47ba440c017204d21ee00b8e52840f005c10346c9802e1b2223bc01708ed21de00b8f9287df005c1f74873802e48ba258c017096121b600b900c90cf005c8054865802e3892430c0171f21217600b8f8c90b3005c7ca47b9802e1ee242ac0171c2d214600b8ef89097005c7614847802e3a9a421c0171d99166600b8598907f005c736483b802e39aa019c0170065022600b808889ff20ec27f8da707ea368227fc3f909fd20ee61a8c3307e630c241bc3f518411c2e61c82571ae10c1600b93ab225d0a461248f0905320a4404e83048257050c09542f58cba0bd2192c3250e151596327856480cf0c640334179814605e206ac51d01a9209e34390208d2b174434a47d781ea4f4a39ec5eb0e7917fe28987d68abb17fc2ae4387874e0e1a020c3eb008120861879386903b0cb440e453f842e47ca1f0c53f07c1168628a85a08f1b039c9b241ad835a1e323a8c5111e6d09ce33e82728b7719a492941158cfa0452052c67d253500060a28000803316ec052400f802e0f3411c8f38800b0fd43a886dd015a00140078018902f49ac185830f1299157619e82470416157414c411985b20b4c08c925090271aec6b3480399f6067c63d47ff82ba415478946678cce4a5a3f4c5a90b5e110a38ec06f00da077438e47ad983a0fdc674474180de01b40ee4733903213dc415471d80a601346ae8c5f083e355a375c52d1ab91b061e383770b2517de7dc8fa30fa905e600b824d02f1172e0a7918121f9157693a866503920b6227ec2591f2d037621480e101ba117c04f85f52431137600b9192882f19ac8a4420180921b0410044138216461a1b5c357074e0daa200c03501ce1afa1d8d3070a4d0836343914e826f0e1486040d5802e180433383990aee395c06a820d1d863e4409b84bc86cf195432d8afe866b00dc01a8c1484a3353c1a38d34825b0ec41b3410f81d203b460840c78072421203ac1450259010612580d7014d00fe39d8f1b0f121f9426e803d8b361a4a00ecee11caa396a00dc017009e3d1200cc03b07ea0ebc7f040178036005c7b38019003a2184185924b05b6205c43992d31ef5006e00c801d007e010400d8ac710e5006e00b801d00323d9c430887b24960b6c00d831b0ffe0b3c433830b0b923dec3ef879f1fa221dc2fb8e6925ae118488f886c803b00f47b3801d106d00f600e8855007a005c01f80410b8e157438e403d802e) (ReplayFast.packedGroup 6 0x149a496c2590e2d24a66c082191b251bde37b836a924b1d7c0d181a11895002e133800a8f8334143e08c5e924306e4849491da63602aa48dc1472335245e0cf8f60921b24344888c4307e630fa488c3f507ee379a486cde318820fe46fb490998d2107c6d2470b87ee107c87b4005875e00122eec5dd04ab0954385490789861e049ae48fd86de00ca31cc5d1047e19e41ec85ed0c721eac3c387e11e9618c482146398c7218bc89f48f98bca446a47ac4631f9a4d72477c30d048217449a782ec91d705747708e55206a38823ffc3d50ffd239e29e911291bf054c08184dc8a0f090428348db89ea47da46bc5d126e5028e04e80a30529016e01b805a91a71544910918a912303d40dd917f087a4972428c0ff0786474a426c3b708a11d662a88e728d5f43bc8a1468b891e042c265463f9e520d32315c60126d103de07b80888b53014411780888a23096c2a2830489e316c42d493d685130a2421485c489df166c318868b09ad0c1631f9355141214444fe846b0c562744182831709e2282c426817521fe1404277885113be0fa418385cf13d244c4349463fa6aa2824315863f13a1144631589d10a223b74504451189e2282c18283170d1a1e2431589d10a223a8c0ad87591f9d18ae5038305062e13c450588db0fd64d54504864d0616235a182d355141213c4505830513a218ac185831d09f613dc4ef89fd221e3bea182d355141218fc2788a0b060a0c8c19089571d16270231fc4fb11ce13dc4ef902513f90c16182935509e21aec6ee4305860a281a315c4f114160c2c18e862b0fd638d4774863f11ad18ae27888db14150c162799355141213c450586550c9a0c144e886a9063a178c2f58ff9140a493c4e0430589e2282c182862a89e313c44e886af20a21d66188824d21911abe27888de8a2313dc27a8a091c32277a278c89109e2144474a44f18a221abc4ab84f111a627f2278c759140e4bcc4e0824511d623bc504864d0d221f6472a84f102b64b2a477c6b90d5d23ae185920b14111d6650388eb0d5d144650386af11221d644fe851111d727d480187911dd21ae4504864d13a51d6650388910eb21abc35586ad0d06255c0ae831b11d635245e98d11082e399c7398e0a91d7142428589df14120f542e78a88912f39cc15d47598a3e146429089f513fa27a4261875891231abc44886b914112246279884d11211abe35787cd13a11abe3578a090f8e27043328f5f067a255c5038897152627f2357c7c713820c641858a070c9a19947af88e30d5e1a0c42688d70e861e441a7829b11d613cc448c4f711ce27f4448911891d714cc801844b13ea189c2d5914891cf13dc23589fc91af38d477488d70d21238e3328eee91bf0cc44e842f1848a0c9c17848dba0fa281a46cc5190e7d235e27d84f713be27f477d90ff02b641744e847db8a661f6c34948d38d72282450384f70616193434887d9003a3a544ab489791ae23644ef83d509ea234c78989d10626225a46bc8d713be236635c8f7091af13d44698fb2912f213444b8463270a27d2469c7871dc21d9c3c7903f200627a44fa851b1dd5233e0c08d2e8c5748444ab4305919e1fac774884d0caa193446989fd228e18ac4fa84610cd60c12469d03d21fe277a467c19d20a63c344e0881d1409231e0f58f76917f1f649c1481d8bf60924196821120fe2074784809d053122f611a823b057517e622c82ab01a20cce3f486268653142c19488c7117a4efc45f85f90a160ca445e850915863ee43c58f1b0f0a1ddc4638a99066611ec50b82411e222c6435d84c3243e32d2461c2db057522f62798509065222fc46385f9117a1e8c18787e311961b1c8018ac0917b27944ec830b119517e6280832909e6142c45f8b09118e2a1c2848ab50b9e4e0c3ef879f08fe17e458188bd15fa2c1c32688c2917b194478b8b068bf3140419484f30a1622fc58488c7150e142455a85cf27061f7c3cf847b08fe11a4321832b15fa194435d8b07117a130c79385f91bca15e42a285731ce635e2465c5cf223a3ee2433c18d0302219a463d07b0652142428584f31196231c56188cd146a21b476a899120da2792465d07b0652142c2808b09123229344368ed509e626a48368a02918f22fc194850b1f721e243f188c7129240f44a248c7917e3ee43c58749118e142c194907b14b621b49af9051142e0b6c18b829f06a1231e45f8fb90f121f8c19484f3207a1e8c50a48bf88d20ca42808ae50a122ab42858af708c213cc45f87d91dc23eca45fc4690f4627ea199c33308d20ca42848aad0a022b942858c0315ed0d9e77283390b86212c105923a86670ca4284850b0a0219645838ac118062c62194c333065211fc23484610a1214042798367118e22fc3288f6d228e300c55448bf89e61404284846108d211fc1b388be918f2b845588af90cba173c328904706460c744d2921115050d9e9818589118e27fc57f8367061e178c71448c7918e2aa44f0865d253d231e7d98e990f123c343f187a3141922fe57c8ab7124630047578e9906460c8456a8f0d1356293c1ca8b0a914f4a5c49743338a1614241948abf0a02142c230832906661e247d98b04866711a428587f115e6142c2808b050a16197435283170d4217ac7cd8f0d08c213cc49f8b1515b6295c8248a9525be0e544db432b8b124c0a194c5010a16)) (q (ReplayFast.packedGroup 6 0x109c9858e9098270e540674bf188820f045fa4a058c86121a1c8c58b07211676326866e872b19a45028394807f167418e803f17e23a246094b858bd21aa239cc73917090e8673783a0983b07cc0f44c159ca21e1a609c2ef24f5125624a8e9085e30c9c1784367872a0d9a608cf7b0d1e17441824bfd8d0a11ac4734391872218ea0e8c1cd086607425fdc24905592fde5fa840e85e3422c71b82f088030114200400b987a3674076800a97eb16bc2db8620801736746738c711b6a002c6c24bf380ae3bc25f7d36f266d2f665ec8f2a97db251c6484beb8436088c6bf4be984660b425f3c9d5098627322c8c5910b1e02225f1c1e5247d2f86047809118252f7e871824f023a00ca27ec4fd1a31182e21486170c160a1227ecdaf188a32ec6e68dbd248a420427e4b1b84962c6a5eecff51ab245ea5edcdd70a5a37725ecc5b10b7218925d5cd0718c2068c6a748fd975634dc47e8d3097a703f49114b2d965a35225e8ccb91ec233ea5e4cdff19f6123c6f84bc78afe4b3c7434b31a17e2cc4013484d87ea21325e1cd471a9214b46a24bc181fe02e20f0c5d103c12ef62e2809921752eee326905a8fcf19543f386709773193c3384bb790a2122a375c6eb1ac92ece231871e832f4b940cb4b5596aa359a42ec5e31027174486644039c6a3ba447741979026065c5cf42f588ba116c04441978d762d5417a885d02d6065c20191c290bb2d54295845308b22172492c08521c9181e303892489d711ac5ac84ea97572eac1a283431a512eae69983491a592d566b1852d1abd1bae3758d60924b184c2a5c0ff24450bd635d82f51ad22d540ca42f590262eac17a8a8509ea299c242819508de11b40cd82bd012e00cc0f292a70a462e7a17acbb3175642741848a01277e197418e86a50fde1e8434687890612118c2428195124a122c0ad82bd02ce0d8417a84df03d6210c319859b03e6152c1824bab902613dc5d58bb3176b0c3c4e74bb38d7634fa5d5c6bb061634fa5d4ca75089a299a5d3c5af0b6e189a5d2ccdb1ec2326206ec0f901b92e8e67b8c791a292e866778cff0ac2335a5cfc6bb1ad12cbe5a38b2e97370f341e48624889317cc2244b99879248725cbc3cd079218a25cac04d00a61102155cdf121f63632154c2a9055602225c9c72d0d4d00f627b803c9717173c27d844d0fb5258618e832112c113be34984ef0d212dae27b8b6a807b167418e86a726461fac26b8ee900792e262ec92dc970f39545c2c319268910662ec845d016e10643134b6b9d5639143484b358a621b1c34642018fd61a9a0f0c5c9060900ee5c9800700762dac5f38ba7166a2e645fb808f06ae07841004b8397de247a5c0d1f721ce1e325bec1551e390a0e63d8df11bee107c259427984f20a0c2e24b799f161a4a5bbc407167109967c3826504d2318a5b8cfeb0d250e9e1d38b6f96de06840d18c4e96df314c0d28cbe874f31c4673819f1a250e2e1ab83a7071500160778004911b091c4464b29829a2ca25b4c67d2555282e2e48a0a8bf317d42fc4b6786424412143c09f050d274e0a089d296c311b498648d3846a234a5afc5f324191b4e01b86d288ef1a1423b476d9a5a1db462a44b9863e12e25aecb57081a2d8a385cc2f19b2365c684870b18c91f160e6849f03a512ce6218cb918f633ec25987c496b7094469741ab81de06aa5acc5270a560fa48e14287850e39c25aac16916a705d42934b4f81da03bc6d441c383863a3a5a3c4fb09ea292a5a2cf6119352d061f19038967f05040a38ce0967b0f7c9154b398c92216259bc30d019d2cce46484f512292cc627a8a00965f28cc27b8a2c9007200c68b428185023ae24fec9fd1a5d262e6838cd10342353a43ec87d1a01037e06f898f09ee262a43ecc55033e330a00cc87d00321112465c4f711952cb666681a518b9002e0a1800a8173025c05c4b1b87ca029a47ec3471a55211e42388fd16352cae0aa91bc965306dc78e4087810e354a593cd5116ee246c5a54b2388d640bc7db932a9643210c5904677877e0e821bcc3c506f119d633a862d0ced0bce12082f296434c340194b1fa35a46ac0bd484b9096110a58dc03310860d7a016c4f709f62ac2014c02900592a265448c810286322a585c049008e3302572c02b24e115166758cf90a8a334a016c02d02f52496237846b25f103ce6528f6119c9037e27a84fb134d025693a8665124a03cc04a80df21a524961679168873f111422083e7073d1d7e3af892518a2069465e440188021b8c86f4adf822604aa115c05104560222045c0f5029a022a56acc691a1a067c66f4ad399763d8467e4ac98056448a562c5fd257e288a54ec03722c92a4e2da864a9513051c0a08cc4876f0edc6bf40f7809a03da1dbc3b7274d009624488b9004a0222537ca6f1bf60eb46f54a6f876e0ea46fa42b5846208dc15a4a639a0e293e630819f19a128ee1188237057527a64f482b8941b3a741fd4a0b9ef6194485e4a0981a2041a503c143190528162fd929693fb34fc1a48d3493eb013404f81e5108527a611982bc92af01444ab49df84ae0c124e9c10b025d2746134871681bf4ac406f492d84d224b202dc25900b5270612c8f58923b023448e49578066078c15e49478292050466540b3809602ca4a0c66505a524f62ec8ef6926f475c268493380763f82498c6830d0a) (ReplayFast.packedGroup 6 0xae1b38aad005626245548f730fd63ba49aa8aab1042276a015c367155a00ac9aa8aaa805710e455486551d16297c01e8aa70672042401584f3170a2a6a21cc689242214121b3c36708f238c421c850488f311e47188aaa88f30d9c52f898913b60904185831b155220843ec85811caa38844194367a56a0c4495e898906ce28ac7188aab08f22aa23cbc31f0f2d10e63e38439155122ce27b86ca88f3193423c483388d62a9a282ca2b15562aa43268a5f063211e63cb89da88731ae421c92b514bd10e6555864d0be20b3c54d86650d064b5c55383d9158e118422a436786360c7c52f92611455038e807843901c504269528a5f02d613b454d88330a324d545568aab0bd2204c4ed402b859e2ab428b88b302d6432c01584ed08f20d9c2828a2b155617ac193810913b5231e3f287490fc21c9c12e88c706952b1e27b830b1f5a135a0ffc46b08a9030e13381ff01861e32562c5d10d1d22d632e8e9f08c63c121d7c3b507520ebc6d58da51b4622d42a04a93828a4232511c64d1fad281e191832112950a4e6208292888b17cc2224221844235c247ac38511e9250e13c86269263173c2e48aae925317442e789dc917f49640c3905e8873028425e428d9f4a0a341444007800e10e2301c0070c05227e00389308efb001c3be4859800e4aca215c0070855128600384a0909b001c5e9460b800e182a2a5c0070a95209e0038bbc8c0f001c3034279800e09e23eec00723711dbe0038ac48e97001c5494289800e0a22357c0070d5d172e00385ca882f001c20b4713800e209a37ac007113d037600380dc8d93001c87e46b7800e1bd2142c00705091a5e0038e488d17001c9c2464b800e288a324c0070d9119160038ee68c83001c91244ad800e12b22e2c007243502660038098885b001c21645bd800e47ea2d9c007236112ae00384aa8b57001c8a44599800e44ba2c0c0072231150600390ea8a7b001c84a453b800e386a288c0071cf9129e00384a68a0f001c73a44bd800e171222ac0070c9510fe0f98ac6803b0c2c00e4409800e44ea203c5b10b7218821b8c37103ed00ae015803107da166216ec65705ba1604338401d803a22fa1d0c6550ce10b3600382cc873b2fbc220403f861600fa15bce1107410a469398bdc84fb0b6c503423581ce1c4a10bc30b25e100f6185803c8233190c08c42038bea0a42088c4550fb904262e8850680bb0eac345403b891a4e02003c27d0a16001c01d86490c821024039857d26fa01743a0851f0d750176003820300a601442d985ab00ba188a01dc50b0075017629d8541247e2e0a01dc007171e00ec32091b71e7900ee1018053009e1904324853b0a7a4df49c0894311ee23c4479857b180d001e003803b16760af201dc0070a7615040884007831a017401d805d272a0aec02e80070212061c5e583150c8216cc35b86bb171d042602e853b0a8248fc0c782bc80bb017411a8b3b057a01761ce8109031e2dcc0c385ab0b6608d4312853b1ce62eb420482b700ba085a15bc6410c8a0ada1cec10905750ade1ce8b76842f2d945938b4a8213001c08486970c821aec97682c1030e063c2d585b3046a001c31286410c92191459c8407097a10241e48fd482133024003c859000e04240c6818b0c3e4e5430e85108213216421f8007800e06340c5885903022e748629395056d001e42c800700774e5415e400790b24ebc0c3818f10b24e5400386410b6616f45cd8bcb042e102463582d9093e140414b8b8d215e098c14c81c9230a1494084841b00761d2c3b78b2501de21323a5c0070e961bc40908b51232e2d3210bcb9b272a4f3c30d916f042d216620486410c9219145cc818103162e7449491c110b12e665cc9397179e2e645d782bc979f2e64204853b0a7a0f348d39396973308d40c3818f081219042d986490c8a16ac312892910b214245cc4235881214ec29e83cd2696469c11a82ba979708dc32086490c8a0b04850885896772ebc15c4217800e2fe459d821700092cce59984f709f622da5cec6410c8a06ec0db8b389707001c1b0853b0a7a2f945c14511800e14ec5e58c0d167614445ce4b27800e0d840868b2696e72dcc0768b24975f001c1b085ab0a8208cc9194217973a085c5d74b9b8c8219140288bcf058a2ce2494c5b30b5624a2117c22f05ad0b4616a8b9b05a132062f8844698f311ac80e8c3e98cb199416a4c63974e4cda21cc4390be610cc142862697d7225c4a049319262318a5cdc669251e0aea494c49f1735121642184848c1b2fac49446038c06183404c4c638a4e3b142954b9b973646d2215c5f30b8a10ac3134c5d8cda381a62acdcb1b9214b46e244478c52111c313477d8efa39da5edcbdb1bb1314e31386290bde164a628c5f10be614a259fc66b05ad02ce10e80b2940f2cfc50341c7838e0bf2132c2651b3a35fc1368c68989702348d14c3b9ae6366c12b8c3a988316c47b14bed8be648b431342138ade084a250c4a11ed1251e4a38bed028a320261fc46b09091e9e54b831914b11c861908720892b11841c2865f0eee1e9c24a4c35848219fc93f47199e4e1c643e5859b269130ce7468f26826b15e41bd92b9019d047609a811c90ab215476943a38cee0e8a224c04d00a61122618cec90c4130be29c85e70f350e8e79283a2985b0a7c11f825c984317941c287670f52))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21e4196820284a7013401d805300a2010c02780eb083e10746778d870f5e050c1358b4883e319343d4867b017a013401d805300a201c4039855f0b2607ec0f882671bd61074608805300a2008c03881e103ee0c1494182530ea9099e20f85611b1107c60f890a483f715ec81d81f1883e37ea0a5c0bd024e04bc0f8893e825f0c5c76d87f30e921fb43cf85e9025e07ec18b807100e6157c2c9814a825f0c5c32a812f0c9a1f9c2bc814b8c520a6c1a8412f80a601444938bb91fa215e42ba8934824f0c5c76d87ed0f3e1fbc3d480bd024e04bc029804d00761c7449f9125126a175418b82c30296013c33a85a5097e0ffc47d412f817a449449a85d500a2013c16d8b3f04f24db447d4127817a449418b8edb0fd63ba40978127125d04be2f480bd009a00ec097826710fe02fc411832f114a204c42b426790ae0cb447588a483e30b6c42b88eb26be2292097c5d5062e3b6c3f6879f0fde1ea405e804d007601b4038864d03e204bc1318279055a15e401782670f9d07c62f487e7029715e413c412f817a3f0c18b865b0baa44942a1804d0076013c13c85790b4a42942ce87cf083e052c67981f11aee478c6f1812f0e9a0daa097c6f90e362dfc09741f183e21c4429f427980da014c02880710c522ec45fa827905591c766dc841f1b6d075e18b88e111ca41f43f58ee903ad1b96809890283fb3c34352865d11e502f60fe8689017a1aea28fc2171e1a22cc44c40bd817a1aac35686830dca115224bc82310123eac40c438388d20dfa101cb3710a507f605e81fd096e1aec1c1806f00da013402780730d5a4a940ee882b0406146c26888fb0986316a101c82b00a6014402688e504063e0418f8882870722a435d937f0d5a24d41c18915092e147c29088fb11ca130c2318423089a17941c292051192385488a8926892f01bc036804d009e01c403981dd10562c7c3af438380de01b4029804d0a3216840ee882b0e46239214cc051009a17d414c41fd896e24fa0fdc909125d075e4108840824f19348038852817b274c9aa804d00a61104027871d11ca075c40887410f8202f4447817511aa13dc45f8d64817b013c0268053088220443e08021003e0b9c0bd875111a20134029844126fe23743fa8051009e49d44348d5d199e34946ab8c5f03fa07ec1d4838301d602f409341d7809a014c220871d26aa23944e9849711a2495444789db00a6013c27b81d702b631fc3c587891dc23c6c3f1878f1456497c0c08def0a6128ae18b905c93b7236446a471d93a63a5438e41d7867a075a4e9d3550d7512de285831580460c5425b90c890fb0a7c43e49898a523aec293490980a601442f790b491df0134027875f14c646dc3e048eb8bd2204a467c175266122be1ec86330c7a2b1a455ca1d143e3eac50c48a3957e2bcc7dc8b0490ab07ac15d472b9f7219f41ea823f0e5510962618fb909ea1e1477087770f1e109486047b18f622ee23dec57b1fa21ec616d8e3e8efb0fa48e2450d8a1a393237bc30b05df057417787d920ce13dc72f46ef86460c6c53446cf81ea040422c85f300fe020422383990665183604c8040833306540cc85dd81f607722b5c46b0b0112ee05a8b1a895712ac25d4499833a1d0221dc6f7023d00ee0278c4f00760d0c6244349869200ba01dc04f189e014c639848f007631da1d7c1bd0e810d0e53889d2818b086c3de408d876a052c367402f993634bc0178343011a2b5466f8d0d034236743eb8d93115e1bb437c89d3091a34bc0178cdf068602346868daf15aa03d406291c103ba36ac04290c311223692046cdaf119e36b40468d2f005e337c062817f02fa326c61b8141075e31a44198da9076f0e2415c43af9a5e03144678dad23823ef46d5852d1b5102360468d2e868734bc0178b4519bd051e2b5843b0e5d0316697802f19be06745a2408d805e337c0858c9a805f326c01b814d177e022c02a8c69018a06d49dd910701ca03ec1608da9186e364c0a3802f1a1a06046d682c923f2183436e83af0da100be0a6808b018a06d49dd8081220e36a40178c9b177e47f41608d93028e31a407d8c37011a039401b810d1b5e460424c90df04c60d0c36e91f91146473c4558dad07e2368c0c685dd22da234c3778db10efa0eda1a1cc9b0686031224ccc9b018a1b9c1a1c6f1093100be20d89091b5e4804257802e818b022c63480c5036e36ba062c0bb1b3a326c0a681dd220e039407d8da9186e02340628d0d021a068c1a18d95031a36b41fb87b121ae36bc2698909095e0ec21a1c1a305d20d0c0b08d930e0e0b1437491a31afd031604680bb1b3a053408b818102fe36b46ca91f906861b646c986e3058a35fc13680c51b5e480448445a9879616a224cd245093120ce87991f88f632d3c04783f721aa02b206ec43301b902be08580af22c51ce611d883a8e53115c5f846958a5a38021b3c373082103f618e80fd15524d5432e8abf0d4a1fac71a8ee911de278207ec6b7156200f41b38abe818303f489540838dc61c6c04180c08d030ba444d462f8c0217ec73d42df85be0d322d1c5d1158a1ca412e45058be2454a26ac4610b010bbe72a815d06360bbc4754479861609142d1862f0c66029439c417782ee2152179c5e50a720f6433f85d104820bcc61a87b10fb2135434a443982762d7420b43678d02105a084c4f308e5) (ReplayFast.packedGroup 6 0x14c02685a108a61754101937f0c3a00bc7d085fd0d063bbc32182530a9609bc12a883d10922114212885684df06346b44253a3c6121a101d30308fe16020fdc8fb098624fa08ac90b118224d44798fab125d010e029804d022a16847d080430002112c229838f119223ec48a8b33025f3c7c7dc41158086013401d869911ca3b4441580bf0f8e220a021d37f009a00ec000844b00da014c028804f00e6010c7d087510cc611a422f837f0f7612fc08a8d8d19f637c429787930f221e7c7548ee9202604bc0fd88dd11c2158c2b0859c83f710847a584db0c6218d40cf881f10461584337412f80de01b403880731216243c48185630c9a120a08ac689009a00ec037806d009e01c403984f70e66235405f88711d6e442458f8a62808704549bf800100de01cc47984d1025e175c468804309ee440c476404387e2013401d805300a2010c02780711b1a33ec6f882ab1bfe0e041be861d0d8205140178de701d20864499412f822a0004036807308be00ac16784fb04a50456000806f091a04bc8d78114828714bc3c88ea9072e31fc0cf8808825f1234000806f235e13dc000806f00a6013c0978cef19ea4de4668814326fe0004037806d00e6117c10190cf220d04be27b868926fe04bc2478e0103f6440c101c90b070a23520fdc5150bae2cca097c053009e37b42618df3025e3f6a0a1c521220d04be24c88230a32243a08ac053009e2f22062c12f12320e3c4a484f7018a301408a841712010456000812f12320e3c4a480c509ee014c6f8804f19f6112c246848f1c0a0e5c29185d7119903161c78949025e000428488cd022a24ac32880c4822b0e3c4a4812f123204543268944822b142446685cf065213dc000844b1f6204540a187e1127615e43b0894507f6195c8328a22828700042258509260623341b08a0d1f61045602980510b1215d2062c949123213dc49590130fb23b843ef879f0fc21d8429b87f9009a00ec225806d00a60144027807100e60fc41ea83fb07fa3ee422f836501ce240475d89451276164c32b857b0ce22e8408a8d9102860312097c203000204bc22988cd03f6145c27d850104a7000403791071acd07ee7e2812f800201b4039845f0a060f8c8538fb5024f1adc29540bd8cca0cc479e4001817a0004093812f04a6014c02681fb11d20c84434869d09e2191418e888e825f02f4000812f04a719947af412f84a619e40938001017a014c028804d025e23a42eb9337119a0f3c1f4869d0b9e246444389450c9a4c8401d8bd51b0a09bc3f0412f800202f46558001017a375c0298dd30752013401d80eb00a236140278ce704a6049c02180370282480c6ef86ed0de61b8c3ae80b31cfe46742288de10432344c27d83f10b9e00bc6ee8bbb0c0a13840974253824e000405e838f11ca013402981fba66e1a743f485f30c4e01b403882ac83af0c744544127800207ec278869d0c8a02f4026803b00a6052c13c81a503ae049c41588a91da20c7412941fb80a602f4000804d0076052c0fd826d03ae049c4414279809a00ec029804f04f1075e00080bd00a60134027803b0296075c0d28279a46233ba0ebc1d703f6013401d8053029609b413c88010f8e099a13cced103f6013401d8053029609b4816841b04f10a4e443831d10c509e6291826b110e0c74952886284d705ac34e91c483af07ec026803b00a6052c136921703ae099e037806d00e201cc41788010d3a13c4322831d1009075e90b81fb009a00ec029814b04da40b428981d70bea1a7427882990c8a199c11e8267123222b442f893b09ee0c2c2e8935b212d099e133831d1131099e7a185d1007a20e20ebc88710e200f490888628297375c20f8dd2807308fc6174001817a00040a58039071e239201cc0390296094c05e8ed103ad094e05e8203871e25220ebc06f00da07740eb41fb809a00ec02980511b0e107c6c4414b807200040a588e9128a02f4026803b062e01bc036805100e201cc0fd882f017e221c2fa829310be0a6c410830f1dad07ee02980bd009a00e4000814b11d240b40de8fe483af01340298fe4829702f4038807326fe3204038806d0f8e0ab2000c039017a01bc029804d009e01cc5ca85f30bae4cdc19983cf07d2052c0eb937f0a361cec2688fdb00de01cc268841b009a00ec029804f005623dc47688f30c9a42446b18d5f0f9633446ad80eb05ba00020ebc5d700de01b4026804f00e201cc4a288cd123219347d584f90e764c8448087d90a3a3b844178a4f09b5052e02680530be60ccc5ca838f00de014c02780731292146c39d84d11fb623ea01cc0bd009a0c5c0298039172a17cc2eb933706660f3c1f4838f029624fc83e86550fd63aa448a831700de01340278b330e761ecc80b88fb02b61474531882a82970c5c2eb804d00a64cdc1f485f3025e0134029933707d2175c18b907d0c9a0e742bc86550fda1e7c338814b0fd63ba4410883c82970b6c3f58ee91d32388c185935f113104be48788c51d323c343528653114d00e605e838f0071049e05e838e807302f4026803b062e01c403981d71db61fbc3f587a9024e04bc0a58039124e24242c981fb126907c6484893480733ba43d080bd062e01c403981f1007224242c940399dd217a433d804d0076014c0288a6f0aea00e448f85371ef617241d982531bd6362421087af04d6)) (q (ReplayFast.packedGroup 6 0x287c51284c326aa289c45584f702ee15e47968a211fd6389a1c1c72d1ee50e063f58ee9200e26f200bc01726aa289a00bc469002e1604514437f88e2160200bca25002e287c27b864d06fe28844de85d120863d0c3ec8a1b1c3a4b8c896437f944a195424685c91c4e3d0c3ef87d90f3e3874786928b06fb15e43d84017944a1a1400b87eb1dd240f450c8fb70a0e440a00bca2526a6286c00b912c86cb14244274333868212e46a7432f829a3c7218ac925220d0c4e1148be885f343141c48f34848747643ee409381260914121936085eb053488342f182d617fa155c30d0482168a154c13b20ed0a6679390a31e190a4e319862d06124482147c5b90b6203e429d417789ee193438c4001800205da13cc00111bd09be000884a84d70004242426780022f7a12ac0010b21065e000819684a7000417a423d80020aa210bc00124ad081e0008b208407000442341fd8002219a034c00100d1035600080d4801f000400741fb800213720f8c0011119075e000888882870004440412f8002081a08ac0010c9103160008476817b000443b408980020fba039c001232101c600084b080df0004826406d800221b2035c0011df9014e000886480a30004430404f80021ee2026c001108500ce000803280870004044403b80021f3428286ad0d56166443690508047131429840218be212f200fce0126f237ca000c4b700460004010801f0d3e1aec01d80430cd601cc1c140438002007c34f86bb127e010c03791af00da23ea011c0010042007c34f86bb004600ee037804d009e06748838a62804700ec011801f00de014401e84f7180222945dd888b0b92443444e4051803e1a7c35d805300e6014402782d705b6010c01d802300e201aa039c06f009e01cc268848d16ba16aa038c01f017a208c48792f500e223da05ec30b24920d32035c06b0179014e021803b003e1a7c35d80230c8619ac334805300e201bc00091af003e00f403688a480e301bc00091af00da440c487406d9f3e130c1d78d6280a7007c47b8895102a23cc01e864d11da3b0453c802a808700ec00f804d0d3e1aec010804f074e00fe6738f61195500ee00f869f0d76008c010804d009e0c5c5b781d71e7a19ac190831d0526031440288a5112a4d1c1358898804700847e785c3238a00847e7824900e201b45fd904f0622014c0268023244e0ebc01d82ff008500ee010904f062e3f3c124801f007620d4438830f0ba213dc5c986928077007c01d8b67109100ee00f8e590fd63a6477484f70f46175c41e4023803e0004188869f00de0bfc8838529173d008600f869f000201bc011802109e600ec18a803f08a603140ba81690622441c2948d692192186479640c5915201ac27b80bda206226201fcb3302ea22a427d888a80770084279800100761a6c309930e8077007c0ad803b003e056c10b403b863a216c8118f1b0fe63af40f84021817a05a40b5803b02b6007c9aa80211132085c48a4021804222a428f8909019d008618e803f0d1a2ecc3c488fb0a3a008205ec0bd0076056c00f869f00de01b4028807100e6031458f88191312207c78687eb0d963aa441584db06260f5491e8808818b056c00f8175100a0c740628f1b0fe641f441140c5a0461ff205ec06f00da06740ee819d0076007c34f8053009a013c05e84e102ea2cb418b83411c26007c000844b213217a42f1853311ba1e3c2878e1d03f902f601d80bd033a007c34f80010a5201444c4844b2132178c29985d712161c2446040bd8646007a01dc03b1ad2359400f869f0a161aea01dc49900de01b401d8181017a376c0d781dc817b00ec0bf801f017a05ac0b483170d3e014c0288321063a0a4c44c828f1d8e223c2748894817b0c8418e880124c2201201dc01f0d3e00ec05e83170642099a05ec03b017a20646b2800100da01cc28184e50892117a05ec03b02b601bc036807100e6134c58f80bd030e0be46ed40bd803e1c7c31a9041267e20aa01dc15b003e014c027925f02d605a418b803b00d6226425a8bb3112900ee92f816b02b63594285801f00760c5c48a830b067221c4178862d0c6e3fb2010ce81004100ee01f83170e3e0ce439e8882804300fc472401f803e00ec25b86ba803f02f401d86b9000204bc000844b2206031408a806f00da008400f81dd02f623bc4158823102e1ff440a87330ba2130c5bc412f8d0601bc20b91ae822b01440278665067a0b62062c6630705010e026804f1056220c43e885a807700040368073018a010c858812f059e00042298053009a16847d0804309e6112c1c7807326fe01c42c9823d00de134402980510076242c48784c31a9500ee039937f00e2164c11e804d0076014c028804f022a050c5d081fb0986125c4628203124508f69bf804d0076014c028804f11f623cc40a88f111da00ac5d08203833e169a0a1c06f00da01c403981430a5e1e447548ee904063ee437289148407232480988ba828723ec4768397005504be0008fa100de46bc0218053009a168400084530baa0e3c9bf82cf1f42106c27986830076112c101861d0af200bc129842b022a08f409788fb11da00ac47b83970b9e4244601864d098e40f426487cb0fc219c43b08c2f044610041fe412f8cbe04bc48a890f116e173c2618a22825f013401d804f025e232446284c3028633d2129c0010086) (ReplayFast.packedGroup 6 0x17cc29d400582920012061c2190185084e1858e6081670bdc05941298c9e04a20e2c6410c1906b60aa903083570c8c4b041478b820a3a096c68707f903be341876e81d7190c24a40b385f6099a057c5d9081d01ce1ba8255260501a666a825b184501866da8dd90cda378202fcdbb18ba37fa02ec43505120a3c216404f8ab6151418240099a7e02cc6e4821f19c601746e6848f1b86002463681bb23ce01a2004c0b31b92087c671805d091e370c6e6848d0012018402f8ca1028203ac0748dc51b2a0ef48fa804f0c3a157c1b18dcf25de161a02ec009043e338c02e807318da039c0cf836d187101ce02e819d01663734034818b21a610cc62a406980122f3461c80ef01da37143058d9480bb087c1d68ce28013087c6718ca10216050408f80b31b92087c671805d091e370c24680691b8a37341da8ca1028200dc0238bcd0de639fc0048db3015e086c11182271ae2360c6ca8dcf03c615bc1098147085610dc13b84bc8013087c6718047194200dc0a080b31b9201a46e283b50de639fc10a86ed0df201742478dc3091a373462a8d3f001200bc1128dcf00e645aa02ec0b31b9201a462a8d3f00ba31b410f8ce31942042c0d686ed0df201d40cf836880d334fc09680691b860ef40598dc9043e338c650810b0282040c22f83f1035612342608ff5073637041aa90da835701a46e183bd025a040c22f83f100ba31b410f8ce31942042c0a0840d023e067c3798d0f0dbe47dc10e4069825a02cc6e4821f19c632840858141008e0eac8cd8d3f020601a46e080b31b92087c671848f0756328408581410996438421d83f10b0a4c546e7412d843e02cc6e48ce3025a370c247841b194206ac69f810302160504023919b00d237048768386835702cc6e483ab1b8604b62178dcc80bb01746e64069878601a202ec0b31b92328410f8ce3179a01741d283b509823714212840c80bb02cc0d58dc300ba371469f8c550376060407a8d0f031630e40e2812d1942087c671807900d3085403481530085071607a8a8080bb02cc6e4821f19c62f342198d3f0376434c06e8c3907860f2c02e41ab9a7e10f45e680f523ce06ec0e292f71f1230e48498d0f013e06ac1de80dc835702cc10f8ce31942042c0a08047179a371462a812d0c5e12f4205857f0a9a154c110919a825b087c6718ca1028237041fa81aa80e7054c10f8ce31942042c0a0827907823714448807318da30e40cf8833025908760be8c38835b087c9928ce2816737340598dc5043e338c650810b028208741538d3f035a05f46368c3910660daa153cd3f1a1e08740598dc502aa0a9c10f8ce31942042c0a08047033a067c0d08c6d1b7e45a4490873b0fae30e421e802f1b6603bc6e18223278108761318357043a34fa153cca1043e3d84671421d843a087c6718ca1021605048ea8c6d077606740d88d0f054e45d21ddcca1043e338c5be91bf005e03ec151891d18710d5e10e80b31b8a087c6718ca102160504023919b074a0ea46e1849b0afa34fa10ecd3f0166371407280eb237e06ec636400983160022059c3c90776343c10e80b31a7d08760ce83568167087c6718ca10216050408f86ed0dc611240c58c390a1246a420d80b3043911261dd8195089244221abc21f19c62f340cf83571b9911260aa83c9043e338c650819d126d0eee6e68d3f02062caa1d6c40d194108861108dce8717067c5c0436d82fa343a10fc21f1b990dae0c08dca843f0ae469f81b7179a172a034cdb3043e01a46b8435781ba31b202ec0471b9e3704247814506ae365402e8d3e86af0eb401a80ed044a1b3435f877f0e9e1d5c1b5857b071501762478ca100ba4314063c19d0819017625f92ef00b902ce2198dcc80d336cc10d82271b061d646e740099b8a30e40a981010ea600246e7873900d20d5c6e140099b8a30e40048d71018e3282004cc391b8a013c00487531b8a30e40278dc301660f141abcdc107ea47c2096c3691b9502ce6e18ca11b92371461c80ef006a05240598d83057e36fc09683f71b960d5c1b4c1811a1d0d5e37491eb0c8e31b210ed1bb18d904b636f8dc501de4734687818118a900263a980ef19420e941df83bb1b9237040a483f506da04b42a1800922ee39cc10e8d82818f1d4c077804f074a0d5c6e481492306031c6718049058a360a1abc3a5077e0f146e18dc106ae0fd41b4442b8a9e4c4a031c149006e0ed403141ab835643c21b8c4a50b5500c60188370884b067406e44218af247fa1c1c383104110761ec8463158d1006198806d05f90ffe8158e8320d50d7647381df1c260aa41ca835d20890f9681487b287c3114c2f985d918623dfa196c6f507c2092483f85f5065a0f940b692ff00650f761ed83dd0d79005600a916287fb11bc22a40538a7a19ac230929500a50fee1ef8712875f1f1c35c83af07660ff41fd8a7b207a1f8c36384fb1c9a4ddc53543fd87f629dc27d83fb14f640f43ec8ee109aa3d3a1fdc56b07f63eac85488ca87f713ec54184c31fd640f21f7c64d26c50f8e2309332875f15ac5428a9509ea0ebc403901114f90ebe2b58a85152a0ebc53e83b38d06105a1d7c3f1175229d41cbc4f5120d0e0681e87e30d8e13ec8014179872e28a400b8685144a11ac0bc8a270c9a239c06783811e1905e60bc8016872f15ac00b438f89ee13ba00bc017143a))) (q (q (ReplayFast.packedGroup 6 0x430409b81348453274c1144277857649348ff42299406108414d829f149a17d4583855f0c4608a42ea8afd0af609da2afc4e514062c1c41087df0f3e1934210829f149a15e413b8afd1c8e2c0c32b866f0ce212fc16d81c323c60aea13bc4e50d662a1c1858a03160e20843ef879f0fc21e8432685d1141615241b081eb03860aec25f82768843157c5818b070d662a1c272864d1042195c15587df03d61e7c35a82db1fa219c42108afc8d6b139432686b30d6a2a1a2afc6b3150e13945838821005e1f943a4855f0c9a1ad642a82aa8abf157c27286b3150e0c2c16d82e506960c6452682290b1608f2359ca032512293411f829f09ca0c3c2e8831105fe26a418f88c710422c1a353c9d30c411a76678883719d51a6e68c8cfd033e31f234cc9d300111a2627b89ea8cf7092480743cd879a055c021467586162ed2304c6090c2a2132336c2b30335182e305857281ff4d5407f4667a6aa228a331d3551e75194e9aa8b308c934d545a34027a6aa009a323d355165d0d5e9aa835681bf4d5406f4645a6aa46da318d35510e918be9aa88168c2f4d549df460da6aa49a2305d355213918169aa88288c034d5441245ffa6aa244a2fdd355162517be9aa8a4a8baf4d5452945c3a6aa26822dcd355148516c69aa8a748b4f4d5456645a5a6aa26622d1d35512e116869aa8b108b2f4d545094593a6aa2afa2c8d35515b5161e9aa8af28b0b4d544db4577a6aa2a522b9d35514f9158e9aa8b048ac34d544d3455ba6aa2a122a9d35515c515469aa8b008a9f4d544dd454da6aa260a2a1d355136514fe9aa8b148a7b4d5452b453ba6aa2c62290d35515b1147e9aa8a3c8a334d5452d4517a6aa2bba289d35515ed143e9aa8a988a174d5458b4507a6aa2b72278d355158513be9aa8a1689d34d5456844e5a6aa2c2226ed3551545136e9aa8a3289974d544c744c5a6aa2aca260d35514cd12ee9aa8aba89734d544f144b7a6aa271225ad355140112c69aa89f889574d544f744a5a6aa2572250d35513ad12669aa8a0e892f4d5457d4495a6aa26b2242d35514a1120e9aa8ad688ef4d5455c4471a6aa2ba222fd355151511469aa8b0c889303b47a0443f99460fe460b443ba6aa4bec5cf443788ae111221ad35524d910be2808c79032910b69aa90ac885711ac15e88b903e62c8a212c6090c2a1902205c04d09110cb6745832c880f082c16b44019c0a1a546fc43e18bb217cc7bf811107c10ff618c834a82cb17340948c350f9101ee1208309063a01ec353863d02c90f9e18482411e210f2e26186590ef21f4461984908777118c381428d8cba0d6a0b2ce371e45047e08688a1023d04760b2811c8073174c01c405d80ba0a321dcc5790c7503f607e8ac086d314ac6ae40c587d2180406241ab83560da21dbc18301890ed62838c3e873b3074103437182d6471217dd0ab03250ad618b903302f108be27a8f1f1f6508a693e8a4c841b469c117859283c738146fc83f31bd1005e18e8321002d071e2fa894282cf059c06984ba82330d744738e13042212ac08c41c58cbe23d20e1c4870652122a0cbc3cb0206010a0c2c30b0c9a19fc2cb8737231905b61d7817882b30ed491a40ff9d2a1aea070c08f02c5030635b824281671e047dc40b183c608a440d930903ed025e30081c480b70c8c3534047808e030404b807d010a016c6208371075a056204bc04701821f3402d8629117a025c05985ef041a189c0cb85d9057a234c05840b3808e030402d86290b260f1c05880b2812f0304023805b18820c0c17e8629174e175412a86271efa19140e18107012e0af40f98551009a28143a540c180b62e5c0238c4105fa18a434382b9117a055c021910b0b6502ce7f3819680b71f3415e805b06060924060819080b70af4023805b05fa3f2c933840717c6154405e91db032e02c6194848680b70af415c80470d0e0bec05882c100b602cc6b484a7038e40c4270915118a21714221839d01c20f9c8c58a0481c31a1c2538e9a81670ae40ab82bd008e05c4059819b018249941b1823c81671a1c23d821c80b70bec6b481c716a5011e34583bb02da48441db80470c2e0ad444f8d68808f0edc0b683bb0d1602cc070938b05fa0c0c4fe82c1128e065c004802f030a35ac6b18c9319a230ac11283b9008e03b402d40e182da0edc90883cb0c1e03844fe8009005e0d146498c611a9e0b0466892030de61b7c1e18c2b01fe0eb21e1c0e913810ede90883b681f3398c15c40e18d0e10a407c864501c105b61dd816c806300c401943bb8cca0eea1dec1f300650eee343840108a90ad608282b517f500c6018923286e30bf416082b882db4cfc35d40b387920ae40ab82bd0466010c343910b09a211541b884a10776170c127824d06be02cc019816d1d9d0d7e018835e87770ae416182fc875b0b8c17280428737114c59e43878f0e45521b6c5090bb20ddc7968ff1087e186498b804c86d717ec785436989724ab44c243638bb20f141e68bf686af4d049d28ac280431a0c010414b829631c21aac12508c2124a145c28b0eb502b680f80ad04c10bde2bc864f1e4d0a9e3268177228215e479681e0851f19742318ffd0fb21a4c2ca859b1fc50a262938e0484ef0b6c33a42678ed21b5a113c577208a15ca110c08100fe040c0808c52843f1ad429086b2843b16cc15c40e181c2) (ReplayFast.packedGroup 6 0xb341318a891a6a2c2c693812304361bb438d93dd040a00340f7844927b107de280805a83cb190c02d81750cd6140488b41778a0213aa071c285022a016c2b5802701c605d40bb869902e605bc0ba850102fe11ac38a868513a6359c6a783330cd616cc15d84fb0bea0e7404381f703ca12b44f2428580b608be23582218d0a1152071c5012662038c5ac41ad8b9e13ec5b840e39c7643e44f88b8b13c9016e0718115004e06b427b82ef061a1fac02d89d904420c5c18f9087138d0886013812d0e920d3416d935e835b04540718027045208843f58ee91ef60c141178f2d0af20ddc28483230fe61d241a7829b0fda1e7c727852913a627fc20c82551ad2193479381ad0ce108be49486530d250886191907d13fd06563f287f31c6505de191831b13b1038e1d9811501c6009c27b82ef061a1e44298803b17cd04b63c587e5071d04564ad864d032a253c0968953022a257c0718683004e17c42ec82a709ee05dc4a886910af20f7c22987df17121ddc1428bff218106560968953022a257c0718169804e232a096c1150766257a08ac1950512253c08a816912aa3abc27c8951044208bc4ac865b0d524e3c4a64115825a04544a84289822a2544727812c845f4b8c0ca42218bc64b8c4ac412d832a078409685eb0bc6252c76f8958825b009c09641158d3e009c08a8b6b12a906560b4895512a6009c27b828e82d31a7c08a412da412256a08ac115129e257c0138bfd12b23c343f58ee91ef63fcc182411592b60e0435b895281c715ac029c02700a60b3c19e89e70be23b4496289ff13e619341f789dd00ee1f7c1b68c1080ef130c32c86650eee1e7c33982db0b020d5416a40538d0617c401d89cf00a649d44df89ff00ee19344aa897f09e6194c20b85d9109e279c07180bf18be40dc96640538d0627fc03b89550076273c18d85810be2193402985d912fe13cc20b81990a4a49cc229893d031211f45aa86ad178501de261841713e5014e4ff864d004e27743298b8b12fe279c261851b13e5009e11083e306160c3c1838077022a27744f089e5004e193432a91471c56014c0154115861e0f8c1108653061601dc1838115209e4a94843815b025a1acc5038168825b3a6479f87890fc63ebc3268a151cb2270a08ac65313a60454345812c82d3173c3598bbb13fd04b61448e0502d206f40ca41158d0e0ca410e407787ca13ec18586650b320f8c187807713fe40f43f186c7200611a44f9407789f60c2c2cc84610d0e0c3c1838f4f045e1e2422687e3207a01dc4f68305025a01b42ea82bd03e604521f2c30b0cca08841f18687061e27744f0864d0b5600ac26183e484430c2c01d830b060e274c023d35f0bb2011c0a982ff03ba443411043e386160c1c2af43b58a0211ac45c910325761adc26840c18d0a4aec060430b87c60c2c1878307085e13cc27b89cf0d0a11ac27d81ff0bb23edc8538ff1076a0af486481e5113d10be1f1830b061e276421786750a1a27349a390a88a1b0f8c185830f13b211a4286862f0d9612fc4ea864d0caa4002365c4692136272474c8eaf1e1a272c89b80ce8a1b0c8c83a8c010d8e07fc2ef8530885f0c2c18783e313b21adc88184bf060e273432e84730c5e05ac21743e3861e0c2c1f1894d0d9627240b684fb0a1a272c27d868320ae19d484887910a62105c5f346cb87c617c418385d90a1215ac0ccc6830cca4aec325819887c742a42f892c50d960c2c1f181ff219e0c3c33a813513991b2e18582cf16850f8e18586cb07c642a446c86cd059e29b2366d03d0fc21d8427d85cf07de484c53b83611f090f8e365830b0be20c3c4ea864d26421f6477087e10ec213e41ea830b0b9e1ecc96282cf14d6484c1f18f4a8d9717c418584bf0d960f5427c90a90c9a4c843ec8ee1059e3c0c3d992c514d51b2e46c85f115064b1416788d914da0fbc53b46bf8aaa11fc22a46bda21616044e946a383120ae214cc64f0af60a6231cc30b0bd61a8c35487d90c5a1a422c3c68325da25042e582d8849318e42c389f70d7a2bd41248a7b11ae290440985e31c8e2bb231cc58713ee1af457a824914f6204c31c858715ce3dec3ec8e55049229ec35e8af513ee235c52085e90bc62b2c5768395133e1e0c5fe8ae08d7b18e41248a7b0b0e27dc2e8858108c211ac57082ef223e267c1678aca8c73092453d830b0b0d0cde26a911e8493161c19b8ae109ee09245208639133e41b44fb46398d7a09245208587066e2b8427b82cf13ee18e4565424984921afc76a899e8d7f067495e86be866f05d436686bd066e267c2c3831f13ee0c3c78086cb0e851b3683f8a408d47091419385eb0d451afe35f87eb22521b2e7748ea90b0e3dec1c78ae715c23fcc9d9802a8d7f267c57a8f0d20a62bb440e8a408d7b161c18889f7061e1a62186cea91dd20e3a179c30d05e51aee18880468d73174c39546718d222b1427b89f28abf14040a144c18d6e160429541ff83fe29a42608a650caa19342af867112ea1ae48a285d113911ae60ff8a690bd217ac2f18a5d182605e235ac6550fbe1fb47ff918c8ce307fc53484c114ca0e0c4e4455f89820c3c4e441ff8cca13041d9802b14ca193426181ff07cb13dc29887911d523ba41f241ff94c21a0c0ff442188422364530442189823eec01582cf14ba299409ac4f708c63d2c3c2877702ee)) (q (ReplayFast.packedGroup 6 0x13dc84b8e890f65014668c81a119f900b6016856309ea164a027cddf18fa069467e400380060f2408183ac801f3c74314400382aa000c78e804f001e18a2001c00303b613341d64003809e003c14b857d000606240bf818d056602f445c81e9009a092c0698bf5014d000e02892a50afa0f140aa8087052e221403c819d009e003c25f82bd076a030c001850906c5000e03986990006038c34c802703d60b6c07f84f3121a194c18481fe81ff03fc2b18249051a14ea07fc0ff09e2142c3cc85fa81ff19541ad80fe81c7118401284f3004e038c2b1822901ff125c2a982990aa1038e23185130ae60c7459a40c3876a15d431d82c50a462b4a060c31d08bd020633181790642143a03cc04f0f8e0a5c05e404f801e014416d8155097e274c35e85f103ba4b0c0ce857d0b0223641e283bf1fd2199496382cf00e61184237847b036e06ec0d882d900f218549c48e73009e098c2ae82bd1cca085c18380c301820d343a387450e861ea43bb8ee90102038c7b0843e809f014400789d302aa1af40ee85f1258615f446c83c5077e01cc2c0847b258e06dc0dd81b10cca0b6403c8615053611bc23082cf1fd24ad40ce82db097e4e2473982630aba0af47328217060e013c06183530e8e1d143a187270f521ddc77480811ec2038c0b685d30482097c1fb83f91959038e01580e31ef6208455b40e388ee137425d91c70b250206040802b092618b432c90070b25030e061854519da1a746268cf1083e2a7a061cf61190a30646578cb1188e0fd41c5404f8ca6013c7b08c85183221ec6234079874a4ad40ce85f117b24cbc7398e6501c601e4329804f174a3d8460c80c3188d01e60ce80ff174a043c03c86ff1ec2151434e8a2e80f309a414e8c4d00f2311a07fc64706320a7c27f842081c703cc0608c3b0e16034614f86468183194c688804f18de245c654400f8476477400784170b5a16d431340818f5a0fe41f98c1e80a30304040807f03ae0142060c15503ba0cf419c89d3017b0eb417182ad172d020e081828880cb10d42ad405182021f5c16182bf206e442c2cc85ab076616d42e093bc80230644008819b11fa01440328345005e02f40cd8345010600446618f61191102f66618b75184a096c68d866d1912274c7b086650b0206743b685bd09c64ada032c0510022066c47e8c271a56331c05e829f04ae3474060866d074a019464683ad02163d84901819d06360694376817918ae34f437c80d109c207b429240bd8336020c00880bd198d020e0ce8082818706944e84083801a129418d84a080a300440cd926105fa01446138d2b198e0bfc04180bd034a315c69e867b028e10f469d8d390752030400684b6818303b41518079191902f67b08c8c81070c8414f831f01c601ba028c2fd24c200440cd82ff004e0144190831f00df06142a74051868a309401385a3096e0c8c3b6825b0a32346c4fa84088023066c0088027068a00bc5ba819111fa053c02882fd017a0bfc121405191fa0b1408b80510c1a03040bd824b1dd901460e080fe802306440cd8d2b11fa0b2c6138305191a23f469582cb184e03b45bd814f053e0a8c16382c50d9234840288c570106030c37680110241014608b81bf013a04f402880c100de00a2182c9d118ae06fc177c00d09490b2e0ce843b16f6172a11dc23b0d7a0f320cdcd371a5a066c27981911852096401382cb13a6353a165c59702b617c42c08e0f08c2139c25a84d91dc21e3c234900309610a2608080f517d90a164e9826f804e0c4400442218ba2009c1558c2d0c662e1c392421b82fe0022102ce4703be0df44d742018312080208ac5d1022908060138008830b1a0c2b58185076614943328201040a17642e28097048e013422a420584020cec0c283b30b86161426186650ad614942b085f10996037c7dc87851dc21ddc3c785810b0e4304297820b06f6112c026846f01ae09ba100c3b30b8616142b585610402132c06f9010840300ec0c2856b076614942f886830bb22d0422985091dfe49cc1b980b7104e0eb415d41858d0616140c284c3082e170a0c2c585007615342b586830cca49d420b84551dde168c30685c308c2091432c81850c66193c24a82010eea124c7b0836d1966037c23d8cb6840338d479184a4830b161434184170b8619642b585610cca115423092750b463bbc33e81850fa21f2c3e48ea90ee23ee424884cb06f60db45af8495007a0f6475a84a4830b105c2e1865908aa3c9c339857905b60aec0c285d51e5a4c0c35f80df08fa37f20c2c4951ce604a47ae8542807b0614345803c830b00f40c28665040214942824201807a11ac2cc41858b4a009c4c98185007a266c8a3899504020c8496c8964830b16943268996807b00f44cd868312ee08144cb8665030a259493a852508d613020c2c9930cb216943268027101e202c18c845508c211ac0c289950a4a0abc15884f7025a3eac3fb8ac70e92261c0af83db05be142400a8cb6840b00f41d9899a807b25dc2d28027063a00f44ca86b704031a7c2d289930a5619747db86a5130e1fac2e785e083ef009c186803d0fd644b20f7c69f035607944bd863912d10796013830d040100360f2800d0442016a0f2c46b00b500360f28027022a016c2b5869913a6190c07183230d0a19ac0fb9117030605fc64983351a9e30ac19985b30596) (ReplayFast.packedGroup 6 0x1ac41087df0f3e009c09e89671c9e053c51c400582f617c4341806b000a064441087d91caa1ed40ad83b30cca16042c38e0f25a21494020815902950106105804d0496010406b85c50c120a520c8c06b004e269403984f7212e037c0c2c11912dd05ee341806b004e0c5c00284170676052c0ac89a512de13dc06f909682b301ac013882101be04f44b389691c9e0a9c01e414b80d6100c3e5802702963dec06f896f029e259a06fc027053e08840f580de829f01ac0138f7b0fc21c9c32885d11e4e20343de857905b60aec0f58e73185a49dc4b6414b80d6100c3a18f0112d50016002837f20ae11ac2448ff500d6038c0ad87b51cba3c6c3f2882100e626ac3308589240d0016035802709e606340c385010a12425c3ef87d90fc61e7c77086c702960a9414f82a3000a0ecc19d813d80d6259c4b188cb12d1001627985f10d0619942c084171c1e118409e82db068e0b5464780050a6504f609e806a82971f6477087df0f3e1f84393868300d609042e8802704ba07ac2c084170576118416d813d827a3ecc4c680e9005504f603589a5133a03a6326880c81bf1f943a488c3069501ce03582ef1362030c4c0885d1372009c06f859f0bce17944b7803d24ea146c28a824900e6269206fc06b05de26c4061898110ba26e406f813d01d201ac42e89b90be2090429c85d1004e13dc84b87e11d0a2da43cd803d131a3e0c05d8e0f24ea0c5c78c896e827b01ac17780c3130221744dc85f10d06090429c85d1004e19e432286ab027a269427b830d212e1e943f087ab16d21e6c2c383cf007a26340fc91cb08a6171412482870cbe15a4221413d80d621742b589b881bf01ac17789b10186260442e89b901be03a62b589a481bf0bbc4d8853901862604035885d1372238c12085d1004e13dc84b87e116d21e6c3e3803d131a146c1f040c380d60296013803b06221a62037c9d31ad101ae03785850caa052c0358e97062e029497390870b45029603785850caa052c0358e97063a1532035c0c300d61a2c2a6406b80d61fac71a815880d701ac2bc80c308d212340c286b70d2e16b42da89d31816188c5ae86210a5228ec0998457020a010a035c06b0a72150c29b8495018611a434b8589163901ae06184690fde1ea4246818500de02942a187c306f6037c2d180e90d2e274c6058c0f16ba14a445e8133093e17e403581c281d31adc06140df80de098c19380c308d20b9c0c2869713a63d1a052c7ed0f3e1fbc742814b018601bc2c28655027a0c9c052841b1d7607e4749827501d242e437380c3073201bc2c286550c0a180497180df092a131c2648bb904461b42052c13d048a01bc193815b0fde052c061803d014a3bec26583d120124ca424a85c7029d029609e8245007a01bc19380c308d21fb43cf87ef0296161432a856107b202942e3814f092a193c804866f0bbe132a0a7c7671d0a15c42c4837b1fa609c209ec5a30fda1e7c03785850caa391c24a8bb905b6030c76f803d1c260dec0ef83c104221fbc3b3814b0cd60b5c2d586b7026617042b0823d07b204f4213414b818601bc2f585e90bc6168c01e8edf0a85030e03785850b86030c2f585e30b46150c72381df092a15e4327814b0fda1e7c79340df8cd201bc2c28655240e15e42c4866f0c9e1252061c06f0b86053c01e8f9b0fd63aa43f6879f0eee161426180c30ac2118c7a588b5026e037c1bd85430cd24d4490382f70929030e061815b030a05da0a7c5c3029e132c03785850caa030c0ad86a10fd63aa43be8fb90ac1053e03785850caa1a843f687770186056c77d85610b8616140c2852721820dec5af40c38296030c037854d0fd638d40a7415980de053e18e902305dd030e0c280c30b86052c0a7806f0a86178c3f58ea9030a15843db915509e60f541ec84cb007a051c293884e829f1a1c0a587f30e920c4495d824305de20742d1806f064219a42c286550d8a0a7c0fc82d705b60d420a5c06f0b0a19540a5854d1e1a1a842a185eb103a168a0a5c06f1e9a1612056c4d70b360f7436c88550159051e2ec83fb065904f605d836a822f05fc6b440119cc60042087ccdd1a16067c633407b89ea01ea081c46d06bd03fe01386b481f31ca421b40f183422b7a01bc0272319005601b801481df4ba407740a789ee0792046c469091a04ec5ae86968047088c01387db0a62008c80180f1011a1cc405340e38a02470c2359103091231e420240c382ea05da053c22305c1015602a800880b3118c32c82d905a6049416d84930fa62032024c7450699011632a865d04910016699804900b2012c0228d4318b245e421e81c91a82029c8698d47000a30a202ccd03021a016448d40499a06043469980591a46012448d40bd85a20c4c15d406388621e3202acd4f00aa06c46ef4055860e00d408080f8806b038c01780c3187a02f46a780031bb2398c1c480f51bae015463883c30dba1b6436d86e31bbe00d420d814b01fe018c65540ff97ae089410c8de11b0a15bc253872e806b015401780ed006a437c150826500c605641628c8281c700bc0618c3d04b202f46a781db1bbe067461e8035000637640a9802f036206ec0db8d1300aa31c45f08ce70e2e0514150826508920e9441f40c3817a353c0a985dd033a377c0db803e817b0d246da40a7894619dc16485bb0f3901e6013908280e7)))) (q (q (q (ReplayFast.packedGroup 6 0xc7483e87eb1c6a408c04bc15b01c502560b8824f060501b60f991fe80cf176420a405b9836031c611402387620cc4293401d8646029a00cc0bf00220074036866501fe0ecc013800500b6008c033831b0d12100c00c874307be114c72785090bb23c041a7840f148e0a6c1b08a0b0af22e22033c17920da1e5c27b864d1505008e341866501fe0ecc10f85fd012a019c1d781ff0b8a091c0114067800a016c33280270636100c3a1834d05b64c04011c04d0b01007605f801106760cc41d9866501fe016c18b8005003204b4356836480330064323802d0c9a1e5a00cc01d0032174401384030e861e44836834f069a21ac51f886f004500762e8801d003341b40bc4011817e17f43418665027a006435680670b0200442c3409581ae025c12586150529019e00c86ad0cca17f4341806708a617142ec85810b0e11bc0f3804d01324b2423f821680cf0064356851b000a057c18d866501fe160403385630aa617bc26184b5053e1e540439037052e0ab46964067800a11840ae80950c8e019c3294019800a057c33280ff24ea00641d9858108c211ec27980950ac6154c21a84c31ac206346e3409582ba053c0ac401982be001417383b3012a49d433280ff06ca463c2fe8683013a036c222801907d61f0416687dd009a01f417d40db86ca17f434186130c96181c0c9409d85ce0d9400286af013a184c30f864b1746191c329829f021d02763579037088a11041f58455009a02740808bc70915027673181dd05ae0214107839e812b49d41b285fd0d06025404e903710b216bc2ea8613072615fc245409d813a036c22c82970dd5027604e819282bf199407f85fd0d06057c8a992750ab615dc1b281ff26d6105c2b9415f8cca03fc341851b0d5a057c356806da0a201b4204415f8ab615dc2b984c326d607fc9b3850908a617147279317127a117c32780590a82079c135413d817e199407f85fd1f4241843e3813d0ab615cc2bb936b025a07fa09ec005017e199407f8fa10f8e087c358813d02b605742f78581096a0a7c01792670bb628ec8c090a114c504f605f80050f8e3e8433280ff0b0211840ac813d0bde019c25a413d827a053e0a7811482b316e403384b0829f31fc3c584c31e360f9c2cb413d89e613d47d3865300ce136a096c5091f4d04567ce853081ff03b496a40bf825a15ac07f80bf000a057434184170a4a49d408a851f00ce12aa08ac58108c200140ae83d9064a137c3c58f1b07ce12da05fc683000a13a42b184170a4a154c93a84c30bde02fc08a412d8ad603fc00286f7004e1a0c20b852524ea238c0968a49159e2e2c558836d15f219440ac412d8d06105c2929275000a1bdc326812d02b228da096c683082e00142f8805b004e2e2c32686f70636100c3cb87430f221f2c51f8a2d069e3c9c26185d9053615e409e853481ff15ac0a78331029e03fc0028027025a193419d817902b31e5c02d412d862e1a0c5418a730676105c27b812d061a05e4124870f0ec61e4405f904b0a62123c0d4414f8be21a0c20b85251c1d04f6225862481ff17c407f813c829711847d940ff8d0603fc8a9413d8d0604f40bc80ff24e904f600285770b62098c05f84170a4a15cc261811598ea40dc14b906881ff105c29240ef8ff6232c55040ed8ad6274a066c58d0b16010a028c9d3000a01446ef40c388522e9a056c1411991028e6c78ddf04da31f2039c0ed185501ae1a082c9263d0176307805c8083377c0d18c7c807b11ac8819331238a05dc24e92a2800b01ac00280c313021934020898513a600f44bc8381228e07fc07f897b1fe61e7c5fe897d0f7a033a01ec0c3007a001403586b7082e25ec27b8c048083030c00289810766010403580370fc61b1c00280c312f21604235897b00af13dc8014041822a01aa01ec06b004e010402b83b309e600140358027130a14044bd8b6b03ee07bc76f803c80af1404002806b004e01044bc897b119614240ff40418622002418886990cca166403681fd05fa1ab469e400585de0104002806b00ae19344dc40578082001403590070fbe1e7c02b80730d6e2ff44d189b513723c9c406857b05b614043be89af05762d840b9816f077901ce02b806b200e1f7c3cf8027000a01041148073136a26e434c89d30cae1ef44d78e4f04ee26440f582b311960aac05189a3068e2f1420b40a380d613dc80387d91caa3b843f08727105a20c412080271fee1ed431e82b1055e057c7d980ac80e701040358005200e1f6472a87df0f3e26e44e980731fee037c31b820512e501ce18b92ad042204644c48c0a80af01ac80387d91caa1f7c3cf87e10ece010400282410ba2009c01e80570452447c23c88af08ea18d44b982ed136a0c5c92789b880af00f423586b717fa13044d189b51f6e1f544c8404180d6009c18e84030fd6010480387d91caa3982020c62d0d4900461058041009a1094051400580d6009c00285f10d0609042e880570c9a20843f087df0e4e1e7c3328581082e11b423782b9057a0b6c0f5880d185a0aac1308967053602a419d80110b0e03344ab405780d6009c00280730be21a0c173841717fa09244d288cb131a17642848198800b1a0c173817b000a0c6402b818500e5015e2f886830cca160420b85871c1e4b44235846f0a4a04f402080ef256e185402b413d883616042358683082e) (ReplayFast.packedGroup 6 0x3bc237846d09062fac113864f05ca083c076804d1d523ee400885d90a12094c05a821680970914065856b004219841d9867f0bda012c9038f5d06f63fd4981820f015a0044081913304ce125a056c661240e3fd428480d1016a102a025c0210b1a00642c581d701960c6426183b30be202fc96886190c36162c2c486610b022fac236823b075a089c8228dd51ba2329c6cc80e5058a113c02580ad05422a72065c0210cc200640ce83b30be21a0c2d392c7017e4b4410481190b0203bc2dc846d17d60c6411382e5041e0b14026803f00934ae42c5861b0c32033430181d70196041a01fcff523c246cc24580f30a1200fa010c3b30042130c2d385170bca14e42b58553003219fc2c08461009216e408480111f6612c493187868093160423085e50cae14e42f880bf25a215ac261855307b219fc18c8245021e11c43278beb05b63f443e5879f1d521efc1758048821f15ac2a9836d002212c460a8fb280430ecc2f8856b0042043c2d384e90a42147c05f92d10bce0474094848306da004435c84aa823b17c496886650cb215ac27487cb0f923aa43b88fb91dea0044092836d05b2120c0fc8566821f0ecc2b5810f0aa6154405f8565092e04562f892d10b020db407580110eca1f52087c3b30042043c08180110bb2142415b810300221764231867f0be2199405f92d106da04542b28423070a23e4242844b0af20c646a1862527122faa08ac65907b2175c228864f00b2206c15d82db0ce6126475a87d0821f0ecc2f88517017e4b4408a801107b20db423881650961008600c8021021e169c0848011022b113427a852f0f223aa40a58580821f008400c810926d60042084c55d0bb2142415b81670406013408e4103889a0e5a010c019067e17c42b5855309d2154432c8565070a125c2ea81f100420f3c610877909aa1242080c4fb09ea154a07fc4fb0d8640f207ec5cf09f6288a077c58906563fd490340ed898619643ba87cb218219bc1bd8579240d038e1a08407276102ce20880b281b716b42da862081af116c1b340d19fea0a4422d8410817f0cf400c40b3921a004204ec5d318590266068865280f337a462283f51bf101de908801680db48440bc40418116010201fc44d002100c628784ef04820aec30b92988057144c29d8659007e12fc01880110bf6193c03680051fba13947dc84630f0a1ddc3cf84911e4e04a4015406d8a2600fc25f850f00da13941ab846302ba0452036c03f052e021c01883e908d6140411780258ed600941bc857f02ae040c15d403fa206143c289803f033a015e00884e51f721e143bb84630a76130c32c849313a63d8465a403f8022144c2728fb90f163c6c272800502ba0c6c81184ee806300c401f85070022113481b8297269a0da201fc0110a0e11342898031097e008c0b58297238a4d341f691b317fa142c1c280ed1bd500c62898031098614ea018c0110a0e11342899103004500ae285837b0771008e00884e506ae02ca008c023006213c40088023006213c401f8fbb005500fe018802309e20044018802309e20b3c018802309e215ac26284630be2123426e83d9007e164c26180570976481409b8385084607142f288f908ee1de43ba844b09e615e42ea87671d5218948ff8555084e455411883a306ea02ec0ad81d7039e46d46aa40578062008c278848d00ae11dc2ea858925723fd42aa4057804600c427885930ad6131426e83d908c619f4341864f07960d7426d8eb5097100fe01880231da213c2018c031007e0a140ff403f8062008c4f282e7006200fc00286ef00462b04326802704822b143ec8e551e221ed455a815b006200f201fc03100462b043268027007e0c644f280df158900fe0188023146a00c4011803f00ae2ad40b580e280af00c40118ac1007e015c015403f8062008c560864d055204bc55e82f1154a195c55a88af05e62792018c019059e17c4018803f004e015c07785d113c1015e013830d0f22015a018c077003215ac558864d00621f2c774900713b900c67dd802b0be24b1c332833d0baa1a0c793880d0af20b6c8ff93030b0201b4632851103ea00c423f81b7038202640c94077803215ac03c8931155e2ac401b8651067a3eec3ef8077005501e600c82cf09ee027455b8a9f00f20f647dd87d900563b843d9409d80320b3c2f880bf00563b2c04e81fe817f009c7bd87e30d8e172427b900301dd02760138f7b0fc61b1c27b8019059e02745508fbb200600aa04ec651003217c420e803fa58a00aa011c023251200fa011c09d000a008c006838316ce28c204ed211007d025e1918004807f07fc18e802303fe00fc015869f012e105c07e89d320fa2f5c5ab809d0fd63ba41a18b6302720b048c282b920620c1c2799082813b067409d8b5c812f105c4e98c0a807f1a7c246802303fe197435287eb08061fb43cf80fd0c9a20348a382db05720c1c39a809713b9008e34f802303fe02fc01f848d013a131401181ff0d3e274c1838e2d0872001201fc09d098a164c01181ff063a1a343bd86550d3e274c01584c31dea049406b83071c5a00147b08ad3007e06f464940d78d3e02fe34c83090971008e04e869f13a61a1c90883112512001495d84db0972105c1ff86bb0046137404181dc813b164c32a86b70056130c04e81ff24220c440a181090009027625c86b70b26)) (q (ReplayFast.packedGroup 6 0x3fd40918df30dda1b8c37c878d082631f467e808b1ad1011e00c80330052274c246813b19fa031c65d4003803200cc4e98c450032274c0238033031638140c482b9000638042968df910a2070a023c01900de00ce00c8047006600a40ce89d31ec2324a023c0470032274c0198c92808f011c024801913a600a40e4803318c1012600c89d300663342023c019006600a44e9804703823342023c019017600cc01489d3008e1a64024804b031e013c5db8b54809f00640e687c502a2148c8ed91af17ea0dc2025c0190066064c01480bb039a140409d852280930064019802913a60122023c019006600a44e980470093072c6684047803200cc05d802913a6073468380190066274c6a78019021a02440198029033a274c17481610e0a1bc49228d35003200a409d82c7045e148a019c019005206744e981db037a06ec0d881b7006606340c58699008e339c6278c83197e308c04882e9021a039c49688b1005e1c1438386f10dd21b7c92280ab00c633841198068808f0064019818d0d32062c01481b1037606f40ed819d13a6011c6248cab190e306c174811301ce24b4458802f0e0a1c1c37e86e901e2312c0318c9d045a325a023c0330a0200640148523091a031a019c019005206dc0dd81bd033a274c0198523091a01240238ce7081a32aa024cc4f018e3122023c01913a607640d881b7091a01240de819d008e33ec641804b19ea000c6708347099a00bc11e80bc80970064086809113a6052426786ed0de6047c38086df05d2058c46d86990312308a023c01913a606c40db848d009202440ce8113008e1a640c4804b009e437403a86fb0db601442068cb880a32a4c46d8c1a809f103465a404b891a06dc0dd81d9033a000c24d804b19720a0c1e489368097044c0ce840d00b63274095827d0df64ce436d88da809332fc0638c86808f0244340811302621c12019c0291cf231e2014c0190052049c019404182fe0152019c03300524cc40bf818108560222019c01900dd00a601980190a5200144e9804b00520104027818105ea05341978e0503ba2e9c0178bf322b20262014c01913a614a40258c0b000a01242ec80510b6e011c029869b028e00a2029c2f5276a189a023c01913a6011a028c01913a60144023c0470681014600c85d913a6302c00286f5038e00a417a869a809700644e985291816424c045908f25ee027c2fa8051014201242ec84bc809300644e985291816004418a8df90092012c84982810186071a025c019000a274c0258c4507ee38140c681810d360b049da84fc8097006400289d30bba05f40a6869a8093006418a80110a52274c2ea80490096062c2ee80fb03c60214370404b8032274c6fc80111816001462283f71c0a0ca40c082cd0d35012600890d305024bdc03c8ac90c5100ce00c89d31ea100a600c85f513a6176457280290c8200cc08d81170439010600c800513a601446b480411a31011e1888046807f14247798f7f127a08e4360403780ee025a010ce872165006600c9211003217c49628021006e15ac02485770ab615cc081803f0b610126025856b004200dc01d816d0032067401385cf20e61f843ef87610f3e014c0b481d511260924326803f14d6012488f4053950603a453b404b85b600dc01083af003219941678fbb017e2fac4a080ef25c10126482846708ca012201dc4fb09ea156a01bc019006e004428485d9004217c42b582cf067a4b0c33292d1007616041b68beb0aee156c2d8857308c211bc236845f05c60b94261864f04a6481402c931710e6033a01bc011006e0062024c09326e900de16780210ad61a0c01d803700a627544e58135082e273201bc03b004e00842f8856b0ba20124541864d006e1f7c3f2879f0e92019c16d804a80cf15ac0108a83015e203453b40498ba200ec1678027004213dc3d187df0fca1e7c3a480ad015e0124326880d00ce29aa057c0210be24abc15a92c2815b0b6c2f8804b817e012c9684067804e0cda024c2490ff629ca010c0190042009c2f8804909ee02fc968858108c202b4008850906da2fac0f082e305ca4e0c12987d91dc2135c1e780af00ce0dcc05b83ac815b41cc7448f4e80930b3c1d980ad067e008402480270be215ac34187c70aba04642c0804d0212092c06980111e5613ec839829b0c3e186c02987e10fca090439387490aae4eb45f540ad804201242b580ad049229245678665017e02d43288af901de045457f40b58632009c2b580b50d1d02b60108049004e15ac326868f015a0c6405ac0df00a502b601080270c9a012434787df0f3e17c42b58a3f146e20341f780bf25a20b6c008804b86da2faa024c56b0ba2014a010c021007f0b3c00c40218cfe15ac1d98019004209242b18591017e00fc29f85f70022042429e82450ad6158c2f2853907b2160408a80eb0b421b542e68596807f17c41d98021017e4b4400c92c70cca16440ce86830412039429e83190b0203bc237846d17d6089c17282c5041e00fc02480328043006401080cb009602b42b580ed0bde040c0089351016a1212076c02101cb0064341835c816b008410480bf0032032c261804b015a19842b586830c9e04642c08beb0bde11bc23682e502060164008820f0bb214241299317006502b6341835d0a3d012e06580210cc20ecc2f8856b009613a405f82090b02) (ReplayFast.packedGroup 6 0x20406c8395002a004401d80130032130c00b846306b50066000802b096100562f985d91efe3bcc229839b0042044411c92bb1075003e01e80010016011435287f30e921fac71a8ea90fda1e7c3bb87ef0e4e000c00480070d7600940088667001e3ee42ff855b0032032c03284b50aa2008c2df8ff70bde0f5c1e9863d05620abc19c863f002a32aa011c5eb013a0a4c0f582768033000424b864f05323c9c40685510af20b6c44b92da801f00042a9857300f612c2004c03d001201d4005c0071722105a004cd69000f00f40008007001200140018ef30022002c0a9815526be003c70485630aee00b43ff400f80120014000800700160c8c0aa803d00ea008c3f886c7001e112c29984f32061003e004803d00ea001c005800320b20014000815326be0c8c0a681551de600442f991fd0186175400980610cd60062005d107001d0026001803d018e0674003800108363bcc008800b002e00d43298041254a00e465580651a26043409080090dda062438080e11879010600080c70836002c00b80350ac6484432a833900ca1c8432440359bba06f4702401780020c5c18e92a50ab5002e0ce84f51c0a06ec0d881b7037a31ec68b8cfb1bba024418e83211136452c0644007807a000c000800b000a0c8c00b80411bbe01d40038b29095e022c631400797ae00e400283a7000e47043088bdb006a063405f4041800601040a6803e8083077478e808301ea3df463180750b5a129a01fc15326be021435192bb057649e40c691e30165005e00591fd0006114c884819704f24aec15d818d11a6122a005c03d000617cc0ce80c703b6076412a80cd002e476c01f81bb036e06f4952804117ae2f6c229860f03f618742d4854b00150106000831d018215dc2b98299019d00fe0ec91db007a031c20088bd032d005e0ed81d9019a0954000851d242219ac097813b041a03e40dc80171bbd00f600086b700063f147ee877d000a056c1919103097e41c40118045206e0ed43f8847319a2324c0c186c70e1a05040858c2b0a6a20cc0d340398082353a018ca8313fe235c52440138b2e158c2bb80130a7d00ae2a985730026145a011c0011e1a1a94829907d1db614fc32e8630803f029c00e81f7006e3a2c0024001800600e4033801f000a3f7405180250002112c03784c30045000601c801f000a028c01285f3000200c431085d5005500c601c801f000a028c0128001006201a401e805b224a00aa01ec01f000a3f74029803900ce028c01280110d720152018c01f000a3f74029803900ce028c01280111f721e1c3938001067203645f980550536174c01891dd00ad00967ee850907be114c49e8fa71de60dbc1ca91df0155007e0ce80390002018c05680a3003e02f4342850108d600f41f48c3f17fa22e422a816f02e60a5c04384d102ae00fc01282bb03e6081a00fc19d09a6057403a801f1a3100e6000806300064dec0298417007206740ae80a317222db43678e6302fe0ae201cc48d000a04ec0518b5c80031a2c00080550072028429b85cd009a016402a805324224a24002827300d1013603780390142193c00080550b9a014c033868706224a2486482bd00d2093487181eb1ce608fc2e2815b00220f548aa87870f4230bc2a4805b0af24b6a01cc00300024a2403480531c9e00441ea805500ce1a1c9af8311057a02540f9804d11ce16cc02d904f0072056c1c34001919e14040ba80010169034e2ea85f308ae163c06140cb8412391c9849127224900861ef80211679031e0c680030146031c0ce80cb01f206cc56940cb93d2075a063c509018d02b601380ac818f031c28e8002818f063400880c709e6034c05f842d0196182c1dd806481a70634068c027017d032e05e806726d601ba063c18d05fd006600c80e28063006401840c380321a9a015c0190055015e00c805680470064011403d803200f2035c01900d5020600c8080817f006434c40bd803208a205dc019035502de00c82f8816b00645ac40af80321e9a056c0190c2d02ae00c862a8153006449c40a38032274a050c0190bf5027e00c8a548133006453f409780322bc2049c0191489022600c88fe810b00641a040798032296203bc019152d01d600c852680df006429d406980321462033c0190a25018e00c850e80b7006428540598032141a02ac01909dd014e00c84e480a3006450a404f803227ea025c0191421012600c8a8c808f0064575403380322c3a014d3110575007e10d8d688007006400180a9006600a44e980470092142406b80d11c0a007c6b48df90afa1a5200fc01913a6142405480d707e2067422e804b1c0235a40ec81d7042a013c028808b19fa007c5498cba80a3377c63e8b8104d2028c115802e809f37cc70083ab033a06d40d781b919fa007c68c8c7d028a15b413f404b8032274c0ce91b515a5012600c8047005200cc39f800313a600440248e05020200b41fb8f9f266a37e2024c0190066274c0148049197606747b08cfd036a35a2024c01913a600cc0248329181600a40ce8ddf08aa2b4c1638dbd05720d1c0c3818d005e074c51d909e8093006401480330e7e274c74583391bbe00ec0248e04807700640088357063a00ea024c0190022011c00180a90066274c024829709024d3403c404980320ca44e980331976098c02380030052067470084870292))) (q (q (ReplayFast.packedGroup 5 0x13cc000830721061f6472a87df0f3e1f843938187031a0024001864d002e1754003865705ba008c2e88c2d004205e401280990016140405e4025825e04cc3b98b3f000a0a2c531402380020024001800d033a3f7405e800b011a013a010c2bb03d619342e882410556407c14d8c9304a23dfc7ba8317002215e48118f2701fa12fc26386d3250a0222003d0830fc61b1c3ef879f0fc21c9c2f9864d0096033c2e88c2d0556027c14d825106722e442238f75000a01740038a630266025a00bc019075a006c021813f001e004c15d81eb09e6000418390830fc21c9c0c680090c9a078400b804b019e00cc0548241055638fc80f82251926160c54e401780060004009800f09e60c1c84187d91dc21f7c3cf818d0012005a00dc00f00260aec2798001060e420c3f287490fb23b843ef879f031e06340048003042a082451d81f5005e2d6c0398c93062e006c00bc0171ad1006e01980a91c7e160c16f8a9c8033003c279800100260c1c84187d91dc21f7c3cf818d0012000c06983911ad2005c06785010a1202f40088a911196001428e8096802f1ef402484f30a02142405e801115223ee4002851d008d004e0688000801f0004068800f002605fc65c8d17002e006400281b71c0900660458c7b033a068c17a832f1bba310403540179a2e000c67d8f61033a200c70281a101ea47042198ddd03ba398c01f805e8027359c007c009000617cc00084f709f602f400880ad07d217649398fa7076e02fa005c02709ee420c3ef879f0c9a05a479380110af23bca004c001004e02fc32a8003000200242ca85cf0d4200443f687eb1de6114c3cf8ee90af2420c2ce84f3097e2d540c49272801302fc001841b00021934347930524121f642f18e1d20fa0024005818902fe0634939801109f606b407f8e051972310c6dd8d17097e131c26184c9122243c402f83c70dda1d5c37186f9071a437c0788df118f633ec257889080170004326868f0fb2387483e8e55260a002c191821300da0012005c64d0d1e1f6470e907d062e395490485e30646084c0028b912422046406740098002193434787df0f3e02fc16d8009101a15e4005800100063bcc00884fb0be6106c0c4818d016e38140ce81bb036e12ca005c0010c9a1a3c3ef879f05b6156426484bf001215e43ec8e1d20fa02fc001831d1de6004427d8317001618a422580fe801708dc005810508ae006c007800517a2061c0e8400f9316061c6b3400b96aa036c6b48187031e341c615808f1926047c0ce85cb1315002632683a10fce1f2c2ca9134800f3c9c26185790a5e112c3144001807a000400386bb0012000c0058045001e) (ReplayFast.packedGroup 4 0x310c2a389df1af5003e5e080b924ca2f1c2fc400b8be61764281800a801b17cc27984fb00221764005c4ad1efe24f49398fa704f6091c1ac807101890026006800b0012001c0008003001e009c05384f7051e007c01b80d50491003e4ff803115060e5442e8afe801b002c0048001000e02f4001807709ee01443d187d91dc2003403c80af01bd00361ca812f01b200541248fb90021002e0048001000e0014001800b017a1bdc03b400b804e0c8c00e81950e920d3c14d8f7f002213ec83987d906022a0a004c26f0001001e00080a50012000c000864d001e13cc0098307031a061c0c790830fbe1f943cf87490032001c03f807d00160b6c406800d053608f407b80171ad2147404983fd0131005e00280851755003622c807d00fe17cc99d8a091efa111c00280850b5a19a44738d69131612a43ee400b8006001c22c807f0032003c009818f031a17cc15d81eb00164cec5048447010a02c4954400b800e01f403f8019001e13cc0008013060e420c3f08727031e0634326829b047a03dc00585d1185a0aac0bc400b8006106c000800d033a30ac11a8c60800f006400784f30002004c18390830fbe1e7c0048003075a006c02180070576193433480cb005239cc099809b0af23c9c71f8046800f00641d6801b0086003c00982bb03d6)) (q (ReplayFast.packedGroup 2 0x1a1471e8001001a13b49508005001e115c06e8d672312200a007c009001600040068d67040202ca005c0090efa0024000800d02d6002c6b38b7d2205002e007800902ea112c003c0010012002c00885cf001a001c2168a8f16f1003e004800b1c7a05cc0078361000200342f986290c4e15e446985d5005e) (ReplayFast.packedGroup 1 0xa30006002428080050002002400683e90efa0dc40ba80bb010a3772002c00900020034005800502ea001c22580b302fa359a002c00907d2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27582 : (runProg 6 (evenMask 217) (s27582,get4 s27582 0) p27582).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4079 := (m.poolC true [14, 38] [2] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [2] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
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
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h47 h48 h64 h78 h86 h90 h91 h96 h106 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s27582 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4056,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,(R Z5170 u86 86),Z940,Z940⟩,⟨Z1952,(R Z6692 u47 47),Z1952,Z1952⟩,⟨(R u117 Z2848 117),(R (R Z7847 u47 47) u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z170 68),Z4246,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1163,Z5561,Z1163,Z1163⟩,⟨(R u106 Z2173 106),(R (R Z7038 u16 16) u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z377 68),Z4620,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1497,Z5830,Z1497,Z1497⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7295 u16 16),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3441⟩,⟨⟨(R u78 Z682 78),(R Z4976 u124 124),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1777,(R Z6318 u16 16),Z1777,Z1777⟩,⟨Z2675,(R Z7587 u64 64),Z2675,Z2675⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4110 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z5229,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1990,Z6760,Z1990,Z1990⟩,(R u120 Z2906 120)⟩,⟨⟨(R u65 Z214 65),Z4404,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u32 Z1187 32),(R Z5660 u124 124),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2223,(R (R Z7136 u64 64) u74 74),Z2223,Z2223⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R Z4682 u124 124),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u32 Z1562 32),Z5962,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2447,(R Z7413 u16 16),Z2447,Z2447⟩,Z3503⟩,⟨⟨Z717,Z5027,Z717,Z717⟩,⟨Z1816,Z6406,Z1816,Z1816⟩,⟨(R u53 Z2729 53),Z7663,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4148 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1032 53),(R Z5282 u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2025,(R Z6873 u64 64),Z2025,Z2025⟩,(R u121 Z2936 121)⟩,⟨⟨Z302,Z4496,Z302,Z302⟩,⟨(R u91 Z1373 91),(R Z5706 u124 124),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u48 Z2247 48),(R Z7189 u16 16),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3325⟩,⟨⟨(R u4 Z548 4),(R Z4726 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1603 u96 96),(R Z6042 u16 16),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7453 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3614⟩,⟨⟨Z744,(R Z5067 u86 86),Z744,Z744⟩,⟨(R u68 Z1854 68),Z6502,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R Z7747 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4198,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1101,Z5524,Z1101,Z1101⟩,⟨Z2083,(R (R Z6945 u16 16) u64 64),Z2083,Z2083⟩,(R u121 Z3036 121)⟩,⟨⟨Z332,(R Z4544 u124 124),Z332,Z332⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z5793 u124 124),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨Z2325,(R Z7247 u64 64),Z2325,Z2325⟩,Z3378⟩,⟨⟨(R Z620 u14 14),Z4923,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1712,(R Z6222 u47 47),Z1712,Z1712⟩,⟨Z2623,(R (R Z7480 u16 16) u47 47),Z2623,Z2623⟩,Z3675⟩,⟨⟨(R u1 Z814 1),(R (R Z5135 u86 86) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),(R Z6618 u47 47),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2806,(R Z7796 u64 64),Z2806,Z2806⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4076,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u91 Z952 91),(R Z5181 u86 86),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1963,(R (R Z6706 u47 47) u64 64),Z1963,Z1963⟩,⟨(R u120 Z2894 120),(R (R Z7852 u47 47) u64 64),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z174 68),Z4374,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,Z5572,Z1169,Z1169⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R Z7070 u16 16) u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,Z3158⟩,⟨⟨Z387,Z4630,Z387,Z387⟩,⟨(R u32 Z1502 32),Z5837,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),Z7334,(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3460⟩,⟨⟨(R u78 Z692 78),Z4993,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1788,(R Z6334 u16 16),Z1788,Z1788⟩,⟨(R u120 Z2693 120),(R Z7622 u64 64),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4115,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z5234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2004,(R Z6784 u16 16),Z2004,Z2004⟩,(R u120 Z2910 120)⟩,⟨⟨Z228,Z4416,Z228,Z228⟩,⟨(R u120 Z1215 120),(R Z5677 u124 124),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2228,(R Z7141 u74 74),Z2228,Z2228⟩,(R Z3237 u47 47)⟩,⟨⟨Z506,Z4690,Z506,Z506⟩,⟨Z1569,Z5978,Z1569,Z1569⟩,⟨(R Z2451 u112 112),(R Z7423 u16 16),(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z3534⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z5035,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u4 Z1825 4),Z6430,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7677 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4160 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),(R Z5289 u124 124),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2029,(R (R Z6900 u64 64) u74 74),Z2029,Z2029⟩,(R u121 Z2942 121)⟩,⟨⟨Z307,Z4508,Z307,Z307⟩,⟨(R u91 Z1384 91),Z5720,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2261 48),(R Z7193 u16 16),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3339⟩,⟨⟨(R u4 Z561 4),Z4732,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1617 32),(R Z6100 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2582,(R Z7457 u16 16),Z2582,Z2582⟩,Z3619⟩,⟨⟨Z749,(R Z5103 u86 86),Z749,Z749⟩,⟨(R u68 Z1862 68),Z6542,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2758 53),(R Z7762 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3858⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4212,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1137,Z5531,Z1137,Z1137⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6981 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z340 4),Z4552,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1450,Z5805,Z1450,Z1450⟩,⟨Z2342,Z7266,Z2342,Z2342⟩,Z3386⟩,⟨⟨(R u78 Z628 78),Z4929,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1735,Z6266,Z1735,Z1735⟩,⟨Z2639,(R (R (R Z7487 u16 16) u47 47) u64 64),Z2639,Z2639⟩,Z3686⟩,⟨⟨(R Z859 u89 89),(R Z5142 u86 86),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u117 Z1911 117),Z6634,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2820 53),(R (R Z7816 u47 47) u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4080,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z961 91),(R Z5186 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1972,Z6727,Z1972,Z1972⟩,(R u120 Z2898 120)⟩,⟨⟨(R u1 Z186 1),Z4386,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1177,Z5579,Z1177,Z1177⟩,⟨(R Z2210 u47 47),(R (R Z7077 u16 16) u74 74),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u1 Z396 1),Z4642,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u90 (R u78 Z1532 78) 90),(R Z5860 u124 124),(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,⟨Z2439,Z7366,Z2439,Z2439⟩,Z3488⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z5001,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1797,(R (R Z6348 u16 16) u64 64),Z1797,Z1797⟩,⟨(R u120 Z2705 120),(R Z7632 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4119,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R Z5255 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,Z6821,Z2010,Z2010⟩,(R u57 Z2917 57)⟩,⟨⟨(R Z253 u14 14),Z4478,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R u57 Z1254 57),(R Z5684 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2235,(R Z7159 u74 74),Z2235,Z2235⟩,Z3258⟩,⟨⟨(R Z519 u27 27),Z4701,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u91 Z1592 91),Z5998,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R Z7434 u16 16),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2477 u16 16) u47 47) 48) u64 64)⟩,Z3586⟩,⟨⟨Z735,(R Z5048 u124 124),Z735,Z735⟩,⟨(R u4 Z1833 4),(R Z6448 u64 64),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7687 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3805⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4170 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1070 u86 86),Z5301,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2053 u56 56),(R Z6917 u16 16),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z2951 57)⟩,⟨⟨Z317,Z4520,Z317,Z317⟩,⟨(R u91 (R Z1388 u89 89) 91),Z5730,(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R Z2293 u112 112) u124 124),(R (R Z7201 u16 16) u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩,Z3353⟩,⟨⟨(R u68 Z581 68),(R Z4910 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),(R Z6142 u74 74),(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2602,(R Z7461 u16 16),Z2602,Z2602⟩,Z3635⟩,⟨⟨Z754,(R Z5109 u86 86),Z754,Z754⟩,⟨(R u53 Z1874 53),Z6578,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2762 53),Z7777,(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3862⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4224,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1151,Z5537,Z1151,Z1151⟩,⟨(R u121 Z2121 121),(R Z7008 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u4 Z353 4),Z4600,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1471,Z5810,Z1471,Z1471⟩,⟨Z2347,Z7279,Z2347,Z2347⟩,Z3415⟩,⟨⟨(R u78 Z633 78),Z4935,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u106 Z1746 106),(R Z6298 u16 16),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,(R Z7530 u64 64),Z2660,Z2660⟩,Z3692⟩,⟨⟨(R Z888 u26 26),(R Z5147 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1924,(R Z6652 u64 64),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7829 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4092,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z976 4),Z5223,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1976,(R Z6744 u74 74),Z1976,Z1976⟩,(R u120 Z2902 120)⟩,⟨⟨(R u65 Z207 65),Z4392,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1181,Z5586,Z1181,Z1181⟩,⟨Z2217,(R Z7114 u74 74),Z2217,Z2217⟩,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z428 65),Z4648,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1555 32),(R Z5872 u124 124),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2443,(R (R Z7396 u47 47) u64 64),Z2443,Z2443⟩,Z3495⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z5010,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨Z1808,Z6378,Z1808,Z1808⟩,⟨(R u53 Z2723 53),Z7655,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4136 u86 86),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z5262,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2018,(R Z6847 u64 64),Z2018,Z2018⟩,(R u57 Z2926 57)⟩,⟨⟨(R Z277 u86 86),Z4490,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),Z5696,(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122)⟩,⟨Z2239,(R (R Z7169 u64 64) u74 74),Z2239,Z2239⟩,(R u120 Z3292 120)⟩,⟨⟨(R u91 Z535 91),Z4707,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1596 91),Z6022,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7446 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3594⟩,⟨⟨Z739,(R Z5055 u124 124),Z739,Z739⟩,⟨(R u4 Z1838 4),Z6474,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7722 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4182 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1090,(R Z5311 u124 124),Z1090,Z1090⟩,⟨(R u120 Z2066 120),(R Z6937 u16 16),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z3002 57)⟩,⟨⟨Z327,Z4533,Z327,Z327⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5745,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R Z2318 u47 47),Z7229,(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3372⟩,⟨⟨(R Z595 u74 74),(R Z4916 u86 86),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u65 Z1689 65),(R Z6174 u16 16),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2609,(R Z7472 u16 16),Z2609,Z2609⟩,Z3644⟩,⟨⟨(R u78 Z785 78),(R Z5114 u86 86),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u53 Z1885 53),Z6602,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7790 u64 64),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4236,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1157,Z5554,Z1157,Z1157⟩,⟨(R u121 Z2128 121),(R Z7031 u47 47),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z367 68),Z4614,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1476,(R Z5825 u124 124),Z1476,Z1476⟩,⟨Z2356,Z7288,Z2356,Z2356⟩,Z3422⟩,⟨⟨Z644,Z4970,Z644,Z644⟩,⟨Z1761,(R Z6310 u16 16),Z1761,Z1761⟩,⟨Z2666,(R Z7560 u64 64),Z2666,Z2666⟩,Z3721⟩,⟨⟨Z917,(R Z5163 u86 86),Z917,Z917⟩,⟨Z1942,(R Z6670 u64 64),Z1942,Z1942⟩,⟨(R u117 Z2844 117),(R (R Z7841 u47 47) u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩,Z3970⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4066,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R Z5171 u86 86),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1954,(R Z6698 u64 64),Z1954,Z1954⟩,⟨(R u120 Z2890 120),(R Z7848 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R u68 Z171 68),Z4248,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1164,(R Z5563 u124 124),Z1164,Z1164⟩,⟨(R (R u106 Z2183 106) u122 122),(R (R Z7052 u64 64) u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z378 68),Z4626,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1498 u89 89),Z5831,(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R u78 Z2383 78),(R Z7298 u16 16),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3443⟩,⟨⟨(R u78 Z686 78),Z4977,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1779,(R Z6322 u16 16),Z1779,Z1779⟩,⟨Z2680,(R Z7596 u64 64),Z2680,Z2680⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4112 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z5230,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1998 u47 47),(R Z6763 u64 64),(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u120 Z2907 120)⟩,⟨⟨(R u65 Z218 65),(R Z4410 u124 124),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u32 Z1193 32),Z5661,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2224,(R Z7137 u74 74),Z2224,Z2224⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R Z4684 u124 124),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u32 Z1563 32),Z5966,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2448 u112 112),(R Z7414 u16 16),(R Z2448 u112 112),(R Z2448 u112 112)⟩,Z3505⟩,⟨⟨Z719,Z5028,Z719,Z719⟩,⟨Z1817,Z6418,Z1817,Z1817⟩,⟨(R u53 Z2732 53),(R Z7666 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3784⟩⟩,⟨⟨⟨Z88,(R Z4154 u86 86),Z88,Z88⟩,⟨(R u53 Z1036 53),Z5283,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z2026,(R Z6880 u64 64),Z2026,Z2026⟩,(R u121 Z2937 121)⟩,⟨⟨Z303,(R Z4502 u124 124),Z303,Z303⟩,⟨(R u91 Z1374 91),Z5707,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u48 Z2248 48),(R Z7190 u16 16),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3331⟩,⟨⟨(R u4 Z554 4),(R Z4727 u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1607 32),Z6070,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2560,(R Z7454 u16 16),Z2560,Z2560⟩,Z3615⟩,⟨⟨Z745,(R (R Z5070 u86 86) u124 124),Z745,Z745⟩,⟨(R u68 Z1857 68),Z6510,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R Z7753 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4200,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1129,Z5527,Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R Z6970 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3037 121)⟩,⟨⟨Z333,Z4546,Z333,Z333⟩,⟨(R u91 (R u90 Z1422 90) 91),Z5794,(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨Z2328,(R Z7256 u64 64),Z2328,Z2328⟩,Z3382⟩,⟨⟨(R Z621 u14 14),Z4925,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1715,(R Z6232 u64 64),Z1715,Z1715⟩,⟨Z2633,(R (R Z7482 u16 16) u64 64),Z2633,Z2633⟩,Z3682⟩,⟨⟨(R u65 Z840 65),(R Z5136 u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1905 117),Z6622,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2817 53),(R Z7807 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4077,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u91 Z954 91),(R Z5182 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1967,(R (R Z6708 u47 47) u64 64),Z1967,Z1967⟩,(R u120 Z2895 120)⟩,⟨⟨Z175,Z4376,Z175,Z175⟩,⟨Z1172,Z5575,Z1172,Z1172⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R Z7071 u16 16) u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,Z3175⟩,⟨⟨(R u1 Z389 1),Z4632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1504 32),(R Z5854 u124 124),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7340 u47 47),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3462⟩,⟨⟨(R u78 Z693 78),Z4994,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1789,(R (R Z6338 u16 16) u47 47),Z1789,Z1789⟩,⟨(R u120 Z2698 120),(R Z7626 u64 64),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4116,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z5249,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2005,(R (R Z6792 u16 16) u64 64),Z2005,Z2005⟩,(R u120 Z2911 120)⟩,⟨⟨(R Z249 u14 14),Z4418,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u120 Z1218 120),Z5678,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2230,(R (R Z7144 u64 64) u74 74),Z2230,Z2230⟩,Z3243⟩,⟨⟨(R Z514 u27 27),Z4692,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1573,Z5982,Z1573,Z1573⟩,⟨(R Z2452 u112 112),(R Z7424 u16 16),(R Z2452 u112 112),(R Z2452 u112 112)⟩,Z3540⟩,⟨⟨Z732,(R Z5044 u124 124),Z732,Z732⟩,⟨(R u4 Z1827 4),(R Z6438 u47 47),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7681 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4166 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),Z5290,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2030,(R Z6902 u16 16),Z2030,Z2030⟩,(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩,⟨⟨Z309,Z4510,Z309,Z309⟩,⟨(R u91 Z1385 91),(R Z5722 u124 124),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2266 u42 42),(R Z7197 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3341⟩,⟨⟨(R u4 Z566 4),(R Z4904 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z6110 u16 16) u74 74),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2585,(R (R Z7458 u16 16) u47 47),Z2585,Z2585⟩,Z3620⟩,⟨⟨Z750,(R Z5104 u86 86),Z750,Z750⟩,⟨(R u68 Z1863 68),(R Z6566 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2759 53),(R Z7765 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3859⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4221,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1141,Z5533,Z1141,Z1141⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6991 u64 64),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z341 4),Z4590,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1453,Z5806,Z1453,Z1453⟩,⟨Z2344,Z7268,Z2344,Z2344⟩,Z3388⟩,⟨⟨(R u78 Z629 78),Z4931,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1736 u42 42),Z6270,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2645,(R (R Z7488 u16 16) u64 64),Z2645,Z2645⟩,Z3689⟩,⟨⟨Z864,(R Z5143 u86 86),Z864,Z864⟩,⟨(R u117 Z1913 117),(R Z6642 u47 47),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2821 53),(R Z7822 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4086,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z966,(R (R Z5190 u86 86) u124 124),Z966,Z966⟩,⟨Z1973,(R Z6730 u64 64),Z1973,Z1973⟩,(R u120 Z2899 120)⟩,⟨⟨(R u1 Z192 1),Z4387,(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1178,Z5580,Z1178,Z1178⟩,⟨(R Z2212 u47 47),(R (R (R Z7081 u16 16) u64 64) u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u1 Z398 1),Z4643,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u78 Z1536 78),Z5862,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2440,(R Z7369 u64 64),Z2440,Z2440⟩,Z3489⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z5003,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨Z1802,Z6350,Z1802,Z1802⟩,⟨(R Z2716 u124 124),(R Z7642 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4120,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z5256,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2012,Z6823,Z2012,Z2012⟩,(R u57 Z2918 57)⟩,⟨⟨(R Z254 u14 14),Z4480,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u90 Z1325 90),Z5685,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2236,(R (R Z7164 u47 47) u74 74),Z2236,Z2236⟩,Z3259⟩,⟨⟨(R u91 Z529 91),Z4702,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1593,Z6002,Z1593,Z1593⟩,⟨(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R Z7435 u16 16),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2478 u16 16) u47 47) 48) u64 64)⟩,Z3589⟩,⟨⟨Z736,Z5049,Z736,Z736⟩,⟨(R u4 Z1834 4),Z6450,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z7696 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4172 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,Z5305,Z1081,Z1081⟩,⟨(R u120 Z2059 120),(R Z6931 u64 64),(R u120 Z2059 120),(R u120 Z2059 120)⟩,Z2999⟩,⟨⟨Z321,Z4522,Z321,Z321⟩,⟨(R u91 (R Z1389 u89 89) 91),Z5738,(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2295,Z7211,Z2295,Z2295⟩,Z3355⟩,⟨⟨(R u68 Z589 68),(R Z4912 u86 86),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R Z6146 u74 74),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2605,(R Z7466 u16 16),Z2605,Z2605⟩,Z3637⟩,⟨⟨Z755,(R Z5110 u86 86),Z755,Z755⟩,⟨(R u53 Z1877 53),Z6586,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2763 53),(R Z7781 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3863⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4230,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1153,(R Z5539 u124 124),Z1153,Z1153⟩,⟨(R u121 Z2123 121),(R Z7021 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z361 68),Z4604,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1472,(R Z5814 u124 124),Z1472,Z1472⟩,⟨Z2348,(R Z7282 u64 64),Z2348,Z2348⟩,Z3417⟩,⟨⟨(R u78 Z634 78),Z4936,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u106 Z1749 106),(R Z6302 u16 16),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,Z7535,Z2661,Z2661⟩,Z3716⟩,⟨⟨(R u90 Z899 90),(R Z5157 u86 86),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1935,Z6654,Z1935,Z1935⟩,⟨(R u120 (R u117 Z2835 117) 120),(R (R Z7831 u47 47) u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4101,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z978 4),Z5224,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,(R (R Z6747 u64 64) u74 74),Z1977,Z1977⟩,(R u120 Z2903 120)⟩,⟨⟨(R u65 Z208 65),Z4398,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1182,Z5654,Z1182,Z1182⟩,⟨Z2220,(R (R Z7117 u64 64) u74 74),Z2220,Z2220⟩,(R Z3207 u122 122)⟩,⟨⟨(R u65 Z431 65),Z4673,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1556 32),(R Z5895 u16 16),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2444,(R Z7399 u16 16),Z2444,Z2444⟩,Z3498⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z5011,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨Z1813,Z6394,Z1813,Z1813⟩,⟨(R u53 Z2724 53),Z7656,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4142 u86 86),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z5263,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2020,Z6852,Z2020,Z2020⟩,(R u57 Z2927 57)⟩,⟨⟨Z281,Z4492,Z281,Z281⟩,⟨(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),Z5700,(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122)⟩,⟨Z2240,(R (R (R Z7171 u47 47) u64 64) u74 74),Z2240,Z2240⟩,(R (R (R Z3313 u96 96) u112 112) u124 124)⟩,⟨⟨(R u91 Z538 91),Z4708,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u91 Z1597 91),(R Z6026 u64 64),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7447 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3595⟩,⟨⟨Z740,Z5056,Z740,Z740⟩,⟨(R u68 Z1848 68),(R Z6482 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z7729 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4184 u86 86),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1093,Z5312,Z1093,Z1093⟩,⟨(R u120 Z2068 120),(R Z6941 u16 16),(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3010 57)⟩,⟨⟨Z328,Z4534,Z328,Z328⟩,⟨Z1394,(R Z5750 u124 124),Z1394,Z1394⟩,⟨(R Z2319 u47 47),Z7234,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3373⟩,⟨⟨Z599,(R (R Z4918 u86 86) u124 124),Z599,Z599⟩,⟨(R u65 Z1698 65),Z6202,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2610 u122 122),(R (R Z7473 u16 16) u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3645⟩,⟨⟨(R u78 Z786 78),(R Z5129 u86 86),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u53 Z1888 53),Z6606,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2784 117),(R Z7791 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4242 u124 124),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1158,(R Z5556 u124 124),Z1158,Z1158⟩,⟨(R u106 Z2163 106),(R Z7033 u64 64),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z371 68),Z4616,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1487,Z5826,Z1487,Z1487⟩,⟨(R u48 Z2362 48),(R Z7289 u64 64),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3424⟩,⟨⟨Z651,Z4971,Z651,Z651⟩,⟨Z1765,(R Z6312 u16 16),Z1765,Z1765⟩,⟨Z2668,(R Z7563 u64 64),Z2668,Z2668⟩,Z3722⟩,⟨⟨Z924,(R Z5164 u86 86),Z924,Z924⟩,⟨Z1945,(R Z6678 u47 47),Z1945,Z1945⟩,⟨(R u117 Z2845 117),(R Z7842 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R Z4050 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4068,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z942 u27 27),(R Z5178 u86 86),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1957,(R Z6700 u64 64),Z1957,Z1957⟩,⟨(R u120 Z2892 120),(R (R Z7850 u47 47) u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u68 Z172 68),Z4250,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1165,Z5564,Z1165,Z1165⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R Z7064 u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z379 68),Z4628,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1499 u89 89),(R Z5835 u124 124),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u78 Z2384 78),(R (R Z7304 u16 16) u47 47),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3445⟩,⟨⟨(R u78 Z687 78),Z4978,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1782,(R Z6326 u16 16),Z1782,Z1782⟩,⟨Z2681,(R Z7604 u64 64),Z2681,Z2681⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4113,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),(R Z5232 u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z2001 u47 47),(R Z6781 u16 16),(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u120 Z2908 120)⟩,⟨⟨(R u65 Z219 65),(R Z4412 u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),Z5662,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2225,(R Z7139 u74 74),Z2225,Z2225⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z493,Z4686,Z493,Z493⟩,⟨Z1567,(R Z5970 u16 16),Z1567,Z1567⟩,⟨(R Z2449 u112 112),(R (R Z7420 u16 16) u47 47),(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3527⟩,⟨⟨Z722,(R Z5033 u124 124),Z722,Z722⟩,⟨Z1818,Z6422,Z1818,Z1818⟩,⟨(R u53 Z2735 53),(R Z7672 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4156 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z5284,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2027,(R (R Z6882 u47 47) u64 64),Z2027,Z2027⟩,(R u121 Z2939 121)⟩,⟨⟨Z304,(R Z4504 u124 124),Z304,Z304⟩,⟨(R u91 Z1375 91),Z5717,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2249 48),(R Z7191 u16 16),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3335⟩,⟨⟨(R u4 Z555 4),(R Z4728 u124 124),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1608 32),(R Z6090 u47 47),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2576,(R Z7455 u16 16),Z2576,Z2576⟩,Z3616⟩,⟨⟨Z746,(R Z5071 u86 86),Z746,Z746⟩,⟨(R u68 Z1859 68),(R Z6532 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R Z7758 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4206,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1134,(R Z5529 u124 124),Z1134,Z1134⟩,⟨(R u57 Z2100 57),Z6973,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z334,Z4548,Z334,Z334⟩,⟨(R u91 (R u90 Z1423 90) 91),Z5795,(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨Z2330,Z7259,Z2330,Z2330⟩,Z3384⟩,⟨⟨(R u78 Z626 78),Z4926,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1724,(R Z6234 u16 16),Z1724,Z1724⟩,⟨Z2634,(R (R Z7483 u16 16) u47 47),Z2634,Z2634⟩,Z3683⟩,⟨⟨(R u65 Z843 65),(R Z5137 u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1907 117),(R Z6626 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2818 53),(R Z7811 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4078,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R (R Z5184 u86 86) u124 124),Z956,Z956⟩,⟨Z1968,(R Z6710 u64 64),Z1968,Z1968⟩,(R u120 Z2896 120)⟩,⟨⟨(R u1 Z176 1),Z4378,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1175,Z5576,Z1175,Z1175⟩,⟨Z2189,(R (R Z7072 u16 16) u74 74),Z2189,Z2189⟩,(R Z3179 u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4638 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1509,Z5855,Z1509,Z1509⟩,⟨(R u78 Z2394 78),(R Z7342 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3465⟩,⟨⟨(R u78 Z694 78),(R Z4999 u124 124),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1790,(R Z6342 u16 16),Z1790,Z1790⟩,⟨(R u120 Z2699 120),(R Z7629 u64 64),(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4117,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z5250,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,(R Z6805 u64 64),Z2007,Z2007⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z250 u14 14),Z4420,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5679,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2232,(R Z7146 u74 74),Z2232,Z2232⟩,Z3247⟩,⟨⟨Z515,(R Z4698 u124 124),Z515,Z515⟩,⟨(R u91 Z1590 91),Z5986,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u48 Z2465 48),(R Z7425 u16 16),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3543⟩,⟨⟨Z733,Z5045,Z733,Z733⟩,⟨(R u4 Z1828 4),Z6442,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),(R Z7684 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4168 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),Z5291,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u48 Z2032 48),Z6913,(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u57 Z2947 57)⟩,⟨⟨Z310,Z4512,Z310,Z310⟩,⟨(R u91 Z1386 91),Z5723,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2270 106),(R Z7198 u16 16),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3351⟩,⟨⟨(R u68 Z577 68),(R Z4907 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6118 u74 74),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2598,(R Z7459 u16 16),Z2598,Z2598⟩,Z3632⟩,⟨⟨Z752,(R Z5106 u86 86),Z752,Z752⟩,⟨(R u68 Z1864 68),(R Z6568 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2760 53),(R (R Z7767 u47 47) u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3860⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4222,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,Z5534,Z1146,Z1146⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7000 u64 64),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,Z3072⟩,⟨⟨(R u4 Z346 4),Z4592,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1469,(R Z5808 u124 124),Z1469,Z1469⟩,⟨Z2345,Z7274,Z2345,Z2345⟩,Z3412⟩,⟨⟨(R u78 Z631 78),Z4932,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1738 u42 42),(R Z6292 u64 64),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2647,(R Z7500 u64 64),Z2647,Z2647⟩,Z3690⟩,⟨⟨(R Z885 u26 26),(R (R Z5145 u86 86) u124 124),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u117 Z1914 117),Z6646,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2822 53),(R Z7826 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4088,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z970,(R (R Z5191 u86 86) u124 124),Z970,Z970⟩,⟨Z1974,(R (R Z6733 u16 16) u74 74),Z1974,Z1974⟩,(R u120 Z2900 120)⟩,⟨⟨(R u65 Z202 65),Z4388,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1179,(R Z5584 u124 124),Z1179,Z1179⟩,⟨(R Z2215 u47 47),(R Z7091 u74 74),(R Z2215 u47 47),(R Z2215 u47 47)⟩,Z3183⟩,⟨⟨(R u1 Z401 1),Z4644,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R Z5866 u124 124),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,⟨Z2441,(R Z7392 u47 47),Z2441,Z2441⟩,Z3491⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z5004,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨Z1803,Z6354,Z1803,Z1803⟩,⟨(R u53 Z2721 53),(R Z7651 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4124 u86 86),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z5257,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2013,Z6825,Z2013,Z2013⟩,(R u57 Z2921 57)⟩,⟨⟨(R u78 Z263 78),Z4482,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u90 (R (R Z1335 u74 74) u89 89) 90),Z5686,(R u90 (R (R Z1335 u74 74) u89 89) 90),(R u90 (R (R Z1335 u74 74) u89 89) 90)⟩,⟨Z2237,(R (R Z7166 u64 64) u74 74),Z2237,Z2237⟩,Z3260⟩,⟨⟨(R u91 Z531 91),Z4704,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1594,Z6006,Z1594,Z1594⟩,⟨(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R Z7443 u16 16) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64),(R (R u48 (R (R Z2479 u16 16) u47 47) 48) u64 64)⟩,Z3591⟩,⟨⟨Z737,Z5050,Z737,Z737⟩,⟨(R u4 Z1836 4),Z6462,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z7704 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z4178 u86 86) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1087,Z5306,Z1087,Z1087⟩,⟨Z2060,(R Z6934 u16 16),Z2060,Z2060⟩,(R u57 Z3000 57)⟩,⟨⟨Z322,Z4524,Z322,Z322⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5740 u124 124),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2302,(R Z7214 u64 64),Z2302,Z2302⟩,Z3357⟩,⟨⟨(R u68 Z590 68),(R Z4913 u86 86),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1659,(R (R Z6158 u47 47) u74 74),Z1659,Z1659⟩,⟨(R Z2607 u122 122),(R Z7469 u16 16),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3641⟩,⟨⟨Z756,(R (R Z5112 u86 86) u124 124),Z756,Z756⟩,⟨(R u53 Z1879 53),(R Z6597 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7782,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4233,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1155,Z5540,Z1155,Z1155⟩,⟨(R u121 Z2125 121),(R Z7028 u47 47),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u68 Z365 68),(R Z4610 u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1473,(R Z5815 u124 124),Z1473,Z1473⟩,⟨(R u48 Z2350 48),(R Z7286 u64 64),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3418⟩,⟨⟨(R u78 Z635 78),Z4967,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1752 106),(R Z6304 u16 16),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2663,(R Z7551 u64 64),Z2663,Z2663⟩,Z3718⟩,⟨⟨(R u90 Z905 90),(R Z5159 u86 86),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1937,(R Z6662 u47 47),Z1937,Z1937⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7832 u64 64),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4102,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z980 4),Z5226,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1981,Z6756,Z1981,Z1981⟩,(R u120 Z2904 120)⟩,⟨⟨(R u65 Z212 65),Z4400,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1183,Z5655,Z1183,Z1183⟩,⟨Z2221,(R (R Z7127 u64 64) u74 74),Z2221,Z2221⟩,(R Z3209 u122 122)⟩,⟨⟨(R (R Z436 u74 74) u89 89),Z4674,(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R u32 Z1557 32),Z5946,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2445,(R Z7401 u16 16),Z2445,Z2445⟩,Z3500⟩,⟨⟨Z705,Z5021,Z705,Z705⟩,⟨Z1814,(R Z6398 u64 64),Z1814,Z1814⟩,⟨(R u53 Z2725 53),(R Z7659 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4144 u86 86),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1023,Z5266,Z1023,Z1023⟩,⟨Z2021,(R Z6855 u64 64),Z2021,Z2021⟩,(R u57 Z2928 57)⟩,⟨⟨Z295,Z4493,Z295,Z295⟩,⟨(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),Z5701,(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122)⟩,⟨Z2241,(R Z7173 u16 16),Z2241,Z2241⟩,Z3317⟩,⟨⟨Z541,(R Z4722 u124 124),Z541,Z541⟩,⟨(R u91 Z1598 91),(R Z6030 u74 74),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7450 u16 16) u47 47),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3596⟩,⟨⟨Z741,(R Z5059 u86 86),Z741,Z741⟩,⟨(R u68 Z1851 68),Z6486,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R (R Z7731 u47 47) u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4186 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1098,Z5521,Z1098,Z1098⟩,⟨(R u120 Z2072 120),(R Z6942 u16 16),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3011 57)⟩,⟨⟨Z329,Z4536,Z329,Z329⟩,⟨(R u32 Z1412 32),Z5752,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2320,(R Z7235 u47 47),Z2320,Z2320⟩,Z3375⟩,⟨⟨Z615,(R Z4919 u86 86),Z615,Z615⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),(R (R Z7476 u16 16) u47 47),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3647⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5130 u86 86),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u53 Z1891 53),Z6610,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2785 117),(R Z7793 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4243 u124 124),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1160,Z5557,Z1160,Z1160⟩,⟨(R u106 Z2164 106),(R (R Z7035 u47 47) u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z372 68),Z4618,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1495 u89 89),Z5827,(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨(R u106 Z2379 106),(R (R Z7291 u47 47) u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3425⟩,⟨⟨(R u78 Z680 78),Z4973,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1771,(R Z6314 u16 16),Z1771,Z1771⟩,⟨Z2669,(R Z7566 u64 64),Z2669,Z2669⟩,Z3726⟩,⟨⟨Z930,(R Z5166 u86 86),Z930,Z930⟩,⟨Z1948,Z6682,Z1948,Z1948⟩,⟨(R u117 Z2846 117),(R Z7843 u47 47),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R Z4052 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4074,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u91 Z948 91),(R (R Z5180 u86 86) u124 124),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1961,(R Z6702 u47 47),Z1961,Z1961⟩,⟨(R u120 Z2893 120),(R Z7851 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨(R u68 Z173 68),Z4252,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1167,Z5565,Z1167,Z1167⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R Z7067 u64 64) u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z384,Z4629,Z384,Z384⟩,⟨Z1500,(R Z5836 u124 124),Z1500,Z1500⟩,⟨(R u106 Z2391 106),(R (R Z7306 u16 16) u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3446⟩,⟨⟨(R u78 Z688 78),Z4991,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1787,(R Z6330 u16 16),Z1787,Z1787⟩,⟨(R Z2691 u56 56),(R Z7617 u64 64),(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4114,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z5233,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2003 u47 47),(R Z6783 u16 16),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u120 Z2909 120)⟩,⟨⟨Z225,Z4414,Z225,Z225⟩,⟨(R Z1205 u56 56),Z5672,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2226,(R Z7140 u74 74),Z2226,Z2226⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z500,Z4688,Z500,Z500⟩,⟨Z1568,Z5974,Z1568,Z1568⟩,⟨(R Z2450 u112 112),(R (R Z7422 u16 16) u64 64),(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3531⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z5034,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R u4 Z1822 4),Z6426,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z7674,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4158 u86 86),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z5286,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2028,(R Z6897 u74 74),Z2028,Z2028⟩,(R u121 Z2940 121)⟩,⟨⟨Z306,Z4506,Z306,Z306⟩,⟨(R u91 Z1377 91),Z5719,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u48 Z2259 48),(R Z7192 u16 16),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3337⟩,⟨⟨(R u4 Z560 4),Z4730,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1611 32),(R Z6098 u64 64),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2581,(R Z7456 u16 16),Z2581,Z2581⟩,Z3617⟩,⟨⟨Z747,(R Z5072 u86 86),Z747,Z747⟩,⟨(R u68 Z1860 68),Z6538,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R Z7760 u47 47),Z2753,Z2753⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4210,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1135,Z5530,Z1135,Z1135⟩,⟨(R u57 Z2102 57),(R Z6979 u47 47),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z335 4),Z4550,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1447,(R Z5804 u124 124),Z1447,Z1447⟩,⟨Z2334,(R Z7264 u64 64),Z2334,Z2334⟩,Z3385⟩,⟨⟨(R u78 Z627 78),Z4928,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R Z1734 u42 42),Z6262,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2635,(R (R Z7485 u16 16) u64 64),Z2635,Z2635⟩,Z3684⟩,⟨⟨(R u65 Z849 65),(R Z5140 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1909 117),Z6630,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2819 53),(R Z7814 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4079,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u91 Z958 91),(R Z5185 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1971,(R Z6712 u64 64),Z1971,Z1971⟩,(R u120 Z2897 120)⟩,⟨⟨(R u1 Z180 1),Z4380,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1176,(R Z5578 u124 124),Z1176,Z1176⟩,⟨Z2198,(R (R Z7073 u16 16) u74 74),Z2198,Z2198⟩,(R Z3180 u64 64)⟩,⟨⟨(R u1 Z395 1),(R Z4640 u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u32 Z1515 32),Z5856,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2438,(R Z7361 u64 64),Z2438,Z2438⟩,Z3467⟩,⟨⟨(R u78 Z698 78),Z5000,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1796,(R (R Z6346 u16 16) u64 64),Z1796,Z1796⟩,⟨(R u120 Z2704 120),(R (R Z7631 u47 47) u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4118,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),Z5252,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,Z6820,Z2008,Z2008⟩,(R u57 Z2916 57)⟩,⟨⟨Z251,Z4470,Z251,Z251⟩,⟨(R u57 Z1253 57),Z5681,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2233,(R Z7148 u74 74),Z2233,Z2233⟩,Z3257⟩,⟨⟨(R Z517 u27 27),(R Z4700 u124 124),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1591 91),Z5994,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R Z7433 u16 16) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R (R u48 (R Z2475 u47 47) 48) u64 64)⟩,Z3550⟩,⟨⟨Z734,Z5046,Z734,Z734⟩,⟨(R u4 Z1831 4),(R Z6446 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R (R Z7686 u47 47) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4169 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5300 u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u48 Z2035 48),(R Z6916 u64 64),(R u48 Z2035 48),(R u48 Z2035 48)⟩,(R u57 Z2948 57)⟩,⟨⟨Z316,Z4518,Z316,Z316⟩,⟨(R u91 Z1387 91),(R Z5729 u124 124),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2272 106),(R (R Z7199 u16 16) u47 47),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3352⟩,⟨⟨(R u68 Z580 68),(R Z4909 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6138 u74 74),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2599,(R (R Z7460 u16 16) u64 64),Z2599,Z2599⟩,Z3633⟩,⟨⟨Z753,(R Z5107 u86 86),Z753,Z753⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R Z7768 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4223,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1148,Z5536,Z1148,Z1148⟩,⟨(R u121 (R u106 Z2119 106) 121),Z7005,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z347 4),Z4598,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1470,Z5809,Z1470,Z1470⟩,⟨Z2346,(R Z7277 u64 64),Z2346,Z2346⟩,Z3413⟩,⟨⟨(R u78 Z632 78),(R Z4934 u124 124),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u106 Z1743 106),(R Z6294 u16 16),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2649,(R Z7511 u64 64),Z2649,Z2649⟩,Z3691⟩,⟨⟨Z887,(R Z5146 u86 86),Z887,Z887⟩,⟨(R u117 Z1917 117),(R Z6650 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7827 u47 47),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4090,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z973 4),(R Z5192 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1975,(R Z6739 u74 74),Z1975,Z1975⟩,(R u120 Z2901 120)⟩,⟨⟨(R u65 Z206 65),Z4390,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1180,(R Z5585 u124 124),Z1180,Z1180⟩,⟨Z2216,(R (R Z7106 u64 64) u74 74),Z2216,Z2216⟩,Z3200⟩,⟨⟨(R u65 Z424 65),Z4646,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1553,Z5868,Z1553,Z1553⟩,⟨Z2442,(R Z7394 u64 64),Z2442,Z2442⟩,Z3493⟩,⟨⟨(R u78 Z702 78),(R Z5009 u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1805,Z6370,Z1805,Z1805⟩,⟨(R u53 Z2722 53),Z7653,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z5260,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2014,(R Z6828 u64 64),Z2014,Z2014⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z269 78),Z4484,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z5695 u124 124),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2238,(R (R Z7167 u47 47) u74 74),Z2238,Z2238⟩,Z3263⟩,⟨⟨Z532,Z4705,Z532,Z532⟩,⟨Z1595,(R Z6018 u47 47),Z1595,Z1595⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7444 u16 16),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3593⟩,⟨⟨Z738,(R Z5054 u124 124),Z738,Z738⟩,⟨(R u4 Z1837 4),Z6470,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7717 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3809⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4180 u86 86) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1088,(R Z5310 u124 124),Z1088,Z1088⟩,⟨(R u120 Z2062 120),(R Z6936 u16 16),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z3001 57)⟩,⟨⟨Z323,Z4530,Z323,Z323⟩,⟨(R u91 (R Z1391 u89 89) 91),Z5741,(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R Z2316 u47 47),(R Z7226 u64 64),(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3359⟩,⟨⟨(R u68 Z592 68),(R Z4915 u86 86),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u1 Z1663 1),(R (R Z6168 u64 64) u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2608 u122 122),(R (R Z7471 u16 16) u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3642⟩,⟨⟨Z757,(R Z5113 u86 86),Z757,Z757⟩,⟨(R u53 Z1881 53),(R Z6600 u64 64),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7786 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4234,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1156,Z5551,Z1156,Z1156⟩,⟨(R u121 Z2126 121),(R Z7030 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u68 Z366 68),(R Z4612 u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1475,Z5816,Z1475,Z1475⟩,⟨(R u48 Z2351 48),(R Z7287 u47 47),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3420⟩,⟨⟨Z641,Z4968,Z641,Z641⟩,⟨(R u106 Z1755 106),(R Z6306 u16 16),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2665,(R Z7556 u64 64),Z2665,Z2665⟩,Z3719⟩,⟨⟨(R Z913 u86 86),(R (R Z5162 u86 86) u124 124),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1939,Z6666,Z1939,Z1939⟩,⟨(R u117 Z2843 117),(R Z7839 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4104,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z5227,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1984,Z6758,Z1984,Z1984⟩,(R u120 Z2905 120)⟩,⟨⟨(R u65 Z213 65),Z4402,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u32 Z1184 32),Z5657,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2222,(R Z7129 u74 74),Z2222,Z2222⟩,Z3211⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4676,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u32 Z1561 32),(R Z5958 u74 74),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2446,(R Z7402 u16 16),Z2446,Z2446⟩,Z3501⟩,⟨⟨Z716,(R Z5026 u124 124),Z716,Z716⟩,⟨Z1815,Z6402,Z1815,Z1815⟩,⟨(R u53 Z2728 53),Z7661,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4146 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1027 53),Z5277,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2024,(R Z6862 u64 64),Z2024,Z2024⟩,(R u57 Z2929 57)⟩,⟨⟨Z301,Z4494,Z301,Z301⟩,⟨(R u91 Z1372 91),(R Z5705 u124 124),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2242,(R Z7187 u64 64),Z2242,Z2242⟩,Z3323⟩,⟨⟨Z546,(R Z4724 u124 124),Z546,Z546⟩,⟨Z1599,Z6034,Z1599,Z1599⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7452 u16 16) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3613⟩,⟨⟨Z742,(R Z5065 u86 86),Z742,Z742⟩,⟨(R u68 Z1853 68),(R Z6492 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z7740 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4188 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1100,Z5523,Z1100,Z1100⟩,⟨(R Z2078 u112 112),(R (R Z6943 u16 16) u47 47),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3013 57)⟩,⟨⟨Z330,(R Z4542 u124 124),Z330,Z330⟩,⟨(R u32 Z1413 32),Z5791,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R Z2321 u47 47),(R Z7237 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3376⟩,⟨⟨Z619,(R Z4920 u86 86),Z619,Z619⟩,⟨Z1706,Z6210,Z1706,Z1706⟩,⟨Z2613,(R (R Z7478 u16 16) u64 64),Z2613,Z2613⟩,Z3651⟩,⟨⟨Z811,(R Z5132 u86 86),Z811,Z811⟩,⟨(R u117 Z1900 117),Z6614,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2787 117),(R (R Z7795 u47 47) u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4244 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1161,Z5558,Z1161,Z1161⟩,⟨(R u106 Z2167 106),(R Z7036 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z373 68),Z4619,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1496 u89 89),(R Z5829 u124 124),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨(R u106 Z2380 106),(R Z7292 u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3427⟩,⟨⟨(R u78 Z681 78),Z4974,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1773,(R Z6316 u16 16),Z1773,Z1773⟩,⟨Z2670,(R Z7577 u64 64),Z2670,Z2670⟩,Z3729⟩,⟨⟨(R Z938 u27 27),(R (R Z5169 u86 86) u124 124),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1949,(R Z6690 u47 47),Z1949,Z1949⟩,⟨(R u117 Z2847 117),(R Z7845 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩,Z4054⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27582 ok27582)
