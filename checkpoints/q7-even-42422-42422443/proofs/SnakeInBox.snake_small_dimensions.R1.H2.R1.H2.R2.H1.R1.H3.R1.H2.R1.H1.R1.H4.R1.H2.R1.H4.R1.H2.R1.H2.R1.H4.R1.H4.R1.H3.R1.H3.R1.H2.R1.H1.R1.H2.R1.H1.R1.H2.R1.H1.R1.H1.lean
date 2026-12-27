import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s30677 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195229) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 139650191573046) (lf 127005338427555) (lf 127005338427555)) (node (lf 109964384813188) (lf 7010456380421731205134) (lf 109964384813188) (lf 109964384813188)) (node (lf 1958115) (lf 140750105591868) (lf 1958115) (lf 1958115))) (node (node (lf 1812045835) (lf 1035922481221517356) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 139652339056726) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14027415695) (lf 140747421237268) (lf 14027415695) (lf 14027415695)) (lf 9224480056518695862450)) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973740181) (lf 138546787582036) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108004270019068102) (lf 1153025968546758682) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 14093884496544365527102)) (node (node (lf 103364428988556) (lf 8043600166933097791534) (lf 103364428988556) (lf 103364428988556)) (node (lf 94905178115550791936065562) (lf 140749837393976) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690051153) (lf 1153022670817132582) (lf 53332690051153) (lf 53332690051153)) (lf 3277107))) (node (node (node (lf 1204363) (lf 3408231) (lf 1204363) (lf 1204363)) (node (lf 12416524455) (lf 1135007169977974838) (lf 12416524455) (lf 12416524455)) (node (lf 5973286983) (lf 1153018271159943182) (lf 5973286983) (lf 5973286983)) (node (lf 7315693645) (lf 1153035866970128452) (lf 7315693645) (lf 7315693645))) (node (node (lf 11610988683) (lf 963869285229969460) (lf 11610988683) (lf 11610988683)) (node (lf 62125695688749) (lf 983140) (lf 62125695688749) (lf 62125695688749)) (node (lf 12396644407632368042000) (lf 1044923084546768918) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8121147495)) (node (node (lf 963870386017198214) (lf 139647037456468) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638441930775) (lf 1144037459111051360) (lf 34638441930775) (lf 34638441930775)) (node (lf 123709622509769) (lf 7674674284960909033504) (lf 123709622509769) (lf 123709622509769)) (lf 17249042656)) (node (node (lf 6375563279) (lf 981880383795314734) (lf 6375563279) (lf 6375563279)) (node (lf 1423171021246464044) (lf 140751984681048) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 140752589619408) (lf 7674728336952530599984) (lf 140752589619408) (lf 140752589619408)) (lf 3440955))) (node (node (node (lf 122887) (lf 3506547) (lf 122887) (lf 122887)) (node (lf 11611234467) (lf 9371909862027747311674) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 6789077440436839301140) (lf 6107521091) (lf 6107521091)) (node (lf 17114718439) (lf 972891875030270032) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 963872583764852794) (lf 5435957261) (lf 5435957261)) (node (lf 1466419) (lf 112156897607756) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7969849206241004863510) (lf 14698569923) (lf 14698569923)) (lf 66528440164409)) (node (node (lf 14563877015) (lf 1144040757645852679) (lf 14563877015) (lf 14563877015)) (node (lf 135802102669463) (lf 140754333892628) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584816600607743361050) (lf 936836689597956128) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3244301)) (node (node (lf 2886000675) (lf 138550545711156) (lf 2886000675) (lf 2886000675)) (node (lf 69823216705591) (lf 6493974566855176880140) (lf 69823216705591) (lf 69823216705591)) (node (lf 13208400242012121219142) (lf 1153024871048380472) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162439))) (node (node (node (lf 1187975) (lf 3473789) (lf 1187975) (lf 1187975)) (node (lf 103915460059277) (lf 14362001492) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947140) (lf 1044936278552281108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 811091)) (node (node (lf 1812111379) (lf 14630838362) (lf 1812111379) (lf 1812111379)) (node (lf 12282388627) (lf 1144026463994773580) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 6493974574551758274586) (lf 1761367) (lf 1761367)) (lf 14020088513050675347516)) (node (node (lf 14698373275) (lf 123156845821996) (lf 14698373275) (lf 14698373275)) (node (lf 66524279119897) (lf 1022431475763118118) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725718556749) (lf 7231952429390097743908) (lf 68725718556749) (lf 68725718556749)) (lf 3195173)) (node (node (lf 99517413531813) (lf 1144013269855141940) (lf 99517413531813) (lf 99517413531813)) (node (lf 1597507) (lf 936825694615896076) (lf 1597507) (lf 1597507)) (node (lf 893027) (lf 127555697606712) (lf 893027) (lf 893027)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3342687) (lf 155659) (lf 155659)) (node (lf 8486285992611741450374) (lf 963870383869182006) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12027664485213765386246) (lf 6789122473134578204686) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1859787) (lf 1153035866567475262) (lf 1859787) (lf 1859787))) (node (node (lf 11476770955) (lf 837765197128482862) (lf 11476770955) (lf 11476770955)) (node (lf 105015240155279) (lf 14630649946) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040648847) (lf 6789095455934860443670) (lf 16040648847) (lf 16040648847)) (lf 8121131093)) (node (node (lf 12147925139) (lf 112155823800327) (lf 12147925139) (lf 12147925139)) (node (lf 134702591025317) (lf 1008923970986836054) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 140747823874074) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141304358887615)) (node (node (lf 4228128795) (lf 117659421818926) (lf 4228128795) (lf 4228128795)) (node (lf 105015911276699) (lf 127558584074300) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332689952801) (lf 1044953871946547238) (lf 53332689952801) (lf 53332689952801)) (lf 3473717))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 15637749925) (lf 12482936890) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1153024868229808142) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 1153040265016705092) (lf 7315497005) (lf 7315497005))) (node (node (lf 13758734477) (lf 1144013269854748677) (lf 13758734477) (lf 13758734477)) (node (lf 62125695672337) (lf 15436021862) (lf 62125695672337) (lf 62125695672337)) (node (lf 15101206729) (lf 6789194535126662774806) (lf 15101206729) (lf 15101206729)) (lf 8523800663)) (node (node (lf 2214797335) (lf 1135024762768031830) (lf 2214797335) (lf 2214797335)) (node (lf 65424633159703) (lf 1144040757645934694) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866687640) (lf 1153022670414479392) (lf 123159866687640) (lf 123159866687640)) (lf 3293443)) (node (node (lf 6375858199) (lf 8486322028001467220020) (lf 6375858199) (lf 6375858199)) (node (lf 139100906021045) (lf 17180680284) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214162190496) (lf 936845485690978352) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3195197))) (node (node (node (lf 1171591) (lf 3375481) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 1135009369001164858) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 6789122476433113088020) (lf 14698520779) (lf 14698520779)) (node (lf 17114718383) (lf 140751447769168) (lf 17114718383) (lf 17114718383))) (node (node (lf 9731956877) (lf 1135009369000722439) (lf 9731956877) (lf 9731956877)) (node (lf 3959873587) (lf 1135019264605585484) (lf 3959873587) (lf 3959873587)) (node (lf 48933972369477) (lf 882787996511272982) (lf 48933972369477) (lf 48933972369477)) (lf 1693419988264353848)) (node (node (lf 12416458905) (lf 1144052852273938439) (lf 12416458905) (lf 12416458905)) (node (lf 7010591510958326464662) (lf 124804636835862) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 137453651968154) (lf 972865486616985632) (lf 137453651968154) (lf 137453651968154)) (lf 3162383)) (node (node (lf 11476983971) (lf 9298077846437966217268) (lf 11476983971) (lf 11476983971)) (node (lf 4228309039) (lf 1153011673955860492) (lf 4228309039) (lf 4228309039)) (node (lf 135805324288167) (lf 7969876246530466807864) (lf 135805324288167) (lf 135805324288167)) (lf 3457357))) (node (node (node (lf 1187973) (lf 3383707) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 15435874388) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 1044938477575569428) (lf 114912724082829) (lf 114912724082829)) (lf 2023669)) (node (node (lf 3422773267) (lf 819207) (lf 3422773267) (lf 3422773267)) (node (lf 31339638579237) (lf 117655261069396) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232775720983) (lf 720660609083113498) (lf 52232775720983) (lf 52232775720983)) (lf 141304224719037)) (node (node (lf 12684894363) (lf 11543707692) (lf 12684894363) (lf 12684894363)) (node (lf 101717107974297) (lf 140749300326448) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701915) (lf 1044942876695887908) (lf 69825498701915) (lf 69825498701915)) (lf 3326245)) (node (node (lf 810742502202318980) (lf 8043618185729653817398) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 13356277955) (lf 140753058758668) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 1153025970828460092) (lf 909411) (lf 909411)) (lf 3178841)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 9298140897932261146678) (lf 2751782949) (lf 2751782949)) (node (lf 14430036163) (lf 720654012013346830) (lf 14430036163) (lf 14430036163)) (node (lf 1663147) (lf 140750239793214) (lf 1663147) (lf 1663147))) (node (node (lf 13624270987) (lf 95666437783598) (lf 13624270987) (lf 13624270987)) (node (lf 131404458745999) (lf 15033204832) (lf 131404458745999) (lf 131404458745999)) (node (lf 130855844003982) (lf 1044919786011836438) (lf 130855844003982) (lf 130855844003982)) (lf 8389566517)) (node (node (lf 5838921751) (lf 1144026464464650316) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 1144031961552912470) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 66526963769431) (lf 7231862355198526914592) (lf 66526963769431) (lf 66526963769431)) (lf 1153061709118554302)) (node (node (lf 6375612439) (lf 126455514972206) (lf 6375612439) (lf 6375612439)) (node (lf 9224227824150619963546) (lf 140750239850558) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332287299617) (lf 7231952435987167510576) (lf 53332287299617) (lf 53332287299617)) (lf 3424567))) (node (node (node (lf 106501) (lf 3408241) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 12483067962) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 972855591012335630) (lf 14027399365) (lf 14027399365)) (node (lf 138554371571884) (lf 140750642462788) (lf 138554371571884) (lf 138554371571884))) (node (node (lf 11745222795) (lf 12214919222) (lf 11745222795) (lf 11745222795)) (node (lf 97318524526761) (lf 16912449648) (lf 97318524526761) (lf 97318524526761)) (node (lf 1008921229187940496) (lf 792716004097916950) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 7986667575)) (node (node (lf 3825410069) (lf 119855828041818) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730988573316399126) (lf 1022431474018287628) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1794139) (lf 1153024869437767712) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 6509830169) (lf 12080283700) (lf 6509830169) (lf 6509830169)) (node (lf 12685058221) (lf 639588119074684940) (lf 12685058221) (lf 12685058221)) (node (lf 811043) (lf 972874282844225584) (lf 811043) (lf 811043)) (lf 3350935))) (node (node (node (lf 139271) (lf 3473785) (lf 139271) (lf 139271)) (node (lf 33538124898317) (lf 119860458373196) (lf 33538124898317) (lf 33538124898317)) (node (lf 1663115) (lf 7674638249566820237332) (lf 1663115) (lf 1663115)) (node (lf 13577312605488510795824) (lf 140751984640088) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10805715085) (lf 688133) (lf 10805715085) (lf 10805715085)) (node (lf 3959840787) (lf 981896876469731404) (lf 3959840787) (lf 3959840787)) (node (lf 51133264076869) (lf 972859989193064470) (lf 51133264076869) (lf 51133264076869)) (lf 1007707)) (node (node (lf 1269787) (lf 100067101294636) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 1022431474957811738) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555817037) (lf 127554086993952) (lf 53332555817037) (lf 53332555817037)) (lf 3277077)) (node (node (lf 55528894275619) (lf 98963563380788) (lf 55528894275619) (lf 55528894275619)) (node (lf 105015911309487) (lf 792710506539778060) (lf 105015911309487) (lf 105015911309487)) (node (lf 9076843046387410583718) (lf 891813887597920312) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))) (node (node (node (lf 1253521) (lf 3506559) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 17046683732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130305886822541) (lf 1153029266679037972) (lf 130305886822541) (lf 130305886822541)) (lf 2007219)) (node (node (lf 14161191059) (lf 1089648) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 119854284357716) (lf 33538930286629) (lf 33538930286629)) (node (lf 103367511432038939215151126) (lf 792718202986954778) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9445872513900345131196)) (node (node (lf 10805747853) (lf 9298077842039919706156) (lf 10805747853) (lf 10805747853)) (node (lf 833265998702641304) (lf 882806688678707256) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8523620447) (lf 127554355429412) (lf 8523620447) (lf 8523620447)) (lf 3440941)) (node (node (lf 56628540203047) (lf 117659958689846) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 6789077437138304417806) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 1153030368875036732) (lf 811083) (lf 811083)) (lf 3293529)))) (node (node (node (node (lf 1138823) (lf 3457381) (lf 1138823) (lf 1138823)) (node (lf 3825541157) (lf 1035927977907241014) (lf 3825541157) (lf 3825541157)) (node (lf 8486466154191170060422) (lf 7010555459613533536270) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8389533805) (lf 1044943978355015748) (lf 8389533805) (lf 8389533805))) (node (node (lf 1155085) (lf 837768495663366196) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651726) (lf 138553498501216) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192781) (lf 7010483406417541988374) (lf 62128917192781) (lf 62128917192781)) (lf 16980549813)) (node (node (lf 118209782145171) (lf 119855693643860) (lf 118209782145171) (lf 118209782145171)) (node (lf 9002857885867424645268) (lf 9371981937213971415130) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526426865689) (lf 792721501521838112) (lf 66526426865689) (lf 66526426865689)) (lf 17249059068)) (node (node (lf 1812127759) (lf 139649654702126) (lf 1812127759) (lf 1812127759)) (node (lf 33539064504365) (lf 127558584238160) (lf 33539064504365) (lf 33539064504365)) (node (lf 141302345441489) (lf 1153024870511509552) (lf 141302345441489) (lf 141302345441489)) (lf 3277113))) (node (node (node (lf 1155205) (lf 3359091) (lf 1155205) (lf 1155205)) (node (lf 3959808043) (lf 138550948364346) (lf 3959808043) (lf 3959808043)) (node (lf 15638077641) (lf 140747018567694) (lf 15638077641) (lf 15638077641)) (node (lf 7584210991) (lf 108857960136774) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731791) (lf 12482723845) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 139654889193596) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 6107619411) (lf 828744800982728726) (lf 6107619411) (lf 6107619411)) (lf 17114783927)) (node (node (lf 5973155865) (lf 8926462052) (lf 5973155865) (lf 5973155865)) (node (lf 105015777091735) (lf 1022405086275698708) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1044942876427452448) (lf 50033349713947) (lf 50033349713947)) (lf 3293449)) (node (node (lf 15100813457) (lf 12080414772) (lf 15100813457) (lf 15100813457)) (node (lf 1135011022429913260) (lf 7674512144379207122956) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 13134604257418382426180) (lf 127555160752176) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3195205))) (node (node (node (lf 598033) (lf 3375485) (lf 598033) (lf 598033)) (node (lf 33538124849165) (lf 13691125836) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140421) (lf 7231952420594004721684) (lf 51132727140421) (lf 51132727140421)) (lf 958515)) (node (node (lf 14027071633) (lf 14362386518) (lf 14027071633) (lf 14027071633)) (node (lf 12148170915) (lf 9298167931624653324364) (lf 12148170915) (lf 12148170915)) (node (lf 102762974726248130400632900) (lf 140747555438614) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2056411)) (node (node (lf 12550627475) (lf 112161729380396) (lf 12550627475) (lf 12550627475)) (node (lf 66524279136309) (lf 124805307924512) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605901) (lf 140753058922528) (lf 68725718605901) (lf 68725718605901)) (lf 3359007)) (node (node (lf 88253503491431971867082756) (lf 9371909858729212428340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 105015844192430) (lf 1153024868095590412) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108541313192) (lf 972878680890736696) (lf 128108541313192) (lf 128108541313192)) (lf 3391829))) (node (node (node (lf 1646745) (lf 11543814188) (lf 1646745) (lf 1646745)) (node (lf 26941189349415) (lf 126458199326806) (lf 26941189349415) (lf 26941189349415)) (node (lf 1062963875027697804) (lf 1153040261795479572) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 2056403)) (node (node (lf 12013756563) (lf 16912449541) (lf 12013756563) (lf 12013756563)) (node (lf 93091568025198314593337380) (lf 8053882964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441748119) (lf 828747000140202010) (lf 119311441748119) (lf 119311441748119)) (lf 2089087)) (node (node (lf 846764701211852940) (lf 1144008871808729132) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576115739) (lf 101163324899384) (lf 34638576115739) (lf 34638576115739)) (node (lf 8523604055) (lf 1044931881713664038) (lf 8523604055) (lf 8523604055)) (lf 3457327)) (node (node (lf 96218610196643) (lf 126456051843126) (lf 96218610196643) (lf 96218610196643)) (node (lf 55531042054213) (lf 1044917586451677198) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 1153040264479834172) (lf 1958125) (lf 1958125)) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3277149) (lf 155655) (lf 155655)) (node (lf 127005875298467) (lf 918834387595395126) (lf 127005875298467) (lf 127005875298467)) (node (lf 112163408068740) (lf 693632414249074702) (lf 112163408068740) (lf 112163408068740)) (node (lf 2056431) (lf 140753059151932) (lf 2056431) (lf 2056431))) (node (node (lf 5033385995) (lf 94566926385196) (lf 5033385995) (lf 5033385995)) (node (lf 105015240155307) (lf 123159932829786) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040730823) (lf 140753058824212) (lf 16040730823) (lf 16040730823)) (lf 2007157)) (node (node (lf 10182836929063844724740) (lf 17046741118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447589) (lf 981902374027870294) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 1153029267081691162) (lf 972895731106496662) (lf 972895731106496662)) (lf 115457101795695841518534718)) (node (node (lf 103364831641740) (lf 102266258800686) (lf 103364831641740) (lf 103364831641740)) (node (lf 94905178124557991190806554) (lf 1022431477239513148) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690051105) (lf 1153024869840420902) (lf 53332690051105) (lf 53332690051105)) (lf 3309875))) (node (node (node (lf 1335435) (lf 3424615) (lf 1335435) (lf 1335435)) (node (lf 15637749927) (lf 1144014369366933558) (lf 15637749927) (lf 15637749927)) (node (lf 5436416069) (lf 828740402936217614) (lf 5436416069) (lf 5436416069)) (node (lf 7315693613) (lf 972885277826285636) (lf 7315693613) (lf 7315693613))) (node (node (lf 13758472331) (lf 98964972798004) (lf 13758472331) (lf 13758472331)) (node (lf 62125695688745) (lf 16912449636) (lf 62125695688745) (lf 62125695688745)) (node (lf 12396716473473078722576) (lf 1153009475603660822) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 8121147479)) (node (node (lf 963870385950048390) (lf 1008923973201428566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 31339772698647) (lf 1144037459111116896) (lf 31339772698647) (lf 31339772698647)) (node (lf 123709622509721) (lf 7969822190140798730272) (lf 123709622509721) (lf 123709622509721)) (lf 3162371)) (node (node (lf 6375858203) (lf 9371981913024715604014) (lf 6375858203) (lf 6375858203)) (node (lf 1423205656064114732) (lf 140752723837016) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 123709555343520) (lf 882802290162434096) (lf 123709555343520) (lf 123709555343520)) (lf 3473723))) (node (node (node (lf 188423) (lf 3539315) (lf 188423) (lf 188423)) (node (lf 12550774955) (lf 981886980059775034) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 7969669061156398088212) (lf 6107521035) (lf 6107521035)) (node (lf 1958119) (lf 1153040265822011472) (lf 1958119) (lf 1958119))) (node (node (lf 3288604689) (lf 102263507681338) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 1035940071327039564) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 855766398881218582) (lf 14698569875) (lf 14698569875)) (lf 1693419988264583256)) (node (node (lf 10805780629) (lf 1144040758250029158) (lf 10805780629) (lf 10805780629)) (node (lf 105015642841239) (lf 1022413882503069718) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825607806998102042) (lf 936836689732173856) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260685)) (node (node (lf 11208532131) (lf 139650057355316) (lf 11208532131) (lf 11208532131)) (node (lf 4228341807) (lf 7674566187574735667212) (lf 4228341807) (lf 4228341807)) (node (lf 13208400242012121219110) (lf 7969849224932702535736) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3227975))) (node (node (node (lf 1253511) (lf 3506557) (lf 1253511) (lf 1253511)) (node (lf 97318390243469) (lf 14630469716) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 7231970434992514236436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 811059)) (node (node (lf 3422724115) (lf 15033475168) (lf 3422724115) (lf 3422724115)) (node (lf 12550824099) (lf 1135019264605880396) (lf 12550824099) (lf 12550824099)) (node (lf 48934106587207) (lf 6789122479731647971354) (lf 48934106587207) (lf 48934106587207)) (lf 14020088513050675216444)) (node (node (lf 981886983751221386) (lf 11543543852) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11511025036863824265240) (lf 127558583894054) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 12839366271999406669900) (lf 1044936279626022948) (lf 12839366271999406669900) (lf 12839366271999406669900)) (lf 3227941)) (node (node (lf 774711505958748292) (lf 1135006070466281524) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4765294659) (lf 1153035863212032012) (lf 4765294659) (lf 4765294659)) (node (lf 1007725) (lf 140749837140024) (lf 1007725) (lf 1007725)) (lf 3408215)))) (node (node (node (node (lf 286731) (lf 3375457) (lf 286731) (lf 286731)) (node (lf 8486322021408760414342) (lf 9371909859828724056118) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858438) (lf 7010483402019495477262) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1859755) (lf 972881979291402302) (lf 1859755) (lf 1859755))) (node (node (lf 13624254603) (lf 11678031918) (lf 13624254603) (lf 13624254603)) (node (lf 131404458762415) (lf 14630715482) (lf 131404458762415) (lf 131404458762415)) (node (lf 130855844004038) (lf 7010456384819777716246) (lf 130855844004038) (lf 130855844004038)) (lf 8121131061)) (node (node (lf 12147957909) (lf 963882479369502796) (lf 12147957909) (lf 12147957909)) (node (lf 134702591025301) (lf 1035945569556414550) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 127553684357146) (lf 1777753) (lf 1777753)) (lf 1153061709118619886)) (node (node (lf 6375612443) (lf 119858445107246) (lf 6375612443) (lf 6375612443)) (node (lf 105015911211163) (lf 140754334220348) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555800657) (lf 140748629180454) (lf 53332555800657) (lf 53332555800657)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 117660227125306) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 855762000834707470) (lf 14027399367) (lf 14027399367)) (node (lf 16980484301) (lf 107758448508996) (lf 16980484301) (lf 16980484301))) (node (node (lf 7527046280383705464964) (lf 1144013269854748679) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215841098488869093392) (lf 138553901154406) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 15101206673) (lf 7010555464011580047382) (lf 15101206673) (lf 15101206673)) (lf 8523800631)) (node (node (lf 3825410071) (lf 1144031961552699399) (lf 3825410071) (lf 3825410071)) (node (lf 93694038668630720082395158) (lf 1144052852273938544) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311374549144) (lf 7969840204539308245024) (lf 119311374549144) (lf 119311374549144)) (lf 3416479)) (node (node (lf 6375858191) (lf 102266661453876) (lf 6375858191) (lf 6375858191)) (node (lf 12685107373) (lf 17181925468) (lf 12685107373) (lf 12685107373)) (node (lf 827491) (lf 936845485825196080) (lf 827491) (lf 827491)) (lf 3244349))) (node (node (node (lf 1237127) (lf 3408249) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 1144016568390123578) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 7969714097152671875092) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 140753059315792) (lf 1958063) (lf 1958063))) (node (node (lf 10805715087) (lf 1144016568994218042) (lf 10805715087) (lf 10805715087)) (node (lf 3691405347) (lf 8265105227498765598796) (lf 3691405347) (lf 3691405347)) (node (lf 48933972369429) (lf 1153029266813255702) (lf 48933972369429) (lf 48933972369429)) (lf 1693419988130136120)) (node (node (lf 14563942553) (lf 95669054717996) (lf 14563942553) (lf 14563942553)) (node (lf 9076653869361651925158) (lf 127558583762966) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 972865486751203360) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3178773)) (node (node (lf 12013854883) (lf 9371864822732938641460) (lf 12013854883) (lf 12013854883)) (node (lf 69823216672815) (lf 7231916387398939181068) (lf 69823216672815) (lf 69823216672815)) (node (lf 128108608413863) (lf 882806688208945208) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 1253509) (lf 3408255) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 917588) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1153024868632461332) (lf 130306155323589) (lf 130306155323589)) (lf 2056437)) (node (node (lf 10134659219) (lf 15436128358) (lf 10134659219) (lf 10134659219)) (node (lf 31339638579221) (lf 117655797940308) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 1044923084815204378) (lf 48934106488855) (lf 48934106488855)) (lf 141304224653501)) (node (node (lf 10403094669) (lf 138550008840236) (lf 10403094669) (lf 10403094669)) (node (lf 833265998702641304) (lf 140749300523056) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510338139) (lf 972867685774458916) (lf 6510338139) (lf 6510338139)) (lf 3162407)) (node (node (lf 1368103) (lf 837769594302578742) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 5682272792713718054926) (lf 13624713411) (lf 13624713411)) (node (lf 1007727) (lf 7969876248729490063420) (lf 1007727) (lf 1007727)) (lf 3211609)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 9371927874227233570870) (lf 3288670247) (lf 3288670247)) (node (lf 15503777987) (lf 1044923084009897998) (lf 15503777987) (lf 15503777987)) (node (lf 9224444023323630321834) (lf 127556100276286) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11476885643) (lf 981880385204600878) (lf 11476885643) (lf 11476885643)) (node (lf 7010555477762724118670) (lf 126458870415456) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130855843971214) (lf 1153006177068728342) (lf 130855843971214) (lf 130855843971214)) (lf 7852564565)) (node (node (lf 84023517546404981246148614) (lf 1144026464598868044) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9002857885867424759956) (lf 1144031961552978006) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882121) (lf 7010555469509138186272) (lf 66526426882121) (lf 66526426882121)) (lf 1148555360443678910)) (node (node (lf 4228128783) (lf 11677859886) (lf 4228128783) (lf 4228128783)) (node (lf 9224218816401005428890) (lf 127558584139844) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12986944728738600517712) (lf 828759094768107568) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178809))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 126456320278586) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 972855591146553358) (lf 14564270277) (lf 14564270277)) (node (lf 1957999) (lf 140753059217476) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 100064484425782) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526737) (lf 17046683760) (lf 97318524526737) (lf 97318524526737)) (node (lf 1728595) (lf 1153018271696814102) (lf 1728595) (lf 1728595)) (lf 113039213253971785714155574)) (node (node (lf 5972893717) (lf 119855693889626) (lf 5972893717) (lf 5972893717)) (node (lf 105015777091763) (lf 127558583681036) (lf 105015777091763) (lf 105015777091763)) (node (lf 52233044189259) (lf 855771896439357472) (lf 52233044189259) (lf 52233044189259)) (lf 3211529)) (node (node (lf 6509830161) (lf 117659824472116) (lf 6509830161) (lf 6509830161)) (node (lf 139100905971885) (lf 1152999579327774732) (lf 139100905971885) (lf 139100905971885)) (node (lf 1892579) (lf 1153040263674527792) (lf 1892579) (lf 1892579)) (lf 3547567))) (node (node (node (lf 335879) (lf 3506553) (lf 335879) (lf 335879)) (node (lf 33538393350181) (lf 123158993305676) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 792714904452071444) (lf 14698504387) (lf 14698504387)) (node (lf 1657386792527724592) (lf 17180639324) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11879456909) (lf 1089620) (lf 11879456909) (lf 11879456909)) (node (lf 92484965266054652776169490) (lf 9298140910026889052236) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 51133264076821) (lf 1044953870872805398) (lf 51133264076821) (lf 51133264076821)) (lf 1007675)) (node (node (lf 6107127827) (lf 9371765739143089799212) (lf 6107127827) (lf 6107127827)) (node (lf 9076653868811560468630) (lf 124804905287706) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057755) (lf 140748226527264) (lf 68725987057755) (lf 68725987057755)) (lf 3293461)) (node (node (lf 55528357437477) (lf 98964100251700) (lf 55528357437477) (lf 55528357437477)) (node (lf 140200551866551) (lf 1153018271025725452) (lf 140200551866551) (lf 140200551866551)) (node (lf 9076870067985174806694) (lf 7969930289725995352120) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260753))) (node (node (node (lf 1384593) (lf 3539327) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 119861129461846) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1062963875027697860) (lf 936830092528189460) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 2023651)) (node (node (lf 10403111059) (lf 1106032) (lf 10403111059) (lf 10403111059)) (node (lf 33538930286613) (lf 1135026961187029076) (lf 33538930286613) (lf 33538930286613)) (node (lf 103367511405016791359471638) (lf 792718203121172506) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1153060609606975676)) (node (node (lf 12684894357) (lf 981879284283686956) (lf 12684894357) (lf 12684894357)) (node (lf 101717040758936) (lf 1022431476971077688) (lf 101717040758936) (lf 101717040758936)) (node (lf 69825364451415) (lf 127554355445796) (lf 69825364451415) (lf 69825364451415)) (lf 3457325)) (node (node (lf 88858040197222780681601030) (lf 119858981978166) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8338874188302428700867) (lf 7969669057857863204878) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 811051) (lf 1153035866433257532) (lf 811051) (lf 811051)) (lf 3342681)))) (node (node (node (node (lf 1204359) (lf 3506533) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 9371981917422762115126) (lf 3825606697) (lf 3825606697)) (node (lf 1646665) (lf 7674638246268285353998) (lf 1646665) (lf 1646665)) (node (lf 7584194637) (lf 936856480807256132) (lf 7584194637) (lf 7584194637))) (node (node (lf 9887652990688889487364) (lf 12080685108) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8781505959783715618958) (lf 139653010145376) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 62127843418129) (lf 7969714098252183502870) (lf 62127843418129) (lf 62127843418129)) (lf 16913440948)) (node (node (lf 819738705199775878) (lf 8926298196) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499191) (lf 1144034160576168026) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 792721501656055840) (lf 66526963769417) (lf 66526963769417)) (lf 141304291885280)) (node (node (lf 4228079639) (lf 918829987132964910) (lf 4228079639) (lf 4228079639)) (node (lf 68723570860085) (lf 118753900331096) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709622460577) (lf 7969849220534656024624) (lf 123709622460577) (lf 123709622460577)) (lf 3309881))) (node (node (node (lf 1220741) (lf 3391859) (lf 1220741) (lf 1220741)) (node (lf 3154468875) (lf 139650460008506) (lf 3154468875) (lf 3154468875)) (node (lf 15638143177) (lf 127552879050766) (lf 15638143177) (lf 15638143177)) (node (lf 8523735143) (lf 140750776680518) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 12483338298) (lf 5435957263) (lf 5435957263)) (node (lf 97318457409680) (lf 963882476215369804) (lf 97318457409680) (lf 97318457409680)) (node (lf 14698602707) (lf 828744801116946454) (lf 14698602707) (lf 14698602707)) (lf 16577781975)) (node (node (lf 10268893333) (lf 139647037456484) (lf 10268893333) (lf 10268893333)) (node (lf 135802505339063) (lf 1022431474555158548) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357961290) (lf 1153029267484344352) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3326217)) (node (node (lf 123156108083344) (lf 126455917625396) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 666609716973174796) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 140749300285488) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3227973))) (node (node (node (lf 598041) (lf 3391869) (lf 598041) (lf 598041)) (node (lf 90673421238059478307651620) (lf 13691191372) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 7969822183543728963604) (lf 44535388872717) (lf 44535388872717)) (lf 974947)) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 12148170899) (lf 112157703045196) (lf 12148170899) (lf 12148170899)) (node (lf 102762974726248130400632852) (lf 127553415921686) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 2056379)) (node (node (lf 14698111123) (lf 11543412780) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136297) (lf 127558583844896) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332555767885) (lf 7231916400593078714404) (lf 53332555767885) (lf 53332555767885)) (lf 3211553)) (node (node (lf 88255274414891845003001860) (lf 9371927873127721943092) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044470) (lf 1153025967607234572) (lf 139650796044470) (lf 139650796044470)) (node (lf 128108541313192) (lf 1044953873154506808) (lf 128108541313192) (lf 128108541313192)) (lf 3424597))) (node (node (node (lf 1646761) (lf 11543085063) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 14362214486) (lf 26941189349391) (lf 26941189349391)) (node (lf 1062962225558880396) (lf 81370169442324) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1859795)) (node (node (lf 14161240211) (lf 16912523388) (lf 14161240211) (lf 14161240211)) (node (lf 93091568025198314593337364) (lf 126451891093588) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415303) (lf 1153022670011826202) (lf 135804250415303) (lf 135804250415303)) (lf 14093884496544902529118)) (node (node (lf 87971266199692) (lf 1144008871808794668) (lf 87971266199692) (lf 87971266199692)) (node (lf 94905178124558541550665770) (lf 101161714303032) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12913288357932669026390) (lf 1153018272770555942) (lf 12913288357932669026390) (lf 12913288357932669026390)) (lf 3211569)) (node (node (lf 100616656707747) (lf 12214730806) (lf 100616656707747) (lf 100616656707747)) (node (lf 55531042086981) (lf 1153003977508569102) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 103360401997884) (lf 1941731) (lf 1941731)) (lf 3473755))))) (node (node (node (node (node (lf 286727) (lf 3342685) (lf 286727) (lf 286727)) (node (lf 127005875364007) (lf 100063611879478) (lf 127005875364007) (lf 127005875364007)) (node (lf 112163609419908) (lf 1153006176531857422) (lf 112163609419908) (lf 112163609419908)) (node (lf 1958091) (lf 1044942878440718398) (lf 1958091) (lf 1958091))) (node (node (lf 9597722763) (lf 94566926450732) (lf 9597722763) (lf 9597722763)) (node (lf 105015240155303) (lf 14630551642) (lf 105015240155303) (lf 105015240155303)) (node (lf 14027382927) (lf 5903651740395191353366) (lf 14027382927) (lf 14027382927)) (lf 8389599349)) (node (node (lf 10182981044251920580612) (lf 17046683655) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 134702859493557) (lf 981902374564741206) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004270019068054) (lf 84668704325658) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 141304358953199)) (node (node (lf 2214813719) (lf 112161863598126) (lf 2214813719) (lf 2214813719)) (node (lf 105016045559979) (lf 972880880249536572) (lf 105016045559979) (lf 105016045559979)) (node (lf 53332690018385) (lf 882796792604295206) (lf 53332690018385) (lf 53332690018385)) (lf 3375413))) (node (node (node (lf 1597579) (lf 3457383) (lf 1597579) (lf 1597579)) (node (lf 11879653541) (lf 9372080996614564446262) (lf 11879653541) (lf 11879653541)) (node (lf 5973286981) (lf 828740403070435342) (lf 5973286981) (lf 5973286981)) (node (lf 8389501005) (lf 972885277960503364) (lf 8389501005) (lf 8389501005))) (node (node (lf 11611021453) (lf 1035926879268028468) (lf 11611021453) (lf 11611021453)) (node (lf 62125695688721) (lf 17046683748) (lf 62125695688721) (lf 62125695688721)) (node (lf 14027432137) (lf 7305658333195195957270) (lf 14027432137) (lf 14027432137)) (lf 8121147447)) (node (node (lf 1253401) (lf 117656670470230) (lf 1253401) (lf 1253401)) (node (lf 30239992635415) (lf 126451891093604) (lf 30239992635415) (lf 30239992635415)) (node (lf 123159866687688) (lf 828750298675085344) (lf 123159866687688) (lf 123159866687688)) (lf 3227907)) (node (node (lf 4228046863) (lf 100067638165556) (lf 4228046863) (lf 4228046863)) (node (lf 103916399665325) (lf 15234482268) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589619360) (lf 1153029268558086192) (lf 140752589619360) (lf 140752589619360)) (lf 3506491))) (node (node (node (lf 319495) (lf 3252619) (lf 319495) (lf 319495)) (node (lf 11745452195) (lf 981886980865081402) (lf 11745452195) (lf 11745452195)) (node (lf 1679563) (lf 1153003977911222292) (lf 1679563) (lf 1679563)) (node (lf 16040911023) (lf 114355518275664) (lf 16040911023) (lf 16040911023))) (node (node (lf 5436088337) (lf 102263507779642) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 112157702914124) (lf 3959857203) (lf 3959857203)) (node (lf 981902380672499858) (lf 1044939577221431318) (lf 981902380672499858) (lf 981902380672499858)) (lf 1693419988264583224)) (node (node (lf 12416393365) (lf 139646433361927) (lf 12416393365) (lf 12416393365)) (node (lf 105015642742935) (lf 1022420479572934678) (lf 105015642742935) (lf 105015642742935)) (node (lf 137453652033738) (lf 1044949473497317408) (lf 137453652033738) (lf 137453652033738)) (lf 3293453)) (node (node (lf 11476967587) (lf 8265060178308352278580) (lf 11476967587) (lf 11476967587)) (node (lf 69823216705583) (lf 1044923083875680268) (lf 69823216705583) (lf 69823216705583)) (node (lf 13208400238163494748198) (lf 855785090444673080) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3342663))) (node (node (node (lf 1384583) (lf 3539325) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 15033172052) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939107644646129676) (lf 7969840197942238478356) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 679987)) (node (node (lf 5570207763) (lf 15033491552) (lf 5570207763) (lf 5570207763)) (node (lf 12550824083) (lf 981902372551442516) (lf 12550824083) (lf 12550824083)) (node (lf 52232775721031) (lf 7010483408616565243930) (lf 52232775721031) (lf 52232775721031)) (lf 14020088513050138345532)) (node (node (lf 10805797013) (lf 126455380754476) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 124806381682736) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12839492374438441861204) (lf 1153024869706203172) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 3260709)) (node (node (lf 810740302977712260) (lf 1144013269855240244) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5033730115) (lf 76972122931212) (lf 5033730115) (lf 5033730115)) (node (lf 893003) (lf 140749837156408) (lf 893003) (lf 893003)) (lf 3424599)))) (node (node (node (node (lf 548875) (lf 3408225) (lf 548875) (lf 548875)) (node (lf 8486322024707362447494) (lf 981884781841825846) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 14430052551) (lf 7969714093854136991758) (lf 14430052551) (lf 14430052551)) (node (lf 2056395) (lf 972881979425620030) (lf 2056395) (lf 2056395))) (node (node (lf 10403045515) (lf 11677319175) (lf 10403045515) (lf 10403045515)) (node (lf 105015105904783) (lf 138553095848026) (lf 105015105904783) (lf 105015105904783)) (node (lf 114362766901390) (lf 693636812161368086) (lf 114362766901390) (lf 114362766901390)) (lf 8389566565)) (node (node (lf 810731505810817156) (lf 1135019265209892940) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 9371981935014948159574) (lf 103915996881045) (lf 103915996881045)) (node (lf 53332287348821) (lf 140747823890458) (lf 53332287348821) (lf 53332287348821)) (lf 9445881521099734106302)) (node (node (lf 2214780943) (lf 123156980039726) (lf 2214780943) (lf 2214780943)) (node (lf 9224227824150620029098) (lf 1022431477373730878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800609) (lf 127554489663526) (lf 53332555800609) (lf 53332555800609)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 119859250413626) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1153025967741452302) (lf 14564270279) (lf 14564270279)) (node (lf 16980484269) (lf 140750642446404) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 837769595174993974) (lf 1171471) (lf 1171471)) (node (lf 11216124826914795094032) (lf 139653412798566) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 123709085556937) (lf 7674638250666331865110) (lf 123709085556937) (lf 123709085556937)) (lf 7986798679)) (node (node (lf 5972893719) (lf 119855827943514) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730989123407855654) (lf 1144052852273938552) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1008925627905540248) (lf 846764697050382368) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3514795)) (node (node (lf 10551960982613844475918) (lf 8043618184630142189620) (lf 10551960982613844475918) (lf 10551960982613844475918)) (node (lf 139100906021037) (lf 15571116126) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 1153035865627951152) (lf 843875) (lf 843875)) (lf 3277117))) (node (node (node (lf 1368199) (lf 3424633) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 13690896460) (lf 1417261) (lf 1417261)) (node (lf 1663171) (lf 1044923084412551188) (lf 1663171) (lf 1663171)) (node (lf 1657386792662171728) (lf 118753564786776) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11879456911) (lf 13691297868) (lf 11879456911) (lf 11879456911)) (node (lf 3691405331) (lf 8265123241897275113548) (lf 3691405331) (lf 3691405331)) (node (lf 51132995625029) (lf 891795195900248086) (lf 51132995625029) (lf 51132995625029)) (lf 1024123)) (node (node (lf 14564139161) (lf 783720898799976492) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651925142) (lf 1022413882771505178) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126020317460381850) (lf 1153040262600785952) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3195157)) (node (node (lf 8338730055520019054755) (lf 963869282075836468) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8523341879) (lf 7674638245168773726220) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394310) (lf 1153029269094957112) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3178833))) (node (node (node (lf 1384581) (lf 3441023) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 983124) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1153025968144105492) (lf 114912724033677) (lf 114912724033677)) (lf 2007267)) (node (node (lf 10403094675) (lf 15435874311) (lf 10403094675) (lf 10403094675)) (node (lf 33538661834773) (lf 1135024762163740756) (lf 33538661834773) (lf 33538661834773)) (node (lf 52232641372183) (lf 1153009475872096282) (lf 52232641372183) (lf 52232641372183)) (lf 139104664527037)) (node (node (lf 12684845205) (lf 139649520484396) (lf 12684845205) (lf 12684845205)) (node (lf 101717040857256) (lf 140754334122032) (lf 101717040857256) (lf 101717040857256)) (node (lf 69825498701911) (lf 1044953871812329508) (lf 69825498701911) (lf 69825498701911)) (lf 3309863)) (node (node (lf 30239321546787) (lf 112162400469046) (lf 30239321546787) (lf 30239321546787)) (node (lf 14161584323) (lf 5903633721598635327502) (lf 14161584323) (lf 14161584323)) (node (lf 909387) (lf 882808887232200764) (lf 909387) (lf 909387)) (lf 3227993)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 3825541159) (lf 9298167919530025418806) (lf 3825541159) (lf 3825541159)) (node (lf 127008023044291) (lf 1153009475066789902) (lf 127008023044291) (lf 127008023044291)) (node (lf 1941613) (lf 140750239809598) (lf 1941613) (lf 1941613))) (node (node (lf 13624369291) (lf 1144009971319816199) (lf 13624369291) (lf 13624369291)) (node (lf 8781505959783715651750) (lf 15033303136) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130855441318030) (lf 6493974572352735019030) (lf 130855441318030) (lf 130855441318030)) (lf 7852564533)) (node (node (lf 118207768879251) (lf 117656670355540) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 9298167939321234718810) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 7674638256163890004000) (lf 66526963769429) (lf 66526963769429)) (lf 141304359002337)) (node (node (lf 6375612431) (lf 11677925422) (lf 6375612431) (lf 6375612431)) (node (lf 9224227823600260169882) (lf 140754334285892) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600517664) (lf 1044936280431329328) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211577))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 3020251171) (lf 12483166266) (lf 3020251171) (lf 3020251171)) (node (lf 15638012101) (lf 78071634558990) (lf 15638012101) (lf 15638012101)) (node (lf 7584211047) (lf 1044949476047454278) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 100064484524086) (lf 1187857) (lf 1187857)) (node (lf 797232803100295312) (lf 16912449656) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 5839167571) (lf 7305739397988488773654) (lf 5839167571) (lf 5839167571)) (lf 17114783975)) (node (node (lf 3825475609) (lf 119855828107354) (lf 3825475609) (lf 3825475609)) (node (lf 101717107957911) (lf 1022431474152505358) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 1044939577892519968) (lf 52233044189211) (lf 52233044189211)) (lf 3227913)) (node (node (lf 1297089471455625232) (lf 119858847760436) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 16980091061) (lf 6051198665889813790732) (lf 16980091061) (lf 16980091061)) (node (lf 1859779) (lf 96763332231216) (lf 1859779) (lf 1859779)) (lf 3359043))) (node (node (node (lf 204817) (lf 3187075) (lf 204817) (lf 204817)) (node (lf 26941055082509) (lf 13691027532) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 792714904586289172) (lf 14698504331) (lf 14698504331)) (node (lf 974965) (lf 17181769820) (lf 974965) (lf 974965))) (node (node (lf 14026940557) (lf 688135) (lf 14026940557) (lf 14026940557)) (node (lf 12282405043) (lf 9371927886321861476428) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 82469681070102) (lf 48933972254741) (lf 48933972254741)) (lf 2072827)) (node (node (lf 6107127819) (lf 102266124582956) (lf 6107127819) (lf 6107127819)) (node (lf 1515577) (lf 127558583795738) (lf 1515577) (lf 1515577)) (node (lf 51133398294605) (lf 127554087010336) (lf 51133398294605) (lf 51133398294605)) (lf 3326229)) (node (node (lf 55528894308389) (lf 1144013269855010868) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866543) (lf 7231952416195958210572) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638249672) (lf 936849883871707192) (lf 15638249672) (lf 15638249672)) (lf 3342673))) (node (node (node (lf 1646737) (lf 100064484048903) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 123159664394326) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 936861435992506508) (lf 936830092662407188) (lf 936861435992506508) (lf 936861435992506508)) (lf 2023635)) (node (node (lf 12013723795) (lf 1089656) (lf 12013723795) (lf 12013723795)) (node (lf 31339638464533) (lf 123153356161108) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038389123694614) (lf 1153018271965249562) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1153060609606910140)) (node (node (lf 12684894349) (lf 1144008871808630828) (lf 12684894349) (lf 12684894349)) (node (lf 101716906541208) (lf 972878681226281016) (lf 101716906541208) (lf 101716906541208)) (node (lf 6376087639) (lf 140748494979108) (lf 6376087639) (lf 6376087639)) (lf 3522861)) (node (node (lf 88859811120682653817520134) (lf 123157516910646) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 675618015605342222) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 972880879779774524) (lf 614443) (lf 614443)) (lf 3359067)))) (node (node (node (node (lf 1335431) (lf 3539301) (lf 1335431) (lf 1335431)) (node (lf 11342766245) (lf 100063612108854) (lf 11342766245) (lf 11342766245)) (node (lf 4899528773) (lf 792711605917188110) (lf 4899528773) (lf 4899528773)) (node (lf 7584194605) (lf 936856480941473860) (lf 7584194605) (lf 7584194605))) (node (node (lf 9887797105876965343236) (lf 12080021511) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8781505959233624260750) (lf 15435874404) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 720658409925640214) (lf 62128917192777) (lf 62128917192777)) (lf 2023543)) (node (node (lf 963853893275631750) (lf 8926462036) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638441930803) (lf 1135026961187274842) (lf 34638441930803) (lf 34638441930803)) (node (lf 103971162662587912732344344) (lf 1044931881311010848) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 141304291885280)) (node (node (lf 6375563287) (lf 963865985285799982) (lf 6375563287) (lf 6375563287)) (node (lf 68723570860077) (lf 118753900347480) (lf 68723570860077) (lf 68723570860077)) (node (lf 141302345441441) (lf 1044939578966261808) (lf 141302345441441) (lf 141302345441441)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3424627) (lf 1351813) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 9298077849736501100602) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1663051) (lf 140747018584078) (lf 1663051) (lf 1663051)) (node (lf 7449927727) (lf 140753059233862) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 12482723847) (lf 2214731789) (lf 2214731789)) (node (lf 97318457376912) (lf 981896874993287244) (lf 97318457376912) (lf 97318457376912)) (node (lf 14430134467) (lf 1153022669743390742) (lf 14430134467) (lf 14430134467)) (lf 16577781943)) (node (node (lf 10805780631) (lf 1135033558861054054) (lf 10805780631) (lf 10805780631)) (node (lf 101717107859607) (lf 1022435872601735188) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357961242) (lf 1044943975939096608) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178765)) (node (node (lf 2617548835) (lf 12080513076) (lf 2617548835) (lf 2617548835)) (node (lf 34638576148527) (lf 1153002877862707212) (lf 34638576148527) (lf 34638576148527)) (node (lf 107598678076771388835266596) (lf 140753059053616) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260741))) (node (node (node (lf 598057) (lf 3416479) (lf 598057) (lf 598057)) (node (lf 90673421238057828838834188) (lf 138552156323916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 51132727140365) (lf 828743701471100948) (lf 51132727140365) (lf 51132727140365)) (lf 974931)) (node (node (lf 1204243) (lf 14630821978) (lf 1204243) (lf 1204243)) (node (lf 12550856883) (lf 9371981929517390020684) (lf 12550856883) (lf 12550856883)) (node (lf 102762974726246480931749908) (lf 140747555454998) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2072701)) (node (node (lf 12550627467) (lf 117659287601196) (lf 12550627467) (lf 12550627467)) (node (lf 66524279136281) (lf 1022431475628900388) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725987057749) (lf 1044931881579446308) (lf 68725987057749) (lf 68725987057749)) (lf 3244321)) (node (node (lf 95119098552483) (lf 98963563511860) (lf 95119098552483) (lf 95119098552483)) (node (lf 139650796044462) (lf 882782499087351820) (lf 139650796044462) (lf 139650796044462)) (node (lf 15638003880) (lf 1153040264211398712) (lf 15638003880) (lf 15638003880)) (lf 3473749))) (node (node (node (lf 7379454317793767374980) (lf 11543830572) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 26941189316623) (lf 14362280022) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027648652) (lf 127553281687572) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025196665124454420) (lf 8053981268) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 119311441649815) (lf 1153024869035114522) (lf 119311441649815) (lf 119311441649815)) (lf 14093884496544902529086)) (node (node (lf 103364831690900) (lf 98967723868206) (lf 103364831690900) (lf 103364831690900)) (node (lf 94905178124558541550665754) (lf 127558584041528) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843297) (lf 7010591501604692099110) (lf 1843297) (lf 1843297)) (lf 3244337)) (node (node (lf 127005875314855) (lf 12214796342) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926090784102505085681668) (lf 5903651735997144842254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 127555966042172) (lf 1941707) (lf 1941707)) (lf 3490139))))) (node (node (node (node (node (lf 548871) (lf 3318163) (lf 548871) (lf 548871)) (node (lf 6715398561535624495238) (lf 8486466144289054965814) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630279) (lf 6493974567954688507918) (lf 1630279) (lf 1630279)) (node (lf 1958059) (lf 1153029269497610302) (lf 1958059) (lf 1958059))) (node (node (lf 10403029131) (lf 819750798618968110) (lf 10403029131) (lf 10403029131)) (node (lf 97318524477583) (lf 126458467762266) (lf 97318524477583) (lf 97318524477583)) (node (lf 13624729743) (lf 6493947550754970746902) (lf 13624729743) (lf 13624729743)) (lf 8121131109)) (node (node (lf 10182981059645284720644) (lf 17046757502) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973625493) (lf 9371927891819419615318) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 127553684340762) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 141304358953151)) (node (node (lf 2214813711) (lf 11677630510) (lf 2214813711) (lf 2214813711)) (node (lf 105016045559963) (lf 124807186989116) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690018337) (lf 1044943976341749798) (lf 53332690018337) (lf 53332690018337)) (lf 3424565))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 12416524453) (lf 112162668904506) (lf 12416524453) (lf 12416524453)) (node (lf 5973352521) (lf 1153022669206519822) (lf 5973352521) (lf 5973352521)) (node (lf 8389500973) (lf 1044953873959813188) (lf 8389500973) (lf 8389500973))) (node (node (lf 13758505101) (lf 98964972961844) (lf 13758505101) (lf 13758505101)) (node (lf 62125695672361) (lf 15435956326) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101206733) (lf 747680007824130070) (lf 15101206733) (lf 15101206733)) (lf 8523800679)) (node (node (lf 1677910037) (lf 117656670634070) (lf 1677910037) (lf 1677910037)) (node (lf 34638307581975) (lf 139646433427556) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008925627905540248) (lf 1044936279357587488) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260675)) (node (node (lf 6375530511) (lf 8043600170231632674868) (lf 6375530511) (lf 6375530511)) (node (lf 12685107381) (lf 15571116124) (lf 12685107381) (lf 12685107381)) (node (lf 140752589553824) (lf 1153030368069730352) (lf 140752589553824) (lf 140752589553824)) (lf 3522875))) (node (node (node (lf 581639) (lf 3309943) (lf 581639) (lf 581639)) (node (lf 12550791339) (lf 9371981919621785370682) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 1153006176934510612) (lf 13758980291) (lf 13758980291)) (node (lf 2089199) (lf 140751447752784) (lf 2089199) (lf 2089199))) (node (node (lf 5436219409) (lf 1135009369000722437) (lf 5436219409) (lf 5436219409)) (node (lf 3557187619) (lf 112158239785036) (lf 3557187619) (lf 3557187619)) (node (lf 51133264076883) (lf 1153025968278323222) (lf 51133264076883) (lf 51133264076883)) (lf 13872496543863466033208)) (node (node (lf 14563877013) (lf 139647037456496) (lf 14563877013) (lf 14563877013)) (node (lf 135802505322647) (lf 1022431474689376278) (lf 135802505322647) (lf 135802505322647)) (node (lf 137453652033690) (lf 1153035864554209312) (lf 137453652033690) (lf 137453652033690)) (lf 3326221)) (node (node (lf 12013838499) (lf 918833287546896436) (lf 12013838499) (lf 12013838499)) (node (lf 8523341883) (lf 1153009474932572172) (lf 8523341883) (lf 8523341883)) (node (lf 108203214782563297027211302) (lf 1153025970560024632) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375437))) (node (node (node (lf 1646727) (lf 3359103) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 819284) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 846758099980615700) (lf 114912724082885) (lf 114912724082885)) (lf 111830139851395718072385586)) (node (node (lf 3422740499) (lf 1089636) (lf 3422740499) (lf 3422740499)) (node (lf 1482805) (lf 1035945568885194836) (lf 1482805) (lf 1482805)) (node (lf 65427317923927) (lf 720660608948895770) (lf 65427317923927) (lf 65427317923927)) (lf 114852565098911132447113276)) (node (node (lf 10805797005) (lf 11543642156) (lf 10805797005) (lf 10805797005)) (node (lf 101717107974313) (lf 127558583975984) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332690034775) (lf 882795693092667428) (lf 53332690034775) (lf 53332690034775)) (lf 3309861)) (node (node (lf 810742502000967812) (lf 102266795671606) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97322144410151951708749891) (lf 140746884349964) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 892971) (lf 140753059119160) (lf 892971) (lf 892971)) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3490145) (lf 286739) (lf 286739)) (node (lf 1384489) (lf 981884782378696758) (lf 1384489) (lf 1384489)) (node (lf 15503794375) (lf 720654011879129102) (lf 15503794375) (lf 15503794375)) (node (lf 2056363) (lf 1153040264614051902) (lf 2056363) (lf 2056363))) (node (node (lf 11476787339) (lf 11678048302) (lf 11476787339) (lf 11476787339)) (node (lf 105015105872015) (lf 139652607492186) (lf 105015105872015) (lf 105015105872015)) (node (lf 1071971074081079438) (lf 693636812295585814) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 8389566549)) (node (node (lf 1237015) (lf 1135019265344110668) (lf 1237015) (lf 1237015)) (node (lf 6936804533563976614036) (lf 117655798153302) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 66526426882133) (lf 140753058873370) (lf 66526426882133) (lf 66526426882133)) (lf 1153061709118619838)) (node (node (lf 4228128791) (lf 11677761582) (lf 4228128791) (lf 4228128791)) (node (lf 9224227824150620029082) (lf 124807321206846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332555735073) (lf 140753058971686) (lf 53332555735073) (lf 53332555735073)) (lf 3408183))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 15637881001) (lf 123157785346106) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 882783598464761870) (lf 15638012103) (lf 15638012103)) (node (lf 15906480301) (lf 127556502929476) (lf 15906480301) (lf 15906480301))) (node (node (lf 9961448974183116652550) (lf 12214902838) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 11216124826914660876304) (lf 983152) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 123709085556881) (lf 792716003963699222) (lf 123709085556881) (lf 123709085556881)) (lf 7986798647)) (node (node (lf 2214797333) (lf 119855693824090) (lf 2214797333) (lf 2214797333)) (node (lf 93696104730989123407855638) (lf 1022413881831981068) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866572952) (lf 846764697184600096) (lf 123159866572952) (lf 123159866572952)) (lf 3383707)) (node (node (lf 1318945) (lf 112162266251316) (lf 1318945) (lf 1318945)) (node (lf 16980091067) (lf 17181769955) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 972874282710007856) (lf 811075) (lf 811075)) (lf 3309885))) (node (node (node (lf 1630343) (lf 3449251) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 117661435084876) (lf 26941055131661) (lf 26941055131661)) (node (lf 1794251) (lf 1153012774004375572) (lf 1794251) (lf 1794251)) (node (lf 1657386792662171696) (lf 140751984623704) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14026940559) (lf 13691314252) (lf 14026940559) (lf 14026940559)) (node (lf 3959840803) (lf 8486484170782192386124) (lf 3959840803) (lf 3959840803)) (node (lf 46734814781461) (lf 972859989058846742) (lf 46734814781461) (lf 46734814781461)) (lf 1040507)) (node (node (lf 7969822190145161576596) (lf 98967589650476) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9076626847213796245654) (lf 1022420479841370138) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555817045) (lf 87967239208992) (lf 53332555817045) (lf 53332555817045)) (lf 3227925)) (node (node (lf 1351717) (lf 98962758074420) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 792710506405560332) (lf 8523341871) (lf 8523341871)) (node (lf 9076870068535266394278) (lf 7969885253729721565240) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211601))) (node (node (node (lf 1646725) (lf 3473791) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 16912449620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306155323533) (lf 882786897133862932) (lf 130306155323533) (lf 130306155323533)) (lf 2007251)) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 29140480991253) (lf 1008926169741606996) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215151174) (lf 6789194537325686030362) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606975724)) (node (node (lf 12684845197) (lf 918828889500385324) (lf 12684845197) (lf 12684845197)) (node (lf 101717040857240) (lf 855785090914435128) (lf 101717040857240) (lf 101717040857240)) (node (lf 6510338135) (lf 90166262464548) (lf 6510338135) (lf 6510338135)) (lf 3162411)) (node (node (lf 56628003282983) (lf 12214501430) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624729795) (lf 6493929531958414721038) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 1153029269363392572) (lf 909355) (lf 909355)) (lf 3277145)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 1035927977370370102) (lf 3288670245) (lf 3288670245)) (node (lf 15503909063) (lf 6789194530728616263694) (lf 15503909063) (lf 15503909063)) (node (lf 7584194661) (lf 140753059168318) (lf 7584194661) (lf 7584194661))) (node (node (lf 7453250302387237781643) (lf 819754097153851444) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781442908838841073806) (lf 15033368672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1712209) (lf 6789122477532624715798) (lf 1712209) (lf 1712209)) (lf 7852433461)) (node (node (lf 118209782161559) (lf 117656804573268) (lf 118209782161559) (lf 118209782161559)) (node (lf 9002857884217955877012) (lf 9298194960918998990938) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526426865737) (lf 7969786161343779700768) (lf 66526426865737) (lf 66526426865737)) (lf 141304291885280)) (node (node (lf 6375858209) (lf 138550143057966) (lf 6375858209) (lf 6375858209)) (node (lf 1548349) (lf 127558584156230) (lf 1548349) (lf 1548349)) (node (lf 12986944728738600452128) (lf 1153022671488221232) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3227961))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 3959791659) (lf 12483231802) (lf 3959791659) (lf 3959791659)) (node (lf 14564335817) (lf 127552879034382) (lf 14564335817) (lf 14564335817)) (node (lf 8523751535) (lf 1153040265150922822) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 1144014369366392839) (lf 1140973581) (lf 1140973581)) (node (lf 97318457409704) (lf 17046683768) (lf 97318457409704) (lf 97318457409704)) (node (lf 6107603027) (lf 7969822184643240591382) (lf 6107603027) (lf 6107603027)) (lf 17114783959)) (node (node (lf 5972959257) (lf 1144034161180262490) (lf 5972959257) (lf 5972959257)) (node (lf 105015777091751) (lf 127558583697422) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133398278219) (lf 1153025968949411872) (lf 51133398278219) (lf 51133398278219)) (lf 3260681)) (node (node (lf 15100813465) (lf 123157382692916) (lf 15100813465) (lf 15100813465)) (node (lf 16980091053) (lf 6493920523659648335884) (lf 16980091053) (lf 16980091053)) (node (lf 1859747) (lf 140749300269104) (lf 1859747) (lf 1859747)) (lf 3490115))) (node (node (node (lf 335889) (lf 3219847) (lf 335889) (lf 335889)) (node (lf 33538393350157) (lf 126457528238156) (lf 33538393350157) (lf 33538393350157)) (node (lf 1679437) (lf 1153018271562596372) (lf 1679437) (lf 1679437)) (node (lf 958547) (lf 17181769822) (lf 958547) (lf 958547))) (node (node (lf 11879587985) (lf 1106004) (lf 11879587985) (lf 11879587985)) (node (lf 12550840499) (lf 1008918473428697164) (lf 12550840499) (lf 12550840499)) (node (lf 51132995510293) (lf 127553415905302) (lf 51132995510293) (lf 51132995510293)) (lf 2089211)) (node (node (lf 6107389979) (lf 8043618180232095678508) (lf 6107389979) (lf 6107389979)) (node (lf 31339772813353) (lf 1022435873407041568) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718605909) (lf 140748226543648) (lf 68725718605909) (lf 68725718605909)) (lf 3162391)) (node (node (lf 55528894341157) (lf 8043744285419708792884) (lf 55528894341157) (lf 55528894341157)) (node (lf 140200551833775) (lf 1153022669072302092) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638249640) (lf 972878680756518968) (lf 15638249640) (lf 15638249640)) (lf 3375445))) (node (node (node (lf 1384601) (lf 783720902088310828) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 14362116182) (lf 1433647) (lf 1433647)) (node (lf 8707800064226900869260) (lf 972858889681436692) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023603)) (node (node (lf 14161207443) (lf 1106040) (lf 14161207443) (lf 14161207443)) (node (lf 33538661720085) (lf 1135030259721961556) (lf 33538661720085) (lf 33538661720085)) (node (lf 119311441748167) (lf 828747000005984282) (lf 119311441748167) (lf 119311441748167)) (lf 1139548161054703804)) (node (node (lf 12684796045) (lf 9371981911925203976236) (lf 12684796045) (lf 12684796045)) (node (lf 1531963) (lf 101161714286648) (lf 1531963) (lf 1531963)) (node (lf 8523604059) (lf 140753058955300) (lf 8523604059) (lf 8523604059)) (lf 3359023)) (node (node (lf 88859811120685952419553286) (lf 12214632502) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 55531042021443) (lf 675618015739559950) (lf 55531042021443) (lf 55531042021443)) (node (lf 109412288176133264657432618) (lf 972880879913992252) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3391835)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 11879653543) (lf 1144014369366868022) (lf 11879653543) (lf 11879653543)) (node (lf 5436416071) (lf 792711606051405838) (lf 5436416071) (lf 5436416071)) (node (lf 8389501029) (lf 1044949475913236548) (lf 8389501029) (lf 8389501029))) (node (node (lf 9887797121270329483268) (lf 12080701492) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1450033) (lf 917604) (lf 1450033) (lf 1450033)) (node (lf 62128917192721) (lf 720658410059857942) (lf 62128917192721) (lf 62128917192721)) (lf 8523817079)) (node (node (lf 7896026202252887867526) (lf 139646903238740) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772796967) (lf 123153356292192) (lf 31339772796967) (lf 31339772796967)) (node (lf 103972048137830297584074776) (lf 1153018272367902752) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 17249059040)) (node (node (lf 4228079631) (lf 9371909855430677545006) (lf 4228079631) (lf 4228079631)) (node (lf 68723570810925) (lf 127558584303704) (lf 68723570810925) (lf 68723570810925)) (node (lf 141302345375905) (lf 1153025970023153712) (lf 141302345375905) (lf 141302345375905)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3473779) (lf 1613957) (lf 1613957)) (node (lf 11745468587) (lf 102262635135034) (lf 11745468587) (lf 11745468587)) (node (lf 6107537483) (lf 5903633724897170210836) (lf 6107537483) (lf 6107537483)) (node (lf 8523735087) (lf 972891874896052304) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 12483354682) (lf 3288473613) (lf 3288473613)) (node (lf 97318323159184) (lf 1008918473160163404) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 1153024868766679062) (lf 14430134419) (lf 14430134419)) (lf 16577650871)) (node (node (lf 12416393367) (lf 1144040758115811430) (lf 12416393367) (lf 12416393367)) (node (lf 135802102669479) (lf 127558583746580) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357895706) (lf 7969930276531855818784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195149)) (node (node (lf 3422855203) (lf 12080578612) (lf 3422855203) (lf 3422855203)) (node (lf 4228341815) (lf 1153003977374351372) (lf 4228341815) (lf 4228341815)) (node (lf 1892455) (lf 1044938479991488568) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 79791760605869320014184452) (lf 3441021) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 139651667968076) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132458639373) (lf 828743701605318676) (lf 51132458639373) (lf 51132458639373)) (lf 974899)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (node (lf 12282388643) (lf 1135019264605814860) (lf 12282388643) (lf 12282388643)) (node (lf 102762974726248130400518164) (lf 140753058840598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 14020088513050675347548)) (node (node (lf 14698111115) (lf 119858310889516) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119913) (lf 127558583877668) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057741) (lf 1153018272636338212) (lf 68725987057741) (lf 68725987057741)) (lf 3178789)) (node (node (lf 99517413499043) (lf 98964100382772) (lf 99517413499043) (lf 99517413499043)) (node (lf 139650796011694) (lf 1153029266142167052) (lf 139650796011694) (lf 139650796011694)) (node (lf 909421) (lf 101161378742328) (lf 909421) (lf 909421)) (lf 3490133))) (node (node (node (lf 1006739467) (lf 963864887183458348) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 138552827412566) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027415751) (lf 140747421220884) (lf 14027415751) (lf 14027415751)) (lf 1728691)) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (node (lf 101716973740197) (lf 139646433362004) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 855768597904474138) (lf 135804250415255) (lf 135804250415255)) (lf 14093884496544902398014)) (node (node (lf 103364831690892) (lf 100067235512366) (lf 103364831690892) (lf 103364831690892)) (node (lf 94905178124558541550600218) (lf 140749837197368) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690051161) (lf 1044936279760240678) (lf 53332690051161) (lf 53332690051161)) (lf 3309873)) (node (node (lf 100617059360931) (lf 138550679928886) (lf 100617059360931) (lf 100617059360931)) (node (lf 918844288368394372) (lf 6789095451536813932558) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1941675) (lf 140750105575484) (lf 1941675) (lf 1941675)) (lf 3539291))))))
set_option maxRecDepth 524288 in
private def p30677 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dde43487768f8f1f1c2304f99906e20627cbc3cd13cd3e5631d85c08e6b211439a805e9ef3128c7bc805e9ef7017c7bd81d89f271a3430f85ab062a0c4c0e783970b761b847c8c817109e217a7c7c28504111d5e42a87569eff05247bf483b90ba20ec3334f8d9f1a25541cd894e9f1b0e741cf89aa8e6f1cdc02f4f8b8fd61d3642b874c9f131d740da4aef8aa63e22566caef0ac22b327c4c5590aae2afa57bca9b150615cc53a4af39506155c5324ad995e63e2456c855515ed3e262a7855115912bce58a8ad30ab62bca7c3c14102351e4642787909f0b1a547c1c84f107b20f433347ed908a1fb23a4c8550e913e063e7873f90ae1cfa7bfc0d700f93df606c807c9ef71d8439947378e6e041441687509db7017c76d87ee9ef31cd442287d08ec721143b14f77819e01f27bac14d00f93dce11b839d06fd3dc6732868f0bca1b7a7b7c37f0f4e150a7b6c353069603cc09f811c9ed7085c0ec4f698db2191c22787130cea1512736c3ab1cd93a4e17282e308951e9e3d387b30ffd1fd674987f49e8b175c77cc0d70375209e7a2870c8fcb213c3f245f78bee193477c88269ecf1ecc3d34825906e2092771c6d307823b8a433c6d305920efc1bd46fd90ce1e7436786fd0cbe0dea7b2ce9710b13d8e25c85670a753d8636981570ad614fa7afc67d0c253d76353863b0df53d6e304867b0a953c164078f049eb3175c7abc22b06e93d5622284729ea710d403e4f0d8db639741c98e5f05c60b947864e8f8db61bcc37a86711d1d3d4676d805e9cbb1b6c3088249049639727a7c75d0f2f21143cb479b900e1e6a7a6c4b909e13d2e36d83d50e213d262e585d89e8f18dc7964f458cee0e327a1c6370df520ae41585f69e831bcc33785449e7f044466e4f3d8d6e1c2a79cc6db1e72151a79dc6db02c215242a386111e7319fc1ca485b8d1e274a395c72b10b53bce368843f0c4a3bca397c72f10b21b8279bc2470c253cd636d824707aa1924389867707293cb6368880f1e5a3c12799c6db048e0f54324838d0cee1c4a797c62f1e5d3cc612183ab1e5f02a41384f2d8fea1bec397865510b21b7a795c8690fe93c16368853f0a7a17b478247018d9e1c02794c4171cb53c9e35586fe901f1b34433886b0e5e1cac42c87f71e4d1cb6396880e9e4f14fc29e85e50cae1b7a792c0f3024514a631b8ea28a4b143427845078e36394a15dc52500f214a215bc2bb00e60ada281c5070cea140a791c63f0d9e1aac1e586fc9e431144226802c9e3f1b3c36f8eed1e353c7620b86bb0ba61254245828f019e02ca78dc6cf0d4e18ec37e45c78b5a171a78cc5b30c86105c35d85d29e2f111477b4f1587ae1c32789c5b30b6e0822414c8290df53c4639788270bed1ff639687fc9e1f21743fb4f0d88aa114c016444b8896111c0164f0b8df63a4674887f69e130eb4316826c9e0f208c4364f058cba1bea781c5b50b6e00b23e4c8370f913c0631586f49dff193c77ec85b10ba20c277dce61105d3bae30e8eeb0c9e1ddc77cc869105d3bde3178ec29deb12dc2aa853a9de721ac39587f710ce1cbc42c85590dbe195c29d4ef18c6e3bbe36786fc9ddb3b7c4334823909e208a775c233054209fa1b7c36f0bed3ba606982bc9dcf17dc3fd883710553b9605482729dc70b241bd46fb8d9e1bea3e3c7f510d21f1a770c7f51dbf21a442c4779906e1de276ec0eb02193b6e4168736863300f410e81c303c90c3e187867106313b66026821f050a081a76bc0f101de1a0276ac2d707193b4e08d86bf02393b4616a834c9cb71af472d4d279a3a086c6934ecf8076051403e4ecd8386078a765c39d0f3d3b2676186130db2058a763cd3908463512762c429085611ca761c6db0486184a760c643088a184a000c00d0002135c1fe4ebf809a088403e4ebd87b219241ed4ebb84360d8a75cc23f0c5e11243094eb7809e10bc03e4eb58b661b5c35a86809d6705940b483169d6318bc1364eaf82e205d418b4ead86e601e42ed476190ae1d8200bc04d002d3aa610e8ea89d5705240dd4ea9809a070c10540178416005c03e47c190aa1f02753c4ad00f93a96366879d0f4a1cbc39688590ffa14f429f86570bca1b9a751c6cf0d560f343814ea19d3e1b9c42c872f0f3a20e41bd85f30ccd3a7e2f085e70cce0dec74ec83d109e1e8273fc6d91cfd3a6e03885269d33192c24a4e9790d21e7274ac6cf05921aac1c18e7b0df93a0e74185929d2721a44054e918e5621aa739c5ab0d2a188c7394e8f8bfe0e32746c2d7062d3a2e04c81cf04e53a2628685929d0f1b64224854a9d0b055c1c14e839cc2202a740c6d9097639fe22785448a9b1b642a64e7d8d22189c1cf86e09cef112423d4e718d9e39f23cfc6cf1cee1cbc42c8e710f3e1cac4358e7d8dfe1c0432a85df0dc139c61be86591ce139ee4358e7990ba1e7a73bc6cf0f3a219c1be865f0dfd39d6162837a9ce7075c2de4e7186fe179c3704e6f8d9e1fd43fb872f0e56216443586df0bbe1bea736c243072139ae0ab82390a7a19941c14e6985ba0f7a2a6c44f09761532414c5f710d60dbe42e882886db0dbc03b836c9ccf1a1431286e09ccb1b4425b85570a75398e368815706fd398643488669cbf152c33f83929cbb152c26084c30059396e2d98645040a174a72cc6b90e25175e0388077057d17562ea807b0bad) (ReplayFast.packedGroup 6 0x17b437d50278a161b0a812ceed0dc1408e32285cca0431f7c431501f8dc23d941be501d87f6136423087dd8f921f7280dc6850d46143c73290010ff1406632086b5085a10ec2e650178c821ad42e985cd202b088c2ee50138446081a808c8630dbd403e0798ed2a01b3c3c29d500b87fa1efc02f50098a1e13ba803c6870b7140163f08848a00710ec71b5001900a1b0a7ffc72b0fc53ff61aa83108f071ff43c14f6f87f63dba7fdc08d01653fe6395884a9fef089c1b94ff5827e046a7f9c14d0a5d3fc634386c49fdf090c1c94fed900a1fe27f5c3a707253fa6123838c8eff0b141be42ad8e661dfc1564f1d8c423c727b7c5551ede20527f3c4a70b4d3f964358f0f10293f8e3da83fc9fc33b843734fdf8c4e1b9a434cf0f0e5621a27eec3af0de53f6e2fe86ee9fb3129c222848a9faf154421f882c9fab192479e4f7f8aa23dfa7e9c6490e213f463fa85949f9f16e47e6c4d90fbe206a7e5c55f1f93189436f4fc78d0a3efe31285591f1e3b8436f4fb38c8e3cf27cac5150a9e164a744c55d1d113e4e31586ee9f1f12e42ac8f7f887e14ea7b9c4070b813dc611281e89edf13647b6c7db0ff13dae079811a9ec71a2428a86c29e83140c28084bf02353c9e25d85449e3b0fec2dc4f158a221b0a77ac23907053bae323870a891b18142464ee587d21062756c50f0d85205621f88149d43190c78e4e9f8d9a3e4a74ac6d31edd39ae1e18e6a9d0b1b347504e7580923efa72fcfa31ed921a63668f7090bb0a8477545e38bc63a7a42bc6d91e81209e36b882690ab08ac756484f8db6397a426c6d31d09211e1e08e94908b16b47d948438dae3c52420c6d31ce920fe2d68f94907301347c7483784563dfa41ac6d31ee520b63688f62905700d47b5481f8c5e3b9240bc6cf1e4d20563688ef48b8b16b42e2437f8da60dfa2dcc5ab0b71040e01981028b8316b42e041db806a076a0ecc03503b10ff601b83fc813700c404d409d8062027204fc031013d044e0218112815f010405741f5808a07d20f9c04503e5041e019810683ef01140fb410580660412204c0470811102e023840a8dff1b3c37f47d990ba1f62408c85d10291dbe434876e8e7721a439d47e190d2207a3e9c8690fc11e36434878c8eb321a43ac4013905a004a3dec82d0f791d9641687648e8720b43a147c3905a1f4a392c8450e491eee42287ba8e9f21143a747b3908a1f0a3c5c7b30f151dd63d9877487cf20441f347e790221f9a3efc8110fbd1f2e40887ca901320dc4154807906e20d2402c84f10991e1e42787868fb7213c3ed4801909e205a3d8c7b110111fce3d888048f7f1ec43df47d58f621fca3e2c7b10fa91ee63d887c48d67201c3594739900e1ce23d7c8070f5d1dfe403877e8edb201c3b64767900e1d9a3dbc85710011ed642b87b88f53215c3d4423d90aa08f2391c8550e451dae42a876a8d67211c35946679086199a3c1c8410ccd1e0641f86668edf20e433343e78f6e0f9a39dc7b507cd0b4e3c082d28e731e0c169423d8ede08f202fc73b00bd1cce39c805e8e631ccc02f47278e62017a009c72700251ca639480128e4b1c940094fc58c6a170e2d685c29f8715dc1e3815706fa1994367837f0bea197c2f787030fef21ac42e87f70a850dee369837a87071b4c1c1437d8da60df21c0c6d307011b7e36686de8dcf1b3437346e58d9a1b92733c6cd1ccd1c0e36787028a7f1b4429f45438da2150a29dc6d10a7514f6368853c8a831b442a045bb8b5616ea2dec5ab0b793e9e2da8fa69f0f012c7c34f318c5e3cc2736c6db1cd93d2e3248f4a9e7b1b5c79e4ed380963b4a76ec03b1db93c261218f089e4b012c7924f018daa3c0276ac6db1da93b3610e8ecc840f01341034209809a0822105c04d0415106602784188e1f1b5c387470d8dae1c32388c6d70e211c2e36b870a8e271b5c3894e598dae3962106c04d0419078e01e81e28a931b642a445478db2151a1cac6db0729151636c85448a971b642a546f38daa1bca0e6c5b703990fce2da83f28ba716cc2e9411d8096047208fc04b023d048e02581228243012c09040b3809202ca055c0390155043601d810c8237012c08d45d18b6617422e7c5b30b9d17362d985cc83d300f40f441e5807a07920f3c03d03cd0ffe01f83fe880700fc2014401807e1002202c03f08090e3636d838c871f1b6c1c743918db60e421c9c6db072539f63668e7c8def1b5437b46f58daa1bd2378c6d50de11bbe36a86ee9eb71b647ad4f13809a3c4a5e4c25704a62f22391c72300253f060888a7a9f7f02cc04780910c253ef65588997054225aa7ddc4190b6a0fc43404fb98c16092c12486811f6f12f425f802c812f182c30480971e053ed60c1817d010e02aa7d9c63b0b853ec6024804d052d3ebe31181d704b52c562b8857716293eb602785029f5716dc30581e504dd3ea612183ab02ce09c27d3c42d08660fca7d2c44509213e8e025804d06a51cbe366872e9f4339844094f9f8b5a18f43578f9e9f3b0f147ce4f9f83e2170a7cec63f0dfb1b3437e4edf8d1a187c370c6cd0dc11dce41b87729afb07c46be46e38d9a1b8a73ac2391ce91bf63708edf0df91e762b986fa8e5f1cbc3ce44f789ee1a027cdc03b007a0b5c1d3831690330be43c4c819106e1e223b8c817109e1dc241ec84f096620f274ece9d0ccd)) (q (ReplayFast.packedGroup 6 0x47a63178272a3cf032c7fd51e59cba0e4a8f1c4490a9147861e98e58a3bf044466a519987f646628eec6ab1ddd45c68b88848a3b7075c6ba51d9844e07a28ebc8490d8d475635484b91cdd474e81286fa9cdf154c73751d1827a04728e7cee10a81473635185530a22472e36f91c99ff21b0a8e3c2c30d621dba8e2c41721a246dc28485d31f0e088c0138206a387469432651c1880e125c24551bf827e04828dec7e110b146ee43088070c9946e6038811aa36f105c35d85008f3b1aa43ce4f898e6a3e22760c5b31d8146d6800886ca3673d9c4398eeea36345ec2dd51afa2f61b0a8d6c6c3200a17028d5c2db1dae0c5a8d4ceef0bde0dea265c787100a3e0c17d84cb0d8d469e36291a5900a20ca8d1c2dd071946860eb87811f3216ea8cfc8090f01467681a83ff07d214028cdcf990ff546662dc8461232f1f2c40d5195886a10128c9c2c30edd46461fa8460a31f1b5c35c918d85aa1a028c5c6370c3612643265189846e0dea8c3c6bd0d0146160e182069df718dc34f8efb1ddd460e2538f549ffb21bc4368f99100a16ec36281cf1ff945ce8b9886ea3032044418517fa23e21b28bec5bb0d8a45ee408884aa1a73e64869517981b206ea8bbce611ddd45d616d8109062545ce403864ea2e3398437d516f8d220e6c37050a58db6429277dcefb0c9945b62ae916b8d1e1b7a8b4c3431f0d3c1e25880cf092904560138021022a3c1a8b3c2f503b145967608418a2c703dc07a8680a2c311143259144a2bf009c01180cb027a02cc0ff811aa2bb050427e811c88fb11f42fe8474a2b70b8c12483928ea7040c1b1879b0ea51efe20e83e3020a1efc1fe515980560ffa8abc76b03e609dc059515588d60ffa8a9c5ff0c2211e27a9c14901963d4a8a8c4390961124e21d85da891b12342494ccd808e010c666514f8c821c4a8a6c0770a59442e03d910aa297036c25850ed80ee43b28a4c5850b02393a7d2c6471f49451e2fc860508f1451631790b48f7f1efc3aa4eff8c323bfa8a1c07b0579450635e8645040a173a89fc5fd0c2209b2237c62d08d31a6437b435188d211bc309434986a219dc1a4513d845e433a89dc44508f144e616c82df06e1448e064912281f303e43404767838e079202ec05b00b201740ec87670ea61d14004c1030012026a89bd0ef020944d60708104a267105c2ed40af80fe02ba898c65b0cc644be777912d9cf60dea895c22503c93bfe77f86dea1f73c8487d5129844e078a846c5530ad24232893c68f0aba1b8a7a9c03f1ea544967c689c112d60e6451c5123810a02aa890c4452061447e40286c493a71a4c34a868713a544762ef8eeea2373a7442051198ede212288bcf910b71445632f837aa227051418b511189a60412887c33902414436313868f0dc13c1e7db8504907f1a9c78d8f07107d442e03c83729dcb10a47725109900a21b2883c1bd03b1441613181e29ebf1b6c123864b1ebe0e4a872c24322024392881c243072144063388392a1d70b7487550ff827a048287ec6430406174a87dc6430c2543e631f8702a1ef17fc1c950f585ba0d32879c247214d43c625a90969fbf1a3c7ef50ab8c4242aa877c7430ea143b603882bca1d70f441238394a1d310fc23250e78d3e1bfa413c3d5104d439631683ad0de1438e31286e4a1c303cc08e50df8cba17b429d50dd85860cba86dc24307560e32386c6b907a61c3286cc6070729435e11c8e62a1ab1a7c85050c58ffe1ff47b388712189434e0e785baa1a3190c35d84170b99433e21d85dca19b075c34a85baa1970f3440b50c985863e0a863c5f5070543161e387010dfe17bc32f8382a17f0f3c85f50c38b563e0a860c39b108142fe31f870090871ae43248842a17b1a847c150bb878608e442650b9878608e43ff8f67109942de11f8270a16b08fc30950b382ae0e02858c1d705f125be312896ea15f12dc29e50ad8c920f5438950ab87f616f2854c3a705ae413484750a7874e3b52847c3a7211d429616b8fb91da9428e21f8f60a1431b7c77686fea13f3ee41c9509d894e426e22290398c8640e284cc5f10a75424e34886272125425e088850f09e1425609d811a92df189c4b75093873e1b9a848c5ad0d5e3e0a847c2d7071d423640786fe8497092c1c8508b846e0e7443350898f561d3c081508782463c9407a838ea10b1a143478afca1071dbc42c50818cc2202283fc07b00ee14ba83ec1110d62149625a8524a0f704447a650798c2209c283bc1110d623d3283ac1410241209e3248247104d41ce0a5852f00ea06ea838c14906e541be03884b0a0db0b5c1894fef87563fba835ccd1031a30ca834c13d0235402625a9008a0cf1d34398506580e214ba831c5e50dbd41861d486f69e1b0584786505f889240c282ec1611d0d416e3169059876e1bda82bc64b0c25415640287a0a0a712d426c505184860e32827c2d70d0141361c9824707bd412e3ed88051f06136c17586c6a0931a7c3428e6ea08f21ac822c72b0dbd410e30f868d0dbd41061218ed4a07f077c1365029896e40a281ec4490a8940ee2038500a073105c24550378d1e1aa4286902f0b2940d61f683fea0671ad4320870aa06318bc05484789cdf39bc29d85e50bda1b7c77686faa0531a3c2ab88691cde14ec4359028a05f2034405872b1cc240b636f85df0df540ae730853b2053) (ReplayFast.packedGroup 6 0xc440ef91f690cf1b847b28866a5d3090c13652e7a2fe47ca972c6870d1a2c02971c22f0bb945ce31b861722e647ca386c70d0c0e4a8a961d02510b217bc96152e18486468a74ac57702ae1c0437f85ef0bda197474a5121894e448296fc6e11dda432a96ece7d1dda42fa96dc69525994b6625d903ca25718bc8f4912b04e1215e37a85fd10ad469e8d3864ea5af188c34a92cd22f6433296ad10923e540968128eeea5a71864348869f23e621bc436886b1f32201439585bb0d8a0bc437052d1a2de3d948605189858a0e648c452cd86b21a9436250fb8b6643ea84fc6db213d3a862d98ea08c1b183496650478c32411a964c61925911ef621287bc8f3708643cd400d81820032805c41d20150c060a283008ea704c43a95133885e44ca84bc6b1212d3ee636d8fb89f77013c7dd4e6b8da639aa8d9c6ab23650a6e347829a84133c4c10452498d3e492208ac06b022944c62f49130a1e31ac48784f6f8d263dba7d5c5fb1f55217631c885ca59f0b2496852b98c824b3a8eec63723b9490e09892429efb012c7be5299876e4a62914c21124513d4e1178f52a2cf08648b348698aae21a239dc6a11fe116be2d7873a87cf16bc1f340d381a64ae28aac43922a911a61da8468a52b0ea494a430982960c22185c2270615494609d92508b97088c2e551698d6e42b2883c211220d401e30b9006a21f03d48b450e5875a439287ec6bd21f902be05b80aea20b08948824acd827e443a4b7c61912dd211635388449073087c41c40c981922b328c2c21d230947c621491f0a29f1ad48a74ecd807a3b328d9c3c123663b8a968c23707820dea967c6b520254b3607c809502c54b2e0c6819118494a8e1e991a2a08f411c8ee42db85b64a8a749c44b1d2605641c952c9a04a47727c5c1331f154b1e1db86f4a58b3d9c43286e2a5873a5c1bd52c18bbe179c89752bf8d7a174a95ec43b0a5d3dd61158f74a5770ffc01280aaa573089413182be9db30cdc76c52b7884e031c39352b5886e14aa959c62b0ded4ac62fe8490a22303840999110a55f00dc3dd8735000e0ff2956c0cd1ff54aae303861109294aa603b85dca4870bd40835017a02e17528acc28d0c25016e114805b049a078c015924280b71cfc114805b00b2106c004809f05ce115c8ac81e4a54f17e4303826ca54b08a42ee4093812a024c30952a385b200b2950c46d07fd3df609e8f7c8f7b1ef41fe504f8db6413a94fcfef1d86414e0ae81591e050a6e2b0905285270a6c3038292850318e4140529d8b5a18d4788529b8de61a644df5299a1b618b494bc6710ded4a5676a8699252717fc37b529190e61c02947c13d023a130c2a24475a3e211d2946c8611f3216f2945c2dd1fd14a262da8400a50f185c2dc52858bc6407a941c61922dd492634291d2801b00349245281827e0ce408d527f9ea21fbc28f527d87fe49841f5848aa4f7166c0dd52778116106207cc0fb01f101fe22e807f24ed49e603b8073037549de05b809c84bf097c3095275837a07ca939c03708463d42938c42d00f90cf619e8372a4df102c3dc805ea4db0a3c7fd452d837214b213ac4390bb909ae13585ff04e9461e0a5923e8413009c103820905c2461a3dec7bd0a39172e2e5820aa4d705341b95269829a492a204c3e30811499e219852aa4cb009c0f2526380520f8408e84e1081149861f4842907fd497e040809ca4bb1adc577400d8fa21f3c3d9873f001a496e20f8408a4b308bc03e52578296032c0dd5255a2c60472929c343068e1a02928c0eb0239493e19d83330d013ade1148eb6a49b191c388524b845e0dd2184c4370b3614b2006c00d01390bfe18482ff0d01492620f84a080131cfc004524788be0272922c07100ea14ba805c04707c6402a185c2ff03c90c06086830106161a02045c6430b9d0226044808b0c25490e21a84008e6f00cc39b52418282438291fc03901a201f291ec4370b3212c2577c6470e252b6624684450916451c566c64b244511be1d9846e957b2bbc56c8acd0aba157c55e4aef95de2b62244c4870912184a3dfc0e109ae1efa91dc0450e671ccc3cdc79b06c548e601581e49f1704147c5851ca46f03cc7c34e9b80ea3a6a91ac023016548ce10881bd03b548c601b84251ea148be34c81e49f2f2d5c51d83bf14012d5e1e38f96966b02e459a4b39967204cc5ab50598c5a19b482c522d886e14ba915cb9308462e62914c2f7220d489e09b812f167948960649223810a02ca910c03d007209ca90fc0810135444e1b6911306e53dee0de8f7aa43b02f40628b30a4371cd4398874100131d340045219819a485e14482bca34b46943274b6396ce084c5b1521580e601c41ba521380f201ec1ba52118c2e3bea907c59f0ddd48364d889b907f626ba905c5b723f548262fa8540a40f08a40f24fcf8c420fec7e752058ace12e429e52038a962a2a8fcc03b23f148065af8b3f05ea2df28ffc14d00fa08ac113826ea3fb08241a751fb844e07928fcc0ed010e3c0a8fbc15f02b600b28fac6471cb147ce31b869f1ddd3d262178f489db73b6c28e4ebb8e661e6c75d4f4984463d228f8c3e908011ef63de87eea3df050427e91ed885a14aa76ec44f092123a68b18122913b04ec76e487b913a21ec0eb88e88ba3087c11685d0a3d7079418c82290b9d0b8e17182490719404e2e990130b99))) (q (q (ReplayFast.packedGroup 6 0x192475c54298a8a19d43895427856e36daa12c4cb10bd508e3159421875e1bd2a0fc1611cb950767008c29034e32fa9edd3db1075506e3d390aea8330b5c1d39400a53f08fc7974ed1821e3b42749c3b105ae090c94f881f03be3a4aa0bc431080950560ab8dcaa8270eb49704ed186aa3b42a08c64723c14fce1d493f29fa3153c7e890aea81f023c24a5393887a4e4aa06c3af2515502e9b6847aa813052c0dd5407875e4a8e12192a2a80b08fc40f52a988764aa2a01d193109150061ea8fe8a3271a948c953ff85aa042c1b48312a7fb1a8c9fdd1191d5942d6316905921694fe62198404a7ef125c24653f582ae196a9f7c55b0a2a1a249cf93ef1f32197442886c2a70b12dc9c253f387aa4c129f8c6b70a014fbe34483fb1f9a4e7a3fac7f51029419691e843720c94fb60658e749edf12dc7b753eba4263fca8d2c63923492de61618b789d0f130c7435379896a4de29f4c85f100a4caa9f3c6c309a216e29f2c119097e03f285ec5ad21794f8e35f8fb8a7c31d3c3e8535f88f24d7c23d4e8585921a3c74253df894e168a9eec6430b994e0e25a9382a7b717cc331837a9d0b12d474253d9892e168a9ebc557215d4c6e2ab931a9fd70b5c7f553d58cde152a9e9c64b09214f4609884daa79f066461a4e858d623a129e6c6c30992401a9e5c04d009e174a9e4c61104dd4f1e31a864ea7871a949e153c5887e118a9e1c2c309954f060b08ea69f033e0425053bf87563c329decdcb031620529ddc6350d42170a9dcc3a71e194ede253848aa76b05842a64b7785862dda9d9c0e102054ec6019803709b94ebe35086c4a1b30b741e990d923c14c5e1e99316a70716b49c147b18f62017a3b6c76d0e514c0e16f9302a75b113c2a4533b8d26186c99d8f1ca7571a4c7cc8f1ca75303fc26d51978c4616e28a9c3b10152454c79750e9a32e43a2988c5ab26212dde3448787100a132c17d86c709a62dda9d3d11926554e9625d8680a1d315548744ead8d123ab29d1c64b089e11541228dcea6571a2499553a18c96113c309539f87f6401a9cec20506954e6e35e8205069d4e663158468a72f192c2454ead8d463ab29cac07925514e4e24b8472a72318740eb917d0b76197c40c538fa00e46068c0864ca71b185c25b8689087e0fec999900702a2206c3e587df08ca137404c80ff03014e2e891817aa7131e842a093878be23e0a3c1c5d70f054e169b98dcaa61b173c98685d2a7071ab47c15381904a3dca8d2c617234a4b6a9bfd1ef09194df60f58355069547a60548dc923d14bc616c92f08cb712dc31c82390da6186c6e58ee70cb6198c9b9537b8c821ad42e753798a1e136a9bbc647268d4dd6076810ca6e71b4c3fc87ff1f063d9c2f9838289971a24265534d88660ffa99fcddf0342308a6e5c555267d37261d881b702164d3262ccdc918b2372a9b8c6d302ae3b9e2aa843f1dcd47a63178607228e47a491081e1095d4dbe6aa8c13034e3282978c24125e14db62fe861104e54dae0e7917ca68f11149a3536989164d9e23e842908e94d9601e803904d54d8e32483d71cb14d8623a80a7814e028c059535f895a10029aec4a722754d6e0148162a6b303e40b1535784d605ac187535587f64cf299bc555266d432635290c89dcf3b9c99f4ce19a3633840ce8c94a6a708ac15a535183be09ca9a7c16b060e09aa606cc9b034e3032965c0f3250137266e584d309ae3722607cc0f193a069c6a74c5b97e24b2a62ccc5909a2316a965cd25192e069c6044bf1a59632ec0ca8bf0a69b02a40c1534b99c634940ce8c96a0830e94820534980e601c41b95347894e12429a2c5470a9219fc3088392a6870e5430386110e264d0633a854aa66f1a4c1fd9337267f12dc99f517d8c2e45f299fc43f0a810cbe197878d10914cf630b933b200d4cce2aa9332a677460432753398ede204a99bd19b0b790ca625b86930b560fec2aa83289b0b4a0408d810b062533262fc860508e50fae1f584028f0708ac1b94329887e33246c2854106520c943c15335886610028c1c62b23054cce3498617096e0fec21f85b923361502949d29307254cc631c864ea5170f44945532f87d60ffa826d04d071d4cb602f87c509414cae351850f0d8d4ca60a3810ca64f013c20a802ca64b01ec29553239dce1502990d18121994c7e24b847ca63b1f8441752ef8c960a526e7d2ef0a892de65bc8b770edd32de6ec8cb709da373a6e5cdd718ba13546e5531b896e150279ccf390c22152298ccf870a114c5e8d186071cb1112e23e8479007e112a98ac45d00194c4e5ba931190964c3e36884b71075434e1b9831498a736bc62984d51b4540363ce84b90ae64034435426d8d0e185c8b991f3053e21bc869826ca61b10bc2ee503f848240fa985cf99100e16ec129864ea61304fc08e5307840a1af41a583550d894c161238ed4a60709140ff81cc940b1a7c3558a04a603187c34685baa5ff115412082d903be07341eb828503f244fc97585450cde444a22ac45323ee151c2a484c308aa00b2260c2030399114e26084530a894bf622480a925f718bc23d52f9807a01b401d806b06e60c3a97bd11306214bd6016804f25714bce01583f125714bc60ef81cca5df19ec3094ea785ae3fba257c4af1d4d4bb630b8f99100e401c22c864ca5d74bac33f8544a5d715242a2866f0982) (ReplayFast.packedGroup 6 0x3aa414a50a5a4120e0a747c6892799370e2668390998308dc1ce910d1eca0dea1c8d1af200d0c861908cc10722366e1d7945487230e44660832116df0ebc747439195061c7c660832104da0e4415d8a750a1e370c4fa83af1b362dba6e1ca750a1e0aec13689f50d4a1a2416082d7136e0db41ac93132655366ea0083c913192dbe4fa8b6f05ae370a5b7ca952802436c4c68961056e0a846cd439196de330413689f5079226341238a9506420ebc85283910c560544548933314a542961d783c9131a4a5ca004b6f84da27d419088e311ca1adc66090a5136e0b0c1ac836d0d4a1a245b7930f10964b32660c26d13ea28bc1648cc115360f0454a91f329222a426e1c9b706da0d646e153438d123c7288ec6bb082e46dc91b85089b8f15dc4264cc1945e09b44fa914f152616b416486d327fa497453a4b9183e24eea426c3bf05921b4c25b815726e6150c38dc5f50be23a74426432186422a6c5c8871b198215e49da8a7499831c6c1908a9b0aee2a0a38dca9904da27d43528321153640a45418b910e360f3496189b706da0d646e34b9195320c8454d871b04da27d43528689145e0b241e08b91290a3a045418557096e152e366883b1f0621ac42f911c8643497453a854b150615d42a58a8324ba29d428782bb153209b44fa86a50d1221a43f1884b1e9a0c84706454b8a9628bca2b867702c24d0a2a5d25d14ea12d454c86cd04da27d434482c90a962a0c2ab914f1526424442f90431521152e136925d14ea143c15d94570cea29d44fa8111077e33042278f250a950c8619086c6a6e70efc164815726e5527e34f8f429d233a443ce50a58d320ea4852549d8c6e1e7284cc6d10df621b484c886aa9370eec8f95499858a4ff634484b527f9514e2d985d5175d4f7630b82a1219a1dc63b88fae8f131af49ee42fd83ae43343c482fca25f0f3c7774865878e46223c0c3c50c7e08e4897426d84da219434f878128a5525e30b869f0d1221bc43694911f322014174c5bb05d21b12a29c6f90e3e28bca299423075e4a2c529898d0c7e15dc7855453950628bc1d794528f031e044328a950c6e09b434f8a91292e0ed44db82c529220f1c77754978df21c7ca2286f50cde17f42a254959d0229d2a49cf830ff214ea7b6c4db1eda14eaa48c5ab0d3e1b3c344886f10da3e6440291a1a79a3e0a750c11900591e0654184b710ca1a7c37c86cf04da1a2454a8ea10e3e52444db82c50f020edc4b08a910d3e1b3c2d591a08f033a843448a910b5620ec3c0884b1f321b0c36290070b7613441788dfea92312dc9cc8a53291f1554a1f53fb8d461a249fd53218c724c8432754838702503e74b881290cb219454d4ea18c2e2a42432c26d0d1247d41dd83d710ca263436982391d4229d425a86a3281e2a0c54a9483136e0b149d6815107061e847c1948d8b562a429fdc5ab27f5520e31c939908de294c4b082a126aa2a42a07c6a3096a1a240ab857521760b144db939914a6196c54a50bb82ae1b4c85d93730f424e1c2a146f18d320ed43784ea1a3ea0f5c4c6886504da3a847408a829d431b4c1dd88e50daa1a2425b8157152a196c52986472732111431589b7058a42ec3d090bd1526105c750940f1d813f967f286051e4d52064358e79231151ee1ce945b1fbd21961e98a2e8f4b055c2ab8e630f4a3d9c3fe88650dce179498d426d953251eca409483077609b416e83d11536263434f863f1dde21ac39592c3136e39f4a328960a587239447193b884db51ec1368a9b0d3e1a2451792c3136d51fe303827084db51ec54d826d09c2143c2bc82bb0e363942136d47b29062a6c34f947f10d61cac344946315360eec51783dd14a644344b083b1047e18bc548826d152951fe1dd8eef1e3618fca3f8a74a91707fc1a5511da23a1b7aa42c2bb0e36383c53a5483a90a520ca40948b05ba0584a328a75211e43ac4b08579136e4b744c6548ba90a520ca3d82bb145e1c6c53a83c71c1f143c70754898d1214641b086c6a90f409c8db54859d025202a41d47b15355206a3d8a83096e155c54d857720913e761ce82370c4e3e72831cf0f0e56418c98d52c3878e0e6c16292c1258645baa3fc98d1e522a4aa3ec619152951ee35c94798e423baaa3bc8051d592e1634484b50a1e1a8c5c28f82a21b0e74886484187362102a3ac7211f6551ce162908322dd51c677093d6a8df185c404546d9d2e42caa35c17d0306021c0b1546987864b42a33c6410c25435e1e190d6a8cb05847f754638ac23f22a30c86d102d517e35b8680a8bb50b475e8f3ca8b73d9441a54598862122aa2bc7210e1d514ea298671288951560b09344a8a751443379444a8a305841c9944f8c22152aa26c03d00760c5a7f2c6b70e25344e20b86bb0c86404a655cfe50dfd30666898cab031a3062a25c395289319dc389544790c63f22a22c71f0de53c2e7858814a88747cc7d0939ea8831c8c3af81d8a87f055c2bb90c50a7950f63fe881498ff31fc72784d51c5942667c18f0f2131199e3678666a7b71b4c73c93daa87715cc81454398c7e3bbaa1bc16123c550d680384d10d8545de8bb8858a3531e848d44667a262199c7c18f67235321b48d451318be644c2962c3a7251521069628840a86730a40ca8d30a8631a7ca17c57720513cde36b86491e6d50b635b870ea28701d48a1542b8dae)) (q (ReplayFast.packedGroup 6 0x4eb4227815110790cc619886890d0e299a198c9d1099a131c198886b1cf20f0435282c908d217f48618237070605442a492cd0b564f349878a88a59b371c54250c392ce4f344b149d1898e256c53392cf14d51336263886b1cf20f0416484cd13a24f344b39189137927464b19189137113364ad91891361131e198846f066218b44e884c70d061bda263c4cd0a6221b440286a505921b4c26392cd2185131e40284c6899b0f0416484cd066218b44e888038dee16c63378e7e898f26c496d8a66866321ac39583c10d4a0b24a688685297e0cc44ad854b28c6257c4ac92d90b622572198d4d10d0a0b2435283c110da1e441989495098e152c4688a670c3e5314a608a6a898f0f0416484c7099b2a1453193cd1511131ea6384c706aa1a14435872b10de3e6443689d10d4a0b24369880314aa29342d5861f20863e0c26684b50b7a293c0e794d3061d200e34282c90d4a0f044368791066221ac3958fcb28c6299c4018a6a898f1a14435872b10da20143c883c10d4a0b24369832d0d8e07ac97894d714aa29342d584c72085535ea3188d711a61152a6aca530a2a2932a4ad4d1292a0e6c342886b0e560f0435282c91362152ca3189b5298e26baa69c54d1e4e05ac9b650c79cf23c3c86354d1a9a21a9453786891b8d5346a688a7f0b6229baa68ce811519533e0a8854ca99b126430d8650a99718dc32649718c3625c2a64c55d1c9d531e224905f25fa10c420083ed0a8953162b485532141530e8f9886d100a48442c594b886630114021833090071a1490491f310da20144378f990c6e1a948b992e72422401ca5c92ed018e0d741ad92311006158aa60c3c123e621b4402886f1f321a9416486d30b561a1c8b992e72422401ca5c8f83018e0d741ad842509723b6a863d0c70a8552fe1ce9494a59f1a1c1e091f310d639e443786370c3a4b3aa5ec6d30c7e08e440454bb8d321bca423c6d3046e1874404483d87820b243698383108e15143d085e910794b3e98592cea9731a1c36154b18daa52c2a5ac6870c4216eaa50c80522631a2c9664fc38a22164a74acfc31cf63a524e8c9d122620e5c53794958d4a1a1477151a98ad23dfa4e8c9d123521a2ca4a49d1872e08dc8d9863723521a2c89883b513a152561da83b7129d5236a3e8666a35346a41da9131136146a61cb86a507820b248d4880525994b063308540a26344c41cb868925821a9416483c10cce12dc546947d896639fa898c3b50d120e5c1e086a50592199c89884b7096a26d474089b2a7b3105c28450c3936a26e425b90c2a5831a947714fdb8a8e15243378fda9dc70b241e092c10dc23b8ca5b5385847e0a5a961d1a1029a16928d0c5a5256a169a86ec64f0c9a4adc3614e8581da4ca256bc77d055516c61e68ad6859716c4165876e96ef1b0c326850b27b10cbe352835905860cba565c13b023d09b613689f506432a445bb8a8315960c8474290dd14ea143c2ba8f6f2846294a86ed0dd1d0a3eca86ecb7715062a6c9c2832096ef0c846cd8aca91c70d6486e432196ee2a6c471839715321a241908a830aae5234371432195960c84471838716ee2a6c742934096ef2a643528b77285e2a0a5bbcacb0642238c1c383bb16ee205c2a6857914e92dde471839715321b34565826d10da4b0c4db836d16ed238e4718a9b15321a248d08a830aae5234a3e86dea91b3a1442f87e528c23ecc53a48e395322b2c47288e306421a24a468f0d150552361dd855729693a165658e85075e1c82a2ec6890b565282742ce8514a62a548d08a83152215549c64e858e42468454184b70da21a247425403a2324b6a9c2c4b70da21a9419083bb0d1215dc37f8cab10da294c9cc89b7291a4322667c50f0222333a8d0cacb11ca238c7864b85900a1a242d591a095972e1454184b7159628bc16486d30d4a0c841dd868902ae4e145298e85a7322a444db85ab28064b6a5c2ca2f05921b4c54885ab27fa5252565ca99145e1a9419083bb0d122e145658397064209b475e8721153252e451783bb28ba29d4742856114a61124845c545174719d43854acb953228bc352832107761a245658b85950612dc2ab938895970c841368ebd07b21c8454c94b90dae28bc164945d057629d42878b8512c22a545d18eb915952e1616486d3073a422c5c287a0a9730c8413683daa7431b649d054b7a58240922a5c4b70a953b8e42c85ef1d2e3b8aa5ad209152952ce0f8885ca963192c85a5457a8ae1bbaa57c2c907055186352850f0aea41eaa1ac68928694e2616486d102ae4dcc9c490a4a683113c9a08eeaa2ef3d94373454b8aae152c2f085e922ee1b7a878c55721050cbe197932a96131a241fd839095af43c42bc87e528c12b2e3528acb0d122b5c5849463295b51dc42f4acb8d9a16ac74793fd0ac22b2a9e1c6cd0d120d641cd916f10ce217c2f993c29d1f186436686890dbe420c430885f1f32201474754ab8c6e4b22743c1231e4a3a1aa54d3270ba54de6344937896ef1a941ac8b76a94f186436f54a583ae45f2841c5ab2106410aa51c41107e54e9e1ac8b7596ea4e9aa50d339273d5206a4091f2a90b112495994578cde1512898c35907820b2434f86d3235244c49e153cda92247ca92dc7c124b543c62bc90f0a62712ec88e854ca52f16b49fe5045a08a212a263c4c71f05482631b9046a35f) (ReplayFast.packedGroup 6 0x1c544e841c7838e0c2a406c3af02c20e4c338880d109d3ff63438ffc9d931a2c8254e87806a48ea6e6c0730bb9370e21f855108c5206631190cd03ae20625bac01d066229c24e8c9d10dde515c33486050e1527462fc85fd211525d633a854491b317e479e487d8aae158456847ff86b2270a3eec62d258d0cbe25b8974865b1fe43ff8f831ece17cc1c0432184520c3a00ec32d096a0c8400e86890d4a0b24369831b06da0cbc4dc85ab27f90cb619687dd003a0c8443e89b306b20c6c1b68a4f0aaa29cc53b83fb08a6100c6e6487d90fa12d4190801d0d121a9416486d3063623641ac932b109620ec1b68b7e91b321f400e87dd0d4a0b24369850f1372370c4de487d803a0cb47648321003a0cb434489b306b229fc7808397076e29dc4ae939114f50cbe1ac932b16fe4462190c32f003a1f7419686890d4a0b24369831b06da4dac43e84b50a1e236419082bb0ab64e9c4d748d9865a1f74197936b10fa00749418561135e236452c487d949e156c2b0900104d90cbe3ee832d06360cbc19082bb0a2a153c4e88e8716ea145443e4b75865a0cbc19085150fba1a9416486d314f6370c53b49d1803a0c6c1b6832d0d121a9416486d3136a29cc1ac84b516e90cbe9b586d7003a0b2436992850892151433d89d125ea0efc1978cc1113e226c4a78455252e18bc120946713754bd64e8801d065a3b2653d8ec913654a1600e87dd065a4a0c2ab89b514e62364544528393a24daa764c619278523661ac93e925050cbe1df8111065d00763ee801d0642156c28a86a505921b4c46c8a551b86296246cc7dd003a0c842ae854f0a2a0cb415d831b273229fc5468e8710fb15bc0888cd0898f1c2c75e870e803b1f74a018561065a1a9416486d3003a293c52c850f1b86295200ec7dd28060cb434486a5059250148f1903d02a212cc00e8397077e4a1200ec689065a131ca0182c90d4a1f74a0291e30892114c0af815b207a19ec46c850f0da60c6c97c83bf1982517494b8dc31d92007443e88ef28564bd2764d03d25f219ec8f1815b02be112422a8ec912c5517681e867b23c6056c0af844911e6259c764845491b305441648a7b11b2236c30c802d077e330480f895d072e3b22a02c5570da629cc544850f1b862a12a01d40327b6131c1968a7f05921b4c81992971555500e26389d18fba0cb435282c90da6400438a850f1562370c55144c7898e1f74196833113a21584a01837706362a0452f83db1d0e0efc0888cc693a3131c9ed89d09d9347a431782411d91131e198832d150212d435282c90da6131c38c540386621f749ecca8f0aae1554861cab92732297a3eec7dd096a12dc196947d14e5400638a8a7e909b1c5455847dd8d121f7435286d30592420c800885f1099400634490c30d4a4002861c6890fba0b24352832d0a1e1b4c8418a768fbb1f7419693d921860aec16486d317364ff2861c68926d61f7486186d305921a9441e8aa2a1871a9416486d30e2a2ea441d884b21864f6e1da94baa7b31f7419686890d4a0b24369883d14ed1f7628a826d0a1e4dac19686890d4a0b243698a7b14fe1c545d48a77107651744258a4f25b64e644d944658fba119284bc56f212d4e26023804309e54dae19886d305921a94344832d1502143c25a883d1549470e2ae8a5c9d1f3a3c8214c7189a231c28bdd17b1ec5401639190dc901b17f437b45338c6a470a196ce810659133e406859287071e841c0432d8706133c196855d04da158429986b705920ddc18d88e11512294430c900513160ef49688cc1136a257c1d891e907b21c4a802c32d070614cc267856114a2157413686b70592192438983bb198244844af4dc38d12370c41e432d899e0e0c29986b70d121a941648a89151a401419085150ab629449cc89b506b21b1c42588491cf21e349b5898b077a371c1968a8703d6190420b85d2a6d74e644da83590d4a0efc8c4895f076e50149b58a84a00b4e241c14e8f9ff23d8a6ebd043237a3e7a6e3c6a5172240147b14c5d815209aa267c3830a662a246e38e8f28ea0e0c2998a850642145434486a506362c241c88a51099e4e644da836d06b231746eb8de1028e4af2747c3830a662a249ec8a8d070614cc35282c91d1e2a129ecc7152066175472a4dc7870614cc35282c91b8e0c8436986890a2a20f45424dc7870614cc34486a505921b4c9c48a8d21062a12299c6890d4a12dc29989758aae371a426c6df0c322a7a299c9750a9e09b42aa84b70d121a9416486d327122ac452e884d0a6642748908aab12d616b431a919f846e18748cf53898d6e0ddc18d87151faa0f643875311930a0a844ac51c3a3863d8a967c9bd259b25f4150894ea1e30d644be50c38d4a1b1c1ac94b9137125d63528689096e371a1c1c331151e0e0c4ba4dc7877e4e224e8c331157125d636982c90d4a0cc434484b7157243c4552483d8b564464a5c4383877e1a2435282c90706274425b93db10961a2419886a505921b4c41e83590d890e0e1c1897513a30cc454749758d120cc435282c90da612dc41e835907321b149888974907b270c263d399154a2acca2e8a5e87071a2419886a505921b4c2378aa5151e270c2d584b728050cc6263868907060cc41e086a523e6371c54444cd8d764f621c1c33107821a9477785ef098e1a241c144c786620f048f98a6a8707)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4c20b9039236e3ca487e843703f92816a3c866f0cd24eaca438a0515fa2c7ca1d936b161e1aac3538a1d29ca2a9a502d4790aee521c81d8a050aae410ca718860940b51e49d5948720761a0c337866915ea42ac2a98aeb208621647308f431eba281457d94e58c86434420b8f2921fa07f421d91b6a9c7201ca718497290e51e481d8557208621647958e65087a40a4353943b14fa40e455454e3a8f2521c31b903b0c3e19323e3c6170a9e0fec21f881509321f1aa1dc6a92875537e79494e2a7571a6455a94df28f240ec536855720862164730879d14fa4eac52d909d15521a9ca1754e38c8619bc33491b7082e148487e81fca9bf51e431b8aaea98316ac1ce884710c23b7aa5dc6370e0151e6a5d8a97298251e455b9487207619b43348aef0c8e4d1c05683bb094e11145578a6d0aae410c43088590ef23a5ca6f8a371e2e0f544b48995050308cc1508280a9bf055c41a903112d15306545866f207a51e2a5dc57d24b62adaa43c699156951e634c8ab528f229b27c7c5751f1d51e6a3c85b1151551e62ab903b2086296c9d5d3ab10c151c6a38916ca8c3158478e8f910dcd4a964309042a4b71a643349478a07740ec550512f8d563b8a735cf2b1d2e39aa81dd03b14cd1ea642f880510c2209435086830ce219a42e1937d0d891dee2b88f42855f0abc3bd87a90741404e31f912e8b9b1a0c337948683fb174c2e6901303fa177281dc66f1cfe52ec81d869f285e2a12749c62f1d2547161e8928b060b0c1492d503ba07619a4552914f238a0f5c85694c0a38b52ec34194df04da2a9481d8a9f0c324a9454285570dbe217c3f286410cde19a44c794e323c227dca3091c514ed538e2ab86df10b23a5c7958a3102ae39aca2d857514aa427453b52a5954a40ec47386690c824f2c338866f29c6530422a8545040618442e985cf039a10be21792a4a9c72a9481d88e70cd219049e593b8a0371a0c80d94770bca217c36f54e18c3245b2a6fcaa5207640cc2be86990e41537632191c4a61b46140f0930ca8b7372c9cecee12095496e338866927394376a2d910ca0c7155c8314e93a3d23a4a822c63d0d4216b42ab84b70d9a18648de94bf0dbe3bfc822804503de1464430885f04f2209440388090fb620142e0864d08824ec492d90dc89bf00cc01b84dea9a345b42b59470a7031044284503ba9a252ec54e863d0d421a0c337866920762a142ab94dd153e142c287861914ee1b7c280938110c15376a5f8a9ea0771a84341866f0cd240f452a856120962a7c43094bf104a142c28785c1207629daa6dc5950b2604d40628732a9b3181c38954518ce219bc1d394509ff33fe482554d1931e19a4a6c8aef29a22a92a6cd4d129b253041eb8aa4a983530451854d987aa2a92a6bc3c71461534633794d129a739fc54254d18d3e50bca5d54c5803a28caa60c01d13ed52fe3508619239546f630c93bb237a1b7a768c6830cd21f9440284f11da21b1aa5dc69915455296437886d1f322014a1554958c2e519aa3ec3cd13d545fe34f917f293d519e327933d1066134440294b8a8c719a457751538c32214442588070e56193c370829f22a5517642685571511454e403864d092e2a14528930b22a6257aa2bc9ed288f40f44f95435a92e527aa15c69f2869507ea4f84991d05501640a919b2115500e323848aa6b318dc2bc86a90df542362459011885a1062156c2ad04361b12049c09326b13c1606b82be901f203c782908d0e021ff432a85df20214fa612b8be6a7b302340b15259887249629e1cc3d031a33729d3c56d27431aa47a1538d848a4e829b5c56920514bd6380886910d54b960a5807d085a10dc24650458d1218642ab90451d5948ee75691090f393dee1088f7aa187067465c4b799e3a0fec874480d896e13623ffca7116ea28ec7af8ab90d4a240c483880d151e2a9434385ab0da212dc3ff93d91386464c4098849286a2aca3ffcb751476240c4838f5f1572203454784b7075e48ec552868706364b948618a5f0ffe2de495988490cde4cac39d8a81223a2ab2972cb751476240c4838f5f1572203454783af154a4e34559523b96ea28ec7af8ab9075e1a94552868724763fac1c987ff138619c437b862d156652944b6523b9ebe2ae45ba8a3b154a1a1c35285ff048611a44b687ff1386075c8be8ab2901b507c4064b798d4a0c6c1b687ff16f2270a7afcf5f16ea28ec8298a8f0aae29c2829c16127593efe1ef90da9ebf1a147af8a5f1f9221847cc8ab314e24e7c5524f9f8aea3efa7afc6dd0e321a147af923b0dbd3d7e342890712062dd451d86a50636218442f8f99104a201489886c513860d541d392e512da3d7c2ff8feb154a4c040e7830f02d637fc12c8be69ebf2dd451d913113860e9c22286db120e240c7cf82470c963d7c82986129f3f2dd451d86db063626647cf8aad1d8209246898a811d5a29c2972c62f1d26410432583dea0af091c82b52c78ffa511a94bc8050d0a1b34352873b0d86465c2e184c9063e42f2942d3011f22410a941c8070f4548ee30f8aa4a3ab037c39b511f887e202288cc237073a219a866d11f10bd42d61cd89c29d2b0f1c74a4eb98db23ae2855c56923a904560318114a1171a4c855504b8d1e518a800c6d521693c763498f1c9ea71a4c97244c185be13024e8c6232199213e0248f528617) (ReplayFast.packedGroup 6 0x3a3a768d1f127f23b42a13cf1d1f32214428a855b1ec619747e7537d8c3e445c96a502ba0563c7277bc5b101062a3a58fcea7163e3bda804c6a320114dae34c8ab8a55f187c31c901b0542519a802c08314be137e81d92af0cd219049e59005140a19bc52684df14a2296451388cd003a515c9b189850c7211542a28203087a4bc4a60895889bf281426f8a4d04da4abc802903b25aa21647958a27003a055c9eb8575149e537c4f644df949a137c2b5856f26d6294226fc683255e281481d82e70aba1454989885f0fb6137c431872d100a21847cc861f1ec616e498086cb0cba1a941fc821909b6536c0018752a6d73a0452752af8d322972802c69914ba4014a288a4d0aae294280dc63905423bfa802c08314be453c1ea83d3200a19bc33494dca00b40145268a05149e15d480d5005a8a22942497ce8114fd211634f92ae810719bc73f80828f530f141e589e68107020c2bb936b200a020c502869f20761a643418a8d0c3e15c42bc826d14e6537c54388450c76262c497895f26fa28b494583d10f514df61e3839d204924be341903b140a020c8028699151a4dac2b8826d0af229cca6f884513162a1c31d861f0cda19ac8b0892f14a228b42b083c71e3d4dae8028083140a40ec34c86830aee4dac9be884515194dae04185770d324dac546537d810615dc4c5536b940a020c2bb939f200a15c413685790d3e4dac9be863b14e63d74543539f879a27ca9beceef10d61cac8258a50a6d7281480280830ae209b42bc85770c961114253848b080e29cc4f98f5d079a20fc543492f849a281481d9005010615c413685770d3e19bc1d2904107763bbc435872b20865294497887ca5db143c14d52d58aae410a422c61f0d3e2114809429b87f6412c810829aa55f4b54a5c51e58d3229fa8bfc8c706c541769cf902b9f22412a80ac699151940364288b76a00b4014041857714c5401604185791d0229827aec64b0cde19a48db841721a2148480a85d2949315dc2bc8ae48f530e5c3d48ede9193097405f825a918f086498047398e7216642cd8d568e7339242ce8d428a0f3cac81543e58a2a09b2182d2ed201903a639c872881070c1482e84b723ca0f942838a050d3e40ec34c86831eba23244638a49293e185c31b890f292245fc437886d10d614647cc8807100a3c3c80385bb215e14ec1fb8219037e020c07490049ebb3d74182905d23ca0f9434c886b1e1e42bc0a88ea70df21c641d390a925163ef4a13505d87ca1a6482e8a8c9ebb0f94502869f0d323d7437d863f1556265c86591c513fd4176a28905ca3cb0f9481d8a05060a40a434c8ab0a0bb0f942838699147140a6a52949e95af1a64a288a8c925f3f8c49749738c3e1a7c7ae884590de21b44358f99100a1cac9f3904287cb0f944228305140a1a7c814866f079a39fc4f948458a0e0c143378ad712e64174502903b0c3e1a7c3418f5d108a21bc43683bb1f3220149f390a0a0bb3f8c5194fe98822122a4b9c305140a1a7c81d861f0d0625cc85086ff10de21b47cc880527cd25ce56b8305140a1a7c81483bb150e21167ae884510d924be49789311d2625ca56bc305140a1a7c814903b0c3e141c3418ad70776428437f94a5151219bc51a8fe382c2513c7f54ad7860a281434f90290a0e19bc56b886d0df618fc73f8a2d238a262a56bc671060a281434f90292076187c2838683100a2b5c9838fe323a61bec1cb886b0e56412c82194a515123fa451592d9144d3fa60b0838e9fc718fc4c48e8113153d3e52e92d914fd3b4633786690a0121164028823140a40ec3388669108a4df439d490d826a06d47a783628a0f2814182903b0d320b9c341890d06621a7c47c88fd15620f1c487917325ce484428b85190a0d2b5e502850f096a3b42486c3c707cb0c14502869f205240ec30f86830cde428437f8561294a296481e8a88860b281481d82e70d064eac486830514d60f1c31b869f0dfe21bc7cc861f21420cc42d5890f22e64b9c90892ed200e04e410d80c7084e4abc1f28ad69e1b39fc531490d860a28149d5903b0d3e0e7476f88591cc20f1c37f4305860a28a22efc2a9054e1cca283c21b018e3aea182c69914de243481d861f0a0e1a0c1d3830510de21ac3958edf11a6235c5328f0d14c615645268e9312b629ac31b930a860b281434f8f5d0dfe42fc86583bb0609141e502869f2076177c2838fe31fd2154c2af91e529862bc4337905d149947961dd83cf21e6261a7f4c50727553f8e2ef850727562436502869f20761a0c30f9043214221641dd83cf079a39847ae8305930e19c47f489ef060a29a2283c6990df215f44868506921f1a7ca4f9109297124362ef86990a9e156c2ae83a7151a19c4337905d02c2243c48691e48bbf40ec2ef886b0e564daca3c90431452281434f903b078e530c53543e5a97a0d8c1f28fe30f2951e69b593ab8d3229ba9b5c5df10da2014502869f1ec5177e502869f0d321bec37f85df078e28a451c936b10be45b29b5c8051ec54c667768700a627187c8b64ee3873a3b8a88ace7f151543a62668417207243f408c8f20963f054421e931a8bdf1c0437f85ef22292c3e03a807903752bf625a8afc89bb12dc1fd855509b92bf628684d895f70fec874908a95eb19bc33493190a012bae2ea8e56940b16c45028a8a943b190c227866f0cd2)) (q (ReplayFast.packedGroup 6 0xb2c1668005118e0764329875f0ed21f14250815500a21c8a002c00500a220ac3af81550e451d8e336866b12fe27b48b08950800b085c00242ab9dfe193410b80c7000b0aac3be87630e6a00140ec473ba07a28b2394c0451ef515ee39d905d1325020e81d808300261e641eb83d3077628142088a1304da1a0c337857b131229ec73f8a730aae406c82e895d2242293a2bdc57b20762814208905d06360b9c341866f29be1ca439d85b1150e294435084a7088a4abc818895e8e77261481e898a8e5312dc2ab92d510c2217c7cc88070fb620142e287291322223431a82d28e534b5442f88050aae12dc3ed85c510c2201c7cc8639208a23b4169457ba07610443378a351cfe40ac5448a5902ae44844a28966810728142088a1304da1a640418a7f29be2aaa041d03b140a1a842df80130f320f5c1e98411142609b418d80830d320b9c341866f147223f453f88f9132e18f42ea8ab10c2e1ca4546903d1da23d3c1fd8b0926aa38bc28b851905460a943d8857a8e5318f411c86d311f223f435085ab26e2297432384a7088a122c20391ad0b821464410882510224c3c1b788510b760b3c168844108861cec3cd8728943b0fe42dc4a138afa266a505c3b118b9268e1eb8aee8ccb055c85986650a79267e054862f28151046208899ba4b6004a4a6c4b902ae150a208c66f1e1a267c20885751346055c9d58013140a40ec3348aef07763f1c4a28a0b129a44844cd4a0b8cda19ac4ad9161149910462088a29133e055c81d93ab002619a457783bb128a004c9d58a0520761a0c337866d0cd629844c38a6b12b63d748b08a69149a1a8431a8559208652fc430850b104a3dcc9f8499fa0764eac30f86cd0b56268c11c83c302ae29ac4a2863912b644844cf8a4c93471044514499f887e156440492a4928b0e7441a89439eca3b7a49fd03315d514de1c58e5c882351442088013074e1e641e992f90776281481d8a6b2756187c36694190b561a0c531898713de18e4352893f0ab2293424f895b04660a8442e864f234e20cc418831f06de14dc7c1493f940a004c3c9879907a627bc3528a6b2832261c31c870920764eac1d386830cd2410c80d8dd71dfe217c4ad8a69053e2014753930d0d8a0d549ab4799a8c6004a3c9c0130b8719a4775449f874e3a4c798806500c20af2208d3ab14c6004c502903b0d321a0c30f872114ca47347d98a6083fb1a8c78a40138106004c53841f5873a25b2009c08300264daa0a9c4b70ad6153c30b88511096214c7cc88071e1e1f6439685b90b7614ec29e84db0b2616541fc85ed01c2127c0d8864f0206085c8334013a076004c96a8ef6802740ec30f8083140a0b9c341886110be218c7cc88050e5a4c042dc8ead006a0fe400981530d4a07f44a28b11165207d459083e50aba1b2c46394db0ad6287458d41fd940a054c352865d00262b7481d861f0d0621847cc85b907f24c0401a885f100a3ab442c8f2b0fb6020c34c86690f2617b431986390b861714208871704da0f9436581fd118e24fc4cf8943160e1e642a0499f963215ac7324943882e43442e982230bba129421d8e431c6e127c937493f8d321c5c74082bb1c9d1046337903d0c7217b420885410f3217b42a081510c72020c0ab909d1436268c8758a468f33020c5868a0b133e055c8e28a408823020c2088b068f2728140a986a50cba004c56e885f100a3ab43ed8861100e3e64041903b05ce1a0c2e185c505a6250449588b703fa537c1f242d38c3e193c32680c72602085c2dc83f9006a40ac39a87d10942145416986ca8b8b14649e886ca8b87020c502866f0aae157413684111cfe2c1a208c08325b22c64a6f8a1283fb020c34c8669008e250449588b7082e43443218f2929be43f40fe871720050b4e30f864f0c9a031c98082170b8616e20a9c01315ba40ec30f868310c23e642dc83f9260200d4502885f100a3ab4403902b01064f9c36186c51ec60f9428c88c705a6054c77f864d018e128420887d112561cd22e1d2730f3245fa208c4a10fa242744a0873482a7020c5028f5f02a50b4e502885f100a004c756808316221734594415390c23e6481d861f0d0616e40098a0510be201436286c30a321b349f384c92106054c1aa84d507ca142c56e9301039e3ab404181f505a6282c84e8a1a85a718e404186990ce20b4c586899f273608149288719189d0b4e31c8633010619bc33494df088a129c4a1893f1346122c2488505260610440588ea083eb020c5888b2929be287a0a9d03b260206fc46382e7063e07d43b5879322fd004e56e903b0c3e1a0c4308f990b720fdc9808035140a217c4028ead10b23cac41286cd01060b9c3508e8f0e764f9c361826d0992420c0df85c30bda18cc31a894516224b6422284a71636122c2a0840702aa055c0a985c500260c7c16945c38d061b3481d8a0510be20144308f990c3e1a849f385b90d86132484185190a161cec1fc8ead100e2094041866f0cd2170c2e0831f080e513c3268ae0a89f28143508861104a170420385c310be201434186c30a1640ec7cc873b118e4c0404182e70cde19a474380c71dfe2b862808b1095bb40ec30f868310c23e642dc83f92602217c4028807104a40ac3668083140a0b9c570900515ba1a8431a8fc50e761b0c5c2864f0c9a0c7c1088519018e3a1a747c6a10aba) (ReplayFast.packedGroup 6 0x1f847e24e2f853e16cc5598aa5174e2ab455b86350d425254538421d8e3e15f41fc809706361804304859d0b3238bc10e84909c5f2d6c5528b7d16be2e645b3821b018a25b40eb890c9bdb47dc7ad4b6388664a22378c999054225b210ec21d056d025e2db809703ce0fe682c830d8e32514a04bc5b7012e08940f190590e322eba10ec6730cfa0a24143834a812f19f4336830d06260b9c01e831b0c1617ec2db85b522ea025c0f182711e5e05c40508403005a0fe40268b62812f19f4336830d062645d471782e7007a0c6c339807b00ca083c10e92890696025c1fccaa5120a24045388b7d16ce2d6c5c9813501860fe475d40979e0605940b8809701620f72186c5fb061a37b4378867d0cda2a9474f8ab89c5f0e9c5d785fb0cda1bdc38c4ded876a1c626f5c643082e4afa6ebc23327b935f606b935298cf10dc7bb4c65a19a13ba62ec26d152d313e4c582a112bd30ae6a98e470b12394a594c5f925612c8e2c68e4296431a7c2b4854f0d120f9428391d6963f0f943634b198ad614fa58bc6250d0a46ec7e44ad78cd219bc56b4b138d0a52fa3cdc44f0f352c3632384450929133e2a984cf1e1e1cac7bf865710552bae32086b527952b86216843709152b7601e8eb695af012c0278508959f129c23e4a47a0a628d2520c1610a9a29ea50fc4e509d63372469c8d311ae01f2509c0eb212928160279270933718b437b494582c239b2497c4bb223923b66f68c6709aa37d2463c4a70b41223631f857a90bb18b41d6824322021bda415c5591f91092e0598ffb04951ec60c38c2a8f37191c24a442b88561062381c6a90af21c0a3ccc6590dc11e4e25a86a90ccd1df61cb839925351dde35387028ed3189c88c47638c821cee10192be8e5f16aca374729814611ea37ec72f07011a662d985d88ca718942ac93c48b9b0ed4a2245c59f3227422bdc6fd0af61964896457b9dde195437e44f387824772277c6190dc1137e1109112893f001418b8313044e41c2208ccbf031a30a2207c6a723a50fde1e48d7c86b7021c016431d8db24e92165c3e516461434589423b800a00f401d8314837f00148ba810922523a320aac7ff1401054e002806d007a00ec03590d281d310bc2e940e79d9a020e2e9842f0b9d004ea6289f8800b1a0c81d8a05000a1044351850f0106004c8e492d48027020c5028411000a004c81d86990d060b9c25a850f0d461b0c42487d3271221447cc8f1d10963c3c2d586d127fa23e452e8ab10aea41ec30b839102a63d3427785bb07ee09b40738407037e03a42a1843d0c8e4eda074c15502ae03a2053c54f1c9d020e2d88a050822001428784b50d46004c81d823b0b7e190480a829b0106111405389f302220b2c2799097080e4edc13640a7847616fc81d8a050822001428790150536020c222861f0026190435194b910961cac8b6826d28c6129c9a383d70916029c166c40f08e90b2e3e98849297108ee5028411000a40ec34c82cb04da0b3411d8b16859b0b2c502841104da40ec34c8e8f15190b2e34c8a87151a004c3348eeb2076187c3418a05000a1a8c208850f0d86212c39586df0536004ca2e863522a509fe63284d71bd508eea5693128107004c26f8ace800b266c11d80830822281434c805104fe08ec00280830822281481d86830cde0b4c82e82cb003a28cc51390450e750b2e81d8a050822020c11d82d320ba09fc00286830cde27e44f69045288d09fe11d85c501061044502903b0d320b4c028905d059908ee2e280050106281481d849f0476410c42f880504fe27ec3528dd70b9a2a9a13fc49f04761a0c81d8a050822187c82188611f3228742e2800505ce18e482e901b1dfe4c0414f82a5039e09fc16582cda13a4012165ca5712ca090c1d28eb084ff00d48de94bf0a321ca211dc57b000a020c2088a0520761a641738683156223f44ff88f90c2e18e4352892f151a1b4425b8653267a193c8d383f7106620bc1ad8801170a1ddc16585bb059a0c7c18e827f10ba08eca2046538d322ac413b80131f7a410438486991d4e0544208903b0cda4ccc78b8a5c893f1714009800504ee020c2088a0520761a6432987630a6215547d9945d11f627fc52e86390d4a127c7de94948ec72b5c329c013000a020c2088a0520761a0c33785610aae15eca2b86a51fc6155c2b0827728ba237452892af093e257a2bdc57b0b8b17140418411055628122e2d1e5000a020c2088013140a40ec341866f0cda29ec82e85c5149e40f453992d5208a216453c8f2b0c822c7a2e2c9f114f6257435292ae85a70b4c4fd42ab855628aa2bdcfb30025001600280830822004c5028a7b13f6264c8b482d3803a28d2155c01d13e1001604184110026281434c8005132e01448b48a7e80a328e400e89fe800b001481d8a050822417404180130cde19a4a2b857b003a42b4516903d144d0016502903b08221a641738683096e155c96a886110be3e6441288070f26001415580510e410aae3ed88050b8a18d48de9297008a0b4a028c08308222814028801d12fe27c47ae89f880a3004c041866900a242b45158f5d146501463378669132253744c440058d060b9c81d8617140a10442ab92d510c23e642dd86990f26217c3ed84b7100a171442c8f2b100e4df41fb83f9006e41743668083055617b42a087210ec615f435290830d8a))) (q (q (ReplayFast.packedGroup 6 0xab650e8805046e1a7c36782c503ae3ebca448b8511920ab20a9c37105f6220c00b8153112e132e73e85c510c10dc600a88f50662229c00b88f5002a1a7c17d85ab0d9e220c44d8e7d073e0d64161942485f7220c00a801711ea1a1434f86cf00d600fc0368885123e217c40288c306e2246c45988a306b20e7c363878706b20b0c26582fb09aa2dc2461c88511ea054c48d88b3003a230a48fc0171106189c47a86850dc20e5c46580171106231673e889a910b226442c8e611109226600b88830c4e23d434286e1072e4a2c4898898910b01b4035806900de1d7c00a88f5293e23c2441c87911e208fc00a801711ea1a1401c803d0c6e1864441826f24420a7c1cb8e8e9107228400b88f50c5e239c82e88cc802f23ec00b891f1199005e47d88e711ea22841fd806d00d622141b98069115e007400b824d057e220c1ac889b114f054c45d4883807200f401f8d6117aa09546c84017802a0fec01c803d003a005c31b933d10f20a7c11f862d04dd005e462801711052216450806b007e01bc4968931126e3174297855b110a0f9471183fb11cd221601e803f1272221445383fb03ae359a49bc93100da01ac034806f0ebe24ec035806d06ea24dc01d803d007e35bc63d8e2b1bbe0fec17a88a2926f00e401f893d09ae2f74712845d126e38c249ec03b007200fc637845f177524ee01d803f127613442698c6e927700ec01f8c7b09aa38aa49bc5991c39226673e86e1073a2262452ce3317d2117c72a415385ae054a440c93d1102229449ac1d7250924ce87582dd1e52081435e8e5e925319747a149259d0224ca48fc039007e18ac48ac44508f524462d58f848dcb186437246659ec217d4332490b8342066464f48dd982206745f648cb92264be200ac90311ea005445088bb003a4d8c45748c18d423d8a450c06f00d601b403488d2802f0eb446e40159142240c1d5801500da01ac1ea824700d201bc8a78017057e4bba450cf331205005635c82dd25160f54035801500da0e9c1ba834d22d2047243fc6931f9d1dc64e883990ee121567fc8eac86fb0b1434b85610c4a0df218ec6bf000a0b5418e475f90aa113c79388a110aa1d7c03e891510fe232a450c75f00fa215448f88a126c624442bc89351215228601c803f159d21fe2bc844f0c961524829815111820f1c49b887f127624a449283fb1262228471b8e7292771584a3d4937a00224a48158924926b3a0442a492387f639ca48fc91f11950df61cd917706f9247e2bc85711d02248a48ad3630ebe01f442a844f123e15e4793891492630ed4489492d876e2372490c3c7058a0e6ca5b4913800a0b54a2648dd847e18b491048cba6c6240a42ac75f00fa4d8c46e857712051d7e9b18049009e1d7c74c844f088a0a7449b891307a2232c0ab894712424ccc49d429d809a0124308860505391d7e027804d0092192c74c844f25563ec414e829f077615dc498893522e624b234cc045194e33347a48cda86cb2664132c3c71305076635c8eea81c70bd463440b5892e1682042c6212331015e30485fb08f5015605e8055165e487434c8b3280ab2cbc06280b517260fd40ec8b3504ca012404280e317062d8402a805716a22d340c48b8c80af16dc8828b5d17260fd430485fb23f22cec914824d08e602aa02ac0c503b22e4c2db8b2f220a2d745cc8b3501c62d840de80490072021478180dd07ea099402a8057016a16cc3af87650ea20d945a3915706360c8c42a8b7286cb2e0c01c83651d6e2cea0eccb2f0d3202e459b8b2f1686076434c8b4a96870214597869916862d4e0c58b54969b0a240594b43965e02d45a18b528d3310e434c4b43831202cc1448b8e965f030c5978b4303222d925a1cb4303b22d340c58b649e5f08745d34b4b975a06445a54f15a1de497a766c0cd1d990d96025836485fb1a5417e4b2f818602f45974f1398ba299259ac0c516693bf6300860909152e4e5c986010c124a248f894589def021404681809da3185c9c74b678e86026a569c14b01b249ea51ec12723a91e5e1ce86e68ec310c4950475d827a43820ecc04b01e607623a6c42d16cd10ae569815714790d960758f0286b716cc2da842a83b714741f2851e83b316dc2da803906b5038e10f82871e25003e42586c280071d743cb875b0ec21d34098803304320bd4921810306ca0d8c001800f01ca038c35286890e6a07640ed876f0c46204c50e4ecd85123fea758c0e11d613ade17b810284cb18242fd82651d6d1cc60608730972708745c94ebb8512488a75bc47322453ac609781029d432a140eb895e9d3f0124026829c9d1f193c77e84ee9d0f1bc45594e658c3e1a349469042812f025c72ec155156d2e263498b889c87274471bd40f231138be34994268d3308b434c4ded957242d451d4b898c3e51825bec43b0d312d9e2d985b509fa10625afc03504323e22394c6090bf61ca21fcc5b70b6a37b2186c5fb0cda1bba04bc09706aa2acc2d985b707f20d9c2ea830d156e41640f18b5f20b225b42d98aad0d422a9434386350c2e469c12983b517110fe604b83f91386482c55285b312da075c2ea8b5e8b7317ec33681750ded08762d985d4812f16cc2ea94531566025c1fc831b0b6608745528b7d16be2e7c7178b67174e29c409c82190c2e1a4c2688aad12da2adc2dc86a10552075c28b88131d0e) (ReplayFast.packedGroup 6 0x319600a93e298c300549df4bed802a4ee25eac015264d12be00a84ae979f00549d14bcb802a4bfa22ac01508a92e3e00a92ea971b00547be42db802a0b6a5c2c0151ee92e0e00a91fe96f3005487d4b73802a427a5b8c0151f6d2d9600a8fb896c300547d54b5d802a3ed241bc015106d2d5600a8f2096a300547814b4d802a3afa016c015005901f600a807c968f2d1c1568da908b6368a156c45f05592d1e5e78bcd08b22f2a12acbd904aa35925a1d13111d723ac4244b3b8dae517a59ace9b24792cbe1d3831091d316ac34a82c3107519e633d86750cf219bc4744b21a63213ba57dc57d164122260a48888837f009c0df4acf8c6e48ea197c68f065d0bf631182fc869b15441a64a3d8db6415a132c3cf04c91dc611b87708f2f189c3cb44dd8d26137250ec62116f125ce3108afa928f15d483b49438d0a46f249ec68f20c524ee3109336915b15b44564939800a3aca081c1270205102620e840884770b5c11d493387a224ca108c21124e924de25e94a285c30b849f24931800a4ffa496c00520d9249e002904e924b00148ba491f800a463a188c00506210c5e002831686270014189469b800a1a6a34cc0430d3119ae0029206860319ac336866f0cd20c02194c6d1065124760028ffc92370f0c85d4919800a3612489c6172615240e34f94c28a671a8429947a58d1e1e9247dc6d11dcd23d6345939091e3001475748198d2a20621c8c68707212106348884091d71a2c8c948e787624d3a469c68b21912336343917c91970ec49ab48c58db2373a461c3b123d122ee34f92e68c1b182430648b5806e402a459c005235522be2b48e6e915b157481b410381be040a453c00506310d4e3958e79058a45bc2f3837a86970d4c1a580f72611228e1d4928a803300640bd48a199b230e40c68d529137527c7d090068033018400c83b7015522662c58d42912f129c7ec848d0192451a449c81523363c72448c85f0fb62bf2446d4e11dda4e9a1a1c3430d01222e07991b91ff50c560028314911348540dd488786720db2442c0cb1d55220600a925890f300c405b872690b7051c93348398d0a1a4442d4787884638623c0d25d051e3a621dec139018e3b6a1a6c4991fae159c795880b1f85096e30e82330542096a071c2c306b2038a11dc005074a0c42037c169027a03cc08d875d23ce02349458e8102c501b6123829480d70054257903080730d3441c834e805f1a3c2ab8fe1263500563c08039002a222c45d802f04760b0416a8787077a22ba017c02f120623d4035806d06e601bc32f86a10f0e23ac1dd86411cb101be1aa803911960e5c47a806f11ce1a3463288f08f0f00e446583970f0222ec00a888b047201bc473894306f51e063c38038807f184423b403d8d22529a01cc02f12060054445878111e20a8414f889b007e00e401e88fb10f218641359469075622ea43bc61928d121d61d5826a8f0323c403787811136005447a888b0c320eec348863925a222ec1e988af06b21a948d34781913600548fa88f1111622bc47a91a511cd152e0c981a5192915062ba8fc6857312e42a0406f807e23ea034cd9917a609646af403f857200540348039007a01b446582bd04d601b403785dd002a222c473889b10f200fc47842b9876a0ae21d9c11d069d0dc62fc870a85730e5c1db80151116239c44d88791bae23c2071c695216100ee01d8dbf05ee318201fc01500d200f4036824d0542075c15c8d5c805f23d434f837110de201c00a806900da0af401788750c7e00f447888e70c2e193c1508879007e4d94784889b11760e5c0714371a02621d2156c45d1b4109be0028e8c81c70b143c0402f805e23ea01fc01500d201b41d982bd26c900ee17880e2805f21d41568371005e0e9c489402f807623c431b826f0542186401c803f08fa125c328802f106109be01d837104de21e21b8c2ad111a2202156c88d11e222142a583711f3a0a8415688ac86e3152c442888d002a22241b888868a97221401d888d002a00fc44b88911112221c43b82c90d560f042a592fd1125225e457888d11e218dc01c803d07960ab4964829f072e09ac43c4885807609bc43c88f110ea0a8445782ad807623c430c8637007200fc79182ad10dd09be00a8069007200f4036862f04860af4137403b90ea0f3c47886190c6e223444288cd112e247434f91f3204a21ac1cb872b122620ac01d8918912f2334478904b10b239848f994bb1de21aa4493857712492236342868f12392216466806b00d201b403788d311e218dc3478561208e22ba441c3c5110500ee1cb801500d200ec01c806d03020af40b093651f19220e11c888c8af70e742bd4881802a23d444588bb0d3e3e741e28879287221ac73c90c111360ec44894875802a222a3c3c0051f351d7e9ce88148bbf3d0c2e2ceed294d132631b83cd208d054e1fd856102a50dc63558ee285f718dc32742ad900e4c7c3284153a1263e44739402f8e56231200bc043147900564508015002e23d4036806b00d201bc017875f0d3e226442c8e610dfe0eec42f880510c23e6417d868512e616ac441824d0dba1b3c8cb86c50d860d5426484d11f060b04983823b110100be17d80171106189c00a88f50d0a1a7c13b802f06e221d40a988ad073a4434430885f1f321dcc4028a1d055a22d431b942b29721b1477f81390bbd)) (q (ReplayFast.packedGroup 6 0x36a2615c58f0b0636aa591cd8118562c8c6a34fcf8d0a28da64acc07192a069c68d4fcd836e06e403e47a98f523972747c6190d0a3a3a7e2ccf519663f0e0ce8dba9f7302240bd4915922a12c27dbcedf0d1a445a70cce1912b13ed615089949f6316740c14c9b825e326a7d7cca119d606746aa4fab8dae047438391629f4349ac11383169f3b095c04f4f7d809a3df27cdc0c3018e3512755c0d91d553e4642190749f1b069c60a411381be044a7c2c195031a336a7bec2db005a070c18b4c9b8266049c64d4c43825204dc6214f7b8b6e19f40f183149eef052c06881ba823f03cc08f4f75876a1c827b9cd0f0316395a723cc4d002e3282716cae10a4d388622c87be9b034524728858b1ca535fe44e8005068535e66bc8d81042635fa6c0cd951af3085410d8d78999736041098d9698cb0d440554b5f826a2d7a617ca050876408a5fbc2dd18c92bee25b8afa97cf16b45a1434389f20d0a485c8dd121606140c58bf691bb2f9c48588dc97cf2ff464281a719d12f8e22e845b185d2f7e098873697932f245f18be708b22f7a5f1c45b08ba38b25e4ce2117c6117c723425599b2135c665406980d22f2412a4f038a9e3c0a7b0c55121451f2e11c87ca9ebf17a484c4799873a08dc313879906f53d7600285b30d7a46327adc5a50b4222060a480d911013b862ab93d71dc23f7a2bdc2370af53d3e11b839d23651f461d2928a8f774d8c38f400188b2108c06084a10fa21f3c3dd873f0002491a7a4c02101653c8e019921a9e43458c8e84e838d9a51ca628c00520c1242e0c3890a977314349d3856d1d05072e0e5820a976f033403e4b07960e2ee405f8c50960f03040638bb695ef2c1c57b4f038ad6055ca0d90b29dcf0134111807c9dc74984a2c84049daf08dca574ec3895612a403e4ec18bfa17e4024804f09293afe349869713c12c1e2b8856f0ad62c1a74fc5ff0bf23a7a75bc131027231da759cc8f031a300a757c07b229927a64d682c313d10a3614684810c253a4e00282d707524a4a746c691073644ba407c3c70ae2055c4074e3799ba2b346f24823800a0ea4a2244e38d46208c40290bd0b82138c3614b1f8d122c7a717c687100220142dd86c5039e0d5418849df87ca3f423fac7f51f291f2e31c8f1088c312dc21f83fb211650144ef881b0b0a1f2c23049df87f63f3484549d38da24c8a1b7c61d0da208cc31c82a10ca220c478792c106dd263637986f50ce243da3c9c697058a1e4a49fc07920dd17162e293a6925f126452848c5858a24423b6c9d313be1a5c57c45378a6e298c2ac8a4c8a6f155c2b08a5084a7094c178894e86ff08ac113826a86f31a7c2b486fa86a70e6c1a940158976153400a892e84630dfc11889990e2a0c2c71b898a846314dc4c586370d3e1b3c1bf86170d0e16ac4c384b70cb6261421f93331e3a510c0a8881307761dbc78882c106f208c41ca89828a6f1a7c1bf8e81130e2624287839116120fd48c1898486ff26341bf876d131615bc29b89888edb0dfc2b5898c8a6f4b644c28e2f130d0dfe4c6837f0e4224fc4cc890f0a2a261a1bfc987131a1a1c44783e51c5e1db4487898513162664315844525b23da432388c50a9252144c483bb046214dc0a8839703fa260c82a837e8edb26341f2876d1d1a26642b5893e9d1b15a44874e6f8aee50d272fc5c31f2538de7d989891c4b15d449f4305887e18dc3ce830510dd1db62be86890a2a1c842b5876d118238923b6c54f096e212c4298f0f0fb21cb47bf853b09b2164c4c2843d07ea125c3b64e25932215ac71289930a2a38dc4c28b09131d38de2be871f0dae1c8428a854f0c563b0471b82bb1c9938de78c8417099a072495c4e258d4a1a8c4bf84cd131117a62f685e929251ea63d4897f0782260a70cca59054226122dec5bd0ad250f2549c5690b7a1bfc38087fd21bd205e16a83108eef0f1487c463b844a0c422dec56910e2439c2de8aa90e0218fc37f86a9102e26544fe8f2914f916f631d877685ef16ac17b82ed267216f232dd18323e2225a166ca930cb615ac16686b915561c547754a938ad60b34549465b8ad60b3455486b91dd61a1436e856b059a1c8432d856b059a29a232dd3630aae2a9c4c894a70c8e21648f08f2b1d2e28cca0a90d714ae0e748908964859b196c2ba82cc9bd704e439942cd9c322bac819914f1bd60eec32091e10b664d8c4c48a2b14f629f40ab86190d0a4b444d9891f0966388c5278445268e489425382cd1fb1388e21f882b0ab2473a0a7c1b7029d37ae6f58417002a12fc10183450a062d542cc90388cb740cc2ba865b0e2a38662668a748cb740cc320914f077647849b18997153228e453f884d02ae427455a8a6f14ba1a2432d4ccd81fe0d54189476d8c5611ca044c0890155133635e8643279637ac8688203044600545b8845104ea40e200ad0d11bd6088c10184170d7a190c9e58ccd0a02133408c814116aa005424a4211808a1db410845c98b923aa26ebc2a12661373e368911e9b7f02a49b690309b0b1a3c2ab8d852042529a6d1c22706d5119601880370aaa10fc30d84651b0936867f78ec305ca2d526c8ced72651361625b93b098cf289c1cd89ae8ea7084c19182f30ea5005600a8c6687f300541fc4a05802a281229bc0150a6d333600a90e8994f00547494c6f802a4b92634c0152951) (q (ReplayFast.packedGroup 6 0x1ad40e59005041605bc0158b35018a2ed4808934d18261d243c383291f1221ec64a40fd801a3ff40488b530e421674216914f0d6a42b41c38ffb1f4a2d72051c6d70d023ad47d540918122166469340919ffa02440a0811d20ea4d8c7a4937e81231b2c8678091001a3ff415d86cb057e09a42ce86470dae33ac2229347166a1a6c0518e4701fa32445fc8ce119e211c47cd8c1299d7003415d859d271600347fe82bb0b3a34d2048c00d1ffa0aec365859d219e02447d28d3481233cd432391e119d602cc3838025004602441038ae124ee122a69ac6470dae12442fe86091f71349e5a9872099d71c4c33986d71e6a512c2ff8e74994315742a78a8c97f3328469a819b19d5149e21b85990a4d2d4e38a82ba966b11f4222843308020fa42454acb935626c44d2801d137d11ce7c28bf8862b00141dc4087810e02aa01fc5ff007d072e75481cb0629047e2fd860908e5003608f80a9001901460288a6e81fb19f433d80fc80770b6c189400d823e003415d8b350b3a1c5401d814723da191c245852b203210ec0b5850b06522d8464a81cf227e3ed49288c91194234d40d48d548027004c5344a0781d62b2a01dcb350d96047c34d90cf00751a6e0a68fe323da391c246403b85761c542ce8b3504d23ff4006869b1a4e1c1c7da803b0b664dec503828f1ff605f2503c6470dae2d4c07c817c80770aec38a8b35023e0034285842d0652391c5038c95039e00ec18789af1372270482e89b09a4f0aec38a859d001a142c5778f690cee1a741948313192a05f401d8151135e27044d8945b1369281e35186a50d42281a5b0c6a30d4229e25a9c491085a17f489f8b5526f640fc18c455fa27e1242247c48f14a6470c526448f891e2a642b08a64891f156c2af8a6e823f003415d85990b3a047c23e84330a56051c0c1411f801a0aec7fe86cb16a6051c8f68599091e047a194cab514da296c8158aa0823f0aec5a981470a564064006871516c203b40868ffd0d96047c9208151086609a428587131cb219dc34e8fe30622073c0ef8ea908aa325454589fd14da296c1948aa0992b38d45518a7714ce215452a4b618b3a05fa5a9c00d1f620aea59fc2850579123e2469403242e2f1208fc649057a310204acbc5091d003600685b50b66182480880950b32500a04ac00d0b66401404a90590c1219ec0548545157a2e9a04ac00d012a051c0b6811f0b3a09865d68b5316b5047e30086091c5902560068b93012a15f42cc8b3f16662e9c0008b98812b003430086730e2616cc2da90110c123a6c75783b116c20af41448e98801b09840b786cb219e02547eb800d26f60a148a7400d857609841d580951fae4d8c08f8fd10b3a16642be9011001a3ed464a409585760eac1308ffd0b3202547e88d270c824dec8a7926d0921349e3238ae110f1025613083b10756336c365844f012a49940b14c4da6c647f2609cc4d1aa2349c26b8d388d9701ec801426980ce018c295426184c210ec954852a84c33f7c0548fdf04d2098415d859d0b321b5c1d8817727f21b2c38286b50d72184c7f18c1300f2050422684191a89304e8f690751a891b2e9fc87150d361b5c57787091d8e184c805814d192216742cc86cb090e304a805c59d0b3214ac8f692131a8b3244365cbb7189a35146a886cb1a713ff603a80710a553f7e15d87150d363f7c35a8ffd200b10ec2ed900380ee14aa7fec2bb0b3a16642be83b102f6051c44e91ed1ff332440064fdf8576167436b8fde9f6b3ed47eb4fe3829a3f86992926a9fbf0ec46c8817a9faf450c876852a9fa3114c662411f8282047a643cc87032206146794fb5850a0a249bd842c9f5716d430488789a7b111497d4bc58bfa41e2006cd55178a35146a8800d1a7931062fc947e801f1a2c41d800e976f31045db4ec782823eaa609cceb182606846aa47bfa29e19249b191ae8d97116469e87bf19d51b2636486550d9538d630b8687236252e270fc231131d384e7da89689b2b0e7c4ac4d0b87a643d212fc26704bd336e2fe93c8982f364c67781a1182d25c630c861d12e1312630c91bb18910d0e8b183431f0d325e52e84991531312634884ee9787008c763400d994211740064b358b322cd2062c0c517851e1e3c38e35083a387a5dbcc97187e04ac62440cd819a2edc15880b3004a024443cc41928050036276800c8e9321e46ca88790e91031606180c49787031406380bf17852ed6019803500622ed264acc95032e063c66d4cc5804a4d6a648cc91030a062c66d4c9199220644685442d891a10b46584c959c2606446624c1f983e32523c3c41f0f0d3b1e013816281fb03f45a84e47a6c648925f5c19517d5349e7638d271c8d32c63238491091a113420c4ca580863292643cc87031632c275ec185031e064467f4e3d809e1232644ccbb03163222620c12f1881358e323944a90f3085c10d88791ac51d263a48879863235e23a4c2191ab902be43c8749015d36a693083e922c93296023804519493606026821f00f93456122823f03c5325e098812f024e325a5dbc049176d33c675e915907b12f36725841f1c792f06657819919e103165e080bd018a2f325e0cbc10182345268ecc1f1a39351e29a8562987732cc0c88dba983f30ec0c68191183d30ee5f7819519612fe65fc81911875310609a8129188130ae6158db50b12) (ReplayFast.packedGroup 6 0x226260ecc2d1839310e72285911c99226662188991a9531962bf85830b0234fa621c58d0b1e390261acd531c9e161c7294c1b9836355c2c68e50985b15fc2c18d2a983b34bc2c68df6983715fc2c18d4c98332a64517839b136d304e1698aae981f2abc4fd83591379302e72e8a2d13e60cc45454b319726117c22c8b3080af2e4c1fa80a900ad301e2b883c7180d0b4e1698a6a980b15a42a78c04980f462473d90e6980b12dc7af4bfb99aa4f3c6824bf981aa31925f7cc2b1a310c56650831483f307e414b45278866149a5f5ca3516ea27ea5f2ca6b153e0fec52c4ad18a9e156c5684be390d61c025f0cf6725212f7e0248e3c97bb080c0164bcf896e3db25a9cb550921202e283880a966b0f1c2de49a785920b144d34abf9f3239ca46cc8d90ddd242e6f0812b19ad237630c8f4685070a0c1458612914b303c5a98cd5031a30d23a9c1a11815142628487530336067c5fd4753980a06946494509985a331c0cc8d0084db2a5c1368abe86cb2d549cb432f92162374759819117d5098622294028147028c19740dd9aa60d9461c40a381464f0a044c261028214240449073257a14bc72a8d591cae10cc2c18a9704da03740b7847d17922afa284c261028248b2130d07304c1111e223847c84c309840448d5919be064472b43439ca6354c0c88cd884c3175407ed0cf04463c6206ecf731ab1022638f925d01123dd439083b7075e49145c983f50b6617541dd80dd02de2cd445280fd1731037692294090b66175413040899d0241cc3df871f1eea037438487530e421bac1a186d70d6e0edc9228d91075e024c0bd850901110d0e35b86d7068514262848f5481bb10dc38f86d70d6e14bc9228077029624fc0a0925d0c8e1d4c39083af0dd6024c1468b0d22660372590c63716410d2e33f834a979b0ec46534b3f9faa3e4210fc21f167d242e0a8890a9783187c7db480f8aa6203a5dbc61d1bad06fe1d381be8227049c0894bb58d72342a5d8c12f188524de09e8ef8889b113449b483d8d0e20f25c7c3b1171d19962b5866492431a444904b178c6a2c5a5d7c6d9179d2d8e35d8c6896bb367c67a81a31b75152e60c854b17de063c6034b53832206545fa4365832a394a132c36504ca0f0c51d4b3596c6015a284d33523e212f42844af3a06a49842844a91886649f2318cc810c62379248ac68509dd229621b84b10c56245243dcaf315311efe92e871e8ea71ba4390463185ea35d22eec0c11e29111e219844727f1124e8c085ba88b7124c7228be508b638aa249c49317ba11645f0449388ba117c70e42b385660ac403e40cd87120f6a00bc6170c3a258a006c00d2066005c0a39251057640148d0816501990246249809103160644646449399ce32740ce8d4e86130c246a9442d819e3fea1b8c3710bba06140c58cdc86e333b4651819d1aad0c265e3845f1a7503360668d0e81c31bcc37a866906e1033672b819d19bd005e00b800d03b241d2051c19503222fea00bc0a301c2003477586751cfe191c0518017206603349128481224640042ea820a819b00340669033200a11ca051c00d019a028a070c4a70575033600b800d029605d40668eeb03b219dc318836c819b005c06894090b3600340709033019a4932070c14b23da005c0ba800d01a2059ca04859b206610b49268309051e124c6878c8301c23f146c78e031bce1d4c66f420b8396395200bc017001a082c7f382ba88a311f47728fd88613191c184842d019602cc0128451211911ce239936e865f328c7c68d56819b10b414482b7228643b4066420b802e0034819850b1dd6493433a869d0d720eec73f9005030605ec1c38fd1269a0cbc1db93db114a082a197c1cb065e01443c3cb1300250cbe53689fd156a2a2c1978a36851b0a3473a40dd99223eba051c5a70575005e00690330612401400b8fd71f6a3f4a00bc14b1ffa14ac21991ed001a40cc80286cb06121b5c0518c83249a191c21681d915c241d493585fd08a2113c73a8f4b051e32946bc801701ba037c07081631925005e72a8c83002e135c719401797d2320c5e680170e9302fc0608dac802f005c5ef8cbc8d3732b46d581a7183518c61898ff7062d177664981911a1914de6438ce08a4f10dc23e44c597c62ec2208c4111a61124e21d9016817302e405e8bb288f34bcc26240fd8416126407e447187da1312223c47d0c5611e42238400862b29bc2a98a6285b718bc1384211837a0842134cbc11839082e4d78a55144e390c4ac41cb8a6e29bc52e8555151903f654889b712c2390c51740c5886e12c2051c5b309262eba048cd05030a3352006c091028e149c7fe8091028e191c00680ed02da47b4246848b011a3fec2278f3302c500365a9809124a2051c323800d0e4247b4295857d0b3a3f64246843b22463fe2048c0910b320aea048cffd16a60244323800d0e4209a4365859d057e03147e880fd011a3fec0e58707051e082c5ae83150145082e2228fd915c2177493b40a381fa02347fd8fd10dae2d741dc82db014618c45e740a38c8e4f6430680fb15c2028a0e5d3631fa2191c8a78f692022058c24580270c22082c97740fd8c8e1b5c76e84911f4a10b42fe86090d6a2d7418a8092818b00347fe80910d960afc5a987210b3a15f492086470a1647847f18bb701fa3fec85683d51e66091c97787bf0d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4263498460812f01ec61740578c4e15ea01ac035042100de02b83f902123cbc04b803717260fd42fd866d043a047c09d86f7061a16e438f8b311c4e09b45688ac4843b00dc084814b012e48b209dc3f91e5e025c5c983f5023e2af2084c097006e2e4c1fa86090bf6042409d85b908f633c209dd453012e1c82084c21d173e3cbc04b8b990b163c4a04bc037012e3cbc0848b93043a2e7c268813b1666117c526413b806e16e40848e3d1e5d042601b8b9307ea047c2cf9452812f1674a294037806e025c084907f16fa2d6a084c10917260fd404b811f086e00dc83f852f16fa05045a541099e5e025c01b8b930b6e0aec83f8b7d16b604245cc84370a5e3a040a3814d157a41647bd81e724024832084cb9308b2163c1364097843a00dc5ad858d1e2500de01b80578c02013c3048049092900de2d98037061a1c542ea809700ae16647978b9316b62e7c5d684d115762eb4304867b0a8a19cc2808a4880af015c2d985d50c0218245ad848b0e9a2d2a02bcb9307ea047c2d985d51e5e2e7c5cc84d108b2293201bc03700ae1664a2940578c1219ec2a2805717260fd408f81ca80af00dc5ac8ba51dfa1d340c88b4880ab037c7c540378afa2e4c339867b0b66175433e8f2f07c6015c1ad848509c2141409d8ec316b62e7c1078055084a134409b803680af3cbc33e8b9307ea18242fd85b507fa4d7c02b872902d605dc5a881090c150ff62d985d517262e7c26887ba87c73cbc2d985d50afa2e4c1fa811f24560f8c2038b5b173e2e6402a84d108b22b245608ac3158a242456386850d4218d42e08821104a2044428930116be4eba1f1cf2f0b6617542be8b9307ea48ac5ad8b9f17322e5c02a84d108b20f8c1fe87b50f9e108a33ec5b30baa15f45c98b391e5e2d6c33e8b9f0b462eb455d8b970f760f8c27284570f792aee2428195166d1eee5d686090cf615145cf86730a022e5c2728abb15ca156457640418f760ada01bcb93006e2e7c59b80411db519f633e8b9290fb1164562887d15bd16365d3858d173d19f626884d71679182e305867d072622748928b4f168a06745c34e3d87f2072a59cd227167138b603380610961340615d8c64999734046654e2ba7aa1bba713c0890019025662080949c3b18ac9ae4a1b8d4a286a70dcbb11cb9384e70e89ae982b2ad44e0835913fd02e605c8c15178d326e2828c3f0cfe2dca4faca9713ea26da5d8c69f0d5627f250dc6a1143504b65d8812c98e7384c5574c4b805a2dc49c04c3f8cd219bc28244d59c7e31cc26a8e1a89f725fc878899489ef13ec27b412d9936312c0968c3e8847128421384228abf4a9c2af44238846389a069c0d3043e07326c0c2431e1207348a190ed1b010f2e1e5896c9beb41646fa49f586b227d270fca3706b2279a70eca5b06b227b2705c4271db537d6121862d18822f143094dd783ae188c12e4829846620a22efc69f0d0a177a6e6cec910d936466278a888927185c24945438972150a6bac4b9096e29826aac9b114da0d644f743cb92a20f2c4a54aaba93e2aac5454d278542261a3fbc4b90fed2aaea4e949f14f925ae42689ff15562ad44b58d27132d35462d6863d1b9d35364da89f306b22a2a504c6a914112f760a88e2288271af43c4808b08262f726a4c685294d28263558a08855729841558a7c9a8b27cc531801d1515350669d89929a7f0a844c44d3b9c3e265269ccffd0b4532067298c8109ae38c2116c21f045a4dea228d14708a134d6526801d13d934be1f58ee29a5b1a143614a098d3e28223f6c7ed0a3d34ae1e089f280a3014455a49118da60b1434b911a801f0b1400745d38c8a08042e942e9900a1a2c30b82e91221349e5c8931d176d138e9d7831f09c5346698e864c9a171ff443190e29a0b37e465f84e91c010cb6162868b0da60cb2348c6911d05327634284b91c45323635882c91f050eb61d691028dcb1ff443186e48eef1ddc73d8c8c815f01040574c958c22512a631cc9d18c634ca642cc9919ca06a46424c91992215fc64a4c4b9762326c6254d01842a086c6bd4c15817202dc60a4cff8ab615445314cf1927e45e2676cab11cca2a7a675ca7f14560e6c4d94ce7986a29ba662c92d198a00ea670c37f04d6330e1838374995b10c49974c9d98c6327264acc951b69329e6ff93e91b6d323e16a831281ab03547054c03878e289a3d8c28307b9064e0c981890f61064e67f81931805318e6318ebd191e065c6454c99833a068c64c4ca58a2214345634c638312061466149e983ba0732476ce15031e337213fc27f11d9269e4d389e884ff09fc26884d318c53286202840300f648e263cc4d718f1327e013810c993b33a40cd8c9e992b36c42c68d1a99270a8468d4c919b6a36bc2c38d18991b0f1477a4c8780ea37322e2c55d0b8930c6002918c81ab30c40c98d48810f03540434c379aa230dc0c68cd698d31a1486a41f9848a07e2362c69f22e21b12632cc691e25150e31b8e910a8522662d586d3058a4ce4739458991321622621c96307f62562616c62d18c9231636988c48a2b310c530851514f92ee64de84990ab62ee260ecc1d185931a638f8c1a98cb1c7c37a4c438a2214345364c3592b60e745144c1b983630d23ccc86b1cf21cac3cc4c2d9bea34b42c38dfa8b1330b462185870b1238fa616cd491a9e16146a0489998ca) (ReplayFast.packedGroup 6 0x115c0de81a1184102de6db84d30afa1d543ea87f30ea21d943a1805b026e016405b8bad184212146dd84e51b4d04de6de84391b6e026402a8cb30afa000c68f813d01b22e3409b8ee71b7608a467a8d7b0a6a357c6a3921f0aca0bd4919845f04b22f0209bc439027a03645c68ee7045235ec6af82f5220e05a4034405b8a16168202ac1b500b601540b28c5680ab36dc02a8dad0602308419a812701be04da180c33500aa36b42be816717a605943a48c57024e037c1808da7083e36dc22e84a127c20412180c167090e0c046d2842900aa11d493043358602369402a816518ae36dc2698db308660cd40b391e70c9649f42228475112d0cd66dd81a718410c060b28c5700aa36b42be816717a600046db4137826e44dc03f413782ce2f4a02acdbb00aa069c09b40559b7615f42cd8db31b6e369c210805518ae0bc60ce816519e9015627484d300a906d60018d1e826f1214610412f9b6e36cc26880bd9b4a2db40018d1f028602f465980eb14263b4c44e8abb097a16842188400817b000c68f816500b73f0c67a40039876000c6d98dbb0316161c0cb8cf51b3e03cc9408d9700b6284c0b5831b068a2f4c66580bd121a0b9c44e405b98ae36cc6dd8587035e36dc2d284d314c9000e0978d9f026e05045b68dbb032a062c6108cf501e63dac80790e122ba0d14500805b17a602f4001405ba44a3a041e893d88007315c6658dbb1b2e2f4c0198da7008e04a45b58b6905e206d47c4875b000610746af8dbd00b6369209bc12f1b3e4b2c67a818b1b7504be0cb8dba82532db409b8135025204bc6d98d971966315c50980eb24a20d0419a830109f21a02178c5831b6d06f6891824d037a0bc48b38c5685e3448c0bb824d1b320bc4883428b96a632da06dc9090c0a0eac60082e320623cc414583ab0486207c11280db0579300e17281591fdd300612183ab015244aa5fec1691e652fe67e389be97e718e468c8b9097bb15d4527493b94e224ec547487b872a05a48d14315862a21ea5e5c14d0a552eb6269851c974f13b42728cd2864310ec03e822f06412e8e3238ba31cfd2e963de8f86973f10dc2cc852e9733012c7d641238f7a048a5cbcfef1cd239b25c9c157096e15dc863490f949e15e452c8a4d149e296c287890e970f25645138c032901243e4878a548f1314342a787e688271e24027841296fb1a7c5afc91d23e519962a9866496b708dc16283991e052d6634f90e7165344247b1400f8d42003a2fbc5ab0bed1f9e3fe872d0fce48142ca81851e990d261a482930f51286e31386e081171af404546038f9e0db21c8c3f5072111ae2488b291d8a180c3038a1b1991119e23584670c252d4e27584e91ba12d4634291ca95ff28b41ce895e83eb07d451d4a4b95fe292c37389e4969f3794694819119792d263c888e28147028c1b84b0387fa2d24547466d960619b25a5c577169315e45394b038aee15e45814b459c2a34dc0c88cc695b7189430f8ada87fb15dc2ba8a80833f318c0cf83fc9277297c49d8aa4967b001497b4b3b80262aa259ccb551fd200b259bc4bf04020d92305c3cf0c152cce1e3947c95e334ac5164a459a8a28b2506caf1148a2abc00e8a0c878b0f144c54b318d0a29b258dc41720723d0424685fd00e21d3258bc3a712592c461e7898a8e77190c81c91b7082e1cec25f8b5495a30e9c56848e38d4a238a56fc57715be2052373c1570d1e0b141cd86e7005e21642fa946c95cb0f3c4c24adf8ffa21c4a5d4ad1800a0b5c4088b7309662f72564ca271a6a296a563c993251627ea051cffb01452b1621680a2806f00dc9f644f7806e13da561c03724a51ec601b87b0958300dc9c64abb806e30c2141c0370505292601b8bf8947b00dc92a428d806e0a3250dc0371b51097e01b825e940300dc6bf49df806e3c824c0c0371b41249e01b8a3c923f00dc59d431d806e0c72049c0370125242601b8f1691bb00dc79b48b3806e3ae244cc03722c1204601b892681f300dc07c4489806e122217fc03705fd1f3e01b924e8f7b00dc8b147bb806e22ca3dac03722891d4e01b891e86a300dc1a8474d806e39d2309c0370c251a0601b86808e5318dca4f8ea314411bde1e48a00863f201430c868f0c6a4f1c4a18b13275e42f410980450a2e193418f80c71bd519f684e8a328cf73bb4a5d46738c8e2d4a336cb1b0aea2c4232ec3cd23b919561e789948c170f344c045eb8d0a529c42f880510c2201c30c8b1312862c5c9e393af008a084c24d85ea8c1310fc30c86cd294e388c84088608c0315dc18644e38d0a529c42f88050d9a18d427189428bf71a842e045eb8272382a2f4c57711b9170631a85c08b7316e4606819503222fca2dcd06b1a9516de8258a58801f16b400745b5808a250c4a045b39072529a2c7c44f27a5163669f895c87fb318c1fe8c851d7a322a0cfc1971909064e2c681930346065c0d58bfc832716340c98ce9033e30422c6c58d0b1e1d4c672458f83160654600458d832634ca2bdc3c7145108b6039822c8a8715cc2a145458a163242230c69511310d965ef83648213153c08444238e2a2aca1fec18b1931025e03c809687f315bc83e434b8cea0d2a1f1c69f14350d6e2338cac861b15647798f430caa10fc32e92c70a750bde1d88bca843b1ae462642118d2a0bda09dd0990bd617a208fc57d13bd)) (q (ReplayFast.packedGroup 6 0x2de2094c01916e501f600c8b7080cf00645b24065803220da031c01916a9018600c8ece805b0064016404f803201f2026c6850c321b7c42f880510c2201c41285ad0c6a250c58986a1278e4ebc02581290c9a04e421e92b710121dac13c81c103e5012e31a85c123821932024c4490c25007e40585928033006446d804917be019c00f804f0096140c2cd832e8037394450f8e3a8033019c5ef84a7003e018c00d85430ba60434026801902f901360338bdf0ba61284760829d0df2018c030804d0092012c032859f241e1f74a1086690ce20dd415f834f07b623dc46b83491c1d150e2a1829d11fe235ca1d88e08a87007c9d64067803e2f7c0318049009645e4197401f853a007c03388e50a8623fc46b855b0a9e233c4709399290a4b640b0889f072e236c45f83c70f25150e2ae88d680cf235c03388ff003e2f7c2b085be80cf054414e8bdf009e012c25085c50a06167c46d88f30ba6227c03388e10a8610fc2dfc4a7119d019e14e86a911ee054402781610b7e22fc2bc8331058a1ddc03345d39d8211a22e2cbdf094216940b48ec10de912862cc84a089d730546aa85571a99019e4588e5b111d007e024804b114a0a745ef806300c2013c00f804b00ce059456981bb0a06167c27584a707fe31fc48b44eb809e012c2bc8cd51c7213ac72644a18b8a3b04377429d920e0a745ef84a10b3e2bac2dfc06500ce176c024804b08e50a7648380650ba60a742df8aeb009e01340258067111e23bc47988b103e23ecc2ed88db001a361c5d38d8c853b0f5414e45d383b222fc45888d7003a23da2e2c06300ce17120fbc62103ed16fe35c83d30b7d0a7614e8e9f11b9171656b852a8b7f0b747d1458782fe3a140c145658d3e46d48f94563a69632240c8818519f115169ca90d081fb03f4868451da1a23c641118b99022e3b0c39d44ff856e3a1c00144e9995e36d42748dae89f315146d78db10b06345a276c54f1c9912f64fe89ed13de4fbc4fb4451894e1142243c445090d08b611682bc897702a469e44a18092013c5ef8b0d1c59121e317861288eb26cc4f8835914f911b634b938288732ad44e08a3914de1b4c1628e7f1d0212cc21c8a7e868f3a041a3825913820b143698ceb1cfe2ad453784b308734fec5514429918a21b220ec63f0e050dae0a4836a868f28e412cd12504b2531c633425984b20e6c514844f1e4e28dc67592ed14610c061ee86d9089218bc3d8929e84b326c44e0883913560c0485a89bd04b226d489283471d0244844d985c518310d1e12c89b5089e26c44e08c672096216473089ab13820c0485a89bd04b226d49ac8f2713650c061808259136a227c22a43358ade3a22180c301183226f412c89b513820cd44d984bb207a319c41c8fcb10c23e644dc920d250d0cd68928241060230644de8259136a270430c86d9107226c42ae916d10be1f6c227864715fa184c317920c860309644da89c1224a26fc7409121136226cc63392ed13710ab635a85d30ec60f6212cc9ab13820ab460c8259101e26cca3a89c285e315ac73542ad93562704892912118ce055ca2d89b084b32704892825918324484633857517f109664d589c10aa626e482188591e56055c90241f7896e10fc80e41bd9f1e156468541b58ad21fec43789290a75051e1a38a0124a104de0ab8f610f4e3b5a097c56f1e7d04ae55089b906b227da094c21b0c9d04965168c0712bd03466398002817b2e9427f9074816f10fc2a1405981e641a202acfbd0007000c68f80591f8a36dc0018d1f00b232cc6dd81a71842032c1788c5700aa02dc26994091b6502de0018d1f00b232cc6dd81a718420bc462b80df00aa06a46cf88851b2e479c1478d7b064604ac665827702ce2f4c082874b0eaa1d5c3b587f3022607dc27084ed0ade15d42df8da70ac63b9424282ac80b7051c9288a1301d6227476984f91575016609e80550376321c6de405580aa32cc02c80b71b6604e46cb813318ae03ac940805b16b902de02d8b5d00b20154659910f016e49445668c570262365a05bc05900aa32cc5b684ff09f21a04002889d18ae04c44438d9680b7016402a8cb300b602dc68f816518ae04cc6d984fd0b3602f205bc12900b1016e02a8cb301e60164092811c80b306d402c8db30b360154659805b09fa02dc67a80bd80de123205bc15100aa32cc02c8db300b613f46d384f90a4213fc2708dbb0b3636b46db857d16da2d740d0910f18421a040658005113a315c7108da5262a2f4c0648ad924f9016e02c8db31b76015465981411b6e012c5b6875d19ea14d402d8c5723a2048401380f708aa2d745618339000a365c0ec80b705ea357c3358dbc816f275c2bc89da80b701549288cb280b30154659805918ae494402c8c5700b6142c09784e10afa02dc28e8425017902de0b2812f1b6e33d46dd85350afa1fac3db856302e22f4c22f80bc80b3016428580551966012c7ad8dbc80b336dc2698d9700b2444467a805b020e0bcc0b48d9880b7142c2d240598a1616946cb80b717a636f43a8876500aa32cc09e80d100b2016c21c8b8d1dce083c1148d7b1abe011417a9231220e3694126846d257501666cb80b717a601546598db709a615f43aa87d51b7a1fcc3a887650a1601645d684e10eba33d42d080d100aa32cc09e8db70afa10e45c68ee71b7608a46bd8d471abe) (ReplayFast.packedGroup 6 0x28da1d9c50d14510eb62a8855514c90cde1d68a39146e0cdc270884327b60ecc18582bb1e2614441b68ddd0ff2393a1d9c3371086131c334903300564f6c37985d5072e0ecc2ba8e568767255c52189ad1a9a269c40c43ad8dba2e8c51b8a39075a150419b43ad9086291219bcfb314550ace00285cc84e71aec10fc41701fa13342a28f4083f7155c8b541f9893214ca0eece81150107060fd89e8822f0f1c51b40e984824d42015c62d08d200aa069cddb1b120c8c66940a5866e205a015c3bd01b600ac3c98f13014a1ad4320929907aa00e4784831901d24dea052c02b0f260edc78983bd280e036c31686d5253221741ea80391bea3ea4912808b1ed648dc49f8588811717542394039a28643b48a58ef90a5e1622015c3bd01b6300c1db862d03f209cc05280a113364a6433486711f7e00ac9748d81228643b410f8f57005a1014069402b81160ef40fc83b7133619c47df885d04e602947fd80db25320eec341866f0cd20eb434087dd014200e460181cf194200ac08b85990919045e280890f0c364fdc31b94cb092620bc73091f31e362c92015c3190ce219a4015922f005a47ec03b80d3889a0eca015c6710056077408b408b877a07e41db899b0ce23efc33492990c5a09cc05080a50486300c36a80d31e120c6404581c1085e43f2069d0ed01a63ba410f8f570ba20d3c5ea811c84e707e41de824318060edc31686d51bea09cc8a190ed044a043402780d703050ac6857853f087e29320fcc039075a18dc1de868125320eec1db940d03f22824777886d100a21bc4038f9901b6243c30d94b107d6300c031899b0d0619c442e8243056202940b380d31e12073c2dd8b7715410ac61d6863725320eeca068a091dde21bc403861b076e366c36a8df5053e194424b8b0308b507e61de8c032962018c32583b7133619c442e9299281a090c31686d515ea1224206847f03f237d415882b30dea148c2d141f9814a059c06985a303f2148c50240399cba0ef406d824318060edc3169413281a0b7440f815d0826118c0e792e904e6450c876899b014a10147ab866901a600e4016844d0239118e1de881f02a2036c6cd893a822f19a408b8079242610341d94117809e106408b8523187d104e20983bd0486300c31686d509820702209c3bd103e05741218c030c5a1b540e090fd085e104a1dec3bd08c61fcc23183bd14e2118c1de83ad097628ec5528157266512ee23183bd14be02a470e868088c70eb43c98f1308c628a45188a3727de12ec5134463876e266c33784631e1a0edc4cd866f222a17dc1db899b0cde39fc25d8a508bef1e4c1db899b0cde3c4c1d693ef29a5118e3c98f13075a118c2fb889b0976296a44dcaa10ad61f1a2fbc4630f263c4c1d685f7110f126441bc56b0fe917de23186d30f2612ec41b8a55135e293c2d5949888c7118c25d8a4c88c70eb45338617076e29b436987931e2618b42a88499087e118c2fb8d4088c710fc11f8f610ff63e643e494b51d16118a2fbc639047217da41bc3e5096e1b4c4d78ac9001e133452b48038a9e20da25dc3b70c5a1b5405492b30cd2191c89d84bb15de121c8f8828d25551e4e38a87dc877b0ef451b83bd137e0b143c983ad0c6e0f1c5458a6d0aee2e4c5f143bd8f260eb44018a63110e226c51488d511a226c41de889f8aee527a1dec6870c2e1a7c437886d1f32201c40288c5200e16eca6582fb29723fc425c842503aa0ef244dc687075a185c31b83b706f215a4437889b1f32201c1fa85bb2316073c4cf8a4c910f299c401c3ad1006221c51682c5150a0f1c9e6488f853e4a7a443c9b510070eb425b8803135626e4442c577205250fa401c8030aee0eb4440d4351461200e344869f075a18dc36782c5180a3c4c2bb8f0b286a448452a43ad876e0eb4316880288df32ac52c43ad875a1f74211846f0ed715dc544446f876e0eb455787dd08461a7c4cd868308de18b45358a89137a12dc4408a590152036c3b58a3513260b1448d488191262a7a3b5c23f216e09cc11281e5004e2f0c0bf876b03010eb61d68a948c2711fc30948378aa229321a0c2d5000a494451e83410625207ea068b96901f0d9c0f0881690171afc55d47f98ab635523f9c793151d1d2617087488f6f27bc5148b7514d91ec64878a5e875b0eb43c9c5b120b50eb61d68a888d030edc61643ad94d615f455783e50d1212dc2a7856b075a1a0451a8157215e1fe43ed8be509b11a0653583ad076e02a451a8aaf0d1215f41f2854f096e15ac0ab90af023e1fe40d787db2752060a1d6caaf0afa0edc316879302a20eb48ad90e50e3e1c24340479394d615f43ee871f08de501c06d89fb0d4a303c52c8b1f1fda372a3bbc13d22f11dae0db810c851b033c14647658ad6298a2edc5db01b5147620b80fd0a3a140a3a6c2b7000513be41c84ee8643181c2ff80cf0e99006600c83208ec70064568475b80322ce2339c0190ce51d5600c88808e930064625473b8032326a381c01919890ace00c82b288970064225403b803200ea37ac0191f991b7e00c8ec28d0300644c0406b803201aa335c019230d176e00c8bcc8ba7006463745c580322fda2e0c01918c116fe00c8bec895f0064257459380322eba2a1c01911850bde00c82f688ab006422a44a180322e3a1a4c01917090a7600c923e83e700645c141c18032))) (q (q (ReplayFast.packedGroup 6 0x1c9c99687c108ae498c9a6403b95a6085427e8df11be6107c057804709c204f45c58f87017a284c0028c6b006624dc00180c7023237bc20487b91112370401d813100bd0466219852e815f3ddc5ec81470302051c6358215023204f4700806f185206ac6f49281068a24dc6e08d830006332c098827d015e106c29741479c022e2c0a381651bd2068e0d18cfc842b04f408e875d19fa380407b821501963d2459f8e7f15ed08560d08c288077370410a821b0432360c6cc8e0300763592104d2511426202c44e41c3832232fa078cdff0b063802076c5831bfd03ae21084251be20fa46f7403b8386229c5c580eb0076370476c8de901da03e43de8cfd033632fa076c33f0b9103ae4538225171603ac07680f104120a1c142850880770d5401080290386089401d81e485db04cc01984270e610b1e2ee913484b72b0c50942519426060a0e4c3e9090645542e581c90c2508f626b82358a6a298a108ca750af22a6a0f7c6ef0c5a258a02ec635234d002e021821905ea3c8c081805d0ea2002c5b3418d977e2ecc0c68bc683db075c24941d18c8e24220a9c6171239015e1e38056810b1dbc4248b1e800f07440a98085000e28ec38c80db09fd074e4e8880110662eda0e8c15313862acc30b802b1a823a1c990896c82a7054c0e8940d1cb907460428a3a82a7021451d864b0db6001c44c89c314e207440e9831b1266054c55c86d10aae36142da8935009a25da0e9c1d302a725ec0a98b2c83a712dc2d586d11686254c0a98a2483a325e459581538aae24d2042c9c3058a02144b68399046e2744a36881282031c7427f408580560ddc53880850c2e270c55c809b8aae1b9a042ca711656187c2ab8a4a810311042218722800f001c52f40538aea2532008c54f1059001e53888930aea1b440e9805314e212dc50e88930aaa21fc34a843f010a030424c84271e3a204c7958dcb10361f7c26e841307f6054c0808081103a1e2c3f084650c2e026c108921f0e821d1439e87b30f5e50540e88007002216bc39a840b253a4eec0f7823c83a3074432f82ef03d9074634a85ab0ede1b041d1890505f20744392421194e2287478e88131e56372c40d87df09ba03fc0a8809904220e5c0c0421194e2155425b81d31e3a206c3ef887f00a6026c40986d109ba084434a85ab10321b043b7421183ae197c0f6c2eb1199026e36884b7143a224c2aa887f0d2a10fc04280c10932109c78e88131e56372c40d87df09ba104c1fd8101010220743ba84650b56147c3f887e90fd61f543e0873f0136068c0ce81d703da096c108876f05860b1c11a840b07ce1c8c4958941112a3ca445b42359e3a204c30b823484233c7428f87f11026185c32f881904221acc11ac635253a093c99d421186ae241493f41ed8f821e3430b825104220bb4179929d0d66102c19583e7008a1c8c0f6805e82a70fec30b815320ba2e2490f82110e82139c3f641d581fa46da029ca7114be12dc0e98695087e155450e88931e3a21fc042881b084e16143ef841300a60fac3f7857503b5014e0e98f1d10361f7c50e8555096e1a54209880110be224c43f843f010a161424b84270a160304018805303aa424c11a89491ef108d621185a083ab3c7450e88131e56372c2aa84b70d2a224c43f843f010a161421380c103a9014e0e98f1d143a204c7958dcb0aaa12dc449887f087e1a540428585084e030402981d5a43e1d1c3e284a280a71b442d584b7087e0fec3108a1d1126074c34a8555010a3c74409881b10fe109c2c287df1e56372c04084dd02020fac3f781d5041e104c0608031049a07a425187cd00a63c443198d2f1acd014e107824d03d2014c11a87230aea4ef41f0851f08060d7c6888d611ad206dc92543eb81821f0c25141d3939622ac45489d5087e0fec2aa8ebf096e0fac2be8a1d1e3a21fc04280c11026206c2858427092e3cac3ef8dcb09ba104c04093b30ea21f0c3a18f510136083c12681d303d2128c126820f054e168c7828d5d232a356a209c4b70aaa0fec26e813309b10fae4ea83eb139612dc2aa887e87d727541f289be852f4c0c0ff8f71052d08c61fa8e72827329ac0158a67027229c41188a650e2a0fac1d7882687d71c541dec2b700060aa6693895a846304e4531895b14e20aa47cc880714da0ef45db93f304610aa62b5885112b629b434381fd14c245a415b8d3b04e60a842ea8db88273298c1548138877b256c4e889b0855315f431b86f914da1c7c1bc886f100e462ca118a4c8273185c5318a6d0d3e1a1c09c82fb106620042dd82a91362075c4ad42a987520b5c717413994da1a7c30b88d111aa256c15382a1055208c409c89b107520b5c982891d293504e6343869f0c6e075c4e888cd1c6a124c4098139084e3984a4e8eda866f1a243458687139d080643283c717c1048e19b8201024615bc5154123866e4d8c100812308ae28d451b8a2b13ce1264006851102223904668893f02410cde1008e81145a0cdc51a8a3714520ede24c87f4866f15ac5164201945e048e9b183370e2a048c35b86b5146628dc02889e7146a28a4515856109c5048e19b8715145228dc0288a3520961584430885f100e0edc4d5800502461b3445c8a3704023a045198a45096e0c7a091c9e70dae00345158123199d080607e8f19082e46dc3c08201097e018a1dbc9e72942) (ReplayFast.packedGroup 6 0x4d40e38e5d1eba068a0e3cd571de215dc0b081bb9516247454241359566291c3b540c38e32002c10d82e706ee093406182af026a0b9c1218677071a0eec34e81bb1de22adc48089051cba2a943ff8e350d7e1ccc2898a80837721ac39581bb15462954550868510564f0454241bb90de3e6448e93011569064607c8009010619d404581050db606447ae87190baa379a0c8c0f9001224b412180830cee0e4c045810514261c640b28b4e826308245ee8ad4801309ac04581050e3200246438229272a433c13a81c70b4206ea022ca470cd90026098808b020a1c6407c826b0632332c041869d039e093400487191bce0864022400986360022098c08b0486041438c80830cee0e4c1c686750cd21b6c098939526e904c60b28e571ab2096c0c88cde810703e4045826b039e090c16d8105188204c418c80830baa1c646f38e5704160e4c9a28d0f05ba30540958d4d0a6a4a12105c161041504c6408826b03be3a9c098808b020a1c64085816502ba01f48d08d00826303e40458105188209ac126892d0632020c2ea8d7904460c6c38c80098006379c5f48c83043202fc09880090f2a0d8a111c26b188203e449683190106175404581cf020a093411189bf07c601164df8d790e32000c6f38be91b1e320c72e8c150256303c05f80450262002431b868509260bb471a42238e32379c10cc00b05e6320a0e3c5a518c903e60458243020a1c6413581c707260e341bf82db178a310436d8219044641c40a4928b06ea479c00281df05fe03e40ae802d07e21252111c05b0305086619d926b20e20dcc2d2893f04272c8c78940df8baa072c63e890b1bfa335c6f082f301be084a045c243011619dc1c981610d6a175462082190e0e0b6c082820a8117310410c92a304d63ccc8c2824304460e4c1128241010609640b280711ff6022a12cc26b1882090c9518f33230a020c08282db0432088c1c9824102ca1c2c112815d02c2073c12c81df102201f412e800d03962f94676425d8e42168c21685d5039630da12cc24118060432128cffb085a01d443c42419e66090c1358c41178a041410c822307261c2c390818323ce167c2484235949a384c62c422580b20942111c38905ca0b5c3b38077021a060210cd44920a10856187831705aa49aa109d0890741081e1038c7e841f464426a42098af2293a103c4d318e107de38b800a806331d462a8c5f177631dc5838427043600c4996409d9192027412e41db846e0e742b581571d4a19941c087fd0cb2218c3cb41c98d0a46d202ac2b700a905e692890e102f1070e1dc91250015070614182b6837f27cc0888a72835707641ec41a38baa35620a3c2e10059051600287cf191d04f63698c8c826f1b4c3e541338b1a29ea093c55503ed046e185843882330efc09b4113821e0a2a084c6dd04b1041636d8df481ef188408440f18c1e0c82076c241038103ae30c8ada812f01d404b40c1866e1db205dcc03037d02be8688f190446105c07e8503068a190c24a828f040e1aec7a08071246901fe38a896a80bf2004174405b828a3382023c6d11809010e08d8121097e03d448f403b8b4613dc24540338b364232005c00b1bf201fc0058df900de31ac019805f001637e401d8cbf00de31ac06f812717163e2c0828427084a1084075874b1be637bc7018df122aa1d5c2418113063607246c18327064637a46e0828d0eaa1042019c00b00763412005c04700b615f401d8cbf00de31ac09380330086052c2cd8df31c0237fca0e819d0352032c67e8de923ce059c766828f17b2000c6c180c108ba0004109932d1bde107c6f88e03109e2b746e08d6500d2002a02dce01007632fc02d925700765072037c04700de00ec65f819d1c0101fe700857f1bfd01be0b28cfc80b7064469840479a6238040e1803b80fe00ec2d2804714ca00ec6988e0101da3c4c01d85a700de37e40a0805b256901fe02d803b1a6238040c5924119f901be01d850b0b4a317202dc03b1a6238040768f1300b600ec2d3405b8076169401d8e011716016c03780f3246e50cc240842d1e4e4a2c9ec406f807605f202fc4d31bfd011e01d80f11a6100ee023816519fa00ec6fc80af1be6109c700858502e237fc5ec845d01823e0492f4047807602bc2d0803b1bf231ac09980af1be6109c700858500be13840ed87eb0e7e011c67e816700de2f64614807f1bfd011e0a88046815f02bc3bb404798d633f46fc8e01008e37fa057c05f007637e409e8dff015e33f40b2900f18d6059c2698bd9094e293422f8def08624672057c05f02a215346ff8e010a6a00ec6fc804718d602bc5318dff007637e45c584d11bde10c481a8208815f380401d8df900be37fc0238c6b02a2153429a8b8b095a298c26882091bde0fb4200404782a21534023405f807637e4700875d19fa474492880f718d637fc2a3804789a608d201dcdff1c0200ec3ae8cfd0a6a04f48e8925101ee31ac2a38a6309ae499c6f7403b8076166c6f9857d027a138429084fd1be2011c02f829d045e380a023ce01007615f42cd8df309c213f46f8805f008e37a40b381a2808f370427e8df1007614842708dff0b3637cc2be813d1716016c635813100be059c14e804719f9017e6ff931517b1011e10780731716016c63580331c424c546f78bd9008e031c05d8d991d7630a2023c41f008e)) (q (ReplayFast.packedGroup 6 0xb5c010871501fa2cbc0798ff5021f0e9c98b40fda082316c07e8f3b20820adc2a58fbd114a36442ab822481fb091c324829926c61e0a01dc021006200dc82090a70c0e09248f087130d6e3c9401d830718b603c469c8ffa807744a458b4037804243ca018d08f00430f4c1ea803b004200c407e83a7006d03f61b680fd142605ec912810f17fe33e40ca8ce2821f043c604818b1849043e0c381a11a4903f61b685628063008401d83d507a600c41d5803782fe00dc0be403186aa008401d83d507a600c41d38b1702fe00de5099225065d00c6010803b07aa0f4c38a8c0f00621664006854d09d6024450991ef02f6489424640318e2a0f4c60a8355004200ec1ea870907761b5c2d18497275a3534018810f142605ec0be8099070a29241a880250ec20a4a018c2b7012214dc2ac84a71c31008601d83d507a61c1c38487150dae15f42cf859d036e06e407e9225006e4eb405985fd0bfe0094010848b1fd641a4203836d046a0adc1078d4d181e30540188475163635542759367021a49842d98c5309f6218463982a1104a17ec4b2403187a61b5c1ea80370bfe3fac15b836d0166008483485fd0916185491285750d32096c1cb8173037a3adc018826918e613a46798dab17a2155c1634269880e1a14370885f0fca40246aa425b8bfe3fac1ea80b30042043477b423587aa0eac004873b228608b420c420f8bfa0adc1078fbd1b220a1c2ac93671c31083e6778d93033a32a207ec59f00760f541e987090e2a03f4107823504b63fac308849084b70adc1b68c171f7a386414585610321083e2cf803b041e08d660183ab22b619ca107c35501fa083c11a905307aa0adc01d87151b22072c134423580760f541e990ff046a15346c8420f8b3a03f40dc81b70b3e00ec1ea83d30e0e1c5412d8fbd18e638644b78685087e15647e48f9f10c2216409987c91e563d043b18c0f051a41a4509802105524984055945b102a083c0d084c4851b2fec03f819d03422fd212dc35501fa096c11ac3d5056e06e40db859d0b3e0f4c383906921fe284c0108f41162e02ac9308b470469096e01d83d5056e09a429880fd0e2a072a07ec709268d03ae16b849e80f30adc60b8d91026615d467c8c25033232ea01dc3d507a61c240a88161070e0e2401d816523ce016424f80791a9a4d1c03fcd550e2a3054a2d8e1280f31c549a3836d0396308c6ef81a7197100ee01d86d70e120f4c0ae838b070e01e407e83d5056e05840a887070e2a298c0758811096608949128ffb085a01fc03a927d149a2d1c1468fbc844b0adc60f8191855229aa075c71501d500ee36b870907a605741c5838700f203f40b083d50e2a00ec075c0eb244a10b42c385a281fb089491b8a490b4503ae1b688a509d6316a01dc3d500f20adc0ac8389070e05841e987070e121c544088919096600ec03f88a5183e3ef42ab8d9080ff4894216818327be064442d847c807700140a887150dae072c12c8ffb085a01d403885a30a56142c07e803b00fe10f4075825b06521a945a8407982b20e241c3816107aa0f4c3848715121201e448c8259244a4ab4004428d9c463d4c3428af880f31c1c1dd871500f248dc9948183244a0a3203cc7150b4610b4146849706da1c540878f25044a284c7b5809900f24674149c23506da072c1498a6f182a3162149c8391f92218442f87c90f22194c54589f311c626d2146c36d114a316c6a68c150ab2384a145d33f19ed0a1e67b90c31bbd0a161d882b485070f3c37b427587ca153c344869f0ad2011c25b8afb0582141c1aa83130fae4ea2044c089057504ee345869f0d9e15a425b83791b9a1984331813a816b18dc34581d7016a124a0c0c237058a0e644e8827505fa20740a880ff0eea060404c8dd684fb1a1c7b1883d1c6a212c16081cf0fb24ea418b4275858a274411b8399290509c62b68511283d097e81880a919b5097628e8f19082e03f4689848d0a06457c2d142138b52084a12dc9ff13f225fc4a889f312de16b431e823313a509660e588a48483078c59e41cd85ae001418884df0399029636d880b05ae0e4c76a80a5039b07340ae807c8453059449c82270625088e115863a84333e84189420b86ce0da40274209896e15a42a7850710923d8a0f2c6a7115d071e3518b9b1d91068e253826126ee111472393668323129c1309377088a10348b49360820b217c436902c81f30b7ca4540df8caa2ada064c29301920a52061c7391ca621f4718408b81864a9c89f80f922b6090c1c982e5001202840168f3100560b7483486770cfe4d1406f870b01163e9c33586cb27f21132045c67f0cee1414581808a81bf030c004802b0e321c84799859f244a157a031c063124d030e12180f907260b7417280c31d4e06448ad8009014200b4798802b20d219dc0b8867f268a0ddc650824d07e618148f580de818703e4753824307260b740c8800922b60b94050802d0056030c36d83ef04be04143848718832305246d141059e62002412180f907260b7436d915b05ca028401683ef04be120c7538171005641a49a28377049a079493c85a10d96105406f40f982ce0022061c00902ce440a045c1cb1ca5020e63d82f31bbd002604580f90486020c33b838d072600240c8892d07761a7433a82710c2a09ac0e782db020a1c6400180c302ca1c6436d83771aae) (ReplayFast.packedGroup 6 0xec402789250d9a1a9405e8455148a01fc15586b7000a01dc0f08043062219fc28285990b3a36fc12c81cb27b20242027c03100421c5402886cd00961a1400989ef0d4a28a43b4895b076202f422a8a4500fe0aac35b81570dae013c113822f04560dfc3dd8a0b0142072c0b18d06809f00c49a4910b0d6e008402786f500c249ac08a946a817b0b6497881df0622088459e408f9e5612e402985f10edd01fe16483bf00fd02361a9878f11c501fe25c871b00a612e49b9404b94da004e01880210e2a0144347804b002627f451b8769077e25a405e9121148a2b2474093ad0ac20aac79291de802700c401086470096304c38a805100fe291443487e31042004c3af8ac880273f6420390090bf60aac84e801280ff3a0403f404b804200c438a8051182618643478647011a497474083bb07b229142ab84b7294e218442c8825100e3cac74b808f017a279c09186a51592111484e804b002502f601080310e2a01442ab84b70d1e304ca5388591e563a5c047801d02ae505441a8ac922422542047c9fd146e0b240ab90a4811b0084018871500a2304c30c868f055615d45228f69275a0eec1ec815100fe27f451b8769059225a480f82f7021101fe73f867f275a03ec0188f691e4a008438a83d9089e114c609800d05560144323850f00fe0234016808f0b46122c0b2816923e209fc24f8108811f129c2428ac9055a15843c3407f8b1e167c2dc40318e2a00c403f884d156a29bc53f86a30a1e068c52e8b09154501fe35c89a3017a00c4010807f145629f44c48a610d0a032c0ab808e8197032c539407f806202f400686b900421c5407a80f100fe2bbc0d183bb0396393407980fd14da298c2a08a4c81fb1a3c2878a8b27ea296a079ca370a1e28a203fc07f130503c60d180cb130e03cc4ca40cb806202f40068647019612a4255844f004218e40788a2914da21dc07e89b081eb00c405e800d004215d407a8a2914da261c53188770c72191c22789b1019612a425580fd841612841548c351d1d03d62ba80f51516068c52892ed150903d60788995034603ce4c292ed131d03c605e86390062003435c80210dae191c57793ad1cfe068c1dd81510cde19fc0658497095212ac216879b1f7603c41168a2710ee43744d78959041611540ef88ca81e318648dd904a81974eb42d191e71db902f60188aaf14f629ac0d18a5925da2a7a02cc9a3132500ee30f8a9e80631c54010803b26c600c4426899314d60f0c02c8a8928ba055ca2d884128f629644de89670ea612fc06540598a9a4b6418e815114b20df44de403180764d8c0188ab5132e29bc3448059151a0c7408d4059878629bc9fa81a314b900c6018868f166100c601d80590062055c5458a63034602f2065c3b1101e00de6e4803680634d8c03f8877019626c453187530966388c01840cba6c601fc31c823901962a2c2ab86090346296a065c3c321ba21dc047895f136a0ec44078753126212fc01b80bd94a24174542408f90ee1b4c2ab84b7127a3614a53883110be216418f82cd1cd501fe4c5898702ae516c0d1898480b318649b18fe50a9a3c9c18e83470776054421e883909de407c42c8663058a04dc4be403b947228d451b8a290076016403cce81145901663429363130618e42ab8efe807728e43429363130618e430c88bd117215f415282a30a3a28cc7408a2d0aae529c589894310c2146428b8279100e3544996864c806f18bc05484af01d2112a018c1a314990086a088059004201e40cf8031006e303c010815100b23da492e8d4d001a4f7c03f4037804201e402c871524ba00ec01b8ffb085a34e201dd25d1ed205449bb90f320820adc60f803b18e501e601080fd0042358c79a805900421b5c30387130cd202f42d180f103250166010859f00b205640dc816905c63ccc125867280b3023c065403180420164847803100b201e4075c3a702ca03aa03cc10f00b300c402c90d902d24c5a02cc031004201e483490ff00b203d435b94d9072901e6018836d004216742cf80f31e6a3ce404781130c0e1c141ca867f0a0a39b403c41139e723cd4389944b0d6e090c03c40cb8c8e3254248408f9e6a032c0598647011e512a079c0f317fa479a079c15902d20b8c339403b9f7a04cc6c88c9d1c3100c60798021006200ec62d80fda4ba504479240f3806200840c940318062008407990d901fa168c92e9075033d03f60788d6281e7008492e803b006200840798bb5011a453c059842d1ed201cc2d1820d001a27ec07e8111022632ec2ba8a86822704441fb8cbb0aea268207ec99d07ee2c2a079d411111500c68b48f3526c63c9401082470c92453c7998397215a1a749b18f3522d200ec018871501e603f42d18497090a044c5738ae915da273431a8c488227044c65b8cbb09ca32d207ecf33072e42b434e93630042453c8b486490e2a142c0068aaf01fa1a2c4fd86c7154e29ec426884b109216b4366872b238e399c50d84b914b2259c4598a8881fb278c34286c710961cac76f89dc81e7453c38a80f302da03f4285800d155e27ec5538ab114f626f484286c70b5a1b3425a88ea81fb168c62c80cf0862013c0b6814e81e71b5c03b86cb26ea168c62c846706b650a40e58dc51bbe06a465c403b806250441b64031804200ec01882d701e65044597934921e63fea079c03b0062)))) (q (q (q (ReplayFast.packedGroup 6 0xe0a079c01727b5024615b8d910005017e1118b3c80971aec40880e7039900c6343868b13b9005e02f8091002e00c407d8117023600ac02580f3021204dc07e89ab136a12dc44240fd8c6e0604a4b8a2d0f3a03f209bca311372535ca40412b8d3e18dc4e888011f3220cc806410992c6253c737895e81e71a7c015940d1a82404c07985770212258ca1a894e82131a7c809886f100e2eda025c09101f6005c018802b022e017c4df8a8b12d22a840848a37281a26541e7857715be52ec52d886f0096460a084ca8b021226fa08dc3af022e046c1cb80310056257c74a89548237046c0958135875e28da095c117025615dc08b8091023603ec00b83af110226aa095c11b00620ebc516411b872e045c018809102363d9c43983c71d2a47cc545411b802e0e5c08b80311d2a21944da41178062005c0098115951e044e0038aa481f700c409c80fa821f08c4550410987323a5207ac02b01e903ee07d8091002600ac4aa8017135628dc51d8031145a15dca4f886f1f32274451840fb80260244015801701eb29c453689b112b615eca4040318062366c01580170122004c07a92d9135e297c5c38a5a81eb00c4009865b0f61032ea5d949f022d031e55b8ead150100c6740845308ae100c22b84551b3600ac048805f002639fc01882b704ca0f741a582030baa35046ce8e050542310c15440319cfe19d4227805f05be00ac00b85930c9607fc98182450dd6476414b81e9069e448c03b928f02f1005e02f801300560014048801700620ea445192b3154a34ec7438a5f0c724cec5384031a732004c00b80c715022adc538850f0d4602440188b091549031e00b8013147600140488e8114e22a3c0ab83b525662a949998030802f031c07a83b50122032c07e802b000a017c36a92b3002e03ea07ec69f1de2527c1e3857700f228aa07dc69f05aa24745188a7714aa202c74084b314ce523c0dd40f5818e032c0028091146e29f408b8e8114da2a2c74a8adf072e4acc52d40cb812218dc015800500be0ea4749929518a2228c95981510776185469d80cb14fa25a452d8aa11d0208cc2d58a6d11f62a2a065c2d50d3e47cc437891d100e2edc4b140c7818e13840028013076a4acc3d840c78122186c02f82d5018e1aa404886370af21bec4378f9910da51dc78e8aa0818f1aa431b85790df629b41da891d14cd024602f80130daa2abc559869f012228d406382d508d20ed49cc8615153e29641e380cb14f615e448e90e68197202c18e84b314d6523c54440c78056259c0488a3500262acc4de8399018e3a5454440c7937a2abc345802b12ce024451a8399058a004c559869f078e5232048c091137a004c5598aaf0d3e017c18d802b075e366c4b38ac715122a7c809863f046616ac311886f1f32373c7398a5907ea460a048c05f06ee004c55986cf155e1a7c002802b0752314445192b312ce185454f8d4114b204d42d5863f105210fc6cd8a8880bf004c72e80910196017c0638aaf14f603d400283a91d264a5495983bb14b2054453d8d9b151219b421f87f721cd03d61bb89bd026a0f348658111169221b2063c0fb06da017c06580910026397407e886d018e2a8409589b914ee03d4367857309722dec46940fd8026397402f8e1b079a3bc2063c0fb00be032c04880131cba386c6cd886d100a1f9443788071f3221ac30b86cf01fa1a1c80392db0b760beca658ff1136a26cc10b80c706ba2c0c25c8305159e044445a84f481fb26fc53e8a8b097223a207dc0cb0122004c70d8e5d000a00ac1d48e93252a0b5c959801702a20eec77880fb123a296c53e80b71b362a2a07dc15114ee295405b80f59b362a1202fc0910026386c72e89fb13fa03d40098e5d13f618dc06589f113fa02443678e1b134a27dc6cd89f30f3a12e402f886c8197032c4fb80cb0026397470d809113f627f407a89a51d0227cc44f9497027103d601583a9252a0b5c00b83bb16be27da065c09106ee004c70d8e5d01960ea416b8c510c2a03d45578a9f026a247486540f58122032c6288615252a0eec7498151000a0ea495982d71d02004c70d8e5d1de206ec4358f0f027215dc56f82b114aa40a452d40cb81220ebc01580131cba0f3474083771c3604e406592b301e23bc40798adf14aa296ca4b89ae81e72a145459497136903c6544813508dd032e72e8671209a056433783cd03aa2bd4203883f12ca2aa454e92d7137502460098e5d012228dc4fe8aa1155e0f0427985ab0c6e21bc4358e79019603c4015896881e312cc4238ed7087a14e40a892028197004c72e8091146e2abc4fe84f310da2a842d582c90d9e386c7c186930f6d024600987b7002602445f58e5d16ae47cca21949715924e64565409194622dd44fb408d92662aa203fc22f24d5018638c80130e41014e0cd8380809f1a8c25c938700a5012e1fa8abe808749042d24037806e23b46ab40378352065c65140318026297a010c1330005004e018801313de008451482c90e2a0144609861900961a141df803713620e6c046901f022205440ab82ab0a9a291201bc013004200c438a8051145227bc025868518261da44ad857d076202f422a804f124a010c01b80510d9a1a144f786a51452291403f82ab02ae234456481cb1c4617ac25981d514d1010e009802100621c540288a2913de012c342876912b6) (ReplayFast.packedGroup 6 0xe417385150062200c02c8047001a013c53980998ad63932027c56f1c990126162823702ae013a01cc515008e016402485b1013200ac35c800d002e1b5422793630072152405184f91b62277c67891e70b021a6a051c2a90ab63862024c5b1001a14547c992b30056005c323804923c611549b18041038a05a40b684f9026615bc6b582f518ed02660158059008e003400b85151c9e39349b180410ade023e2c68dae810f0b14047404f87020cb402787a080b3011c00b808714d62a240158d9b07ca259c6098a3507321ae474082bb14f61a8c2b784b500b20f0c5ce8910810f005c04383e514d5021e015804714d6259c5ad8a35075e4c5c173804714d6153c015896716b628d4043856b181e377a043c3af002e48541b6888927d650341e9824b01a90176350805c808f021c6cd804705ce0452043c02b008e25b451d8399058a08dc5388f03151e011c53893ad008e25b451d8399058a08dc0a8815f02b60e043d08087002e28ec162896d046e0e641c087a1100a0f9404c8e43154902660aa86bd0776099410286450d92031c1aa80f916c5021e16286d3155a11b40ee407182a2151a023c071005615c400b8087008e04947408099146250d451a40998ae21a7c60383c712ba258c87384b50851021e5148c0712b501c617380711b3600c2038c571002e14c409c80478d3e1a2c57d83e5008e153c175813b0bda2f3a018c031150a2a2c0388a2d010e2a3c34f8017150604e48bd89d0810f2a140eb8a8b010e35344f986a5119a2a22043ca8526c62a240e9898a80e3005c018824d15062a147508071010e35349b18d910ee1021e5428399058a2062038c6230b562a2c34588df073208dc16286d3151e1a7c4e8877110320bf4409881d1f32086c1b0876f0eea214407288c91ec61b0c28d8736806300ac4af4017802e01c40ec80c1155e005c01885f928420b4a018c01701320304015803118260ebca118087131900c600b807127b6030479e80e1000600ac18580a306da303c5c08091026612e455786a3259e0db401889fb181e0b0c5bf8bd70ede259c54f878504ae038a051c0a3182503860608071002e4f6c0158f590bae0adc4218fd513f6303c0908fc11979028e03883d50145026603880171cbe0304038801727b600ac18580f101c202644b389bd153e2a2453581d712e50386038801701e22f2493080e11c96395422e8be881e3030452c40e1886a405a060c0c100e2005c9ed830b0daa03842d285a102d205cc0788f930dde17e438587110cea1ae430194170236298c6aa80f481e3005c03880e101e200ac18586d50cd21bb4385870f0c0a19240e080910006389409940f180e2030400b93db00563f5446c86b7187e0ef4337889d0a0247c408d40c180e2005c00685c311b102d635c8a0c80e3042407f80fd08ae00ac07880c101e601c400b8397075e05d474a8bc9026a26ac4aa8a31146a4fe405a410981fe03f422b802b018203cc00b800b02122f242029195194201ec9098f051bce35dc1298002821301c407880ff0aee06e407e84570056030400b80ab004a100c07d40ff8182005c2d340fd802e03f401580f101e601c407f8f0128460e5c74a81351356255451880b5146903fe52d89af12b2295405a8a5881fb005c06085a70182005c07e8f0102ea111a07ec01700e203c42bb8e53149a296c52a902914b103ee7298e4908b238c207acde519f614d46f140f181e6044c03840c180e203cc07880070182005c59387ff13ee00aca0684fe81e301c429880c102720ddc24b80170146508c1dd80f50d3e03c456f921114a903d65578adf14b5030601580f300e2044c07a8a3501ea0304341849701e618dc51889ab03da255207ac0f301fa03d407e80fb01e601c400b84b70c6e15dca1f8e950402032c3be94a5137103f607d8aaf01e601c434f8a6b096e2a7c4de8461094e2f9207dc0f300e214c44b4895b0212259a060c11701fa005c7c99417002e1bcc07986ef0c5a18547c9807102da227407f80c1072e044c0b9817701f604ac2aa830919b2061468440fb936228a453380fb12b5045e00b8fdc81fb03cc0388531022e04e407e4117822e166c28580f30182005c377862d0c2a1bcc7c9849700e21b4425b83af022604ac21f8555024e2ea44dc8aa103de2a7c518869f0c6e0b148cf412b94aa296c4d78a590256256208bc0171f26505c00b80710a62045c08d8138822f005c08b811b840e31fc63c8e28822f03cc07eca2901ea29aa07dc2c505f901c607e850b00e22a2c5478a8501f628b405183bb108a2a2207dc37701f503f60388a8b0056005c9ed89b5151e2a144af80b5151103ee0158071002e2a3c5458a2d078e4f6c4af89b529022a22051c01716dd01c603880171fb605a442b407181f6045c01580fd002e4f6c22a85a5023601dc0388523028205340f486310af2028c5a7930308e9046e00b8e812341045e00b8fdb02da215a07ec65b002e4f6c4d789b91b3626ac1e389bd002e4f6c4d89443137d012636a862b009103ee9d6801710ae054407d802b002e4f6c6cd8a71072e2a944e18a3b12da0b144918237290503ee552801727b629c407d89cb1e0218ac96c8449137e276471586a30a1e05bc23d839113c903ee6cd802b002e297c51d896d0c564b6422482c5046e0e6455b8a811c5612d43518151118a)) (q (ReplayFast.packedGroup 6 0xe2c0258478818f005c06383b504ea2aba063c4b723521ff443885690f8e14a44fb4093812603140608499009e20dc4df40c5802e3c4a060c0c1009e016452789af002e09b41da80c5002e09b42a78a5b1592289c52f925d07ae13344c28a570ad639ac42488c08183013c4d7801704da153c06040c584ea296a060c2d7000a0ebc00b826d00564f6c4119293252a50641e980eb056e38645f7906509f1001e00389e080b3005c78980c10062013c4da85671362153c27080588183030425c86d12732138428a80c50a9e031c9cc83b514b2296c351827d14a9031e2b38f6f15420d3454f40c594da29ac1a68a4c81834e640188a6314a22a240188a8b014f4fbc54240a38c8e121a04cc56f0ad62c12049c04f1379023e3978a66810f00ac4a74083809e270a018c04f089e005c74080830c8e2e8c73f8f6908a6152478982bb0a2a19fc33a84c30056366c04393990062162449f811d0b721214067842d051e3c1c8a893632216304c06984bc810f005c28a82bb13662b2c2b7936300824b3c6d84083889e15240b0808704ca020a043ce81009e005c22a8ac10c561ec41598017136e270c4d98bb9136100c61da93990c8e00ac00b80311272059424f8cf101ce4d8c1288cb0810b005c15b8c730e3e000a041c04f002e0acc4df8e810106011c4d88b591385020e00b82b3152e003c4db407795e22a3a038c55302ae15ac1788859294e195c32c90b90a7901765448d9b1469013e00b800f152e017455b8571009e49e4015896905ce1c7c55081e923b5017600b804f20e6003c536803124f200ac4b48a9700ba1ad478280711516366c2298a3707324eb40b48165080209fa038c56b0a9e2d6c6da8a37215a31ca02ec017009e41cc01892790056003c4b48a9705ce2a840f485d903ae35c46b9857f1ad9014e38f8e52809f013c7408017001e2a5c027805300ba00ac4b48d9b146e0e640388a6d0576156c60d8c1d14b61bac0b78e7680e3003c00b802b12d2013c6cd8a37073208dc1628a9700a601740a883810f463e64087405da3c6296c2ad8a6c80a7005c0078a97009e014c02e4059802e016202ec0171d02016615d85151c99014e2b78e8114f9013e00b802b001e25a454b82e7151615ac027805300b228dc55081d71bf635bc0f381e923b2456c03b9375010501660298017001e2a5c2b5802b12d20e646fd4053802e003c54b802b12d204d45ad8a6c809f005c0078a970a9e29b2024c56b0ae22a3a023c2110ade15c4540403987ca153c406400f802e003c7894031802e2c3a007c0391d0200c4023803905ce00ac007836d009e49740249169148a15ac0298d551452364c0ab85d7051233e47b58bf08093011c01c80590056003c027925d05ce1a2c1ec82b704e604e4024861d00ba15ac2a78db480bb353402e8a86809f003c01c8047005649741dd804f22d22914029895b1452390c53340538ad61b4425b805316b600744a8405385ce0db470f89e716f62d0a027c03900b20aa46278273096e1b4402482a112fe2f9c4c8404992a225946e3894a801f00e40238059005600c4173801726c601241548c4f07ca12dc36884cd2822013c4aa800f12c9013e5ad804e8093005c0159363056e000c0d784f91856389c2c38b9f1c8e05049ca8d1c806300e474082e7006201241ac803900b2011c00b85310ad600ac0299073010a04e44ad861d24ba0eec0389363099a28a41548a69073208dc7319283278d021600b83e509d9014e7d98647005615ac35b801700a601c49b180411a360aa42a78d4e80e315ac4f789e702ae047a029d1e1215a25444bf82b719250126173804700b200ac00b804900a615ac6928d4f06da3d649f5854f26c60aa427c405385ce00e4740803080930b9c01c80490c563a040188059002e49e40158f050072011c83982e711123a0435b86d50ad637946ec8d931bbe0f9415480a3027228a4324809302ae33e2024c2e700b200e47408017009222248398cf100a615ac6ea8dd909325352029c01714a2298c24c83e51ba5012617380170092491490a8d231a4a0f943b2404985ce0124029849900e215ac0184071802e34946a192130961014e00b8a4d14a20f942b58d4a8093005c9f580c51a4a34842b5892e807300e402c80470d1614540298a61005625740248a730a9e2d6c51580710d8e21447cc89d114ed01c6015800d0d4a2d844f88933056e023a024c02b12ba366c51583990091014e28a80390d161a8c2b786c7109621244298e790fa6021c6cd8085145200ac162895b00a60e6411b84f1070212cc0384085808e0164351851500721a2c363885110921f4c429884b1cf2021c6cd8f990ade003425a8525013200ac345801712aa1b4c1628b9d010902664e880531461021e351868b05ce021c0184053858a0e6411b80532311021e2b780870f1204e451440878da2021a024c8f514ed00e601c835913de0b9c01c8475096a1a8c2888359009235346cd89e70da60b1441e89f6809315bc351851100560d644a8854f0fce206c4e889f6807300ac02c8047001a0b9c01c80491086145401880a70779012601c8059008e0034024851505ce0264018404f8542260a024c04f007200ac05192b3072e0ebc17380310d161b442a78d7514c2256c51486a30091028e01582e70dd200c42a7895b027228a40c08a66809f) (ReplayFast.packedGroup 6 0x7c44a18ba30ab229ca07cc0132499030e06186b90d6a1adc4f88a7913120f24a598a7a81870f5401086b714ea004c7e940218d721ad435b8677018629e453e868501f22574010898928020e5c50d885f100a0e9c23a93ae80431adc07c8277004103e606186b714fa1ad453c86b913e21a74086898901f229ea086c67707aa436a07cc61917222fcc0f88825128621442c58d2c81871adc018402180c2008205ac43f0ab21b9415c405980b20972013c02700ea050c296406f88a2192c0988a911791009e0b8817302ca5024037859d26820034013885b0b3611f40d786cb01f22f245278eeb016a15d406140f9a2b60b5c753870d048101be42d94090b3a166c0b2847d1792293c5268a5f01da50ec9d68a50804f05cc0b294090b3616740a1806f0256009c08640ef979204c472b4027a4a2216c01380ef0d9614ac1ba813501f20034819821d182503e623e811d16962f246868c6701f104d61c986070c222b82037d4090b3a01ba095cc9f08a904a663380ec824f515408c41258aa6076a079c0f30e99048622a913903be44fc18b88e70a91003e00784ea823f003c0fb40c3801e030a080c00f020104760078dec8233003c1a34117801e305208ac00f0629043e007872880a3003c0284109801e072a07fc00f12e103f60078c9681f3003c21540f7801e2af207ac00f162903ce0078fbc81e3003c47c40ed801e2972073c00f11f9039600789fe81c7003c50840e1801e265a06fc00f15c503560078b1c81a7003c50a40d1801e2882067c00f1659031e0078ab8818b003c55840c1801e270205dc00f1391029e0078b008127003c537408f94560ecc5174061801e0182043c00f153102160078a8c8107003c55a40778d72019e0098eea80bf0b7c076405d80263eca00ed4e11ffe0fe2008cacb058a0e6c25a869700ba1a8c02f80110039017e2f385f30d21007636686fd0702178474e4011802205449d64011802201743518acb058a0e6c36684b50d2e00742f085e31f06217c371855700ed0076008805d0d462b2c162839b096a45bc34888590be63a5c1bd807728763972008c05d003a143c35180111e262b2c25a84e10026017c0078acb09c21a5c25a80111e260174351850f003a019c1cd82c50d9a17847c1883b10be212c37184eb2655019e00982c50736017c2f183bb0e221c3c302897480bf40cc34885ad1742003450b405d80223c4c56584b500ba004c81980670d62017c34885ad1675019e25a8a190b5a1ab4348805f8c322aba02ecacb058a0e6c25a869700ba288c3548b330ccd01765658e8d1cb90046565839b096a1a5c270857d0a1a157489382bb10be01740088b9b02790046270805f0d3a2824511801107762bba008c39b224e217c3ed86970aba2bf41fa88591d2e3cac28682c506f633042fa89510022283c97e8a03053627da02fc39b224e217c2ae850d058a1b3425a869717363e0a02ecacb0aba0e6c893885f096a1b34270857d057614340e3405983aa3c6420b8b3680ab004c0b09340809f017c135404b801e339a020c00f03ea2ae201cc00f038500c60078a7e8057003c247401f801e1c7402a4017856e0342007c017001e00ac4b34017809e005c0078086802f003c015895b2732007c00b8f13001e00ac018888712d100c6007802b12b1007e007802b0062257a007c04f003e003c018801714ca26c45318139145229c49cc8a4d087e0eb4535849902ae04641b789ef26c6261a00fc00f14d6003c00f86370c3a1b3c018801700724e645318a4d087e0eb424c81b50f92201c6e194cd049e023a01cc04f1361007e007801714c9003e02593990126012c9cc805d002e3174315800f003e001c02c804b002e317402e9399001e00e435086a50a9e15ac4d98085135200ac00b8fb324ba01041eb92cf1b6900e6344854f096e18ac00b8f631096214c78787d90e5a00e41fa856b0a764e4c7ca401f8d120f942a784b70d3e15a4283801f0fae125c01c83f51ea90176025939900cd012e00b8c5d0096016402e8082810b1adc10f408380ce00c400b86d514e629445458a4519fe0f9440584b310fe2a1202ec04b002e31740188a8b006229441bb80a700b9019e018804f1369012e041806700960304314801700b23c4c1d7940d009e02ec04289c281770f4c92e80bb14f9020e033804b0182005c62e85bd002e317437c804f075e50341e780df04ea25f2033c0c5018e019c02789bf0d3e0822033c0c700ce020a063c0c500ce005c0638a3b076a09d451b40c7818a019c060856b166a2acc3e38aa4810b00ac00b871f010a09d427f406780ce0312010c2b70041019e02580c100b2019c53e8629017729ec0fc82cd076d019e06084b700ce1fec2b58f7e80cf030403380bb0c5207e47cc9343153d02ee2d68629155e28dc31a823726e1019e02580c100ce13345544093809e26fa033c017059a0f947b783b7153d012e0608629018a012c03380bb167607e460940678126031c02580c5018218a402c80cf0d6e019c0e780f715422a7c0fc8a9c819f18a453e8a7903f229ea063c0c1018a024c0638e5c80cf00141d482d71022019c0e68128809703040628093018e012c05d888705a502ee4fe8119146d012e72e800505ae3ad41d494010d6a00c40258129017611e2025d29507520b5ca0080051d6a1904015803102b2))) (q (q (ReplayFast.packedGroup 6 0x9c53d406f80d22acc0138045018a28d42df85c1137a4b744b34069952a006c00981d9182500ce2a188b28053055c04d839b058a179c2f283810f4e4c6a013c027156603147408a890aae12dc2bb9049155d009e02e8a94804b43ac5cb80f280473c9433c8546803302fc7ce4001a0e606e40008069003216742cd814b00460d2411585210866009c7ab821503be098c22a847d179204c403a4023804a41cc2ce8001004601a400c814b005249a40379213006501be1328e1680530094839802300d21674014826500de1bd41178e1680df10ec70b4029a0e600640a580250002167489e8029004e00cc03d8215030a04fc70b8cdf0352395a019c23f03721bd45a680c906fd00a683981b9227a1674290820b012d0096012913d0051009600c800120e6008c03483dd004a4a7c1ed833b06721674005859b029604a408e81190066148457983751792017c0b88167014100ce5a580fb08662f2a014c019000241cc011806907ba00942ce83db067606e40a5800506ce082c09085210866009c014829115c2183403740298372174a012d073037208ac90c85d28047000400c808b01ae0d24909910b0fa2450a000c019029600041d88f56800300640a5807f00320ec4034913d20e6167400c83ab000208fc01240018032089c839859d00d244f4110836d075605d466d805f08aa05cc2cd825f02d202ac039807b004600049c2802584ca0f7470b40018b3a166c2be800107ba00cc012802906ca1d6c77280ee806702c40a3803280030a540598265004a38247088c6d17b60ffc0008e06815701cc03d80ab0031008e89e8019004601ec039822107620db435e85cf015717e4303817503e501fe1d8837480d301a483980f900ba009c36b80190b3a01fc1158227254e1c2c33486770cea0c5c301407fa0e6167437a81d9221501a600c83b120e616740ec836c804741cc00c86f50762484a00cc069044e41cc2ce814b02ee0dd483883030dea1484219802300324a2c6be8003030e04cc6404019a0e61674034822702960dd4181817703720064011800b0dea10cc29090710b36012c03f8167190204ac0558bab06820292095cc47168206741a08c448157135c5ca8d030682067412a407f8866149c5e48e57149e15e40204023a0e601a411386f5086606e4838859d0b364d8c35c8d7d0e1633240f18023015605e2034d0730b3a01a4290807f00ca06e4105816f01f200e49da82dd10f6091c095416f80ba00e49da83d10257061c07984ff012250c400b407fa0e6167403f836d012e01741ed80eb2151025e07c812b030101a6034814b1fc101be6418e331cae395411e8d0e80d3009c0348333029601bc1e880970d960dd204bd0730372167418b88f102f901be83981b9004e01a4199816f067616742cd83dd00724c0c478820b08aa149c219809700dd05be839859d02de4d8c01c831711e206e40be406980d2035c11582be80df2f24037807599022932034d07301f201a42ce8075045e0d9c001803905ba21ec12381331cad01d683980f900d2009c0a58375042a16742cd818b00ea10ec0ba817d2606450422a806f1cad062e37a907280d301a4839859d031601fc70b418ba0e603e47cb90f306d901a66be907301f2167403480031c2a04ce27f8579026501a66be907301f216741e5818b02d2059c034418b81f21ea4847836c830f064400141859a2a4bba0c0cf971c2d05fe52c80ed111a297a0bec20b06ce0a141d884370866149c0bc417b873a259a0bcc00317923862050c0a10e9104fe09f8221067905de1138cc282df0f4c07c4037806e2d120b6c93313f5058e38092f51de62932052ccd91ca60674684407d84861b6c40580a503be01f20acc9c5149a53844e3414f8cf653820a1d04b1056298a0a0d31307ea224209ec3250b8d04ee07c8013035504e62b885de826f4de4666932a80db209440393bb278e07ac14f806c826b0d4c435839b0bde3d94738412f801e04360308eea81bb10fc58c403d806200f42e08a8a807b03744df808300620eac030829f1e62296c072803d10c2265431c8619053e2ea46e7827904f6362c61c9225063221d2072c55928aa2a2a06ec031074a0a7c0308f3127820424004808b244a037202ac24d006100861ea80f88037019c007c6b70d720394009810d07aa003c2d290750b4e2b141b8400f821a0f5400d91e70d721adc87f80e50026008402a80eb06da04bc0078de5034e309a007c00f1a9a15d4729412f86da32f40078cd88037039402a810d0d721adc87f83d501ca004c0108677026a003409781bf0aea343400d8199187a12142d0413593f60444097ccdd0aea3fbc048412b81d6423a086c0f901cb3c4c08686b9026a04ac010812f0d722544010856f01ca0e5c728867728021ae435b87071c1a0e3c8438cd1031e06946a591e718650396010856f0d721a746fb83a713fa03944d28e7d10be2014696413582560434010867721b61c1c09a856f1ca104d601086b9025f14444fe412b8d6e0aea086c6b90d6e043483a8061025e0082086c0210d721adc08687070ade04440978e511c6e281c8df850d162e3552086c0612499030e2a9855d14c500c603080168043008401886b714e900c606186b70cee00c41ea90db12b900c635b89890d6e1ad400986b9018625740e88a4f006227c453c8a7d14f6) (ReplayFast.packedGroup 6 0x48c0068a26801329f42ba812502ae0e7454b80b51dc200345264007825e001c9e0824307563b547538c0300124a0400880a902d6059c13781df04ce009403192248023090c1d580071daa300c004928105ce09341bb806100160e843d687430f561d3c0088ea706fe0064766802301d6035c94582bc8033002c02d800300322ef40818bbe8013001c173824d06ee0eac030800b07421eb43a180111d4e057416b93c104863b546018703047605940b581e100424a2c48c802324320022011c0b9013e0632010c0070476078475393c107560574381816b0216059403082431daa0f7c03d8d010dbe16a429591ed1ffa450c05980948023001c753815d05ae0eac601801101d602f4016803d004601840f084570306042c010844d282e4fe4109403d800e3a9c60183ab002203ac1218ed505ae246422b82e706ee09340b58b1704de089c885926b080a04b403092e30016046c1d087ab0e9e041c641401188ae001c753815d27820eac945807b126243840088167244a00960308109114100460038ea702ba01ec1d58931101e004403080219a02060c36f85a910b62f22008c3ab000e203c753815d00f64a2c22b93c104863b5460186db02ca05142388061179233c41d581b9057a0022003c027025e001c008802528c900460978007151e036c0088839025e001c010803d02a2055452f8901105615647cf945b10b22a04795807d0bd61334556403d825e001c7f7802585ba3972010c12f156d001e00888390c32036c31b8007004a00841dd89451cda05441e68a03141e15dc2ac8f2c80430eac0108025825e0eac16e928b172e296c072946502a217a4545402194b6039490489fc800f001c1d580111072009496991f310d61caca539455004215645424025804a0eac94583bb128a4e7c4a280110aee0c34010402580220eac012803d07764b844a286010c1500f601280070756004441c92d323e621ac395882b28aa2a12012c3ab28aa0082008c0db01da0eac121803d23460eec02780250b8204bc00881510106001c345857d0c36021456f80b711763bec2b2836106be126c07880e71c1500f601e80d1009e1aac06d80df0b82035431b85771e16029a01ec04f0b82001c345800f007a22ec1e680e2804b0094027c12f018d009606d80ed01b6001c2e0804f0c36009402f83bb01fa3bea02fc68b07564b840698359079a22ea012c3ab0b82017c97080f5021e0094437405f81b6170402783bb0c36126477d404f825e033c06a80df152e10fc2a881b5004b201c8c54007818226fc2e08021025e0eac00383bb25c2270c1e689a4800f20e4097814310b239848f9800713b5008606d80210d0a1a2c05d402181b6009416e89af004203b2012c00f01b62944012803d8c6e15dc3624025825e036c52f4021825e036c52f90db07764b4c06d8a54803700840a480d900021d54013806107763aac25484a70dbe01945a6802506ce01dc001804f00360f4403f803d01fe4c4404886f101e615dc2ac8c6880370f7401c864b270a1214281801a809f414c22a805f00710096030802520a62e8c1ed40258042052475586df094e01841b6802500e619dc77580cc804b042405240238762013a010c021004624fc91680211e26018460d402380423c4c03084a51fe6306a010c0610b4a053425391a11d0204241a1401b9606395a009ca2f14522234515401180c20092006c027001a004a007c0a30046003c740801b08ea0084008400f801e0eec6aa811713ea028456581190022387c893847510b23a5ca67877e814735340508d55022e2b2c0148e1e814304bc011400f804603e400787bf2859003e0118475001e00466aa81171596004470f409b872e049a011c0231cba355408b8d4d1c3650ba00dc01b00473a0423a8e5d004615e427d83df0506018470a40238c96355474084750db2008c2bc806119ba026c088889913ee34bc71883fb1c25026e8298038812f154c549408b888a129c44b9367244a11aa007c00f15dd01fe1d5808a8027004c463407d8aa2037203dc3a500f901d632384908037006c09d407382d208a2034c6d7014501160098f3c80775154180402794d603140138069146a01cc022803b151101160228e8114f501ce0228a7b004e15ac7408a8880d301a44c9804514f6009c062868f22d22acc9da8a89096e07944578aa70d5605b2034c02700d22a242b580c510d221ac85f8ab3008a29ec037c0611f6501a65208045808a009c286856f018a2acc0348a8910d21f8c4a389fb282228d401dc157007651c2034c0c5004e157434780690dc6217c40281fd155d01a601380c50a1a01a452c829b153d01a61cb80c5004e15743479455146a05ec97e8141153d0116013850d0ade12d4062855d0d1e1be445686a9215640bc0828e8915121f9424b84f1031e4284313862512ce417c0bf4033878e04d2013c069156601cc3548027018a50bc544402780d2009c0198377008a01bc55980c50d1e0584a2a85c1072e259c31392df13f643ac4c94033946a01a455980730d5215e41e380c50066259c3cc86fe806701a455980730d5215e4037899300d22acc1e38a95018a04d437f89bd10d61cac825803314b101be0348ab3152a0f3c0378073083a21ac73c8075018a4eb48908151106a259a03ac069156601cc1e7841d10d61cac2db80c480e7)) (q (ReplayFast.packedGroup 6 0x1a9c046400380c2002406d8029072e4a2c15b80310042000c1e792cd05424b4c4b1400f800a0184007836d1bc900161d382d7005200740088061000e00145d8801f21e60eec2bb942f297629b40a98a66803f50bc1de4005800e01841d380050c6e4b142e291a3077a0eec01b401d825e00640048a9b0bb600740308e5d258a13fa008c12f0a620024014801f0022036c011895d136639f442c8e6116062aaa011c00901b600a431b943b0f3a21ac4d8872b005239f44ad40118052007c00c801114ea50ec5324011874e0b5c0048445094e00440458247258a3fac0b3816b0432168a00fc12f00521864540801d05ae0e9c538855703f6217c3ed8805026e2ada00ec12f022500660148553002a15ac00c85ed0c6a008c00e8a3310b23cac29d882d0966075451540198052154c00c8025003e15f4097871f005e15ac00486db1132091c30c8d5324f23d1401a8feb06d6003c6f1403582a2059c0b48f2d194e25b2017d0eb251605a46a94025803215ac01485530012007422288630e5a165c24b90310ad6007442c8e61002a00940658a3a804b00544aa856b003200a42a9801d10c61cb42cb84970b2a21643ac8861104a1de442f8009088a00942be86cd0c8e28a404784b700ea497405683bb015e122c14081ad1466101c4c183d713ce4244357813c803300a42a98015001218640d881b30032125c24e8591004622e445e801d004a218442f8859100e1f6c730802f147628a425b804309b2136c1fa803512aa00ec3a88eb105ce018401c403b9ea20a9c3274035815200fc034402f8aa617a40c48096804b3f3c014401d802a007401440198032008e09780290ad6008c00440198052005400c801da9c228a200cc0290c3246ea00ac009088a14c40148157002a04542f48019008601c40928a71130e00744ad40199e2600560ab8377001200a4890800d002a012c02085570bd1005600480290c320034253912102ae115c74a8901120a25b45388237221a1a3c0178ee10f4a24f443388610dfa17b4220844307fa0f0c41087730cbe0b3c16888972136009401a84070b8e2ab2006c647008a0032005d36313e5002600a800b0076298c01480091506538400c849910c61cb419a806f14e500ee00a8009003200a40308f131f6612642b58515099d002600a812f00160064014803b00ee00241558541148900ee02e80148057132c5424015802a29c40148015001600643008a62802b005401480190ac2002c30c86cd22d6218442c87c9100e3cac015803b0ebe372c21f865302a200f45818577282a147451d8aad05ba18d494e8fef0ca2093c4b6403d803200a401d875f0aee397201dc0290c3200642b0916b10c200ac40380290c32002ca658a8e8057002c0158a8f0032125c01486190ac245ac42c8e61002a00ec02c935914e500ee005802b151e00a430c80190ac245ac430868f150e3c7c1dd80290c320f1c5888a2d0c9601b4545402b803200ac014875f1b0a10fc30c856122d62184403882510b200540058ab71cba00ec556851d160500ee3ff89050052186436693bb253a01349e382790c962662015c019005215dc3af40159e2600a400580490e3e00642b08e52801700ac00d8a710052000454d80190932186455b8533155a0054005402b800200ac00c803b14ca3a04530827114d900ee74080190df200040238029209621647308861100e4e848c58a74805b0ec4498880f00d500a60308029025e076402840298126020c0148087018e1a7c594869f0ef500a604180c70052527c0008577010900a604980c710da2014000808501061a2434f8061204e18dc2bb8f0b118e0062011c0230052157406192d914c100a62be8052804715f438f8e530aba13840618a7123c650dc0a880130af63b2c70a879f12b60e5c01d401f8afa14c42a9801e803303b400c89af0046297c0168a27149a00a400d8a508033008c52f80190079010e30c94d0807b008c52f8753159200b6011812f14bd008e013804300aa0004076804f0c32294c2b8802313da026c96f402381da013c01682dd007a5194572802280ab00b42df8042809f1a3c526404381da18dc5288577008627b401e8ae502c5010e0768a550d1a0424264403d81da295434686190c6e00b49458933072e103c52b402381da008c59040378aee4bd2016c02d006e00042bb8a50806f289c076803702ae43149eb8a4c806f00dc016ca27078e00b40768a27008604d44df90e710d61cac0ac402d808600f4527802d0df20c7407b8052808715c4789403d8af21aa407686ff1e2632940e48a5a805b00b44f6403780022942016ca270662296a012c5e501021cf404e4023935e3654076402192fa03841cf894a803f04bc38f8007003e024408080170ad2177a00ec6d70c921ed200dce7f003319d40864011a28e4da2005c0c71502297c42a8ab68003000473f86750cfe19bc22993ad02be056c2278f2720a61b640308011006e05940b4800b0232127c7be834a800339fc33a80670cfe19bc2278f2708aa414c9d686d900c20f741ed81ff00220d3c961801b000100464ef8042800300042d0400980de020c0048a971516026430c801102ae51c45364011825e28da004ca8b14fa15d4004808314da44843af8a5a801325a40308083151629f402a800900222a5c097884313d6007451f4011825e) (q (ReplayFast.packedGroup 4 0x5c18e801912b625744468000803300a400a863700ae001200bc029002a18dc002801712b63d3c4f74017802e21ac3958029001a001488694e1000300044b040178052005431b800509e6015c4a84015801639740058009001a2adc00a905f25fa125c1fa8017133218e47688aa4802f002400680150db2226200ac00b00262a6c008800d0052010401c811f14e20c7404482cb2991004e000800c8023003400580010e3d00360058003151e18dc002802915161a7c490800315160024014800d10c2352448a811522422bfa006c0030016302c4da82d5151e00a431b8005100e003402b895e801b000c5458009005218641d88a8516fa0bec44783c48017003401480030036298c34786d7000a002444c895f0ed2002a006c00300360034007c0610121003600280030036262c11c800f001a0022007c00300122a142d5862f0152262c31c802914c618643668a8329c22184404843d001e125c23b91f104c1003e01494e110c2201c001898b0c7218643264005800628b400d8005000628b40148a3b0002004a002c0790007002400a8019000628bc002800d1475001600c8015000628bc0048029000a28ac514942f0d4e19f2002c029002a000ca1d8a28800700742bb8005005220e4030800901b6007431b8619001e000c92491d3002e) (ReplayFast.packedGroup 3 0x4e00040049437000e0014001802912be00ac4da4007800a00040978003005216fc5318a8f12be1a3c31b800713e64e7c32e94ab10de244c5424007800600042df83a7000a4a2c0074005800e0006004800d0002002c0028015078e00a436c86190022046441c8883295622644bf4011815218bc1d880e908a9002e0148009000a003400a8011000211241e3800b136200b45328a6714da240c09c400b80520024002800d002a4b6400580330026011a008c009001a4b640148015001600141e38013008e053c789400180520054008800d0072)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30677 : (runProg 6 (evenMask 217) (s30677,get4 s30677 0) p30677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h52 h64 h78 h96 h103 h106 h110 h111 h114 h120 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30677 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3743,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R (R Z5442 u32 32) u96 96),Z956,Z956⟩,⟨(R (R Z1762 u106 106) u114 114),Z6923,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u117 Z2742 117),(R (R Z7767 u64 64) u111 111),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4170,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R (R Z5624 u32 32) u96 96),Z1153,Z1153⟩,⟨(R u103 Z2007 103),(R (R Z7171 u64 64) u111 111),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u121 Z2945 121)⟩,⟨⟨Z450,(R (R Z4465 u32 32) u96 96),Z450,Z450⟩,⟨Z1317,(R (R Z5786 u106 106) u124 124),Z1317,Z1317⟩,⟨(R Z2236 u111 111),(R Z7369 u64 64),(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5214,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1472,(R Z6531 u64 64),Z1472,Z1472⟩,⟨Z2456,(R Z7587 u64 64),Z2456,Z2456⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3786,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1004 68),(R Z5506 u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1827 4),(R Z6981 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2759 53),(R Z7807 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z262 78),Z4278,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1186,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),Z1186,Z1186⟩,⟨(R Z2052 u39 39),(R Z7200 u52 52),(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u57 Z3001 57)⟩,⟨⟨(R Z544 u79 79),(R Z4588 u106 106),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1347,(R Z5849 u120 120),Z1347,Z1347⟩,⟨Z2273,Z7438,Z2273,Z2273⟩,(R (R (R Z3316 u96 96) u120 120) u124 124)⟩,⟨⟨(R u15 Z720 15),(R Z5288 u120 120),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z6685 u64 64),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨(R (R Z2501 u110 110) u111 111),Z7661,(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3840,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1056 117),Z5558,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),Z7042,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2843 117),(R Z7834 u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4386,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1235,(R (R Z5666 u106 106) u114 114),Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z7260,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3062⟩,⟨⟨(R u68 Z581 68),Z4707,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1377,(R Z6168 u64 64),Z1377,Z1377⟩,⟨Z2320,(R Z7475 u110 110),Z2320,Z2320⟩,Z3375⟩,⟨⟨(R u1 Z823 1),(R (R Z5350 u32 32) u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1566,Z6781,Z1566,Z1566⟩,⟨(R Z2634 u52 52),(R Z7696 u64 64),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3877,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1110,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1110,Z1110⟩,⟨Z1945,(R Z7126 u52 52),Z1945,Z1945⟩,(R u57 Z2926 57)⟩,⟨⟨(R u1 Z392 1),(R (R Z4440 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1277 121),(R Z5704 u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z7295,Z2189,Z2189⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z635 78),(R (R Z5120 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1410,Z6426,Z1410,Z1410⟩,⟨Z2365,Z7514,Z2365,Z2365⟩,Z3489⟩,⟨⟨Z901,(R Z5407 u114 114),Z901,Z901⟩,⟨Z1659,(R Z6871 u111 111),Z1659,Z1659⟩,⟨(R u53 Z2722 53),(R (R Z7728 u52 52) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3757,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z966,(R Z5478 u124 124),Z966,Z966⟩,⟨(R Z1787 u39 39),Z6935,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2747 117),(R Z7786 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z207 65),Z4198,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1163,(R (R (R Z5628 u32 32) u96 96) u120 120),Z1163,Z1163⟩,⟨(R u103 Z2022 103),Z7177,(R u103 Z2022 103),(R u103 Z2022 103)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u78 Z472 78),(R Z4475 u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1329,(R Z5796 u114 114),Z1329,Z1329⟩,⟨(R Z2241 u111 111),(R (R Z7394 u64 64) u110 110),(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3246⟩,⟨⟨(R u15 Z708 15),(R (R Z5238 u32 32) u96 96),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1485,(R Z6562 u52 52),Z1485,Z1485⟩,⟨Z2463,(R Z7625 u52 52),Z2463,Z2463⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z7000 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R Z7811 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z274 78),Z4309,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1198,(R (R (R Z5644 u32 32) u96 96) u124 124),Z1198,Z1198⟩,⟨(R u103 Z2061 103),Z7227,(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u4 Z551 4),Z4614,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1361,(R Z5865 u120 120),Z1361,Z1361⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7443 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,Z3325⟩,⟨⟨(R u15 Z724 15),Z5322,(R u15 Z724 15),(R u15 Z724 15)⟩,⟨Z1533,(R (R Z6697 u64 64) u110 110),Z1533,Z1533⟩,⟨(R Z2506 u110 110),(R Z7674 u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3599⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3858,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5582 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z7071,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2847 117),(R (R Z7841 u64 64) u111 111),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4415,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u57 Z1248 57),(R Z5670 u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2138,(R Z7268 u110 110),Z2138,Z2138⟩,(R (R Z3077 u52 52) u64 64)⟩,⟨⟨(R u68 Z589 68),Z4731,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1388,(R Z6218 u110 110),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z7479 u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3382⟩,⟨⟨(R u65 Z849 65),Z5361,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1570 15),(R Z6805 u64 64),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2648,Z7707,Z2648,Z2648⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3881,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1122,Z1122⟩,⟨Z1954,(R Z7135 u52 52),Z1954,Z1954⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4447 u32 32) u96 96) u114 114),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1290,(R (R Z5757 u106 106) u120 120),Z1290,Z1290⟩,⟨Z2196,(R Z7304 u111 111),Z2196,Z2196⟩,Z3197⟩,⟨⟨(R u78 Z681 78),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1423,(R Z6489 u64 64),Z1423,Z1423⟩,⟨Z2404,(R Z7544 u52 52),Z2404,Z2404⟩,Z3496⟩,⟨⟨(R Z916 u114 114),Z5423,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u65 Z1689 65),(R (R Z6883 u52 52) u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),(R Z7740 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z973 4),Z5486,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z1802 103),(R Z6943 u111 111),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u117 Z2751 117),(R (R Z7793 u64 64) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4214 u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1175,(R (R (R Z5632 u32 32) u96 96) u114 114),Z1175,Z1175⟩,⟨(R (R u103 Z2027 103) u111 111),(R Z7186 u52 52),(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u15 Z512 15),Z4510,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1336,(R Z5813 u120 120),Z1336,Z1336⟩,⟨Z2248,Z7403,Z2248,Z2248⟩,(R Z3261 u111 111)⟩,⟨⟨(R u15 Z712 15),(R (R Z5242 u32 32) u96 96),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1497,(R Z6597 u64 64),Z1497,Z1497⟩,⟨Z2472,Z7635,Z2472,Z2472⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R (R (R Z5515 u32 32) u96 96) u114 114),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R Z7027 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2805 u114 114) u120 120),(R (R Z7816 u64 64) u111 111),(R (R Z2805 u114 114) u120 120),(R (R Z2805 u114 114) u120 120)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4320 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1209,(R (R (R Z5648 u32 32) u96 96) u120 120),Z1209,Z1209⟩,⟨(R Z2082 u120 120),(R Z7235 u111 111),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z560 4),(R Z4636 u120 120),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1367,Z6006,Z1367,Z1367⟩,⟨Z2295,(R Z7452 u64 64),Z2295,Z2295⟩,Z3351⟩,⟨⟨(R u15 Z765 15),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u78 Z1543 78),(R Z6727 u110 110),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7679 u111 111),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3862,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1084,(R (R Z5590 u32 32) u96 96),Z1084,Z1084⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7112,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R Z2883 u64 64),(R (R Z7847 u64 64) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1254 57),(R Z5683 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2147,(R Z7284 u111 111),Z2147,Z2147⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z599,(R (R Z5089 u32 32) u96 96),Z599,Z599⟩,⟨Z1392,Z6270,Z1392,Z1392⟩,⟨Z2350,(R (R Z7484 u52 52) u110 110),Z2350,Z2350⟩,Z3417⟩,⟨⟨Z873,(R (R Z5378 u106 106) u120 120),Z873,Z873⟩,⟨Z1590,(R Z6826 u111 111),Z1590,Z1590⟩,⟨Z2663,(R Z7715 u111 111),Z2663,Z2663⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3885,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1126,Z1126⟩,⟨Z1969,(R Z7151 u64 64),Z1969,Z1969⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1299,(R (R Z5764 u106 106) u120 120),Z1299,Z1299⟩,⟨Z2212,(R Z7339 u110 110),Z2212,Z2212⟩,Z3206⟩,⟨⟨(R u78 Z689 78),Z5136,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1444 u124 124),Z6501,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R u15 Z2411 15),(R (R Z7562 u52 52) u110 110),(R u15 Z2411 15),(R u15 Z2411 15)⟩,Z3530⟩,⟨⟨Z935,(R (R Z5434 u32 32) u96 96),Z935,Z935⟩,⟨(R u65 Z1700 65),Z6906,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),(R Z7753 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3780,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z5500 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1815,Z6973,Z1815,Z1815⟩,⟨(R u53 Z2755 53),(R Z7801 u52 52),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z228,Z4258,Z228,Z228⟩,⟨Z1179,(R (R Z5636 u32 32) u96 96),Z1179,Z1179⟩,⟨Z2044,Z7193,Z2044,Z2044⟩,(R u121 Z2979 121)⟩,⟨⟨Z535,(R Z4558 u106 106),Z535,Z535⟩,⟨Z1340,Z5831,Z1340,Z1340⟩,⟨Z2258,(R Z7430 u110 110),Z2258,Z2258⟩,(R (R (R Z3312 u96 96) u120 120) u124 124)⟩,⟨⟨(R u15 Z716 15),(R (R Z5246 u32 32) u96 96),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1505,(R Z6666 u52 52),Z1505,Z1505⟩,⟨Z2497,(R Z7651 u64 64),Z2497,Z2497⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3833,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z5519 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1863 68),(R (R Z7033 u64 64) u110 110),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2810 53),(R (R Z7827 u110 110) u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4369 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1231 u120 120),(R (R Z5652 u32 32) u96 96),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R u57 Z2095 57),(R Z7244 u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z566 4),(R (R Z4682 u114 114) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1373,Z6110,Z1373,Z1373⟩,⟨Z2313,(R Z7466 u52 52),Z2313,Z2313⟩,Z3357⟩,⟨⟨(R u78 Z799 78),(R (R (R Z5346 u32 32) u96 96) u114 114),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1548 u96 96),Z6742,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2581 u52 52),(R (R Z7685 u52 52) u111 111),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3873,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1093,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1093,Z1093⟩,⟨Z1935,Z7120,Z1935,Z1935⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z378 68),(R (R Z4434 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1270 121),Z5691,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2157,(R (R Z7289 u64 64) u110 110),Z2157,Z2157⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z631 78),(R (R Z5115 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1398,(R Z6334 u110 110),Z1398,Z1398⟩,⟨Z2356,(R (R Z7488 u52 52) u64 64),Z2356,Z2356⟩,Z3460⟩,⟨⟨Z885,Z5389,Z885,Z885⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z6847 u64 64),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R (R Z2716 u114 114) u124 124),(R Z7724 u111 111),(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4138 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1130,(R (R Z5620 u32 32) u96 96),Z1130,Z1130⟩,⟨(R Z1974 u110 110),(R Z7166 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4461 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1310,(R (R (R Z5776 u106 106) u114 114) u124 124),Z1310,Z1310⟩,⟨Z2219,(R Z7350 u111 111),Z2219,Z2219⟩,Z3211⟩,⟨⟨(R u78 Z699 78),(R Z5189 u120 120),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1459,(R Z6519 u110 110),Z1459,Z1459⟩,⟨(R u15 Z2420 15),(R Z7576 u52 52),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3540⟩,⟨⟨Z944,(R (R Z5438 u32 32) u96 96),Z944,Z944⟩,⟨Z1726,(R Z6915 u52 52),Z1726,Z1726⟩,⟨(R u117 Z2737 117),(R Z7762 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3746,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z958,(R Z5451 u124 124),Z958,Z958⟩,⟨(R (R Z1763 u106 106) u114 114),(R Z6929 u111 111),(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u117 Z2743 117),(R (R Z7768 u52 52) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4174 u120 120),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1157,(R (R Z5625 u32 32) u96 96),Z1157,Z1157⟩,⟨(R u103 Z2009 103),(R (R Z7172 u52 52) u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2946⟩,⟨⟨(R Z461 u14 14),(R (R Z4466 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1325,(R Z5792 u120 120),Z1325,Z1325⟩,⟨(R Z2237 u111 111),(R Z7376 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3237⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R (R Z5222 u32 32) u96 96),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1473,Z6546,Z1473,Z1473⟩,⟨Z2458,(R Z7596 u64 64),Z2458,Z2458⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3787,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1006 68),(R Z5507 u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1831 4),(R Z6988 u110 110),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2760 53),(R Z7808 u110 110),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4290 u114 114),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1189,(R (R (R Z5641 u32 32) u96 96) u114 114),Z1189,Z1189⟩,⟨(R Z2055 u39 39),(R Z7201 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z545 u79 79),Z4594,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1349,(R Z5851 u124 124),Z1349,Z1349⟩,⟨Z2275,Z7439,Z2275,Z2275⟩,Z3317⟩,⟨⟨(R u15 Z721 15),Z5306,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6686 u64 64),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z7663 u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3841,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1058 117),(R Z5560 u114 114),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z7048,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7836 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4398 u114 114),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u57 Z1239 57),(R Z5667 u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),(R Z7262 u111 111),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R Z3073 u52 52) u64 64)⟩,⟨⟨(R u68 Z583 68),Z4708,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1379,Z6186,Z1379,Z1379⟩,⟨Z2321,(R Z7476 u111 111),Z2321,Z2321⟩,Z3376⟩,⟨⟨(R u65 Z840 65),(R (R Z5351 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1567 15),Z6787,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2635 u52 52),Z7700,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3878,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1114,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1114,Z1114⟩,⟨Z1948,Z7129,Z1948,Z1948⟩,(R u57 Z2927 57)⟩,⟨⟨(R u1 Z395 1),(R (R Z4442 u32 32) u96 96),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1279 121),(R Z5705 u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2191,Z7296,Z2191,Z2191⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5121 u32 32) u96 96) u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1415 u32 32),(R Z6442 u52 52),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R Z2370 u14 14),(R Z7520 u52 52),(R Z2370 u14 14),(R Z2370 u14 14)⟩,Z3491⟩,⟨⟨(R Z913 u114 114),(R Z5413 u120 120),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u1 Z1663 1),(R Z6873 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2723 53),(R (R Z7729 u64 64) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3758,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z967,Z5480,Z967,Z967⟩,⟨(R Z1790 u39 39),Z6937,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2748 117),(R Z7787 u110 110),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4202 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1164,(R (R (R Z5629 u32 32) u96 96) u124 124),Z1164,Z1164⟩,⟨(R (R u103 Z2024 103) u111 111),Z7179,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u78 Z478 78),Z4478,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1330,(R Z5807 u120 120),Z1330,Z1330⟩,⟨Z2242,(R (R Z7395 u52 52) u111 111),Z2242,Z2242⟩,(R Z3258 u111 111)⟩,⟨⟨(R u15 Z709 15),(R (R Z5239 u32 32) u96 96),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1487,(R Z6568 u64 64),Z1487,Z1487⟩,⟨Z2465,(R (R Z7629 u64 64) u110 110),Z2465,Z2465⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),(R (R Z5512 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R Z7006 u111 111),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2787 117),(R (R Z7812 u110 110) u111 111),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z277,Z4311,Z277,Z277⟩,⟨(R Z1203 u32 32),(R (R Z5645 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2065 103),Z7229,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u57 Z3012 57)⟩,⟨⟨(R u4 Z554 4),Z4619,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1362,(R Z5871 u120 120),Z1362,Z1362⟩,⟨(R (R Z2292 u106 106) u124 124),Z7448,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,Z3331⟩,⟨⟨(R u15 Z725 15),(R (R Z5327 u32 32) u96 96),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u78 Z1534 78),(R (R Z6700 u64 64) u110 110),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7675 u111 111),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3601⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3859,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5583 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z7077,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R (R Z7842 u52 52) u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z365 68),Z4420,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u57 Z1250 57),Z5673,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2140,(R Z7271 u64 64),Z2140,Z2140⟩,(R (R Z3078 u52 52) u64 64)⟩,⟨⟨(R u68 Z590 68),(R (R Z5060 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1389,(R Z6226 u52 52),Z1389,Z1389⟩,⟨(R Z2346 u110 110),(R Z7480 u111 111),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3412⟩,⟨⟨(R u65 Z851 65),Z5362,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1571,Z6821,Z1571,Z1571⟩,⟨Z2649,(R Z7708 u110 110),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3882,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R (R (R (R Z5613 u32 32) u96 96) u106 106) u120 120),Z1123,Z1123⟩,⟨Z1962,(R Z7136 u64 64),Z1962,Z1962⟩,(R u121 Z2931 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4450 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1291,(R (R Z5758 u106 106) u124 124),Z1291,Z1291⟩,⟨Z2198,(R Z7305 u52 52),Z2198,Z2198⟩,Z3199⟩,⟨⟨(R u78 Z683 78),(R (R Z5125 u32 32) u96 96),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1441 u96 96),(R Z6491 u64 64),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u15 Z2405 15),(R Z7558 u111 111),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3498⟩,⟨⟨Z917,(R Z5428 u124 124),Z917,Z917⟩,⟨(R u65 Z1692 65),Z6901,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2727 53),Z7743,(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3775,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),Z5487,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z1803 103),(R Z6944 u52 52),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u117 Z2752 117),(R (R Z7794 u52 52) u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4222,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1176,(R (R Z5633 u32 32) u96 96),Z1176,Z1176⟩,⟨(R (R u103 Z2028 103) u111 111),(R Z7187 u64 64),(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,(R u57 Z2954 57)⟩,⟨⟨Z517,Z4512,Z517,Z517⟩,⟨Z1337,(R Z5815 u124 124),Z1337,Z1337⟩,⟨Z2250,Z7425,Z2250,Z2250⟩,(R Z3263 u111 111)⟩,⟨⟨(R u15 Z713 15),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1498,(R Z6622 u52 52),Z1498,Z1498⟩,⟨(R Z2475 u64 64),(R Z7640 u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5516 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R Z7028 u111 111),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2806,(R (R Z7817 u52 52) u64 64),Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),(R Z4346 u114 114),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1211,(R (R (R Z5649 u32 32) u96 96) u120 120),Z1211,Z1211⟩,⟨Z2083,(R Z7237 u64 64),Z2083,Z2083⟩,Z3024⟩,⟨⟨(R u4 Z561 4),(R Z4638 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1368,(R Z6022 u52 52),Z1368,Z1368⟩,⟨Z2297,(R Z7458 u111 111),Z2297,Z2297⟩,Z3352⟩,⟨⟨(R u15 Z767 15),(R (R Z5343 u32 32) u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1544,(R Z6730 u64 64),Z1544,Z1544⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3863,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1087,(R (R Z5591 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u117 Z1914 117),(R Z7114 u110 110),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2885 u52 52) u64 64),(R (R (R Z7850 u64 64) u110 110) u111 111),(R (R Z2885 u52 52) u64 64),(R (R Z2885 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1256,Z5685,Z1256,Z1256⟩,⟨Z2149,(R Z7285 u52 52),Z2149,Z2149⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u15 Z612 15),Z5101,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1393,(R Z6282 u111 111),Z1393,Z1393⟩,⟨Z2351,(R (R Z7485 u64 64) u110 110),Z2351,Z2351⟩,Z3418⟩,⟨⟨Z877,(R (R Z5379 u106 106) u124 124),Z877,Z877⟩,⟨Z1592,(R Z6828 u64 64),Z1592,Z1592⟩,⟨Z2665,Z7718,Z2665,Z2665⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3886,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R (R Z5617 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z1971 u110 110),(R Z7159 u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1300,(R Z5766 u106 106),Z1300,Z1300⟩,⟨Z2213,(R Z7340 u111 111),Z2213,Z2213⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z690 78),(R Z5168 u120 120),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1445 u96 96) u124 124),Z6510,(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2413,(R (R Z7564 u52 52) u111 111),Z2413,Z2413⟩,Z3531⟩,⟨⟨Z938,(R (R Z5435 u32 32) u96 96),Z938,Z938⟩,⟨Z1706,Z6912,Z1706,Z1706⟩,⟨(R u53 Z2732 53),(R Z7758 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3782,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5502,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1818,Z6976,Z1818,Z1818⟩,⟨(R u53 Z2756 53),(R Z7804 u110 110),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4262 u32 32) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1180,(R (R Z5637 u32 32) u96 96),Z1180,Z1180⟩,⟨Z2046,Z7197,Z2046,Z2046⟩,(R (R (R Z2998 u106 106) u114 114) u124 124)⟩,⟨⟨(R Z540 u79 79),(R (R Z4566 u106 106) u114 114),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1341,(R Z5834 u120 120),Z1341,Z1341⟩,⟨Z2259,(R Z7431 u111 111),Z2259,Z2259⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u15 Z717 15),(R Z5248 u106 106),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1507,(R Z6673 u110 110),Z1507,Z1507⟩,⟨Z2498,Z7655,Z2498,Z2498⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3835,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1039 53),(R (R Z5520 u32 32) u96 96),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1864 68),(R (R Z7034 u52 52) u111 111),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2817 53),(R (R Z7831 u64 64) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4370 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z5663 u106 106),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R u121 Z2121 121),(R Z7245 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z574 68),(R Z4692 u114 114),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1374,Z6146,Z1374,Z1374⟩,⟨Z2316,(R Z7467 u64 64),Z2316,Z2316⟩,Z3359⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5347 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1553,(R Z6745 u111 111),Z1553,Z1553⟩,⟨(R Z2582 u52 52),(R (R Z7686 u64 64) u111 111),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3635⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3874,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1098,(R (R (R Z5595 u32 32) u96 96) u124 124),Z1098,Z1098⟩,⟨Z1937,Z7123,Z1937,Z1937⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z379 68),(R (R Z4436 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1271 121),(R (R Z5694 u114 114) u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2159,(R (R Z7290 u52 52) u111 111),Z2159,Z2159⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1403,(R Z6342 u52 52),Z1403,Z1403⟩,⟨Z2359,Z7504,Z2359,Z2359⟩,Z3470⟩,⟨⟨Z888,Z5396,Z888,Z888⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6855 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2717 u120 120) u124 124),(R Z7725 u52 52),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4139 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1132,Z1132⟩,⟨(R Z1975 u110 110),(R (R Z7167 u110 110) u111 111),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4462 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1311,(R (R Z5780 u106 106) u124 124),Z1311,Z1311⟩,⟨Z2223,(R Z7352 u64 64),Z2223,Z2223⟩,(R Z3232 u64 64)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5191 u124 124),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1469,(R Z6521 u111 111),Z1469,Z1469⟩,⟨(R Z2422 u39 39),(R Z7577 u64 64),(R Z2422 u39 39),(R Z2422 u39 39)⟩,Z3546⟩,⟨⟨Z945,(R (R (R Z5439 u32 32) u96 96) u120 120),Z945,Z945⟩,⟨Z1729,(R Z6916 u64 64),Z1729,Z1729⟩,⟨(R u117 Z2738 117),(R (R Z7763 u110 110) u111 111),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3749,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z961,(R (R Z5470 u106 106) u124 124),Z961,Z961⟩,⟨(R (R Z1764 u106 106) u114 114),(R Z6931 u64 64),(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨(R u117 Z2744 117),(R Z7774 u52 52),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4178 u124 124),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1160,(R (R (R Z5626 u32 32) u96 96) u114 114),Z1160,Z1160⟩,⟨(R u103 Z2010 103),Z7173,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z462 u14 14),(R (R Z4467 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1327,(R Z5793 u124 124),Z1327,Z1327⟩,⟨(R Z2238 u111 111),(R (R Z7392 u110 110) u111 111),(R Z2238 u111 111),(R Z2238 u111 111)⟩,Z3242⟩,⟨⟨(R u15 Z706 15),(R (R Z5235 u32 32) u96 96),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1475,Z6549,Z1475,Z1475⟩,⟨Z2459,(R Z7608 u110 110),Z2459,Z2459⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3789,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1008 68),Z5508,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1833 4),(R Z6989 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2761 53),(R Z7809 u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u78 Z268 78),Z4294,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1192,(R (R (R Z5642 u32 32) u96 96) u114 114),Z1192,Z1192⟩,⟨(R u103 Z2057 103),Z7220,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z3003 57)⟩,⟨⟨Z546,(R Z4598 u114 114),Z546,Z546⟩,⟨Z1355,(R (R Z5854 u114 114) u124 124),Z1355,Z1355⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7441 u111 111),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,Z3321⟩,⟨⟨(R u15 Z722 15),(R (R Z5314 u32 32) u96 96),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1531,(R (R Z6690 u110 110) u111 111),Z1531,Z1531⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z7666 u64 64),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3854,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1062 117),(R Z5562 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7052 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2845 117),(R (R Z7837 u110 110) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4406 u120 120),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),(R (R Z5668 u106 106) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2131 u106 106),(R Z7263 u52 52),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R (R Z3074 u52 52) u64 64)⟩,⟨⟨(R u68 Z586 68),(R Z4719 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1384,Z6194,Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7477 u52 52),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3378⟩,⟨⟨(R u65 Z843 65),Z5356,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1568,(R Z6791 u52 52),Z1568,Z1568⟩,⟨(R Z2637 u52 52),(R Z7701 u110 110),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3879,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1116,Z1116⟩,⟨Z1949,Z7132,Z1949,Z1949⟩,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z396 1),(R (R Z4444 u32 32) u96 96),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1280 121),(R Z5753 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2194,Z7298,Z2194,Z2194⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z679 78),(R (R Z5122 u32 32) u96 96),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1420 u32 32),(R Z6482 u111 111),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2371 u14 14),(R Z7530 u64 64),(R Z2371 u14 14),(R Z2371 u14 14)⟩,Z3493⟩,⟨⟨(R Z914 u114 114),(R Z5414 u120 120),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u1 Z1666 1),(R (R Z6878 u110 110) u111 111),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u53 Z2724 53),(R (R Z7731 u64 64) u111 111),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3759,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z968,(R Z5484 u120 120),Z968,Z968⟩,⟨(R u103 Z1796 103),Z6941,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u117 Z2749 117),(R Z7788 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4203 u32 32) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1169,(R (R Z5630 u32 32) u96 96),Z1169,Z1169⟩,⟨(R (R u103 Z2025 103) u111 111),(R Z7184 u110 110),(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,(R u57 Z2951 57)⟩,⟨⟨(R Z490 u106 106),Z4506,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1331,Z5810,Z1331,Z1331⟩,⟨Z2243,(R (R Z7396 u64 64) u111 111),Z2243,Z2243⟩,Z3259⟩,⟨⟨(R u15 Z710 15),(R (R Z5240 u32 32) u96 96),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1495,Z6578,Z1495,Z1495⟩,⟨Z2467,(R (R Z7630 u52 52) u111 111),Z2467,Z2467⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),(R (R Z5513 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z7008 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2788 117),(R (R Z7814 u64 64) u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z4314,Z281,Z281⟩,⟨(R Z1207 u32 32),(R (R Z5646 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2067,Z7232,Z2067,Z2067⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z555 4),(R Z4628 u114 114),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1363,(R Z5872 u124 124),Z1363,Z1363⟩,⟨(R Z2293 u124 124),(R Z7449 u110 110),(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3337⟩,⟨⟨(R u15 Z730 15),Z5332,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1535,(R (R Z6702 u52 52) u111 111),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7677 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3602⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3860,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7080 u52 52),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R (R Z2880 u52 52) u64 64),(R (R Z7843 u110 110) u111 111),(R (R Z2880 u52 52) u64 64),(R (R Z2880 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4422 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1251 57),Z5680,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2141,(R Z7275 u111 111),Z2141,Z2141⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z592 68),(R Z5063 u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1390,Z6246,Z1390,Z1390⟩,⟨(R Z2347 u111 111),(R Z7482 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,Z3413⟩,⟨⟨Z859,(R Z5373 u106 106),Z859,Z859⟩,⟨(R u15 Z1572 15),Z6823,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2660,(R Z7711 u64 64),Z2660,Z2660⟩,Z3689⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3883,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R (R (R Z5614 u32 32) u96 96) u106 106) u124 124),Z1124,Z1124⟩,⟨Z1963,(R Z7144 u64 64),Z1963,Z1963⟩,(R u121 Z2932 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z4451 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1294,(R Z5759 u106 106),Z1294,Z1294⟩,⟨Z2207,(R Z7306 u64 64),Z2207,Z2207⟩,Z3202⟩,⟨⟨(R u78 Z684 78),(R (R Z5126 u32 32) u96 96),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z6492 u64 64),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2407,(R Z7559 u52 52),Z2407,Z2407⟩,Z3505⟩,⟨⟨Z919,(R (R Z5431 u32 32) u96 96),Z919,Z919⟩,⟨(R u65 Z1694 65),Z6902,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2728 53),(R Z7744 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),Z5492,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1805,(R Z6945 u64 64),Z1805,Z1805⟩,⟨Z2753,(R (R Z7795 u64 64) u111 111),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z219 65),Z4251,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1177,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1177,Z1177⟩,⟨(R (R u103 Z2029 103) u111 111),Z7190,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,(R u57 Z2955 57)⟩,⟨⟨Z523,(R Z4554 u106 106),Z523,Z523⟩,⟨Z1338,Z5821,Z1338,Z1338⟩,⟨Z2254,Z7428,Z2254,Z2254⟩,Z3293⟩,⟨⟨(R u15 Z714 15),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1499,(R Z6628 u64 64),Z1499,Z1499⟩,⟨(R Z2477 u64 64),(R Z7641 u52 52),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3582⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1030 53),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1860 68),(R (R Z7031 u110 110) u111 111),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2807 53),(R Z7821 u52 52),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R Z4354 u120 120),Z334,Z334⟩,⟨(R Z1229 u96 96),(R (R (R Z5650 u32 32) u96 96) u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 Z2086 57),Z7241,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z563 4),(R Z4640 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1370,Z6078,Z1370,Z1370⟩,⟨Z2299,(R Z7459 u52 52),Z2299,Z2299⟩,Z3353⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5344 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u78 Z1545 78),Z6734,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7682 u110 110) u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3621⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3866,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1088,(R (R (R Z5592 u32 32) u96 96) u114 114),Z1088,Z1088⟩,⟨(R u117 Z1917 117),(R Z7115 u111 111),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2914 57),(R (R (R Z7851 u52 52) u64 64) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1265 121),Z5686,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,(R (R Z7287 u110 110) u111 111),Z2151,Z2151⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u15 Z614 15),(R (R Z5102 u32 32) u96 96),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1394,(R Z6286 u52 52),Z1394,Z1394⟩,⟨Z2353,(R (R Z7486 u52 52) u111 111),Z2353,Z2353⟩,Z3420⟩,⟨⟨Z879,(R Z5381 u106 106),Z879,Z879⟩,⟨Z1594,Z6831,Z1594,Z1594⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7720 u111 111),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3915,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,(R (R Z5618 u32 32) u96 96),Z1128,Z1128⟩,⟨(R Z1972 u110 110),(R Z7160 u111 111),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1302,(R (R Z5771 u106 106) u124 124),Z1302,Z1302⟩,⟨Z2215,(R Z7342 u64 64),Z2215,Z2215⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z692 78),(R Z5182 u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R Z1446 u96 96) u124 124),Z6513,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u15 Z2414 15),(R (R Z7565 u64 64) u111 111),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3534⟩,⟨⟨Z941,(R (R Z5436 u32 32) u96 96),Z941,Z941⟩,⟨Z1712,(R Z6913 u110 110),Z1712,Z1712⟩,⟨(R u53 Z2735 53),(R Z7759 u110 110),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3783,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z999 68),(R (R Z5503 u120 120) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1822 4),(R Z6978 u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2757 53),(R Z7805 u111 111),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4263 u32 32) u96 96),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1181,(R (R (R Z5638 u32 32) u96 96) u114 114),Z1181,Z1181⟩,⟨Z2047,(R Z7198 u110 110),Z2047,Z2047⟩,Z2999⟩,⟨⟨(R Z541 u79 79),(R (R Z4578 u106 106) u124 124),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1342,(R Z5835 u124 124),Z1342,Z1342⟩,⟨Z2264,(R Z7432 u52 52),Z2264,Z2264⟩,(R (R Z3314 u96 96) u120 120)⟩,⟨⟨(R u15 Z718 15),(R Z5281 u120 120),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1509,(R Z6677 u111 111),Z1509,Z1509⟩,⟨Z2499,(R Z7658 u52 52),Z2499,Z2499⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3837,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1044,Z5530,Z1044,Z1044⟩,⟨Z1871,(R (R Z7035 u64 64) u111 111),Z1871,Z1871⟩,⟨(R u53 Z2819 53),(R (R Z7832 u52 52) u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4371 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5664 u106 106),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R u121 Z2123 121),(R Z7247 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u68 Z577 68),Z4702,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1375,Z6150,Z1375,Z1375⟩,⟨Z2318,(R Z7472 u52 52),Z2318,Z2318⟩,Z3372⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5348 u32 32) u96 96) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1564,(R Z6747 u64 64),Z1564,Z1564⟩,⟨Z2585,(R (R Z7687 u52 52) u64 64),Z2585,Z2585⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3875,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1101,(R (R Z5596 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1939,(R Z7124 u110 110),Z1939,Z1939⟩,(R u57 Z2921 57)⟩,⟨⟨Z387,(R (R Z4438 u32 32) u96 96),Z387,Z387⟩,⟨(R u121 Z1274 121),Z5701,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2161,(R (R Z7291 u64 64) u111 111),Z2161,Z2161⟩,Z3158⟩,⟨⟨(R u78 Z633 78),(R (R Z5118 u32 32) u96 96),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1404,Z6378,Z1404,Z1404⟩,⟨Z2360,(R Z7510 u52 52),Z2360,Z2360⟩,Z3471⟩,⟨⟨Z891,(R (R Z5404 u114 114) u120 120),Z891,Z891⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6860 u111 111),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7726 u64 64),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4140 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1135,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1135,Z1135⟩,⟨(R Z1976 u110 110),(R (R Z7168 u52 52) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u121 Z2943 121)⟩,⟨⟨Z436,(R (R Z4463 u32 32) u96 96),Z436,Z436⟩,⟨Z1313,(R (R (R Z5783 u106 106) u120 120) u124 124),Z1313,Z1313⟩,⟨Z2224,(R Z7361 u64 64),Z2224,Z2224⟩,(R Z3233 u64 64)⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R Z5195 u32 32) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1470,(R Z6526 u52 52),Z1470,Z1470⟩,⟨Z2454,Z7579,Z2454,Z2454⟩,Z3547⟩,⟨⟨Z952,(R (R (R Z5440 u32 32) u96 96) u124 124),Z952,Z952⟩,⟨Z1734,Z6917,Z1734,Z1734⟩,⟨(R u117 Z2740 117),(R (R Z7764 u52 52) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3756,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z964,Z5476,Z964,Z964⟩,⟨Z1765,Z6934,Z1765,Z1765⟩,⟨(R u117 Z2745 117),(R Z7775 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4194,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1161,(R (R Z5627 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u103 Z2016 103),Z7176,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z466 u14 14),(R (R Z4468 u32 32) u96 96),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1328,Z5795,Z1328,Z1328⟩,⟨(R Z2240 u111 111),(R (R Z7393 u52 52) u110 110),(R Z2240 u111 111),(R Z2240 u111 111)⟩,Z3244⟩,⟨⟨(R u15 Z707 15),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1476,(R Z6558 u111 111),Z1476,Z1476⟩,⟨Z2461,(R Z7616 u52 52),Z2461,Z2461⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1010 68),(R (R Z5509 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1836 4),(R Z6991 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2762 53),(R Z7810 u52 52),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4302 u124 124),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1195,(R (R (R Z5643 u32 32) u96 96) u120 120),Z1195,Z1195⟩,⟨(R u103 Z2058 103),(R Z7224 u111 111),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z548 4),(R Z4610 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1358,(R (R Z5861 u114 114) u124 124),Z1358,Z1358⟩,⟨(R Z2290 u106 106),(R Z7442 u52 52),(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3323⟩,⟨⟨(R u15 Z723 15),Z5319,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u78 Z1532 78),(R (R Z6694 u52 52) u110 110),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z7672 u64 64),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3856,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1064 117),Z5580,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z7067 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7839 u64 64) u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4413,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1244 57),(R (R Z5669 u106 106) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2137,(R Z7264 u64 64),Z2137,Z2137⟩,(R Z3075 u64 64)⟩,⟨⟨(R u68 Z587 68),(R Z4720 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1386,Z6210,Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z7478 u64 64),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3380⟩,⟨⟨(R u65 Z845 65),(R Z5359 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u15 Z1569 15),(R Z6792 u64 64),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2639,(R Z7704 u64 64),Z2639,Z2639⟩,Z3671⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3880,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R (R (R (R Z5611 u32 32) u96 96) u106 106) u114 114),Z1121,Z1121⟩,⟨Z1951,(R Z7133 u110 110),Z1951,Z1951⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4446 u32 32) u96 96) u114 114),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1288,(R Z5756 u106 106),Z1288,Z1288⟩,⟨Z2195,(R Z7303 u110 110),Z2195,Z2195⟩,Z3183⟩,⟨⟨(R u78 Z680 78),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1422,(R Z6486 u52 52),Z1422,Z1422⟩,⟨Z2402,(R Z7542 u110 110),Z2402,Z2402⟩,Z3495⟩,⟨⟨(R Z915 u114 114),(R (R Z5418 u32 32) u96 96),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1680,(R (R Z6880 u64 64) u110 110),Z1680,Z1680⟩,⟨(R u53 Z2725 53),(R (R Z7732 u52 52) u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3762,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z970,(R Z5485 u124 124),Z970,Z970⟩,⟨(R u103 Z1797 103),(R Z6942 u110 110),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u117 Z2750 117),(R Z7790 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4204 u32 32) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1172,(R (R Z5631 u32 32) u96 96),Z1172,Z1172⟩,⟨(R u103 Z2026 103),(R Z7185 u111 111),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2952 57)⟩,⟨⟨Z493,Z4508,Z493,Z493⟩,⟨Z1335,(R (R Z5811 u120 120) u124 124),Z1335,Z1335⟩,⟨Z2245,(R (R Z7397 u52 52) u64 64),Z2245,Z2245⟩,(R Z3260 u111 111)⟩,⟨⟨(R u15 Z711 15),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1496,(R Z6590 u111 111),Z1496,Z1496⟩,⟨Z2469,(R (R Z7632 u52 52) u64 64),Z2469,Z2469⟩,Z3574⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u68 Z1016 68),(R (R Z5514 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R Z7012 u110 110),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2789 117),(R (R Z7815 u52 52) u111 111),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4318 u32 32) u96 96),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R Z1208 u32 32),(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2071,(R Z7234 u110 110),Z2071,Z2071⟩,(R u57 Z3014 57)⟩,⟨⟨(R u4 Z557 4),(R Z4634 u120 120),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1364,Z5982,Z1364,Z1364⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z7450 u111 111),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,Z3341⟩,⟨⟨Z758,(R (R Z5340 u32 32) u96 96),Z758,Z758⟩,⟨(R u78 Z1536 78),(R (R Z6710 u52 52) u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7678 u110 110),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3603⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3861,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1079,(R (R Z5589 u32 32) u96 96),Z1079,Z1079⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7106 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R (R Z2881 u52 52) u64 64),(R (R Z7845 u64 64) u110 110),(R (R Z2881 u52 52) u64 64),(R (R Z2881 u52 52) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4424 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1253 57),Z5682,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2145,(R Z7283 u110 110),Z2145,Z2145⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z595,(R (R Z5075 u32 32) u96 96),Z595,Z595⟩,⟨Z1391,Z6254,Z1391,Z1391⟩,⟨Z2349,(R (R Z7483 u110 110) u111 111),Z2349,Z2349⟩,Z3415⟩,⟨⟨Z864,(R (R Z5376 u106 106) u114 114),Z864,Z864⟩,⟨(R u15 Z1573 15),(R Z6825 u110 110),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2661,Z7713,Z2661,Z2661⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3884,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1125,Z1125⟩,⟨Z1966,(R Z7149 u111 111),Z1966,Z1966⟩,(R u121 Z2933 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4452 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1296,(R Z5761 u106 106),Z1296,Z1296⟩,⟨Z2210,Z7332,Z2210,Z2210⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z686 78),(R Z5134 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6497,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u15 Z2408 15),(R (R Z7561 u110 110) u111 111),(R u15 Z2408 15),(R u15 Z2408 15)⟩,Z3517⟩,⟨⟨Z924,(R (R (R Z5433 u32 32) u96 96) u106 106),Z924,Z924⟩,⟨(R u65 Z1698 65),Z6905,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z7747 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),(R Z5499 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1808 103),Z6971,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2754 53),(R (R Z7796 u52 52) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z225,Z4254,Z225,Z225⟩,⟨Z1178,(R (R (R Z5635 u32 32) u96 96) u124 124),Z1178,Z1178⟩,⟨Z2030,Z7191,Z2030,Z2030⟩,(R u57 Z2956 57)⟩,⟨⟨Z529,(R Z4556 u106 106),Z529,Z529⟩,⟨Z1339,Z5830,Z1339,Z1339⟩,⟨Z2256,Z7429,Z2256,Z2256⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u15 Z715 15),(R (R Z5245 u32 32) u96 96),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1500,(R Z6646 u52 52),Z1500,Z1500⟩,⟨(R Z2478 u64 64),(R Z7642 u64 64),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1032 53),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1862 68),(R (R Z7032 u52 52) u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2808 53),(R Z7826 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4367,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R Z1230 u96 96) u120 120),(R (R (R Z5651 u32 32) u96 96) u124 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R u57 Z2089 57),Z7243,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z564 4),Z4648,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1372,(R Z6094 u52 52),Z1372,Z1372⟩,⟨Z2300,(R Z7460 u64 64),Z2300,Z2300⟩,Z3355⟩,⟨⟨(R u78 Z797 78),(R (R Z5345 u32 32) u96 96),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u78 Z1546 78),Z6736,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7684 u64 64) u110 110),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3629⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3868,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1090,(R (R Z5593 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1924,(R Z7117 u64 64),Z1924,Z1924⟩,⟨(R u57 Z2917 57),(R (R (R Z7852 u52 52) u64 64) u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1268 121),(R Z5687 u114 114),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2154,(R (R Z7288 u52 52) u110 110),Z2154,Z2154⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u15 Z615 15),Z5107,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1396,Z6330,Z1396,Z1396⟩,⟨Z2354,(R (R Z7487 u64 64) u111 111),Z2354,Z2354⟩,Z3422⟩,⟨⟨Z882,Z5382,Z882,Z882⟩,⟨Z1597,(R Z6838 u64 64),Z1597,Z1597⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7723 u110 110),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4122,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1129,Z1129⟩,⟨Z1973,(R Z7164 u111 111),Z1973,Z1973⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4460 u32 32) u96 96) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1305,(R Z5772 u106 106),Z1305,Z1305⟩,⟨Z2217,(R Z7349 u110 110),Z2217,Z2217⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z695 78),Z5186,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1447,(R Z6517 u110 110),Z1447,Z1447⟩,⟨(R u15 Z2417 15),(R (R Z7566 u52 52) u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3536⟩,⟨⟨Z942,(R (R (R Z5437 u32 32) u96 96) u114 114),Z942,Z942⟩,⟨Z1720,(R Z6914 u111 111),Z1720,Z1720⟩,⟨(R u53 Z2736 53),(R Z7760 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1002 68),(R Z5505 u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1825 4),(R Z6979 u111 111),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2758 53),(R Z7806 u52 52),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4264 u32 32) u96 96),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1182,(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),Z1182,Z1182⟩,⟨Z2050,(R Z7199 u111 111),Z2050,Z2050⟩,(R u57 Z3000 57)⟩,⟨⟨Z543,(R Z4586 u106 106),Z543,Z543⟩,⟨Z1343,(R (R Z5847 u120 120) u124 124),Z1343,Z1343⟩,⟨Z2267,(R Z7433 u64 64),Z2267,Z2267⟩,(R (R (R Z3315 u96 96) u120 120) u124 124)⟩,⟨⟨(R u15 Z719 15),Z5284,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1518,(R Z6682 u52 52),Z1518,Z1518⟩,⟨Z2500,(R Z7659 u64 64),Z2500,Z2500⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3839,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1053 117),(R (R Z5548 u106 106) u124 124),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1879 53),Z7038,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2821 53),(R Z7833 u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4372 u32 32) u96 96),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5665 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u121 Z2125 121),(R Z7256 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u68 Z580 68),Z4706,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1376,(R Z6162 u52 52),Z1376,Z1376⟩,⟨Z2319,Z7474,Z2319,Z2319⟩,Z3373⟩,⟨⟨(R u1 Z819 1),(R (R (R Z5349 u32 32) u96 96) u124 124),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1565 15),(R Z6763 u64 64),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2613,(R Z7695 u52 52),Z2613,Z2613⟩,Z3641⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3876,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1108,(R (R Z5597 u32 32) u96 96),Z1108,Z1108⟩,⟨Z1942,(R Z7125 u111 111),Z1942,Z1942⟩,(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z4439 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1276 121),(R Z5703 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2162,(R (R Z7292 u52 52) u64 64),Z2162,Z2162⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z634 78),(R (R Z5119 u32 32) u96 96),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1409,(R Z6394 u52 52),Z1409,Z1409⟩,⟨Z2362,(R Z7511 u64 64),Z2362,Z2362⟩,Z3488⟩,⟨⟨Z895,(R (R Z5405 u114 114) u124 124),Z895,Z895⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z6862 u64 64),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u53 Z2721 53),(R (R Z7727 u110 110) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4154,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R Z5623 u32 32) u96 96),Z1151,Z1151⟩,⟨(R u103 Z2004 103),(R (R Z7169 u64 64) u110 110),(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u121 Z2944 121)⟩,⟨⟨Z440,(R (R Z4464 u32 32) u96 96),Z440,Z440⟩,⟨Z1316,(R (R Z5785 u106 106) u120 120),Z1316,Z1316⟩,⟨Z2225,(R Z7367 u111 111),Z2225,Z2225⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5209 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1471,(R Z6529 u64 64),Z1471,Z1471⟩,⟨Z2455,(R Z7586 u52 52),Z2455,Z2455⟩,Z3550⟩,⟨⟨Z954,(R (R Z5441 u32 32) u96 96),Z954,Z954⟩,⟨(R Z1760 u106 106),Z6921,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2741 117),(R (R Z7765 u64 64) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30677 ok30677)
