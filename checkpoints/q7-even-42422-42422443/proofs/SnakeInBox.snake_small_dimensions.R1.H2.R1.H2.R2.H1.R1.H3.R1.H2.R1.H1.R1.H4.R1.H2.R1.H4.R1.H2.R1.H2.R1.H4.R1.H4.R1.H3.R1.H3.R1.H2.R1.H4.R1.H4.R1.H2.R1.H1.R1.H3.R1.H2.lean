import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s10789 : Store4 := (node (node (node (node (node (lf 90119) (lf 1777753) (lf 136348368306220) (lf 140751984590908)) (node (lf 117657945956486) (lf 13355992209000642658378) (lf 136347495727148) (lf 117657945956486)) (node (lf 11068532865973856010252) (lf 1040507) (lf 1135033558256894052) (lf 11068532865973856010252)) (node (lf 5436416071) (lf 3293509) (lf 1153018271562596372) (lf 5436416071))) (node (node (lf 581639) (lf 1558312547387064394) (lf 1117004866700378188) (lf 122060286951512)) (node (lf 14563942553) (lf 13577312605488510795824) (lf 1080981565829988398) (lf 14563942553)) (node (lf 4094107685) (lf 14093884496544902529086) (lf 87967574491168) (lf 4094107685)) (node (lf 42336231399437) (lf 3408225) (lf 1153018272367902752) (lf 42336231399437))) (node (node (lf 1384593) (lf 123709958062240) (lf 131950321729636) (lf 1384593)) (node (lf 15100813465) (lf 991349) (lf 139646433263662) (lf 15100813465)) (node (lf 16711622825) (lf 3514795) (lf 738667308863750156) (lf 16711622825)) (node (lf 62128917192781) (lf 3441009) (lf 90166127984676) (lf 62128917192781))) (node (node (lf 2214731789) (lf 66527500755045) (lf 1080976068271767596) (lf 2214731789)) (node (lf 7046897705) (lf 2040055) (lf 9298239994716249522262) (lf 7046897705)) (node (lf 13490495683) (lf 3211553) (lf 1153003977508569102) (lf 13490495683)) (node (lf 1098997070428668052) (lf 3473789) (lf 140749300170800) (lf 1098997070428668052)))) (node (node (node (lf 13020217476) (lf 15101272279) (lf 117656670355502) (lf 122058944577598)) (node (lf 3825410071) (lf 7584194605) (lf 1117024657037197356) (lf 3825410071)) (node (lf 11142328850567662002214) (lf 14020088513050675347516) (lf 1144046255204073572) (lf 11142328850567662002214)) (node (lf 5973286981) (lf 3342663) (lf 140747420958740) (lf 5973286981))) (node (node (lf 1630343) (lf 68725987057741) (lf 1008923973201428566) (lf 1630343)) (node (lf 1319053) (lf 974965) (lf 123151745499182) (lf 1319053)) (node (lf 12416508055) (lf 17249067261) (lf 101161714024504) (lf 12416508055)) (node (lf 51132727140365) (lf 3391845) (lf 140748226281504) (lf 51132727140365))) (node (node (lf 7379454317793767374980) (lf 811075) (lf 1135039056419192944) (lf 7379454317793767374980)) (node (lf 11275640964) (lf 16980582645) (lf 1135043453861691438) (lf 11275640964)) (node (lf 17248493745) (lf 3260681) (lf 792710504392294412) (lf 17248493745)) (node (lf 1728707) (lf 3506547) (lf 1044925280483262500) (lf 1728707))) (node (node (lf 5436088337) (lf 108807751456828358694338600) (lf 117654455762988) (lf 5436088337)) (node (lf 15637749927) (lf 16577781975) (lf 1144037459110920282) (lf 15637749927)) (node (lf 12027664485213765386246) (lf 3211559) (lf 1153011674090078222) (lf 12027664485213765386246)) (node (lf 48934106488855) (lf 3383707) (lf 1153049059767681072) (lf 48934106488855)))) (node (node (node (lf 565253) (lf 16711950553) (lf 131950321729582) (lf 122058944675908)) (node (lf 5972893717) (lf 8389500973) (lf 1144050653250650156) (lf 5972893717)) (node (lf 62125695688749) (lf 17181942004) (lf 9298276037806919712880) (lf 62125695688749)) (node (lf 14564270279) (lf 3178841) (lf 1153009475603660822) (lf 14564270279))) (node (node (lf 598057) (lf 139653010940118) (lf 8926298202) (lf 598057)) (node (lf 2214780943) (lf 111830139851395718072385586) (lf 138546787336238) (lf 2214780943)) (node (lf 16510288038) (lf 17249050873) (lf 6644432956) (lf 16510288038)) (node (lf 1679500) (lf 3309929) (lf 6789194542823244169252) (lf 1679500))) (node (node (lf 9887797105876965343236) (lf 107598678076773038304280612) (lf 1144052852743716988) (lf 9887797105876965343236)) (node (lf 10847144907794593103878) (lf 8523817079) (lf 9298167931624653324364) (lf 10847144907794593103878)) (node (lf 17181376672) (lf 3244301) (lf 122055186415628) (lf 17181376672)) (node (lf 14161584277) (lf 3449251) (lf 96761184485424) (lf 14161584277))) (node (node (lf 11879456909) (lf 136905372803241) (lf 131948912263212) (lf 11879456909)) (node (lf 15637815465) (lf 66527500640313) (lf 1144046255204073562) (lf 15637815465)) (node (lf 14430052551) (lf 3522861) (lf 140747018305550) (lf 14430052551)) (node (lf 122610110881943) (lf 3506559) (lf 122058139467832) (lf 122610110881943)))) (node (node (node (lf 1613957) (lf 9150593986187843141784) (lf 963882479369502796) (lf 14898921552)) (node (lf 10268893333) (lf 8523735143) (lf 1080976068271767598) (lf 10268893333)) (node (lf 16174686353) (lf 1720444884832141422) (lf 76972458213388) (lf 16174686353)) (node (lf 15638143177) (lf 3359067) (lf 122055857520662) (lf 15638143177))) (node (node (lf 1253509) (lf 53332555735073) (lf 123154362826848) (lf 1253509)) (node (lf 1297089471455625232) (lf 16510779602) (lf 1135030259721961518) (lf 1297089471455625232)) (node (lf 8120639529) (lf 17249018081) (lf 127550328954940) (lf 8120639529)) (node (lf 1622158) (lf 3457387) (lf 8560081973902582349860) (lf 1622158))) (node (node (lf 9664848006) (lf 135255501365414) (lf 136347495284780) (lf 9664848006)) (node (lf 3288670247) (lf 8523800663) (lf 9372062994310682837068) (lf 3288670247)) (node (lf 115462010077379) (lf 3227925) (lf 122055186677772) (lf 115462010077379)) (node (lf 16443285653) (lf 3375485) (lf 140749300006960) (lf 16443285653))) (node (node (lf 1243006692703223812) (lf 1117024664621220008) (lf 1117015860944044076) (lf 1243006692703223812)) (node (lf 33538393350157) (lf 141303956283625) (lf 9298240000213807661152) (lf 33538393350157)) (node (lf 127008023044291) (lf 3547567) (lf 140752387686414) (lf 127008023044291)) (node (lf 135804653068439) (lf 8926216236) (lf 17180377148) (lf 135804653068439))))) (node (node (node (node (lf 548871) (lf 66526963769431) (lf 138547391594540) (lf 14898921532)) (node (lf 1253401) (lf 7584194661) (lf 138546787418156) (lf 1253401)) (node (lf 34637904994343) (lf 1007707) (lf 1144040757645852772) (lf 34637904994343)) (node (lf 5973286983) (lf 3342661) (lf 828743699457835028) (lf 5973286983))) (node (node (lf 1171591) (lf 53332555817037) (lf 1135019265209892940) (lf 17181687900)) (node (lf 14564139161) (lf 17181843688) (lf 1117010363385823278) (lf 14564139161)) (node (lf 4094107669) (lf 17181958390) (lf 90166597746724) (lf 4094107669)) (node (lf 51132458688525) (lf 3490145) (lf 122056528592928) (lf 51132458688525))) (node (node (lf 1646737) (lf 140752589619360) (lf 136348368306276) (lf 1646737)) (node (lf 2617548835) (lf 8389566565) (lf 1135033558256893998) (lf 2617548835)) (node (lf 8389107757) (lf 3383707) (lf 999889286625263628) (lf 8389107757)) (node (lf 12396644407632368042000) (lf 3457393) (lf 122056797028388) (lf 12396644407632368042000))) (node (node (lf 3288473613) (lf 66528037642343) (lf 1117004865827602476) (lf 3288473613)) (node (lf 11342766245) (lf 17114783975) (lf 9298276023513268551766) (lf 11342766245)) (node (lf 13758931139) (lf 3244321) (lf 999887087736193038) (lf 13758931139)) (node (lf 134154513055892) (lf 3506557) (lf 1153040263674527792) (lf 134154513055892)))) (node (node (node (lf 106501) (lf 14564384969) (lf 8926216238) (lf 14898921534)) (node (lf 5972893719) (lf 8389501029) (lf 1135039055815114796) (lf 5972893719)) (node (lf 11142328850567662002190) (lf 14020088513050675216444) (lf 1135043453861691492) (lf 11142328850567662002190)) (node (lf 5973352521) (lf 3244369) (lf 122055723302932) (lf 5973352521))) (node (node (lf 335889) (lf 15101321431) (lf 117656670470230) (lf 335889)) (node (lf 1220749) (lf 958547) (lf 6711623726) (lf 1220749)) (node (lf 16577405079) (lf 17249067257) (lf 6644285500) (lf 16577405079)) (node (lf 51132458639373) (lf 3424613) (lf 122056528756768) (lf 51132458639373))) (node (node (lf 1006739467) (lf 811043) (lf 1144046255673950320) (lf 1006739467)) (node (lf 1351812) (lf 2040053) (lf 1144050653250650158) (lf 1351812)) (node (lf 17248493729) (lf 3293449) (lf 999895883695128588) (lf 17248493729)) (node (lf 14430134467) (lf 3252619) (lf 1153018272770555942) (lf 14430134467))) (node (node (lf 9731956877) (lf 136905372803303) (lf 1117010363385823276) (lf 9731956877)) (node (lf 11879653541) (lf 2023655) (lf 131948912345178) (lf 11879653541)) (node (lf 12027736542807803314182) (lf 3309863) (lf 1153012773601722382) (lf 12027736542807803314182)) (node (lf 12618104419557713788998) (lf 3408255) (lf 101159230996536) (lf 12618104419557713788998)))) (node (node (node (lf 1155205) (lf 15101272217) (lf 136348368306222) (lf 122058944774212)) (node (lf 3825475609) (lf 7315497005) (lf 112156226453550) (lf 3825475609)) (node (lf 62125695672337) (lf 2097405) (lf 9372063014101892137072) (lf 62125695672337)) (node (lf 15638012103) (lf 3211609) (lf 1153018271696814102) (lf 15638012103))) (node (node (lf 79791760605869320014184452) (lf 1843297) (lf 131950321729626) (lf 79791760605869320014184452)) (node (lf 4228128791) (lf 2023669) (lf 139646433181742) (lf 4228128791)) (node (lf 16510288022) (lf 17249050865) (lf 118753900298300) (lf 16510288022)) (node (lf 13758922892) (lf 3342697) (lf 792723698397610020) (lf 13758922892))) (node (node (lf 13758505101) (lf 107598678076771388835266596) (lf 112155286683692) (lf 13758505101)) (node (lf 126455112851590) (lf 8121147495) (lf 9371954907919625748556) (lf 126455112851590)) (node (lf 17181311136) (lf 3260685) (lf 140746884087820) (lf 17181311136)) (node (lf 16443449541) (lf 3506553) (lf 882802288551755824) (lf 16443449541))) (node (node (lf 11879587985) (lf 1117024664621465800) (lf 136347495645228) (lf 11879587985)) (node (lf 15637881001) (lf 13872496543863466164312) (lf 1144052852273938522) (lf 15637881001)) (node (lf 127008023060679) (lf 3457327) (lf 122055320649742) (lf 127008023060679)) (node (lf 119311441649815) (lf 8925855788) (lf 107756703432764) (lf 119311441649815)))) (node (node (node (lf 122887) (lf 12765696388745191374922) (lf 112159112249420) (lf 17180622928)) (node (lf 10805780631) (lf 8523735087) (lf 1117004865827602478) (lf 10805780631)) (node (lf 131953274978448) (lf 14093884496544902529086) (lf 78071969841166) (lf 131953274978448)) (node (lf 6107537483) (lf 3391835) (lf 140747555192854) (lf 6107537483))) (node (node (lf 1384581) (lf 53332287299617) (lf 1117015861816655968) (lf 1384581)) (node (lf 1319065) (lf 2007157) (lf 131948912345134) (lf 1319065)) (node (lf 1515689) (lf 17248952545) (lf 17180680252) (lf 1515689)) (node (lf 1818766) (lf 3539307) (lf 1153018272636338212) (lf 1818766))) (node (node (lf 1187857) (lf 135255433986214) (lf 112156226453548) (lf 1187857)) (node (lf 3825541159) (lf 17114800375) (lf 9372081008709192351820) (lf 3825541159)) (node (lf 1613893) (lf 3277077) (lf 140752387670028) (lf 1613893)) (node (lf 134154915823812) (lf 3391869) (lf 140749300023344) (lf 134154915823812))) (node (node (lf 1253525) (lf 909421) (lf 1135030259721961516) (lf 1253525)) (node (lf 33538124849165) (lf 9445854497302006923448) (lf 9298276029010826690656) (lf 33538124849165)) (node (lf 15503909063) (lf 3195205) (lf 6493992585651732906004) (lf 15503909063)) (node (lf 9076798002144061571270) (lf 8926298156) (lf 140750642249788) (lf 9076798002144061571270))))) (node (node (node (node (lf 548875) (lf 12691792317210438467608) (lf 139646903238700) (lf 17180622908)) (node (lf 1677910037) (lf 8389533805) (lf 139646433263660) (lf 1677910037)) (node (lf 34637770711055) (lf 2072701) (lf 1117024657037197412) (lf 34637770711055)) (node (lf 7047028807) (lf 3162439) (lf 81368021696532) (lf 7047028807))) (node (node (lf 1237127) (lf 68725987057755) (lf 1144026464464650316) (lf 1237127)) (node (lf 7969822190145161576596) (lf 16175136944) (lf 1135024762163740718) (lf 7969822190145161576596)) (node (lf 3825508373) (lf 17181958366) (lf 91266109374502) (lf 3825508373)) (node (lf 51132727140421) (lf 3514795) (lf 140748226265120) (lf 51132727140421))) (node (node (lf 1384601) (lf 827491) (lf 138547391594596) (lf 1384601)) (node (lf 6778363941) (lf 1024117) (lf 1117024657037197358) (lf 6778363941)) (node (lf 8523341871) (lf 3211529) (lf 1153011673955860492) (lf 8523341871)) (node (lf 6107619411) (lf 3482023) (lf 140748494700580) (lf 6107619411))) (node (node (lf 5435957261) (lf 66528037642341) (lf 1135019264605519916) (lf 5435957261)) (node (lf 11879653543) (lf 17114783959) (lf 9372062999808240975958) (lf 11879653543)) (node (lf 918844288368394372) (lf 3195173) (lf 1153009475066789902) (lf 918844288368394372)) (node (lf 134154915709076) (lf 3539325) (lf 140749300269104) (lf 134154915709076)))) (node (node (node (lf 172037) (lf 16711885015) (lf 8926298158) (lf 127558247841854)) (node (lf 2214797333) (lf 7315693613) (lf 1144046255204073516) (lf 2214797333)) (node (lf 11142328850567594819598) (lf 114852565098911132447113276) (lf 9298240003512342544486) (lf 11142328850567594819598)) (node (lf 7047159881) (lf 3424599) (lf 122055723548692) (lf 7047159881))) (node (node (lf 335897) (lf 17114603743) (lf 1080981567239487574) (lf 335897)) (node (lf 10805747853) (lf 974931) (lf 131948912263214) (lf 10805747853)) (node (lf 16577257623) (lf 17249067249) (lf 107758783856700) (lf 16577257623)) (node (lf 1679556) (lf 3457381) (lf 999917875270189088) (lf 1679556))) (node (node (lf 1155085) (lf 57731139018789) (lf 1135043454465704056) (lf 1155085)) (node (lf 1368103) (lf 2072821) (lf 1144052852273938478) (lf 1368103)) (node (lf 12349472928) (lf 3326217) (lf 1153018271025725452) (lf 12349472928)) (node (lf 14564352197) (lf 3408249) (lf 140748628918310) (lf 14564352197))) (node (node (lf 10805715087) (lf 132506789404873) (lf 123151745499180) (lf 10805715087)) (node (lf 12416524453) (lf 2023639) (lf 1117024657037197402) (lf 12416524453)) (node (lf 98531217821732469624815622) (lf 3326247) (lf 1153018271159943182) (lf 98531217821732469624815622)) (node (lf 12618104419557713788950) (lf 3441023) (lf 140749836877880) (lf 12618104419557713788950)))) (node (node (node (lf 1220741) (lf 16711885001) (lf 138547391594542) (lf 1153049061109858372)) (node (lf 5972959257) (lf 8523751535) (lf 1008918473160097838) (lf 5972959257)) (node (lf 11215841098488869093392) (lf 2072820) (lf 9372081028500401651824) (lf 11215841098488869093392)) (node (lf 14564270277) (lf 3227993) (lf 122055857504278) (lf 14564270277))) (node (node (lf 1106053) (lf 53332555800657) (lf 138547391594586) (lf 1106053)) (node (lf 4228128783) (lf 2007251) (lf 1080987063388209198) (lf 4228128783)) (node (lf 16510140566) (lf 17249050849) (lf 6644531260) (lf 16510140566)) (node (lf 14966907023) (lf 3359083) (lf 792723698531827748) (lf 14966907023))) (node (node (lf 1171471) (lf 1892455) (lf 6711263276) (lf 1171471)) (node (lf 1384489) (lf 8121147479) (lf 9298239989218691383372) (lf 1384489)) (node (lf 4765294659) (lf 3162383) (lf 999906878811570188) (lf 4765294659)) (node (lf 14564237461) (lf 3187075) (lf 122057602334768) (lf 14564237461))) (node (node (lf 1543675923) (lf 1117024664621465768) (lf 138546787336236) (lf 1543675923)) (node (lf 33538393350181) (lf 13872496543863466164280) (lf 1117015860944076896) (lf 33538393350181)) (node (lf 14430036163) (lf 3309873) (lf 140747018321934) (lf 14430036163)) (node (lf 122609976631447) (lf 112159112134700) (lf 14898675772) (lf 122609976631447)))) (node (node (node (lf 188423) (lf 1558312547454246994) (lf 1008918475643289676) (lf 17181687888)) (node (lf 12416393367) (lf 1974385) (lf 1135019264605519918) (lf 12416393367)) (node (lf 4094058533) (lf 1720444884832141374) (lf 81370504724500) (lf 4094058533)) (node (lf 44535388921869) (lf 3490139) (lf 122055857766422) (lf 44535388921869))) (node (node (lf 1646725) (lf 1585320401323098192) (lf 1117015861950873696) (lf 1646725)) (node (lf 1319057) (lf 8389599349) (lf 136347495727150) (lf 1319057)) (node (lf 1515673) (lf 9482770506747171700960) (lf 6493920523659648335884) (lf 1515673)) (node (lf 14899789966) (lf 3285391) (lf 828752495550857252) (lf 14899789966))) (node (node (lf 1140973581) (lf 1908841) (lf 1008918473160097836) (lf 1140973581)) (node (lf 7046766631) (lf 16712130791) (lf 9298167937122211463254) (lf 7046766631)) (node (lf 11953832472922519257092) (lf 3326229) (lf 1153049057351761932) (lf 11953832472922519257092)) (node (lf 118761350267028) (lf 3416479) (lf 1153029268558086192) (lf 118761350267028))) (node (node (lf 1237015) (lf 893003) (lf 126450683117612) (lf 1237015)) (node (lf 11068532865974057410596) (lf 9445854496202495295672) (lf 9372063005305799114848) (lf 11068532865974057410596)) (node (lf 8486466154191170060422) (lf 3227973) (lf 738671706910261268) (lf 8486466154191170060422)) (node (lf 9076798002144061571222) (lf 9060515884) (lf 140750776483900) (lf 9076798002144061571222))))) (node (node (node (node (lf 548883) (lf 12691900407449987383320) (lf 112159112134702) (lf 17181687868)) (node (lf 2214797335) (lf 7584194637) (lf 1117019159478976556) (lf 2214797335)) (node (lf 61027123585039) (lf 14020088513050675347548) (lf 1135039055815114852) (lf 61027123585039)) (node (lf 5436416069) (lf 3293511) (lf 972858889278554132) (lf 5436416069))) (node (node (lf 1368199) (lf 68725718605901) (lf 117656670388310) (lf 1368199)) (node (lf 1319061) (lf 17181843632) (lf 1144031961552699438) (lf 1319061)) (node (lf 4093943829) (lf 17114775774) (lf 96763667513392) (lf 4093943829)) (node (lf 44535388872717) (lf 3375461) (lf 122056528609312) (lf 44535388872717))) (node (node (lf 1646761) (lf 843875) (lf 139646903238756) (lf 1646761)) (node (lf 88255274378863047984037892) (lf 958565) (lf 1135039055815114798) (lf 88255274378863047984037892)) (node (lf 12416589985) (lf 3227913) (lf 792710504258076684) (lf 12416589985)) (node (lf 1761491) (lf 3424627) (lf 122056797044772) (lf 1761491))) (node (node (lf 3288604689) (lf 108807456308923179341512744) (lf 1144026463994478636) (lf 3288604689)) (node (lf 12416524455) (lf 2089207) (lf 1135030259721961562) (lf 12416524455)) (node (lf 1630279) (lf 3162407) (lf 738668408241160206) (lf 1630279)) (node (lf 1761367) (lf 3359103) (lf 140752387964976) (lf 1761367)))) (node (node (node (lf 303109) (lf 14564384921) (lf 126452763508782) (lf 17181687870)) (node (lf 3825410069) (lf 8389501005) (lf 1135043453861691436) (lf 3825410069)) (node (lf 1450033) (lf 17181942004) (lf 9298276032309361573990) (lf 1450033)) (node (lf 13490512069) (lf 3490135) (lf 999887088273063958) (lf 13490512069))) (node (node (lf 598041) (lf 17114587351) (lf 123154228576346) (lf 598041)) (node (lf 10738630796) (lf 811091) (lf 136347495645230) (lf 10738630796)) (node (lf 12349390998) (lf 17249067233) (lf 108858295500860) (lf 12349390998)) (node (lf 13758922892) (lf 3539301) (lf 122056528855072) (lf 13758922892))) (node (node (lf 9887652990688889487364) (lf 107598678076773038304280644) (lf 1144050653720461432) (lf 9887652990688889487364)) (node (lf 10847144904496058220550) (lf 2023543) (lf 1144026463994593356) (lf 10847144904496058220550)) (node (lf 17181376688) (lf 3178765) (lf 76969975185420) (lf 17181376688)) (node (lf 14564352149) (lf 3424633) (lf 1153022671488221232) (lf 14564352149))) (node (node (lf 11879456911) (lf 136905372803273) (lf 6711623724) (lf 11879456911)) (node (lf 15637749925) (lf 2039929) (lf 1135039055815114842) (lf 15637749925)) (node (lf 118210990497987) (lf 3457325) (lf 1153022669206519822) (lf 118210990497987)) (node (lf 119311441748119) (lf 3473791) (lf 122058139222072) (lf 119311441748119)))) (node (node (node (lf 1351813) (lf 16711884953) (lf 139646903238702) (lf 122060286918736)) (node (lf 5973155865) (lf 7584210991) (lf 112156897542190) (lf 5973155865)) (node (lf 16174686377) (lf 2089087) (lf 9372081032898448162936) (lf 16174686377)) (node (lf 15638012101) (lf 3277145) (lf 140747555176470) (lf 15638012101))) (node (node (lf 1187973) (lf 53332555800609) (lf 123154228609120) (lf 1187973)) (node (lf 4228046863) (lf 2023635) (lf 1117015860944044078) (lf 4228046863)) (node (lf 1515577) (lf 17249018097) (lf 14898978876) (lf 1515577)) (node (lf 1818822) (lf 3391851) (lf 999895885305741348) (lf 1818822))) (node (node (lf 9961448974183116652550) (lf 135255501365446) (lf 131948911902764) (lf 9961448974183116652550)) (node (lf 2751782949) (lf 8523800679) (lf 9372026965513663807564) (lf 2751782949)) (node (lf 13356277955) (lf 3195157) (lf 122055186579468) (lf 13356277955)) (node (lf 16443449493) (lf 3219847) (lf 1044931877553012784) (lf 16443449493))) (node (node (lf 1220629) (lf 1117020816129196200) (lf 123152013983788) (lf 1220629)) (node (lf 26941055082509) (lf 13872496543863466033208) (lf 9150666047623862812768) (lf 26941055082509)) (node (lf 15503777987) (lf 3350935) (lf 122055320895502) (lf 15503777987)) (node (lf 122609976533143) (lf 117656670355500) (lf 127550328651836) (lf 122609976533143)))) (node (node (node (lf 319495) (lf 1558312547454246986) (lf 112159112331340) (lf 140753058463824)) (node (lf 14563877015) (lf 13577312605488510992432) (lf 1144026463994478638) (lf 14563877015)) (node (lf 3422855189) (lf 1720444884832075838) (lf 82470016352278) (lf 3422855189)) (node (lf 51132458688581) (lf 3318163) (lf 140752387751958) (lf 51132458688581))) (node (node (lf 1253521) (lf 141302345490649) (lf 1135030260326170720) (lf 1253521)) (node (lf 1843361) (lf 8121131109) (lf 138546787418158) (lf 1843361)) (node (lf 2039993) (lf 3416479) (lf 666609714691473420) (lf 2039993)) (node (lf 14899789966) (lf 3375473) (lf 90164114718756) (lf 14899789966))) (node (node (lf 2214731791) (lf 62129454243941) (lf 112156897542188) (lf 2214731791)) (node (lf 3825541157) (lf 16712130775) (lf 9150666042126304673878) (lf 3825541157)) (node (lf 11953940559313576148996) (lf 3178785) (lf 999881590177972238) (lf 11953940559313576148996)) (node (lf 134154915823764) (lf 3441021) (lf 1153030368069730352) (lf 134154915823764))) (node (node (lf 14429659287) (lf 909387) (lf 131948912345132) (lf 14429659287)) (node (lf 11068532865974057410572) (lf 1024123) (lf 9372081019704308629600) (lf 11068532865974057410572)) (node (lf 4899528773) (lf 3260741) (lf 792714902304587796) (lf 4899528773)) (node (lf 9076770979996205891734) (lf 131950321729580) (lf 17180524604) (lf 9076770979996205891734))))))
set_option maxRecDepth 524288 in
private def p10789 : Prog := (q (q (ReplayFast.packedGroup 6 0xf7413f456184ca0f342b043e58c520c8431642f585ea0a7a07ec143022218a407e837107c90df60c4837c86330b4418c439781320202063c283018d0de61428564868f0b84324401b80360e5a0e8c2eb04b503ae07580c8818707440ec82b8801f030c007415d804e0022001c01106f20d1c001815c8ceb0f3c139416582ae05921bec37d02b919ce03780588cd3010c334467181e20f9c0d6466f827e04ca18cc2bd0631199604286648cdb07dc040462f865a0c8a1c2c1a9009601740284191832201220b4c38502d10df61be82048bab00640ca80488b8703cc13b4349801a0d222b7c09f010115ae0bb80d28727027c0f8808086eb024403c8393040907d60fa808083c3071c10682cb03c101ae0358058822b0dd408a456981ca034a2b0c29505a218c21cbc01d072e15821e1c62f04090e5e00f856b025215bc0718569024215c21bec37d072d07ae0e281ea85f30bac09940c7857e031a16dc2db07850b7616e82f9057115462a885c301ee17521eac06d00b10eee0e2822084fb0b640e2827c861b0eec113830c86330f5418c427d844a09f2323c09b01010f0e195832285e70c1c1e182f28c8b0d1c32243d385c20ae21e0c26505e50946090825083e707cc17942f585ea0eac1e040ef81de0322087c10f053d0f361e983ec86ff07cc17a40c784ca031a0f9c37f0799074e0e08229047905fe04f81f2806305fc0aa807903a60572015c031005a00ac32382048cd7011410c4669807e0862333c2b3056e077a0e9c37706b907360e681d30571199603a807883e707cc040466382560ae2330c35300f1197e07680c887cf00641f343d387560bd21c7c38f07a507ae16a820303d505f60c7817c8cbb0eac1f644ad87b212b4313862c86a70d4c1ad465b85a20c7232cc31f063a09ec154830682130a6c084417b85d205ea32ac175037118de06282c704a118d60a2831c8c5b0514282c29b063d0be617c825685870b0c28245f785ce0c8a2b2c28b052211fa1a1c2c505220c1a186c28f06190abe157834287bb18d410f43d782c6076a13fc28b05860c1a13ec2af043609f413f830706420c621eac32106110f460a185f6879f0b8c12d825701d209e21e5c15d06ee00ca1e4c2bf018d0f1602c81b885630e7415843c3867e0f321bac37506950c3631a830c849f088c0cd824e8767088c1d943bd851e0c1a1ddc1c5044e0ece0cd821a875315940598560874b080c179417d82ae05f2084c3010211079632a81e4849f0c0c31b40c7848a093a007c00f018d0576008815c82bf00440af404f8016013a028c00b00a1015e00d8056819f007c06740d1803e034203cc00d00f105ae010816a82db00840b64169804205a218ec30106390dfe1ee83a886fb0ef41bf4353877a0d4a1bcc3cb06f90d661e5835886e30de41b8438f874a0e3a1d1c3c507450ec61e283c287570f441e7438387a20eaa1bbc37707050e7e1bb83b287130ddc1c4437b873e0ec21bac39f06e90dae1cf836a86cf0f5c1bd434d87aa0d9a158c3c905610a061dd828080670d34019434b869600ca1a2c34500650c1e17f8306861b0bfc186421f8606087a110c3030441086e181821a843b0c0c10e4251848a0942129c24504a50096012862c81a7009c069417d805205f2040c0250101016601180588193005c06440cb802e032a0b2c01902c918a617f86288a8b03e407a85448caf0ae417ec1cb00110b7e2d285ff0476180207ec28d018a03f2135c2df04d605ea17dc2fb05660bf232ac025004e04d2329c627074d1946161828b06130bfc184436f878a0dba327c013003206ca185c2ff061517de06285c48be717dc12685f28c9b005400980ae806b04fc170803b006a0a8c13580d30261192e09f81508c9304fc09843ad802a00640f14395878a0eb21a3c3cb068e00ca103c3cb072a081a1a4c34900650e4e1c9835787ae0d5a269c22709a5191e1ca83cb0c8b0d8c05c43c7858e0f441e382b086ab0f541aa4439886e10e40244349869201e41de835a8c5f00cc31783968c870e541e5838a8c83046408b804883cb04d4098809d010107760ee82b503c90e361e8838c82f705ec12b463b85b20c6231bc1c504350fa6194830e86870c6c1a143e7832e01221edc62f00650ee614a831887470ee4140433f867e0f6a1cdc30303360a3c31b439987d20e621a1c303043e087413f863a863f0c0418f431b85fe0f9c1f58343067e0f641cd831a86830d041d1431b843e087413e82ab060d07260e4800885330c0416b829906350ed61a183b5050118fe14083d907d20ed21cec341073918f61ee839a8c770ab418c46398c4e0efa31bc3eb067e0e6c1f3834307b2089c18382ab043518ce14a863186020c6a190c63307cd0426190863102110c661808318861f0b341874635873218ce1f483d886e70f141b9463186e60f141f7462f877a0d22071c01701c60322316c2ed0101064e0148193009118ae0a3814b0bb50d961eb8364870b0f541c243b7848a0b1c14683b686230bb415c42c985920cc41884629858a0a440a18308876f031412942af86020e641cd8343067e0f641f5830704f60c62149c301063a0fac19f839b03360a4c1db82af04350ede180829b06360a041f583dd076d189e1f483e685cb1894286422f85ca08bc1934625859a0c5213ac2e7064d09ce139804704e9) (q (ReplayFast.packedGroup 6 0xd40d98424806b00e400a8017089600d4228828505fe105c14b80370026006401d811b080a050c31485270ba6151c25b83e0807308bc17383230072052c326403985ce00e40408132807b0b9c09840178716005c01a801508a210140a18447018a16fc00b8015080a031420b803508a2050c17f80370c9e01642128567020e040201ac3e9002a111c1878331089e0ccc2258265082e00ec01e8279080a00dc00b803b0222031408d85b8802b00d408f80150592100200ac17b033e005401a811f03420444062821d0662068a0e0c5bb0432153200ac037033e00ec08d811f006a005400b81c108020cc42dd8581024e17620e0c17b033e00d408f81a1006e00ec08d801703a5068601b803b0236005c22083fb0886044419885bb04a2176208fc1c10076067c0bd8037002e046c0d0803502f60a6c168803b033e00f41778279038200dc08d81e1047a0b041fd801504a215fc29385d70bb2047c19a864f04e210dc1d6841f049e10aa128c015002603ec093853c847b005c15f828304ca16e417a81210bad078601b819f0076046c0bd801708820ffc0e9c0c50341070601d819f007a0bbc13c817b0026005c00c81c108820ffc062814505e603e42a041c18076067c01e82ef04f205ec08883fb028a099415f82d1002e00642b082f30242172201ac03503c2067c22481c1089a0efc0e941c1833e00dc01d811b03c2070400a80170af616cc091813f0b61078601a819f089207840bd41c1806a100c01a81c0843303ec2ec41e18222100a0e9c1d3006a067c224817b053610cc14f41d3806a067c22482890805070606284448347068c00b85c48347004c00b8544833f159401a817b033e004c00c81450c9a02fc21f862d07d618f40d78423086a088c1d982ad052506860a285b4833f00d42b2840282f700d43128414806b119401a829d060a0c5c01c8037007600f40cf81a1067a09e421881a302f603f20d1c2290382186a0d0c19f002a00640ee820108ca00d40f081a10cee10a411e842683430fc41cd834103a610ba0cfc465002a0064327841d033e078420c841b058a09f20cfc4650c9e00d410c84210576094420f417b84ca10e2080c143051e09140628101076e05ec1a183e106de0fd41d1417b833e06ac1de82808203050c14783a7075e0e0c1da837107be04040d18342806b0b1401a8015003206841f9840d028618a41f0839507420974205830d081207840bd841304c2103a0d0c2c5006a068415883eb067e0c2c1fc42b185360ac431d83f68563005400c81e1066e10020d0c0150032068431483d90c4e18d416882d90886078421541a182860a6c01a83010ca20ac41f08395080e06841db44078ca20f841b78035051e031408043f58342040201ac0350c9e0fd201ac0350c520f64313864f0842101c19bc2d10c6900d600a8019006a104431481e105360f6421686270c7500d619b8034896f06841d14489852a0a7a1a4c01d0691119600a801308c910ce2228265089110c600980190aba18540d3861e877f0efc3138678875b10cc13284308633050c18c42198072005400c803d075a071c10c43c7848a0f1a23cc0f90b6d0bde10182d505ed086610c81dc847b070411e4465817e02ba0b2c18f02c90f6e072812e839f073c0eb82b884a3099414a828b05a20ee41f78319079a0e54128406780ce02e20c2c18507b503ce07983e6887b062c0e18643040907a60f483c2869302141a4443b88ca0f0422e42cd859a14221dec371020101de03b80ae87330c4427f4325844613ca188c311044a134a188c4e90452133a166c0c509190aae2b4813084e3071c166831084df09bc138804884c70af4131423d844a08f431e833f07660aac18543218052008c0dc41918052064218ac15703710b0e0b181f2843b087427642a1813a020210ec21d059a0c5410ec4890a220a84112834307b20e640a182c3045e0872161c51308760b0a10ec4df038a0872161c513064a0c8416142a185421314312851107ca1222150c0fd0542144a163c22d058d0c2e11383bc85430c5c17382a085870b0c185443b828a1312192c31f05361312163c32f06490a86150851285630914145863f0ca10a36142830881fb0a3427e83e901f90a3618b84b7074e10f421d800908f213d414680c5058e0ac4129823102b60bf40f944b789ee189c25b42b189ee11e427a80cb056112de18f829b096d13de31b865d01fb13ec23c838b09ee12dc07e84f48cbb0fa431bc4fd028a12da1d2c2d5074917ce0ba81b683c70b4433c865d03c50bce2f985be85a70a5418f426385a60a1413182f2879b0b441e686788a17098c12f850a86a70d4c332430382e206f2158c0c50b8d093e181824f038a0ac21acc39d06b10d2603a834884c30a3413043a1851a18da171c04104f1095e1718256847b0e8411e467f8456090222dc28708c90f06112822908b5078e15f83c0832b06540f1426d817e054a0b9c26d05d205cc12b467d850a0c1a33dc03f023507ce0ba8158818f09940f980c68cf30b441dc4677852a18ea324c2eb04ad1596199830e84c3098431b450f80e6039408d437986f20c1a1c5c2e70c5d0d661f183bc864f0d641c5425b804e00a412d42a1845a0c9a0cec19d05411436288850704c21432281c2650a1d0f7613283dc81cf039c06943dd84c6140a13fc19b044e) (ReplayFast.packedGroup 6 0x18e19080f280af0c841f3404f8642064a025c32102f50126190811e80130c84004403b86420122018c283021d008e0e3803a803b0acc0ed400b8bce002c2d080570b2600742ef81c30bca012c2b6802300da02a42a685e100c6029c0c081a90b0202140308031069208d42ee80d50bc602842ea404b801616840dd800b0b42015c2c980b70c56173c04481c3003a177c03c835b0152003400585a100ae164c044854d009601740278185018e03bc2f441c38016070c2d0401d801616840e1800b0b4200742f2800b0b4206d42b680a70b02002c2d080570b26021401585e08387015c2c980750375015e2f080a70b02176402b81230b9d015e1ea856d015215342f28385069e0d540258065025218ac2e5810500ad027e04f8209010104e61b18139040d061607081848377029c2c040618352070c1938078805719841c2401d81521532005c2290bce075c2f181fd03ae178c0f781e703ee177c0058581001a078c0c18021037619140eb81ef03ce00ac2f1400b804206ec055854d0bca002c0308237005600720fec23b0bc107be1cb8081013a173c2c081230bb1078e03485e083af0e4c2f341bb812a024c043808d0bc6173c2c98581033f0e5c09581d703de0ae200ec183003a0f0c2c981e7072d05f603f82ed041e07f206bc4f904060872014c6490052067a060c149028e0142038c2eb04b1000e0d880bf03e601ac0dd80ab00a6000c11f866703ba058c038817d078901c612d8008800701ac06b80bf00d606ec11580710486080410881ad062603040ad82710426078c2658003094d078e0f18261045a1162109c0cb042509c613884c10976059c25e82950631084e1e88456818312fc26384c903c61332038c1b106760c8415382a300e219c410980c10485098e2f9800882bb05e40ae42618cf219dc25142338466098210dc22707360ee4154819b055a0d6410d401d83060072111c22304c50a2e1ed822081cf039c0994221825e0be4069421f8c0a180411a85fe814b083c052412788e60444257410b8536042a04bc097011e161a090c1270afa04842c141ff8222059a0cfc64902ee00220b2c2cb033d03fe144811101fd04560ff850c80070b5400140e781ce04d2083c00d001614fa081c10301b2045201bc625006d017e08383d7001100de118803702ca017c1cb859d0b5e02cc305405f8b5e02bc2c68621012a180c035857700be02e409183610be20d5c15086650b39059601b823102ca02ac1cb81b10732087c11081430b46165405985f48443137426884e705b207140cd8221073a0fc431a8262843f11ec236822708b906f62b985990162169a0b2c0af0462077410f806b03ba05940de410f857e099414a8679079a0fbc09b83b1021e053213ec14d04fa054a143c2e10cdd09861e082610875076e15b81da806f08c401b428180860b8a13ec13f067909ee159813284e30a441384239827a04ec0244037806e16bc30c823b0c4100de11c80370b5908e611b82390c2d09e62b180b70b1d088e1118493044a1272138c28b02cd08b632983b68003019400041a782760f6a06bc22d0375003e06b800e834b069430c8559034e184a137c6330c7212220d2c26f0aaa06942ab426f835206ac308426b85060a240b3406380c601942f042298b2602cc2ed42238452088c2584263897212a4113849484c3088c23a4257843e0932023c0470cd509461738132849f08bc323424d8012041c0ac423d850a0a2422d41ff8a16140c280418f858a0a32013c02701ca0122028c0510aea16a4058859a830f061c0af408b8052063c024401d803a022a0c2c0210309049e09181270b79070617481fe809f0d4c0274001830e0002063c1c10a8a031a10fc16300110116022867a8433154410c80f501f6152a10cc4790a85046e0218047023507ae304860d049a171a0f4c5bf0bd604942c2416782ce12141fe8625090607a423780bf08aa00240f5848105a218d41cd845f03eb058c0d641eb8672192a0f4c6250906059c242847703d611bc18d81e883e7082433f41eb83ea11ba0b3c5f702ce0cbc23b4167843217dc196832909060cac24082bd03e60de41ef83ab071a11fc10183a504c6097423e825702ce07ac23741f38bee0ca40f98482843308bc23441f5844a189424141f3844a11ba0f4c62d08a907860cd8223043d077e0c4815e832b06540ef41d3846e02541be419d850e0ec40ce83a2839308bc04041a387e20c741f8831f07e20b4c0e481a305360b642638271094107261f883e3044a19620d1c1d3039215941f881a283a7074c2b283f10532130a0d1c31d063e0b640d141d387e214120e4c56507e2196c0e4831f053613220e4c3f10cb60f8c112831d063e0aa413d829b060e13220d1c29b04d612920d0c1bb00d606c20cfc10707a5004e05e80bb002609ba0c8c01303210576009815c8327004c32b417b80260bf208fc0130c81041e00981c88203004c0c9400980260022024c0130091022e04581e8818f154c07b85c480a30ea405b80b50b21005e0e581f2800b072c1614003857e031a000c1a700060d440288001000a005a01dc2ed03fd00e605a80b30abd00de11a85aa806b02740fa86628033061c008806901260d1200bc011034e061c1e54015858a19f2009c015002e00e42258013002a105c08884048027005401c80130032))) (q (q (ReplayFast.packedGroup 6 0xfc02c402787260142008c093007a009c0a280568017183c2bc80b70b3d001e05f814b009a014c00880a1000e011c3348191001e002c03680a9046202b2008c1410021014e0a585f6802302f4008404d817a082c044403d813200f40314001867608740008490807b025404c822708d900b602981b0802b000422c8297011e0a1409380b10922051418f821b07de0fb41f58463072a0cfc162818f002a089407e80bf011e0bfc0f9803d02ce071416c83c7023a094c010c15b035900060588021052e044402d808505fe050c0c783e106de03fc000804d033a002401684d880b70f94088829d028a016c01e828905b209bc08480cd04ba01c404d405b828a0444004862d07de0dcc08580550ca900860588289053a132c0438143058a008402d80b38456043a058c29d006900f601e84e5011b0b9c3178034807b023423583e5094500d616d85f704ea00d40a480450236094401e866d01ca0f3c069403581620b6c128813b006902c6058813d039100d617380e7026a00d400440b1849e053201ac56b005200d403c40ad8c46156c30e81a901f20252055c33b0485028e0bc81c080770664051803a80431894010409d8c4a035a04dc625022902663128232812f189413e40958c4a10ea049c6250445009e31280268123189411e408f8c4a123a046c62509c5022e31284f8810f189426440858c4a145a041c625099901de31284e080eb189428340738c4a131a034c6250a29019e31284ee80cb189426a40638c4a11ea030c6250915017631284be80b70c241ec86270cee18b4251405780ae016c2a480f50a81016e07d80f90b69015e2df85d101ee153a00fc2d7003d00d60cb86748067005c004402f84ca00aa016c163036500ae1bf83c8804f0e64188832509b50096107820b0091008619e8006803f097c137401b838e05f200cc14f001e0542008c215042e00ea007c147002209ec0d38073017600ec00780a70329004604d8073028e191c012813101ca009c287817301a5003e15b81c70c8e04ca006c12103d1001e2ff80070b2e003c2c48075010a00341ea80a90ae2154c0158604801f029c006c0070b2e169405985f8800f181c00685ed000e191c1c980a703ce025c054855307aa15c402e86050c0217fc10f81a9087900360068571000e191c1c980a7015207dc09486010b1217f42e680910306154c02e810702760324007400d87aa001e003839305bd001e00382a1002217f40da83930c02007c2d280070032006c1cb800c80230e4c00383970c02060c2d28021000e0064150800d8b1218042d2800d012a19142f685a5012a04e405c4007802216240f8860103ee17f40c185a5012a079c016820506ea0e440038168805b07c416f401183e218040fb85fd03f2079c2d28019002200b40558553006a07642fd860502aa06ac0e940118022030c2fd402d8bda07c430081f70bfa060c01085a5012a079c01682df078500b606d80df0b9a038c2e2401f831617fa00cc0690bfd003e00f81470016031c08185f8800300bc29980190a5a0004007802d00ed0006035802d0a42000402b851e805b016c29a80010a3e029c28e80750a6200b401583d50a3500be000851f006614840308075005d018629880330a42029c28e802d0152146429a8065031608d4030405b8152146200cc53100320924122818680af02c428d401980321484019c0010a3e02cc295401986ee0d74000851f014e199428e400f83aa1472000c0010a4a006404e852b006614b400780d501ba036429c852700ae01cc03780630a41003e033851d001a00cc2968019013a0004292801f011a14cc016824b0492091c067836d06d60e2400780ed0a62062c1a5805b011603ba031c0b50a35003e0468533001e062c298400f8496091c0008525019e0da41b282450a46003c00c806706da0e7c1b5851d001a00cc296809d003e00b41a5805b00c614e413381130105019e019852d003204ac0614033811a14cc0c4852b00021494125824701260e041b580cf01a2036408285270ce6146a00cc5290002149406d824b048e033c00c851d024a148c046853306da0e7c070808e8033023429985290496091c000852501b6033c1b6839f01c214e41a6835f0132006429685350066029c2904033805a08dc03380b90a4e016c07880568033092c12380010a4a033c1b48367011a14cc124824503bd0006071808d0a6604a42948245049204b404380c30a5a06240af838106f6038429c836706ee004404c802d0a46037c00085210032016c0198021010214bc0fb8536803303a4080852f0a62008400c4001805a02b428c80010a61021e094808681c3091c12282f101c2063413440ef82d614ba043c51d010e14a2049c249048a057a047c0ef0a7102361c98536810f038c09285228107149c0a4853a805b00b4290808d012a024c043851d0a6614a40cf851e805b00b42998091005d00b6016851f010a00be053851c805b00bc01680830492091c323817f004a079c297816d070e0dac0b28525025214a40e7808f0a3905961258247019d04be09780250261047e15a82b302de07ea009c013050e192c04d8347027e02f40a7811b004d004e3258287027e191c106801305f5043e190826281e70c840b2405f8642017a01bc321006d0226190823880f30c84126406d8642095a009c3210025) (ReplayFast.packedGroup 5 0x3600280890019002e00d800905da043c0fb80170372030c03580ae800b002c00c8013050e0d1c170813f0036009c03f804b000a0b7200cc00b004a023400c8021007208c4004801185da004400b4021804600240ab80208047002c019801b806e0a8400d4021803200840df401b80360532010c009003200940468655046100660058025011a19cc02c814d0076010c01f8031003200f4094866d03a2170a00cc00b004a023402081b504620024176804b02b200460e68020801f197c075814c8017002c05483d50296003c012808d0176006409780e30342043c0088647004500660468025001208c405e81750789002e0128007811a001c00c80bd046202240b883c4800f006400380bd07aa002c09580890c8e013c08f8008804b02fc0128241013e0094014c0410071009e155814c804b02cc012402185da008407340258012009c01a8339004a00a40bb80450789009605f8027006a0ce401b8047026e023411f80e705660b3c135805f004a007414b814502b600041ee82c105ea00ac0ff40478516053201bc2a1010200dc0a64027817e09b43398027048500e60de803904f1008e3058577016e1672001c0230005006e00d8002808b0a74140403b853a025a01bc29d008900d619d800280630a9400140238036008a012c025006a00c402e84ab0436125a01ac087095e12f413f849a804b020c259849f04fe1302011c33b04d9007e141801e8043072c051400582ba0202001c035000600dc00282cd01961702002c037000600d401283e1072a008c002822709ae14242468021076d00de01a80050006050c246400380460014079821d058a0b441578225044e00dc25a8003093100de002802301e60b1410e82d1055e089c01b83e508c100de0fa8008804b00143288508804700142388143006a13c425680050ca213aa002c023045e01a401b808b00ce00940d1839d00460784004800500c900de0598022804b0514039402380e600d4034829b00ee0b640a2863107d618f41f7837300460334033810d00120eec02a819b00ca0c540d64023804601a4163807705b6027410e8067058201dc163808b05ce071416a8135026201f409b81ed071e0bda011c02304aa01cc03a834700c2026c13980cb028a03142e4402385ca0bac0f2401b806e046400d802303ee0f12011c037004a19cc01d8171004500ee01b800f009201ec06080a4803700dc33983030036012201bc037022e00ec2b78220806f003c1c580ab006d00ee08b8119029200ec151404184ea01ac02c806f0082010c0a681b7027e032410c800902ee055c0d7816704ee07ac0d28453028a119a01ec10f0102)) (q (ReplayFast.packedGroup 2 0x55c00e8134800304dc02c806b036a00b40578057012201e40ad80c302ce0b3c175800d0002005400f8486801b0b040174007800a02340038011014e00340a582310bea162c09185ee8023023400580090052004411840078016001c0a9867300a1002e0058647001b029c05e800901960034105816103b9) (ReplayFast.packedGroup 1 0x580010ce60304145400180160a1c0038003017e003c0048005011a054c0a6813b005208fc00081b90ad6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10789 : (runProg 5 (evenMask 217) (s10789,get4 s10789 0) p10789).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h15 h26 h47 h64 h78 h91 h93 h94 h96 h103 h104 h106 h110 h114
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u90 := (R u26 Z1288 26)
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u93 (R u91 Z1580 91) 93) 96)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u93 Z3149 93) 117) 121)
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u85 := (R (R (R (R u93 (R Z1495 u89 89) 93) u94 94) u95 95) u125 125)
  have u77 := (R (R (R (R u93 (R Z1496 u89 89) 93) u94 94) u95 95) u125 125)
  have u118 := (R u117 (R u85 Z2741 85) 117)
  have u119 := (R u117 (R u85 Z2745 85) 117)
  have u113 := (R u117 (R u85 Z2748 85) 117)
  have u101 := (R u117 (R u85 Z2751 85) 117)
  have u69 := (R u85 (R u77 (R u65 Z218 65) 77) 85)
  have u13 := (R u77 Z599 77)
  have u73 := (R u93 (R u78 (R u77 Z631 77) 78) 93)
  have u109 := (R u93 (R u78 (R u77 Z635 77) 78) 93)
  have u21 := (R u85 Z1023 85)
  have u86 := (R u117 (R u93 (R u85 Z1058 85) 93) 117)
  have u87 := (R u117 (R u93 (R u85 Z1064 85) 93) 117)
  have u81 := (R u117 (R u93 (R u85 Z1067 85) 93) 117)
  have good : Claims4 f s10789 := ⟨⟨⟨⟨⟨(R u1 Z8 1),Z2242,(R Z4178 u86 86),(R (R Z7762 u64 64) u94 94)⟩,⟨(R (R Z541 u73 73) u79 79),(R u53 (R Z2736 u21 21) 53),(R (R Z5180 u86 86) u114 114),(R (R Z541 u73 73) u79 79)⟩,⟨(R Z1101 u21 21),(R u57 (R u53 Z3116 53) 57),(R Z5855 u114 114),(R Z1101 u21 21)⟩,⟨(R u4 Z1825 4),Z3639,(R Z7117 u64 64),(R u4 Z1825 4)⟩⟩,⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z2321 u13 13) u47 47),Z4502,(R (R Z7843 u47 47) u110 110)⟩,⟨(R u68 Z590 68),(R Z2883 u64 64),(R Z5281 u87 87),(R u68 Z590 68)⟩,⟨(R u26 Z1299 26),(R Z3237 u47 47),(R Z6309 u94 94),(R u26 Z1299 26)⟩,⟨Z1931,Z3759,(R Z7433 u64 64),Z1931⟩⟩,⟨⟨(R u68 Z169 68),(R (R Z2502 u104 104) u110 110),(R Z4678 u114 114),(R u68 Z169 68)⟩,⟨(R u96 Z803 96),(R u57 (R u26 Z2950 26) 57),(R (R Z5302 u87 87) u114 114),(R u96 Z803 96)⟩,⟨(R u96 Z1438 96),Z3337,(R Z6797 u95 95),(R u96 Z1438 96)⟩,⟨Z2044,Z3828,(R (R Z7527 u94 94) u110 110),Z2044⟩⟩,⟨⟨(R u4 Z345 4),Z2668,(R Z5134 u86 86),(R u4 Z345 4)⟩,⟨(R u4 Z990 4),(R u121 (R u91 Z3029 91) 121),Z5812,(R u4 Z990 4)⟩,⟨(R u106 Z1740 106),Z3470,(R Z6916 u64 64),(R u106 Z1740 106)⟩,⟨(R u106 Z2186 106),Z3877,(R (R Z7677 u64 64) u104 104),(R u106 Z2186 106)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81),(R u106 Z2269 106),(R Z4218 u87 87),(R (R Z7773 u47 47) u95 95)⟩,⟨(R u4 Z554 4),(R u53 Z2757 53),(R Z5187 u86 86),(R u4 Z554 4)⟩,⟨(R Z1151 u21 21),(R Z3180 u64 64),(R Z5859 u114 114),(R Z1151 u21 21)⟩,⟨(R u4 Z1833 4),Z3651,(R (R Z7136 u64 64) u94 94),(R u4 Z1833 4)⟩⟩,⟨⟨(R u68 (R u65 Z118 65) 68),Z2362,Z4594,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u78 (R u77 Z680 77) 78),(R u57 Z2914 57),(R (R Z5285 u87 87) u109 109),(R u78 (R u77 Z680 77) 78)⟩,⟨(R u91 Z1375 91),(R u96 Z3294 96),(R Z6493 u94 94),(R u91 Z1375 91)⟩,⟨Z1939,Z3776,(R (R Z7460 u64 64) u95 95),Z1939⟩⟩,⟨⟨(R u68 Z174 68),(R u57 (R u53 Z2524 53) 57),Z4714,(R u68 Z174 68)⟩,⟨(R (R (R Z914 u81 81) u90 90) u114 114),(R u121 Z2973 121),(R Z5310 u87 87),(R (R (R Z914 u81 81) u90 90) u114 114)⟩,⟨(R u96 Z1650 96),Z3355,(R Z6820 u95 95),(R u96 Z1650 96)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z3840,(R Z7537 u95 95),(R u121 (R u106 Z2117 106) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z2690,(R (R Z5159 u86 86) u114 114),(R u4 Z352 4)⟩,⟨(R u68 Z1006 68),(R u121 Z3039 121),(R Z5822 u109 109),(R u68 Z1006 68)⟩,⟨(R Z1787 u39 39),Z3500,(R Z6958 u64 64),(R Z1787 u39 39)⟩,⟨Z2198,Z3881,(R Z7687 u64 64),Z2198⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u106 Z2280 106),(R Z4238 u87 87),(R (R Z7805 u47 47) u104 104)⟩,⟨(R u4 Z561 4),(R u53 Z2762 53),(R Z5191 u86 86),(R u4 Z561 4)⟩,⟨Z1186,(R (R (R Z3207 u94 94) u110 110) u125 125),Z5869,Z1186⟩,⟨(R u68 Z1853 68),Z3725,(R Z7201 u64 64),(R u68 Z1853 68)⟩⟩,⟨⟨(R u4 Z157 4),(R (R Z2450 u79 79) u109 109),(R (R Z4626 u109 109) u114 114),(R u4 Z157 4)⟩,⟨(R u15 Z710 15),(R u57 Z2929 57),(R (R Z5290 u87 87) u109 109),(R u15 Z710 15)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u95 95),(R u96 Z3303 96),(R (R Z6545 u94 94) u104 104),(R (R u91 (R Z1389 u89 89) 91) u95 95)⟩,⟨(R (R (R (R Z1974 u101 101) u104 104) u110 110) u118 118),Z3799,Z7501,(R (R (R (R Z1974 u101 101) u104 104) u110 110) u118 118)⟩⟩,⟨⟨(R Z250 u14 14),Z2582,Z4730,(R Z250 u14 14)⟩,⟨(R Z943 u27 27),(R u57 Z3000 57),Z5691,(R Z943 u27 27)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z3375,(R (R Z6845 u47 47) u94 94),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R u106 Z2171 106),Z3861,(R (R Z7643 u94 94) u95 95),(R u106 Z2171 106)⟩⟩,⟨⟨(R u68 Z372 68),Z2710,(R (R Z5168 u86 86) u109 109),(R u68 Z372 68)⟩,⟨(R u68 Z1015 68),Z3072,(R Z5834 u109 109),(R u68 Z1015 68)⟩,⟨(R u103 Z1796 103),Z3534,(R (R Z7000 u64 64) u94 94),(R u103 Z1796 103)⟩,⟨Z2222,Z3885,(R (R Z7727 u47 47) u110 110),Z2222⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z2293,Z4478,(R (R (R Z7837 u47 47) u104 104) u110 110)⟩,⟨(R u68 Z574 68),(R u53 Z2817 53),(R Z5254 u87 87),(R u68 Z574 68)⟩,⟨(R u96 Z1228 96),(R (R Z3232 u47 47) u64 64),(R Z5989 u94 94),(R u96 Z1228 96)⟩,⟨(R u68 Z1864 68),Z3733,(R (R Z7262 u47 47) u95 95),(R u68 Z1864 68)⟩⟩,⟨⟨(R u68 Z165 68),Z2469,(R Z4652 u114 114),(R u68 Z165 68)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R u121 (R (R Z2945 u89 89) u113 113) 121) u125 125),(R Z5296 u87 87),(R (R Z784 u14 14) u32 32)⟩,⟨(R u26 Z1409 26),(R u96 Z3309 96),(R Z6561 u94 94),(R u26 Z1409 26)⟩,⟨(R (R (R u103 (R Z2026 u101 101) 103) u104 104) u119 119),Z3806,Z7510,(R (R (R u103 (R Z2026 u101 101) 103) u104 104) u119 119)⟩⟩,⟨⟨(R (R (R Z328 u69 69) u79 79) u87 87),(R (R Z2661 u113 113) u119 119),(R (R Z5070 u86 86) u87 87),(R (R (R Z328 u69 69) u79 79) u87 87)⟩,⟨(R u4 Z976 4),(R u57 Z3011 57),Z5706,(R u4 Z976 4)⟩,⟨(R (R Z1706 u101 101) u113 113),Z3415,(R (R Z6878 u47 47) u110 110),(R (R Z1706 u101 101) u113 113)⟩,⟨(R u106 Z2182 106),Z3873,(R (R Z7651 u64 64) u94 94),(R u106 Z2182 106)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z2718 u114 114),(R Z5175 u86 86),(R (R Z462 u14 14) u42 42)⟩,⟨Z1090,Z3089,Z5848,Z1090⟩,⟨Z1805,Z3620,(R (R Z7035 u47 47) u64 64),Z1805⟩,⟨Z2234,(R (R Z4158 u86 86) u109 109),(R (R (R Z7740 u64 64) u94 94) u95 95),Z2234⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z2248,(R Z4182 u86 86),(R (R (R Z7763 u47 47) u94 94) u110 110)⟩,⟨Z546,(R u53 Z2754 53),(R (R Z5181 u86 86) u114 114),Z546⟩,⟨Z1134,(R u57 (R u53 Z3122 53) 57),(R Z5856 u114 114),Z1134⟩,⟨(R u4 Z1827 4),Z3641,(R Z7119 u95 95),(R u4 Z1827 4)⟩⟩,⟨⟨(R u68 (R u65 Z115 65) 68),Z2350,Z4506,(R (R (R Z7850 u47 47) u64 64) u110 110)⟩,⟨(R u68 Z592 68),(R (R (R Z2906 u104 104) u118 118) u119 119),(R Z5282 u87 87),(R u68 Z592 68)⟩,⟨(R u26 Z1300 26),(R (R (R Z3259 u95 95) u119 119) u125 125),(R Z6361 u94 94),(R u26 Z1300 26)⟩,⟨Z1933,Z3762,(R (R Z7450 u47 47) u94 94),Z1933⟩⟩,⟨⟨(R u68 Z170 68),(R (R Z2506 u104 104) u110 110),(R Z4682 u114 114),(R u68 Z170 68)⟩,⟨(R u1 Z814 1),(R u57 Z2951 57),(R Z5305 u87 87),(R u1 Z814 1)⟩,⟨(R u26 Z1518 26),Z3341,(R Z6803 u47 47),(R u26 Z1518 26)⟩,⟨(R Z2052 u39 39),Z3829,(R (R Z7528 u47 47) u94 94),(R Z2052 u39 39)⟩⟩,⟨⟨(R u4 Z346 4),Z2671,(R Z5135 u86 86),(R u4 Z346 4)⟩,⟨(R u68 Z999 68),(R u121 Z3036 121),Z5814,(R u68 Z999 68)⟩,⟨(R u106 Z1743 106),Z3471,(R Z6943 u47 47),(R u106 Z1743 106)⟩,⟨(R (R u106 Z2187 106) u110 110),Z3878,(R Z7681 u64 64),(R (R u106 Z2187 106) u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u106 Z2270 106),(R (R Z4222 u87 87) u109 109),(R (R (R Z7791 u47 47) u95 95) u110 110)⟩,⟨(R u4 Z555 4),(R u53 Z2758 53),(R Z5188 u86 86),(R u4 Z555 4)⟩,⟨(R Z1153 u21 21),(R Z3181 u64 64),(R Z5860 u114 114),(R Z1153 u21 21)⟩,⟨(R u4 Z1836 4),Z3691,(R (R Z7142 u47 47) u95 95),(R u4 Z1836 4)⟩⟩,⟨⟨(R u4 Z153 4),(R u103 Z2432 103),(R Z4598 u114 114),(R u4 Z153 4)⟩,⟨(R u78 (R u77 Z683 77) 78),(R u57 Z2917 57),(R (R (R Z5286 u87 87) u109 109) u114 114),(R u78 (R u77 Z683 77) 78)⟩,⟨(R u91 Z1377 91),(R u96 Z3297 96),(R (R Z6533 u94 94) u95 95),(R u91 Z1377 91)⟩,⟨Z1942,Z3778,(R (R Z7476 u47 47) u104 104),Z1942⟩⟩,⟨⟨(R u1 Z176 1),(R u57 (R u53 Z2525 53) 57),Z4718,(R u1 Z176 1)⟩,⟨(R (R (R (R Z915 u81 81) u86 86) u90 90) u114 114),(R u121 (R u106 Z2975 106) 121),(R Z5311 u87 87),(R (R (R (R Z915 u81 81) u86 86) u90 90) u114 114)⟩,⟨(R u96 Z1651 96),Z3357,(R Z6826 u47 47),(R u96 Z1651 96)⟩,⟨(R u121 Z2123 121),Z3854,(R Z7577 u64 64),(R u121 Z2123 121)⟩⟩,⟨⟨(R u68 Z361 68),Z2697,(R Z5162 u86 86),(R u68 Z361 68)⟩,⟨(R u68 Z1008 68),(R u121 (R u91 Z3040 91) 121),(R (R Z5824 u109 109) u114 114),(R u68 Z1008 68)⟩,⟨(R Z1788 u39 39),Z3505,(R Z6970 u64 64),(R Z1788 u39 39)⟩,⟨(R Z2210 u47 47),Z3882,(R (R Z7688 u94 94) u95 95),(R Z2210 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u106 Z2281 106),(R Z4242 u87 87),(R (R Z7812 u47 47) u110 110)⟩,⟨(R u4 Z563 4),(R u53 Z2763 53),(R (R Z5250 u87 87) u109 109),(R u4 Z563 4)⟩,⟨Z1198,(R (R (R (R Z3208 u94 94) u110 110) u118 118) u125 125),Z5870,Z1198⟩,⟨(R u68 Z1854 68),Z3726,(R Z7237 u64 64),(R u68 Z1854 68)⟩⟩,⟨⟨(R u4 Z158 4),Z2454,(R Z4634 u109 109),(R u4 Z158 4)⟩,⟨(R u15 Z711 15),(R u121 Z2930 121),(R (R Z5291 u87 87) u109 109),(R u15 Z711 15)⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u95 95),(R u96 Z3305 96),(R Z6549 u94 94),(R (R u91 (R Z1390 u89 89) 91) u95 95)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z3800,(R Z7502 u94 94),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩⟩,⟨⟨(R u78 Z269 78),Z2585,(R (R Z5061 u86 86) u87 87),(R u78 Z269 78)⟩,⟨(R (R Z966 u81 81) u87 87),(R u57 Z3001 57),Z5692,(R (R Z966 u81 81) u87 87)⟩,⟨(R u96 (R (R Z1656 u94 94) u95 95) 96),Z3376,(R (R Z6847 u64 64) u94 94),(R u96 (R (R Z1656 u94 94) u95 95) 96)⟩,⟨(R u106 Z2176 106),Z3863,(R Z7644 u94 94),(R u106 Z2176 106)⟩⟩,⟨⟨(R u68 Z377 68),(R Z2713 u114 114),(R (R Z5169 u86 86) u109 109),(R u68 Z377 68)⟩,⟨(R u68 Z1016 68),(R Z3073 u64 64),(R Z5837 u109 109),(R u68 Z1016 68)⟩,⟨Z1799,Z3540,(R (R Z7006 u47 47) u95 95),Z1799⟩,⟨Z2224,(R (R Z4122 u86 86) u87 87),(R (R Z7733 u94 94) u95 95),Z2224⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z2316 u47 47),(R Z4482 u109 109),(R (R (R Z7839 u64 64) u104 104) u110 110)⟩,⟨(R u68 Z577 68),(R u53 Z2821 53),(R Z5255 u87 87),(R u68 Z577 68)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z3233 u64 64),(R Z6061 u94 94),(R (R Z1231 u86 86) u87 87)⟩,⟨(R u53 Z1879 53),Z3735,(R (R Z7264 u64 64) u95 95),(R u53 Z1879 53)⟩⟩,⟨⟨(R u68 Z166 68),Z2472,Z4662,(R u68 Z166 68)⟩,⟨(R u96 (R u78 Z796 78) 96),Z2946,(R (R Z5299 u87 87) u114 114),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 (R u91 Z1425 91) 96),(R u96 Z3310 96),(R (R Z6565 u64 64) u94 94),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u119 119),Z3809,(R Z7511 u64 64),(R (R (R u103 (R Z2027 u101 101) 103) u104 104) u119 119)⟩⟩,⟨⟨Z334,(R (R Z2665 u113 113) u119 119),(R (R Z5130 u86 86) u109 109),Z334⟩,⟨(R u4 Z978 4),(R u121 Z3026 121),Z5707,(R u4 Z978 4)⟩,⟨Z1712,Z3417,(R (R Z6882 u47 47) u64 64),Z1712⟩,⟨(R (R u106 Z2183 106) u110 110),Z3874,(R (R Z7659 u64 64) u95 95),(R (R u106 Z2183 106) u110 110)⟩⟩,⟨⟨(R u106 (R u78 Z479 78) 106),(R u53 Z2721 53),(R Z5176 u86 86),(R u106 (R u78 Z479 78) 106)⟩,⟨Z1093,Z3103,Z5850,Z1093⟩,⟨(R u103 Z1808 103),Z3633,Z7083,(R u103 Z1808 103)⟩,⟨Z2236,(R (R Z4166 u86 86) u114 114),(R (R Z7747 u64 64) u94 94),Z2236⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z2264 u42 42),(R Z4186 u86 86),(R (R (R Z7765 u64 64) u94 94) u110 110)⟩,⟨(R u4 Z548 4),(R u53 Z2755 53),(R (R Z5182 u86 86) u114 114),(R u4 Z548 4)⟩,⟨Z1146,Z3158,(R Z5857 u114 114),Z1146⟩,⟨(R u4 Z1828 4),Z3642,(R (R Z7128 u94 94) u95 95),(R u4 Z1828 4)⟩⟩,⟨⟨(R u68 (R u65 Z116 65) 68),Z2351,Z4510,(R u68 (R u65 Z116 65) 68)⟩,⟨Z595,(R (R (R Z2908 u104 104) u118 118) u119 119),(R Z5283 u87 87),Z595⟩,⟨(R u26 Z1302 26),(R (R (R Z3261 u95 95) u119 119) u125 125),(R Z6409 u94 94),(R u26 Z1302 26)⟩,⟨Z1935,Z3763,(R (R Z7452 u64 64) u94 94),Z1935⟩⟩,⟨⟨(R u68 Z171 68),(R u57 (R u53 Z2512 53) 57),(R Z4686 u114 114),(R u68 Z171 68)⟩,⟨(R u26 Z882 26),(R u57 (R u26 Z2953 26) 57),(R Z5307 u87 87),(R u26 Z882 26)⟩,⟨(R u15 Z1573 15),Z3352,(R Z6805 u64 64),(R u15 Z1573 15)⟩,⟨(R u57 Z2095 57),Z3830,(R (R Z7530 u64 64) u94 94),(R u57 Z2095 57)⟩⟩,⟨⟨(R u4 Z347 4),Z2677,(R Z5136 u86 86),(R u4 Z347 4)⟩,⟨(R u68 Z1002 68),(R u121 Z3037 121),Z5815,(R u68 Z1002 68)⟩,⟨(R Z1761 u114 114),Z3489,(R Z6945 u64 64),(R Z1761 u114 114)⟩,⟨(R (R u106 Z2188 106) u110 110),Z3879,(R (R Z7684 u64 64) u110 110),(R (R u106 Z2188 106) u110 110)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u106 Z2271 106),(R (R Z4230 u87 87) u114 114),(R (R Z7794 u47 47) u95 95)⟩,⟨(R u4 Z557 4),(R u53 Z2760 53),(R Z5189 u86 86),(R u4 Z557 4)⟩,⟨(R Z1155 u21 21),Z3183,Z5864,(R Z1155 u21 21)⟩,⟨(R u4 Z1838 4),Z3719,(R (R Z7167 u47 47) u110 110),(R u4 Z1838 4)⟩⟩,⟨⟨(R u4 Z155 4),(R u103 Z2435 103),Z4606,(R u4 Z155 4)⟩,⟨(R u78 Z689 78),(R u57 Z2921 57),(R (R Z5288 u87 87) u109 109),(R u78 Z689 78)⟩,⟨(R u91 Z1387 91),(R u96 Z3299 96),(R Z6537 u94 94),(R u91 Z1387 91)⟩,⟨(R (R (R (R Z1971 u101 101) u104 104) u110 110) u118 118),Z3780,(R Z7480 u47 47),(R (R (R (R Z1971 u101 101) u104 104) u110 110) u118 118)⟩⟩,⟨⟨Z228,Z2576,Z4722,Z228⟩,⟨Z917,(R u121 (R u106 Z2978 106) 121),(R Z5312 u87 87),Z917⟩,⟨(R u96 (R (R Z1653 u94 94) u95 95) 96),Z3359,(R Z6828 u64 64),(R u96 (R (R Z1653 u94 94) u95 95) 96)⟩,⟨(R u106 Z2164 106),Z3859,(R (R Z7596 u64 64) u94 94),(R u106 Z2164 106)⟩⟩,⟨⟨(R u68 Z365 68),Z2698,(R (R Z5165 u86 86) u109 109),(R u68 Z365 68)⟩,⟨(R u68 Z1010 68),(R u121 (R u91 Z3041 91) 121),(R Z5832 u109 109),(R u68 Z1010 68)⟩,⟨Z1789,Z3506,(R Z6981 u64 64),Z1789⟩,⟨(R Z2212 u47 47),Z3883,(R (R Z7696 u64 64) u94 94),(R Z2212 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u106 Z2282 106),(R Z4246 u87 87),(R Z7817 u64 64)⟩,⟨(R u4 Z564 4),(R u53 Z2808 53),(R Z5251 u87 87),(R u4 Z564 4)⟩,⟨(R Z1203 u32 32),(R (R (R (R Z3209 u94 94) u110 110) u118 118) u125 125),Z5871,(R Z1203 u32 32)⟩,⟨(R u68 Z1859 68),Z3727,(R (R Z7254 u47 47) u94 94),(R u68 Z1859 68)⟩⟩,⟨⟨(R u68 Z159 68),Z2465,(R Z4642 u109 109),(R u68 Z159 68)⟩,⟨(R u15 Z713 15),(R u121 Z2933 121),(R Z5294 u87 87),(R u15 Z713 15)⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u95 95),(R u96 Z3306 96),(R (R Z6553 u94 94) u110 110),(R (R u91 (R Z1393 u89 89) 91) u95 95)⟩,⟨(R u103 Z2021 103),Z3801,(R Z7503 u95 95),(R u103 Z2021 103)⟩⟩,⟨⟨Z281,Z2613,(R (R (R Z5067 u86 86) u87 87) u114 114),Z281⟩,⟨Z970,(R u57 Z3002 57),Z5703,Z970⟩,⟨(R u1 Z1663 1),Z3382,(R Z6860 u47 47),(R u1 Z1663 1)⟩,⟨(R u106 Z2177 106),Z3866,(R (R Z7649 u47 47) u94 94),(R u106 Z2177 106)⟩⟩,⟨⟨(R u1 Z389 1),(R Z2714 u114 114),(R (R Z5170 u86 86) u109 109),(R u1 Z389 1)⟩,⟨Z1087,(R Z3074 u64 64),(R Z5840 u114 114),Z1087⟩,⟨(R u103 Z1802 103),Z3550,(R (R Z7008 u64 64) u95 95),(R u103 Z1802 103)⟩,⟨Z2228,(R Z4142 u86 86),(R (R (R Z7738 u47 47) u94 94) u95 95),Z2228⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z2318 u13 13) u47 47),Z4486,(R (R (R Z7841 u47 47) u64 64) u104 104)⟩,⟨(R u68 Z580 68),Z2859,(R Z5256 u87 87),(R u68 Z580 68)⟩,⟨(R u26 Z1293 26),(R (R Z3234 u47 47) u64 64),(R Z6129 u94 94),(R u26 Z1293 26)⟩,⟨Z1928,Z3739,(R (R Z7287 u47 47) u110 110),Z1928⟩⟩,⟨⟨(R u68 Z167 68),(R (R Z2475 u47 47) u64 64),Z4664,(R u68 Z167 68)⟩,⟨(R u96 (R u78 Z798 78) 96),(R u57 Z2947 57),(R (R Z5300 u87 87) u114 114),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z3311,Z6736,(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R u103 Z2028 103) u104 104) u119 119),Z3823,(R Z7513 u95 95),(R (R (R u103 Z2028 103) u104 104) u119 119)⟩⟩,⟨⟨(R u4 Z335 4),Z2666,(R Z5131 u86 86),(R u4 Z335 4)⟩,⟨(R u4 Z980 4),(R u121 Z3027 121),Z5800,(R u4 Z980 4)⟩,⟨(R Z1734 u42 42),Z3420,(R Z6883 u64 64),(R Z1734 u42 42)⟩,⟨(R (R u106 Z2184 106) u110 110),Z3875,(R Z7666 u64 64),(R (R u106 Z2184 106) u110 110)⟩⟩,⟨⟨Z493,(R u53 Z2724 53),(R (R Z5178 u86 86) u114 114),Z493⟩,⟨(R Z1098 u21 21),Z3104,Z5851,(R Z1098 u21 21)⟩,⟨Z1815,Z3635,(R Z7086 u95 95),Z1815⟩,⟨Z2238,(R (R Z4168 u86 86) u114 114),(R (R Z7753 u64 64) u94 94),Z2238⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2268 u42 42),(R Z4206 u87 87),(R (R (R Z7767 u47 47) u64 64) u94 94)⟩,⟨(R u4 Z551 4),(R u53 Z2756 53),(R Z5184 u86 86),(R u4 Z551 4)⟩,⟨Z1149,(R Z3179 u64 64),(R Z5858 u114 114),Z1149⟩,⟨(R u4 Z1831 4),Z3649,(R Z7132 u94 94),(R u4 Z1831 4)⟩⟩,⟨⟨(R u68 (R u65 Z117 65) 68),Z2356,(R Z4590 u109 109),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u78 (R u77 Z679 77) 78),(R (R (R Z2909 u104 104) u118 118) u119 119),(R Z5284 u87 87),(R u78 (R u77 Z679 77) 78)⟩,⟨(R u26 Z1305 26),(R (R (R Z3263 u95 95) u119 119) u125 125),(R Z6453 u94 94),(R u26 Z1305 26)⟩,⟨Z1937,Z3775,(R (R Z7458 u47 47) u95 95),Z1937⟩⟩,⟨⟨(R u68 Z173 68),(R u57 (R u53 Z2518 53) 57),(R Z4690 u114 114),(R u68 Z173 68)⟩,⟨Z887,(R u57 (R u26 Z2955 26) 57),(R Z5308 u87 87),Z887⟩,⟨(R u96 Z1649 96),Z3353,(R Z6819 u94 94),(R u96 Z1649 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z3837,(R (R Z7536 u47 47) u95 95),(R u121 (R u106 Z2112 106) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z2689,(R Z5137 u86 86),(R u4 Z351 4)⟩,⟨(R u68 Z1004 68),(R u121 (R u91 Z3038 91) 121),(R Z5821 u109 109),(R u68 Z1004 68)⟩,⟨Z1765,Z3498,(R Z6949 u94 94),Z1765⟩,⟨Z2189,Z3880,(R (R Z7686 u47 47) u64 64),Z2189⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u106 Z2272 106),(R Z4234 u87 87),(R (R (R Z7795 u47 47) u64 64) u95 95)⟩,⟨(R u4 Z560 4),(R u53 Z2761 53),(R Z5190 u86 86),(R u4 Z560 4)⟩,⟨Z1182,(R (R (R Z3205 u110 110) u118 118) u125 125),Z5866,Z1182⟩,⟨(R u68 Z1848 68),Z3722,(R Z7199 u47 47),(R u68 Z1848 68)⟩⟩,⟨⟨(R u4 Z156 4),(R u103 Z2444 103),(R Z4622 u109 109),(R u4 Z156 4)⟩,⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R u57 Z2926 57),(R (R Z5289 u87 87) u109 109),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u95 95),(R u96 Z3300 96),(R Z6541 u94 94),(R (R u91 (R Z1388 u89 89) 91) u95 95)⟩,⟨(R (R (R Z1973 u101 101) u104 104) u118 118),Z3783,(R (R Z7483 u47 47) u110 110),(R (R (R Z1973 u101 101) u104 104) u118 118)⟩⟩,⟨⟨(R Z249 u14 14),Z2581,Z4726,(R Z249 u14 14)⟩,⟨(R Z941 u27 27),Z2999,(R Z5686 u109 109),(R Z941 u27 27)⟩,⟨(R u96 (R (R Z1654 u94 94) u95 95) 96),Z3372,(R (R Z6839 u94 94) u95 95),(R u96 (R (R Z1654 u94 94) u95 95) 96)⟩,⟨(R u106 Z2166 106),Z3860,(R Z7642 u64 64),(R u106 Z2166 106)⟩⟩,⟨⟨(R u68 Z366 68),Z2709,(R (R (R Z5166 u86 86) u109 109) u114 114),(R u68 Z366 68)⟩,⟨(R u68 Z1012 68),Z3052,(R Z5833 u109 109),(R u68 Z1012 68)⟩,⟨Z1793,Z3531,(R Z6991 u64 64),Z1793⟩,⟨Z2219,Z3884,(R (R Z7702 u47 47) u95 95),Z2219⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u106 Z2284 106),(R Z4250 u87 87),(R (R Z7834 u47 47) u104 104)⟩,⟨(R u4 Z566 4),(R u53 Z2810 53),(R (R Z5252 u87 87) u114 114),(R u4 Z566 4)⟩,⟨(R u96 Z1226 96),Z3211,Z5872,(R u96 Z1226 96)⟩,⟨(R u68 Z1860 68),Z3729,(R (R Z7256 u64 64) u94 94),(R u68 Z1860 68)⟩⟩,⟨⟨(R u68 Z164 68),Z2467,(R Z4650 u114 114),(R u68 Z164 68)⟩,⟨(R u15 Z722 15),(R u121 Z2937 121),(R Z5295 u87 87),(R u15 Z722 15)⟩,⟨Z1394,(R u96 Z3308 96),(R (R Z6557 u47 47) u94 94),Z1394⟩,⟨(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u119 119),Z3803,(R Z7509 u47 47),(R (R (R u103 (R Z2024 u101 101) 103) u104 104) u119 119)⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z2660 u113 113) u119 119),(R (R Z5069 u86 86) u87 87),(R Z304 u39 39)⟩,⟨(R u4 Z973 4),(R u57 Z3010 57),Z5704,(R u4 Z973 4)⟩,⟨(R u65 Z1689 65),Z3413,(R (R Z6871 u47 47) u104 104),(R u65 Z1689 65)⟩,⟨(R u106 Z2178 106),Z3868,(R Z7650 u94 94),(R u106 Z2178 106)⟩⟩,⟨⟨Z440,(R Z2716 u114 114),(R (R Z5172 u86 86) u114 114),Z440⟩,⟨Z1088,(R Z3075 u64 64),Z5847,Z1088⟩,⟨(R u103 Z1803 103),Z3613,(R (R Z7031 u47 47) u110 110),(R u103 Z1803 103)⟩,⟨Z2233,(R Z4154 u86 86),(R (R Z7739 u94 94) u95 95),Z2233⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z2319 u13 13) u47 47),(R Z4490 u114 114),(R (R Z7842 u64 64) u104 104)⟩,⟨(R u68 Z581 68),(R Z2881 u64 64),(R Z5257 u87 87),(R u68 Z581 68)⟩,⟨(R u26 Z1296 26),(R (R Z3235 u47 47) u64 64),(R Z6193 u94 94),(R u26 Z1296 26)⟩,⟨Z1929,Z3756,(R (R Z7291 u47 47) u64 64),Z1929⟩⟩,⟨⟨(R u68 Z168 68),Z2486,Z4666,(R u68 Z168 68)⟩,⟨(R u96 (R u78 Z800 78) 96),(R u57 Z2948 57),(R (R Z5301 u87 87) u114 114),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z3331,(R Z6738 u94 94),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R u103 (R Z2029 u101 101) 103) u119 119),Z3826,(R (R Z7522 u94 94) u95 95),(R (R u103 (R Z2029 u101 101) 103) u119 119)⟩⟩,⟨⟨(R u4 Z339 4),Z2667,(R (R Z5132 u86 86) u114 114),(R u4 Z339 4)⟩,⟨(R u4 Z984 4),(R u121 Z3028 121),Z5811,(R u4 Z984 4)⟩,⟨(R Z1736 u42 42),Z3469,(R Z6914 u47 47),(R Z1736 u42 42)⟩,⟨(R (R u106 Z2185 106) u110 110),Z3876,(R Z7672 u64 64),(R (R u106 Z2185 106) u110 110)⟩⟩,⟨⟨(R u91 Z529 91),(R u53 Z2728 53),(R (R Z5179 u86 86) u114 114),(R u91 Z529 91)⟩,⟨(R Z1100 u21 21),(R u57 (R u53 Z3110 53) 57),Z5852,(R Z1100 u21 21)⟩,⟨(R u4 Z1822 4),Z3637,(R Z7108 u94 94),(R u4 Z1822 4)⟩,⟨Z2239,(R Z4174 u86 86),(R (R (R Z7758 u64 64) u94 94) u104 104),Z2239⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10789 ok10789)
