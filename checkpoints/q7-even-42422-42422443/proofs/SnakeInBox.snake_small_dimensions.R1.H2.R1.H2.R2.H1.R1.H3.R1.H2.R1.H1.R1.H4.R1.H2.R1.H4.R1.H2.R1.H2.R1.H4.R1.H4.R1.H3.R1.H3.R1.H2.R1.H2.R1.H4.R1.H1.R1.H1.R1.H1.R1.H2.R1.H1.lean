import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39977 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1153043561135718432) (lf 90117)) (node (lf 3825541159) (lf 783713204097630238) (lf 3825541159) (lf 3825541159)) (node (lf 1035945575395639430) (lf 9150621013826612281444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893027) (lf 7674539167076483022862) (lf 893027) (lf 893027))) (node (node (lf 7453250302387237781643) (lf 3375473) (lf 7969849220534656024624) (lf 7453250302387237781643)) (node (lf 105015105872015) (lf 1026933971449659436) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 846761398985261082) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312604388730732592) (lf 828746997589819412) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1243022086067363844) (lf 1089580) (lf 891817185998585918) (lf 1243022086067363844)) (node (lf 104465954128038) (lf 9150422829054728552500) (lf 104465954128038) (lf 104465954128038)) (node (lf 122610110882003) (lf 1130531062167699512) (lf 122610110882003) (lf 122610110882003)) (node (lf 1121531562716496056) (lf 108857825738772) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 52231030431759) (lf 963883579015348302) (lf 52231030431759) (lf 52231030431759)) (node (lf 8523341871) (lf 125358016593996) (lf 8523341871) (lf 8523341871)) (node (lf 1144036915530088606) (lf 8560009903114404757516) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3260685) (lf 7969732118148251156512) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597579) (lf 3342663) (lf 7674692301558441803812) (lf 1597579)) (node (lf 15637815465) (lf 112160789856286) (lf 15637815465) (lf 15637815465)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 1958091) (lf 6789140487533087719438) (lf 1958091) (lf 1958091))) (node (node (lf 9961593105864873607183) (lf 3473785) (lf 1153035865627951152) (lf 9961593105864873607183)) (node (lf 3288702993) (lf 1144040757645852716) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 1130517866417356832) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056419) (lf 87967104499732) (lf 2056419) (lf 2056419))) (node (node (lf 12416458905) (lf 1026916379263352837) (lf 1153035867104346182) (lf 12416458905)) (node (lf 136901614280873) (lf 9298122882434240004148) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711885015) (lf 140750105632828) (lf 16711885015) (lf 16711885015)) (node (lf 140754468946156) (lf 140753058463764) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 999903581619609742) (lf 1135024762902249558) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1144019321196232862) (lf 9298140911126400680014) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 130307766132933) (lf 7969786150348663422988) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227927) (lf 7969786161343779700768) (lf 3227927) (lf 3227927)))) (node (node (node (lf 204817) (lf 3342681) (lf 7674638259462424887334) (lf 204817)) (node (lf 837765199679471754) (lf 9150611968144450551838) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 42336231399437) (lf 1022418280012775438) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 7010591488410552565774) (lf 8389501005) (lf 8389501005))) (node (node (lf 1140973581) (lf 3506559) (lf 8560145035292481929272) (lf 1140973581)) (node (lf 12550840499) (lf 918829989012013102) (lf 12550840499) (lf 12550840499)) (node (lf 12396716465226405969936) (lf 1044959919126413348) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8121147479) (lf 828759092217905172) (lf 8121147479) (lf 8121147479))) (node (node (lf 102815008776339) (lf 12080685108) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 918836586081779770) (lf 105016045559963) (lf 105016045559963)) (node (lf 1126021967331868826) (lf 5903597691702104670220) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 140204310257855) (lf 6936768489915630878746) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013854883) (lf 17046757502) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 138552827412566) (lf 1597507) (lf 1597507)) (node (lf 135805324288167) (lf 1153025967607234572) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260709) (lf 8560136014899087638560) (lf 3260709) (lf 3260709)))) (node (node (node (lf 756688309946728580) (lf 3424613) (lf 7674674293757002055728) (lf 756688309946728580)) (node (lf 34637770743823) (lf 837768490630152236) (lf 34637770743823) (lf 34637770743823)) (node (lf 1062963875027697860) (lf 124806381305876) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8523735087) (lf 1153025967741452302) (lf 8523735087) (lf 8523735087))) (node (node (lf 14026940557) (lf 86870479208478) (lf 1153043562746331192) (lf 14026940557)) (node (lf 93091568025196665124454420) (lf 138550143057966) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1022431476434206768) (lf 14430134467) (lf 14430134467)) (node (lf 13872496543863466164312) (lf 999900278654697492) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 2214846491) (lf 12483338298) (lf 2214846491) (lf 2214846491)) (node (lf 68723570860085) (lf 136351925076026) (lf 68723570860085) (lf 68723570860085)) (node (lf 52232641437727) (lf 891789696731086860) (lf 52232641437727) (lf 52232641437727)) (node (lf 3227907) (lf 8560145018799807512602) (lf 3227907) (lf 3227907))) (node (node (lf 1026919682362613892) (lf 1144052852743716988) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15369543875) (lf 126459138850916) (lf 15369543875) (lf 15369543875)) (node (lf 62129454227529) (lf 738668406630416398) (lf 62129454227529) (lf 62129454227529)) (node (lf 3522863) (lf 7674737335355692335136) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 286739) (lf 3506497) (lf 6789194542823244169252) (lf 286739)) (node (lf 7046766629) (lf 98966650126366) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 9298276031209849946212) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1153006176531857422) (lf 909387) (lf 909387))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 1153025970023153712) (lf 81000834017446539126980612)) (node (lf 8781442908838841073806) (lf 117655261069356) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858300559) (lf 1130531060154433562) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 1044919782924828692) (lf 958515) (lf 958515))) (node (node (lf 152837887868952) (lf 126452763508780) (lf 1153035866567475262) (lf 152837887868952)) (node (lf 135252682408102) (lf 112162266251316) (lf 135252682408102) (lf 135252682408102)) (node (lf 135804250415303) (lf 1022421581634715708) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007707) (lf 972891874627551252) (lf 1007707) (lf 1007707))) (node (node (lf 122606352326811) (lf 1035941173053407310) (lf 122606352326811) (lf 122606352326811)) (node (lf 69823216705567) (lf 138552156323916) (lf 69823216705567) (lf 69823216705567)) (node (lf 843875) (lf 7674584201973245181964) (lf 843875) (lf 843875)) (node (lf 3211535) (lf 6494001599448057430048) (lf 3211535) (lf 3211535)))) (node (node (node (lf 7158066364012550996100) (lf 3457359) (lf 8191210142822503530532) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 9298086841542593069086) (lf 3154485291) (lf 3154485291)) (node (lf 13758980291) (lf 1022431474018287628) (lf 13758980291) (lf 13758980291)) (node (lf 2056395) (lf 1153011674090078222) (lf 2056395) (lf 2056395))) (node (node (lf 113810124972175) (lf 3375485) (lf 140749300269104) (lf 113810124972175)) (node (lf 91882494582086001678942224) (lf 7527082325669036064814) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8781650092566125297806) (lf 1044959918857977888) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1859763) (lf 792723697592205332) (lf 1859763) (lf 1859763))) (node (node (lf 50031738740763) (lf 1135002772535476270) (lf 1153043563685855302) (lf 50031738740763)) (node (lf 34638710399027) (lf 126455917625396) (lf 34638710399027) (lf 34638710399027)) (node (lf 136354006220952) (lf 140750239850558) (lf 136354006220952) (lf 136354006220952)) (node (lf 2089087) (lf 7010483408616565243930) (lf 2089087) (lf 2089087))) (node (node (lf 2214846481) (lf 15301910628) (lf 2214846481) (lf 2214846481)) (node (lf 4228325425) (lf 136353267253326) (lf 4228325425) (lf 4228325425)) (node (lf 1062977070778040516) (lf 1153018271025725452) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162395) (lf 1153018272367902752) (lf 3162395) (lf 3162395)))) (node (node (node (lf 598041) (lf 3473755) (lf 1153022670817132582) (lf 598041)) (node (lf 33538124849165) (lf 9150620975343705309214) (lf 33538124849165) (lf 33538124849165)) (node (lf 51132727140365) (lf 936826794463068174) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906676941) (lf 8191183109130111352846) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731789) (lf 783713205641134110) (lf 1153029269094957112) (lf 2214731789)) (node (lf 1466531) (lf 8486430111093989425198) (lf 1466531) (lf 1466531)) (node (lf 114912791199888) (lf 846767996055027750) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114800375) (lf 891809487940616212) (lf 17114800375) (lf 17114800375))) (node (node (lf 120409073868939) (lf 1035926879402246196) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015911276699) (lf 8412643141396086767674) (lf 105015911276699) (lf 105015911276699)) (node (lf 68725718605901) (lf 7010402336126691033100) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445881521099733975230) (lf 8191147086930162090010) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 55528894341157) (lf 1135032458745249797) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 9150621006130030886998) (lf 13624713411) (lf 13624713411)) (node (lf 9076843046387410583718) (lf 7969930265536739541004) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227943) (lf 7674701306558673305632) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2885787659) (lf 3408231) (lf 8560118009296671146032) (lf 2885787659)) (node (lf 91277957943850287122169870) (lf 12080021548) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1062962225558880396) (lf 124807320944660) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040911023) (lf 8191291195521168441358) (lf 16040911023) (lf 16040911023))) (node (node (lf 7674638256168252850316) (lf 95666437472300) (lf 1153029269363392572) (lf 7674638256168252850316)) (node (lf 103916265447589) (lf 9150611976940543574062) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564352197) (lf 140749300326448) (lf 14564352197) (lf 14564352197)) (node (lf 141303956300009) (lf 936852081955274772) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6375612447) (lf 102263641997370) (lf 6375612447) (lf 6375612447)) (node (lf 8389107757) (lf 9298185936127558189114) (lf 8389107757) (lf 8389107757)) (node (lf 122610245099727) (lf 140746883760140) (lf 122610245099727) (lf 122610245099727)) (node (lf 3514795) (lf 936833391063072794) (lf 3514795) (lf 3514795))) (node (node (lf 1324114368224616482) (lf 918821190502809630) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 56630687899719) (lf 139653278580836) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642281) (lf 855761998686879758) (lf 66528037642281) (lf 66528037642281)) (node (lf 3424565) (lf 1153030366995988512) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335429) (lf 3227973) (lf 8191147092427720228900) (lf 1335429)) (node (lf 11342766245) (lf 9371756724247253647390) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 9372063008604333998182) (lf 7047028805) (lf 7047028805)) (node (lf 109412288176133264657432618) (lf 7010483402019495477262) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758472331) (lf 3391859) (lf 8560172052492199690288) (lf 13758472331)) (node (lf 1450033) (lf 15435874348) (lf 1450033) (lf 1450033)) (node (lf 131406606508239) (lf 1022413883174158368) (lf 131406606508239) (lf 131406606508239)) (node (lf 811091) (lf 792721498568917012) (lf 811091) (lf 811091))) (node (node (lf 466969) (lf 136348368306220) (lf 1153043563148984382) (lf 466969)) (node (lf 3825639449) (lf 9371864822732938641460) (lf 3825639449) (lf 3825639449)) (node (lf 1108007568621101254) (lf 936852083230507068) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2056411) (lf 140751447654420) (lf 2056411) (lf 2056411))) (node (node (lf 105014032031887) (lf 1135020364855738446) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9150611993433217990732) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 7674593209172499939340) (lf 1892579) (lf 1892579)) (node (lf 3178773) (lf 8560036935707285307424) (lf 3178773) (lf 3178773)))) (node (node (node (lf 303109) (lf 3244369) (lf 1153029267752779812) (lf 303109)) (node (lf 3959808043) (lf 125354929586206) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 140752723214348) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 6936768483318561112078) (lf 1941613) (lf 1941613))) (node (node (lf 113811198697611) (lf 3473789) (lf 7231970454783723536440) (lf 113811198697611)) (node (lf 11879694480) (lf 98967723868206) (lf 11879694480) (lf 11879694480)) (node (lf 62127843434573) (lf 1022418281489170468) (lf 62127843434573) (lf 62127843434573)) (node (lf 8121131109) (lf 936838887815544852) (lf 8121131109) (lf 8121131109))) (node (node (lf 10671579275) (lf 837768495663366196) (lf 140751447752784) (lf 10671579275)) (node (lf 34638576050203) (lf 139650057355316) (lf 34638576050203) (lf 34638576050203)) (node (lf 104576584825608357357961290) (lf 140752723689542) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 14093884496544365527102) (lf 8191075029336124031002) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88521290481808) (lf 1089648) (lf 88521290481808) (lf 88521290481808)) (node (lf 4094107681) (lf 1035941171509903438) (lf 4094107681) (lf 4094107681)) (node (lf 1062975421309026468) (lf 7674674273965792755724) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3178785) (lf 7674674284960909033504) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1253511) (lf 3244381) (lf 1153035864956862502) (lf 1253511)) (node (lf 90673421238059478307651596) (lf 810743593928343596) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827939107644646129676) (lf 1044959917650018318) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 7674692289463813898254) (lf 7584211047) (lf 7584211047))) (node (node (lf 5436088337) (lf 927828393717252126) (lf 936849883737489464) (lf 5436088337)) (node (lf 1482805) (lf 963865985285799982) (lf 1482805) (lf 1482805)) (node (lf 6107619411) (lf 140752723427366) (lf 6107619411) (lf 6107619411)) (node (lf 17114783975) (lf 999895880608120852) (lf 17114783975) (lf 17114783975))) (node (node (lf 12684845197) (lf 1135006071070359604) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150619963546) (lf 963872582355566650) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 1152999579327774732) (lf 1826911) (lf 1826911)) (node (lf 141304291885304) (lf 7674674281662374150170) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 88255274414894044227608580) (lf 126452897808486) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1613893) (lf 126458467762266) (lf 1613893) (lf 1613893)) (node (lf 66527500755045) (lf 1153035863212032012) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391789) (lf 8560145022098342395936) (lf 3391789) (lf 3391789)))) (node (node (node (lf 10403029131) (lf 3342697) (lf 7674692308155511570480) (lf 10403029131)) (node (lf 105015240155303) (lf 1135009369000722476) (lf 105015240155303) (lf 105015240155303)) (node (lf 44535523139599) (lf 15234465812) (lf 44535523139599) (lf 44535523139599)) (node (lf 62129856913457) (lf 999877188910809102) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5570207763) (lf 98965106622508) (lf 8560226102284798001212) (lf 5570207763)) (node (lf 103366241173668) (lf 9298194936729743179822) (lf 103366241173668) (lf 103366241173668)) (node (lf 1720516) (lf 846777891659677752) (lf 1720516) (lf 1720516)) (node (lf 136905775325369) (lf 104459779162132) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 2080595983) (lf 1144016568860000314) (lf 2080595983) (lf 2080595983)) (node (lf 16980091067) (lf 113263388508236) (lf 16980091067) (lf 16980091067)) (node (lf 122610245034143) (lf 6493974566855176880140) (lf 122610245034143) (lf 122610245034143)) (node (lf 3211529) (lf 1153043560733065242) (lf 3211529) (lf 3211529))) (node (node (lf 11745419427) (lf 1035914782559272990) (lf 11745419427) (lf 11745419427)) (node (lf 12027736550504451858498) (lf 139653412798566) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136904835915945) (lf 999877188910219278) (lf 136904835915945) (lf 136904835915945)) (node (lf 3309881) (lf 8560226086891635212320) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1335431) (lf 3162439) (lf 828752497564123172) (lf 1335431)) (node (lf 11879653541) (lf 9150422816960100646942) (lf 11879653541) (lf 11879653541)) (node (lf 1663051) (lf 1022405085738827788) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 8191075022739054264334) (lf 1941707) (lf 1941707))) (node (node (lf 43433863667727) (lf 3375481) (lf 1153030368069730352) (lf 43433863667727)) (node (lf 3288719377) (lf 17046683692) (lf 3288719377) (lf 3288719377)) (node (lf 113813078204559) (lf 1022421579755667488) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056439) (lf 882793492458504212) (lf 2056439) (lf 2056439))) (node (node (lf 5972893717) (lf 837765197262700590) (lf 140750642446404) (lf 5972893717)) (node (lf 12416622761) (lf 9298086853637220974644) (lf 12416622761) (lf 12416622761)) (node (lf 66526426882073) (lf 124807186972732) (lf 66526426882073) (lf 66526426882073)) (node (lf 14020088513050675347516) (lf 127550328897556) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 855771900802187406) (lf 1026938369496236037) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12819226783) (lf 1144026463994773580) (lf 12819226783) (lf 12819226783)) (node (lf 57731139018789) (lf 7010555458514021908492) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293461) (lf 7010555469509138186272) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1613957) (lf 3178841) (lf 1153035864822644772) (lf 1613957)) (node (lf 12550791339) (lf 138549069316126) (lf 12550791339) (lf 12550791339)) (node (lf 8043708269824413548682) (lf 1022405085873045518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194605) (lf 7969786151448175050766) (lf 7584194605) (lf 7584194605))) (node (node (lf 7600842263877932630150) (lf 3383707) (lf 1153024871048380472) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 102266258800686) (lf 3959857203) (lf 3959857203)) (node (lf 62127843418129) (lf 936838889090973732) (lf 62127843418129) (lf 62127843418129)) (node (lf 7852564533) (lf 140748494503956) (lf 7852564533) (lf 7852564533))) (node (node (lf 14698111123) (lf 918833289090400308) (lf 1153049062452035672) (lf 14698111123)) (node (lf 94905178124558541550600218) (lf 9371981916323250487348) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 104576584825607806998102042) (lf 1044959923018727518) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304358953151) (lf 8560027925209495666714) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 11208532131) (lf 16912523388) (lf 11208532131) (lf 11208532131)) (node (lf 1441185969646010416) (lf 125358687682646) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 108203214782563847118798886) (lf 1153024868095590412) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3326241) (lf 1153022670414479392) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1384581) (lf 3318163) (lf 1153049059096592422) (lf 1384581)) (node (lf 26941189349415) (lf 95665028186156) (lf 26941189349415) (lf 26941189349415)) (node (lf 130306155323589) (lf 124805307432980) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 7674701296663068655630) (lf 8523735143) (lf 8523735143))) (node (node (lf 11879456911) (lf 10604290078) (lf 999900278654992440) (lf 11879456911)) (node (lf 33538661720085) (lf 125356003328046) (lf 33538661720085) (lf 33538661720085)) (node (lf 1794259) (lf 1022420481317765168) (lf 1794259) (lf 1794259)) (node (lf 2023655) (lf 855785088431357972) (lf 2023655) (lf 2023655))) (node (node (lf 103364831690892) (lf 927843786880041018) (lf 103364831690892) (lf 103364831690892)) (node (lf 4094124085) (lf 9298140900131284402234) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451407) (lf 747674506507747340) (lf 69825364451407) (lf 69825364451407)) (node (lf 17249059064) (lf 7674692296060883664922) (lf 17249059064) (lf 17249059064))) (node (node (lf 810740302977712260) (lf 138547525812336) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 11953940559313576148996) (lf 139652607492186) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454243913) (lf 1153043559793541132) (lf 62129454243913) (lf 62129454243913)) (node (lf 3522861) (lf 882793494069411872) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11476787339) (lf 3457387) (lf 1153024870511509552) (lf 11476787339)) (node (lf 131403519221903) (lf 1117004865827602476) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232104534031) (lf 17181728788) (lf 52232104534031) (lf 52232104534031)) (node (lf 13577312605488510992432) (lf 1153049057485979662) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 115460667555987) (lf 112159246352428) (lf 140750105575484) (lf 115460667555987)) (node (lf 12819308711) (lf 7896044232040197341236) (lf 12819308711) (lf 12819308711)) (node (lf 6376071255) (lf 936849884207251512) (lf 6376071255) (lf 6376071255)) (node (lf 136904835801273) (lf 1044942872669356052) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 52228882915343) (lf 1026932874287022156) (lf 52228882915343) (lf 52228882915343)) (node (lf 4228341807) (lf 119860458373196) (lf 4228341807) (lf 4228341807)) (node (lf 140202699579551) (lf 7305631306099873546252) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326217) (lf 6789140497428692369440) (lf 3326217) (lf 3326217))) (node (node (lf 8486285992611741450374) (lf 6862972508620426952734) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 127008023044291) (lf 138555109113976) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117020816129425576) (lf 6493947546356924235790) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440955) (lf 999887084515459104) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 155659) (lf 3375425) (lf 1153049058693939232) (lf 155659)) (node (lf 7046766631) (lf 9371729702649489375262) (lf 7046766631) (lf 7046766631)) (node (lf 1035945575865442438) (lf 9298194966416557129828) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 893003) (lf 693632414114856974) (lf 893003) (lf 893003))) (node (node (lf 1155085) (lf 3408241) (lf 855780692398161968) (lf 1155085)) (node (lf 131403384938639) (lf 1035941170838618156) (lf 131403384938639) (lf 131403384938639)) (node (lf 100949364644899552838074382) (lf 1022420479841370138) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 974965) (lf 855768595756695572) (lf 974965) (lf 974965))) (node (node (lf 152834129723410) (lf 1105964) (lf 8191246185913173721150) (lf 152834129723410)) (node (lf 1107989974287270054) (lf 9297996781644673400884) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 119311441748167) (lf 140752723574840) (lf 119311441748167) (lf 119311441748167)) (node (lf 1153058409375531192) (lf 999907975236206612) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 86441664369572614550798350) (lf 981897977524863054) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 8523341855) (lf 126457528238156) (lf 8523341855) (lf 8523341855)) (node (lf 1144036915530023070) (lf 1153009474932572172) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3293453) (lf 738678305993293856) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1335443) (lf 3457357) (lf 8560136017098110894116) (lf 1335443)) (node (lf 15637881001) (lf 9150503881753393463326) (lf 15637881001) (lf 15637881001)) (node (lf 6107521091) (lf 846753702403866636) (lf 6107521091) (lf 6107521091)) (node (lf 1958059) (lf 7674584203072756809742) (lf 1958059) (lf 1958059))) (node (node (lf 9961593105864873598986) (lf 3539321) (lf 1153040263674527792) (lf 9961593105864873598986)) (node (lf 7583703085) (lf 138546787516460) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1022435873407041568) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 999887084514967572) (lf 2056403) (lf 2056403))) (node (node (lf 14563942553) (lf 1035923580867362862) (lf 1153040265150922822) (lf 14563942553)) (node (lf 136901614280857) (lf 119858847760436) (lf 136901614280857) (lf 136901614280857)) (node (lf 14564384921) (lf 140754334220348) (lf 14564384921) (lf 14564384921)) (node (lf 1153060609606910140) (lf 6493974574551758274586) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 999903581552459918) (lf 14630821978) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4228358201) (lf 125358150811726) (lf 4228358201) (lf 4228358201)) (node (lf 130307766132901) (lf 792710506405560332) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277079) (lf 792721501521838112) (lf 3277079) (lf 3277079)))) (node (node (node (lf 335889) (lf 3359067) (lf 8560081975002093977638) (lf 335889)) (node (lf 33538393350181) (lf 9298185920734395400222) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458688525) (lf 846754801915494414) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389500973) (lf 7231952417295469838350) (lf 8389500973) (lf 8389500973))) (node (node (lf 2214731791) (lf 3539327) (lf 1153025970560024632) (lf 2214731791)) (node (lf 12148170915) (lf 9150503890549486485550) (lf 12148170915) (lf 12148170915)) (node (lf 114912858316945) (lf 140752723410980) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800679) (lf 846773490995822612) (lf 8523800679) (lf 8523800679))) (node (node (lf 102815008776331) (lf 12080701492) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648939) (lf 7896134307331279798330) (lf 103916399648939) (lf 103916399648939)) (node (lf 1126021967331803290) (lf 6051171644292049518604) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 140203773386943) (lf 7010555466210603302938) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013887651) (lf 125353251962980) (lf 12013887651) (lf 12013887651)) (node (lf 4765294659) (lf 139652339056726) (lf 4765294659) (lf 4765294659)) (node (lf 128108608413863) (lf 1153029266142167052) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 1153024869437767712) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1138699) (lf 3457381) (lf 7969822198936891752496) (lf 1138699)) (node (lf 34637770711055) (lf 918833285130780716) (lf 34637770711055) (lf 34637770711055)) (node (lf 936861435992506508) (lf 124806918242324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7449731119) (lf 1153029266276384782) (lf 7449731119) (lf 7449731119))) (node (node (lf 11879587985) (lf 1116979578067157022) (lf 1153049060304551992) (lf 11879587985)) (node (lf 103916265447603) (lf 139649654702126) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134419) (lf 936845487771353136) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164280) (lf 1044936275599491092) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 18144022454287) (lf 12483354682) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860077) (lf 138550948364346) (lf 68723570860077) (lf 68723570860077)) (node (lf 69825364418591) (lf 936825693675880460) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260675) (lf 1153025968546758682) (lf 3260675) (lf 3260675))) (node (node (lf 1368103) (lf 783713199668428830) (lf 1368103) (lf 1368103)) (node (lf 15369609413) (lf 15301738596) (lf 15369609413) (lf 15369609413)) (node (lf 62129454227497) (lf 792711602964168718) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 7969885240535582031904) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 9518817198302440800260) (lf 3522881) (lf 6936768495413189017636) (lf 9518817198302440800260)) (node (lf 3825606697) (lf 8412526032412612132894) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 9372063007504822370404) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 6493974567954688507918) (lf 909355) (lf 909355))) (node (node (lf 9887797121270128132100) (lf 3506545) (lf 7305793455477668479024) (lf 9887797121270128132100)) (node (lf 8781505959783715651726) (lf 1144031961552699436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 122609573945543) (lf 140754333941786) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 140747823333396) (lf 974947) (lf 974947))) (node (node (lf 1253401) (lf 126452897726508) (lf 999903577189875774) (lf 1253401)) (node (lf 135252682358950) (lf 8412634130898297126964) (lf 135252682358950) (lf 135252682358950)) (node (lf 999917878962176198) (lf 882808887701962812) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 1007675) (lf 114355383959572) (lf 1007675) (lf 1007675))) (node (node (lf 105014166282383) (lf 113258624057422) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216607263) (lf 139651667968076) (lf 69823216607263) (lf 69823216607263)) (node (lf 811075) (lf 8191093036038052151308) (lf 811075) (lf 811075)) (node (lf 3244303) (lf 6789149504627947126816) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1089541) (lf 3490127) (lf 8560145024297365651492) (lf 1089541)) (node (lf 3020251171) (lf 117658348077086) (lf 3020251171) (lf 3020251171)) (node (lf 14698520779) (lf 124803965747212) (lf 14698520779) (lf 14698520779)) (node (lf 2056363) (lf 7674593210272011567118) (lf 2056363) (lf 2056363))) (node (node (lf 113811198713999) (lf 3391869) (lf 8560289146082511536176) (lf 113811198713999)) (node (lf 97318457376912) (lf 7600869301964008489006) (lf 97318457376912) (lf 97318457376912)) (node (lf 8781650092566125265038) (lf 140752723378208) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1728691) (lf 828752495148040212) (lf 1728691) (lf 1728691))) (node (node (lf 50031738707987) (lf 1135002772669693998) (lf 1153049061244076102) (lf 50031738707987)) (node (lf 34638710399003) (lf 12080513076) (lf 34638710399003) (lf 34638710399003)) (node (lf 1794139) (lf 1022431477910601798) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529118) (lf 7231844337501482516506) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1297054836638023696) (lf 15301927012) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 4228325409) (lf 138552290541646) (lf 4228325409) (lf 4228325409)) (node (lf 1062977070778040484) (lf 7010591487311040937996) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195163) (lf 6936804522011184791584) (lf 3195163) (lf 3195163)))) (node (node (node (lf 598057) (lf 3490139) (lf 8560136018197622521894) (lf 598057)) (node (lf 90671650296583557193433100) (lf 1144001175227334686) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458639373) (lf 1022431474152505358) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484301) (lf 8560117990604973473806) (lf 16980484301) (lf 16980484301))) (node (node (lf 3288473613) (lf 810734803405406238) (lf 7674737348549831868472) (lf 3288473613)) (node (lf 1466515) (lf 9298086850338686091310) (lf 1466515) (lf 1466515)) (node (lf 14027440272) (lf 936839988602601510) (lf 14027440272) (lf 14027440272)) (node (lf 16712130791) (lf 936845484885409812) (lf 16712130791) (lf 16712130791))) (node (node (lf 8043618172539877081226) (lf 98964972896308) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911211163) (lf 927843785336537146) (lf 105015911211163) (lf 105015911211163)) (node (lf 191321265094732) (lf 7674485122781442850828) (lf 191321265094732) (lf 191321265094732)) (node (lf 9445881521099197104318) (lf 8560081968405024210970) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 88253503491431971867082756) (lf 1135032459349426276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13624729795) (lf 9298194958719975735382) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 936825694481678348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260711) (lf 7969849211738563002400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 5033271307) (lf 3424615) (lf 1153022671488221232) (lf 5033271307)) (node (lf 91277957943850287122137102) (lf 1135006070465789996) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1062963875027648652) (lf 124807857881108) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718415) (lf 8560226076996030562318) (lf 17114718415) (lf 17114718415))) (node (node (lf 1204243) (lf 95666571690028) (lf 8560181066288524214332) (lf 1204243)) (node (lf 846777897163571364) (lf 9298185929530488422446) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14497235140) (lf 140752723509296) (lf 14497235140) (lf 14497235140)) (node (lf 141303956299993) (lf 1044938474622779412) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 34636831121423) (lf 1116994971095728186) (lf 34636831121423) (lf 34636831121423)) (node (lf 68723570810925) (lf 9371972912422530613306) (lf 68723570810925) (lf 68723570810925)) (node (lf 140202699612375) (lf 6493947545257412608012) (lf 140202699612375) (lf 140202699612375)) (node (lf 3547567) (lf 8191291202118238208026) (lf 3547567) (lf 3547567))) (node (node (lf 1324114368627277863) (lf 927828389891768350) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 56630687948871) (lf 15435956326) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 882783596853755918) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473717) (lf 7969930276531855818784) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597573) (lf 3260741) (lf 8560081973902582349860) (lf 1597573)) (node (lf 11879653543) (lf 102265185058846) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1022395190134030348) (lf 5973352521) (lf 5973352521)) (node (lf 1958125) (lf 7231844330904412749838) (lf 1958125) (lf 1958125))) (node (node (lf 13758505101) (lf 3424627) (lf 1153029268558086192) (lf 13758505101)) (node (lf 3288719405) (lf 917548) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945487) (lf 1022418281220735008) (lf 122609573945487) (lf 122609573945487)) (node (lf 811059) (lf 828750296124751892) (lf 811059) (lf 811059))) (node (node (lf 729113) (lf 138547391594540) (lf 1153049060707205182) (lf 729113)) (node (lf 8120639541) (lf 113261777895476) (lf 8120639541) (lf 8120639541)) (node (lf 1108007568553951430) (lf 1022431477239513148) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056379) (lf 999917870841004052) (lf 2056379) (lf 2056379))) (node (node (lf 122606218076303) (lf 981902375571374166) (lf 122606218076303) (lf 122606218076303)) (node (lf 105015911243935) (lf 9371972922318135263308) (lf 105015911243935) (lf 105015911243935)) (node (lf 1859779) (lf 8560036924712169029644) (lf 1859779) (lf 1859779)) (node (lf 3195157) (lf 1153012774809681952) (lf 3195157) (lf 3195157)))) (node (node (node (lf 565253) (lf 3260753) (lf 8560181053094384680996) (lf 565253)) (node (lf 3959775267) (lf 126454441230366) (lf 3959775267) (lf 3959775267)) (node (lf 13893197963) (lf 140754333827084) (lf 13893197963) (lf 13893197963)) (node (lf 7584194661) (lf 7010555459613533536270) (lf 7584194661) (lf 7584194661))) (node (node (lf 113811198828687) (lf 3506557) (lf 7674692312553558081592) (lf 113811198828687)) (node (lf 97318457376912) (lf 8412526041208705155118) (lf 97318457376912) (lf 97318457376912)) (node (lf 62127843434569) (lf 846766896543399972) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121131061) (lf 90166127788052) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550660251) (lf 837768495797583924) (lf 1153043564356943952) (lf 12550660251)) (node (lf 32439015923739) (lf 8486529193584326639668) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 1022439175163199568) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457101795695841518534718) (lf 8560009910810986151962) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1335331) (lf 1106032) (lf 1335331) (lf 1335331)) (node (lf 4094042145) (lf 9298194954321929224270) (lf 4094042145) (lf 4094042145)) (node (lf 1892455) (lf 8560117989505461846028) (lf 1892455) (lf 1892455)) (node (lf 3211553) (lf 828750298540867616) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1384583) (lf 3277149) (lf 1153040263003439142) (lf 1384583)) (node (lf 90673421238057828838834188) (lf 918829986595848236) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082885) (lf 140752723230734) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523751535) (lf 8191201123528620867598) (lf 8523751535) (lf 8523751535))) (node (node (lf 5436219409) (lf 963857190736281630) (lf 8191291218610912624696) (lf 5436219409)) (node (lf 33538930286629) (lf 9298122879135705120814) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 140754334040102) (lf 6107586627) (lf 6107586627)) (node (lf 17114783959) (lf 1044931877552914452) (lf 17114783959) (lf 17114783959))) (node (node (lf 12684894349) (lf 1135006071204577332) (lf 12684894349) (lf 12684894349)) (node (lf 9224218816401005428890) (lf 9150548933142830039098) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 52232909938767) (lf 693631310173995020) (lf 52232909938767) (lf 52232909938767)) (node (lf 141304291885304) (lf 8560117997202043240474) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 99517145063587) (lf 1135033558861054054) (lf 99517145063587) (lf 99517145063587)) (node (lf 55530505150531) (lf 14630649946) (lf 55530505150531) (lf 55530505150531)) (node (lf 57731273498697) (lf 8560262104693537964044) (lf 57731273498697) (lf 57731273498697)) (node (lf 3440941) (lf 1153025968949411872) (lf 3440941) (lf 3440941)))) (node (node (node (lf 11476770955) (lf 3359083) (lf 846773493143404592) (lf 11476770955)) (node (lf 97318524477583) (lf 1144016568389681196) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232238784583) (lf 124809468690452) (lf 52232238784583) (lf 52232238784583)) (node (lf 62129722499121) (lf 140747018567694) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 221203) (lf 102258474057733) (lf 1153035866433257532) (lf 221203)) (node (lf 103366442524836) (lf 1135002771931398190) (lf 103366442524836) (lf 103366442524836)) (node (lf 1769668) (lf 1022420481854636088) (lf 1769668) (lf 1769668)) (node (lf 141303956185305) (lf 1044939574134423572) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 4228112411) (lf 13691297868) (lf 4228112411) (lf 4228112411)) (node (lf 16980091061) (lf 9150512914241415659596) (lf 16980091061) (lf 16980091061)) (node (lf 140202699612319) (lf 6789122472035066576908) (lf 140202699612319) (lf 140202699612319)) (node (lf 3227913) (lf 1153049058291286042) (lf 3227913) (lf 3227913))) (node (node (lf 127005338427555) (lf 86868935147550) (lf 127005338427555) (lf 127005338427555)) (node (lf 12027736550504854511682) (lf 16643981424) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 136904835899561) (lf 1044913185855012878) (lf 136904835899561) (lf 136904835899561)) (node (lf 3326265) (lf 1153035864554209312) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 1597575) (lf 3211591) (lf 8560118002699601379364) (lf 1597575)) (node (lf 12416524453) (lf 9297996769550045495326) (lf 12416524453) (lf 12416524453)) (node (lf 5302231115) (lf 1022407284762116108) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 8560009904213916385294) (lf 1941675) (lf 1941675))) (node (node (lf 9961448981879765196810) (lf 3408249) (lf 936845485690978352) (lf 9961448981879765196810)) (node (lf 7583703087) (lf 125351842578476) (lf 7583703087) (lf 7583703087)) (node (lf 122609439694991) (lf 1130507970812559392) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023651) (lf 891800691847462932) (lf 2023651) (lf 2023651))) (node (node (lf 3825475609) (lf 927837189676056622) (lf 1153043563551637572) (lf 3825475609)) (node (lf 16711622837) (lf 117659824472116) (lf 16711622837) (lf 16711622837)) (node (lf 1549287205854838808) (lf 999902478013808700) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 14020088513050138345532) (lf 17180622868) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 999887088878043278) (lf 1026938371710943318) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 17114325167) (lf 117661569302606) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076773038304280644) (lf 7231916387398939181068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326229) (lf 7231916398394055458848) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1171591) (lf 3211609) (lf 1044925280483508260) (lf 1171591)) (node (lf 11745452171) (lf 139648580960286) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 1022407284896333838) (lf 1679437) (lf 1679437)) (node (lf 8389501029) (lf 8191147080333092323342) (lf 8389501029) (lf 8389501029))) (node (node (lf 7600842271574581174406) (lf 3408255) (lf 7305766438277950718008) (lf 7600842271574581174406)) (node (lf 3959840803) (lf 837765195719196718) (lf 3959840803) (lf 3959840803)) (node (lf 12396576851988690042896) (lf 1022431475628900388) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023543) (lf 91265639432212) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 963869285229969460) (lf 140753058463836) (lf 12550627467)) (node (lf 94905178115550791936065562) (lf 1144013269855240244) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122610245066907) (lf 140754334498910) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358887647) (lf 1153011674895384602) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 11476967587) (lf 16912539772) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969646010400) (lf 126458199326806) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 108203214782563297027211302) (lf 7674701295563557027852) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178789) (lf 7010609512704666730528) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253521) (lf 3514795) (lf 6936804530807277813808) (lf 1253521)) (node (lf 26941189349391) (lf 1116988373152940076) (lf 26941189349391) (lf 26941189349391)) (node (lf 114912724033677) (lf 137999446966292) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 855762000700489742) (lf 7449927759) (lf 7449927759))) (node (node (lf 14026940559) (lf 10604306462) (lf 1044936275599786040) (lf 14026940559)) (node (lf 64324987297813) (lf 126455514972206) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 855780692867924016) (lf 1728707) (lf 1728707)) (node (lf 2023639) (lf 882806686598234132) (lf 2023639) (lf 2023639))) (node (node (lf 12617728140) (lf 963872583899070522) (lf 12617728140) (lf 12617728140)) (node (lf 4094124077) (lf 125356808634426) (lf 4094124077) (lf 4094124077)) (node (lf 52232909873183) (lf 792710503452540940) (lf 52232909873183) (lf 52232909873183)) (node (lf 17249042680) (lf 1153024869035114522) (lf 17249042680) (lf 17249042680))) (node (node (lf 1026913085091496068) (lf 139646903238768) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 11953940561512800755716) (lf 8486529214475047567450) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454243881) (lf 1153049057351761932) (lf 62129454243881) (lf 62129454243881)) (node (lf 3359023) (lf 8191237162221244547104) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13624270987) (lf 3506539) (lf 7231979457584931782704) (lf 13624270987)) (node (lf 105015105904807) (lf 1135019264605519916) (lf 105015105904807) (lf 105015105904807)) (node (lf 52232104501263) (lf 17181925396) (lf 52232104501263) (lf 52232104501263)) (node (lf 111225344864161882050265136) (lf 720660604922314772) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1243006692703223812) (lf 117656670355500) (lf 1153043563014766652) (lf 1243006692703223812)) (node (lf 16577454265) (lf 102266661453876) (lf 16577454265) (lf 16577454265)) (node (lf 5973401671) (lf 1022431476971077688) (lf 5973401671) (lf 5973401671)) (node (lf 1153058410315186392) (lf 140750642249748) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 4228112399) (lf 112159112429644) (lf 4228112399) (lf 4228112399)) (node (lf 4228341791) (lf 8412697194487219961932) (lf 4228341791) (lf 4228341791)) (node (lf 140202699514015) (lf 7674566187574735667212) (lf 140202699514015) (lf 140202699514015)) (node (lf 3178765) (lf 6936714450018637217824) (lf 3178765) (lf 3178765))) (node (node (lf 1384489) (lf 7527055295275178770462) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 139654620758136) (lf 127008023109831) (lf 127008023109831)) (node (lf 136355080093864) (lf 7010456380421731205134) (lf 136355080093864) (lf 136355080093864)) (node (lf 3473723) (lf 1044923081460252704) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 286731) (lf 3408193) (lf 6789149506826970382372) (lf 286731)) (node (lf 3288670245) (lf 6862999530218191224862) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 9371981942711529554020) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 8191048001141289992206) (lf 892971) (lf 892971))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 8191210149419573297200) (lf 9887652990688889487364)) (node (lf 7010555477762724118670) (lf 14362001452) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 1022425977399590938) (lf 114912858300615) (lf 114912858300615)) (node (lf 958563) (lf 891797393312530452) (lf 958563) (lf 958563))) (node (node (lf 1252047977422454802) (lf 125351036813317) (lf 8191291221909447508030) (lf 1252047977422454802)) (node (lf 135252682408114) (lf 9371783757939645825076) (lf 135252682408114) (lf 135252682408114)) (node (lf 122610110881991) (lf 140754334187576) (lf 122610110881991) (lf 122610110881991)) (node (lf 1024123) (lf 1044943972181000212) (lf 1024123) (lf 1024123))) (node (node (lf 88521357615247) (lf 13825515598) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576082975) (lf 13691125836) (lf 34638576082975) (lf 34638576082975)) (node (lf 1144036915261587614) (lf 6493992581253686394892) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3326221) (lf 8560027928508030550048) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3408207) (lf 1153024869706203172) (lf 1597587)) (node (lf 8560118009301034123428) (lf 9298077834343338311710) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 6107521035) (lf 1022421578413490188) (lf 6107521035) (lf 6107521035)) (node (lf 1859787) (lf 738668410388643854) (lf 1859787) (lf 1859787))) (node (node (lf 96216999387275) (lf 3187075) (lf 999895880608481328) (lf 96216999387275)) (node (lf 7583703081) (lf 139646433361964) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 124805307924512) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2056371) (lf 1044923081459761172) (lf 2056371) (lf 2056371))) (node (node (lf 14564139161) (lf 95666438012974) (lf 999907975236386886) (lf 14564139161)) (node (lf 1116994424494424216) (lf 9298140896832749518900) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 936853182742134846) (lf 136903762043033) (lf 136903762043033)) (node (lf 140754468946108) (lf 6789122479731647971354) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1318945) (lf 14630838362) (lf 1318945) (lf 1318945)) (node (lf 4228358193) (lf 126457662455886) (lf 4228358193) (lf 4228358193)) (node (lf 128108474179749) (lf 8191147079233580695564) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 8191147090228696973344) (lf 3293463) (lf 3293463)))) (node (node (node (lf 598033) (lf 3391835) (lf 1153018272770555942) (lf 598033)) (node (lf 26941055082509) (lf 9371972897029367824414) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132727140421) (lf 1022420479036063758) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 7674674275065304383502) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288473615) (lf 98965106622469) (lf 7674728341350577111096) (lf 3288473615)) (node (lf 12148170899) (lf 9371864819434403758126) (lf 12148170899) (lf 12148170899)) (node (lf 14027440332) (lf 140754334023716) (lf 14027440332) (lf 14027440332)) (node (lf 8523800663) (lf 855780690384781332) (lf 8523800663) (lf 8523800663))) (node (node (lf 120409073901723) (lf 1026919680013271092) (lf 120409073901723) (lf 120409073901723)) (node (lf 103916399648923) (lf 8043708259921224646714) (lf 103916399648923) (lf 103916399648923)) (node (lf 1126020317460381850) (lf 6493893502061884063756) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 9445881521099734106334) (lf 7674638252865355120666) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 8338730055520019054755) (lf 125353386180708) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 9298185951520720978006) (lf 5033730115) (lf 5033730115)) (node (lf 9076870068535266394310) (lf 8560181039900245147660) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3162407) (lf 7231979448788838760480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006739467) (lf 3539301) (lf 828759094633889840) (lf 1006739467)) (node (lf 91276186993368266130636814) (lf 927840484519739436) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 103360737280020) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 8191246159524894654478) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027071633) (lf 1134993976442454046) (lf 7674701321951836094524) (lf 14027071633)) (node (lf 101716973740197) (lf 8486529190285791756334) (lf 101716973740197) (lf 101716973740197)) (node (lf 14698569923) (lf 1022439173015715888) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466033208) (lf 140749836845076) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 2214846479) (lf 1026922978548154426) (lf 2214846479) (lf 2214846479)) (node (lf 4094074925) (lf 139650460008506) (lf 4094074925) (lf 4094074925)) (node (lf 69825364353055) (lf 972854491231715340) (lf 69825364353055) (lf 69825364353055)) (node (lf 3293443) (lf 7674728324857902694426) (lf 3293443) (lf 3293443))) (node (node (lf 1324083581899038754) (lf 810734797835304990) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1026932878448541828) (lf 136354743648356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 828740400520003598) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375413) (lf 8191246169420499304480) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138821) (lf 3547567) (lf 7231916400593078714404) (lf 1138821)) (node (lf 7046832169) (lf 810734801861902366) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 1144040757645934694) (lf 5436416069) (lf 5436416069)) (node (lf 811051) (lf 6789122473134578204686) (lf 811051) (lf 811051))) (node (node (lf 9887797121270329483268) (lf 3539313) (lf 7674728336952530599984) (lf 9887797121270329483268)) (node (lf 8781505959783715618958) (lf 14630469676) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967751) (lf 1022407286104293408) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 738678302235164692) (lf 974931) (lf 974931))) (node (node (lf 204821) (lf 8926396460) (lf 140750239793214) (lf 204821)) (node (lf 1515577) (lf 918833287546896436) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101266) (lf 891816086956720188) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 2072827) (lf 999913472794427412) (lf 2072827) (lf 2072827))) (node (node (lf 122606352326799) (lf 113258758275150) (lf 122606352326799) (lf 122606352326799)) (node (lf 12819325103) (lf 8486529206778466173004) (lf 12819325103) (lf 12819325103)) (node (lf 811043) (lf 8560027917512914272268) (lf 811043) (lf 811043)) (node (lf 3260687) (lf 7010510433512864399392) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106501) (lf 3178833) (lf 7674728330355460833316) (lf 106501)) (node (lf 3959791659) (lf 8486466131094915432478) (lf 3959791659) (lf 3959791659)) (node (lf 13758980235) (lf 1022439170599796748) (lf 13758980235) (lf 13758980235)) (node (lf 1663147) (lf 1153012773601722382) (lf 1663147) (lf 1663147))) (node (node (lf 96217938911371) (lf 3416479) (lf 1153043562209460272) (lf 96217938911371)) (node (lf 11879694504) (lf 7896017207143898185774) (lf 11879694504) (lf 11879694504)) (node (lf 8781650092016033906830) (lf 140754333990944) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1126035161941164210) (lf 846766893925957652) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10404368998033136959498) (lf 1144009971790233646) (lf 1153040265822011472) (lf 10404368998033136959498)) (node (lf 33539064487963) (lf 136351522422836) (lf 33539064487963) (lf 33539064487963)) (node (lf 52233044189211) (lf 1022439174492110918) (lf 52233044189211) (lf 52233044189211)) (node (lf 14093884496544902529086) (lf 7674566195271317061658) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805829785) (lf 15436128358) (lf 10805829785) (lf 10805829785)) (node (lf 4228259873) (lf 139651802185806) (lf 4228259873) (lf 4228259873)) (node (lf 8707908163813707907236) (lf 7231952416195958210572) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244315) (lf 7010591498306157215776) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205152083657228292) (lf 3539291) (lf 1153024869840420902) (lf 9740205152083657228292)) (node (lf 90673421238059478307651620) (lf 9298275992726942973982) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 100344827939109294114947140) (lf 124804099964942) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 138554371768524) (lf 1153022669206519822) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 5435957261) (lf 837756401169678366) (lf 891813887463702584) (lf 5435957261)) (node (lf 12550824099) (lf 117659421818926) (lf 12550824099) (lf 12550824099)) (node (lf 14027423888) (lf 1022431475763118118) (lf 14027423888) (lf 14027423888)) (node (lf 16712130775) (lf 972874282441244692) (lf 16712130775) (lf 16712130775))) (node (node (lf 10805797005) (lf 98965107114036) (lf 10805797005) (lf 10805797005)) (node (lf 9224227824150620029098) (lf 9298086856935755857978) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 191323345494106) (lf 8190993956846249820172) (lf 191323345494106) (lf 191323345494106)) (node (lf 9408965512754617893054) (lf 1153018271965249562) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 88255274378863047984037892) (lf 1135032459483644004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161600707) (lf 1144031961552912470) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 8191291194421656813580) (lf 1908841) (lf 1908841)) (node (lf 3309863) (lf 855771896305139744) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1812062219) (lf 3457383) (lf 7010609521500759752752) (lf 1812062219)) (node (lf 105015240155307) (lf 12482723884) (lf 105015240155307) (lf 105015240155307)) (node (lf 1695823) (lf 114355853721620) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 1153035863346249742) (lf 17114718383) (lf 17114718383))) (node (node (lf 172051) (lf 98959536521221) (lf 1153030368875036732) (lf 172051)) (node (lf 103366442524850) (lf 1035923579323858990) (lf 103366442524850) (lf 103366442524850)) (node (lf 1769682) (lf 140749300523056) (lf 1769682) (lf 1769682)) (node (lf 141303956299961) (lf 140750105313300) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 52229017165839) (lf 1135009369605242938) (lf 52229017165839) (lf 52229017165839)) (node (lf 12685107381) (lf 1144016568390123578) (lf 12685107381) (lf 12685107381)) (node (lf 122610245099679) (lf 7674539165976971395084) (lf 122610245099679) (lf 122610245099679)) (node (lf 3383707) (lf 1153035864151556122) (lf 3383707) (lf 3383707))) (node (node (lf 11745435815) (lf 963857187447603230) (lf 11745435815) (lf 11745435815)) (node (lf 12027664488512367419458) (lf 136354877866086) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136904835916005) (lf 936826793187508238) (lf 136904835916005) (lf 136904835916005)) (node (lf 3522869) (lf 936836689597956128) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3293509) (lf 1153018272636338212) (lf 1138823)) (node (lf 12416524455) (lf 8412553054010376405022) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 124803965157388) (lf 7047094345) (lf 7047094345)) (node (lf 1941731) (lf 7674566188674247294990) (lf 1941731) (lf 1941731))) (node (node (lf 918813498284261508) (lf 3539315) (lf 7674737344151785357360) (lf 918813498284261508)) (node (lf 62125695688749) (lf 16643981356) (lf 62125695688749) (lf 62125695688749)) (node (lf 131405666967695) (lf 846764697520144416) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 846764694902669332) (lf 679987) (lf 679987))) (node (node (lf 2214797333) (lf 138547525812268) (lf 1153030369411907652) (lf 2214797333)) (node (lf 8120639529) (lf 8486430114392524308532) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 972880880249536572) (lf 1777753) (lf 1777753)) (node (lf 2072701) (lf 1044953867785797652) (lf 2072701) (lf 2072701))) (node (node (lf 122608365592731) (lf 14362386518) (lf 122608365592731) (lf 122608365592731)) (node (lf 140200551866543) (lf 1035940071998275660) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859747) (lf 6789194529629104635916) (lf 1859747) (lf 1859747)) (node (lf 3227925) (lf 6789194540624220913696) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1155205) (lf 3342673) (lf 1153030367264423972) (lf 1155205)) (node (lf 3959775243) (lf 10604118046) (lf 3959775243) (lf 3959775243)) (node (lf 14698504387) (lf 124804099375118) (lf 14698504387) (lf 14698504387)) (node (lf 8389533805) (lf 7231916388498450808846) (lf 8389533805) (lf 8389533805))) (node (node (lf 6420178585566483398790) (lf 3539325) (lf 8191201146618365050936) (lf 6420178585566483398790)) (node (lf 11879645328) (lf 8486313017503677579310) (lf 11879645328) (lf 11879645328)) (node (lf 62127843434513) (lf 1022420480512458788) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566565) (lf 999889283538255892) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698143899) (lf 918833285130780677) (lf 1153049061915164752) (lf 14698143899)) (node (lf 94905178124558541550665770) (lf 1026919678603984948) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 104576584825608357357895706) (lf 1044959922079203408) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304358953199) (lf 1153009475872096282) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 2617548835) (lf 16644087928) (lf 2617548835) (lf 2617548835)) (node (lf 3825606689) (lf 9371981930616901648462) (lf 3825606689) (lf 3825606689)) (node (lf 57731273252903) (lf 1153022669072302092) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244321) (lf 8191183119025716002848) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3342685) (lf 999890383050342438) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 963865983540641836) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 140754333843470) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584211023) (lf 1153024868229808142) (lf 7584211023) (lf 7584211023))) (node (node (lf 9731956877) (lf 981871589245796382) (lf 8560226100085774745656) (lf 9731956877)) (node (lf 33538930286613) (lf 119858445107246) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 1022418282294476848) (lf 6107586579) (lf 6107586579)) (node (lf 2089207) (lf 140749299908628) (lf 2089207) (lf 2089207))) (node (node (lf 10738679948) (lf 1144013270325116980) (lf 10738679948) (lf 10738679948)) (node (lf 9224227823600260169882) (lf 9298122885732774887482) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364451415) (lf 720652908340871180) (lf 69825364451415) (lf 69825364451415)) (node (lf 141304291885304) (lf 1153022670011826202) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 125906229436579) (lf 1135033558995271782) (lf 125906229436579) (lf 125906229436579)) (node (lf 55530505183301) (lf 136354072559706) (lf 55530505183301) (lf 55530505183301)) (node (lf 57731273498665) (lf 1153040261258608652) (lf 57731273498665) (lf 57731273498665)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13624254603) (lf 3391851) (lf 8191201142220318539824) (lf 13624254603)) (node (lf 105015240155279) (lf 13690830892) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 127558583386132) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 8560289127390813863950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 102263507337260) (lf 8560262131081817030716) (lf 12013756563)) (node (lf 12819308723) (lf 1144009971320356910) (lf 12819308723) (lf 12819308723)) (node (lf 1761367) (lf 1022421581366280248) (lf 1761367) (lf 1761367)) (node (lf 141303956185273) (lf 140750239547412) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6375596059) (lf 13691314252) (lf 6375596059) (lf 6375596059)) (node (lf 138551150198964) (lf 9298086866831360507980) (lf 138551150198964) (lf 138551150198964)) (node (lf 140202699579599) (lf 7010483400919983849484) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260681) (lf 6125057710773940551712) (lf 3260681) (lf 3260681))) (node (node (lf 15503515811) (lf 1134993975837818910) (lf 15503515811) (lf 15503515811)) (node (lf 118211393151171) (lf 16912449648) (lf 118211393151171) (lf 118211393151171)) (node (lf 136355080093924) (lf 140747017977870) (lf 136355080093924) (lf 136355080093924)) (node (lf 3359035) (lf 8560262115688654241824) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3260743) (lf 1153022670682914852) (lf 1204363)) (node (lf 15637749925) (lf 9371783745845017919518) (lf 15637749925) (lf 15637749925)) (node (lf 5167996995) (lf 1022408384273760268) (lf 5167996995) (lf 5167996995)) (node (lf 1958115) (lf 1153009475066789902) (lf 1958115) (lf 1958115))) (node (node (lf 9961593097067841052682) (lf 3424633) (lf 8191291214212866113584) (lf 9961593097067841052682)) (node (lf 3288703017) (lf 126451354222636) (lf 3288703017) (lf 3288703017)) (node (lf 131406606491847) (lf 1022425977802244128) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023635) (lf 936836688792256532) (lf 2023635) (lf 2023635))) (node (node (lf 5972959257) (lf 11678031918) (lf 7969930297422576746566) (lf 5972959257)) (node (lf 16711622825) (lf 8412679166894570913844) (lf 16711622825) (lf 16711622825)) (node (lf 12691900403601495359512) (lf 1044938474623098940) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 114852565098911132447113276) (lf 1044957166320730132) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 999903581619609754) (lf 117656670568534) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325151) (lf 963883577471844430) (lf 17114325151) (lf 17114325151)) (node (lf 107598678076773038304280612) (lf 7305703363693911605260) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162391) (lf 7305703374689027883040) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1368199) (lf 3227993) (lf 1153049058962374692) (lf 1368199)) (node (lf 12550758563) (lf 8486529181489698734110) (lf 12550758563) (lf 12550758563)) (node (lf 44535388921925) (lf 1022408384407977998) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315693645) (lf 8560081961807954444302) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600842271574514024582) (lf 3441023) (lf 7674701319752812838968) (lf 7600842271574514024582)) (node (lf 3959840787) (lf 9371783754641110941742) (lf 3959840787) (lf 3959840787)) (node (lf 101553901283135817486237712) (lf 124805576359972) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523817079) (lf 1044926379994693652) (lf 8523817079) (lf 8523817079))) (node (node (lf 14698111115) (lf 963869285364187188) (lf 1153049062854688862) (lf 14698111115)) (node (lf 94905178124557991190806554) (lf 9372080995515052818484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 122610245001371) (lf 140753059471464) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358887615) (lf 8560036932408750424090) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013838499) (lf 17046683653) (lf 12013838499) (lf 12013838499)) (node (lf 1441185969645944864) (lf 14362214486) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 131407277777095) (lf 855760901188861964) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195173) (lf 7674692299359418548256) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384593) (lf 3375461) (lf 7010591507102250238000) (lf 1384593)) (node (lf 26941189316623) (lf 1135002771930857516) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306155323533) (lf 124805575901204) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 8191210130727875624974) (lf 7449927727) (lf 7449927727))) (node (node (lf 10805715085) (lf 1035914784774340638) (lf 140749837140024) (lf 10805715085)) (node (lf 93091568025198314593337380) (lf 11677859886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 1022425978875985968) (lf 1728659) (lf 1728659)) (node (lf 2039929) (lf 936849882931986452) (lf 2039929) (lf 2039929))) (node (node (lf 12617777292) (lf 981886982408585274) (lf 12617777292) (lf 12617777292)) (node (lf 8389107771) (lf 126456320278586) (lf 8389107771) (lf 8389107771)) (node (lf 69825364451359) (lf 828739301008375820) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162371) (lf 7674701303260138422298) (lf 3162371) (lf 3162371))) (node (node (lf 8412526037914533249156) (lf 139647037456496) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758931139) (lf 9298185953719744233562) (lf 13758931139) (lf 13758931139)) (node (lf 66527500755017) (lf 693632409685622798) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408175) (lf 8560172043696106668064) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11476885643) (lf 3539307) (lf 7305766433879904206896) (lf 11476885643)) (node (lf 96218744414351) (lf 1144026463994478636) (lf 96218744414351) (lf 96218744414351)) (node (lf 100949364644900102929465414) (lf 1022405086678351898) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488510795824) (lf 747682203089190932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182836929063844724740) (lf 119855827861548) (lf 1153049060572987452) (lf 10182836929063844724740)) (node (lf 12819259559) (lf 8412553066105004310580) (lf 12819259559) (lf 12819259559)) (node (lf 6376054855) (lf 1130517868027969592) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410315186360) (lf 936857579513495572) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 6375596047) (lf 112159246647372) (lf 6375596047) (lf 6375596047)) (node (lf 8523341883) (lf 8486484170782192386124) (lf 8523341883) (lf 8523341883)) (node (lf 1144036915530088654) (lf 7969714092754625363980) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3195149) (lf 7010501426313609642016) (lf 3195149) (lf 3195149))) (node (node (lf 2751782949) (lf 95668115193886) (lf 2751782949) (lf 2751782949)) (node (lf 963883583311200390) (lf 139654889193596) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080077480) (lf 7231817309306648477710) (lf 136355080077480) (lf 136355080077480)) (node (lf 3506491) (lf 140748226527264) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548875) (lf 3473729) (lf 8560036937906308562980) (lf 548875)) (node (lf 3825541157) (lf 7527082316872943042590) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1144039658134306916) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 8559982882616152113166) (lf 909411) (lf 909411))) (node (node (lf 9887797105876965343236) (lf 3457393) (lf 8560145030894435418160) (lf 9887797105876965343236)) (node (lf 8781505959783715651750) (lf 1035945568885194796) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945547) (lf 1044959918455324698) (lf 122609573945547) (lf 122609573945547)) (node (lf 958547) (lf 936833390257324052) (lf 958547) (lf 958547))) (node (node (lf 152837887819794) (lf 125353251864620) (lf 8560226103384309628990) (lf 152837887819794)) (node (lf 135252279705766) (lf 7600977391653600460852) (lf 135252279705766) (lf 135252279705766)) (node (lf 135804653084887) (lf 855787289937690684) (lf 135804653084887) (lf 135804653084887)) (node (lf 1040507) (lf 140750776483860) (lf 1040507) (lf 1040507))) (node (node (lf 105014166282395) (lf 13825531982) (lf 105014166282395) (lf 105014166282395)) (node (lf 69823216705583) (lf 136353133035596) (lf 69823216705583) (lf 69823216705583)) (node (lf 827491) (lf 6789140486433576091660) (lf 827491) (lf 827491)) (node (lf 3162383) (lf 1153011675298037792) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597603) (lf 3440975) (lf 7674701308757696561188) (lf 1597603)) (node (lf 1400875) (lf 113260301500446) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 1022425976460066828) (lf 13893214411) (lf 13893214411)) (node (lf 1859755) (lf 8560027918612425900046) (lf 1859755) (lf 1859755))) (node (node (lf 96217938927759) (lf 3219847) (lf 1044931877553274928) (lf 96217938927759)) (node (lf 7583703057) (lf 1144052852273938476) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 1022439171941974048) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859795) (lf 140748226035732) (lf 1859795) (lf 1859795))) (node (node (lf 1269787) (lf 95666572230702) (lf 140750776664134) (lf 1269787)) (node (lf 1531963) (lf 125356405981236) (lf 1531963) (lf 1531963)) (node (lf 16711884953) (lf 1022431477373730878) (lf 16711884953) (lf 16711884953)) (node (lf 139105000063164) (lf 6936696432321592819738) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 2214846489) (lf 119855693824090) (lf 2214846489) (lf 2214846489)) (node (lf 4228358177) (lf 13825343566) (lf 4228358177) (lf 4228358177)) (node (lf 130307497435301) (lf 8560081960708442816524) (lf 130307497435301) (lf 130307497435301)) (node (lf 3326231) (lf 8560081971703559094304) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335897) (lf 3440987) (lf 8560118003799113007142) (lf 335897)) (node (lf 33538393350157) (lf 1035914783230836766) (lf 33538393350157) (lf 33538393350157)) (node (lf 44535388872717) (lf 1022425976594284558) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 828740402936217614) (lf 16980484325) (lf 16980484325))) (node (node (lf 5435957263) (lf 86870478651422) (lf 8560172056890246201400) (lf 5435957263)) (node (lf 1532083) (lf 113261375242286) (lf 1532083) (lf 1532083)) (node (lf 114912791199888) (lf 1022413883576811558) (lf 114912791199888) (lf 114912791199888)) (node (lf 7986798679) (lf 882802288551657492) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 1035926879268028468) (lf 120409073868947) (lf 120409073868947)) (node (lf 103916399583387) (lf 113262180548666) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956382669815962) (lf 6789041407241773760524) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445881521099734106302) (lf 792718202986954778) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1351717) (lf 1117018060839911524) (lf 1351717) (lf 1351717)) (node (lf 13356277955) (lf 1035945569556414550) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394278) (lf 1153030365653811212) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211559) (lf 7305766425083811184672) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1812045835) (lf 3359079) (lf 8191183127821809025072) (lf 1812045835)) (node (lf 91277957943850287122169894) (lf 963869282075574316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062963875027697804) (lf 124807186710548) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911055) (lf 1153030365788028942) (lf 16040911055) (lf 16040911055))) (node (node (lf 14027202705) (lf 1134993976576671774) (lf 1153025970828460092) (lf 14027202705)) (node (lf 103915996995749) (lf 1026916380069101614) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569875) (lf 1044959919931719728) (lf 14698569875) (lf 14698569875)) (node (lf 13872496542763149099064) (lf 855787287454646292) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 4228128799) (lf 102263507779642) (lf 4228128799) (lf 4228128799)) (node (lf 8389107765) (lf 1026922977138868282) (lf 8389107765) (lf 8389107765)) (node (lf 12913288357382577569822) (lf 1044912086343385100) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3416479) (lf 8191246166121964421146) (lf 3416479) (lf 3416479))) (node (node (lf 10847144907794660253730) (lf 837756396002181150) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1630279) (lf 138553766936676) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 846754799297921038) (lf 66528037642313) (lf 66528037642313)) (node (lf 3391797) (lf 8560181050895361425440) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204357) (lf 3195205) (lf 7674638258362913259556) (lf 1204357)) (node (lf 7046897705) (lf 9150395795362336374814) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 9298276032309361573990) (lf 5973286981) (lf 5973286981)) (node (lf 614443) (lf 6936696425724523053070) (lf 614443) (lf 614443))) (node (node (lf 9731940491) (lf 3359091) (lf 882802290162434096) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 15301640236) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 114912858267791) (lf 1022408385615937568) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 747685501624123412) (lf 974899) (lf 974899))) (node (node (lf 270361) (lf 9060614188) (lf 8560289153779092930622) (lf 270361)) (node (lf 3825639465) (lf 9298077846437966217268) (lf 3825639465) (lf 3825639465)) (node (lf 1108004270019068102) (lf 1022425979681292348) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2089211) (lf 1044949469739221012) (lf 2089211) (lf 2089211))) (node (node (lf 122608365609119) (lf 1135020364721520718) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325087) (lf 1026932872743518284) (lf 12819325087) (lf 12819325087)) (node (lf 1876195) (lf 6494001588452941152268) (lf 1876195) (lf 1876195)) (node (lf 3326223) (lf 7674593220167616217120) (lf 3326223) (lf 3326223)))) (node (node (node (lf 172037) (lf 3211601) (lf 8560172045895129923620) (lf 172037)) (node (lf 3020251147) (lf 119857371365406) (lf 3020251147) (lf 3020251147)) (node (lf 13893198019) (lf 1044959917515800588) (lf 13893198019) (lf 13893198019)) (node (lf 9224444023323630321834) (lf 6789194530728616263694) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113810124955787) (lf 3441021) (lf 1153049059767681072) (lf 113810124955787)) (node (lf 97318457376912) (lf 8043591159733843034158) (lf 97318457376912) (lf 97318457376912)) (node (lf 1712209) (lf 1022408385884373028) (lf 1712209) (lf 1712209)) (node (lf 8389599349) (lf 882795691481792532) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671579283) (lf 1144009971924451374) (lf 999913472794525776) (lf 10671579283)) (node (lf 34638576115755) (lf 138550545711156) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909840411) (lf 1044959921408114758) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 720660608948895770) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805829777) (lf 15436144742) (lf 10805829777) (lf 10805829777)) (node (lf 4094107697) (lf 9298185947122674466894) (lf 4094107697) (lf 4094107697)) (node (lf 1044961022799544484) (lf 7305739392490930634764) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3408159) (lf 7231952427191074488352) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1187975) (lf 3195229) (lf 8560226090190170095654) (lf 1187975)) (node (lf 90673421184014633310388236) (lf 9372062969021915398174) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 1022439170734014478) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 7010609502809062080526) (lf 1957999) (lf 1957999))) (node (node (lf 3288604689) (lf 918821194462494750) (lf 8560181064089500958776) (lf 3288604689)) (node (lf 12550824083) (lf 8486466139891008454702) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1044959919260631078) (lf 1728595) (lf 1728595)) (node (lf 2040055) (lf 96763197653012) (lf 2040055) (lf 2040055))) (node (node (lf 12684894363) (lf 1116991672560844852) (lf 12684894363) (lf 12684894363)) (node (lf 9224227824150620029082) (lf 117660227125306) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 191323345494092) (lf 8559928838321111941132) (lf 191323345494092) (lf 191323345494092)) (node (lf 141304359002361) (lf 7010591495007622332442) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 88255274414891845003001860) (lf 1144039658604183652) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8338874188302428700867) (lf 125358956118106) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 8560226075896518934540) (lf 62129454243941) (lf 62129454243941)) (node (lf 3375405) (lf 8191210140623480274976) (lf 3375405) (lf 3375405)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 7231970450385677025328) (lf 9597722763)) (node (lf 97318524510351) (lf 1116994970222805036) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784587) (lf 124808529051668) (lf 52232238784587) (lf 52232238784587)) (node (lf 16040714415) (lf 1153040261392826382) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 98964972404780) (lf 7969930291925018607676) (lf 1812111379)) (node (lf 101167217918116) (lf 9150620984139798331438) (lf 101167217918116) (lf 101167217918116)) (node (lf 14497235140) (lf 140754334122032) (lf 14497235140) (lf 14497235140)) (node (lf 136905775456473) (lf 936853181466918932) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 52231030448159) (lf 1135009369739460666) (lf 52231030448159) (lf 52231030448159)) (node (lf 139100906021045) (lf 9372062984415078187066) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699612367) (lf 6051252709085342334988) (lf 140202699612367) (lf 140202699612367)) (node (lf 3178761) (lf 8560289133987883630618) (lf 3178761) (lf 3178761))) (node (node (lf 15503532199) (lf 10603560990) (lf 15503532199) (lf 15503532199)) (node (lf 12027736546106405347394) (lf 138553901154406) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 128108608659625) (lf 972855590743343118) (lf 128108608659625) (lf 128108608659625)) (node (lf 3277113) (lf 8191291205416773091360) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3342661) (lf 7674674287159932289060) (lf 1204359)) (node (lf 15637749927) (lf 837756399626174494) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 1022401787203895308) (lf 7047159881) (lf 7047159881)) (node (lf 2056429) (lf 720654011879129102) (lf 2056429) (lf 2056429))) (node (node (lf 1171471) (lf 3252619) (lf 8560181059691454447664) (lf 1171471)) (node (lf 3288719401) (lf 16912449580) (lf 3288719401) (lf 3288719401)) (node (lf 122609439695047) (lf 1022420480244023328) (lf 122609439695047) (lf 122609439695047)) (node (lf 111830139851395718072385586) (lf 855771894291628052) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 3825410069) (lf 139646903238700) (lf 1153035866970128452) (lf 3825410069)) (node (lf 11511308765289616048152) (lf 927840486801653812) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526426882121) (lf 103360737542204) (lf 66526426882121) (lf 66526426882121)) (node (lf 14020088513050675347548) (lf 140751984590868) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122608365592719) (lf 14362402902) (lf 122608365592719) (lf 122608365592719)) (node (lf 140200551866527) (lf 9150621000632472748108) (lf 140200551866527) (lf 140200551866527)) (node (lf 1876069) (lf 6936768482219049484300) (lf 1876069) (lf 1876069)) (node (lf 3277077) (lf 6936768493214165762080) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1351813) (lf 3424599) (lf 8560226089090658467876) (lf 1351813)) (node (lf 11745452195) (lf 136350046027806) (lf 11745452195) (lf 11745452195)) (node (lf 14698504331) (lf 1022401787338113038) (lf 14698504331) (lf 14698504331)) (node (lf 7584194637) (lf 7674638246268285353998) (lf 7584194637) (lf 7584194637))) (node (node (lf 7600770206283894702214) (lf 3359103) (lf 8560136028093227171896) (lf 7600770206283894702214)) (node (lf 1466419) (lf 810743597954924590) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1022425978070679588) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389566517) (lf 1044925280483049492) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627475) (lf 918833288956182580) (lf 140751984623704) (lf 12550627475)) (node (lf 94905178124558541550665754) (lf 9298194940028278063156) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 104576584816600607743361050) (lf 140752723771472) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 141304358953183) (lf 7674584209669826576410) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 3422855203) (lf 16644104312) (lf 3422855203) (lf 3422855203)) (node (lf 11806195463340117327904) (lf 119861129461846) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 108203214782563847118798918) (lf 7674692288364302270476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277089) (lf 8560118000500578123808) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1253509) (lf 3277151) (lf 1044926379995136038) (lf 1253509)) (node (lf 1433647) (lf 11677319212) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 124804904730644) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210991) (lf 7305766415188206534670) (lf 7584210991) (lf 7584210991))) (node (node (lf 10805715087) (lf 10603446277) (lf 1153035866164822072) (lf 10805715087)) (node (lf 31339638464533) (lf 9298140893534214635566) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761491) (lf 846773493613166640) (lf 1761491) (lf 1761491)) (node (lf 16577781975) (lf 846777889042399252) (lf 16577781975) (lf 16577781975))) (node (node (lf 12617777306) (lf 918836587491065914) (lf 12617777306) (lf 12617777306)) (node (lf 1548349) (lf 119859250413626) (lf 1548349) (lf 1548349)) (node (lf 52232909938719) (lf 738667307118788620) (lf 52232909938719) (lf 52232909938719)) (node (lf 17249059068) (lf 7010609509406131847194) (lf 17249059068) (lf 17249059068))) (node (node (lf 125906229469349) (lf 138547391594608) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953832472922519257092) (lf 138553095848026) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642343) (lf 140746884349964) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506477) (lf 7674728328156437577760) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10403045515) (lf 3441003) (lf 8560136023695180660784) (lf 10403045515)) (node (lf 131404458762415) (lf 112157702848556) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232238784527) (lf 138004279394324) (lf 52232238784527) (lf 52232238784527)) (node (lf 13577312605488510992464) (lf 1153043559927758862) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 102263641554988) (lf 1153040264479834172) (lf 14161240211)) (node (lf 12416606375) (lf 7600896326860307644468) (lf 12416606375) (lf 12416606375)) (node (lf 48934106587207) (lf 1022425979412856888) (lf 48934106587207) (lf 48934106587207)) (node (lf 141303956054201) (lf 936856480001851412) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 34636696870927) (lf 1026932874152804428) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564735) (lf 117661435084876) (lf 1564735) (lf 1564735)) (node (lf 122609976598687) (lf 7231844329804901122060) (lf 122609976598687) (lf 122609976598687)) (node (lf 3293449) (lf 6493992592248802672672) (lf 3293449) (lf 3293449))) (node (node (lf 15503581351) (lf 1144001175226777630) (lf 15503581351) (lf 15503581351)) (node (lf 127007486173379) (lf 17046683760) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108541542568) (lf 5903651735997144842254) (lf 128108541542568) (lf 128108541542568)) (node (lf 3391803) (lf 1153040262600785952) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335435) (lf 3293511) (lf 7010609514903689986084) (lf 1335435)) (node (lf 12416589993) (lf 8043699237328807100446) (lf 12416589993) (lf 12416589993)) (node (lf 6107537483) (lf 1022413881831981068) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 6493992582353198022670) (lf 2056431) (lf 2056431))) (node (node (lf 9961593105863934074890) (lf 3449251) (lf 8560226095687728234544) (lf 9961593105863934074890)) (node (lf 62125695672361) (lf 1117019159478976556) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609439662223) (lf 1022431475360464928) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023603) (lf 972865486348091412) (lf 2023603) (lf 2023603))) (node (node (lf 5973155865) (lf 11678048302) (lf 8191291226307494019142) (lf 5973155865)) (node (lf 16711622809) (lf 963869283820683316) (lf 16711622809) (lf 16711622809)) (node (lf 1549304248486395928) (lf 1044959920737026108) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 141304224653501) (lf 140752387293204) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 8191210140627843104910) (lf 1135024762768031830) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551768223) (lf 119860592590926) (lf 140200551768223) (lf 140200551768223)) (node (lf 107598678076771388835266596) (lf 7674638245168773726220) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211543) (lf 7674638256163890004000) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1630343) (lf 3277145) (lf 6789194543922755797030) (lf 1630343)) (node (lf 12550758539) (lf 1026907583976079390) (lf 12550758539) (lf 12550758539)) (node (lf 44535388921869) (lf 1022413881966198798) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 1153018271159943182) (lf 7315693613) (lf 7315693613))) (node (node (lf 1187857) (lf 3473791) (lf 855785090444673080) (lf 1187857)) (node (lf 1482931) (lf 112161863598126) (lf 1482931) (lf 1482931)) (node (lf 12396716465226540187664) (lf 1022439172210409508) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147495) (lf 140748628738068) (lf 8121147495) (lf 8121147495))) (node (node (lf 14698373275) (lf 12080021509) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559987) (lf 112162668904506) (lf 105016045559987) (lf 105016045559987)) (node (lf 1126021967331868874) (lf 639588114242846732) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 141304358756543) (lf 6789194537325686030362) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (node (lf 1441184869865881632) (lf 136353804124246) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 131407277777063) (lf 8560145011103226118156) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227941) (lf 8191201133424225517600) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1384601) (lf 3391845) (lf 7231952435987167510576) (lf 1384601)) (node (lf 34637904994319) (lf 1144009971319816236) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886822541) (lf 124805710135316) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735119) (lf 8560145012202737745934) (lf 8523735119) (lf 8523735119))) (node (node (lf 11879456909) (lf 86870344990750) (lf 8560289150480558047288) (lf 11879456909)) (node (lf 93091568025198314593337364) (lf 136351119769646) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14698602707) (lf 936845486160740400) (lf 14698602707) (lf 14698602707)) (node (lf 66527500640313) (lf 101161244229652) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1302559) (lf 12482723845) (lf 1302559) (lf 1302559)) (node (lf 33539064504365) (lf 12483166266) (lf 33539064504365) (lf 33539064504365)) (node (lf 69825364418639) (lf 855760899175251980) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 1026919682161262724) (lf 1135043454465704056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840311491) (lf 1144034160576168026) (lf 125907840311491) (lf 125907840311491)) (node (lf 66528037642341) (lf 720654007852498958) (lf 66528037642341) (lf 66528037642341)) (node (lf 3457327) (lf 1153029267484344352) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13624369291) (lf 3285391) (lf 7674701315354766327856) (lf 13624369291)) (node (lf 105015105904783) (lf 13825065004) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364581849158054887438) (lf 1022407285701640218) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488242360368) (lf 792718200033984532) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1243022085866012676) (lf 360453) (lf 7674737351848366751806) (lf 1243022085866012676)) (node (lf 16577454247) (lf 837768494254080052) (lf 16577454247) (lf 16577454247)) (node (lf 103367511432038939215151174) (lf 1044959920468590648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315055288) (lf 972886377069330452) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 6375858207) (lf 1135019265209892940) (lf 6375858207) (lf 6375858207)) (node (lf 4228243487) (lf 981896876469731404) (lf 4228243487) (lf 4228243487)) (node (lf 1004422578034032798) (lf 8191075021639542636556) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3244301) (lf 7674584212968361459744) (lf 3244301) (lf 3244301))) (node (node (lf 3288670247) (lf 8412499010814847860766) (lf 3288670247) (lf 3288670247)) (node (lf 1035941177349128326) (lf 1035953266137808996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 909421) (lf 7305604285601620901902) (lf 909421) (lf 909421)) (node (lf 3522875) (lf 8560289137286418513952) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p39977 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33ba95fc54912e932b61da8caca57b03b408252bba5762eb42a98bc2a57715542ac8b9aa5732f6495bcb9f0abe2eda95ac40109594ace01e830aa5631ae4449c89f11261a5a3f3c8ad0fcd20f644b883ca55f1ec4956c8a50f0d4aae41e92a9912e1ed2953c82f0efb229c3be52a582464a8e0718060a5431e7c082529f935226ac03051d78f7a1dc23bac77501f621fc3cb483f809a475c41f529ba5361dca94ec83d2537225c41847bf912e1efa94cc0db00c14a5e8a783b8a52b04940305293845a0d8c19c47278e1a1c9a3ffc3390ffe14e2948c4df079a0ff2947c20503954a361e683c709d54a2e07284caa44f053c7e6484d8e1e19b491347ff8ffe203442652898e1e1b4433287468e431c443905287845a08cc0e552858e1a1c82941c0e3036120de44f883690b7136429f48258caa12c4308882508f920ae42d882aa503039c030527f901a1ffa436c88910d949f6331809924f70a4c13448b7916e1fd4396c7070e5a1a3c19a5279a30a22a293bc0e7099949d61bd9152a4e7484431745bb8b1216ea938c6c30cb21caa937c0d9016d49b631286a70a8949ae1f585b6a4d30f7401452678b9e19e2932d13f24c7087c192515d8e26186c8ae526186d2497e14983bca4bb109c230525b885613642a252598e26451c1a99149059a0b3c90e525786e21c4c3ac87248f5322943d45255a3ae01328a3c7130c5a08f411f914690eb08742fd482590ea22b441247f190b21fc23b6c76d0f9d494e329872a90f321e430852518da61d12927c7050d8a1cba90dc7130d560b34167921b0a8d22ae38985410d560d523b3c76711554936258867ca3eb0b1c8fa52018e12107c3209200a4971db44548718a49302cc254524787c61182922c1332465490e35584ec908722e442147318e0e1cc2920c3fb228548fe32f8730a47b0ef491dc8ab115a201291cc705116e22ec3b687671152211429a85330c061a1c38b5237847e050c90952358266484e1c787132425479638982c723c948ce38982c7071e0d3a918c4db09ba00a2158c713072e1d32156c2b100ba0ab2288c6db0615142e288869d0a1548be219842f005148b68f9922b8e0e1b0c32c872ca453164433383fb0dae172a913c3950e8d48961cd8746a447085c10885aaa44316442ca81f890e7456c395484b8eda21cc30847698ed2212a901c7132405487e4568844a43b10dc90dc435005110a621684290051460e8c18844a43318e445b876d1102485e1518678a42b47c445e5213858e0d52908c5930b2a00a2907c6c50abe1caa411c8891045483625784a8a41722ac4568882a4134534440520789ae143a902c41f0e0e4802901c3710e4d480645d8767108a22dc3b688a90a921c5c3438530a3ff194c8fec7070e5947ee151867ca3bf0b1c389838f0472477a8fcc58f0c8e16aa8fbc0b304720e4c14551f58db60c128f9d1db116d1f8635585128ed71dac3f051f1913e21aa8f7c23104cd47b6114829504cd45668ac86108b770fac2dd51eb895e19f28f4c0df0565479e3088849111221e28f2c38f0699478e26f86db0ada144a395c7070e5547860928324a3bf04cc1aa51dd9086476e45c88a88fbf22243ef51d98fbe222445f51d790fe1dd28eac2cb0609474e1e383fea3a300e403a84570129473e01b8211037207728e6c793114e1eca8e5c4df0a814726160834ca38f0afc18251438db2450a8e2c5010a0e1ab28e1d1c31f2a083c7d351c3841608347db51c1a3823fd420a8feaa383105c2098ff0a37f06e40ed51bd807e0f2c21383fca377163c2c983e4a3733f1c2058fd0a35f46bc7ee840d1fe13f567ea8407080a3f5a7eacfe1081a3f528dbc6490bed46d68da8fe7080a3f728dac40b08223f5224bc49707960ff28d9c27b069646c60df8240a35f10542088fd6a35b04948d251ab8cce109c3174f759eea3e440fe8f849eeb080c1048f74a35307fc1068f90a34f08341048f76a34b00f410a8060a347054474a4001800a000410381caa343122c265519f807e01828ced003233719d47f951999ffe1cfc80151978b221c3c36886aca32b053c178519382a60bc23dec8a70f79464609081b0a31f037c0708f9ea31b03740718d949033229440c518b8e0a1fd43fe876d0ed222a442585330a6a1a1c301871c83070e1404c8182a3131c3432387228c03180438e88a90eda1fd444783350c1a1a5a300c6010c0a1a5c19a8893113e1fe28c3c66f0959461645c87f4a3071d9c45d5145a28a151a8b1c5870d7218fc8b1518185820bc28bfc19d04ea066a2d4c58f0b5145f63d088970f1545ee36d86aca2f31c442158544a2ef230c1de880b8ed6202a8bac71109be15a4218853ea2e71c4426f85690862151a8b8c58f07c616c28b7c6b70c860dac38c516d8e260b1c1a651678e0e45b23fbc70722ce1db445491610fee1d9c45d916d8e5e1cc434185ff0e31458619b868922c145ae45d9169915a1fda8b3c7070fea22dc19b868f0e5d459615c8334a2c707242cf51618672181438c515f8f0e2294416515d858e0d4a8adc611117645664568874a2af1abc3208718a2ab1acc18986e4a2a71c240948338a2a30a4c330838107721cb48a7c803229b22e445b514b8c860da438d51498a8a1aac1a951478a8a451627284e70051450e2c8866903ee172a8a0c6d50e9944fe02d805f0569) (ReplayFast.packedGroup 6 0x4b462108530a56b0f8c2d452a384620cf2949c2210bf520de36488278cd61d1227fc827106e13fa947c0d90175448e1148878894b18842525053a0a616d48915287878e1002935c6b92619489601692e8a40b1c1496b47ff8e161ffa412c41b104918063828600a3db00ec99751a3802a4ad28a2c711228945863829160a2a31c1c8a851658d8e49aa8a5c635240945263899148a2071c1c99a48b98e0e440a456c711261d229e3879224914b1c4c975489f8e16459244ec58925b5225e01e92d0912b087c95145338e0e14ca447c031250d22263859292910f00c4947487f8e0a452a43ec65723d921ee0a691a290ef037c15a43398e160ce22cdc5870b3516de2c485b6839b00c40e641cf8062073a0e5c03103950f5e01983d687b300cc1ec4089805a0222045c02d011502160168084810f00b4043408d805a023207ec02f01f90406017810087b700cc1ed41d18062074207fc02f01fd03ee01780fa8e5f1c1c39745b98b1216e23e8c8ad0fa1217e456885e90cf22e443b48339172219a005c87f0015204e43f88128f9721fc3e547c190fe1f023c0c87f0f011e3643f878c903b21fc419481190fe20723b0c8970ec1203644b88108f93225c3e447a1912e1e823cac8970f291fb640687ec8fb320343ec4879911221e2438c889110d218644f889c8fd3227c3f44855913e2182400c80110a9205e400881690df200443848419002210241ac80110692086400882090b3216443747cd90b21f323e1c8590f851d7e453875e909f229c427480f914e203a3d5c8a70f551d76452875c8f8b22943e24697912a1a5a43bc88f0d2d184643e86108ef321ec308477790ee1842026c77900991dc63bb804c8edf1dc402647638ede0132005c76300151d963b2800a8ec31d84005475f8ebe002a99cc8c30e654cde2ae838902520cdc34a87070672183c347860b0e66211645d88ad108a14e291fc707247d0cd63858334867b1c2c19e43378e160cda19dc70b06751c5e38287168e3b1c1438e471b8e0a1c6a8abc70522ad1cce38387328a6b1c2429a45398e1214e2298c7090a6114de38485368b3b161c2ce459f8b0e167a937c03b24dd4a4601f9290a4a31c3c92852238b1e488a8e9c03f23a547de33791f6a41f197c90751cb8e22472a8e4c7132391125e01f8496a37f08448df51b380fa46ca8c7c0dd231d07e601e81f8880300fc20043ff807e0ffa1fec03f07f9100e01f84028e931c3c3a447478e1e1d1a3a5c70f0e951d1638787448e9b1c3c3a651418e1e45020edc03703b5150e38885428a831c442a043558e260d522a3c7110a8d14fe388853e8a8b1c442a2485b8e22216a392c70d0e4907162ca81c4879f164c1e740b9807602e205ec03b0179172e2c885ca817700ec05d40b5807602d205bc03b016d025601a80948b57163c2d545af8b1e16ba2e4c5910b91171e2c885c68b8b16442e241d9806e07620f0c03703c1077601b81dc83bf00dc0ef43e580720f921a6c71306990d3e389834e86a31c4c1a843538e260d4a8b7c70522dd16b62c785ac8b63163c2d847238e1a1c8a990c03b26414c76382931ca4b71c4492d4f0d806e3c32936c71124d9488601e9220a37700e48dd53358716158c881475d8eba002a999c0cf01a63ec2998c3b520054b6620392d8a65f02d403c932d80f618ba82cd0590cea4142579ce7902c63dca551d0af21461b7c8354a5d95460a6c1518a5c95472bcc1498aa2a65710042c983cd0d594c9e35680f9264d4ca6313823f047a1ab4271c4e109c600a2993c6270c4a020490853259f8642e41da9078a64705740ab807101294c8606d848900f602da98fc03b007a0a2298ec7090e162d6298dc63f0392093298cc2c7071e1442881c65d0d861cca18fc31f22054c5e36685210dfd4ad6010843325694c565d5855917ad4c4e21980af01014c4621384a8a61f13643565103863a0182786c053003207726f8cf0d1be211d47814e5d9cba441423a9102a497384c0b88f2a9e5f3cbc0b88e16916f1c1492547f58e0a22da3b6c76d0fe94c362c3885d0fca167416e85cd061a1bf2985c6b50c761c663828718a6131b244265307870648b2982c7eb0fab22243ea5025a04a3bb416b90b8a3b70fac6965181806e46028b2c23122c914ce26885550a6522de38c91db116d20a64448828a6071554395524ba4961fd2980c8b510160ee2916c705245a1c6297cc1c925f14bfe15c82dca5fb00dc160836d05e14bee16e886390c622243f552f98d72161c31f829304520d942ce824d25ef218444f87d2a5cb0a4c97252f58fbe1fea979c03725e30afc97847db91721f6a978c31b05dd4bbe0e48cb4a5db07f466752c3a5860132975c26f04ea0d52974c04d25860232973d18510054b961148266a5c71364278486b90d6227c41352e180aa016415552df9112218a96eccef198a09146194787914a1e1c04e52db8cb216da3b9c8970ee601323dcc835035620043dc52d9897e4a6e94d804ca3af01348eb81caa5af1ad431d858705de0bb40e383570b3a1c6496ac861113e22ba969c787114a1ec40d552d184e207e2967c50503414b3641c879d914a1e72951c1212545224645688910d2d4b2e23a84fb13011dd63ba804ca55306ac95487a0a59320ec3c9c8a70f254b1e2a48b8aa58b013404292c38efa1dc2960cd05195a)) (q (ReplayFast.packedGroup 6 0x6cc0da8f7d0b4a076aa53c2451efa1694084c1bb03b502262078fc508123f1c1e3803f08263f2420b8fd10a2a513c024804b1932326c5818217043a08847c68f7d1f3206d4a53843b08b6114c22c8d75048a0224708848f07fa0ffc27a85b30b7a07a431787cd00f21e9405b815f02110226022804b04ba019404481e4a94f0f1c1f284c90bde122c94384d70db61432a52c48f01b61322a48c4171fa2103c7e284091f8e0f1c1f285a51efa165c2098fc900960ffc26485b30b8603840738f8d1aea3e640da825d2921528e07780fa90af1e3442b5491848a079ca4881cca9430114025825d00ca079c044c089293f1df43e35497a93e3a5aa27d44f1f96104c7e4805b099a513c7e5840f1f8a104c7e484091f8e3a5c07694871c22123ca4b549f85ae524aa4ec17d29374af43cf94998f2603eaa4bc3c727760ff2a4ac003010d524e024804b039e523c08054918f8a1eeaa27c523289e3f242068fc5080e3f1c94384151fa2170c7c68e9701da04947d6805f0092012c29385fd0b2e16947be82d7036a03f40e7948f8f861e62a46c7910f8a07a2a3dc06528f5520e3be8788a89f52342368e9701da016c02294831fa246e4208848b091e3f147e78e1102fa521ca27878b013a018c03280951ae9513e0768049289d521e74b8049008a10ec22d8d7500ca03eca0d8086a907149ca46846d1d2e016c028805700be326464d84cd0bf617f421386670c920f8c2d8862f1f8a521c0dd84051c223f1c2458fcf290613c40319230a91b148c02d948909963f22a45c0fd28660412a44c407081a3f1c9c38fc4a90f123c7e391b9080a17f42d28fc4a90b019404f548380920114a40c17d01da0274a3fd44f0f1551ee04e947b0f1151f63798fd28f5b03cc09681050f421eb2a3dc77d010d1dee0338085025a1ea43bd547980de035405b472da29a46143965477900a200c8b4914d0e5951d6385947310f21fec45f872ca8e71a2c3499471a3fa51be8b58334a8db0bb4178946b8436076aa34c6cf0605519e0719190a8cb0594087945301e6518e3c587a1020951860da81cf03d2165c2d985f8960700e40304a6b96060d6c535545f80de0252054c0a901560e82a2ec8610dc5516e2aa8bcea8b317fc8fe52d5a5aa166aa2bc68f0669515606280c31f3d514e036809ca8a303440638e0aa89f1e840814eaf805e00cc0188eaea89b1b642e5544b836a07a2a24c7c30ee1511e10f82aa89c7138c286489d8d8648ac90a889ca88b03e40145443846209a2a20c861117950fe0da81caa87b09d406c82aaa8770da41ae836714c150e638982c722f550561639414a86f035c72840bb81ae02eaa1ac0fd28671e4c3cf54318cce18baa17c1711c2150b63f482dea8570dbc16087230c360d4aa14c2d71ae5509e1638304a84b08e48e4542384124952a10c3950472213434f8354a83f0b1c1c893fb27f90d3e1a783510d3e188c3a3541d858e0e441a7541b8f021e5aa0cc2b906b20cdaa0bc05b056550561c6941384720d52a08c6bd0e5d503e15b8352a7c71b3c9f1540d8d8a1cbaa05c1f70615462e094918aa813190438d540786fe08a49e5540586da500e18d93e89183230445987310e5e17fc3418716a80304a41bd93f8a3170d741bd918aa7ff15fc33593fd8daa0e443a353fb8c460d529fcc35d22c14fde16386aca7eb199c36b83fb0b894fce0e486b90b394fc6307833ca7d70e2c9f553ef8d1e1cca9f6c361113d4fae3308730a7d30afc17648a78daa19b445353e78d7e224a9f2c2c903f14f8e18d86fea7c30afc18d82eaa7bf032404653dd83920b729edc66d072a1d328e4c36d23914f3e1b693cea7b30d1435653d78dae1ab29eac64117094f4e3648748a7a31b2c2e553558c824d529e7c2c1069d448e3319122a79b17342e353cb8132198c13453c990ce22a29e3c7730f15462e8c58336a78b0b743f68696a787109c2bf53c18b9a16aa9dfc1c3005149ce0a48147069649ca9dec60f0a714eee26b84eca7730f7427553b780b613329dac2c105d94ece369874ca76347cc92753af8f261dba92cc13f24b14eb61ad822d06714eae337862ea753048c29453a785821ab294dc37b270112f694d84bca74b1da4460872ea74701e405e53a1847a08fc918539f8856216a9cec5ed25691c8642d86190e414e6e36886650e894e6632183690e314e5e8b5872ea72b17341f385c4a7271454370539189b213aa9c7d1f30e314e360de81d8a717036c145538985720d849c05387878e0ff29c2c4d927070f8c2785269858649a427853818e3249e419b537f82ca39ca9bec6650da2172c2e282170bf94dee26b84ea814b08ec052828aa6f3487c298537787ae205c02653758c8e4a129b9c6b10b354dc64198898a6df191c2d4536d80ee02d29b5c76711354da60928528a6cf088c2fb53658d6217443715363844617ea9b0c36d06a54d7e11c834ca6bb4d5429a535b85720cda9acc1c924d54d5e03b80bca6ab477438e53538862216a9a8c75f0f11491e3249246a69f01dc937534d80ee02da9a5c66d26931b243a25347885614fa9a2c66d24a14d0e3208716a56b192495a53418d5e4cfe3208549261a477438b533d9052212299dc66b24a14cd63258722a65f1414294530f8c964a12986c4d10a924bae20f8530a5d3059c70e52db8432078296bc2210bed) (q (ReplayFast.packedGroup 6 0x50c2a78c8210f1d53be334828688d717dc9e885fc88c711ac30c84628f7303443dc84baa9db1fc43cc54eb880a0f0c07d949707ad53a62da81e6a9cf007c04a54e581a21ed441881ab0976057c2369478a9c703240168115275e0402a70c79d0f8a040c0f2815f04ae02d2a6fc0c9005a03b43ba54dd8c3618b423344ab8242035c58144a5894a12aaa4ec6650e991eeea4e87baa9b717eca6cc05f0a51535e36a839d0e91535602d8528a0a7414c89c54d39efa1332a0bc05f282d5346081800903c9533e45382aca99b0a8c04254c989b204d42a053118cd64c42a62c69d09d95306309862108cd52b636a88268ef705d4296877aa92f205c3cd54938232528aa44c6d50e91521e40183baa90319d489e547d80ba132aa34c6f90bf51e1e0368786a89f102c3b951b981ce132a7e3c6350d6e0d9c38c4fc5857e51a23f0c6db0fc214427d6c6d90cd207dc2e34f8d90e2201a7bec45508ba18ba184c2070062044492a430186121a7c1804e1184461be42fe45d3836a010402187cd0fe21f0c0f483170ba2073a246c5290d961ab2242c4e90d590f5608694808113011402480891f320f5407380d901be3f247088d7500ca3a5c7e68449010e1dfc3ca94b487ab02247cc944f07aa3f142088405081a3f447e38fc90442467c01a85d309961234247848508d2186c8db85c3051e0aba2e9c3d51f8a10342668fc887ab02247cc944f00720f547e48407082a3f1c7e88221233d0f5601c80891f32513c1ea822100c200ec7088e9701da521c26643d5a3720f5421d80891f3200e4a27803f00c208647be82131f1a06d410f8fad298235d47e88049008a012c74b82d7292604042e987910f2e1f143c081e7010e095c03180651c224efe24780b887ab02247cc8039289e00fc03082191efa084c7c681b5043e3eb41e383e50b2e525a044c0891f8e101c7e483d51aea10147e28fcf88b63f2e07084cc9937008404a4089807e0f546ba94c1006a0a440448fcb1932326ca628fc9081a3f141e384e928fa52248e985090a0a16f42e186ad1f9e0354a3c806f0172067414380f5277d3f3e7c68fcf0522384414681a104ba05f44fe549d8f8a079aa3ec0891f963a5c1ea8d75298200d4a27947d04461be48cf852901aa5274708547da98a3f241ea8d75298202247e58fad28fa02247e5840d1f8a3a5c1e394c1289e012429483fb01da53241f285a51efa0b5c07e87910f3a52b470894cb81aa517aa64c40d1f8a0f8c2fa54c78f42041aa62c3d51aea53040448fcb289e5314245848d1fa61bcc29485090e9a1bcc3ac54c587aa35d4a61c0e10995530602480451fa246e420a84111f923f14070845b1d2e131c236848b091e3f3c708809500e23ca4077817928a652fe07d94bd8f2a1e2aa56c0891f96012427a85051f9e03b40be81048a0703d435643d587aa3df40448fcb0a063f448dc841508223f247e284e9295a017410894bd1c22123c26554bd9fa210447e291b91d2e52749439387296f199c36c85c6a95b46e47e884111f8a0f1c20a8fc9007e3a5c01b80891f96513c64c8c9b00c2036c70894ad07ca169ca4e9287270e199c242862f0a5206ec36586ad057e0762a4ec0891f96012427a85051f9e03b4a4e54ad81b6384474b80ed290d140e1ea8f7d043a02247e5944f1932326c2818fc7080a3f1427485a5293e1ab40de94ad03b9527e37785f90dae14a2281c0891f96513c28186ef0a1214a2281c3d51efa513c0448fcb1932326ca5b94bd1f8a527c28194bf0d59140e01f86ab0a064cac2f68528a93f0f547be821d289e00dc8cf840d1f92036c708949f03b552fe1ea8f7d295b0b9c17294aca97b08740448fcb1932326c27485a50d5a06f40ed54bb80c60212a5bc3d51efa08740448fcb1932326ca5b8fc509d2169435694b9837a0772a5bc3d51efa0874a278037233e10347e480db1c220764a4fc06507aa3df40448fcb008a012c64c8c9b004e06cc0dc81bd1f1a1ab412e85031f9a100422585b3010e527c0f354ad9f760ebc7d654a98b4a17f21eac3d51d2d529e02480450096072c3e187990f06523e07e800301090f56a5494ad048a513ca4794a107aa3f1c2028fc5160600ec70880ed00ca529aa50c049008a001400494a087ab52b4a54944f007e0914a478b031f8a01241ea8797296b03b407d43d5808a012c3c087c1011a0f540e6548f8092012c10b82231f1a3eb40da82d70202523c0e554a9a95a0914024804500963f448dc84111f8a0f1c74b94a90efe02140468003000a10ec07d83e50f2e165c3e081cca95310447e28e970072513c024804b0f2a1f2407d81010006002416b94a91f5a174c8d281e91f1952ce02e85f6a95f170c2fb54ad848a52b400180651c22036ca578fc8a963057c0a554af8092011474b8fcd01f611243cb8781011952b612294a701da3a5aa54c0450096529c00494a8a9571f0c3c154a9839a1efc3bf8084a94f01240228e9729430214a48d41b01f5022602480450096105c2098409081e3f447e48fc71f8a0f1c04480db01c2039c7088d751f320194a5083e52922165c2d2846d09163df47e7824509f205f404e878b0f421efc0828009039952862098fc9011203846ba80db1c22039c7cc805d081e3f142048fc7078e105c7e88c99193610ec229845909860ffc2d985bd0b8618bc7c694a72942) (ReplayFast.packedGroup 6 0x31c23b852d013a215c2b35679819a1124b3bc067010d59d608a81692cb959ce36985752c254aa6087816125520412b38c22300c159aeb358e30acdf13642a2566d824659ae06b81b0acd3048c0d847a58fe21e92aecc10d2bb1599e0c481b0accb0194060809cacc7048c072815f0361598621d8094abb303ec3c8879d2bb1597e23684baacbb03b4af442fb85f6596e17a86acacb308748cf56518efa203cb28565789b21502b2ac4fd2bd9594e1118324aca3112c1eb8007010d593e007801700c15936006801500c1523e3be948eac97112c043551b80b6546ab24c0e5098d591e1e483e4ac8b122c28283fcac8720c441787950efa525407e564187864ddab1fc04b048a52840e687bf0f821dfc3cb8085000603eab1ec2e503b958ee11185f8ab6705a4ad95639878e4a1c1fe96378cce171ab1ac115294558ce03980750c5d531e07694c6ac6316941f2562f88ee05b404e562d81a2031c706562b84c6026ab14c2112b09589e23a809cac4b05c412e809aac4705c4a294775805e1dd2b10c02f0232104c3ba561f878616d41f7561d83224db2b0dc4d70a25586601a80dd00c1585e07382b4a8bf1174a2f4489891212543175615880a0f0c1f683d7101e206ab09c66b0e99573e25284270946530433795ceac230d641bc889eac1f1abc38c560d86fa08b4396533b8aea4ceab05c26f04f218bab04c0ef29d552ae04594ab287d581e01383f703f1095602f85c30bf5092e125860504a94aae0d592ab0a35580e0da87cd0f86580ab02c1b50ede1dc43de87cd2c07072c14981e4ac03102c2da87710f9a07a2affc0310226105ca1155fd821e03cc0b092a9020557ee07795f9823203ec964851aabef127c1fe55f583fa06d40e755f38446086c2d555f1893e4d32af7c4d70a4213baaf6c10d01da05d4a4d55eb80f209bc05c55e98356473407d55e7893e4e1aaf2c033081e4952af1c06d0135342667a83ab1a11217e42f886899b3578c66c83b519e5578e1d883b319a933d61d883a719e951960619464abaf575c68f55c5ab8a32c467982d918c5312e0618c4aabc319d464f55df888e033404655dd85aa045c07e55db821a57660768102abaf0ec467f4b978b9e2e5a976c3b118c532be65792ed1981002600481caabab0b64a1f55d38f2e03eaae8c0d52b9f01bc05a55cd8192572e0338084ab93034c0628c4aab8f063414755c5ab8a319c1698c5cab8b0b5416b8cb4995f08241018caea89351240e851d7836a475aae1c7730ede1dfca47c793291d2ec630e862509462ec46394ccf80de02e2663ccc719ce07fc6674cc7841a080c66355c18f4604125d8c59118ea31bc6308c5f0cea31ac23985b5176156fe02e805b064953e631994f8a59b0414966851aab7b030492a55bb8f3a040aacbc58f0b2a565aadcd5b717c2177c5f555b78ba2175c5f155b5a30a1f92ad9c10f020956c62c78595043a0772ad7d30f237556b62c7859126ce4b5c20e485990b21dc2ad5c5910b26141420055a9861a0ee2ad3c5cf1a79569634d86a90b2216541828307073207e2ad1c69b0d520e7418255a1809a205c1ed559f917645a419b559d99fe0ed4673559b8abe289aaccc5651735476e34d861d0c4a1a9c2c8803b007e26bc28984ad132e476c4c355978436077295bc72925764ada228cc93191a0b5c62c441d9956340c1da8cea87a718f41e9841d08a156562c7859100be17da8edc55f23b5564e09e813900515646335857b2281563e32986bd23f956362aa8b4e907f20fc28d558b8c26186c145558985ae37d2ac3c431095156160dc81d8ab07084c11085c8ab031adc35a8ab2aaff0b3411e834caafb16c410e85a8aa331ac4a8c557b8dda1ab2abcc0dd08cd55de06b936caaeb00ec0d14145828a486cab9c1452ae20d5290dc6ab243555c6316823d047e4512ab7c4d10a7154061c891409133540444c556d86de1c8aab5c4d70d594d56986854926a955a69c7872aa2cb16248b2556782f6383aab2c6ab0a76451c1aa5563a3ba14daab0c71723ba4b42158c66b0af60ac2aafd3992416485aaaec74f261d556e7cf8fc907523ec2aacc8b110e219da90dc547086e486a981c6c52605555e36793f6aaab177c37051ab8b2246aa9fbc71327ed554e45e88610dc11f8e2e78651242d0aa610680cb010a0aa43be87e2aaa3545c37053718dc24dc42db554fa3fa182c19a554d8dc6552e4308884aa930a8c12652ff86264bfaaa3c6d70b89485e31c92168887110c128554590961f3aaa1d44123f9550618982b91122226c371553f843a0782a9ec65306fa51d2a9dc3eb241e157c45f882908f954e62b784c4aa6f04a4a0c5535895e1a02a99d2e7077154c638786d52a5f0afc356552d85460ee2a95c22d066953e632986bd0bbe53e48fe5529885610d41f2552787a211a2a83d507117d549642f8882a8bb517445e55238bbe1674a8b86e2aa430f8ca8fc4f32a3b13c4a8dc4d70a5154662ef859aaa2f217c44d55158246544e07281b0aa2345348fe550f858a0bb2a86c64908c211a42d480e10be60182a85c4d909d954262e7859aaa0f21c433c55058d3a1c02a81c6cf0636471aa80d14d0e5553fe35b83610e3153f6904872aa9f704fc92d54f9a41219daa7bc6ef0d5953d60b8947aa9db0124025831729da03f2a79c2d7039550c620083fd237a)))) (q (q (ReplayFast.packedGroup 6 0x3ed40be8e0ca49b195492657958bae19e2ab8cf3f20ce14b4832521baae2486c1a9579386ca0c4c82d4c0f8bbe303abc8c69d0a8d5e3e22b845f0c5d504e1ca9412aa4718cca91486790ce2172bc6c6130c421182bc5c80b11455e26b5a8352af0f195c33c57858d96171ab57c38d2d5d5e0e0269775906a12ea52fd77514be2a9242cc41510b15e0601f83f900515a961b296a4aeff18842a3577da37e0a1c14782192eb95dee31985cf0fc654949f9483390662202bbcce3d08f6425abbbc22105695dd6151829315e9502e36c940a980b175c602577380760682455c8ab0c5a150a52fc29b14bd5dc6143926f051d5dbe01080b6aedb55f42fd85a8a447488c0fc576b82660d42bb4d16d0c464502bb3c63904a15d962318467007210a2bb1d2232ec317ec2d5575f87563a42baec0d905695d6ea80862324695d662d8957d03b1493e1c18563249d49263379248aeaf08e41c98354aeab0e0c2ae8730a6f34c0c268855526f222eaba9d21710962202ba8c5df0c664b7c3ea88712a3209442238680ae9f4b7c438859d048619e2ba6c5cd0cf15d2e14d9506ae93177cb115291846e07c40e24497a2864a4424b8544a43b1aac162921d0a8d516635e86af100a200c3b3914d28b21c62b11c6572c455d1e27295930a82150c2739745886e00a2272c4e5086a14faba1d5070d7a0ebcba0c5df2e7f5174ac7573d844617f2a83c6530c66563c2ef9506ab6b0d640e4952b2b6a4bfab9dc3590c665ccc3b6952aae730d94149973784524c6ab9ad3fd0c465c4ab99c1c9045a5522b86c8a90c165c32b98c55d02521cc4397860b0c121a343ff572f87fa450a933c29b24cd5cb68b791f327d54d7620f854926b9551614a82292a8a0942b95d54d0cf15ca6a20958eae4f0dac114829522de4c6cb92c7d911695c469c791fca7db53fc93c93ecaa570ae41af952aa8c307f4a3054c7821a531aa69c0e129a512362c8848ca4e71c4c939515b8e0e456a03fc62900fd5b9611096e4ac07081cb0152ab823a4aaab2ec10f2cb9147608c851cac831014b2047a582221e92a55c1fd295558061019600abd30454af453298e264ca2995c03f2655209631b8824ad9f0d64b8856c181925b3ab48c6352d81588e31a9622851b05c4146560d86b65832b46c0f32d214aa607992a882ef031c0bb456780da159ab40c0c72d1959460649650ac4b01b4b12558d821e5a02a9dd58d16ad53d606094f4a9bf043ca6f54738cbe54eaa34c22328d1181e3039472adfb044cb7e56e3822e5b8ab47c0c72d1d589e0639626ac5f031cb17561f8822587ab91c58f2a5d16fe10b85beabab07f4aea4d09861a3422b90c11501f551ee060947a8957088c25554e9840653a2a79c20729e54d9635f9364ae0b1b44b82571f81be5c0a0eec21d03b95c761b98726a8bf0354a2f563d843658f2a54c21d295150fe0fe943eaa3318cca8c55f1832657c27e2c31b1f89459632d9164a90b0304a42571b8432076aa2ac0c728a951460699450a7ab18d49ea52bd821a4af244bc213112d5bee06a96fa999f03546675591873a5642a4ec6d129395c663258726a37f00dc8df57178cde02cc147515b8b12456c915407f81ee01fc0a5571586b20a6cb884e4982ca05a4724530186ce0a6c9808fc6ae270e448b656d1858a5b4297fc6b325fd5c461bc95332c215c3e0d781ad00c15c368c28334ae1710ac2a157098ab214d2b83c5ff0c0a51c2b82c57929394a5610f92949937326c1f2570384320ad2b80c2210bf95bfe2458402adfb13ec0798106adf701bca3c866f01695be6a7381daadef1b5c2e456f582261dcaaf5c0d9017257ac99656f3800e027a141c23b05064cb2b78c0db09265bbe0c9934caddb19bc25341dd8b4a0772b75c0330ee55ba606c936ca2bf030403284772c5e457c25d56e78c4618b425654a1a942529ab72d27722e217f2b71c2d702015b8621d84c6adbf4df42fa563f80920114b1f56dd8072038422d80612db7006c1f256d98de617f2b6bc22125015b5603f807d0c5d5b4e07284ccad3b0384b4e56d1858600a2b67c47702da51eab66c0e502b95b2eb198094a28b009c0ed4147a28a051c014444d8c82107c2a4844ca74f1c4c9d356c98cda0e7c3a356c7827604dc90856c5ac1603648f656c388361132b60c2a327325afe905867cac470a6c33c547f8d3a1bfa146d62301e651fa142c28d0c460a12134c65704d15af61c793cead7717b47d656b9944e15e45cd56b78c8e1c9ab5ac61b0e4d5ace4618730ad63150c2a284df0b095abe163935eaa1318cca8456ad81ae4d32b55c4df0ad614faab9c6ab2aca55cab54c6130e995a9e2a281890a7d5a960e4900aad4715cc3a455d981da5762a5ac10d29695a863be9676ad3f017c02e81b0ad3b116c04a47a5862e1e94081485990b217aa281c3fd2c6e100207bc0f70a055a6e224969780ca5a5ab4cc5f522e319248b856978182021ab4acf7d01295a4e019840d24a95a4606192a8ad1f01b4b1355bbab761d8ab46c44929e956deadb8bea82ef05dcb13568b891e0ff2b44c49f031a51e2b43d2552d0b1edc0d556838926036c05b568182c206aaa4cc5970bf920ee09196188b7f16fc2fd451d8a3a526441d567f824a594ab3ec1232cf9526e076810d09ea526ab3ec0d72cf706340d8485781da04343ca80fa8acf) (q (ReplayFast.packedGroup 6 0x63c61fa83ceb1df194c32f8ba6b1db00ec0cc542da85a22ba9ebc4df27ad634e2e8863f31a54e5620d8677272a11f2c75c217050963a609a8570b1cf0dacb8858e58462630aaa8c5df2aa25462c71c23931c30dc4bb558df8e1608b4bcdc41b2f3563762b98144b1b71af49295183a3064c0ac6cc6532605635e2c885f51a7963568df8306a5ef4bdc98d58078db2601ac69c1c927e6634643182e0b19f0e24a95419f8aa2067aa38c3870cc208c4a3858cd89be50e2c65d2490c5a0a2ac64c097051d631e8c2885cb18b45a4a9558c38cc6106c42557eb88425faac60c6d50e931d1c3a498bf8cd615fac5ec1f106055d1627297450a7d553e8a691852a9d5dc60f89770b177197c2b2872aaf9f1624be758b98aaa28aac5bd6af2afe07e2c5ac46716e162ce2ef8be0b0e761cc17756ab88565aaa9e4c2b9279253fac58c6d5312162be3198878b15b055c0ae807102955d860ec9760b1570e149f658a981ae02dac53cb89175612c45fa589fb13e2c22c52c56b2f4d5f3616497ccb14704d4c4c47f786fa1fda928d6ab0c424942c50d0f721fa1b7c85c589f965612c4589589d8da61ab2c4dd60d0f9d15c621885710a8562662b691cab0cb0c4c35e9864b12f1914c43589585ce1ab2c49d16930064562c48c75b0e91623e3ef97e4b11b18b42a2588b806e0bc2c44d16b2759621e32f841b28e9621639386192d55620e2b997a6b1030c4ca99587f8ade584ac3ed1852a5561ee1c0959aa2b719648ad58799f32059471954078526501ac3bc7590e4961d60a781a0b0e7075c0ea81f8b0e30e640d1586f81660a125dbc563176d61b6b8a8abeb0d760d4549829315b961a6c318afb06ce2d8a303c7070c0d4e961b89244a3f718e48fd45338aaa4e94299559b8cc247f2accd5990ac6566aaccd5991455619e32986352e2161961b291508c1b1fe430646078c0e1a5c449927f0c1b22f4aa746078c1a181ac2bd85716ca0e0455c585fb0be61942b2855d173d61965ec855b1759618e1ae8359165d6186c308b2f06ca2a5ac30c36706d229a2682c15108cd32b66568d04b0bf28ec5178559144d61762ac8b46b0b7190c1b49710ad7b04ccb5e450b8a1a142c27083feb0b33ff486e83b52151615e1be837915c5615610982aab0a7162421097ceb0a315ccc1c584f8ade209ab51c6d5073a5a8ac26c5790e91612e099857ea6030c4c9805849827e451a928c56b24a1611e1ce98458daa1d1ac21d0fb02fa3952a9bc37b2a6d61061bd8334b07f15cc09a970aad735ae4513857514555ae60af857b2d7160ae160836d305560f672d81651f9960ee210812906f6156c3ff5839873a4502c1bc39d0af24502c1ac2a30536295ac19c1990e7e066ac18c0ed2fbf0434bef578b873e2a762bd9612877f5e2c1df4a9b9536174454e582f85265b3aa93c0832a4d60b61b896aeaa470c4ca91582b872a4d7ac14c6650b895e1e14d9786a5431d7c08692a0b02f1b4c3369816b04f0c4c595488d86f2220c440888d22d21f6c40597e6b04b191c2d85823873e15eca4e582185366082b8ac3132e29605e2bc9816b043195c33e581f807200dc2d8552386ca548ac06c3973019607606b91ecb0371544bd358198cda605e1cf874cb02b0e742bc81a094070dec1bc8a02b02710ac23358118b12196c2108878a7cf16249f352138d360b1c1c7921302864acc0a09210a6531b6c994580f8f2a20c2c06c133279d602e8c29802b0131894356521d85864872c03c6670b896016b6886ac892f5cbc24b84e4b007183434983348f070c5c3c18086b003078c18557f9882a5fe2bffd1bf05dd5ff6367831b0e015fee01a8154aff30334953d2a7010d4d861609360afef10543b957f5882a12ea3c1c7f10f050d461c98350afe7046cb4357f18d3e1c02bf7c6490b555fb620d8878afd7198c43c53c7a8a6046c9e357e98b9a3eb23e5c03d007e172a3d1c1e50f961e8abf3c29b0cae5f5ca21816307795e563289794889f107c22757e586fe4f2a953d2a7097516e632885d70d7e16e2a96d399247654b2bf1c16503555f86969809cafbf50d408157dda39a06aaa80c5d70d7e1b8a2d6c6490b594fee163839127f65402a96c3692a595da61c89768a78f10549e34833906619e2bedc6550cf15ece2c497b2a5230b2494856c389625b0abecc39928155f5e1bc823106715f56a3d8250afa7162432d8878afa3137c35657cf8cb6212a1efc02707be5d62be6c2cb00514bfe1168359049a4c1497f554daea619e4345954caf971b642e457c98a6e183c19c57b98caa5ee2be3c66f086218babe2c35925fd5f0eb9e8facaf83192cb8e57bf875e0ed47e057bd8cde128abddc0df2eed548e31c81c90bbe548c2ce868f25f55ee62588676aa4b5464a928676aa670d6ca99952aa3d747ac23357b7a9960552bdac37920d94f3632b87df10e221f49e69216af671b1c44957b18fbe21c41338679279b078c9e657af8ff646143ef880304ce0ee40f1830d06055eb633286d10b8d5eae09487feaf533ffc0be8e1a83e708dc0f981c4af4f19b41cd9140af4b12a420c8878af4710fc33e57a182da38ca012c0250295286e07b814a93eb286c1ad89f4af3f037c04a579d9f4a05d4791579b8c8a21e2bccc17d1c25394e1d98e5288730f2421c57979c2e05f47fc4e5382d205947294e499c92) (ReplayFast.packedGroup 6 0x2fe459686b72475498633092612476200c3419510a3932a5480f941515be0a4ccdf82ad1f320e443ac8fa8a03f407c09f8bd4a03f66fc54a901f17f655fc8e4837117e61d6c15194cf211160aece486d333414726abf901f23922fea727ce4f02ca3eea8e4d9bf152a2fcc15191c9165a0d9483696af0559472654a8bf3054666fcc1591c9055a186c83683690e4e2fe2abfd01f07222fea9afc1651ca9407e80f855d026628da80fd9d1271e2a545fc81370276407c1a4935f165a674c1b4957eb3a726dc4da86b517ca0bc40ea99d3005155fe54a8bf90c8666fc9ae535f952a2fe432199bf06d64d7a9c7ca9517f2190ccdf835706da2cb49afc6b726bb4e3cc88501f952a67445fc8643027604dc09389b7136a55fc014935f05822cb480f836b0d6e0f7c9ae8b86a6bf26dc4da8137027655fc014935f33a748c4b96c3e109e14d7ece88bf902664d7c51b501f97ca55fccdf8a95165a077c1b581c9203d4d7e9af8adf2afe2a54b96946d165967461b899cf8e5261dac88d23f0e621cbc9388ba90cc21b145f68adf24822efa981d14d108613442aa9911260566fece78adf282a67441b88133146e0e0c5fd875b337d16ee32d85bab3a3673cb578adeb39f26dc1bf8a37136a0e045fd86d524260b1c1bb813306aa4e849fb59cd8e3e4f0433c570988425c22ce5c217060166fe1bf99beb39315442ad96131751671e0388028afa31c44be859c5845a670e1ad8334b1ff1a54346868706ba5c361be970731fe5c3438c59c1870a66fe4538adeb37b00dc17749e38546278acddc41f22b13e367c683bcb37339340b28fb89113134409485388f5f0d8c44492792615060e094842103061ebc90f91690a721a5495153718d820fac32d9370a4774e6491d9260b36f0d5cb5751238b0e448ac72c70b31c947be3ef91eeb36b424c2cc9014b0ab03641399854ad5b0614b5659b386ba0ce2aaac6bd2aa95ca61c483632e215556b949554a6e317449b859b18ca61af445888af115221c4430914d0cf21b8c1d4958eb31b21c4cc659af84a6032c12658db81a603341284b4586ba2d12891c63f2245623609f988d26c148663299218a8831af4c6d94412aa966b61be9456b35719841c08730a3e747cc39859a984524562cd3d22b16b9515e398872f0c16515a24cc62d09320a3acd2c5733031668e11897eab343155c5df599f8fe20c5aa30c7cd0f865182ccec0d12d0d50d6076810d28694fbe383865f083621e43fd88bf27de0cd2ccdc63f10f166662e78a48b32f47cc98559958ca61cc2cc9c29504d1613ec278bd4b323173c8b258518aae4c32bbfd8510ae604d4bbf598f86ba5f5c93c960eb31b0ebc33c537988424de2a2ec6bd28ba636acc5c8b110e2588acc4c5d70b9e3022cc3c4310ade14facc2c6cd0e01660e1f097cc94375b5450d598181c60ad2cbfd41b296965f603b814ab2f7159491f597982ca39dacb6c5cd32d965de18986b30dc54de632f9378b2eb10c4c9959738af620dacb8c2a3249965be3629252b2db0c34cb5c6cf0e01632e09a925ab1630e74c5858718d7a1caa288c1bf060d138e36d85770cde02cc1cc98710342632c28881f103da65ac271850d00fa1aac1458895060965ae09180608a230e642bb87e10a225c5c1fa823b2f99632e059866f01ca038cc655969838e47e2cb3c4d70a421432cb2c44704955346364874ca3af07f48eb47a18f421f24a68596380ca026acb0c0390076036494a50c3875a430ac24d84932850d4611c813306a1657e2ab933eb2bb0334b10595b86da4ed29d5c23927556566268855325a11136208844cb2af103c209844cb2ab0f8c2795953838e17348fc595190e21feaca7c55326a9653627984db07c9652e0768774b293107c43c5947a3f258a42e3594586e61c9299bc389266d1eee0fe87bab1af163cc6b58538e12614ac6ec39731b90f7e32483deaf8f1c44be3574b87025d2a0bbc06d02ed159e0bc8566ac4b0314b1259078d8a641a9ebc71127ad6136369984ca427189c90953f38c7e4fca255c03b095558f60de963cb2870dc409f992b229165068cf806100761292b02c0312c094bee31f93f303924beaa8bc63f0ba24fcca8b9364b27f04543ba593d83f6079ac14c6d130514f162c393c4b27712bc23359398bae174459a59378c8e607ac9ac76d066964ce0599186b24b01b4c9253c583924f12a45c0ed291564c61188334a49b18dc926590b8dae642ac97c6dd30ed64b642d992b8c321c9ac94c35905b9649e1e383e4a7e345a490f93f0ab8f063cae3592582e21eb2c91c6530ced648632f979aa7274ad41f185cd272613aa966c11325994fc69f88538afdb1904bf6591f87ca13c2c8ec62108d1646e385822d0c7221e2aaac6b12aa96466430860cb22f532cbcf8433095164561e884f0b21b19bcc865731a9aa474299bd33722d65cc2c89d27f11861ff43b484d10aaa1cccc88c6090a71643e2eb91648f7706d43dd81ceb21b02cc144590b87f6144ac84c65f0ab21ccac83c65f0abe1ccac82c6d70cd2171ac81c09102620562c80c091085a119ac7fd7072e2149ce29e9272849f08a414a824ea7af16449eb58fda30a227aaa3c6692a8d63ee2eb8a32af2315bc2189791309d63dec7b8334b1f3637c45f58f7a4f21c72a92c5df2a4963d626594c0b1e718dc14a97a3049d))) (q (ReplayFast.packedGroup 6 0x54c280fc53117f218443258b87083e191c5f28587028a2d8454a822d17e618c4385865522b2220c80f8bbf2796644451b53cbb02e2b7c14a924ca03f18442988bf90c8e2f942c3864b170e05145b0870b152a08b45f98553104a0f9c1f5937d17d93d1e2c398ae8fc708c49e592f522a518463088a948ed7107c9878b8686532efc26883290ed205145b08129334214e2308c6110c0618242108ba9203e05145b0835b045a14c45fc8bf32b221dac51b8bed22a61fec3ea88712a92485c3f198228ed71b445f9866b203e05145b0835b045a564451b91530ff621c49e692172fd22b7a308c14516c20d6c2988bf90e1a3d1cc888a3730562fcc3fd86d5073a564430885870b12600c5f28bed06f25c1456f972f2286009c1e683c72e465d62308c6d5054618e40a28b61045a1c2c30898912ea61dac5f285cd0b9e2fb43328fad0b8e2b7c0f1837904cd64460a28b6106b608b42988bf906f6454c3fd982b90e21f540a28b6106b608b45f986393236552490b85873047071c2e691f917c93d1e0a28b6106b614c45fc870d0a56193c7a38be517e6195432b865130462ea456f8bed146e407c2c886d102525cec5968a1b06e60e6c7ab4f4797e614c45fc858f0c9e17fc0a28b6106b608b4386852b0caa1944c118ba917da28dc80f86d122a6286c3fd87d52a92071c8fc85cd0bde05145b0822d05460d6c80f91530ff61f541288083230a200c438853117f21c341de8681095e3d1c5c394dd23553d1e0a28b6102520ca43b484490a6a60ac0b68f47287a380ac48c70b045a0d6cc4858238caa195c3288ba915be608c5f6589190965d4c3e785cd32d25522c29c22d2a2318e4ba9488b8eda0cea298c9b7136a1fd42988b8711161adc35a8b2d17ca19241f1917109e2075426e923108520244234488b8fea1c544458adf0eb6229a199c4d10e165ecc199985291171fd4a888a372b222ea40a28b6106ba0de4445980b8e161c6445888a93016668aa88ca95028a2d841bd81290fea14c45c3835d045a190c9d687af0ff62f943ea9171038e55245f948b7916e0cea300c6910d0a1a2c34986008a6305145b0835d0a92190420f83290ed205145b08531146e04a429a853730561a1c34a8377270114c629885490c8205145b083290ed21a2435b86b5165a2f9454a822d2a222efccac8ba9203e0cd493f88b50e35544638786d309ae5c8a298c5490c8205145b0835d0e2a1c7445491850a621a542688bbf0af21b4cc0b989115be0ddcc9845318a92107c38a83290ed214c42a89511177e1b4c1ce9890aa230ca43b499592a21637651b98e9175155feb0899512f0d51be2c8858f0bf1113e3208549089d4f060a28b61045a4f043fd927f230a1f5443888c3100650745fd8bf306f60d6c1518639049a0ee40e3830d2f820dcc5c382eb32e21aaccc38ba8a83b05145b08389322215942b18ba922ea2efa9e0c14516c24d741bd93ad024e49b49c7c4d92a614d761b998769117190c54a4809a5be4fca3facbf317f605145b086350ca62a543ebc22d06c60df4196c7f5065a1a24a37432da3fa1a0c3fa4329865a2fe419487fd028a2d843ad835d152a08b419a837906fa4e3c56f432d828a2d84abf832d17f60ca43fe814516c20df419a835b15290cb61968b2d0ffa05145b087d7065f0cbc51b47d7828a2d841968b2d10122e1c325835917e6222c3eb95911752195454a822d0c725524b999217038e4f045f2480997e6222c4048a372b222ea4cb88a9490131ff40a28b61065a2cb4197c37b2a562a52196c32917e6222c3fe814516c22a54116835b066a407c5d4997128390ca63fe814516c20cbc194832d275a2a52197c14516c22024197980d0d262fcc38598dd17f61b541bd8379203e28dc56f8ba9334a19549ae8bd4b1bb20240a2837d16c16036c6e8bf290132fccc06880931bb18e454a580d828a2d84abfc22d152920264048a94aa2356445d4480991662fcc344942b17f205145b082b9165a0adc40487d7054655241dc81c7061a0dcc175542b8c6a1c62a0ed7c1170d4e3e4538bfaa6bb10843bc43cb8b960f2c1fe53298c8e1d6a8e4c58f0daa1c3c30d823b246254c435699832eb1407e0a28b6106f63a0eac88a369a5308740ed452f859a08f41aa4145a03e5054741838f265205141b88bf8828b2b7c8e48bfb0cc21c1c9948a9504523a0c80f99bf136e26d438a86430eaa3d8c694836d271e2cb42a8916f028a22c45ea852f10f14726741980d136e3a0c4da98dd17aa1c241cb8adf23922a541498229337e2cb49ae830d2b7e5644a238ba919b60ee440397eb0c722fca9aece83072e2b7c54a8293045266fc16395910daa2ea4181866303c6099c3ee876722de4e945fc53299d06407c91951c9952a3a0c1ab836506d22cb45fc980d30ed3a0e80f99bf152a505456f8e83034a47241c8941d279e0dc4a8851c9952a2b7c149901f337e2fec93082ad0eb22fe41b8942b20f20d945964e83a392407c1638e8306e25e22741ca95203e505456f8229058e28dccdf89b7136a2fe41b48e83165a0db49b09329283a2efc5fd87550cc2493c7ad88bf02c61f7c93d4e83952a0da4321901f282a2b7c1498229146e66fc35b916f116222d43ea87df101609341dc830d05ae3a0c5fd866126ba05b493d4e83858e0e4436a830303c609940b18e82aa23) (q (ReplayFast.packedGroup 6 0x163c2ca971a95eb32a4af08c9093bb27745b68af5167632c466094450eae0dbc9da54458b1e1644a22821d0bed33066588af5167627745b686a906da0baa658caf5167627745b6858f180e16446068615063605142e8984f0eb255b257ac2d115ea565c658858f180e2a940e48cc299630b4457a95970b1e301c4ee8b6d154a0d940e48cb506e21d5a57ac9dd16da2bd43ab82d10b1e301c2ca8aa503be0d940e4837119692bd64ee8b6d0b1e301c34d86a9288a1734c118303071a2bd497c8aa497bf608c18349dd99822774168983b0b1e301c31286a70b2a2a940ef81c9196232d468f8c8d029e31742a28c7f17be04a4aec4d1f845a0ae41da83ab326a4c6a660c9dd1676330468f944530570dcc3ab54458b1e301c2c88c0d0d3660aa68fcb3b13ba1aa4177858f0b2a34a2660c9dd0d520bb24eed83b0b1e301c2c88c0d1a3e2774148830d3076163c6038cc106362cec552930585721ae411681c926364c1416e52ef80065c82660c58f180e164460681450ba2613c1b9926493bb163c6038591181a4bbc4ee85f5028a174466049dd861a60ec2c78c0713ba276c30e86a70c4e1aa42ca859306362cec35c82b9154a1db411681c915ea0b743f291852a560cec1bb837b024e0a2c52580ad288933062c78c0730e2565c59d8cc103922a92c38c31b06e6613e3a998d6a5df60ec2c78c070b22303468fd2ef063605142e885f51a3d60ee1ad8aa4a5df163c603959716760d649778aa4b0571bf40a285d11a79608e2c78591042e17dac06c61d0c4e07b414458098b1e4c62c02cf871b0609147d457e18c86583a8fad1f524264c62bbfc0bf010d5d6e8509039048a3742b98c29b21515af62bc975aa633135ca1c51f580ae00e498c838f23ea0854b5e95ef06495bce14982a312491c76a16871ca2f70d7438d512faf9a45ea892d12f1ce211d489256a39cda11ec8905659a26644a423a8e76aa6b135c36d8512a83b1b4c26f898c8a8710c42a153f18cd6109c25653d78da6135c4c653cb8cbe61c29e0c3eb16b94d4633286d10f954cf62009932a51b1abc31a86530d7a4a3499e83a3074a5caa99ed28d0d5e18d432986bd2b1e5cfccc688bea51b18d435799b12c1d3e3614d8f8d304149f632199a8a4f700dcb2c4dff9bfe474c6fe4d919b2236ec17c8db090ff08a432183810cc21c1c2a4841f10fe22c44548879229a1a2cacd521d845249ea4c6c03f0a25262e4c6898b00513a0e9a8809c97f71b6c5fcc2c90d59108e211853897e71b3c4564be580ca5f825eac44908ee51ea5dfc1130f592ea621383dd31e12e1e0f198c896c322ec8b48adf86fa54aa54ac3710e4e28de30d9712936b450c946972e8edb58443b6973884d701343b988210f165bcc1f7426584d6182c132418386f6156c0c18421046204a4c1d85390766623c42447f58d8a644a3d7c39331c5184632198e68b7715249a145478842656499e84828a8719ac256433d8aaa1344c8993f1067a22ec30587328a631b142b18732865f1a2438c43298d8e16ea0a2c32917aa0cbc2a18bf9028a2d842989179024e2a549c28be515be1eba298c32909b22f52197c32917aa13642a18bf9028a2d845c386410a622cb4a7f88a9230a1fd41948bd52efe0cba298c531136a26dc1948bd5027204f4908854317f24e3c3fa453186522f5426c832917aa14c421a85448a630ca45ea85310a862fe43fa85470e6e26d44db85450ae31c4431284373009151e2a18bf90fea1b544da89b706522f5490e84d90e2260242a3454386522f540a28b610e16184459697c106e65c7454a8b872d6e186411693c117ca2fcc51b8587026a628c2b88543177e2ea42b986552f362fec45f920e8c232b7c54a980d0c222e1c0a28b612a560d7c3fd87d510e22fcc741973317c93a0e0a28b61045a0ca45ea842b0c960a8caa48251038e020c8fc84670b9a54d2308cadf0c22191454a4adf86522f540a28b6106f60df41bc8a3717f6620c56f4611952a0ca45ea814516c208b4a95835f0ff649fc43888c30c222fec5f9997117522fb6218856f10b518461948bd5028a2d84c43941d31b914c61948bd5028a2d842988a3717da18445fc9375152a2f9431f8e830d7254ac0e487fb25be167c80fc3d125c53a0e3088bf9328a2cb2308c7f506522f5480f8ba91d062b7c2988a370c22049c5f693cb0ff61f7c93e53cb828a2d8411899b2a4fb14c451b814516c208c45f6927d152949b63618732a3971a7429d8744a03f661c34e984e9d07229c3fa46119d0618445964e83828a2d841948bd51d0610ac5c386410a6228dc5f687f5114e4fb456f4e83865259bc5ea4bed828a2d841c499c117f51daeb9881548c232a54321814516c20d8c1168531146e0ca45ea876b09b218423b5c32917aa05145b089b7136a137c8ba91cb22f215145d485510ad62e1c21a843717f65b441c493d727de16245f6461186522f5493685410a8a10c4a9885848a6314c45968611328a2fe2308c7f506525a8c5ea453186522f5429896a317f514c61948bd5026a05145b0837d314615c45df8a95175254ac8b5990686532a545f9814516c208b41948bfb0a622fe431c875906b61daca9e43298a622fe4308864b170e107c80f8ba927960ca474153cba03e2ea4b398377028a2d842988bf90c22191c5f28bf3152a5cec596861509ae) (ReplayFast.packedGroup 6 0x54c6608cb72326343c1a98a64897b225404b861d0c4a189c354858f0b2226242538d2f18d626448dd843b029a054c6608d0f06a6175425e8bb316ba0d8c54145d5975e2a041b18b48897b00bc20a80c70b9e175408684bc9313187431286a70b221f6244ac0970c3a189435385911a561f668e985f9895256ac276409f8f025a5a020c8650bf22d1404f80411a6a102c1f38c6f0fb2349c0bd95d88fb331bc312861d012e129c35485910b2a1f6444b98c9112a33ec6588cbb05de0b5c58a48958b22262401c88948fb3025c67095c91a6a098e10680a280831a9c2c7859301ca0f9421d804128f6057c64c404199d630bc2058041183e03141068ceb182a028e086994a808333ac61780970fb2305c036817101460104614809c814733ac61580390146095cad38c1d0b6a098c6128c1702e201b404b869b0d4e1aa435085910f5a30b40c788dd264d1eb629684fd0f591f6667583e70d36187431286a7180a5a9c0c48187095a30b43a687d8814733ac60b817100da028c614c78b0f2a31f2602c0e51949027e1f3809f018203146148ceb1542307a04fc58f0b260f9421d83e7013e1dfc3c59697185203946758aa1183e3014050815f194b1a9c64cc1b11907048c2764c0584ae09746028c1c9853025c641409f8b1e164c1f2843b07ce025c30e8625013e057ca3d8c99185131f6a5a8c14813f1e542c783e7012e1a9c2ca809f000601940368c8319d6305c0a784ed182a51bc07f8d292b89027e04b83e718fa163c2c983e50876027c3c4877d010e320c64ccceb0f2a163c2c885f726ce08746108c1b2dc63052641c61d0c4a30a62538c290c4e1aa42c78595029a33040a98d2906a60bc46898c6f14ca32ea63ec58f0b260f9412b8c0518fa333412e8ce10442189430a846701ba0aaa63fc0e5232131f6072959503612d162c78593193e33ac1f28c190876019406080870efe1e54416d4b518b117e62fc8ca50bf2219431283e70c3a025c25784a71322189c354858f0b2a0534660815306a63464638946d0b1e16540ef8a65197917e631283e70c3a025c25784a7080e219431386a90b1e165441685f913220534660815306a6320c62b946d03be31fc532c2d915ee2c641b18a64945308243ba49918c4a163c30a859308ce0f922fccc7d0bf2031c60c806508924a9a2fcc6250c3a025c25784a7007218542ca859302a21c9c2fc89913362564c0978a2902fa05ec6538c9931ce32aa2fccc590c4a187404b84af094e031c2ca8593195617e4ac98b450a9252d4c0784ba8bf3189430e8097094e163c2c88053007a4b2c4c498c70de617e25a2c151192e260cb638b44b1cf1cfc2c1482d8b1e164c416843b07c920b61f38407018e12ec41692ad2d1e031c25d882f109e189430e8097095e129c09386250b1e18542c983e508ce152c09499d702a6639acebc6270d520d4c5a359d58c761ad49164787818e025c2c891d308da12ec41698e70f0d4ade69e94451a6d33ae2c7859319d51f663ec869b0d4e16448e98513256d34ce69984751a59674e37985f4b38f1a9c27652cb993e328c04b861d0c4a00fcce384a725963272ce8c47708f634aace4d4830109671e34d86a7007e143ace0d5b9028966fe37e8528ab73163c2c895b8b367043c0d559b18b2a164c01a99c6a443084c1399220a94f019c0658084a91f00bc1228085291e0014a53876eb3531e4ca5a59a180ca0212cc6c2752c39660e224808ca87f03bca1f596985b203f2a37c2230df251bac9ac2030edd644e088828cb223163c2c885f4b20f09d4156543f822a03f28bbc249287d079610081e49a1304c49084cf5a2ee48aa679ccf51a1233cac78c69b30461bf261bc165186d639e0b098e6a41719e4905942ab1cf05c461c5777845a63da550caa12eed6326c648d2ab18f631c64e58e388da474ac6ec0cb048a4892c64cd350b6a3332c63cc8f0b6a32a2c57cd3d19a216d46985891a592147ac47c21f2c2d621e0c59190b0e34fccc63952aac77163c2c8963ab09f057cc18583b82be57625efcbdf17f9603660c8c91048a3232b02c0d7232157869f98855115e45baad3c213244156962038774aadb631c2cd52c783da0892675c45b07c9330e2e88144996b032cb024bdfa58e2f625dac6510caa2ed24eec2b906c20b723ecc7d917be1d6418d89dd0b1e164465a4cc18c2a054c3934bdf8fb216442c78bdf0bea0c6c4ee8cb597d22fc4598977b15312f7e4ee858f0b222fa4ad38bf08fb31a6c3548bdf0fb130c66618ceb048a30c2608ccc31a060b5c63c4c05842e488259cc69b0d4e1aa43508187264d2a862c785912965297e328955e8fb3277434d8c050eb21a6c380852716721f6452f8aa12b3a32a406b869b0d5206c40c5830494bf1a6c38086a90a421a842c8932b16721f646088527196a297c15a8213060d297e673959d14be32a4c0695a5036132d607380e52b3a32a2608cc511a5e187431284a71a6a11d45d64b398b1e2fa2550c30305591f664ee8cc1182216442e78aa10fb20f44432c6a709e11f6631985912ada2ce435c83650392167c65a88650fb25cccacbc37116b955b635482ee98231d5c34d8c058b221bf469e8c050bbe173c6084c058b1e16446028c0aa88b19d467553b58eae1bf2181c69b0d5209d413983029983163c2ca81db0d521a6c10883069963))))) (q (q (q (ReplayFast.packedGroup 6 0x1aa42c884510192030c6178c1313224884cb08c27183a32c41778c210b6a306c16b8b2888a365fc43299c7009216442c984510f0e309c3c7d2870a4267023c3c59308a20104432861523761894024846708760d4cb4b9675338e21942c8878f13221e1c642478f988e56ac62747878b222644b788d2c8b27219430a91bb0c4a01242338aa10876010461783532d2e321c62896f1094759d469c44518816028c30a8865338e46ec312804908ce039c01c820f0412080c2288c21235a3072228c86523762a8421d9697196232bc9108c3a86a70324b1a8303a83659da024c35302a22194675804100721a9c354804908a2164a024c35302a2219467591bb087601040d2830318de315c2518c3502c626243c792ad106a1ec40d5804909761e1c23a8c6a931301040b188650b222624a2998e318d5128e432835302a200e435386a908a300ec03784508607037c43299c7008200e4251803b00de658490880eb2bd2057c18180b489470d4c0a884a2982f03bc0b195e88947010407695e902c230da1a9c0df0b2a163cb8d886519d6671c020803909460d4ccb092950b2600f40208865237610ec07694b52bd21e5c3cd81650f8220046268c3b187a3114aea83690a9d30462039254897b102c92a435390ca0104675835301a212f21a9c8650946010408a85950b1e5c6cae281010f2633ac2c884bd25ae0d4a25eccfb0762344a1a9c0412bae0d4c20a84bc8947010463392ed0082043c43299c719d631bc06f91bb087600e4cb09295186a00fc0b28c6b080e128a602d17d2bb52ece0fd858f0b2a076c6574baf81b266325a4d6a10edd2d169778086967303bc3ba4b1584462c0a541c61d0c4e16442ca821503f2469417c80e727152a0627d851a94cf10eca724a65882612ec94e851a9313058cb474897876a308244ac0cf0192307a42bc4fb107d1f663f783168b27034462544bd8b2216543b78caf19e6225c66c44a3986a31ac63784750f710d4e017803118b9022e67083b519f50106432808b0082671c06b8123036200ec01c80d72376189431386150b2a164c0c284a30fb2119c014931309950106045804110ca0d4c3538c8286a70d4c61a983b0361114607c921086a7163c2c984bc81170d4c02088650d4e30e40458aa1105a114444a84ec905b1bd4b1d445190ca010461c858f011616442fb8c931922316408b85930b1e0f9401d80390c4a18542ca8217043a323c646845108ce01bc01480eb01fa580c3cc408b905a215c04592210b222644c6386a70d5213b4cb0845105de2ca2045cceb105a3234353980d011613b242bcc9f10ae30640668c59195210544168c8d0412028a42bcc590b1e164c4c481170232324c651996107ca324457a8856931300ec2c98595007201bc0148c9f195220b464682091312034c6488c8d2442323c0da80eb00de035462c86a70d5203e40a894e1192e1e44cb44989995220b46468209193e105401d85930b2a00e4037802901d61dd462c482d995200ec01c86250c2a16542c9882d193e10544c48c93041e316465891bb022e324423380d300de00a407587749313163c2ca946a905b00ec01c86a701b620b410d8061024a13b2416c591132232742058ceb183200b42c78595192632c40ef91bf19220b4464780cb18b2045c080879332690d4e02083531955022e62c858f0b260f9421d8c19105a1e5c3c087c1011a022c0658005192253cccb08c92912b33ac550889518323244065858f0b260f9421d946f18b2324c08b808d0efe1e5408082d12b62114244ac58f0b2a34a4c0648578876327c654841501a6130442b8830897b12f41f245d5a88a34f225ec6250c2a0394abc44a38b2a164c01d806f13110d4e43280390d36189c35485910b2a164cce381232b5e0d4c44a80e519d6299429086fd250e132c0d885d500c212f4190815b26260dd4014835509462ce2532c89501ca048c9d481b118a61a6c3538591031a144c4c8c48f23a522568dd80390c4a185444a846693131f6401448958d4e1aa42ca859318a600ec0378029029a03e23ecc6a70d52061407c44a380761a9c35484bd01f10d4e8dd81230c3a189430a85910fb264441a984670a42037494384a72cf6128a3ecc58f0b2217d4a378aa119d6163c2c886dd0a424a1c2fb98f103f608743ec967d19a2340c35482ef112a34c46188c1109fa299a44ac11118e630b46728cbf05ae03b4a768cb48fb330d46098c41187e30ec08b96e305ae032ca0d948e8bab164401d803d188e314461e85b5135d0d4e30a91bb0c4a119c30e86270b1e164496b982318a651e4667818b050d010643280410baa0d4a350c6332a49175643285d50d4e13b42c8846d23a6674469980390c4a163c30a859307ca119c0a686a70d52189407c861508ce03742ca8593320200a4b34869b0d52063c95945f9821a522a25ec4bd03611756072846d09950d4e2c8846d23a6327423a8b44808321942c785910b2601041a98c9d23a60f9421d85d519d6122c60c8ca702fa51ea2eac59123a6025c30e86250d4e17e21a9c8650b1e164c1a98ceb07ca10ec2ea8c272d2e1dfc3ca94b518d5175667580e5012e00e42ea803f0d361a9c35486a1264d175601f8ca5097b04bc6844353812e219430e86250d4e16443ec8865097a025c312861d094e163c31386a90b2a26446358d29029a) (q (ReplayFast.packedGroup 6 0x134460a92f312820d44362805900ae015428587070e5622f444982b9305a2582617d937135130b64ca8555134524c61b88930985745bc38c8363126130a64a285df129526fe163940a86a30d444df4993932611a25a2c58725610d4601c805706a22d1426b8c28968b0d445a28057007213bc294981711b130a629484f286a319b43648abd18520e7cb64978b30321d3c4dc89a30aa200e4af78c2b12c20d446178c2d128130be11c805500b20b04bab82b503260a2a616c6b7132a0154265803500724d54616435186ae0d42615c055099600d401c8c2b185b118c4b94c2b8c8215248bd88a910864c344ca4c29968a2362613c74f114d309631a871a984305d470c4c1f9ef20b647d54c1d86ea057260dc6ab09e12d165a28c149833052cbfd4c1580ae00e4a8f4c1380722ece34e84f0968b1b245a2884d072a00e427984f10dee2ec63558304968b2584453874f157a4bcc1bd89a3137226c44a09863025218d435b82b927012af601c92e2954350bc7944a8384121044a6f4993884e132a4c4c36f2301248e05996e72e2d23464b2993712d9213e31d8643120d20b632197768bcb019406099c932c5142e2f28061109e1794030882d0a16248c46880b3002615444c481f708024cf42528427099926462c3884b0f9e4c6a4c4c0b30732004c01b85512e2e0a14113862d04720a4499e92492a763eb4b7285cd25e65aec4a0898911a624024c4d45b13352346059839900261544cba840103ee2342491c5e500c200e4286c4d709e1142e2f28061132214342a885e500c2004c41683991326262428591e307fe16447d68923112e594a4c9c9910bca01844c2855f132926462f2884f00c1143628689a28dcf4dac37349898db60c1418086ab03ee260e1ff85129303053cb8c875692473eb40fb86f9060114362ac89848a171b6c286850b0d565f62469d3f306be4bda468c2b5050920b62f28061105a236244bc6db057e5f42416c82d0bca01842a897a726a626fc2b28984912b0dcc432482d8bca018441689a290cb0afcc45482d8bca0184416884f8aa25e9c4df482d8aba23622f2c5512f4e17944e047c9807a1e8e355869d06151e3e01e803b0c5a188414743b7876e4b9ca0c45e58aa217943c787a3073255d43e489810aaa04d44c147c98abe265a3d1c7a311a6157c46847a38ac615944c0478f807e00f42a886db0a261aac26f830b07321a6e34d855d0aca260a34dc8d10ab223522f2c03f007a00ec2a8866f230e10c4b73828f073254d42f285630aba264a2f2c8d30aaa23522eec217295d05060a082cf2ead128e13982b288a300b4ade441d87060dec55e41038c865ca2045c2d71dd501263d1810280831144cd4804108a2045443299c7011633ac02488950d3610742e6802f0072163c2c884a3024a2a0c663876f081634c437b81450bca17745f0469b883a2194ce385910f1d128e0208451022a2194ce3808b19d6012444a841d005e1644251869b0a424a1c3e4820f076a1dbc2058cdc8f931144024804119aa33dc106840b29bd1a6ece0841c8bab102ca7144a38092010444b8c1e883b0104ce38049034a163c2c884a30baa674c20e45d589460104024959c8947010443299c7011633ac024889508a204548dd843b0d361a9c092946f185e128c1a983e7190e164c3d981ab02ca34f462886f72de2144c29445938efa1e4c5a2408b8092164c3e485d5011634d4673882d041633fa045c5d50092022c427820f041a3352045c5d5082a022a416c4a3080e20b22eac9230baa101cce381250c2a1f242c988652376189423384510072024c8d28bb3014517562ea87c90b266704251c451338e010469795ab0945248e2ea87c9338234d2427c593105b028c22845d5b38e1bdc69b859110ca671c29092870c2a1bdc09280490f9246ec3128467007217545f58093234a62ba3e4d9c7008206942c785910bea1bccad6408b8082012404545938092010406880cf19c111460248865338e01042c88c6108a24a1c29087c92c76164a3e4c865338e164422892870a420514adc8c7488a32194ce391bb087601046388c6b08a231bc0248c61019e101c3e484c1105e213c2a787150c2a18942338039076a0eb46318c6918f2049441686f70ea6024c39f91a517611f2602499c718c2163c2c8867518f2674c63a445180820124ce38c6108a231d4a378593876a318a228c865338e012463080390c3a189c2c8859318c60494541845118be036c2da8289186a097456d4593809231841da804088a3102c0248865338e31841068ceb182a010406791bb087600e40928451186a00ec94c821b18ba0914087922488a32194ce381250072469462f85b5182a012463091bb087618743138591012e5a5c12e82890efe248c3e4806129d2086c0da8c5c80932194ce391bb0072189430a804908ce039c550845118ea26246358593041e080c63191ad18bd2626024886508a2305430a91bb0c4a119c21d80410b22474c4c8846d186a1e1e0b2947a8b27010422888650b26318c08d8049182a03240168615237618942338aa118ea039c21d944f0efe0eacb4b967718d230d4cc68c568b2701040248865338e114460a80c9005a18548dd862508ce2a8463a80e7087600e4cb09295186a00fcb4b8c6b0efe043ca27445190ca671c30a91bb0c4a01242338aa10082) (ReplayFast.packedGroup 6 0x966432890d04b2244a130c4b11361097e01a80371ac636246cf82d704be09746c8425b90ca275c32089410d6e1c14331805500ae10ec2648441001a0d4405c8035006e00e465c902d1c46362404c844b11be4d0c45888a92fda63941308967072e409a12cc4b10c6e015402b843b0992250401b80390e0a1adc12c87190e2e096c225902d05b23bda12dc035006e358c16c8d8884b312c431b86630836015402b843b099211040068351017225040088059116222a441488710cfa19dc2e6825b08fe31241f398c3305209640fc8e2a84b712c431b803704be096c12e98c3199634946368cb905f20b5c67c492d852a5cda48bd0151daa0b6483c405780ae110622089db10ca27841a8892d12823f1c45888712c46173401b8039122e16bc4e7491788820d44496886513c23f1c45887d52e72245a02bc94513be015a4a2c05706a25bcc486405780ae236643289b880af25041a8836700ae1b244d886351f8e22d440588d907720c3448e93ed120e258246cc0570d920ddc54e8351123a0dfc46c405792820d4402a80590566219402b8325028a0c4c3ad906a920f0e44a1348ef80ca4b1244ad52b03924614935486586a2015402c82b306a22254b798865120e00d401b90791b52092480a4895921a241c01b835111d2219414d90791daa405416c994511dd21964838895326e1c541a8805700aa01643a788650bfa0acc19289451222266c47488ef121a0c4c14d85df20d12516c9b88950e9e241c432803706a2015402c82b32de625144e396a5129d25164838059112a1d3cc9b85fd06a2015415988652de6251402b83252f2630a24a2c035006e404c6d3824920ed241e4838c14926f091480e490786e22254364874f120e0e74498c7470c264a12483c05700aa06c4007800d157a3062468c6b927b9022e04590b705b23b8a44ac441326e273c48b890711a2072444a8954920f110448b9937139e0d44496837306e225543b6897091a311041a8892d122e0a4c970803720160d94432895488cb16648044441920e4bcc480899f088208c4193894505362544c9b86610c720d6cb06953d0f9e220420c9767304210fc2578465182625da232c0350072192c2324441920e4bcc480844106ca2502220c9450c72267c114829b06a2015402c82b312a219843838035006e00e4468900b1b2e41bc66b893103921664ba98419088224dc3258468926330bc4a848d192a22654498894b06e22342498c93112a1252e4a28639133e08a414d835100aa016415989510cc21c1c01a803700724be40e48991336a361480684190e3e11042348972928b0d4402a805905662544c9b899f0cc21c1c01a80370072270c4a289671312252c4868365045218fc97c81c92de666d46c2900d2016264438f8441083211a44bd494592a264dc4e1899f128a252c3b6890c928b4bcc483c951028a241c4a2889518592516483814512a2267c48698651312252a483c14512a264dc4cf89952e9626b4468890730ca26244a249ad933e0514ba58951326e5c544d64c378c660e043309267241248aa616c6bd133e259c4a58c2b06be24324a8c95106a2015401b8059186e0acc6169014986f26544eb89df8536267a4a8c99513ae267c14d899513be4bcc4a88913185a26544eb899f0cc21c1c1a88055006a00e402c82290c72072415789cb212636a46748c35128e220c4bf844122b1277e4ca89df0d7a26544eb899f0cc25d2cc3d89cb117e21c461ac0370072607c2d786312e9930c6224908c985b1ca43ab4c2b857251c2609c99f0452198449b895726360e1c39687ce935b22544a249a385ae3b524cfc3511239022e169808a8b5b00dc01c85ac932b30544cf8039136257bc27884d9185a265490089a2933f25cc01c899f0aa24e7c61695ef1829267e01c803508c612bc4d88635182a57bc4d699230b9a267a4d6c9b1110245344cad96f1329267e01c805513620d4402c803508c6132c2138469055e184c01b91711826267c4d485e10b9e178c4d685c52342362c8088eb516c3032c051499f93621c5439480551352173c2cc89ad0b8a468401c87572235267628a9154865b0d8c196499b922664dc4834947806e00e432485b092774a5c39848fb8ca619e2395c5cd0a17194c90b4351982a0d4401c8c312bde23ec4cf86c50e5624ec4898c1525e6254402c805700aa142c1a88729006e2d840e4896d282a0e34099813f11ca16041c19028927723ec1a88039182a57bc4cf86c50e5622fc43880371396275c2d785b10ca6173431886790546244a395c05900ae015428583510e56194c4eb48fb80723054af7893b121a18d447d92f3128e1c6435b8940928f0d5cb57943a92131b3c7d681f70df20c1a47dc05900ae01542858351115245349388909128e65bc47d494780b2015c02a850b06a22674362872f06ee0df44df89669277305401c95ef00b2015c02a850b06a224ec4a392711359251e01c8c152bde24ec9798351006e22fc45d88710ece45bc4a38659133625142d785cd242e252a4cdc643182a4bcc35a930b336e30aa49dc643182a4bcc02c805700aa142c1a896bb1f5a173449d88bf11761d9c8b7894b128a194c35a974f261524ee4cd95e1129665bc49d499b938665bc4cd4c31985e305401c95ef132a305455e858725e60d444a089a30d7230c432989b09863))) (q (ReplayFast.packedGroup 6 0x269e30798f2933f0e14bf3499b8c7255124cac6b331a526461ac9732931f0ae4c94498b8e0e64824c4c6b925f52616358955092ff1c24bf5497b8d66548a4bbc6392a9125ce358974292e31af4b9f46258d7a5d0203fc62500fd25b6019964092d718dcb614967801a08849524965ac5e4abc427400f888e5bac3bf8087000e003a4aac0d118211e360be810d01da13f43c695c0929f27d41ae836913cd05b60b68fd32002060470e416d82da44440b58e7682db05bc0b68e6092371d9c8b482b929fe181419a48b98d8a5c32313c2c9073a07c448645ad801a484c91b81332aae14bc918438b8c4e0d52081c9b30b5a27041c5803f007612942c088db0862129c333864f0c465bb448d8997123e26bc362910311761d9c45c89bb0c6a1c641ab894f12c6040c48148b9932e440c45f92df0d8a25544d589512d6e250c1ab8c2b1171255680f9508929f04fc8a4491b8b5a27041c5803f007612942c08431094e187431196ed1252247c4a789bb0d5e1adc4db891b1285253e34486830e4e0d5ca3888b9b286258a399ce7302ca3ff21c5c9550b5a270446d8975136645d44d2803b007e24a425285510ca60e2c33796ed0f1e0ddc45c89af0d861ccc8a584d71376253c4b0c759250922e636b87ca871745d44d2803d123e0e2c91489ae87170e2c31b8653083e1c1c2c488b9117e21e4114890292af0dc4b5b49558b5a00fc01d8427094e199c494846107a25bb44e084a50aa2236c4d9891f135e0e2c45c88bf25be0144027805309ae491c4a7929f2a3205124a5c759128f135c29084ec928b00fc3668521240d24a63098619094d16b62d689c0924b03b408694ea8b5b251446d8987124a161426f894712ea24a44d5894f028a1af4c5d88bd10c216b428a894b137625448aa894292a3191cb8e494b8a2a1af4c5d88bd10c222fc26f865f007e00f4357894b0dca1734b7b89af0b120c4c4a1988d12c6637c48145ad89be00fc2d6494f807e1484366850e9253159400d859707ca24a49c8494b8d7a554cc5d494789be261c01f85ad00a2014c027842b248e4a7c46d8565125314542908145288226ca492c8db0aca24944a389411251251e2b2804f002a00ec0b28e69273e25d422480951a9925162c189c10d36236c4d2898723b610844a0892902ce48fc45d921f02ca269446d8017002a00ec0b08e050a72052c26784d12872265a4a0c051009e06c2494c03f00763fbc70c84751fc9249601f803b224924764f889eb07d627b248dc2bf17e5244e250849b0c5d004e006803f07fa48bc0094911ab7e06c2486c6d50615240623388f581b6132a46fc2bf11bd23a612394a691cb0034b3848df8db655aa46cc02d169121ae0618c168dbf3c5c79086df1dc920466da8ddb0dbe37523c6c78d1022027400383ec90cb0f0c20283d8909f05b40d54763805a03043b14717891e02da33bc0c901a237422d6c6db0a1d14de02e85fa88871b0432a83eb0bae16dc435847c88830c049f2830486a31bb407b42db805e00b46aa42bd86360b1cbff8fc485771954438882909624e52157c41b0caa11f214bc077234509861af822d0572072435c863f116222bc45492df0faa1fa48c29163049a66bc4ee82e10676104410581171671096e35c835f045a234c97d83a930e10966116835b3081047608e8fd307523ee208ec3b5218503f606d93be80b300c4a114057847602c4040405589622d1a01cc5cd0b9e1bec3658b5c806f1ff493f8769116a14dc301871a806b0034030929504421bf2015c00d01ce5b5c94a86fc80270ff428184010b7a12a2008c00d05da543c3559268801f00cc223840d26ed00364cf800d001e004447a400d8022003400992f31221004e00988d9006e00e431885b1109d004e46c86af06f20d741188011001a0b4401a802b006e583ccc788af115222d402a8861230a202c14c8297066a0adc34782bb057a66f418683bb0dc61b9420b811d24aa1dc43b787970f861df407e81cb2b9a355a008c8d906d2003c006801300220de44b2930b25e622c44b588712e92259a02ac00d115222d48c2880b066a0ee415b830d3379004e00983790021004e01b80390b5e17344a38229052623641b48643001e1c144b389570cae30d4aaf88830d0a1d9c3e8927d08861c6a008c00d052623641b4864300221c6445a82bf101656a4cde4011801a236435792f30289003e97e800d90ca0d4402a800d002600dc02c894100ae02e422082590566096c2e6800f1252275c4c7897f0b5a0a6c4e589130b9e07243b689d31c3e25b4c14809907fa5af4472400f84b225cc4808351123a1c1412d85cd0b5a213c4a0836b001e5c9c4d4400f8452096c2e685ad06a2015402c82b30882003402b80b91282003c0088013006e262c4e186632de607244c88e1f084202644d3983f11bd096e12c8941006e096c130897b121a4be48b889c284c3096c12c894110ca00dc12f897f12264be48b889ca84bf662c7e3425b86a2015c4a088651252249448d86b70caa557c474425980ae261412c8351124a19544a0886512521adc258969111d1096612c826100aa0d4402c82af00ae10ec264800d0172250401a82db052a096c122825f1a950b6e322822900aa0d4402c82af0cc6106c02b843b09922504432803719c63b2c8078cdf05b60b648ac979b110622c433e871913ad) (q (ReplayFast.packedGroup 6 0x24de49b906aa03b409c83d906b203a0814806507ba01a40a6103820b2029409e78d8df51d1611240b889e8a03f112423a94f4a0231034007500d814652d420687972232398c3c0969a9fcb35a46d48db51b86082c20680a29f8b37d47838f1f08f63eae7728df532263a2a7bcc3dd00513cbe2fa91d32ed93c061f085ae865f0d8c1168643065e0cd275dc129108646149de91529d6b164436c952e91cb048407288e4865b08b41964e6987524c6a715c03b0019388e060878c9c331bc4b1e84849c0b1bc42424e03af4e1d626eac1bb03b1366e30f8629094d05de23a817729e20fba6cbc07700fa0a2a6c8c0c91b22102c208841520fa41ec83f83c72c8a3b14b3a90849b23537c7624d8b805e570a69ec5a5228a58c269cc0d7031a57dc24f976e9a6f09ccaf54d3581a205a422489dd0f621ecc3ce877d292a56ca699c0ed2b6534c61fe938709b613ba28ec4fb01da1472486c2c707362432697c705279122e615c83590d6e22e244fc37906b2227a476d4730cea23b2696cdf902ca3c8a433c58705721c2c3638867194534ae8b585309a4f3cbc0b081651c0534960e085ca99d733ac5464d1f8826147a68cc0d900c1344e6898d6301963b2a689c0cd01a6356a5dbcbb714762f0c2ab8bd89a1f343c6b180d11aa9343e06680c91d3934262d2953e9a0700f41804cd18cce334267dd16b332933e601e821700c133de0de81de99e70ae444ac35f11292b2632b86550ca22b22675c5551509339e30c8613007600fc2564ce59646155458d4bb799ca2edc5174ce58aba62e2671cadd09622b1a670c4b114fd218e468886322c520ce41985b699bf2d7c02ac055167d33767a68f6d0cea3dca4d8ce6d1362374266cc63f26b1334636585ed328d333695d92b8999700641204cc78ab229fa660c1651c0932fe77982d721810dbe13f93210c5d0b06160836f2f1132f621a8437005132ee36e875899730b0c0ed4cb798320bc265ac31b0df932c60a78724995f56247144cab8722522219cc231070e0ce2654c5732991329e15c83590669329636499a484b70ae412d4ca38b9e4fca27bc6c123e221849f385b709ee1b82175c6b110aa21842ce86e3038e0c341754c9f8ca608b4151837d06b658345e4947511025e8a64ec6c9251217dc37e4c99843a088c17745ad871e16b264bc40f07b1324e15c8b4498fb07dc63e4c8f86fa47f48b59418991b14840a24c8785d207625e5c0ed2bb92b3e01680cb24a92a1e06b95f09503044c2048a80949318dc43897a310f128b60669676904b16241f5882492370d8448d47a189be15a4c854265845a646c3fd8338833f0a8c1498ac08137163c35640498d8a1b0c02491f501364e945e5409b8d861b1402491f5071e1e8404d82c70d761a0c5439399116222a445a87df229a202c5169415159e198491d82930e620694132819e945b04cc02447a186d22a1a04dc6c50d8601248fa838123be2b3a024c6bd0d8a1b0c52486c50d86251c516400383fe1e843c5809b000600140244c85831e4a0a641c0c125a626c263ec667289a0fdc0598399051e08ec62297d898f313445a24c758d9617b437e4c738d2a0cda55dcabb169649045a84c718cb249b25e4c22d0ca60a8cc4d9766949329248fa8bc898d70de463545bb883e16ec2a4956298df135cc854c6d8d1250aa635c35d301531a6911830098cf1b6ccb3498fa2fa599244fc3bd25ce227a3f1cc110d59180635c81c90fc6272c4c783ad30fa1f92133c60104621c1431a865705361c6c45888a9116a1f7c4388879230a202c134826730425e1cbeb899f077a0ee4063847104064f1a62fc09329b9099604b83b904ca0c340f1830698bb1c24ca449059d7616d4780424f8c72093a125c02d00620a8c125457189ca15c2479c2cf182523b68b29215241d167e018802f11da241447986b9057263442cf4c59845a0ae40168031005e2b7c1be87fb0ff21f543f4825305c21a0cb83459f806200cc35c859e849f00b4018824e89ff575416c87c10f2e26e223ec6c707d6196c2a9842109a213fc23e400d801a4a6262bc00d239115c6006857098a70034b874c51801a44ba627c00d24b1138e00684e2989b0034c244c4b801a6502624c00d2435311e0069272988b0034be64c41801a5d1261fc00d242530f6006978098770034ba34c39801a5b420a3c00d028d30d6006957298630034ac94c2f801a5592616c00d274130a6006950c983300349344c17801a4c8a18fc00d063d30560069146982700349174429801a10a2608c00d24612fee00691a4975300348cf4029801a00a2030c00d00c1215e0898856957b2af45a4909b088e423a5a4c44b18612af66d18d9f088a366a532c70f313927d6a6a84cc93e347cca1549ed8cda19940fc49eb801a4a024f0c17b25d1277e08984fb08ea29924cdc6571335244609089108b2703242c949dd819266ca3f1c35b1a3d151e2a98546867b1b1419e4385870a1f8a4edc03123ad275e358937093a71c24cd149918c7e2642157c4b1055d273e38993aa91a708b446949cb86be4c124e3c6b713b9270e06b9886879718841e549bf8b2a2fea24cc66f09311896358862493730434080471781b61c5a02bc43300ad26de1b497e089a70e344df442389a6108a270c4e11751150e2b7854293630304cb149ad830a55da4d4c56b2839) (ReplayFast.packedGroup 6 0x57caf18e50994337040bc880d022e0b4408087970f020bfc33a829109da3bf435582ed02a6053c6e88ca119b937060bc880d022e0b4408087970f021e4495680e50022054c7f6919b0246133426581b1087611b40af82a305360a9c1d4808d014237040c58d50a33705e407282ff0ce219d427694c509e61c0435583d1099a0bbc26592b5237e58dc350c2a3151e173c3508a9e9fdb05e475fc01106e6039477e875b0eae048c36484cb036215ecc0c98349943032c15195ca82f3203408b82d102021e5c3e08781076a0bfc33a80411d7e466c7f68ca11dfa05e40ae8d7b06e6032c3ad87570d920a8c042808d0002112c7bf8fd71f7b13a4c4a41798cea3fb48cd811705a204043cd88010f221ea474583730eae0ea47e4873f02f23fba77ec4ed298a1c04355875b06e60bb275fc80d022e0b44080879110320ed417f8f3d06e63afc15382d1022e04043cb8efd1f7a13a4168811702021e5c3c0820d0546411c042808d00ca10ec56784cd0822036c70950479aee3f7e20880a29f7b045c16881010f2e1e048d68d830546021404680650876387406d84cc9f2717840e84efd841a5314380875b1b063fdc20b8ace9d7f3cf41b980411f9e038427886a30d561a7426d84d7099a132c17792b508da475c8df87571f26140c7ef961f1fd105e60a88f2d01de14b42a5843b299638540bc90469d170ebc7de4c5b8efa5332406c2a718b6010417f867523c60dcc0a9814f1d163c2c7888d631d0e1d6c3ab80670d921c044a395310d56136c27482ef1dee1044225964b0efe20341eb83db0786165c77e91bf0a053a2e62d91e3029e054c17f820d01ca47cc6b48e8b005a019c90786ab0d3a135c17786fd27523c5c266811f082e10ec95a8087237e1df4c9a8ebea41f00b407284ed0246133426581b1087611b40af808728f61dfc6fa848f1e0e0444a2751f398b603948f183730eb61d5c36487010a4e06c4ac884caa3c7316c17f867500220ebc77451bbaf825adc64d401185da1aac276812309e21a7c0728fcf03621334265815b030e06240989719153a00443ab898d337d316e15383b505fe3a9c33a8e9d1e7a0dcc3ab875b0d921c0462d8ea1008208348dd86ab09d20bbc74c841123ae3554225811123b70a8c91251d781c2133426592b5012219acb4a81bb1822472602981daa3770ed417f8ea70cea3a7479e8373235b1d5c85bc0412a61412e16284f100821164b6a8c189e7b0bb43558c889bd32fb40a54dbf82ce37a2644c15d1f9e13c217fc2ff19120dcc6df8fb71dc6033c87183ad21821d5c39f967521bd36fe644837305fe0b441058111076a400c75294b50f321fc43ad86dd062d34060b28c8299130bfc6448fb719ff0ecc85b4c8985fe5efa3f1c75b0eb25aa439343e9807e05740ab86ab00e213c41e38c3885ff0b4417f8ee327d2054c0a78db31ea6436c06580ef01fe1e5c3c0967708761124b6990d485ff0fa401e82d104160afc17782ed03720dcc0a9814f00820a8c15383a91a0252d407680a30f2e53b43c086dd19fe0bfc6df90c32b96018c64487e29b7f1d6c6ed4d019a02359c7448f191e421dec78e873f0ead1dee079877a9a030ea47794cff9b7e529c7b046e1907613b22dbd6b7237d0fa61f48d0119fe0afc46f83070d3a1b3c9d484ec87d30a4481f82d1022246b4a5a80ed0f221e643ce87c50fe20a8c14d82a707520ebc0518f3d020e0c5c0f586c707d2145c32885b7113a21b445086e10d5e0afc18382ed0daa0dcc5534f3da096054c0a78d931e7a019c86151ad857e0c1c17686cf0daa0dcc3a98f20a34b52f407f51a38efe1e5407f519f81463a92614c4291851464e08a8b38a30345143bf4ce599ca2cc28bed49b0a5145ee95e94332969454e387870d0ead411e036812c9f7f1114b044fb59f6a3e941d78fbea0870ebc74a503fa08640fc10681ff208d40fe821903f040641a2821c201041e082c8215049a09207fc8354f8b8406083c7c54f919f2208047db514b8c5e14f450d51498202451ea4b886484d711d4203826aa28b083cbfb50d3a0ce434c33a90dea25f177cc385125a2865cbc9c380272eb11b9e357836706261b9cb074f29883e5eaa6fdcf2902ca37ea88cc17302c22a82001c25d0005445e37e8307296606e42d84f3182c230823c6c47b0f193086798817118413cc66fb817d1e614446087810d1d2102ee0c580baa20746440d881230dfd430ecbf8084a11f045c3ba507b9dba3ba41d78eca9c4705c4aec4cb188f6388a223d07b088e375c2228dc2888f111c2249118926f1d3c364870d196224dc090928526ea1c9430986150c32186c0a987472052270c0d88081328a017402782f503c21ab417c81c5182141ee88b8dd1089644c2814c745031e1d1a813ce3f08ea426280ed65908ee11cc7334937996224dc3a786c90dfe048c658928526ea184c30c864b324e1d143a3966f262e063c0d8857f01ca035c4944cb18e9e32c249bc74f0d9224dc4984fe59bea11d478349378e9e1b2437f8123250a4dd439286130c961d140c78c850362054c1b9805d01ca078449b91171ba240e4788975b21ae44c416b844b14c524de3a79375250a1b2437f81230c261d140c781b100ba1c941b981e101ae02fc0a98c850c963f9480e89372052409c122900d1d71409e3a7893720523b5484981172021)))) (q (q (ReplayFast.packedGroup 6 0x133421d8ddb207a09149ef431992020004097837308a60c8c0928f6508da0ba418c80cf1d7237d46b4816500ca091441f4901819e0004097837308a60c8c0928f6508da0b8c17482d101c205447e78041099a2fec2788eaf08761a7426d84d70a0614a41908e2b1202045408087910f2e4ab47ac80cf15e524060678c77041a240263bc0cf1d6e3be4782810f040a25b2477c12506330c647154857848a2a3a191c453000204bc17482d11df60c8c05f80db0986215c4778d65021a04043cb8d4309e633f42cb992691df0b6c7468e9f1aaa3a946ef8209048a105c08988ee90af31dc16884530646130c06d80bf025e3beca85800105d20db427684f302aa136c26e83e50b2e215a63bc001025e0ba4229846d1df60c8c06d8c77041a043c26180bf06e60b4427684f309b60f942cb8c891ad23c5c75c802d082e0914a244af395e6332e14d80a11cf10c8e0008453025e3beca8582e906da0dcc16884cd084e13b402094c509e6055435184590646332c783810d02021e5c6b28ff71f0e360c06595fe9acb36040658d649e0f133421386a306464ad421d82d122293c0e95e913909f644aa665c4dd099a109c21d846d1d4e3c0c03b96f1091e052cc99983486471d5c3ad866b06420c8c3178a1b2daa0184bc58cca9e0735a43c38df49df73f3c2794d7d818a032c6a04cfd9aca083405184171afa58fc7c04c77819e359c75b8df319fa09140b2883fb3925992229c001025e0b8c174837305221314a3e843b08a6049471584cb017e03847b2883f18ee60146c18f371c3931de168811502021e443ce8c77219613d4083c0ed020d31de168811502021e4c3d987971eca02fc63b8def805e083425e9255206a371c2f0963e98ef3d444ee8dda907f3d9463b883f1d4d31de02090cb09ae251c284875b18f61ab241fc0bf024a010441f820d12021d6c2948c7b11bd240637b86f11e0e31ec242810f12da3bea41fc12518ee3c1475b883f021e4714102896d0a52381477c483f9ace3c1475b8df31e3a091423d8a7e88a7131495a843b000204bc17482d109da13cc26b8fcf08a611649c384cb120202fc7fa8001017e0ba441f8e8d1d3e35547528209048a105c0899224907f0004a8584ed09ae13cc9c3815505d23fb405f804f09ae20fc2bf857d0262304431398349acb3e146c08205048a52840514d43821a00bc10684bd1e7a3f8a42bc1152336040415182a502be1e5c0a587810f82018c0e8808502ca350a41fc10f1b9a083441f8d651e2637bc56791ac907f46a40168857107e13e478151ad8f6e213a8d4cd571ac200c442b519b822a5f7408051938816028a88ac0cf022a432408082a30f2e376c3c093dea1974e1c1fe83cd879a13c27facff5219308341518a8f0bc2028a7fad0cb1f0a3f9c7fa82052191432e08a810105460a943cb878127be37166e98dc52193102405140b9b03202e27f6cea51e2a359c7828eb7019e043c016840909f6081441f4fbda36a028a7b4c2a3151d3d9637b875a9eb3083492a84bd082244527a8c1651cf13cf620b80a29e6f01948614eff987200a40dc82f09b9b105c2058efe99fb37cc0328d66996f46a47fa8fe70812467a644d7fd0eb504be0008c890242039441d815b19fa2fec2669191030e0624098812f1b9a135c79b8053043632da79bcba90fc13afe8be8f209b9b500c9d44cfd81ca048467e84ec9b970a8c14d88ea907703940908dcb099a3f3c95a84f10d560bc4a36821b003220ea6e5c4ed09e61aac178821b1b835934b4e498181ca46446e08fcf099a132c0ad97c11302061c0c4875b0cd653426e0c4f309e21bdc26b93a8991300040ae80e107d204946448cfd899a1aac95a82f128da086c00c8060901b400c1d990fc87d305740ab80712d3a13ca17fc7812976052a000c00105fe19d41688041101a434486b8cfd1dba3bf41f493e906e6054c0a787570eb636c47a886c9019603bc03380ff0f2e1e04042964b048a43147de901687d30bfc33a8001101a3b7401790d7041a0a441688fb12666045408087970f261ecc25e90cb07d20dcc3ab81ab2cea059c85e873f21a50fa61f482ec901b0004168880d01ca3704772801102a6053c6da8f55019603bc03380ff0f2e1e04043843b0999370675f880d80020bfc10682d11e7a20347dc8ee5019e045408087970f020a8c6e08db527be021421d8065099a036c7264dc19f9e05448648f550822464a6dbc11502021e4c01780cf041a105c3b7480d80023cf41b987571dfa1d6c3878ca102aa0bfc6dd8dc10546203410682d1306a240c54b8a8d0cda372c7d98db70a921aac8258a749b9700bc08a81010f2e49542ec8fad152137061518e93075a3b6439f8ee102d260d41cf89ee9b6f01043ab870f0eb61b246db4dbb80821c3c36480f709b222b409e9987098a132c0278c189b6f12146b6cfdf1f5d328638780411f9e13c435591d705dd203606780cb1ae505e633a82911ba243cc4748cdc800305e4406811705a204043cb87c10f021e4495682ff0cea0a446e08ca102460a8c14d82a707520ebc7ac8db706e6053c0008cdd2b963742000c04105a2454c3ad87570d9235b404694a7010a3da4000844b1e6e3ef47b24d6d9b76372c6b6873f2cae37342968a8c9b6f056c8728db7030e02140d88065286d3d660a9814d01ba43947ac81b10316) (q (ReplayFast.packedGroup 6 0x13b427986ab29520bc214fc2bf05dd074616286ab012230620bcc5fb26a20182004ca5d240a3da2002c6f30eb5000614882d100020024002829f19ba074418c86751e22374407780cb01fe1e5c3c081792b960ba4bad431985a2376c79080cb01de03fc3cb87812b9623a4122903d05d243f20e8c009000a0a4414f8cdd0002074409082d102a6037418c8675041a3c4401780ef01fe1e5c3e0810d106a086c5d4883d224120d68798f11106a40e218cc1d101ba054c004800505220a7c66e800102420b4479080ef01fe1e5c3e0913501a6221c10d8ba92256101c05181ff0631221e87e8f21207a20d612195d506332fec82c429f86320744000815301ba0a7c0e88835000120f615384bc906b054c06e84ed0d560bc410d89db101b5f04b5b96f88de3010435643198002001463b815a85ff3d94276429f8dee1d6cbe096b7012a007ca3686ab237613c2002c00103a20484004814f029a001414f8675041a3c446e890f30196091c05190c30816178403291212c7e39b401f831920710a7e1688ddb1e42032c89a913b21fa1124123808d0efe1e544dc400583a205340a780010012001433a829f05fe3d9437880bf018a032c8c881851a951bc6b5b90c885ff0a7c002867503a205340a7800909da531427984db09ba135c153820d05fe52d40518797082e102c3c08dc9223a021401f963900c63bfa17fc20d0146105c87782471b910a7e002820d0cea0744000814d029e00241488ee91e16358c123829f0dee3d943ac97c12d6e2a3c2ef85cf14f22a7c2259829324e3bda14fc14d1ac600b46898f09082e5bd43bf808500ca37b40c29604800b0744000800905fe0014069829f1eca5f0415182a5014612dc53a429f800200240e8800501a60bfc0a6814f05a213b44dc84db09ba1e5c3c080ed053e1bc46e982a52c411bc606990c3011a018c22484b70de2028c0ff9056853f034c14f96211ba6091c87a400585fe05340a7812105a2373c87880cb048e52d48618797000a01943e088871cd640dc01d831981ae086c03042ff829a053c1488d131ace3c647758f0f048e1124046877f0f0a20f441a880105fe3d9438a854e85ff13b42798f1509ae044c209851b097613ec23693871e09074600482ff05220c6466e919d019e0004168880d0cea0834788943f0f2e1f0448082e92072028c2f082a303a1240600482ff233a0c64480880d852233748ce80cf05a23c84a1f87930f66563218cc00905fe4674067800105220b4465b880d0cea08347888dd1022a04043cb87c102ba0ba481c975b06320742406d19d05a220341748c8a996f002417f81511019322e0678ddb1e42045415182a51b16528481e480d901a46723dfc3730eb50bfe3df82ff0002322c0ab47bf8f7e0bfc000815d19170dcc7b24c8991be14a2619c21b05e11efe020807105fe000437b875b22a65f0404a88df29a90bfe3df950b00120b44276815d02aa13741b68c8b233a32240678ddb1e4230cc4dc815f0f2e0a8c17f4c8b80021efc0ae8c7786e6276a406c80d120319d41d990f28f7f00243df8291120233748ce82d118ee322633a8f111b6e44b263bc1611867033c8cd8f2092031efc48049db86361d6a480c15711df0dcc64447bf82a201c427684db09ba1bc43df867509da135ca6284f32c72002447789008f7f002419184ed09ae5314279963905a21efa477c8ef041a033c1d98f3d21dd240674e83b31dd123be7f091c11fd603b442bc4fb2bf120fe0c9997c8f7f32dc3df802f137204543cb82a5076643c44aa90ea8f7f0ecc77546f1807a3bfa191c0cf01a63fc2097cea5075a3bca004c00105220b44097837305d2002409080e502a6053c02083231eca2fec266843b107e1efc37888df275120fe6458cc525ba30cc669806729551efe00480e50646132c2668427000204bc8c8812117f601040a982e3052255ac242852908d20c8430d8c53321a372a191c12f0012053c0a980e500020484174837305a213b4a6284f309b6135c5fd963923221334265843b0646114c3ab885713721e5c3c082a7041a20fc3df96771e75215e1068dcd1e2e3ae46b4811331b9114e54e857b13864fc2191c0e502422fec168832313721e443ce885708a603140658d4e90af03948c8815f0996270c24996130eae3c0a41fd1931b8d114e4dc87970f821e44956883f0876114c1f282050b2e0744afa82451b2520fe3c88797255a1e0422987bf040a37123dfc2450119114e7138f392c4a401a191cf151ace3adc75e8f050226032c122840913b50c662f08d8a8013114c000812f06e60c8c7b283191d4e0ba414882d111de400c1068e1d1f0e360cc0280c500ca02143bf87950f7e002407f4453800204bc1b98323024a3d9418c8ea705d203847e78bfb09e23dd434e84db09ae14a428183211c5638740628fbc86330004097837308a60c8c0928f6505d20b440678901063200bc08a81010f2e215c06d8e2b0926123c41f81fb097a59d48944af389a23ca242bc31905a204540808797005e24040678001025e0dcc22983231eca11b417182e905220104579820d1bde495420885e70bb2178463b84c319961bc467e85af1b86215c8184cfd890a649c30b85aa9997049429493f511be4b7454f4c77899a4ad47b44af3822a04043c892ad019e3d44665483f85a2045408087970f02) (ReplayFast.packedGroup 6 0x64027946d0d034ad460b467f89b60184608809303aa0f922d1c15d09e6016c8dd875a82133b546d490c300ca38fa004c0090636042218cc43b2d2d042615f8108853f01741109103309e3b52084c1090632053c0a98009053e1bbc29386f3008200041688c99330233bc8358ed5215236a47a68485022e019c8498101089658243cb90990f025dfc5d4431986320afc64c448db33e1e6218cc31900120a7c379800105a217dc2d9848d09e21aac1778d29237e06cc2d182ad20d63ea476a904502360404100948c8b47002414f8319091a13c435589090bed123614f80090a4e251c020800109d20afc37994f705de33bcb8f961709190c66004829f0dde1bcc4a380010bda0c64156859705a233bc8358ed5022e04043cb88130b4613c484986ab10ca4cac84c45a399de13a4b9144ababea411218cc0090be617b42cb829f0dde149c379894700020b4425584f10d461aac26d84dd09b24cac17781d5114e0c645db858121c23c7c894911b022e452218cc15f0b4600a418c80608b47013c15a98311da912ae00485a525e10c660478dcc853f13b427994c50d560bbc2d298d484470eac79f410985e60bb435582c309e21694694400980020b44004810904460ab414f84d70b46048433f8ed5215214a42798319214652a425581530232405471f8da902021e5c3cc878128c25a6c82290a101ca2fea33fc9db0f7e5adc70883188b470a7c26b8009055a042400082d10b460ba433f936926c6088ca4c8fa91daa4054851811502021e5c3cd87c1108257d482285c31502426233fc7bf0b4517fe34085ff0cfd168e14f84d702124da418c429f80120ab40848041000213b4708946912a254c475a875319dd0426004804100020b440848373055a0a7c35186ab09b6137426b8c9905de52a427985fd0bf6165c2d181d527522c0c3a9906b1daa424c08b81010f2e204c4329099007e16f44434b03a6a21994443cd3d00511eee6cc90851d8a3e6483f80cd2ce91a9e31a86af241516fe71f8fa91daa030c0b2919a801300242df86ab09ae32642fe85fb0d4e4da417746a789ae168c0ea93a91b8916fe12b804105a213c4a54829f2e7a4d8c2cb89510b6654c475a81f70ea6334c3dd8cc4850f426476a8f4d2caa42b20f9ce3f1f523b544358f4c82130bb417986ab19f9002602084ed09e61a8c35584db09ae52a464c85fd0bf604242d081f30cd23044b1996d500ae5cba000c00906360002054cd8321863a9a009c0e11b81000600480a909ae4da405484d909ae137426d869d0d5600040048223110e13cca5485fb050e04842558dd318a62c0c072983503e6229c8a181f70b02004a143c4f300020024b9e85a1044617eca5480a9306a1aac0f98dc481530afc27684f1306a00040048e1107c252a4a348669024a221c14882f11b9e0db40848b151d6a450c0fb862b0e220a2414380a701525cbc282985f1a75042601f91428013221c0008ccb195a1a8c355869d0d4e136c26e84d709b213a417782ed193216fc293800902a604246e5806101ca111c231819e82130a446259103009e02fc07280d71b9219b463b8289196e04226e4cbb70b02376478f9133054a4032625cc5318530a8c48140098b7e32b435580010d3a221cca285cd185200242f69873060d30a666585bf0a4e32b435582ed0002326417784e909b21374353869d0d46656c1488c4b185205546e48e6a985305440a58077003e0054b2680e91a5230a42d184c50cde5b52625c5bf195a1aac1778ccb0d3a00041488c4b02aa3abc6e4c04f011e03546e44eaf8a4e39ae67c83069897221c66585bf195a1aac17685270002326417784e9052205440988c4b009e029c6e4cc11037607540dc82890cd252ca625c29119f2018401d8019050a34a40ca85a31326118c6258dc89327264c26645bf995a135c66593a90b7d374e3e58dca8b7f32b435582ef000232642fe81d50b4617ec353869d0d4637146e58c111ba605542df96329ba75b542dfc5bf060d3716353869d0d4619a43e58c111a7b58ccb6a8154995b332c0008dc50dde221c98b93e9195a13c409181531ba6440c02e80e5057e123230bc2c3058a306421494dd01011236177848d1a7a119e30b862908cd374e66580011b8a221c98b8cad09e2048c0d782bf1ba537be98586b525a9374e67c82ef193212342d2927b0c3e11aa6e7cc99232e17ea14fc29f09e1067e0cf829b14a5373609881549b930a8c54f8dc799c229d2656c001199637144438cac9b8b0afc0008cfd05dd32b62939317195a0afc246c6ef1932123404d85f69b87013c61c4db783a2532a6c9cedd1b623cdc7224d8b9dca36d479b8e4c9a9f3a4c0b28de49a870a446a147cb8cd21f2a6a1d325075f0ecc1d78fb899fb52a42784ccb910e332ca3f84ec9997000466586ab05de52a42794ce3914e60d2665c001053e13ba54fd0d7076a3fca14fd4a9053d221e00088870dea1efc00088871996000454f888699973844b5b8f64953f1bd418c4887b06a4fa414f82e7110e1c3c00087bf0dd21bc426e84db0d4e0dcc2e682910cda31dc1518903153e32de2d181d511d200a2645c03b00f206ec6084c778cda1c3c01e81b9237e00a42d1823b05060e6c1454a9f951e481454b49019bba059473d48e984764cb41444887b0564fa241ecce3157d20d60628e148633))) (q (ReplayFast.packedGroup 6 0x331263bc0fd02ba0dcc05381fb013e002400082d10f7e1d5c7b289471a96277c65a8ec91b8a1cfc63b4d4b81fa05743df80a704324bc269ec0cd018e3502694cd7b01823852650c0c901a2030c6a547539b923b023a2d061075641fa315cfa31e463e94161c52d0a9503f60538d290e8a168ca65806f058605441b9805d00a6027c0048041000203e40e982ef064208540e2861b0c56188c316823723da333c3a980fd09263284143475382be168c1b980410002118424287531daa017c8be47538ea61ce439b819c81f3304427880f91ef134ee1b980530f7e3d948a986eb05de1ab40e98c109a5300047518d3d014e0b0c1b9809f001234a4650c7571eca3282694c0011d46277c05382c302a20dcc04f80090f7e1d5c7b28d291cfe57f47484d29b0661b741688d292cae34ea751c0a71cf70afc2d14dff9fca3eaa6f4c16502c237fc4aa8e009b873cd40b88e1c9b773a746ef8ea11d46159c73d4bd59e622402161c05d00a60fa40e88c16814f027c0048001058605740aa8bd5014e36ecbae8d359daa0b448508fa901a234d44dc4dbbac2e5bc47d48ed51b5242b40649674814f00ec0ae8373001200043df8f650eae251c2938e2b00c202fc06c8cb5014e3e7c7d391c31d79029e1688001001205544a385271c5600ec03080bf01b232d4020870f0dd603dc03b815d06da029c8cd815f1bd24d5a053c0410e1e055407b807702ba0db40538dc29b23427c25e9094996b3b4c7488ec10f721cfc6c84bd58586057404f800900022f546dd8cb500820b442df82b5017e53546808cc51d733fcc6c18ffd1c3a26e4a0d969a998b00bc168811502021e5c8cd8d691ea2105492a8059041e66e41748cc511bd32d63678cb49b772f541619617000236ec7d4800105a2045408087910f2e4ab43c08e3f1b52030c032969702ca10ec04e846d098936ee0008ed497ab0b0c0ae8373013e002400082d10f7e3d943ab8dbb1d723b446df8c7717a93b4629380e900c200f481f89df05a21cfc58a8dc51d933e7c7d38ebd882a028a75cc2c302ba0dcc3df8757055a34a4bd34eaf82f63f22722ce45075639626e9d69b082a044410792c29b9b3b741d58eee9b770024161815502ba0dcc04f8f650f7e251c29380410eae1c3c37580f70dba0db400082d12c2e36ec4278dcd0e7e374c05f8c771c1635c47d2806507aa11b423d90cb1f3931de63b8e1182ca05a471d4dd3899a2ea49f884ca9b9b373405f8dc523863e5407694ed0145364610783ab1b2236626e7d0690756421a6e6d64d09962a740a54dc598ee059471783ab1c65213e4a387571da6356c7488de31d8200b40648065021e083c0b28dc90e7e3b4442787b10f6a4ab4a278dc5013937261d58ec49a6b1e5c08a90a1215e36a420a94df00b2083c80a82e920d515c603b803b06da010407b814b09b215c429f47b99da63b3c7658d5b1d223b4420a8d35089244440b484fd0f723716764846d21952f567058fa31ae23e7c5ea8fa49b874e3c0a54dbf9d9e3b2c6ad8e911bc63b4422496c0945303b420a8a289ad305947364d01855a095c6fa8ea71ad2043c6804db7805e383470a8e1b022e26e41078415275d2f560be8bd499fb0e7c0d042c3813e36dc1618125196d0b0e0048db729964ad43a28001013e33f443b82c305de05440ed81bb1b7e33748508fa91daa03446e0c1612cb936fe06a80411f9e517c26584f10d4612226dbc09f0002002467e88771a7b0b442df4cfd90ee0b4467e83730f7e05447b287570dba149c6508729196e60cc6949657186634ee65689df150228bc8cd80ef2ae2470c3d24d298e7e540a67ec04105861bdc7b291532f82237c669d4d5182d332e27e9614996f00ec06a8060995b3cc46964c339cfe3b3c7658de30ace3b42161c15700e20b0a533c0c31cd9277ea2a94511c6d20462eb98b28e8b00ec6db42c385e60bb435582c309e2076c95a83e11b86305a04fc0092ffa027a377c17b28f51b7e0b28dbe813f13b4355800900020b4404f83e906e6168c3ad8fa91daa42bc08a8101028a1e5c55185df0f820ba410a84ab8956405233fcecf1d96356c22489de8b47086410f82ee87d330cc176409f8012000416885a307d219fc04f8fa91daa42bc08a8101028a1e5c55185df0f820ba480a95f5208a0be484481673061027e2d1800907d219fc1b684ed09ae1a8ca6284f32a1601041569617056a036402780bf01be055404f866d2d921d143a38a1b0afe09c4b1c8928813f051426b950b013e16045db913d1e3e376480085e90bce537a04fc4db0d560b440af8131182208dc0f881c505d2075440886df07ca26e48cd843b0f2e027c70e467f89da1aac279815d02ae0bc437780710cfd0fa62d184ed09ba542c00082d107d205740aa836d227e3ea476a8da9019216fc8cd807729610fa6085800900020b441f48151227e3bec7a68fa921463b5485790a103e650fc20b94cb0f2a299a1f4c10b00b613b4355800900020b441f482f1182e5c7c21d8fa921463b5485790a10b7e105c4dc879529c9168e00487bf0b4531de08a8101239a31da64cce0b02fa3e924efcecd1d96344c6f189df1d9131de0d58c4b8192030c6a24b159d825d7c7624a819e4639fc7a294512cb921ae7d38ed31c7a21ac7a54887a23234b22d1c4ed0d5613cc0ae815705e201c42d1867f0ddf) (q (ReplayFast.packedGroup 6 0xa1a057cefd099a132c4c082ff04d50036053809f0022035c01d80090002048c00681b1099a132c0c2818d03165f0424780af04220a1c08cc7570eb61b2454e40a7813e0044004800105a2075c05394c505d23b5437d80d7214242bc8518415023205140808aa30f364644420818d0a3613e485642e9814e531404f801101ae002477e919113860634bfe82e8814f027c00880d70076048c053806085d31efc3f140a7814e07ec04f812303ae004406b8009000206c40c2818b02b60ba476a8da9214242bc0668ebc85d3540c3df41d7813e004406b8e7b0569074e0e99135081644820e9c415080e44aa0bbc1750f5903f61f4802d296a1e5c07e82c50876649c0eb9061022e364207ece371d7a38f2008c011013e03f4cc081770002074c17480e50012000426684cb087609ac71f8ed532fe5a5a174c0e50012000426684cb1b5209aebe094c51dfa1d5c09091911752114a0e9c0e505a2048c26684cb036210ec236815f03a651ecc188de283a760c46ad4177813e03f4cc08011001200040e982e909da1aac26b82ed04d6168c00094b50f2e1e042b881768b470fa47668ecb1d9e378c33f841308925a6c698878508da5dd22b8c00107d20024a5a879b108215c471c8e371c7a104c08c80a30bd2347a2b8d4b50f2e1e0427684db09e65a5c21d83e512a2276a135cd5b1b4e367c6d0826b296a105408c85e931210fa606080cd1c6d0ba60008009013e004407e998103a60ba41f48ed532fe05da1f4c09f024601048a983e903a64fa225ac415041e028a1f4c6f719110ba66d38da904d6083c10182091b2a363c6c285b71ec9074e04f801101fa66040e9814f0012000416882e911de12d2174c0090002369c6d4826b1dfa08241748d8483a7053c004800105a2048c1f4815f035e2ea42b885a3029e00041688cdd1daa03bc8d281d28b470dcc004800105a23d94c188ecb1d9e378c6898449058915c66b58d451ab6367c6ce80ef00da4694b1343e98246053c1b98009000206c405f80ff06e6002400082d1096a3d943ab90b709d22af41628e371bc638f47178e35082a0434190c20f001d0b1601696970efe1e54a5a8ecb1da63b04088914481ff048c0d88da71b523d948c6820f04d503f6008809f00a6017402f80fd01fe056c1f486ab058a06c42668131183103fe04f814f002203f4190805f00ba002400081b1099a51f40af843b08da03fc17f82979c7e51ec6d440ff88da017c02e81b102be0b4407f947b1bf20a5c6f140ff82be0b446b58d451ab6368c077806d01fe1e443d4812d0a5a36942bb818f2a0614a2190c05d00a60ab42d183210d560b140a7947d099a015c60c40fd81fa0afc1f443218432087c17940fd8022027c0a780fd064112d666e8ed501de03fc3cb878102ed09ae1358d5a864313b435585a303f6002400082ff19ba3b546d490a3214203bccae42ff8f7e0c8477e41779c7e4284b4d90a881fb027c0a780110012000416880fd1cf6337476a90a11c7e36a485480ef23465a6a07ec09f029e0dcc0fd8011001200043df87571eca1b744a386eb01fa05dc7658ed31d9e356c6f18d131d821054b4d802d02224b0a0bbc1fb00820b440bb80ef01fe1e5c3c0826b05fe2af427495308957432cc1442ffad2e28b471b426b9a8a369c6cf80c71d7905de6fc8f4b1e8a35ac0608ebc81fb017c02e809f0362057c0fd80530022002416882ad0426168c12b98192f1619b41cf97ad0d56571c8658617047630e41e0983101fa05dc13580f309560bfc3d28de485ff578ca4182fe89571e9476e42ffad2e5a6c2588f19120a2e92135c1d1018237b20bbcd631a7e35646b38d5f1ac216d420a817681fb354c7438e811bba3a247428e7d005a03f408885b504d50a5e07797de83af12dc05141d1897212d45b840fd818203347004011813e054c00480fd1076004207ec09f01ba054c05380fd2f82203404a82f1002a1aac37040fd813e029ccc080dd029a054c004800105a203f466e8ed501de03fc3c892ad03a613b435582ed024246448508e3f1752057c0e841d382462ea40d8815f214238fc0e8d68f213103f606e81530eb61d5c36480fd09da1c04355812100c2593400c8095256a51b207ec0dd02463d94b0c82f32c9a006404a92b503b5029e04f80dd029a054c004800105a2014c1f486ab03a213c464d91bb0b2e075c1798215043e0bfc66e8ed501de03fc3cb87c10955027e004809f014e03f40ae815506e6074c03b82110ae20a5a2eac48f219515c60aa96f102ba07ec004800105a251f424a848f0ae242646d48fa91daa1754857457186e61efc3ab86eb0e1e53440c8857087930f2406480d11b3d0f266b880cd1f3d0a5e00480a701fa05741b981d302aa01dc108809f000234d402082bf1a7508460298041055a08642d186a50d560b1460c8c3909e23c041e4864d2c15074e07e80a7013e000433b81d31d460174266947d087638fc6d48fa908da1e1a0e9c15d06e6055402e80530012010400082d1099a1efc3ab8f6528fa10ec4a386eb0e1e11b43358c770b460bbc356821103a65eb460882970e7e1bbc6e2884e8ddf382c6b886ef1f31312e6258e0b018235c263bc6ab209519de07e815d014e027c004800118ee19da650cca11a7a34a233bc05f00ba014c02082d10b7e168c34f80350a5234041688eb90cee) (ReplayFast.packedGroup 6 0x27c3a785270dd61bdc29086f30e1e000402084b302ba055407b8c8909e216bc35584db09b233141a38eb11b1240b481b80ed019210441078774998b039c4c983a30c360714b0b837500a604ec014434788c605540ae870f00020ab43268375068e04cc1a093db0afe244c6508dcd05ae466c0b28e4499131bac020870f096605540ae874f0002322a340c73d060112ce3a785270002037c1d184b302ae01c443b80530d0213c43558c11038a08dc15646818de6037c000874f09661a04293804107461bdc64d8c1f88ae117c156866d18ed12ce2598a2c8ec71d8c95694848f6b000404f8c1f0e9e149c0ae81550f6a086417f8aa28f6b331437987b51911331637b8d731f623a4c93b80e7099652d421d866b0f2e1e04b4b8e0d175e5bc4a684c8980821d3c29386eb0dee1bcc64484f10d560c1c01e8213074627ac05f8cbf9d3a32d68d780a299131c3c6454c1fae3e307a63bc70f0c5e09b41804c1f8a4e037c1d186f30dee09ac37585210ba6299e27886ab060d174eb1c8fcf1fc23a747d88ff11efe3e3c20594b501460b5c2e98798888b103406896eb081a1114a7240478096011c0688207041e40ec8178d8d1c4e594463b483382d2059c0b28d490e7e35323ecc7d90b9e0d9c5f747d986ce2f9a3dac207041e3e121d1c03d0426018208cc5991415027e3a785270dd61bdc29086f30dba000408c82ff03f6086410987b5013e1f641d184b302aa2ebc18043a382ae2ebc1d147d9881a10542038ef92c723c121d1c7d90746322416983ab1dcd1f6608780d10fb20e8e76b83a71db1027e2578e931d4a3a347478111006206d41d18d0f013e5804b1c8e9a87473a4c00084b302ae3a545d783a31d2d1ed617f8213043207ec000810d0f6a03444198a67096605545d78c1f081a10542038cb5205e58e48194cb5997e059cb2e4c1f81a2028a533c0d1021a055c5d794b501461e4c20a87b30356022c0b3902a9067034401780d9020220cc3cb47b598321ed45338c1f285235ba533c10d02021e643f88a67183f03340514a67862e35ca3dad7ad000212cc53387b4983312bc8d78415080e58e47f34a67983e21ee16a82d71ef51ed60518787800212e45948b09256a2c9cc3085cf1f8112ce020870f02a20ab4a6583750cda09bca09978f18350466020874f0dd61bdc379870f00020464533887b02ba055455182db021e12cc3c38c1900621ed469f800f1bd6322e242834506e91ed63b987b52fc51e1e3c38ee304123aaa3c3c207041e3ada259c4b7082a12cc6f987871acd30667598de11aae00b4961969a85b7299c75082db1bbe35547498dd31d4921ee36e80012e3e28b40ab887703f6306443d8c8b082a022c75b4c8b821e299c6458c8905a60c246f387b72fc521ee43d8e9305a63a3260ccc19196a105477583b11dc532d660c810f14ce1f64645cd4f1dc63aac0d580590f6d1f6664483090fb132261d88eac9833299c7498ea51d1a044420a80590fb1299e06380d11bbd0466257874f0dee1bcc000810d0232299c0ae815519422a745518c19082a12cc64582d71b6632247254c8b9b1a389c644c16517c930660518c19296a1e5c6448e4b00b23882644c79318ef1eccbf14c19840e083c4438e26954708640ec82ad06ea58a411b866d06820a3a54ec4af194252d43cb8781153a12d47d98d732d36383254ecffb1c365a6c6c04a678e9e5c7c5168a6710ee07ec05184150116406c16a902294cf031cb1680d105aa383a08cc6f7021a12bc3a785270a421bcc0008a6702ba0554650811906ae04043cb802f165e466c31a8a9d24aa5a4c25b84151bde2c2495a8b26953b16dc0b28a9d0756083c72f4a9d82ce39022dbc34106e904662578ca1021a04043cb87811b6e2a7405185b700022a8c08c843b256a5a5c59385e31b0104665978b09313e04645f68a09164605ec2a48fcc9547078c1ab829106ee0d0413883bd15f62ac4403865723dd2a7625b84152d2e3602533c10d02021e5c017800101be28b45338a9d10670a444a18b2f1636018431a81fb042649544aa97ad082a2ca432886c710652a76000826b01461054c308fc084d707ec13585b694cf000406380d130c2383a516c2ad10ee0dd4336821304720e5414749e19d22058473f49db9f3e05847a2498182e205ec7a149059c7e05c47a649019f52059471f48ef82c23ea2443c1652bb1213e27c968c9077278473081651fa52036aec8f1e8f7f649c23541d783ae24023d4c0cd018239b23d2c66b153a286a3c2c1732bb51b867488f891f4e080c76446a580ee06440a5467f81a219dc7d3432b9e9641dc19590868cef20440a2461781a2299a2dbcf8b1f21168e443873f195915c620683d883cb3b2c84f908d03ca4182244c5e90bc6176c60044539ba2668473643e9abbe02140328e62815338746c1806501510c861d88ec285ff00ec68c42efac9a0252053cecb1da6356c76080a71d8d0ba60fd903f04d700f4030421187923e7c7cd91af1f2a3a448e18d71022e003a0f2c20f1fbd075e0b081711bbd02be0da81e4814f046c1078411001d027e74e91af1d2635547528e9902220c82008d11902ce37ea006cfa920f20ec4835400989e25b6c0304001801a002404f801101ae029c05784ed09ae13cc26d968b0d561a8c0208001099a132c22c84930912322c8ca82ef311e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcc3b9877f0896592c0039376864336048238d5483af35dc7ee8faf022219d47eb84cd098a036c2368e1300ca02148da848b1fb65e6404e8c5b0f110216032802d0ee61d8c3bf82950109046605f80cf01a603140658d411aee35ec26684cb087611b4249848f1afe332c6bc4059888a040404f874f0dee1484379800100b2118c0ae8155064204647ca8ec120d2075c10485948233046425c811b03ae3b4c7678d5b1d8e00b42088c8883af028c0eb90cb0baa18aa190c463017e312c2658495092616dca684059888a040404f86f70de6000423283211d82417c834810d296a10443cb80a300b2165611290088643027c0808465088a1d3c37586f70de6000408c81550b2a0c82315c0ed0146075c2458e112bd10c8625c832101460ec465b841120dd16561ba834506820c120ebc1d72122101484b41d78822102c84540a7895e075c05344b99d223e6c7ef8fa6896b0cfc1ba4465817e13341e440a78146029a08cc22502311116080874f0dd61c3c0008c8a86df467c2038fe6868f12bc5148b3885d312bc0668ec8856333dc0ef85950d59098ea6589de844b07ecac2903e83af103420a90908233081c10790128203027c3a785270dd61bdc379870f0f0a04040eb8119021e089476e8ec11dc6318c76d80e1019e083427884cd087612cc8eb8eaa844b00041da870f1d963b4c7638c6101c2083c27884cd099610ec95a80910cd6475cb4a8ea90b3212cc59380c305a6378c761803b185a0dd208cc10d02320ac4067826301c2132c33584cd012210ec38784f10082475cb4a822505d20d1c106820520350d1e067896d068e433cb3a91a121bd0d1e0678fde85d30ecc8584263a18a4354208826285631c3c82f906120d23354a5a841101c21e5c27884cd102610ec1ed91d708c9046600083b5021a1c3c2788041068e038426684cb08764ad4048845d0cd6475cb4a836f02320ba465b83b1201612cc837411986ea046461682b102ca236a1b7c66b01c21c3c061811902ae0eac1d8906d1c6206441b7961c823305441ba8c2d056200ec70f85a31c7a38d416b8118868f2a8c0a889db2bb1075e3c2809f0dee1bcc8e181d71f2a3a4c7db82a71ad9075e0808785013e1d3c37b86f30e1e13c402081d71d223a7407084cd099602443359695044a410a0ebc1d723861c3c2788041054e0d1c8eb8cb4868f1c3c000830901c2133426580910cd65a54112887b0f690896355800102a20dd4a098dcb1859075e3878f9f1f4e463c6488f9b099a52d4208843b09e21e5c8eb88131eee16641ed41018f0a027c3a785270dd61bdc29086f3000204043c38b3901a204340eb8675218e03b4206877503f6081481f95852035075e2578a288203040411283b51da63b1c068820f02365a4c3db8ecf162a06ac222815103ad089608d84af000213c425a86ab09b60544315962906ea40fc2819413306a2a0c7a590a7212e3efc8484101820206ce74886751d49040627884db095e46bc8e1810d02020d1c0dc85030366034c25c8f9b1f3a03b4a7541b3895e467c33a8ec88203043427891c3095e18ac112815100e200f443d8c11020206cc3cb87c113c23ddc7d38f9b0b32073a3c2c09f0e9e149c37586f70a421bcc3878fcf008212143c2896520c23ec476e9333021e52d4b3a879321a61ecc39f81ab02ce42f24b2c787167225946628a2981a203b4b3a95e921a6059c39f905c92cb21ac0de8b39021a1e1c06880410e1e0004b1481df06ea076481f92b507c2169c167805300ba532c01496cb00c61cec8698a8312ca392a435cb39021a1e1c068886b02a228a4662c67519fd28a68048a2920d12ce676086751dc521ae3c380d1021a21ac33a8dc11ea521ae068900920d23cfc104841516711e1e7ca86751f6d1e167e780010f0e21ac3c28aa306ea0cfc1d583b520fd1e167cf8e9d296a1e443ce8e8b02a23cb41ba8785067e3f22435c1bd1f9e0d1c43584b5196e2c5633a8320896b32dc06884b490d706f400081512c52077c1ba903f256a0cfca6583b5162a21ac541c0d11d790d1e00091c32c52077c60c92b529960d1a3c3cfcf00021e1c1848a83076a403a541ca8302a22a8e1d883b520e12a0e54183b51d952a0e16b83ab076a41fc84d8f450e7e595c84e852d16450c267cf91c31d3a3fc47bf82d72dc61e5c15382a30f823e4c184478780823f3c387862b02a201c407b878701a22a0c5518cb695072a0c65bd7bf076241da541c0d10cea1054190820701451e1e7e78225007a070401483c730522a0c8e1878713c319d4bdf47879d220b5c3c38ec88c5718ac06889e115463adc6e08f38954719d420a820f01463aa24f0c9e115460ed47694aa381a25b8c3c983b50f6656347a549e181a219d420a82070146278408d83092d0918ae8e1862b15073ddc33a8f848c57000431586751d4a0b5c3dac2a314d118ae7488f232dc63b243c8879b09721e7440087850c561cfc7cc4225a386089460c8cb7068f51443708675233d027e3a785270002027c3da8aa3068e340437986eb0a4e1d3c55186f70e1e343c541815509e2010407b86ab09b633140ae4a839dba43548629017150636c2687c70f191701040ae8c8b02a9340629386f701be3402551d71f04320bfc0ae8aa302a934061d182ad07360c02644d6510edd12ce0188599082256821a3c7b50236) (ReplayFast.packedGroup 6 0x41f18cf70e7e010c1ee845f08ae116c28a83db0076168c01480eb025e057ca3c849f2dbe4df433b809f1b9d04be1e885990af615e49c396df26fa19dc2e995e9025e3b4a2e9c0cf01a2427a2ccd4792ce60f021edc00f01220104387819d0e765e3c27487370d5a070c003875b2e320dc4120815106ae1cfc0219833002200041f1870f07a2010427486ad056e0f74048845b07b614149be8599050a09ec01e802901d605145198a09146227bcaf489948b330f8c1e8804107b6148c04983a3183d0f6e28a83c084f7033c4ef419d801e0f74048809309d2001c000819d024a1754020870f0e72596a0cec043001e0f74048845b01260f8c27480070e521454000875b2e3205441b883db00be0144291913f0bfa078413d949d033a4a1cae7836f033a51e404f808e84f7043c22b845b07a20104387873d0e725e3c35681c3048200a4c0c827f04f603ac254903f2f5a0f045ea802f01f637a43cb43db80821664294410b87b632b2021c70f008213a408587370d5a003c39d978f03861cfc1ee845f08ae024422d809307c6001c000875b2e3205441b882410086111609285d480871c3c02084e90e6e1ab467b873b0e7e010c0af84b328f2168c13e9673093e172cb6f91c3088912ce550911902f637da021c70f008213a439b86ad19ee1cec28a804300be148c89f85fd238612cc2bd9833270e09f49be84458ba61114069867e89670f441e041b383663a72021c529008615e42ba850528f25b7c3408059011a12ca340c3a318ed18aea1d8a6a8bab0c945fd86d50616014c62245a3ac160ab2085c00f07ba024402084e9021616663698a650a272634622410b801e0f8c27480070a52017c09285fd07c6000402f81e107ba042a259cec91d21016602c89de8783051451586c1028a2614518410b8216014402f80910eb644fcb8c8371078252748a087350cda1102222c08d0dc10f068e180410e1e1cf439c978f0d5a070c120827b005209fc2e980eb03663064a28877486df05840b381691ebd0c8647188cb2e2a2322135d4b501da1e44af4879d01a24af484a84fd2139068625281a1011e0ed415183ad123a42ea047c9df04d50226b3986d3293a0dba007c04109d2001c04494d514ca023c027805d0642003c00095bf078217f41f0804109d2311453243db876a39221e0c75b00024e343698fcf23f2649c289873f013f0a441da83ad10d642f2044c4e9000e000404f808886df474c2894321a9963f3c00784e9000e0c8404f805d017e037ca6a85fd06de0544b5b800486df13d42d192a91501027e020870f1936168404f96ca8643532c27480070002022406f94d506420dbc00394d50da60174000875b2b7e1f8c39396b70a0a562c9be844086df1b4c39f8513324e5adc3ad4321800e0004007808901be02fca658fcf0e5205442d1826b0e7e037c02d95bf22fa1d4a135cc331502098e07795e8811302243ad41d7873a052a08cc70f0e720cfc356409f8e6a1994335873b29b63cbc289408d811a3f8474e91931fe1003e0038001001e59fc003800f0eb60104274809f00ba013c04794d50bfa29941f08c44813f52a4020870f012a305c64d8021003e007438f8b032c665d8c340400f800e1d6ca658fcf001e0a442748001011256fc8e1809e8113539c60b8c9b01121c7c8fc95f3190d027e020805d29aa299404f992702034e348fc409fa9aa1b4c02d80590a261cfc0468e9d1c2a3abc8be408d8cea0dba044c0410e1e025460b91d1193601cc38f91f90c5e58a4340405981a620d2007c0070002003c02c404383f605e4135400f89d23f3c0fd80410e1e003c02185fd0bf60f842d093510cca465cb198c448087010c7d386e12c52469a02cc059000e3f3c3ad8715001e3a447d18f9f296a028c25b879b1002153a007c0df2f76003a02cc059017e1334a6597bb13bd016605f84cd000e02fc131800f8eb65c7c8fc8c9a800f000437985210dee1bac3a7809f0202111402c81190142003c21d8007076a02240eb84111b660a8c1d6808d21821df439f87b321be08960b489dc83af4ad421d81d7021e476a0ebc0331b66043c259937712da361c1e083211b5d022695a90c7044a028c76d40078232001c7db8d6d1d25001e95a843b0232075c00384111b023fec15183a92f7e02241ba919906821dec7994321a39e140a003c033022225b49bb96eb0ede0f04003877f101e021c1ed8d811af2166428191cf1add075e21d8fdd03ae08962f08f6883af04448ed8d76801f000437986f7013e111402c80a10202046400781d681430834102820b044a406a007c6f70de6003c190840d0822175426680db076a36cc0508e4a8bab0ed486a402783b2009c0dc85028643175426680db076a36b472180a182ca0216151829b0bc9003e1908033021e028c00784cd098a036c23680a1010a0ed46f240a1821e1dcc3c58833076a0a6c0508d46801f028c087862b001e0ed476e462b876a36c433a8db286430c8408785d5099a131406d846d010a0ed472145d5876a43141eac675218d0c861da8dac83af040422280590232027c37b86f32386075c19091af236a104426294a50916360470d846d1ffe01941ea8ea486431bcc37b8101088a016408c809f2386075c19084b9a386028c25c859582223a4a25cc0a3001e3a7426684c501b611b40428dde88cb)) (q (ReplayFast.packedGroup 6 0x3d9438f8a1a81a7084406942e987560ec48724047808e003c0ae42db8a0a53548d041b3821a1652023c357014e1cec39b873f001e001c3ad871f06e206cc2d880a10a26011a097cdcf075a0ed486040a18bfa5b7c02f932e808f003c00380a70e7e1cdc3ad871f06e2011c5f6870f00821e940aa4047801e0ba405380070e7e1cdc39d83570eb61c7c1b881b30b62003c0538463025e084439b80070e1e00040208155183613c407b91c509b220fc02380a109560844370810f042219dc16d42e9814e001c3ad871f001e1cfc39b873b06ae0dc40d9870f227e010460d91c50a5106ce38784e90082055435680f72daa0ba4a6a852900be44fc1849387099606cc2fe94db07c2349458141b38e1e010407b96d505d24e1c8fc9829036608441a38dcd0792174caec43c98912144405143478366010409380f7068e604ca6e883f051619dcc1a8dce868f010435682b72c8e19dc02a862f0602089c0f1833b0ff621b40a285b9068d0c263878bed0f490ba62bc856b0295029e05382e90002001c18481252b7e1b545fd8c1b06150ba6007815d000e029c007830907225e9c000812524c656fc7b2871f13260ba2184c1250e1e13a402082fb011214a216dc3b507aa40446d9426b81ee1a92108c0cf0791034e1e480d3019635ea0d9c1b304d619d41848fb0811b32840d98211011a13a40f29286842332841088a9d1fe23ec41078cb484230b6c74e40a78bce001c007821102ba1c7c053851389e2546c4c940a7800e029c10884e901125354265866b228112e60178031005a355a191ca310c6626146f78a4c84d73e147db8fa71d4a0b5c6b242118a26029c003800f0bce0c8c1358210868f2a441518dce842300040ae8bb306e21d3433682e8825f46bc09782110cea3f5c6bd80cb097109ae19184e90112527494385f504d50c8e89f8322804b00840124323855a19b43a686d30a51029e289800f000e179c19180a70bfa17d402e805f0442164429484d73216132c1a3870f001e1ce4191873d000e0574278871f0cfe286c0af8191303260d434046e1876a0a8c6c94681a2fa36fa1a3c00f02a90c8e1b8815c85d360d42318abd16122cfcc36814483cb5eb417e919683af05840b48f6e825f46bc7d38fdd1b020c8c25c40eb8cea03aa053c5e70e721cf4289800f000e1c3c0ae804102aa1c7c07b96d505d2075c27884d92a36052c0c89819132632840979835008f07940538047068d075e0aa80410e1e5b5407b84e903ae19fea94853e85d301043878baf055a09b467e862f143613649cf964709e109ae174826b054e19fa135c2e90366059c135467f854a0eb4046426b836609ac3dc42e985d21eea2eac00106e9144e289949d000e175427480890bce536c8fc45e7800e1d6a2ead49d0b5e16c4a6d861327650ba617480cf0baa19d488296751ddd175688796751de50ba67e886751f9106ce8e181b31f3e0ba46b84513800e144c99485b08a271ce439e858f001e001c38783e1090a05543ad86472daa144c0288c448a271cf42c7800f02aa1c3c003875b0c8e5b5439c848507c213a42898528896f12dc52085d71479174e0b391068a2317842f385d91801009e2d485af004e24a2220ca21088228ba259d5d10af6333a008c011096512de2ef99988047008c0a544418a9228e21b7c4dd09b262b2047c6d50881010e25b8a20801f001c007808f00861cfc39b800f176213c2021c00f000e023c021410baf4e1b542e9806e811f0494a8e4043800e010c04781512e321d6a04fc1731e4d023e047803b0086024400780070e1e1d6c3258bb309e2010403786ab182219ac21385110c5d023e047983300860244049800f000e00043ad864b09e20104085809f09ae136c387836f01d61cf42658f7d0a524fc402f8051080237546089171037e5b64bd6409f89e2135c000939f0172027a085c4d70172136c5d9870f000214a4085805f2386536c2fe866522e258a46ea94310b95042e26b80b90d562ecc04880930e1e1ca429480511822042c265866b0a223df2085c46100b236ec8de8fd50145027e0a28a2f1412068422f408fb066003c0038729013e13c426b80b9021612bc04781a1854627ba04fc00f000e1ca4257809f081a36ec27884d7017201640d040b9a27e14a2021d4cb008501be06a806f017251e2075c16101d50f561ea905e8ba75644ae845a38cca60e2097c12f036516660b28dfc88bf0c4cab844458536278a1edc9e91446289450386390dcd068605182a51e46382c7d185671f4904be8e18cb48087003c003804302a213c4a8d8c168087001c3ad800f0e1e010c0d08665025d06862fd85f5043a6092021cfcb0086003c1ed844506de5274387872909e21aac34e84d726560682222c0070eb6003c387873d025f010409743db800e1d6c007936f30663f2c021870f0002016461091c3088a19ac1ed8cbe888b3f2c57a875b025f143409743db9462627c0a2897b13dd04bea6a96cb0e3e055a021c043025d070e1d18300833b19ac25484a5085e1002097c877055a5e7c109866d00e60a3a021c007008503ae0b48f6a813f3f6c7098fd91fae159c79540438e721cf406f84cd10ee44fcbcf99170442084c01097ad07fe586c294400f833a1cfc00783dd0122024c0038001088a003c04880410e1e067439d978f09d21cdc35681c3000e) (q (ReplayFast.packedGroup 6 0x24dc37580050e1e056c8658bed004e118c2d7864d143603f41ca81230362039406e8463250601f413281f914c60da4587407db06a048c0d880dd01ca4a0c55e808a804f003c0038123074e60a439a90cb07ee2fb437585910e1e00142b381b101ba056c07b80012f5a58a433280d701ca013c9418937090a0adc0e08c13005212a403e813b0e7e0a2c0919283004e10ec95a80a52876297453580ffa8760d645b496a514e10296c1a808b824606c406e80d701ca02fc94180ff058a38c2013d861306a029c052400f800e048c2b387350362037406b80e5009e017449b86eb074e00143878001001e118c045866b17da0674013873f0c9a03f2132d835157907e61b3836514f503f6278815b0082306c50d8c2d0699022e09181b101ba0174278815b1836137426c857f120e0c1cbd3814b003e07e2007c567000e048c39a870f0dd601040d88001000a03740ad80f70e1e1bac27480410d5a4a1c09181b101ae039402789372aae0b24007866b1826129a007c2c9024606c402e938d09d2037406b80e5009e4a0c1d381a50a2a09941bb873f07360bf4620903f001e10ec95a81230362037406b80e5017e4a0c04583ab01fe03f43a9408bb06a1b843ec80a6801f022c0078511008d0996180808f13da0a2ca6e808b001e18ac080ce5121ca05ec3c2408bb13e01541ac808b014f402c82d82d71d8500162b38007024600040d8804100ba039406b80050cd6029c26b85210aea642c3ad84a9262214dc2178a6509e204041f240a7800e159c0008123036253543758937120e0dd2052cb0916462c6c57d8a09165e155c2a4918a800b001c09185670362035c072805d2506053c0a981a50002029c37980050a5217ec2fe951b06e21994a9084f11a120f8413280bf009e01043878c51014a0c8433f83ab85460a6c528432186420a8c14d8d930626296a132c6f300ba17f4a8d84f107c217ec02a989f0cca013c020870f18a216c4052c39b014904660948264814f046400381230ace06c407280bf00ba010494180010daa029c26b85210eb60dc453284f1271a0f448fc85a323a6586c39f83ab08fa3bbc1e4910688fb11f434090d50752427a23eca0f06f62c021d5c3ab08fa0c822d1d82903ca1414a4e447d8ce21a82053c05d029e029a08cc001000e048c2b381b100ba046426b80410a4229949c686d301ae0394941814f02a611f4332982903ca14143a6447d8eb647e426b84f10da6017400091d32c361cfc39d808f0516317c0a28677313e0c4c2d14119800e048c2b381b100ba053c00080a7a9aa24dc8658375305250541c8808e808f011c08c86351f1a2ad45578aab08fa2ab2023c0a71f1a174c31a8046814f029c35b8ac715aa2b34ca78abe8acf001c09185670af20e9c39c93512f5a07bc6294739800e048c2b38579074e15ec39d87370e7e06340c48739126e1d143b9877a8f0b5764774477b835e132c0af870f0002568c18083051a0648cc16496290d56314c963877b2bb241ea3bdc0010ef64ad4289477b80021decc4f815b09e20244120978e8ef760d437087d91c623d047118ec28ee7001c2b3873f024606bc0e1474580021d141ba4753858a378a3a2cd030b591ce600385670af24ea233fcecb1e8a388c71b45e78746571a2d1d0cf21b6392c7a9901f1b65159eac885a3000e1ce40d784cb0e8a1bacc0c89370a42057c394800108061d4c2f3814d00de068c1cb8567306a3d1471b806d0ee5159ec1a8c330cfe159ca1d82d5165d159e83990751e82159c71847739866426c7a2909520c2427408b87ac8bcf179c0c3815a8bcf1d34311976b035e132c3a694c13032145400091d506020c1468181c12c521aac62080010a26179a3a9c0070e7224dc000814f27f60dd23a2c7390dd6606415647398e6a135c278839d0111166e35c859b31fa217239ad3a9000d1b86809907705a641a2340d9390bbe2cca045c675011519fe8338f3f1c5e159c83245e7801e0464a1d90b321ca0ea483845d38536227a2dcd89f19be16c641e9835113d16560148c11079d0ba62ca82e92ab516561ba8513b13e337c41e829b06b25ed21d3c6f30a510ba617490bd074e42ca288d43b023112ae1ba815687ab556c1ea874489131bcc43a43d5876a0eb485e4347aef242aa007c347001e3ba416b90208757435481b82d71e1d0d1e00782d505a63ac2045c08b20450c86765906105ae403a184c6352ab20232108d989181e300a0dec46908c2024c265411996322cdc592847d1641029e5658ad315e211f456b408d8d6e50aa023cb5d16aa2d3423e8b58801f405c76e82d92165001e0008007008e003c092821b0649003e0008047001e1cfc0464023803e008a007c0470002003c046d6290601017e3239758801f011c00787390002306cb148306801f011c003800109d2003c044808d0a52017c0f0408d808e003c36a85a7293a0104387874d090a19b40de8c68801f0104023870f00021ce42428cf7008e001ca548001001e0574053815500821c3c39c80f709d2046424282fd207e0e74bd381bd0e7a0f8c1f085a72daa286c01499870076013c4c68963064213240468e49076a3842053c0410e1e5c0c10c80d92c520764156938d046e19b42428739051d011e00380a7008e0494007951d024a1cec39b870f09d201040ae81550d5a14a41a285790ad6) (ReplayFast.packedGroup 6 0x15fc1c882cd804a286c200892885631b24387804101ee22b41d3804f296604f4164808a844301fc37c80052512672c3dd41438266037a074c143059a00a2047c6c900fe037c002819525125b2437c808f01be01fc0ca85270326062437c80e919f20c02047c221011d0406c30932480ff001436486fd01be01fc1a781010e1e0104158815107220dbc17d42b18d92037c3878041000a1bf429382b1256a01fc038834f02021d243a3829f115a19b4b7d83dd1c3200d40a88c451b96245c2df42b1800a1b2406f834f00fe0544080870f00820ac41c8836f07490ac636480df000a0d3c03f81510dfa149c03881010aa24a243a487470a7615bc29e866d2df600d428882b1063a001436485270e8e19b401a84f1270e5bec02092890dfa1c3c5fc806113da10f2158c96310761c2c1588772887b013c21e883b04850b8e6b48ff280ff01fc080815c80ff001436486fd05c60d3c06f870f0682010407b807f0a760bea03fc6c90dfa1d0c2bf86a500fe009425382f90a050b8e080815d000a1b2437e80df069e1d243a3861d115a184c942834505c60dd21a7c00501be1b240c996c902be04041568059068660d4b2e8ed4856320f44d7823112ea261c4128996847f39b46e880650dd5040636480df000a0534080823f29821d1a080c101047f037c00286c90312053c0918c85256e1d0c38786fd2cda0e9426d853b2e6a0be4281823f0afd0406002928901be062436487490ade100cb5687470cda14ec49b870f0dfa0c34a338511029e00041a782b104861d4c7368101287629740bd907e869f187430995f308f90b562fd821d2d31056621593c281bf001406f930f02b200041a780932cd2507c25542d385aa3b041698ea888c3229c259434f869e4ea40aa434f8002037c92d81590afe0014987870f0d921d240aa815b2cd2130c25a81ba8657033c6be4159873a000406f8159000a4c3c9d4815702aa06643f184b2853f5e345d9874682b315ec06f8005000211840ac84cb0d925b24293930f0e1e055c865815b008240a40c78091006a184c3108665069e06f4923848507ba33dc19586f90bee60d407f829e86571bf45fd86a112c6372c4d7832b208a16d484c4159812606bc0ac44618d9215ec43b84cb261e0104338870f0e8e184c31094c108c264040a9848507ba63b46224877812606bc0aa427b8c26647202cc27b00b1168e850905121ae168c736486b818a000a2d1c0c50b4519fe33f8e0102f63d7233fc1710cfd2176c7d81448b3738c40b88f40874b0bec37e40df8b36055c06f93a8848710bc87990a1224240e4121891c81bf166c0ab859b01be0e92289c975137615244d243a5acd203740ad40df8a4e1b242cd800532e65b241d2818f072e0564289803581be47a402980348a27000426280050a263fcc87983b32141144e02a883d313e0a6c1ac9078874b1b2400299730b360d3cb6481570a4e00040d783a5006a014c15943a5898a144c8799109074a428241fce6d02e23db241ac275251d20ce6a1800c901f0d0c0b08cdc8fc750841ba47d99b52376c33a8dd08f77229c04747b580a214a207ec005114e03f23d6c7ad1da919c61cb83748b3719c42cd93a929b221dc0aa459b8ce200142cd9375275253543da8bb3193605523dcd7b712511ed6002859b0ce24a1430993a90e8e1ed41bb9375000205541b894cb0ef61ede0a28a3113de28248978a128f6b5b240cb983503e51eb679086751e21166e00080050b351e962178a9e8f0f44c4854867522751e16262829b157a2dc45bb8b8307d642622ccd24b02c216623bdcdc302c205947044773888a42823a9c83d00aa627c162829b1396371a3a6d1312e6220f2338c005299e19c23a2c21d27191ce6696816102e2382a338c6710e72532cb3681548e73001439c800519c607ca39cc001126e166a39ace3f1b525a047a646eb9e22430c6e846e19d4e0ed4772410991de3d32054c0a902111a8618f8c451cd61bf2340c6ad05f60bf462286fd00a611aa054c0a9076a362a33fc1731cb119c61ce800500021b243a38613250a166ea0f8374878b20f402a8231078910f618582cb2c7a0b2462283e10b290f1641e8055313e0b14c98870b0c661fec2cd8f47081a10f41e29376868746747d442e785ce4e3211fc07f094d08f6ac3807f095103e61a1823f047a03e22e9c17b1c2d17067e481731e5916c6213924683af05940eb45af82d23d9a2d1c1110005159e03880948a2304fcc25442d885a020207fc0ff014d0f2e8b892472c520f2a179d07502d23e5a176c2f305d913962148f790b2906ee02081ba85e732e4179447d8b5216ac9c6848485ab029c16c82d5201110be51084b1144d0f2613882b2875705740ad83a78246599a0ebc1691ce903ae0eb80eb072b05a40b08f48869b088417f432189b213949cf991e858b2e8c2588b8084cb28cc5188a2b144e275c0a2408b9822022a0fcc5df0bae2e320d9c10f036506ee242846281fb505c29440a58376077a013d7630b82070435640078ca62ed2002c001000e001437b89112752003e1ce84d70af202242784005801e14840028567000e048c013408bae5a00a203ed64f2c9a052a013c04109ae06c43ad80dd2d6e5c64c42815b09e20f9498c8024801f00040038123074e003cbd69629305219942c885670e6a06c406e80e5009e)))) (q (q (ReplayFast.packedGroup 6 0x1314293939b080659a4941805d01be008c0ec824330c2610a06fc003000a32aa040c3952f39011e0008003000a037c27884dd09b6306c9a48613250a595c41b84c50c42188c9cd840326961b2402381552cd259b4071804f010200a488b86f90f0e1e140384047800600149e993490c264a14b2b8377269620dc9cd8515072e05540ad81a506ae16e402340df80021b2400180052692187438784850c264a149e984b502b5029e001800529ad00369af8fc28007001400184610019028616980a6801b001406f800d01fe06ec02081e500020b54332870f29b202840ac864922e20a7e6ea862e8377065494494da820320043cd405980b20d0c3d682212cb903fe1748003001a037c002870f29aa536402081e5261e056407f93a929863f3c22e85290cd62ecc31781250e8e0d2c0a882b5037503fe17481e5001a4ad400294d929aa000c06f829f06ee04042b78511029a0ad400080fe82030a7c3a182e903ca056400692b5000a4c3ca6c94d50006037c2bf8151094e4cbc9d48125056a0bb4080429f801a079495a800505d2145414f83d1275220ec1e042db85c619dc7a8842f226909aec939647094d079600680df29aa159c001c00d01be001400181e504d60b5494482d52de2064c23183ab09d20d248cb426b801a037c0f293a902ba01040c9870f29aa4d342b782db0e820d0413542db800a037c0f28193001a000cb7894c108c64ad49d4815d06ae579cc1483d10e8e1aec002930f0a2a02e419183430cee059c88941e58006003406f800503ca0e9416a93a925121994368815d06820eac16d80a10b960004b14917087570b5436886650b221c3c05086493026286a191c4b706450e9600180df001a4ea40ae8005261e00042db83a5001a00149d492891076050a1d2d2b500050dbe7a8900283cb000c00680050af65354c7a9846828719dcaec8f20825f37542d3862e8007050c00689f501be001438794d500020ba41b79285074e4da405c804126ea184c30d863101a6028409783770e8203dc001856f0d4a03fe11087b68007003402080df0e1e1d041bb89f5000a53541d380a106864da40d981270afe4d3429d86ad09e2079415b82fd07a219dc14480ff1cda427c8278165000504be9ba80a106864a2433b812e86df003400094d502860dd41d5434f8b5212da174c00d29b2037c002819525124da43dd42e38cee400a166c1672111047608e807e8563360c7fe84491fe5050e06f813f028600149ff422186863d44480867505c500961409356801b037c0128005001a530ccb9856f0d9219ac3a3870f00823f2c22e94d30696286a074c0c301923542038cae115aa152455f402580e2003436480df000a1c3c01282210e860ac4074853b0ade13c426284cb28fa01048658459009e11ac62391b3229503a600288a701d102a615180a881d30034012800501be5bc41668937055a03a2166c0250afe0034166800106ea5b341d542cd8562001406f86c9001a01c401282210e861c3c1a0834b090e0104317864d09860eaa158c00d01be0ac429d856f27061312158c00d00e21b2406f8005004a08842bf848726ea17ccb0b870f0e861be429396f1056201f400080e506ea06ea158c58f069618bc32484cd01ca0ac2110d2890e921d1c2b784c5099609ec1f194b2804b01c437c800d0d92037c002857b032a1314a3e92890e8e32748db802480e3037c006807104420b3426183a702b90b36945815c84435b34266407180e2003400286c90dfa623c06f96f1029e229c074c0e9306a2402074c44500ff576476a4071801a001436486fd01be1c3c2bd8195098a132c9448747009e5bfc30e80f700e20b2409884e480e31874702827a804b18841f181bc801b1c3c06f86c900fe0094074822102a21d0c0a680710df20014020872501ee00340a5836f0ade14f4278947921960b34bcf81ba859b491c1ee8680801b1b2403f80df000a00940a88527029a1be49848035306a003207fc83d00aa627c16292a30d7255b2074c00501be01fc37c8025032a062436487470c3a184cb64857b0e1e149c01a81510e460ba416680df00fe1be4012857b032a062436480052d92149c01a874702a2184c39182e90d921d1c30987230e1e187407b86212d9201c436e8c1b248e0f7464e8053043a03a461c80fe85d304cc00082e8859b1214bc641bba64a06ec4a7423fa64a06ee1d78900811f0d3c58440258376088406f800500020ac4012930f1839009606f807f044206ec15880010df206cc3a18377011e17343648005008205741ab80250ade22b486582b705fa172c166846b29664b5c45381fb043a4db40698ac909720f14bad80d3047d0b3611080df03760ac4000815d000a4dd41ba402583761b2403f80df0e1e010407b822105621d0c04786f90afe1a941668025143617b449483e50bba299a1a7cb8130e22cfa158c34102b906ee110808f0d921c3c15881590376491ca6e80df069201fc2938c85126e1d0c37c86dd2cda0e9c02e814f00020bf4a5c828901ff60d407f862b1d86416c053900b040e5b8c08b848c856301fc15885f10bda1b2406f822100821d0c1a7853b115a13c417e87be869f037c03f82b10bda088402089370e86023c364870f0722193450d42b1800a229c15842cd859a15fa158c6c900fe037c387822100821d0c04789ad0562) (q (ReplayFast.packedGroup 6 0x195cbd8443d8c12269a20ec0c911b10ede1ac83b687ff1adc38e43c1975a12c45c543959c6605cc6fc4349b0f205ec0b38e0a81130e2404440859ffa4dfc04242979252141425441bda02a12cc4d1906a80b30164842411d86fe1072044ccfb066d0166bd08f9880130024044852100b204940af811d0002594c065411d91ea123c2bb95348113010429084d70eb213c42bc8a6505ea022202cc009024a057c29084610002594c06580590a4211840a982972da501662908009023a06f40008521024a594c02c42878bf231ea0dec1bd2986054414341bd8002148408e81bd02aa0cae0998374837b135c9879375250a131427886130c3215dcc9384ac823b60543ac40859bae42a40428e72801300240a9811d08d606f4290852302be03bc0af917d0dc106f6004815300123f2c235811d298610ec7e7832b091e02cc0de432b80120474a6182878aee066a0ded8351f5206f421e4195991a2f7c9468b88830b0a8c53a40718a4211849874009830a11ac291811d3132057c1a496d3035e00240ca8287031661341d5880d00fe19d41e0829b191a2f7c038928d01664c52191c4491b510a1e08e852308d606141a481af001214840ca80012da6135c0af84f506460a1cc858444850f148c2908515050e032c284992719f2299a191c1a302be5cb4191846d0992032c67c85a30e6a0dd41c998348647145414383ff175217bc065428786560c8c14385cd19f2168c0a28673313e1b9c5d54195ada6057c2bb818f031a065403f839507560184c1a98eb060500260c2846b06925b4c290852309ae057c9ba84f1324e0024b0d86d7088b17d4065d17d0f5900262358185069206bc9ba852309ae00240fd84f1324e5b4c0c7830119f2032a1a4c18508d6148429184d7023a057c21d93830692537427284450076062c03083ab00fe19d475f85f5042e53bcc1a444588d6061426b8349023a13a423183dd08ce5374020842d088a55d46284445869211ac98784d708760004233804102be13d42818445306a0cfc26185090d59140e1c9837489d35304a6e843b02be14140c7818d09860a2cc1a44e580ba02fc2fe8cdd0fb21eb403380870efe1e5408694a2869311ac987818502be4a2c0008349306a01fa14bd30f251600041a4846d0876057cc1a8296869347dc1ba41959ce642a46eb874d04ae0d220c2c155023b06540c2846b0322057c08e444586ea0b44c1a84b2832b054423584e5261e4dd494286130c3207940ca8577095906560a7819483cb135cc9384f0832b11ac2729375261e135c2789927032a057c262832b015207920cac1330002057c0ca844500fd139609985d48993375c78d8e73131e4af2261d0a1204e0a5a259c5f91da91236492909288fb15dc252446b8a421186002875888b71c4c9ec41e5a0d63ea408d81e51b5238fc5f28fa888b351ec73c444586ea4a14ac59834887b3d3476a90992c12424a077d0a11e9a3ea476a80ef078b0344af440a983ca02a21a9c43b0fb20d4c3d643c1a1ba42a41d4910c86071eb466e87d9021a528c22480cd06050ebe8999481215903e607c83548757576478843a58b021614218966e872b00f41428dcb00fd0b566758a9884fb09f48d84265822a320a131c3992b1507e602081552f1e532a023c1f9008d08fe8ff920911f508867ff8fa50cea3fba0ebcf231e6619d4796412d85360a8c52a41178f121eac3c5879501de03ec09681170a5a43420e0ccbd2cdd06ee01e81c109c9042e5ab854916c503f6a7e867c817318cc31c8a8e80df01bc79a81752001029e06d936c80df05840dd4047972e2e4201ac2191e1a27aa001c003017201ba001c0050006011c364934b00de505c01a406f84c6042c0028003008e01bc1ca94d501fa029c9cd840328f21324121843b05aa116c0eb819d041a033c11f410b800a000c023806f072a03f49cd94db0216088207ec26300de029c07e800500064e6c16a8515256a099207ec06f29aa131c02380a728f20014001939b080601bca6d842f01fa1eb211fc23f02a2394c0ce423f97aa3cc46108599022a25b42d7406f80de001400188372986011a037c003000a20dc02386c900de0e541d2877b0442054437c823e874b00140018837008e1b24037939b0806029c41b832b144d0e56053804701ba59a2051c0a31f890cae80e96a32cb103f60e98e6d224244cc85080c50f19011e0028003008e03f4a6a83950e960cac987815502ba00042db43958cd663d21a4c2a30bc9075e0eb97a8833b40040be8e1c81fb067402380fc85d3438c99890ae833b0674131c005000652b20cec4c5014e0cac0ce8047000a000c9cd94d529b60ba4407826285d3229c9b6419d800a000c9cd804729b6001419580032736067420180a7044210bc174432b808e4ea2065c7d90f5a074c05180cb019a4282191c7870fb20a1c174901d089219d43398b75160e1b9c5b9426381a60d0c3d6826319b90ba60e98dd11e2244848998cb11cd90b4e31a96bf2855090e7088c9883cb0cac62541bd822a046c77241bb82d23dc207fd2f52885037e02e98f4808f0014001939b0d924f4c41b9349008e1c3c06f86210c2606f4c7a83e305ea52cc37e40df8c3a121413d40478002037c00180052692184c02393d3250a16dc0ae40df800600149a48621008e029c42d814f0c264a149a5883726ae) (ReplayFast.packedGroup 6 0x141c0cb805d007620d4937934f04ee1d1c00f801d0382160a02ec0090056001c0cb82650a0e148429180010eb6135c0cc8151055a0dd412b8341027e213441d8220806b00240a882650a0a141c2908523005600d4a9080a900ba17141b7419984ca00043ad877b033210bc8be8f10833309948bc8583145a05520cbc5210a4600240009263033203640cb81c283330004195815f0a0a141c290852300120004931875b03320eac0e895d91bfd06660af80010eb606640718153074654840548ebf0b9219da0ccc1170331001e00085210eb60024003827b04da4d14156427ba69e4a3c13cc375058e2292136c009000e099429085230002498c3ad802b04da09e464685b702da10bc06f90d684f3002429085230002498c0159657191a617c899834321c109b6004800704ca1484291800124c61d6c26b9347191a617c87080df02da09b415640df86262822003c5213162000401580070656057c290800900021d6c14883570a2a037c0d283ab0782627c0a283430d7a0efc8aa41178a060ab207cd1331cda3c447b689b100da045a06fc00922fe0ab2003c0010656628c0af80010a46135c290802b00120d5c00380e302a60e8cc7a84632a420f74b8080df0076062c13c869f01f20dd213cc5c71305037e29080090a465484b80875b01be1b5c33b8ebe81bf00aca6e842d08c60f7423384d7131a3142003c5210eb6148c1488c8d033603641a682ff07464ad400386d7320a171c66780de800f001c408913b1ee61a9c89e852d17ad09de13c928e84db09d4065426582464a0a110c58330be400473b8dd904ca3c7a069c27704e2172a01ac6210c263412015c009237249dc213802b0c9600d4b39930f0a421d6201ac70d055a09b413b862e80570884a8a80092372034cb39875724ee039c01580271076148429183a324520ac2015c009237249dc110951501a659cc3ab842701ce09ec01d848f092a0b9c0159293256a148c00084e12c360e8c01a86990d3e5b1430d82ad06ea07140588355026e00a2015c6cd0a4a00aa173c6d72452560c251427bace61d5c2138009107609ec290852305634a4c95a85f284f70fec33384ac844300248dc80d30aee0884059c0b305590886c3a81a28427400c2df8f7281a70024109913f01a5084e002875684235e5c0b481651ce1034e00491b924ee039c109922901a654542909293256a641c1b785f2832b18d4b5f8c2481a700248dc933b01ce084c914837724ee12bc148835702be06540d2852109ae4e0c0698ebf042218d41de8807100a21c43b3867d2c1e4c2c3298c0a832b00248dc857701ce084c914846d24ee10ec2909293256a641c0af819b02a219dc0ca4217842e05cc0bd8e08842f39840b88f6283cb26041ca41bd843a0b9a0ddcc132f7906762d38c2102d233020cac4591bb504163d887b30f3a1df4a4a810481df4b3c2524009801211ac29099c131ad034e26b96d3270616e2065c071033902a6a6095210bfa17d410b85ca80e305a4cbc405d8a0a141c29192b50be64fd42e498290b8a160c30f827b027a04e40dd8484804f124c47a40098a4211ac00480710152034c0a9966d024659a40a784d70002017402780bf2b7e079406585370bfa13c4a5485a101de241441f819507f6199c914990b1b36129c01391c50866022c1678374832b051415183431b1503be0778441032903be8ba842f0755034e05480710a4211ac00481e50442148c00084b301a6054407794cb0ef503be0778195a2fa3c6a077c44101de45d43d240d3800212cc235815530b213d428a800908d612cc06985cd037a065415882e91f51065628a814506060d0c8ba933b032a0ed419143438626627a181cdb520d6112417441bd9fe6059c2db910881a706cc06985cd07b60ac422394a9097206f454f8043054a5a1a174c673028a2e243738b08844301c411041e5815201c4290846b26ea08842fe85f5042e1b5c942861303ca172a110c46b09ea1eb40f9d4b50f221e7408340a980e2148423580090152054cb3681232cd2053c02e95210bfa032e3c380cb060620fa054c0710a4211ac00480a9261e148c00082e902a2024c0489521044202dc3bd81a103e50ba626b846307c60dd40aa85f50dae116a054c0710a4211ac9878523000202a40a8880f019502a626b834301a60d4c66e87ad2cea0ebc283845b06e9021626f917880e3148423580092a2a01c42628fcb099a45d402e951b01b600048f08085258202a42dc853726ea1b5c22086ad096a20ea054c08522ea4fd417485dd015211022eed3750ced01c629080710b7212ae26b938280e301c40a8852108d6002426b8523270617749fa85f306de5bc4715848f095607ec7f490031b063ea4753840b16c10dbe33b836e8be712dc75f45dd8002148c03881510a4211ac26588f52b7e1774054c0a912011776054917d1da912ae33b8169227901c6038846b001213d40aa84552986117423685dd139e000425545ddaba260d47a68fa928ca38fa110c5fd044217d22dfd4651cf116e62fa85fd28fa088610b922883af075c0ba82208b5f194c4f845a9846e315a1e4c0cd3305084e10983c88b4f049c79845a38e1260422ccc637193d14461b28c5889d307f4a25427d870249820c8c07904f900960c88024820f043408344e589b65cb2261c6d5120d12ce37c967e888b))) (q (ReplayFast.packedGroup 6 0xd7401b4433886622aa34cc35d0fed065e1ac81968b63044434c443986b62f2203ac07508710f2e2d883ca8d4318fc44a469f8d72219a133c35d04cd0cb6321832c8d33080418b451d88121472345ce0305591a061b1882c8cef013c2634673809e1332338c6db238d19369d4950a8b57604c2d583e48c6728ec1be8a1288c3118482440858b0602142c2462b82e6059c792462381ca4682253c159094d027e3118167013d18a6af991e08c473eec0b08f568c3f001c001461d8d7a550c37244bd840612f2287c67521f913ae37b811688af143cc9384ea8873115c21c4619958e2b542ac8ae28c2b00bc0168d5c840b081410581ff200917f61898ac288cf337c1be82768227044c233425584aa170c29b45f98bae177c572429faa7e0874324829e84a7072431f82528beb1af418982b906fa553ca4345f380a601441928d028bcf0e042e2914f2b35164635591f10b2117763838661045221ca173c4d105cd088e1118f248ba70a4c54443f78702566c8ec92e481531b64c03963707ee02a22e4c65b09070fac414886d09062e1c19444e18aa61c2432d84e08b8b0e0492f45c19822555a2dfc0cd2f0516e631c8295045209422cac22d046229622a3d53d0cfa020c20c993a83df1b2c2f881ee8a831b643e58c7c89c30fac2c484d125a2151c2a08849012e089c43684e1051d00dec7f837d006e45848ee85948b6f1fec02e45a78d6655022d0c2bb1091165663997c88a2319242884591b0020ca22c7c4cf09d9099e1bc8266870f199cbc24339870e0ce22b4c769116650222a0c42123ce6562292c4db277114461f1975888b70e3c1638c3f08b61b3c9594507886e10d42834509871e30fcaab87c91869141e3c780288a0743dc27c90fa857718dc15d433d85720cf2270c1e30651132698587190c862a3a25cc71109b23ad225ac6b71a5d12ce35b86b5164d0aae11c82aa89531b145a744a386fa567c39844958aa62e9a1d8c3b11f690ce6acd916b06710e2e22d86a9071507be0f7963688d7187c31484a88803051433b95b6879b100494383cc87630ec485a83b520e9058e0b1947a88cf043c0868e9e88c30804105904488b7555c223c2c7088d095612a8cf888b330442764447985a0d52219cc2f0a8910beca684ec8437086c0ec442d80b6132a1e0c3c10b810fee3e4831e84470fec1d6822287f73d0c1da8f4e87eb08ec2164303ac520c0a1d9c6cf2a5d0ec61d983b120cd0f6e00a801904823df21e0c16102ce3d721dfd0fb076642b21d7cc11277200a21d5c0ed25990e8eacc8bc3147615845d640ef81de174cc1e439594ea3384549436fa26e13ec8934353ac523754b8b434f81da64fa1a6c69d09d50d16c95966e867f192cc09432f8dd21ab204dc2c90d9e026a195c5d716b90c8e0fb830086073754144406980d601a443c402b8c8600aa17fc6bd11321b8a174c88b13210b9e32991830a710b8e3858c9285b704d42a242b1857e0c6c9f086cf31a90a5e1be8a1684f70d941ad8af884f318d432987d684ef0f045fb42718d6e4e02137c6b70b5d09b632c82618c861f5a122d1690ece0cba110c4d9074a1502109d3b10e3107e635a956883db000454941d388422114c8441d18ed214e20e2d8892821070ec2e8b56833306643fd41bb87320c020d1c8bf03334b7cc8a9162832f1af41be82b932324552085c10b167d05b60af877b0926160a0a1cb5f06fa2fda08bc12524c503e607785d3244d03be0b381651cb5038e18995332a5609143fc87e92f8903660f6830081a749fcb5940b3807600fc25240a983ea00a2051c39b2a0501c61be838113f101761bc9930806b4cdc5e9402b8c762a3a010c63f19e5007e45882611011002632f8645045a54ac9f7927f0d164ce2003c0070c2a002400f802100561184942402b984e0ab2010c007003e18542908960803f001c2c785910a421d6c33b98d6800f001c0048373055a1484932801f04ea6154180401f800e148423092850c32184c0158297000e148423092850c36184c00493752e024c3c26b913f055a00ac27899272a8e007c01080e30bce4a0a010c2db02be050a00fc009000e1484230930f26ea135c27883e500425e7cb8082ad324e551c1b9926504ae44fc01581d3003e4a0c0a7998102be03e40fd81d10145007e171867700e23afa00ec9bd12be23fc288893e800f002400e8265000e007c02e85070a0a148c000803500760364250849b05fe0e8c10c82ad04de02c41ba8713015204dc1a281c5090a1652054c71304de00ec452852f059e07e42ca4035800e01742b48505003e59cc3ab8009003a0994236802b09ea20ec0548151006a110426440a980020ab4b76862d0f1e0dd429788f306a90176003801f2ce61d5c004801d04ca00ac291800100ba00ec06c82ff0746086405480772dd209bc1ba8137068a07140dd83f5005102a600482652ce61d5c02e800104f20ab4004405d8a46148400484a502da0fec949885d1d7d007e004801d04ca001c23684f5003e141c28285750eae0ab413a80d30a42000494985b70ef62174109401f80120074132800708da00ac27a852100021d6c156866f04ea09c425284a92452142430c862925260dd42db80cb067e084c242834e803b001c00480b3000e15dc015801d01de053c0d1401d8012000408b40078a421d6c0158009000e) (q (ReplayFast.packedGroup 6 0x1e6c3ce87c51002041c0f584f509fa155c2d990990a964a1c2478b48822b42a422280251f52114c0a68ed51b52043407d87970f02045471f827f2d2e428421d93b72a2504560128fa908a63b542228115213259b4851840910ad045622280251f52045485480251f522a1c71f8ed5004a3ea408680fb04fe1e5c850878101ca122cb709696893b0344b2e448d8b7a127420140458f4e1e744208044879b432c0f783cc88a7057c03f444581da3b52166c4490976603c07d427fa9225a6a08ac14d1b5104262968067177d01a62459386804b3b54aec90a91daa03b408a8da9004a0c340d2890102d242b408496f12142114c0af8077088a059c6768ce902ba0d5c1dc88070892164cb90882f0f2e12ec26087810caa0f24043863900d104560b490ad034a2404166810902be33bc06a96fb2ba257c413f8ed52132159c21d8789091900960d28109106600940a88da8804b05a485681a51202057c08482cd1daa03b4854906b2de242842298077088a0454224993f08c20c3c01296432cbd114e2098407081a428c84c9093093e14149c34445817e034405b84932141045608a8ed487d31ea422987a907d1040608094b4852b08a414a84449123349c077834b00f9222e09f81c090ff1484cc240458f62146c02281aa90f705ec602962a90ef19acbc891cb330d19ee441867a90e70d74a1588b1115222d43ef91851016267a406c643101a5c94126477389ae1dca07fc37901fe01723a3c37706f21d1c33689fc90cf0a4c43f83692fa9081e2cc82068a0314040014085810a5c2a426c6cd0e851f8e8c2812906f631cc75d45b786ba08c463586850d1225fc2db4745800229a236bc6b5285516b631c82a3082f1f5443887e286d70dac4a3814487ef0724810436b8af20fdc1b5870d0f162a64598831306b2135c36d86f1056e1b74c178ae3082e2fa42b6c75926e9105ea8b89892fd22fc21fbc36b0af215b42bb85ad02be1af420b83f7162617f61be858e87ef105c26b870d0aa21b6c37882b7279622ec8b483f706fa671453443f78aa24f2c45d916907ee2b7c54643f7884213d42a8837d07ed105e36e935c87ef4f2c45e8861117e20a432f86bd062617d41fb841686d716b42bb85fd06d61af436b8bab16260ae41b0970c8daf0dac2fe85ad0aee15b42bc855109ae618436b865f0d7a4f2c45f88bd117621843b3884d0e8a2a5c5f7822d0b12262c9c98b888e8b4f2c45d8767117a218435e9157101a4e4c53a46d789ae1b5c19398610cbe1af436e870b0eaa0dd49e58d211a4622fc45d88710ece213437882b711221d1495a84c521e663fcc5347458b9a1d148b8865f10ce4f54ab4486797122fd431b97b8909b1c2c2648bd7152e2f9c210822d0b0e666a1b5c5fd0af22ff4598815f2bb20c4c15c836b153117f636e857909ea057c3c5875505a20a1a2d6c6dd0af213d40af86af0d6616b4597878b0eaa0a1a2d6c6b10d661a142bb85790aa21c3426b85ad16262cc4593865f137e29a42888b0931f24f2a2d6c70d0f151076b5b8a8e882f187420b86e287ef030c0688480808f2ddc3628729109a10741b8886723fe22fc461880b008e20b41fb8b0912ea2de42d6982d0aaa29d4156858130d621ca023c7290bfa0dc4c1680468bfb0dc43ac9188808f21c4000872710ee2c2430982a30a160d9402383b90db24f342fe40a9b00e00fc054487794f22a3cba58a5290e70d9483a43f7883a60b455f86cf058e2ddc362831b060e078c1fb8a74905b20b4ca14867883a21345bb83710d8a1ca44be8c4d16fe155439788bf0faa219c586940530ed219e4ab8b8f14ee5ce4c168ac0883b2cfc42e8373280621741b999ce840f194c31c835b045a10e415193ad12ee0ee433e83bd040e105408d841c90bb2c244268b8516ee1b148ff88bb22d254ac53a458f832e145415c83590d66163c303435386a658a410c986e909b0df41c08383167e0dc4922982d13f5212e35786bd30cd21165db8581055a41d241fd1690ece31b402e4397872e20f6c70882d86e25ad203dd3a300f602f2408c6cd101f135c37843b589a2155c75d436b8d6e45bc1b5942c875b0eb46cc83b51ae90eb66ca8dab075a35ca406c6430e31202632a884a8ff35fa45ae47f7941a56d44f947e392ee071cce647d986d24e64151923c8bf317e46618aed0bbe2bba2fccae90bf22b9a3ebcac516222e4cb9c8a7c882f105c955400986be00223e5c553104901ee03d862e8ef31504892465d8b1219743bc47bf824e503a3ddc2270c5d1ede05380ca8f67036c9a640418082607214fc041053d170602085c087b701041ed43b380820eca197c041065d1eb6020952e8f570104abd412f808204ba3d2c04122951e5602088e88f1f010469b478d80825b2a3c5c04111bd0d4602083508f130104bc747878082244a3c2c041139d1dce0208a648ea7010444b474d80822fca3a5c04118a11d0e02097d08e83010450d473580826332391c0412da91c7602097c68507010414146eb80824e9a374c0412c651b9e020960a81ef010407b42fb80820bea372c04127ed1b860209556890b010424246cb80823df235cc041115918be020862e8d5b010498c46a981a25e0a353c4130a3e4b24a5a46a5857e0c1a0ebc6b70d6a2c2a075c19d287a03ac0eb45f586b217d2173c55505cd0fde33083f6806f) (ReplayFast.packedGroup 6 0x27bc50486a1146102c604880310066284c319874f0e8d0246018870d0066284c38588db028a27bc1168091147628d400081a10c72282406f92ff0d6625ecb8a9533038e28c44fe83770b5247e4323866d0b9a18bc20c954d0ca219545198a2703ee12648a14091806205140198a130e520df435e987706e6163c504407f861a4812018ca390066284c51a800114123f1c4549185006254ac4f74031806228d451c86350066284c0008a0906c23f1c458882910e222a48a6918500fe03a4b0889fd115e1fa446d83770c661b5445397a70eb60014048830d07521c042e686792fb617fc3288a27095e28ccb3983cb13de234c5184091938e071c948894708b215fc058804381220fd2018ca35147218d40198a13000228241b08fc7116220a443888a9229a461403f80e9145e58444fe803114421104021863330360442021ca211f8e22d440588a9230a22bc3f488b1104600cc5098361057200c431a88d731ee1a0419b860b046a08cc095804303720ee41de8195061e0c44cce41b9854e0a940dc82df05c20c443b7877d0f7a1d7ca5383d3039906e6af4908f0775010e021844d061104464fe8a39146a3f1c45888711052208c99f81112d725e9a088c41f0caa12c4cb884810bca113a074c0331426136492d85452cae28842188551144e66b415797b914760f9c2e6856b305228ac1f58a3280ff28d40008a090066284c51c8361057200c431a8127116e08b44f7403393de28d408886e1099e236c03f813b0b8203a45048365027e28bc09381bd147200cc35b916f0b761e8c4588a2103e206e43ea89fd22e224b451841bd858e1c4c4088a2b11b61b84616807f027e28bc09383712e325c4c5108a3b036b107c173411181d228240a28a3512f628c44ab80e91412051451a897b14626024515807f027e28bc0938a390eb600cc4db98c111524c0c51d40e9800228d203fc07f14720dc48ae872680ff03a44f7871511b6095c1498a35055a00cc03f84470dc21d6a074d41513f900ce51c8031000228241bb836700660e4451d4033b0ce1b143568a2a80631adc0008a08802737d4019803100263954aec877b10760d044b14031806200ce01980cb82be2502018c031006757646fa4031864e0144027805302be1dec065883b00fa14ec0198e4d18aa0bea009c11106ba04441b480e900263874018814d009e014c47b9361055608e40128dcb121d04460098e1d006203a4ca2814d009e014c088896f26c20aac11c811f94ba0092088c35b01d2651448a40e99bea00f4716801900a603a427f811081d300c46fa835700663934028804f0032014c10d82ef1c524cd416c836912a500c66a88357007e399c01e8e2d003237d40748e290062047c78681dd231239e42da97cb12920d9c4ea411f807a38b46fa80e91c52006402981db1bea0b444dc8797007a38b40748e29021a004c70e803f1cce014c2d28e790406102c5679981004900c66a880131c3a013c029803105a2047c12382b5004900c601e8e2d01d238a40188f0c823f398c6a889b90f221e5c40c878107d200fc73383c3080a043407680331c9a00f4716805129d610ecb24846d07da587c2228e7881d3092427f40319cc60434076803f1cce165c8a380fa8027006402980e90222043c01f8e67007a38b40288053006207f40da8e63037a37d408f87970026255473641bd807a06f471641b5807a38b40da81bd9aa2092427f8df4836b37d401f8e6700a2013c02982ef08762492074c03f1cce014402780531bea06d4074861700260bbc21d89251cc506d61688df513721e5c4098793005e043c0198e4d007e399c01e8e2d003212f473c81b51c520b940de876f03fe00940ec8e6303d600648e441d98b4a5c6a0dec03f1cce01440298c55080a10247318e6f0b4a527c24241b585a237d44dc87970f8200bc087803f1cce00f4716805100a607f40da9177039e255492a8d510b2e39b420296dd1cc500ce01981bd08a637d20dec01900a60b44ac4811183b238a2057c04f099a040a019c0af02220b4401f8e6709f639bc27a830d00321ed436e86cf0dfa00cc73181dd195d02be01f8e6709f639bc27a8051015d044601f8e6709f639bc27a8051022202be0578528822300fc73384fb1cde13d40288e6d0a5200fc733803d061a0c0427e8e771c5a080408886dd0d9e16c418387ef057e23141eb40339cda00f41868301007e399c27e8e771c5a08040888033037a16c43f783d792aa387414cc18f128106f6186803d060e0b1c4b183591caa56240de8e28815f0c3436786fd009e133401f8e6709f639bc02884f50a521b7401e8e2d003210ec2228e4d022208042308e63080a0f0c4b683d7102a1f343f885b105a2144401e8e2d1e1a38a405784e9053216cc96b802488c3014429486dd007a38b41f18df5296a1e643f885b105a20b5c7868e2888a750d4083444589ea13ec73786f90a5107ae2cb8864823f0b644dc41158826047c3b84025804a3ea403f8115120a3d340b99089138641ac0ba90ad08a63b540f58da902a65a2483c909917961e443ce96fd2cda428a0f5ced5004a3ea403f81151e9a05d4856890501ae114cb3490a92146524c3cb80270f0259e48504115a15200947d4807f022a42b40be8e3f1daa03b40bf9089138641ac4d68281208a04442308257029a36a4b5680fb0f22))))) (q (q (q (ReplayFast.packedGroup 6 0x24ac1708914840727049a8870f0036013c02982e7068219ac99d84cd261e27544ec89a10006080c17b89cc8683006c02784ca85cf006c02782e72676132a173c01b009e132c4cb9351135e1c3c01f803b00a619ac2a189a505ce4afc4d98203000626ac17bc5f70b9e0bda173c99705ce000c4d942e7807e0dba00dc01b1366013c02982b518520092137c04f007a00ec02982b5004a0a14173837706ce09ba184c13308b50bde01f803d225613ec82942d98daa0e4404a4179925e0df448c410386fa258a013c03d05b1006e00d8715004e1d5a04ac2c72565009e0bc8051009e00fc01d805326a21cfc01385730a8615ac0d889b3130e00c44cb89af00220fac09f896306f60ad448182a320f9009e0bc873b0e7e006c013809500a2013c0d8871500762514081851301de00c2081c03f0076129c2bf4095804e05e400d873f0af2340c39b89a526a226bc4cb8589009e1b1c26889b30c6a540c1fd86e5128612d44b1402782f21cdc39f870f1a06014402983250f921eb200dc10313761b740bc804f007a005400d803b00a6009c1848cbb26a21cfc17782f7056a02541f282851b962af447c893912f625e2184c6dd0eb25f040bc86dd0e7e17ca013ccbb26a2274436e82ef05ee243c4a680271389040e4dd89b302f20c244e08103130e0d0425889750c96480c4b181d11205040e01f803b12521c9c01d803f125227041b983710206258c481847d0b32074442e4341938215444c383430e3e0dc44b1890303a20d021a1d719068325d4027801500a6240c15a8095007a00eccb882a3110238dc8208d9f229a0304032999510f63b2a184c74f02890b9633393d083775834440850a82f300ec01f84a5130e05e40dd9351007e00ec4d289af1352265c1f58ca90062158473280992f4e247a0ddc179007e06ec2a982e5132d06ee0bc9351007e26bc9eb899707d606ec88f8975096226ca172c6d32c3506ee9a889af007600fc21083eb1cca06ecab7884910da45942e682e5256a26aa172d351135e66444d941bb824e05c4018839d2ae905e63ab81bb007600fc252898702f21d3c4e0417980a2013c029875926a205e417242f78c8e006402982ef2ec10b96027803f0076014c4d989af028a175c15a890305460d1a0ddc1bb05c90bbe00c801b06e625440dc8c1b28d90b9e47882a3129906ee01f9535037600fc01d87290206057c173855f2bb237c2173c93d05630dcc4a882b130ed06ee01f865f0e52040c17381bb0d761b14b0d899685cf1ca408193a512c506ee01e803b06fa0d6415c8c2b191e47f4aa781271176200c0cd9169034a2b7c1dd88eb061a06ea172c03b007e12944c342e185261ce216cc31b0d490aa62c192290b0109a632f8260849304fcb2b42478ad6319a11ac72109b20014276423381221b243a786fe84471b243a786fa8437174c568407f8ba201fc9b2409785360d7431a870b0cae08c41bc821b0e321a1434480ff00ba025c3fd887110f2608420c920c843708c432b870b116222a43ef8871230a09a4c109803012e12bcbd24203884e00041014207812e081a059c03b007e02cc9f88672840f12bc9884203a56a0a7c8b841fd8c6e65dcaa597b883d7254c1ae893283bb3f340a68dbc83b761442a4856883b30dc43ad41bd884206f20e8c6530c720a8c116960d06b610e44408546837b0d7409487e306f622a49fc942b0ffa1a1c0e841b9ae325adc1f241978416083c33c416d82e2397a02bc6e900ad009e1899516800f4eec013852112c2009c0dc8583037a148428281d9000e0dcc0a285150d5a192c38f87b902da28345258197142d0766b368759261e4a14b698928837b0734013d3bb004e148c03dc15702b603740d840278da6009c39f930f26ea0764290850526fa5b7c290861f26ea135c386878b114e0bec156814500f6438c54d85f90526009203dd8270289009e013861f2775009e36989310e9e1c343c585f30ee60b2c26b89bf0e761c7c2ba86ad028a4eec28281db03ba00c40138153251659b4bb281bd068619fa013c301028a17cc0089479004e01ec3c782832eca0f0412b9143016e627c66f853706260eb411190c120ba038c03382a883bb051438695bf1222478427582f72be607ac0088a170fee28fa0edd3bb0e1a1e2c36989310e761d3c38f87730aea1ab40ee95bf122213ac17b81eb050a00440ed41eb80f61e5405b41dda7761b4c498874f0e1a1e2c2f987730596135c4df871f0aea1ab40f58153251659b4bb2803103ba19fa0f5d3bb0602141436989310e9e0514386878b0e3e0d5c3b982b70d5a14341e881eb142e28341bc8313140258a44f9886322865d8c51f41eb8c560dec1898afe83bb0dec66f41db94020de450b41d989ae115a0e6c94730ed06f67a781711c8106e626b8545086a1c3421b917324b6595c2b5874b0cee040a0d0c44925d5065635e85fc825708a42d641118e9e4f4a06fc6bd0b1d02c626c90b6812314840014033a2d603a2018ca35006202440198a1301be28ec364874f000202c49ba89ef1412008451840df81be00cc509837d0ca647f445f88bb11861f544389169101627bc074c65306fa081c90b40df81be28ec0188a350ca600cc50989ef034208b41ad8599087218e4b06953d1442020c44084190c9647aa06fc6bb01621a3c01880910066284c3a7994526ea) (q (ReplayFast.packedGroup 6 0x16845ae42e580022bea170c6af32be00c216cc6af02890ad631b887105760cacbdc42af88765e9c1578bed19be13142b584d9114e1cfc276864d26d25364a6a82b507a90abe6138b6309b242dc5f682d9055e2d1a16ccca900610abe15798a5169d0abe20d82af0c821c1438a866d0ac2051457d86c1073661a48ab88b1115e2184cbb85cd1f5a2d74159c65b2fa6089c24142af8c821c545f68ca90cda091c3648b4f00622d1c2b082b330d22bec35b8719116220a45af82bb27820aba159c4d90e1e0eca0f5c2a303d50aae1c1837d14310aa62a88c6f176d0a660238b8a852f0dec1dd42939f5a1bd4191427d8ab22dc2137c383052d09b636d87ac84d3011c5cc412b86ae04aa0ddc653037509061b1822d1019026620d80990cc608c438582930c8a501c10bc0ff0fba1a4c8ac42118e9e1c92101c35d107d07ae156802483bb1acc35e861083830a6c01240138026222a0d8c01311c9066e00985c0830f004c223417980260e2a0b1c01308b1051e0098432821f004c1d7410380260702045c013011503f6009896681df004c2d440cb8026314a062c0130e9502be0098c4e813b004c27140958026312203ec013188901860098c4080a7004c61d40518026051a027c0132c3100fe0098c30807b004c18f403b8026305201bc013085100a60098c108037004c01440198026018200bc65301f9005632581d08027014400d80152a26004c00c80170e5200ec018819d004f001c1d24015803600dc4d7801305de005c3618013274a258c4a18359002a0e64615891e802b004c9d28019003655d41a084870922005433940139376009c4a186b700261b3c01f8367007a258c1c78094807b005c00986cf003600dc01f89af0d86196400c803d0706616c481403d802e00f446682c7282a0c1c464830d22a2231a01fc01b006e009c19381eb002e250c35b82b9135e1b0cb864037809e00fc01e944d0cce132a009c027002e0064394805100a61d5419285f306ee01f44a1835d0076004c00b891b100a226c45d8037028901f601385f30036006400b87290eaa01f404e838f12c5027600b88cb119a238c1c688c930ca231a01bc6bd062650448aa8f55109e0eea013c9bb0036006400b8729004e1d5403e80370d7a051203ec0510076057ca89877a806f02bc04e801700761ca4013875500260afc01b803d00fa0c1c1868963028a00c41ae839928b2247c1dc83bb06720314afe407d806e1b6403e8016815f027400b803b0e52009c3aa82d10032085cc188ef4813b005c01b810280fb258c481826d135d00de00c93610c5a59bc00c93610472014c02782ab279e0db401f803b006e5b9c14c807d248a0b8203ec01926c208e448f89a5002e00fc00c936100765b9c2a899ab117e1f7c3ea866108da4f3c1bb8053009e0aac113836d12060da43218293243a166c433403780324d8411c80170e5200ec01b8551262a1a6c30c819b034a09f466388fc806f005c027801b00324d8402982ab06da1ca402892452a26160c1d8803706361d5201bc3bf200100660658019006e027417780af002e1ca400d804f00a6132c3ab82b5084e009403e878512d20a8c47b40cb813a0bbc00b8729003600f401d80530c26186c3ab9617004a0a2403e409d806e258c04e801b009e480c32584cc815f144c09f8962813b005c01b87290036013c01f803d0076014c26684cb0eae109cb0b802500fa0a143379187263e15441a5896f04de25a203ecdcb121e0a4c493403780fa005c1be81270e52006c027803f007a00dc159927f1186027432584cb261e1d6491582e513a20744485409d8ce6006a03ec01b006e5f043394037802e0df400c8127007e00ec4dd86990aa2240c134832d130e193c9a984ad084e144a00cc07d026604d40938017003226944b1899706fa058a00cc03700fa006c027857709950056386801b002a0064325862f05ee090203ec09d006e154409380170e520144027803d00a602bc03e88d50552237493888bb2472487c473853506e2107cb8c88ce815f15440938017027e23341be80af24fe230ccca88e0815f4eb4463409d80a2013c0af81b102be00dc2a88127002e1ca401f803b013a04fc07783770742450c00b8963135e31c445d9169275a240a04ec15f006e0144027805300fa014c027815f00a200ec4488713002e1ca400d85830922121c399862f015e192c3ab4037806e027401d8210813b032c01bc051009e00dc0d2810f013a061c0d8409d807e00ec0ee8ef12216440472d8065018203b408684fd08f6518c04e410f806e053c00b810f026a04cc1bb8729007e00f41c0837d02f2257449187e112b24de44ad410f87020df446496af119900de018813312c604d4093977306ee00dc00b89a524fe230c3fe8769007a1fd4b848997130e48a491589ae806f5dcc1bb8017009e00f401d8053040600dc16c90551ce23fe4087886b056a429216cc0170ab2261c67394192e3a250a159d419128500de01b89ba84074eb447e41638d8a14ca00bc017138102cec628882802f0b64101870f00360144027803f002e005401d8053099a132c059843b08da150c335873f0af6052c17b81b10022232415983db11c2233414d83791e861bbc6cc81631c6507ae0f582e706b225ba17bc03d0076014cb0b828485cf0d9c0f540278d9e009a170c03b11ce) (ReplayFast.packedGroup 6 0x3ce87d8eed01e63f0c0b4917a81e743ec77693a922f6057cc2187b326a620dc5db40b7906a0a0405b802481af05d408440c181a2030c8798e5509260302034c06921d1035672a848f0183348c06780c9018641e46dc8e552996333c22a845d0dcd02de0ff904c816b519c83c40a7b0d60092033c0f302c20344add406587520092031c415082643f407e90f6809b19241f1957d256a109c234925d01c217ec00c852709e5002e0268c6500ce345405a83cb077e32540058c23029a079c640400b80ce3454632804d07960efc64a80e5014e02d407683ab074a16342c58589296a002c3c8806300ca20646218717035602da053c15f0795019e03380c1188623d40264067809a030462180db020a343406b8c2318ca03b41d5858d0b16162423684931a3613f41f9881b103e20843af87cd0f4e019c95e8d331902057c0bf8c95014e341c091825705020064c9e8cc88183041468680d71846319407683ab009a16342c58589018201943b2875f0f9a206c0e7846d075e03541f783bf1a3a012c64a81e90246039467c8cc8839f162c2c68c6501da0eac06b8c2300ca1d7c3cf95db009a0eac63280ed01ae308c2c5858d00ca1d843bf83bf192a0c64b24410581ae308c63280ed075601340e78d0b0b1a162c1e396451a3609d41fe84f5020a310c032817d2541041611281cf1a160f1c06b8c23009a591468d827507fa13d406d84c7087604140af81750f663202112c0d7184601340e78d0b078e591468d827501924a2c64a410598ca0e9495e81050f3e08943be8c952cee5ab4640427598ca03b41d5804d08da123c62180c100ca05f41d740d7839e342c7e7804c81ab162c2c4840b07dd02d627a804d039e342c27c84fb1a3601a4686404d816a01340ae40b581ae0b0c03b8d11009a325406880d518ca0b340af816702d202d46838d1b050209d4af88cc919ae34340ff8407069d0b36688804d192a127463242c398ca03b40268c95188605941e28d1081af013464a8c811a220344afe404d874a16342c580d7190203cc0268c23005a019c3ae879129463192026cc65009a345468b80dd01ae320407983a50b1a162c01780fb00161e443cd806300da200462182cd1a36598416142cd875a59b20f3c3a50b1a03cc017858b001601b462180fb0f222064031858922f657b40af8d1b31525a240d5c46d07e6343206bc3b1009a345468b8c6501da048c68883a50b1a1624066827f01f6310c3c880d7135a1f1400c825703f6079c3ba8cc9082a33e468e404d809a03b4632404d809a32541d58d11082616342c581ab078632041668c4305ae20e43ae806507610b36688804d192a06ac1e18c8118ca0e940a696ad184611b468b80cd08260b321e1cc65082657ea1d5c02f18c906ae0d5804d192a34441d58c4302e2320468b83a518ca09fc1d8c14d184506ae0268c951a2206ac63243ab89f20ec468d41ab839e342c01780ed0356346c1d584f509f60ec46868c43270e031c23683af00ca01b4611814d19010ebe2c6858b1d050eae20992bd0f4e210416b41ab81da104c27c92cc809b344420980d118ca013468d84f902d20eaa026c02f0356308cb2e815f02ca0134621882128f20ebc24f8d0c835703b40d5816518860ec4afc41ab81da00bc1d2858d0b1606ac3d8879d0eba4af40328c430763073c68584f509f6579c68643af8b16162427d83f0839f073c68a85870b160ebc64b41cf875e162c2c383d9078634441e98c950246039400c81fb18ca104420283b11a3a34343e381b124f61ef467881cf19650f4e1e18d11077e0f2eaec8c6487870ebc2c585870ae10f061078858877f05840b281691902310cb788d1a809b0e940b0816502ce32046218d07175e335c067804d041607fc67882f919910ec62c4840f081a10442028d151a223474686812301ca33e493d8cc909d232ca1d7c8170f3652d463243ad8b1a162c0c4818d1902310c079806d0eb90b5e1d2851a839f16342c382d7039d0e960868c6487171b7c74b436f863619c21b1d375151d0d2e9bd91d3240d0a3e33481f722865f6414783f9015a01f21a3c6cd27690d0e328972a86831acc1be831312e10ce61be822d06b6625a195c11b0f050c8e1bf8f98863f5f0c19142f78e12108440442ef87520932005c00b2ba50b9e2ab888885c34a440f892db05110ad6836873f20e90abe1b8971883432f3c085c55d0061034ec67838901a5001e08588a70cda1c3c5b1874f028a2d7cbd385510e6e0ad400082af14da2bec5ab82a306ca1acc189897b16b6191c3a08007169e1b0426881a10b9a175cca38b5c834318dc371972b1142226c30587d510e2487c12881a10bfd0ad6453843b02162d8cbd387370aa21d3c0a28b5f0cda605c2bd8b4f168e337c00086c108360ad45368afb08862284cbb897b16ba1734ca38b5a82175e9c1708b4f0e2a1c3c21d85510aea15ac5a38b570216135c1738c8d16be0bbc35b82e485df4d0c458882312d60f4427742e7969e190435793432ac222bc346886105ce45543c58afa85cf1abc9a188b110461904ab084d50d2a2d3c38a99572bf21e2c57d986906260ffa170c2e7028a0abc5ab82e12682154cac88b4685cf0b9c0188b5f05de0abc5ab42ef8e2a076c000986885cf2d7c36486410e2a19b421d839f194a5644c0c8b5702162d1c2a884e132b2))) (q (ReplayFast.packedGroup 6 0x1b74168815900465a7ccc097a7306a1b54488800524860c1cb1480a102a60c4c03640238062008cbd39835055a0202011c0050046191c2174023846a0014018870d0e4e4a141b88023298a058c3a080770cda1cf4c1a82ad00b1056636e800500620b44386864b2a165c64987837100f205640a78023298a058c3a0990100ee19b4335873d237260d402c415982b21b741688079261e00c4bd3868b306a02020acc6dd05a201e4002950b2d3e2444cc084f307c607a4bd3983508bd01e6002930f03fe1cdc39d873f00f224440db40798e1a192c0ac862f2a165c641b887410a4a00c40088079032201f418541ff89ae13b4002c61f000a1c920fdc359052d06de921830481fb1afc0db405f8e1a191c02f83e101fa006a0fcc6dd24ad07de1be953283e720b455c41e9979e0514546897b17a5079e0c28024839f2c345a08b8f004229da0e5c14516da0dec59d8aa5180e56d45b6418b86fa008205cc18b12e602e20e0c2ad038106f61bb831e836f175c1a141b1b2e206aec49888283270a8c32988bf118621c440591fb0a160ef41dc841501a2083cbf9418986fa194ca3b872d2a7a0ef41dc88810842065c08d86790cfa178435441318b320054023406780ce06d208ac37d031102e654780b90d62177c2cf81310706563ca8394f92aaa189445f88bb054e0a9418992df22d229842ce81150f86223c0e581b7066904c64f2834113cd010e09880ad0085063e75a81f70f4506361c189fe83170a8c4bd85df2a0e06ec0c4c38314090606034877882ff18e41ab841682ef4a5c397417182520cf20b7d99110be328a08cc22d02321a443ff40f586f65cea030c6ab059203d4030407180e200920b5c6db0e85001e0038ab882d304a41ae8557076a22a4b0786050c061ffa02cc05902d206040b78e0a82d338ec0b58fa480db3cfc8318d9520ce01b483241578b4622fc938414d9ec23d7433a8f42825f458ca93825280af19bc02b412d876a22a2092c6c900061bea091c1270d31047e0008afc823b1d6c944410d8f561b3c197870080d301a4bec9143046e08ec1658c3c804f009cb2b4109a6ea4c3c217410588ee11cc72b40fd84761e54141828a81f70b24c5e40f9823a280c50e40f388221192076cb770ac6155450f40dd87c6192492394c308d1035e31f81f881ab58a405b40c7a73a0132061c427256a45c414f8667009903061188217288502fe156811e81770dd4c34800c816f0ff42e5409986b6026205ac2a930bd02ae2ad81bc80e304b410d406d89f2035a034c399051d019615f97d880af1c8c02b4063870601c2027c70b0b4d012e07c8010808b1a742c8403d825e0782017c52700310036776810d01da00bc87b800d007a3f0c06090fb0a0656cc0b48044807b003405f802f21ee00f428184fb21da012c72a95f12d12056a025c02f21ee00f427d90ed0a060034063862321e50036006803d83e63bb2006c02f21ee3bb4076810d09ea140c27d90ed01f61e5c00696212bca01a4879400d9dda03b408680fb0f36210401790f709f643b428184f50096147c36e800d1f86576401e90b93142080412a904c807b057c0fd803d21fa083405a403d82423bb4076810d036243cc69c804f00d9003677680ed2bd2069401790f709f643b4281815f001a05840b3849f1eb6439c05b9356805f3bb4c1d802f21f600f47e18169006100f6b36802f308600c2017c03d21e63bb4076810d00c6019401789ad029a01b672a8db904fe43e2017c06500c600f48798eed01da04340178fc301aa057c00681672dd24d5c8738025093e03ec876879712aa07fc105904d05f242e2032ceed1eb601940558fc280cb3d6c031803d21e6048c06a8eed01da04340af817102e6395487395d1017632144e18db9093e009485c80cd21da082cad2406384ae3bb4031806d1f8601947ad80ab82c25762032c25700c6030c06e806d1f8600f4879819301aa01940b380ab016e439a06ec06d01e50356aec8eec80db01b477680ed021a59f472a80d502be06247ad94bf2bc5030e031806d007a43cc776810d0186048c99790ed2cfa395423a80d503120a347ad40d59dda0994b34802501ba0a7479b8db88187018c0368fc3009607ec01e90f31dda03b408680fb2cba05143cb815d02be003418a881d28f242e42368125064a000425f406380da00f48798eed01da04340318775080e103487690e90a0a579c9d4800d2bd23f0a036c03d21e603440618fc280c701b4061803d1dda03b408680630ee9030e01e90f3017e031cb34818d1ca9018e290812321e6101c0318415081a43b487e90e9091a4e1c9438d390df217c463a85c30512013ca6e826a80db1b7401e90f31dda3f0c068834f2cba101c206800d191a43b4af390e880cb3f0c0b390e7001a05847ad8baf004a5874140904d03fe05a487d95f121da5bbc23680d11dda0434017883325b21be4287403d8186055ca8a812321f2030c7ad8eed021a057c8be803d21ce062c0c78e5521f601b42968177324a43b427a80d4807b057c0728123003200f477690b93062409410c8064818703f406184f51dda598c8bd40fd818613d4776917b1f8600340b496f121f5030e06180fd01ca0e9a07ed6f101e73bb400695d8818743ec06190ed09fa03ca061c0c301ab048c9d480e5079a0062061ceed1f8605a4b2e80c301a9) (q (ReplayFast.packedGroup 6 0xddc1c18381142a27fc389818f057a12da05bc35700ee0104168809b04f21abc05b83770706285415e8144816f1abc3428683054618e4329870723fa08fc45f88c30faa21c443c880b2ece25dc8fd806b087e0ee41de80cd04120caa020c357016e0e0c38a8375058e1c4c31c86530172010406586c509665c42065c3570706212c03b82a30c72194c58e8999011a1adc188830f11620b4caaf93070faa636c42c40b987060a8c329952d12761adc2b186ad163902de04d803081431d5c0f5409b8e2a00041ba8133246e0e3ca0a852f03d6066c3ad407780ee17541148227016e028491a809b13fd02de03b8227246a026c52140a1844e48d41b683570136282c04688a9282a134c8a6813f00920684929409b80ee17541c18077045608bc114860f06ae0a8c31c865306da026c5759581156624843ec81dd05a6557ca969307034e06a41e0409b8ca60e0c04591fd117e21c431c82a31186202c1dc8197077a06a40d3823f23f610543ea824b11761d9c90f941509a6049c09f809b2f2a1dbc3b887f1062e02345ee855d0a72108c26a875e8137300c7e38b3281171a0c361941509a604fc6018bdb0aba16ba03bc22d00eb0dc45ad406d86e22a3c00acb5b0b3200545c0405f845a0a8cb08865702fe1fea02cc8a703d5014e15c8389066d013e386802709b204f409c809b011500460118011072e0c4c025802305a200443598b5f2b2229b45a382a30c7225ec32a80fd16b62d7433286d1328e1734b9586c1306e2d3a025c313004600440259591009e1b4cc0b986b31025b3c1bb8add2e0a00141a5404f80221b740118ca90626012c1af82b90e161acc027930f00a6017c0f4840100b2096c151863901fa2f8202fd171256a0f8c24484f280a7013c16880110046564433286d1007a014a027c2d100221b740118ca90626012cac8835f045a0ae4359870d009e199436880530c8e651c2f785cd019660bc02f86c132ee226c8b487e706760b7409381c702aa1394c1286e90f1a01d405b94d50c5e06fc0b1405f83022b32029c0110dba008c654831300960d7c15c870b03d2014c02cc6b3177a2f8c36084d12789014e189804b305e1b74151897b310206f456c404f80221b74011804b2b22013c200825b17c62ee45d18b810d8207f2027c0230022012cac882d10dba32a4189822d0e16191cc17804f15aa2b1c56e8acd157e1f2c56d404f873a189cbb095f301b1012e01182d1002232a4ac88a8d14fe1084549971514ae605c54285530c4e012c323851103020e542218a908097004401186dd19522a34549971514ae605c54284d10d820e7c547831f0802161c027403da2e20f7c06a40238022057c359803d0d7a0c4c01182b906b217d41be954f0c0e1f9440182df077203c406795e88047008c0fc8a6c80470044011803d274a619455c804b06261acc02982ff28ba196432f8b5d0a822d2a029c03d00224e94c328ab90b9a3eb45ae85d716bd012ea9d809d038500f601e86dd0ad9010636d880e807b1b7492b804b0dba495c5b28a9900b22fa42c386dd30ee0d5c01e802305a207a4189801100a6180412d81c90c7e23444318041045a17343f587d504a6017c5bb80690fad017e62e844b0c9e171cb148f83203206bc0d68bfa80b31b7401181e9007a2fa45f8858706261afc2e893652a2e013c4508a7d09a24b7c31e8a8b26e60f4428640538d760c4c46888630fda0f44451899d0699012e15c8b6480831c2418986b30d82134434b87ed11a22fa201ec6dd0c962582011c0110d661b7492b98a331d204d4c6584d905b60a64b2b84190c5a188421b84350aa20c4c011803d30ae010438582b906fa2a645e1972f0c8a08b45f885892f9e196ca8b87770fca13dc5f499532f8901061bb8b65169e4f2c45f85c92e5e2d7201ec3130dba0044c3b835724ae057c359803d16ca257c5368b4f0d7a197c9e581770c3a230c150829d0a32145c4059687077500f6386870b01be2a6403e8645045a54ac37887fb0db25f4c5f84023975a06545a3401180221b74020882d09b2008c01384ed05a2053c189805300b200c402581b302a2185429e84f1027a14ac38a803d1aba3b7c7498d4f0a9a059cb418853067e3b743c084490792038c59f403d80621c5438694b50f221e5c3cd879d1002041c2a684f51f661614a6a94d9110e059c72390bf0942124c24f936d287a0a0401e90d1219a4194102895480971364276814f105a14ac38a870d2b7e0bec9b4811723c213d48ba82152dde012c142854d30ae2144a63838a80b31364276852b0e2a1c84190871f0c52436477081010a99014e26c870d0aa24d4c02989bf0745010602086dd00221d62020c02306ae004401886dd05a2495c9ba81e900822fa454c897b03950106018933707062d6c05c8b5e804764bc008ca9500222a4c1b282d1304e00c43868b5f05720decada825917c64614323880307760ee40d2829130d619b436a97a7073603bc3d2862f0516055424d947880230b440ac802300b20014020950b27765314008873f021100462bf866b06e200c438687490e3e1d040aa94cb00210166002815900d90106b4f998100621c34a8593bb09da13cc2bf84dd09b619ac21781090372191c39f814f00be010402c878680bf0794c35828b00b308dc02f402382b200140118059029e01b6b5b842e80b3) (ReplayFast.packedGroup 6 0x19bc01394cb05c2077c549837b057208b4ce187fb25be1f540298be2814b0dec15c83590742165419a87fb25be1f545f18a930c02458c129844b1f99009e013871d0e3e0572050c37b05720d641688227014a0cd43fd92df0faa2f8c549805386b218048b182530392112c7c14027812a022c41698e9007e4dd43928357004e049c5af803117ee2a4c5f1809b00a61a740cc4027812a022cc74802681372fdc549818b17c50256008814480c7018c07c403f97da63a48ba803f012a004404d8145153203d40278be8813702544fb822d0022051415c8359004e013c09382e914890256098808985720d640188a850ac60224093802681171d3c43b403f905a63a401f80950022022c4168ab905360ab4012874f16c9025655c865705360ab4168872907020e84012875914da0d94019906d0256334445f99a6807f0254394803e812b20b4008814516ca1d3c2b7934a81172fb45b7403f8cde45d4c74882d002210c43868653007e0d94151814500622d3c1c185310ac61b3c045893b012a22fc2e6830d16ba4b7c37e8ca3005a191cb5b87bb0b5900fe8ba98e9105a004453789e7070602545ae803f0b9e013c547403f8d9e22741f3803f0d7102567d685cd14da022e1518639095208fa01fc6ab228610c42a282c9007e0f3c1e8853f0aa2049c416808b117645a404a941914d902563559987086214fc2a885450046022c45d9169117e4b7c09398e9105a0d948b1935b012a013c5b340958d56661c01198e9009e00b2045cc71332a2faa043c05100db0454508837b160901460088050804763a49ae882d028a009c9a98023024e15445988afb14d204540e2406b828a008c5898b3115f62c2419c8a6880ab39740828e5908f643fa028c2ab149e0e0c1bd8b6e80831d3416582c9020500ce02480510082022c019825703d630dc38f8b8303a2565a020c03300920d5c028806b0d8a1a3c020825703d608a461b838101161c7c03687fb117e670ccca855100a901b603586bb008208a41c086390ca61c1c3ea88711e8e0a542dc91fb0832199c04184af316901ae1c0865323fa22fc3ea824f00820e0415186390ca647f411f85e722a222fc2f185e102361f5443885b90b7e47ea028c25703d61ca40198c37008201242cc83570e0e194c151858700a222fc1c091ff0d8a66542a8875700ab0dc45ae8b4718de2d3a028c2290faa29242dc4049811600cc036850b0bc2194c8fd825703d61ca43ac8229186e1c1c0288049117e01ac3ea8f472e7201540e393e11651015621e9719008d012611483810546194c8ff99950d1e0154024406b986e22fc45d88c30faa45a440580e90d5a2d72028c25703d61ca43ac86cf006601b428585e10b9a194c8fd8041070218e402893f5010e1ca411483810546194c8ff99950d1e01ac5a38055887216641ad947701fe457c2e2405184ae07ac39487590d9e01b428585cd00660104156822907020a8c028805523fe1a3c3628b9b070e199c8df93cd27c25a943fd8af904f60cd202ac65323f601041c08639117e22ec46187d5052a45a440597390cce03a402a97c115ed014612b81eb0e521d6436783810c720144043c8bf052a184c3934051864e01b428585cd04ae07ac3948759006601041568381054647fccca86c50aa2021c1c3980703de46fcb0381f527c25a946728095029210c4028406d84ae07ac39487590066010461b83810c72194c4428883110221543e8914d0fb65834b9c91ff332a21f434186c50aa2078c036804918de52dc2e6859d038e4f84672882d15f1012636286bb0ca62d7416380492eaa2f443a18bba80db1b14043806d1749021e3948ccd16861424acc406d8e522d1c035d1f50e6a02d2020c2290702161c31c86530e0e0104c108883110245648a687db332a11e4cc9404184520e042c386390ca61c1c02088bf332a11bc23b91590fba4872020c2290fbe448c2389992806700b402082a30c72194c01981bb11f6220c3b3809b00d6557c03686832d5e49140c6823e806700b439485cd010e00ca04dc02d01171ca4043c257014100ce0168729014200b402087291f5a00cc03583690eae0032036cfc7023d00ce016865304c20df4116960d06b651dc601922b0f9e2204019406b96d25abc575402d854618e4329806d06fa08b421c81bb2c1a16641ad94772a7a0ef41dc888100d6032408d91fb005a4604043406d800201045ad982d105a4914156806d06ca2c9a036c1a100820a8c39490750d5a1602020c06d008101de49d88bf061a21c4395887e80eb0a8c0dd81f702621734186887e80831ca4050809b06ea01044e4807500ee0d5c15186390ca608e4a0a9235027e290c2698bdd0116300c2ae823f0bb6176467a915b02ae005c49d81a90236107cbc14075813601041c1838100ea0dd452191df15d501d61be807481370dcc065804100ee0d5c15186530e52026c05c8b69016e06eca3b958f0b9a0ee4604830d068d032e020837d06da2da204dc09b23ea02e60208653016e47f43628373178902de461880b117645a445f88710faa01041b9836d01d22da204dc2bf008201dc1ab865300da290c1b68b69266e5834a3b8bdd0f9e22040b580e91a562f12020c07706ae0a8c31c865304f2026c02082d1016e0b4caaf880d082a082405c884b2a5a48b43ec85eb023621bc3f983168173)))) (q (q (ReplayFast.packedGroup 6 0x1b3c024803900420ae41ac84f50012017c16a8a99151a66543628c2b2a9e183426881711176295c40182e3006245a40288399194e5aec3078a9100aa0c3437a83b923f223b41a98a7e80ab5aec323839900121c3407d91d52eb2144494383e1003602b402b857d14fe131402a405f86b254ac116973b02621fec02896b700be16b457186512d762fc2028cbe902622a3a010c6cf26ea0ae41ac870b09ea002404d80210d8a04c4306836318f22a32010ca9900422fa201cc0490d921d3c98792851262184c9a48551000a00e41ce803080731b243a7893106ee08441ab9375114e0142002c21106e21d3c9ba930f16be01ec5ad800500710146004805114ea295c546823115e50146004822d00422f3c5798b80809300245348b2309a20124364874f04224c3c942893106ae0dc4584861306ee2bec9a49847045a1544794803080932cac53484f5166204c457d837112ae0124c168ab0804f051400884f5001201440008a6916460a8c31c806b06ae0dc4045822d02622cc402c871f004e0e6c03c886923e245a444292752f2a01b4018402780a200040a2801114d213d40358371011604c45988005045a0d5c0048b230e1218e41518715055a2ac41bc8657010600c4ac8839d162642048418cdb0842009c28b85190a9e54444cd80c110a617a422840838cae0de436a822d06ae13440c1855724ea22347948b130ff6485c58499550cd64f342004079828a0044534822d00122c8c26897a70aa2020c018807906f63ca458440838736051400895911626643c036cb2903020c7a035c14500220024028800116461c2453482a32e321c9cb5b98771612186c593841f0b0e177cb89808b06b608b4ba895110ff6195493a806d162501460a286c1002200245958bd306e65f04b8e89510e121344c3b8b850c622f8c20f80510fa6211c03581270a72154c2ab8ba700db5644018406b80122f4cbe08b85083e5c74318837315260b040ad8b5f0106532c1ad822d05ce0944018829104c661aa028c1450d62161c44982b705e20bac8df85cd2f5a1002027c007167d012e09a804080472be40088b52801320b402587290012008c09a98cb068a0dcc020806a809700246548009026a0ac4598801100820512023c25b0eda05bc2e68ae31f5a2fc2013c70b0caa08b40d840098012009cb55955d0c960144a8587270c96008ca6c94d509b24c3c27883e324b60f74b6c84cb03c205442d540278012008c042864b0e4e054419f84af105a0144013804716622fdc5b28a99175a195402740478012008c042864b0e4e054419f84af105a014401898ef0096011c5af8a93174e1594069404b95f629a40e88b2a801320b4028804b00122cac57d8b0914d216645984009809620b4011800915262e145fb8b5f06722e9a004c023004e20b4004804b008e2d945c58a99175a54acca89970808f20b401880270046194c02391fb11024534b06997b168d011e329882d0062008c3868a6d14fe0ae41ac80890aca128c26f8127008e5ac2025c05100da012c0a280111655012e036882d00a2022c0368051004e008c385808706b608b41518639028a012c5898b090caa493420d81aa810f01b40288145009629a2036c009004620b40288031004e08443a786c906ae4a1492893750c6201b400182230b9a01ec0478a7514fe338c0438231114e295a047c22d05460264043808e81332c4c0108ba2810f1c2c32a841b312619ea03dcafb167e2d6c53692f9000d01b63a793750d92073c5af874f26ea2a4c3a78063162e02644538ab680c71b243a7802117c500264168051004e008cc4f8cdf072a01b400882b92a5605148c280090e9e1b249ba8cd9058a2f8a004c023072a009c028989f105a337c008814504ee251c0044047886e10d40624009aa5649fc46183a3008e6654004940d17390146028837332590146011806300a101b666f835b0729018e031874f3289018e031895106e65a7c176812100f614ec85b40638ad60dccbe08cd32a15013e05991fa804f008c036804f004e16140318947010d013e1bb804f0e9e1b24498404f809e0dcc018806d06f6022e04a8afa80db0dc4027c06d009e0844031406d809e02c49ae4063804e008c028c7530b09013eb5b83770046013c018837b0706014404a82110e4e5c6413b86130c361314bbe882d14e62dac1b283f680a320b457d404f80620dec1bf81f2804f64b426c8377004e013c1b88062809f4504310853e804f009cbd3837100a20dcc036402786ee008c386811106e2018c367885b0c5a188421b84352ee201f428384e70de1008e5f68023105a009c1588afa80472fb41588023004e29a2011cbed22ea009c011813100022cc2011c023004e013c0298b3a809f009c8ba98e9009e022c2b18bbc8117014cc7486cf004e45d4027837b045a2c7c362872f117645a4ce182b70d71014e1b99402809f0ac45064027b1d2009c018403f8d8a4e5a013c095011663a40278095105a63a401f8b5f004e2a4c168969f03c206941bd82b906b211b411699c30ff6461496f87d510062f8c0fd83bd039261c43b6916304a60c34187831105421734208876301e665acb368e24804f02540459175007e10c41ac82b906f6009c134864b00a608b4ce187fb25be1f540978be280a700fc5494027812a022c41698e9007e0b4421d80a1014a) (q (ReplayFast.packedGroup 6 0x22614988a6804300842ad8b5715aa21cc031406186da0032022d415071a04ec3d181f102c500ae0158031008a2a6403b8061016602241b68a6d0ea602ba059c4d70d9a1484375950b14da02be99b8a8c80c32a641c1807714d21ab45368011266e02840358a8d0aa221340308040808b00c40158a9900ee2a1492788bb0ece02bc549402b806200ac5428045004629b2057c08d0e89011600d807703b629d4268837b076a05a4454814528024c2c3fe8a8f0ed2031c06e841905cd00ae38780310056204415b86ad003601dc5498a6d0c6a00041bd812904e229a2015c02300da1c3c3c5801080372a34057802b027e0e4400d402b808a00ac52b8a6d06ee136485b8a6900224fb439f8641273e29d2022c6d5005661fc0188a6d14fe295c118986b15265f9410187dc80576294018802b016629d42158a8500ee5e9c1cd856f00462a4c53f8a6d0c6a0dec0518a690d6e53fc15c9381115e049c2a28497008a2a42059c02b006201dc21d97a7073615bca9c8023072a29b41bd90e5014600d2015c031005629d41cd80b28057051435784d900ee53ec9c2917914da00ac093837b27020ae485b8a6881672a140188bed14fe15840a2866d00ee1c143209157083622c41598005152102be6548a8c80ef01dc1b481ec815b2c242a48b228153640c08740a7800201e2052c37f157102568b788b1115e22a43ea87e9230a0254a9540a1923622ec1b0945724f2459a011c023114e5abca0a890d03b204ec0f8819a8047008c036809d855a029a011c391055a1b5401197692c264fec0a7813b026602f4c3583490061008e35684c3013a1bdc18484c3013a1bd400e83910daa0c7436e81790afe0b1c18582ad027604dc05498b7029e13cc9438031004661ac56e80a50645008e08982ad01425bc4c1a8023014a3a443538fa0814b059c83e90810a3a3b12050d835069102761c8941f308a04cc09f98be80df1edc037403980da00e204dc8710faa0a8c307860908421094bb391fb2ff2485a04cd301114e2ae204ac22d0c860d9c17789c6811f01a4008408b83920d9c116952b1cd2271a044c06b0019021e0578078810b2f4c24a8bbc810719fc0f28675010605ec0b98e068107079433f867502da0532002c005023901ee00298a680f30014c344077800a618203ac00514b901c6002931c80db00143ad406b800a1d42034c0050ead019e0028bf480c700145eb405f800a2cba02bc00517dd01560028b6280a700145e04051800a2e22024c0051755011e0028ae0807f0014553403b800a2e8201ac00506e900ce0028b3c804f001454b4023a0fe059c7cf4021800a2b1c5a38bab10e62e9a00dc03b0a5e051c1aa8435086e0b3c00d401d8dee542a00bc65f332e5d5200ac0010023001405d4009800a1d5c05f4005801200145494009802a00440a289470011005600287448013005c5428005802e0024002801d000200545e6401d802e00240028bc3128e0254598401592966512002c0170e1a005400e878b002e005400e80050d5a022a00ec01d000a007454a8022803b00041b9971d146e2d4200ac017002a007401397c112a200849d4842e804f025458d401d8e1a1e2c00b8015028a00440ff8b2a802b1b7401389470d921d3c498837726ea00541518233061a2c6c4e58bb8802b018c58f4009802a1ca400b800906e607345de400980122d7c3568bbc80130d6c0048031165600440a28bbd06d6319a004c0090069005600b8047000200cc00e8015002201d40a2403392ae1ab4019982d1599005600080310ca6002400e808b16ae2d3cbaa803f09ae5adc0d18014808f002400080470aa24e9400e8011028a01d4633953a803b1ca400e82a30c7200243868afb164608b41ad85992a7a10840c48b091626030c59340478002057c394804700a201241ab83652d6e00cc558405186ee20f4c2b4049b32a22fc3ea824b0325011e000815f0e52005c3d7801d008e0d6c1be81933329011e0458b4f0d9e02742908069069500fe018835702160e0c99b8b5f169e194c1518077332900e61568070805b0d6c1169274804f0dcc108814480430dcc4a88c1729aa10ba00bc02700a6009c27a8009009200e40108017153229b45468a930e0e1b141b89203055e1344c6c841d0c360a6445e81b50f7e2d1200bc021004e00e402484f500120d9400b8bd316be2fdc2aa837124060abc362800b0c620a6420f85dd2d5e2b7200bc02700920d94010803909ea00241518639002e00fc362865323fe08fc45f88c325be1f54438880b049647ec1dc83bd082a0c4418780d1005a2d5ca9d84d1032645140b080671062074cbfa402d85460d944ab82af005a0a640e4996522c500fe1b284f516ca0dc4901861b00124794b578844802f00e40248377002e2d941b892030c3645b200bc4f506ee18e415180090d8a0e0c018883d16ae615ca9d98d9002e22fc438850b0b9a3eb45ae977b16b64ad48fc835308cd0086013803900920024193802106ee050cc2b837b06fa00c45ec8a9909a200fc9ba8be9008e1a7c028403f80722a64116804906b21c2c27a803f17d25dec023805197e215045d6403f953218e4151800917b25aec5f885890ca200fc0e3835312ee2eb417b87ce807f5adcce69171110666ec14c4021804e00e4024800900422a4c5e98bf72a56155401f4021804e) (ReplayFast.packedGroup 6 0x10409e8162808b005c011801d00aa012cbd380450aa2008c018837b00921954031807908420224013404b806201240318075004601540238023014e0e12022c57f216e0dbc28098e727c5007600b801d008a59cc2e6800117da008c03c804b15f6015435b808d11624b7c5368a5f27e62d742f68b5a809701e4018804b00620dec0378b1b1646076c1da8b09115202bc06384b280df18d4018837b057253fc4549185338a00aa025c07900be018c02995370ff61ff43b482e7083e026c01340458b9a00045f680230cd600c41bb839b008a01cc39f807900de012c023805f013a195c14d888d057218dc2ff80ff040e0142025c635012e012a037cab915f6097c02a404587360ddc0008bed004600c418686f5006a0112025cab115aa04a435b9388808b02dc023805f00aa018c32b829b057204a41db807902ca03fa00ec023000200d400e857500061b2402297f1010e1c0a022c01d00022fb4011866b0d921c3c18e80450e7e00c403c804b33025d74040404b809601bc07b8d97029501be018809f18fe5814041404b8062012c836837b0149011600e85750249007600086c92c26209cbd380450046187c05186c9104e584c335870f296e00c4059807f063a007411e819d23224eec05d401d806200744e1806f01d502cebf88306808b008c01882ad009601e402240a38d92584c17e870f0de21b24b0982f90122541204ec05f008e55fc02a408982520462043c73f0609021603b85ae80ff01bc03f8c7e80df01bc018807f802e01fc043406f802e01fc0af808500dd021e1c78014810b0e3400a407f802e01fc034839b3069020672781672acd01fe034959118fe00c4011870f00da1bb4b09807f04860074040407f81ce0e6ca2340738d92024437f402580220a8c0f58025071a50548ef814f006201cc10f975d107501ce018830104e620ea035c0690029019e90c873080b301b402c406586ae021a02dc6af0d6e2cb2026c023002e01a40f58a568097005c03a82a30055011639f8377008a0ad40be817500b638c4b0e8f40808b057c83a82f302fa59aa01ec257038100e603b9306806f0e6c044402f80ee6752016c0770dad007e03b8c24803301dcb074017802e2fdc00c802316bd006600b801f165600645fb401f807a0ae403386b70096007c09480bd2535006601e801925e2071c051801f02be00bc116804b005a007c0af802f017a1fec3ea986b0499006605e870f0f161b5400f815f009614ac033806d05b21d24453803706ee04b401c4017803e012c2ae80670706005c900872f0d1a019200bc01f008a0e0c025855d00ce02f499b8b3f00322d9c00b930b33aa22a45ae914d27d6493c55d4045808a22ec3b380670096007c2ae920100ee01ac0338077261601cc03f8661003e012c2ae815f005600dc026940505b101ce0338077003e012c2ae815f09a60e3403994250cb20134015407f958200645734073972a00645ff406b8d0600da022c2c7003e012c2ae806727d649c41c1924f01821ab43708ad1178e242402240658a9223043b492ea809b019c321956901ae1adc039401f803e00c4007801f0062013403291f500d60042032c01f09ae0b44026806b09ea0a1c136404d803e013418d8069262d0136018801f23ea023a00fc0310096019c5de803d09a2007c5c28549009a2fdc2aa92eb0ed222cc061404d80ce012c00f8b850a922ef4268852b2b22021497587691166019c0258549007a030a00fc04b177a134401e852b00ce00645f185870d6a0134ac88085174e10840118b5f00fe22c445788a913a6210c56e853906662fac0328b2b003e2a4a03fc03d0166019a026cbbd009a04cc034941501390136033801917c61ad40258bf70aaa00f4033814300ee084a025c04b17a6628c0269251048e01b2026c0310d5a1d4c8ba806717ee2cac5d38b5f07121594050404b97a62ef40268135009659bc26c950b09e219343b5404d809a024c0628b6d00ce01dc26c87110196301c98588af10c2032459d82bf09720ecc606807f028903260338077261622a48c28a4b06f60324a0c40cb94960dec033807700322e6432080cb16761adc15c80c92701032e525837b00ce01dc26c871107660b645528037115246149d680c9824e0882062c06709b21c44362826f018a285c45c8a0d09720ecc52382d90cb2616c4f940c580ce01dc2b1924f11761d9c98580c9018a496c00c81270d322d9a064c06700ee1364388864122ae1c640a286b7076601040918afe818b019c1378b41048a00ba049c13f044101ce586801916690136018802316be019c03b837b007a136485b8b2b0572019c35b98ab27022b7409388a7008201b201ec0670c764f5400c8be2806f019c38c84c900324f52017c02b00cd006695a8037003245c410e83e3007a013431084f310ea1bcc017809308c646e406d83030139013601b80dc807b00dc2558019007a188406e403d87c62ecc01e4037803245c495a821d07c61924213804d248e11a49c186671baa1a8c3654019a2e2075495a821d07c619249c184f30d4613740148037248e11a40708073005e006443a91ab0859030e03b871a80270e4c297814100250306a088144817f1ad40e48240817b01dc03340bb81ca0bd4252846b2655007600e835132f902e60368024816f01dc00640b380ee1c62057c0772855))) (q (ReplayFast.packedGroup 5 0x56441ce807b006615442b98071006e01540298031008e08c441280570cca0aec3fd80012c22017a018c06300a613440178031098a01ec36a80030cda00e44248539136a014c02b8403104a0fac19890fe807318dc15982bb00ad00deac8804880670e74ac891412f4e193c024949d083618dc02a8053008e015c38582310b120fac32e97cf22b220ac440886908fe493412e83288033003c00c40318836107c01d402f80a200c40178b8a8063005c003959116e232a40188037015e22a48c28023167e00040199611157d00de0118b3f0d6e0004019caa9015a24d4133403180621adc0008b088063605c0018b77073e19b4c4195910c6a1c1405788b116f210842a982b3136a2e0a017c01700660104018802f00a200dc022838300a201dc31a80390b5e158c2b28b8316ee1e845b8402f806200dc028872900ee0e0c0258b7b0d6a00bc2d780b516f9012e1c1805100ee00dc2ae85af008b00040eb4037806e01141c18030808b00dc1bb80330266061c8ef86e1033e0ab405c4037806e00c401980418082477c15640418e5201a40f34037800200cc028872902be00dc124855100ca16bc020805b0a42024a020c051332a22ec3b380410ca6011435b8a6300ee0614033996d127501160428050808301040284037806e665445d8767000201447e38b088083016c057403782be00ccc0480ec80672cfc1be804b167e014401980a1161100ce01b8b77167e15440198b8318de2dc413e856516f2628c018403380a219640194037806e01042a8855516e24d4c5bc4041967e0144362872f1176091453a4037967e014432f8033865a29d2010c07700660d9401f401d9952001e00380190056016400b4019800e01b400c866b27fa015400388a7002e051402397150002017a00cc01d00420064003870f028a00dc35780410f1615fcbd3803115aa21cc00b4041806e001c0a2801d006200641bd870f008242dc3c584cf02d22e6a020c007028a00dc03b80310032156c3f188a9136e00aa01bc01d00420064387803100c6012485b878b099e15fc0c197a7008d007600c8007064e0072010c019064e001c03680b10021007603680108033001c00b802300aa0514036802305ca18d400c88af10c21abc01183132a022d7494483770131001e020804b008a01dc00b801d006200ac0038021011a49e40394021964602ac58940078056008c01880211572001c59f803715f62d74037977b0b9a4ad45ad40218546008c01a801100ee095c1bf8afb055a1adc01082b480e70deca95406f80ee023445888710d6e18d41518a5f2fb62e92025c001002d01160228041802e1b2404886b90592) (q (ReplayFast.packedGroup 4 0xc03491df00290016002800b008d000e005800f0006001401180190a4a011c021802880170044007800a8023002c002802300060154002802300321b541ce8001000a017c1bc82310536195c00083592c22227cbd781a505920b2c01a80a88017095c00480058002002c00280110026477c002808e8027013455c401180d200f2005c001000a01a41938010800b004c03b870500465644000800b00362c4c5a386b7011a0ae445888af11521f543f4918500ba2b1c1cf981717361344bd98ba5000a5aec5d1808b14fd006eac88b9e80170004009801d0caa008c03b8705006a006c00582a316462d5c35b916f012a02fc116955f1162071c5e7979b0b9a5fbc017401d8caa00040118705084200747e3801f005a02bc2a48685005e2bec59392b514d21734c29401d88421954000802300ee18d438288b11152210c008803500da002c36488790062095cc0b9819003a013c2a8802f045a4c345424031806216dc1168a5680632ae41148a6c803b18d421086550e0a21e411386c910e25644011866d073e605cc0c80030aa2149400e8a6d169e485c2e487f8803b089c210822d150a1724b978a90802700040098011003a01a2009c135004601a401e8013009900a6c0b80030cda1c3c313984700fa00a4086806c8033001c36a8019005e) (ReplayFast.packedGroup 2 0x2e000c00080268007000400580070e5201a400499b700c20012000c003000e00ac03b8729000201a4002400b800e1ca403540078002000c003808f0006008c005807700d20014015400b804601a401f8021000b00940064003800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39977 : (runProg 6 (evenMask 217) (s39977,get4 s39977 0) p39977).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4229 := (m.poolC true [22, 49] [1] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h11 h32 h48 h64 h74 h78 h86 h91 h96 h100 h106 h110 h112 h120 h122
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u75 := (R u11 Z493 11)
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u3 := (R u11 (R u4 (R u1 Z90 1) 4) 11)
  have good : Claims4 f s39977 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7487 u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),(R Z4933 u120 120),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1815 u100 100),Z5854,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u53 Z2722 53),Z6926,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z225,Z3826,Z7655,Z225⟩,⟨Z1172,(R Z5142 u86 86),Z1172,Z1172⟩,⟨Z2001,Z6253,Z2001,Z2001⟩,⟨(R Z2885 u64 64),(R Z7057 u74 74),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R (R Z4162 u48 48) u86 86) u112 112),(R Z7778 u110 110),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 (R Z1388 u75 75) 91),Z5337,(R u91 (R Z1388 u75 75) 91),(R u91 (R Z1388 u75 75) 91)⟩,⟨Z2216,Z6528,Z2216,Z2216⟩,⟨(R Z3102 u122 122),(R (R Z7154 u74 74) u110 110),(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨Z725,Z4520,Z725,Z725⟩,⟨(R u32 Z1562 32),(R (R Z5687 u48 48) u112 112),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R Z2450 u112 112),Z6791,(R Z2450 u112 112),(R Z2450 u112 112)⟩,⟨Z3376,Z7406,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3651,Z7525,(R u65 Z30 65)⟩,⟨(R u68 Z1015 68),(R (R Z4995 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2744 117),Z6948,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z306 u3 3),Z3862,(R Z7677 u64 64),(R Z306 u3 3)⟩,⟨(R u32 Z1196 32),(R Z5186 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2023,Z6328,Z2023,Z2023⟩,⟨(R u121 Z2939 121),(R (R Z7078 u74 74) u110 110),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4229,(R Z7822 u64 64),(R u68 Z589 68)⟩,⟨Z1435,Z5388,Z1435,Z1435⟩,⟨(R u106 Z2271 106),(R Z6565 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R (R Z3205 u110 110) u122 122),(R (R Z7172 u64 64) u74 74),(R (R Z3205 u110 110) u122 122),(R (R Z3205 u110 110) u122 122)⟩⟩,⟨⟨(R Z756 u75 75),Z4616,(R Z756 u75 75),(R Z756 u75 75)⟩,⟨(R Z1603 u96 96),Z5730,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2598,Z6824,Z2598,Z2598⟩,⟨Z3425,Z7429,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3732,Z7572,(R u4 Z152 4)⟩,⟨(R Z1070 u86 86),Z5044,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1931,Z6058,Z1931,Z1931⟩,⟨(R u53 Z2761 53),Z6983,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3885,Z7703,(R u4 Z335 4)⟩,⟨(R u121 Z1268 121),(R Z5254 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2056 u48 48),Z6394,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z3002 57),(R Z7107 u74 74),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z637,(R (R Z4286 u48 48) u112 112),Z637,Z637⟩,⟨Z1476,(R Z5528 u120 120),Z1476,Z1476⟩,⟨(R Z2344 u110 110),Z6716,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3256,Z7333,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4672 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R (R Z5800 u48 48) u112 112),Z1659,Z1659⟩,⟨Z2648,(R Z6855 u64 64),Z2648,Z2648⟩,⟨Z3493,Z7451,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3778,Z7637,(R (R u68 Z174 68) u100 100)⟩,⟨Z1143,(R Z5074 u86 86),Z1143,Z1143⟩,⟨(R Z1971 u110 110),(R Z6122 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2821 53),(R Z7008 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4108 u120 120),(R Z7731 u64 64),(R u68 Z373 68)⟩,⟨Z1313,(R (R Z5296 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u121 Z2123 121),Z6470,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3073 u64 64),(R Z7125 u74 74),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u11 Z706 11),(R (R Z4394 u48 48) u112 112),(R u11 Z706 11),(R u11 Z706 11)⟩,⟨Z1507,(R (R Z5569 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2419,(R Z6741 u74 74),Z2419,Z2419⟩,⟨Z3321,Z7368,Z3321,Z3321⟩⟩,⟨⟨(R Z916 u86 86),Z4730,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u106 Z1746 106),(R (R Z5838 u48 48) u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2678,(R Z6887 u74 74),Z2678,Z2678⟩,⟨Z3543,Z7468,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3618,Z7501,(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z4945 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),Z5860,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z6931 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z251,Z3830,(R Z7659 u64 64),Z251⟩,⟨Z1178,(R (R Z5161 u86 86) u120 120),Z1178,Z1178⟩,⟨Z2007,Z6288,Z2007,Z2007⟩,⟨(R u57 Z2918 57),(R Z7066 u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R u11 (R Z518 u3 3) 11) u27 27),(R Z4170 u86 86),(R Z7786 u64 64),(R (R u11 (R Z518 u3 3) 11) u27 27)⟩,⟨(R u91 (R Z1392 u75 75) 91),(R (R Z5356 u48 48) u112 112),(R u91 (R Z1392 u75 75) 91),(R u91 (R Z1392 u75 75) 91)⟩,⟨Z2223,Z6534,Z2223,Z2223⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7158 u74 74),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z735,Z4536,Z735,Z735⟩,⟨Z1569,(R (R Z5691 u48 48) u112 112),Z1569,Z1569⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6800,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3384,Z7411,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3684,Z7536,(R u65 Z34 65)⟩,⟨(R u53 Z1027 53),Z5010,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u117 Z1903 117),Z6006,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2749 117),(R Z6958 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z316,Z3873,(R (R Z7684 u64 64) u110 110),Z316⟩,⟨Z1205,Z5196,Z1205,Z1205⟩,⟨Z2027,Z6342,Z2027,Z2027⟩,⟨(R u121 Z2943 121),(R Z7083 u74 74),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z615,Z4246,(R Z7831 u64 64),Z615⟩,⟨Z1448,(R (R Z5398 u48 48) u112 112),Z1448,Z1448⟩,⟨(R (R Z2293 u100 100) u112 112),(R Z6597 u64 64),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3211,Z7298,Z3211,Z3211⟩⟩,⟨⟨(R u32 Z766 32),(R (R Z4650 u48 48) u112 112),(R u32 Z766 32),(R u32 Z766 32)⟩,⟨(R u32 Z1611 32),(R (R Z5735 u48 48) u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2607 u122 122),(R Z6828 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3441,(R Z7433 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3738,(R Z7587 u64 64),(R u4 Z156 4)⟩,⟨Z1093,Z5048,Z1093,Z1093⟩,⟨Z1939,Z6077,Z1939,Z1939⟩,⟨(R u117 Z2785 117),Z6989,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4056,(R Z7711 u64 64),(R u4 Z345 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5263,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2079 u100 100) u120 120),Z6409,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u121 Z3026 121),(R Z7111 u74 74),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z645,Z4296,Z645,Z645⟩,⟨Z1485,Z5536,Z1485,Z1485⟩,⟨Z2356,Z6722,Z2356,Z2356⟩,⟨Z3260,Z7340,Z3260,Z3260⟩⟩,⟨⟨Z882,Z4685,Z882,Z882⟩,⟨(R u65 Z1692 65),Z5808,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2663,Z6869,Z2663,Z2663⟩,⟨Z3501,Z7455,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3786,Z7641,(R u1 Z181 1)⟩,⟨Z1153,(R (R (R Z5081 u48 48) u86 86) u112 112),Z1153,Z1153⟩,⟨(R Z1975 u110 110),(R Z6134 u74 74),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2845 117),Z7024,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z384,(R Z4122 u86 86),(R Z7747 u64 64),Z384⟩,⟨Z1325,Z5300,Z1325,Z1325⟩,⟨(R u106 Z2164 106),(R Z6489 u64 64),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3083,(R Z7131 u74 74),Z3083,Z3083⟩⟩,⟨⟨(R u11 Z712 11),(R Z4408 u120 120),(R u11 Z712 11),(R u11 Z712 11)⟩,⟨(R u32 Z1515 32),Z5575,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2438,(R (R Z6747 u64 64) u74 74),Z2438,Z2438⟩,⟨Z3337,(R Z7384 u110 110),Z3337,Z3337⟩⟩,⟨⟨(R (R Z941 u3 3) u27 27),(R Z4909 u86 86),(R (R Z941 u3 3) u27 27),(R (R Z941 u3 3) u27 27)⟩,⟨Z1773,(R (R Z5842 u48 48) u112 112),Z1773,Z1773⟩,⟨Z2684,(R Z6892 u74 74),Z2684,Z2684⟩,⟨Z3566,(R Z7473 u64 64),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3635,Z7509,(R u65 Z22 65)⟩,⟨(R u68 Z999 68),Z4951,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),Z5867,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2736 53),Z6937,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3835,Z7665,(R u78 Z263 78)⟩,⟨Z1182,(R (R (R Z5173 u48 48) u86 86) u112 112),Z1182,Z1182⟩,⟨Z2011,Z6302,Z2011,Z2011⟩,⟨(R u57 Z2926 57),(R Z7070 u74 74),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u11 (R u4 Z554 4) 11),(R Z4178 u86 86),(R Z7795 u64 64),(R u11 (R u4 Z554 4) 11)⟩,⟨(R u32 Z1406 32),Z5362,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2240 u75 75),Z6545,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7162 u64 64) u74 74),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z745,Z4548,Z745,Z745⟩,⟨(R u91 Z1592 91),Z5695,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6812,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3412,Z7421,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3691,(R Z7545 u64 64),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R (R Z5036 u48 48) u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),(R Z6026 u64 64),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2753,Z6972,Z2753,Z2753⟩⟩,⟨⟨Z323,Z3877,Z7689,Z323⟩,⟨(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R Z5201 u48 48) u112 112),(R (R (R Z1232 u86 86) u96 96) u120 120),(R (R (R Z1232 u86 86) u96 96) u120 120)⟩,⟨Z2033,Z6358,Z2033,Z2033⟩,⟨(R u57 Z2948 57),(R Z7089 u74 74),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z627 78),Z4258,(R (R Z7839 u64 64) u110 110),(R u78 Z627 78)⟩,⟨Z1461,(R (R Z5402 u48 48) u112 112),Z1461,Z1461⟩,⟨Z2316,(R Z6650 u64 64),Z2316,Z2316⟩,⟨(R Z3235 u64 64),Z7304,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R (R Z4658 u48 48) u112 112) u120 120),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1618 32),(R Z5743 u120 120),(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R Z2611 u122 122),Z6833,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3469,Z7438,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3745,(R Z7622 u64 64),(R u68 Z161 68)⟩,⟨Z1100,(R Z5057 u86 86),Z1100,Z1100⟩,⟨Z1949,Z6094,Z1949,Z1949⟩,⟨(R u53 Z2807 53),Z6995,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4080,(R Z7719 u110 110),(R u4 Z352 4)⟩,⟨Z1288,(R Z5281 u120 120),Z1288,Z1288⟩,⟨(R u57 Z2095 57),(R Z6446 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3036 121),(R Z7115 u74 74),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u78 Z686 78),Z4306,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1497,(R Z5555 u120 120),Z1497,Z1497⟩,⟨Z2401,(R Z6730 u64 64),Z2401,Z2401⟩,⟨(R (R Z3311 u112 112) u120 120),Z7347,(R (R Z3311 u112 112) u120 120),(R (R Z3311 u112 112) u120 120)⟩⟩,⟨⟨Z890,(R Z4696 u120 120),Z890,Z890⟩,⟨Z1712,(R (R Z5818 u48 48) u112 112),Z1712,Z1712⟩,⟨Z2668,(R Z6873 u64 64),Z2668,Z2668⟩,⟨Z3528,Z7459,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3800,Z7646,(R u65 Z206 65)⟩,⟨Z1160,(R Z5113 u86 86),Z1160,Z1160⟩,⟨Z1981,(R (R Z6154 u74 74) u110 110),Z1981,Z1981⟩,⟨Z2866,(R Z7031 u110 110),Z2866,Z2866⟩⟩,⟨⟨(R u1 Z396 1),(R Z4128 u86 86),Z7757,(R u1 Z396 1)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5305,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),Z6493,(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u74 74) 106) u110 110) u122 122)⟩,⟨Z3088,(R (R Z7141 u74 74) u110 110),Z3088,Z3088⟩⟩,⟨⟨(R u11 Z716 11),Z4418,(R u11 Z716 11),(R u11 Z716 11)⟩,⟨(R u78 Z1536 78),(R (R Z5656 u48 48) u112 112),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2442,Z6781,Z2442,Z2442⟩,⟨Z3352,(R Z7396 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u91 Z954 91),(R Z4916 u86 86),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R Z1789 u3 3),(R (R Z5846 u48 48) u112 112),(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨Z2701,(R Z6898 u74 74),Z2701,Z2701⟩,⟨Z3586,Z7477,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7518 u110 110),(R u65 Z26 65)⟩,⟨(R u68 Z1008 68),Z4976,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1871,Z5970,Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6943,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z301,Z3858,(R Z7672 u64 64),Z301⟩,⟨(R u32 Z1190 32),(R (R (R Z5177 u48 48) u86 86) u112 112),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2016,Z6314,Z2016,Z2016⟩,⟨(R u121 Z2935 121),(R Z7074 u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4200,(R (R Z7814 u64 64) u110 110),(R u4 Z561 4)⟩,⟨(R u91 Z1422 91),Z5371,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2252,(R Z6554 u110 110),Z2252,Z2252⟩,⟨(R Z3180 u64 64),(R (R Z7168 u74 74) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z752 u75 75),Z4597,(R Z752 u75 75),(R Z752 u75 75)⟩,⟨(R u91 Z1596 91),(R Z5704 u120 120),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2576,Z6820,Z2576,Z2576⟩,⟨Z3418,Z7425,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,(R Z7556 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5040 u48 48) u112 112),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1919,Z6042,Z1919,Z1919⟩,⟨(R u53 Z2757 53),Z6977,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z330,Z3881,(R Z7696 u64 64),Z330⟩,⟨(R u57 Z1242 57),(R (R Z5228 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2046,Z6377,Z2046,Z2046⟩,⟨(R u57 Z2955 57),(R (R Z7094 u64 64) u74 74),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4268,(R Z7848 u64 64),(R u78 Z632 78)⟩,⟨Z1471,Z5411,Z1471,Z1471⟩,⟨Z2321,Z6702,Z2321,Z2321⟩,⟨Z3244,Z7318,Z3244,Z3244⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4666 u48 48) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5796 u48 48) u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2635,(R Z6847 u64 64),Z2635,Z2635⟩,⟨Z3475,(R Z7443 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3756,(R Z7632 u64 64),(R u68 Z166 68)⟩,⟨Z1130,(R (R Z5069 u86 86) u120 120),Z1130,Z1130⟩,⟨Z1962,(R Z6110 u74 74),Z1962,Z1962⟩,⟨(R u53 Z2817 53),Z7003,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4094 u48 48) u112 112),(R Z7727 u110 110),(R u68 Z366 68)⟩,⟨Z1305,(R (R Z5292 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6454,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7119 u74 74),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4380,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1501 32),Z5564,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2415,(R Z6735 u74 74),Z2415,Z2415⟩,⟨(R (R (R Z3315 u96 96) u112 112) u120 120),Z7356,(R (R (R Z3315 u96 96) u112 112) u120 120),(R (R (R Z3315 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z911 u86 86),(R Z4716 u120 120),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z1736 u42 42),(R (R Z5822 u48 48) u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2672,(R Z6882 u64 64),Z2672,Z2672⟩,⟨Z3534,(R Z7464 u110 110),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3806,(R Z7651 u64 64),(R u65 Z213 65)⟩,⟨Z1165,(R Z5135 u86 86),Z1165,Z1165⟩,⟨Z1992,(R (R Z6166 u64 64) u74 74),Z1992,Z1992⟩,⟨(R Z2881 u64 64),(R Z7036 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R Z436 u74 74) u75 75),(R Z4144 u86 86),(R (R Z7765 u64 64) u110 110),(R (R Z436 u74 74) u75 75)⟩,⟨(R u91 Z1372 91),Z5331,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u11 Z2196 11),Z6509,(R u11 Z2196 11),(R u11 Z2196 11)⟩,⟨Z3098,(R Z7150 u74 74),Z3098,Z3098⟩⟩,⟨⟨Z720,Z4492,Z720,Z720⟩,⟨(R u32 Z1555 32),(R (R Z5680 u48 48) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2446,Z6786,Z2446,Z2446⟩,⟨Z3359,Z7400,Z3359,Z3359⟩⟩,⟨⟨Z966,Z4923,Z966,Z966⟩,⟨Z1805,(R (R Z5850 u48 48) u112 112),Z1805,Z1805⟩,⟨(R Z2716 u100 100),Z6920,(R Z2716 u100 100),(R Z2716 u100 100)⟩,⟨Z3593,(R Z7483 u110 110),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R Z7488 u64 64),(R u1 Z12 1)⟩,⟨(R u4 Z980 4),Z4936,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1816 u100 100),Z5855,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u53 Z2724 53),(R Z6928 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z228,Z3827,(R Z7656 u110 110),Z228⟩,⟨Z1174,(R Z5143 u86 86),Z1174,Z1174⟩,⟨Z2003,Z6254,Z2003,Z2003⟩,⟨(R u57 Z2914 57),(R Z7059 u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R (R u11 (R Z514 u3 3) 11) u27 27),(R (R (R Z4164 u48 48) u86 86) u112 112),Z7779,(R (R u11 (R Z514 u3 3) 11) u27 27)⟩,⟨(R u91 Z1389 91),Z5338,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2217,(R Z6530 u64 64),Z2217,Z2217⟩,⟨(R Z3104 u122 122),(R Z7155 u74 74),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨Z729,Z4524,Z729,Z729⟩,⟨(R u32 Z1563 32),(R (R Z5688 u48 48) u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R Z2451 u112 112),(R Z6792 u64 64),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3378,(R Z7407 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3675,Z7529,(R u65 Z31 65)⟩,⟨(R u68 Z1016 68),Z4999,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u53 Z1888 53),Z5989,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2745 117),Z6953,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z307 u3 3),Z3864,(R Z7681 u64 64),(R Z307 u3 3)⟩,⟨(R u32 Z1197 32),(R (R Z5188 u86 86) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2024,Z6330,Z2024,Z2024⟩,⟨(R u121 Z2940 121),(R Z7079 u74 74),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4236,(R Z7826 u64 64),(R u68 Z590 68)⟩,⟨Z1436,(R (R Z5390 u48 48) u112 112),Z1436,Z1436⟩,⟨(R u106 Z2272 106),(R Z6568 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R Z3206 u122 122),Z7295,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z757 u75 75),(R (R Z4622 u48 48) u112 112),(R Z757 u75 75),(R Z757 u75 75)⟩,⟨(R u32 Z1607 32),(R (R Z5732 u48 48) u112 112),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2599,(R Z6825 u110 110),Z2599,Z2599⟩,⟨Z3427,(R Z7430 u110 110),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3733,Z7576,(R u4 Z153 4)⟩,⟨Z1087,Z5045,Z1087,Z1087⟩,⟨Z1933,Z6061,Z1933,Z1933⟩,⟨(R u53 Z2762 53),Z6984,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3886,(R Z7704 u64 64),(R u4 Z339 4)⟩,⟨(R u121 Z1270 121),Z5255,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2060,(R Z6398 u64 64),Z2060,Z2060⟩,⟨(R u57 Z3010 57),(R Z7108 u74 74),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z639,(R (R Z4288 u48 48) u112 112),Z639,Z639⟩,⟨Z1478,Z5533,Z1478,Z1478⟩,⟨(R Z2345 u110 110),Z6717,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3257,Z7334,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z854 65),(R Z4678 u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1663 1),(R (R Z5801 u48 48) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2649,(R Z6862 u64 64),Z2649,Z2649⟩,⟨Z3495,(R Z7452 u64 64),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z175,Z3780,Z7638,Z175⟩,⟨Z1146,(R Z5076 u86 86),Z1146,Z1146⟩,⟨(R Z1972 u110 110),(R Z6126 u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2822 53),(R Z7015 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z377 68),Z4112,(R Z7732 u64 64),(R u68 Z377 68)⟩,⟨Z1315,(R (R Z5297 u48 48) u112 112),Z1315,Z1315⟩,⟨(R u121 Z2125 121),Z6471,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3074 u64 64),(R Z7126 u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z707,(R (R Z4396 u48 48) u112 112),Z707,Z707⟩,⟨Z1509,(R (R Z5570 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2420,(R Z6742 u74 74),Z2420,Z2420⟩,⟨Z3323,(R Z7369 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z917,(R Z4904 u86 86),Z917,Z917⟩,⟨(R u106 Z1755 106),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2679,(R Z6889 u74 74),Z2679,Z2679⟩,⟨Z3546,Z7469,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3619,Z7502,(R (R u1 Z18 1) u3 3)⟩,⟨(R u4 Z987 4),Z4946,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),Z5861,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6934,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z253 u14 14),Z3831,Z7660,(R Z253 u14 14)⟩,⟨Z1179,(R Z5164 u86 86),Z1179,Z1179⟩,⟨Z2008,(R Z6292 u64 64),Z2008,Z2008⟩,⟨(R u57 Z2920 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z546,(R Z4172 u86 86),(R Z7791 u110 110),Z546⟩,⟨(R u91 (R Z1393 u75 75) 91),Z5357,(R u91 (R Z1393 u75 75) 91),(R u91 (R Z1393 u75 75) 91)⟩,⟨(R Z2237 u75 75),Z6537,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7159 u74 74) u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z739,(R Z4538 u120 120),Z739,Z739⟩,⟨Z1573,(R (R Z5692 u48 48) u112 112),Z1573,Z1573⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6803,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3385,Z7412,Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z35,Z3686,Z7537,Z35⟩,⟨(R u53 Z1030 53),(R (R Z5022 u48 48) u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u117 Z1905 117),(R Z6014 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2750 117),Z6965,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z317,Z3874,Z7685,Z317⟩,⟨(R (R Z1229 u86 86) u96 96),Z5197,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨Z2028,(R Z6346 u64 64),Z2028,Z2028⟩,⟨(R u121 Z2944 121),(R Z7084 u74 74),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z618,Z4248,(R Z7832 u64 64),Z618⟩,⟨Z1450,(R (R (R Z5399 u48 48) u112 112) u120 120),Z1450,Z1450⟩,⟨Z2295,Z6630,Z2295,Z2295⟩,⟨(R Z3232 u64 64),Z7299,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R (R Z4652 u48 48) u112 112),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R u32 Z1612 32),(R (R Z5736 u48 48) u112 112),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2608 u122 122),Z6830,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3443,Z7434,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3739,Z7595,(R u4 Z157 4)⟩,⟨Z1097,(R Z5053 u120 120),Z1097,Z1097⟩,⟨Z1942,Z6078,Z1942,Z1942⟩,⟨(R u117 Z2787 117),Z6990,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4060,Z7712,(R u4 Z346 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5266,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6425,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3027 121),(R Z7112 u74 74),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z651,(R Z4298 u120 120),Z651,Z651⟩,⟨Z1487,(R Z5538 u120 120),Z1487,Z1487⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z6725,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,⟨Z3261,Z7341,Z3261,Z3261⟩⟩,⟨⟨Z885,Z4686,Z885,Z885⟩,⟨(R u65 Z1698 65),Z5809,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,(R Z6870 u110 110),Z2665,Z2665⟩,⟨Z3503,Z7456,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3787,(R Z7642 u64 64),(R u1 Z182 1)⟩,⟨Z1154,(R Z5086 u86 86),Z1154,Z1154⟩,⟨(R Z1976 u110 110),(R Z6142 u74 74),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2846 117),Z7025,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z387,(R Z4124 u86 86),Z7752,Z387⟩,⟨(R Z1336 u122 122),Z5301,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6490 u64 64),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3084,(R Z7135 u74 74),Z3084,Z3084⟩⟩,⟨⟨Z713,Z4410,Z713,Z713⟩,⟨Z1518,Z5576,Z1518,Z1518⟩,⟨Z2439,Z6767,Z2439,Z2439⟩,⟨Z3339,Z7385,Z3339,Z3339⟩⟩,⟨⟨(R (R Z942 u3 3) u27 27),(R Z4910 u86 86),(R (R Z942 u3 3) u27 27),(R (R Z942 u3 3) u27 27)⟩,⟨Z1782,(R (R (R Z5843 u48 48) u112 112) u120 120),Z1782,Z1782⟩,⟨Z2690,(R Z6893 u74 74),Z2690,Z2690⟩,⟨Z3568,Z7474,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3637,Z7510,(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),(R (R Z4972 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),Z5954,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2737 117),Z6938,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z269 78),Z3837,(R Z7666 u64 64),(R u78 Z269 78)⟩,⟨(R u32 Z1184 32),(R (R (R (R Z5174 u48 48) u86 86) u112 112) u120 120),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2012,Z6306,Z2012,Z2012⟩,⟨(R u57 Z2927 57),(R Z7071 u74 74),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u11 (R u4 Z555 4) 11),(R Z4182 u86 86),(R Z7796 u64 64),(R u11 (R u4 Z555 4) 11)⟩,⟨(R u32 Z1407 32),(R (R Z5366 u48 48) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2241 u75 75),Z6546,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7164 u74 74),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z746,Z4592,Z746,Z746⟩,⟨Z1593,Z5697,Z1593,Z1593⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6816,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3413,(R Z7422 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3692,Z7550,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z5037 u48 48) u112 112),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u117 Z1913 117),(R Z6028 u64 64),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2754 53),Z6973,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z327,Z3878,Z7691,Z327⟩,⟨(R (R Z1233 u96 96) u120 120),Z5202,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2036,Z6361,Z2036,Z2036⟩,⟨(R u57 Z2950 57),(R (R Z7091 u74 74) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4260,(R Z7841 u64 64),(R u78 Z628 78)⟩,⟨Z1464,Z5403,Z1464,Z1464⟩,⟨Z2318,Z6662,Z2318,Z2318⟩,⟨Z3237,Z7305,Z3237,Z3237⟩⟩,⟨⟨Z811,(R (R (R Z4660 u48 48) u112 112) u120 120),Z811,Z811⟩,⟨(R u32 Z1620 32),Z5745,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2613,Z6837,Z2613,Z2613⟩,⟨Z3470,(R Z7440 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3746,(R Z7626 u64 64),(R u68 Z162 68)⟩,⟨Z1101,(R Z5061 u86 86),Z1101,Z1101⟩,⟨Z1951,(R Z6098 u64 64),Z1951,Z1951⟩,⟨(R u53 Z2808 53),Z6998,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4088,Z7720,(R u4 Z353 4)⟩,⟨Z1299,Z5283,Z1299,Z1299⟩,⟨(R u57 Z2100 57),(R Z6448 u64 64),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3037 121),(R Z7116 u74 74),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4308,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1498,Z5556,Z1498,Z1498⟩,⟨Z2412,(R Z6732 u74 74),Z2412,Z2412⟩,⟨(R (R Z3312 u96 96) u120 120),Z7351,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z892,Z4702,Z892,Z892⟩,⟨Z1718,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1718,Z1718⟩,⟨Z2669,Z6876,Z2669,Z2669⟩,⟨Z3530,(R Z7460 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3801,(R Z7648 u110 110),(R u65 Z207 65)⟩,⟨Z1161,(R Z5114 u86 86),Z1161,Z1161⟩,⟨Z1982,(R Z6158 u74 74),Z1982,Z1982⟩,⟨Z2875,(R (R Z7033 u64 64) u110 110),Z2875,Z2875⟩⟩,⟨⟨(R u11 (R u1 Z398 1) 11),(R Z4133 u86 86),(R Z7758 u64 64),(R u11 (R u1 Z398 1) 11)⟩,⟨(R (R Z1340 u74 74) u122 122),(R Z5308 u120 120),(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),Z6494,(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2188 u74 74) 106) u110 110) u122 122)⟩,⟨Z3095,(R Z7143 u74 74),Z3095,Z3095⟩⟩,⟨⟨(R u11 Z717 11),(R (R Z4486 u48 48) u112 112),(R u11 Z717 11),(R u11 Z717 11)⟩,⟨(R u78 Z1545 78),Z5660,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2443,Z6782,Z2443,Z2443⟩,⟨Z3353,(R Z7397 u64 64),Z3353,Z3353⟩⟩,⟨⟨Z956,(R (R Z4917 u86 86) u120 120),Z956,Z956⟩,⟨(R Z1791 u3 3),(R (R (R Z5847 u48 48) u112 112) u120 120),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2707,(R Z6899 u74 74),Z2707,Z2707⟩,⟨Z3587,(R Z7478 u64 64),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7520,(R u65 Z27 65)⟩,⟨(R u68 Z1010 68),Z4977,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1874 53),Z5974,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6944,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z302 u3 3),Z3859,(R Z7674 u110 110),(R Z302 u3 3)⟩,⟨(R u32 Z1191 32),(R (R Z5179 u86 86) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2018,Z6316,Z2018,Z2018⟩,⟨(R u121 Z2936 121),(R Z7075 u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4210,(R Z7816 u64 64),(R u4 Z563 4)⟩,⟨(R u91 Z1424 91),(R (R Z5383 u48 48) u112 112),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6557,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R Z3182 u64 64),(R (R (R Z7169 u64 64) u74 74) u110 110),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z753 u75 75),Z4598,(R Z753 u75 75),(R Z753 u75 75)⟩,⟨(R u91 Z1597 91),(R (R Z5718 u48 48) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2581,Z6821,Z2581,Z2581⟩,⟨Z3420,Z7426,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3726,(R Z7562 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5041 u48 48) u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R u53 Z2758 53),Z6979,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z332,Z3882,Z7698,Z332⟩,⟨(R u57 Z1253 57),(R Z5231 u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2052 u48 48),Z6378,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2999,(R (R Z7103 u74 74) u110 110),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z633 78),Z4278,(R (R Z7851 u64 64) u110 110),(R u78 Z633 78)⟩,⟨Z1472,(R Z5414 u120 120),Z1472,Z1472⟩,⟨Z2334,(R Z6708 u64 64),Z2334,Z2334⟩,⟨Z3245,(R Z7319 u64 64),Z3245,Z3245⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4668 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1629 32) u64 64),(R (R Z5797 u48 48) u112 112),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨Z2639,Z6850,Z2639,Z2639⟩,⟨Z3488,Z7444,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3763,Z7633,(R u68 Z168 68)⟩,⟨Z1132,(R Z5070 u86 86),Z1132,Z1132⟩,⟨Z1963,(R Z6112 u74 74),Z1963,Z1963⟩,⟨(R u53 Z2818 53),(R Z7005 u110 110),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4096 u48 48) u112 112),(R Z7728 u110 110),(R u68 Z367 68)⟩,⟨Z1308,(R (R Z5293 u48 48) u112 112),Z1308,Z1308⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6457,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7120 u74 74),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4388,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R u32 Z1502 32),(R (R Z5566 u48 48) u112 112),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2416,(R Z6736 u74 74),Z2416,Z2416⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R Z7361 u64 64),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R Z913 u86 86),(R Z4718 u120 120),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z1738 u42 42),Z5823,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2673,(R Z6883 u64 64),Z2673,Z2673⟩,⟨Z3536,Z7465,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3808,Z7652,(R u65 Z214 65)⟩,⟨Z1166,(R Z5136 u86 86),Z1166,Z1166⟩,⟨Z1995,(R (R Z6168 u64 64) u74 74),Z1995,Z1995⟩,⟨Z2882,(R Z7053 u74 74),Z2882,Z2882⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4154 u86 86),(R Z7767 u64 64),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1374 91),(R (R Z5333 u48 48) u112 112),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u11 Z2198 11),Z6510,(R u11 Z2198 11),(R u11 Z2198 11)⟩,⟨(R Z3099 u122 122),(R (R Z7151 u64 64) u74 74),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u11 Z722 11),(R Z4498 u120 120),(R u11 Z722 11),(R u11 Z722 11)⟩,⟨(R u32 Z1556 32),Z5681,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2447,Z6787,Z2447,Z2447⟩,⟨Z3372,Z7401,Z3372,Z3372⟩⟩,⟨⟨Z970,Z4925,Z970,Z970⟩,⟨Z1808,(R (R Z5851 u48 48) u112 112),Z1808,Z1808⟩,⟨(R (R Z2717 u100 100) u120 120),Z6923,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩,⟨Z3594,(R Z7484 u110 110),Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3615,Z7490,(R u1 Z13 1)⟩,⟨(R u4 Z982 4),Z4938,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z5856,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z6929,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z249 u14 14),Z3828,Z7657,(R Z249 u14 14)⟩,⟨Z1176,(R (R (R Z5158 u48 48) u86 86) u112 112),Z1176,Z1176⟩,⟨Z2004,Z6266,Z2004,Z2004⟩,⟨(R u57 Z2916 57),(R Z7061 u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u11 (R Z515 u3 3) 11),(R Z4165 u86 86),Z7784,(R u11 (R Z515 u3 3) 11)⟩,⟨(R u91 (R Z1390 u75 75) 91),Z5339,(R u91 (R Z1390 u75 75) 91),(R u91 (R Z1390 u75 75) 91)⟩,⟨Z2220,(R Z6532 u64 64),Z2220,Z2220⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7156 u74 74),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z733,(R (R Z4526 u48 48) u112 112),Z733,Z733⟩,⟨Z1567,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1567,Z1567⟩,⟨(R Z2452 u112 112),Z6794,(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3380,Z7409,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7530 u64 64),(R u65 Z32 65)⟩,⟨Z1018,Z5000,Z1018,Z1018⟩,⟨(R u53 Z1891 53),Z5994,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2747 117),(R Z6955 u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z310,Z3866,(R Z7682 u110 110),Z310⟩,⟨(R u32 Z1200 32),(R (R Z5189 u86 86) u120 120),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2025,(R Z6334 u110 110),Z2025,Z2025⟩,⟨(R u121 Z2941 121),(R Z7080 u74 74),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4238 u120 120),(R Z7827 u110 110),(R u68 Z592 68)⟩,⟨(R Z1446 u96 96),Z5395,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2278,Z6577,Z2278,Z2278⟩,⟨(R (R Z3207 u110 110) u122 122),Z7296,(R (R Z3207 u110 110) u122 122),(R (R Z3207 u110 110) u122 122)⟩⟩,⟨⟨Z758,(R (R Z4624 u48 48) u112 112),Z758,Z758⟩,⟨(R u32 Z1608 32),(R (R Z5733 u48 48) u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2602,Z6826,Z2602,Z2602⟩,⟨Z3428,Z7431,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3735,(R Z7577 u64 64),(R u4 Z154 4)⟩,⟨Z1088,Z5046,Z1088,Z1088⟩,⟨Z1935,Z6062,Z1935,Z1935⟩,⟨(R u53 Z2763 53),Z6986,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3910,Z7706,(R u4 Z340 4)⟩,⟨(R u121 Z1271 121),Z5257,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6400 u64 64),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u57 Z3011 57),(R Z7109 u74 74),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z641,Z4290,Z641,Z641⟩,⟨Z1479,Z5534,Z1479,Z1479⟩,⟨(R Z2346 u110 110),Z6719,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3258,Z7337,Z3258,Z3258⟩⟩,⟨⟨Z859,(R Z4680 u120 120),Z859,Z859⟩,⟨(R u1 Z1666 1),Z5805,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2660,Z6867,Z2660,Z2660⟩,⟨Z3498,Z7453,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3783,(R Z7639 u110 110),(R u1 Z176 1)⟩,⟨Z1150,(R Z5077 u86 86),Z1150,Z1150⟩,⟨Z1973,(R Z6129 u74 74),Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z7019,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4114,Z7735,(R u68 Z378 68)⟩,⟨Z1316,Z5298,Z1316,Z1316⟩,⟨(R u121 Z2126 121),Z6482,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3075 u64 64),(R (R Z7127 u64 64) u74 74),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u11 Z710 11),Z4398,(R u11 Z710 11),(R u11 Z710 11)⟩,⟨(R u32 Z1511 32),(R (R Z5571 u48 48) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2421,(R Z6743 u74 74),Z2421,Z2421⟩,⟨Z3325,Z7371,Z3325,Z3325⟩⟩,⟨⟨(R (R Z938 u3 3) u27 27),(R Z4905 u86 86),(R (R Z938 u3 3) u27 27),(R (R Z938 u3 3) u27 27)⟩,⟨(R Z1761 u100 100),(R (R Z5840 u48 48) u112 112),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2680,(R Z6890 u74 74),Z2680,Z2680⟩,⟨Z3563,Z7471,Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3620,Z7504,(R u65 Z20 65)⟩,⟨(R u4 Z989 4),(R Z4948 u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),(R Z5865 u120 120),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2732 53),Z6935,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z254 u14 14),Z3832,Z7661,(R Z254 u14 14)⟩,⟨Z1180,(R (R (R Z5165 u48 48) u86 86) u112 112),Z1180,Z1180⟩,⟨Z2009,Z6294,Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R Z7068 u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u11 (R u4 Z548 4) 11),(R (R Z4174 u86 86) u120 120),(R (R Z7793 u64 64) u110 110),(R u11 (R u4 Z548 4) 11)⟩,⟨Z1394,(R Z5359 u120 120),Z1394,Z1394⟩,⟨(R Z2238 u75 75),Z6541,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7160 u74 74),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z740,(R Z4540 u120 120),Z740,Z740⟩,⟨(R u91 Z1590 91),Z5693,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6804,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3386,Z7414,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3689,Z7540,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1032 53),Z5024,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u117 Z1907 117),Z6018,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2751 117),(R Z6970 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z321,Z3875,(R Z7686 u64 64),Z321⟩,⟨(R (R (R Z1230 u86 86) u96 96) u120 120),Z5199,(R (R (R Z1230 u86 86) u96 96) u120 120),(R (R (R Z1230 u86 86) u96 96) u120 120)⟩,⟨Z2029,(R Z6348 u64 64),Z2029,Z2029⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7085 u74 74),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z621 u14 14),Z4250,(R Z7836 u64 64),(R Z621 u14 14)⟩,⟨Z1453,(R (R Z5400 u48 48) u112 112),Z1453,Z1453⟩,⟨Z2299,Z6642,Z2299,Z2299⟩,⟨(R Z3233 u64 64),Z7301,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z785 78),(R (R Z4654 u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u32 Z1614 32),(R (R Z5737 u48 48) u112 112),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2609,Z6831,Z2609,Z2609⟩,⟨Z3445,Z7435,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R Z158 u3 3) 4),Z3741,(R Z7596 u64 64),(R u4 (R Z158 u3 3) 4)⟩,⟨Z1098,Z5054,Z1098,Z1098⟩,⟨Z1945,(R Z6086 u110 110),Z1945,Z1945⟩,⟨(R (R Z2805 u86 86) u120 120),(R Z6991 u64 64),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u4 Z347 4),Z4068,(R Z7714 u110 110),(R u4 Z347 4)⟩,⟨(R u121 Z1279 121),(R (R Z5278 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6426,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u121 Z3028 121),(R Z7113 u74 74),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4300 u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1495,Z5540,Z1495,Z1495⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z6728,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,⟨Z3263,(R Z7342 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z887,Z4688,Z887,Z887⟩,⟨(R u65 Z1700 65),(R Z5813 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6871,Z2666,Z2666⟩,⟨Z3505,(R Z7457 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3789,Z7643,(R u1 Z186 1)⟩,⟨Z1157,(R (R (R Z5108 u48 48) u86 86) u112 112),Z1157,Z1157⟩,⟨Z1977,(R Z6145 u74 74),Z1977,Z1977⟩,⟨(R u117 Z2847 117),(R Z7026 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u11 (R u1 Z389 1) 11),(R Z4125 u86 86),(R Z7753 u64 64),(R u11 (R u1 Z389 1) 11)⟩,⟨(R (R Z1337 u74 74) u122 122),(R Z5303 u120 120),(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R Z6491 u64 64),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u74 74) 106) u110 110) u122 122)⟩,⟨Z3085,(R (R Z7136 u64 64) u74 74),Z3085,Z3085⟩⟩,⟨⟨Z714,Z4414,Z714,Z714⟩,⟨(R u78 Z1532 78),(R Z5583 u120 120),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2440,Z6773,Z2440,Z2440⟩,⟨Z3341,(R Z7387 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u91 Z948 91),(R Z4912 u86 86),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R Z1787 u3 3),(R (R Z5844 u48 48) u112 112),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2694,(R Z6895 u74 74),Z2694,Z2694⟩,⟨Z3570,(R Z7475 u110 110),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3639,(R Z7511 u64 64),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),Z4973,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R Z5958 u74 74),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2738 117),Z6940,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z277 u86 86),Z3841,Z7667,(R Z277 u86 86)⟩,⟨Z1186,(R (R (R Z5175 u48 48) u86 86) u112 112),Z1186,Z1186⟩,⟨Z2013,Z6309,Z2013,Z2013⟩,⟨(R u57 Z2928 57),(R Z7072 u74 74),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4184 u86 86),(R Z7802 u64 64),(R u4 Z557 4)⟩,⟨(R u32 Z1412 32),Z5368,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2242,Z6549,Z2242,Z2242⟩,⟨Z3158,(R Z7165 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z747,(R (R Z4594 u48 48) u112 112),Z747,Z747⟩,⟨Z1594,(R Z5698 u120 120),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6818,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3415,Z7423,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3696,(R Z7551 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z5038 u48 48) u112 112) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u117 Z1914 117),(R Z6030 u74 74),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2755 53),Z6974,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z328,Z3879,Z7694,Z328⟩,⟨(R (R (R Z1234 u86 86) u96 96) u120 120),Z5203,(R (R (R Z1234 u86 86) u96 96) u120 120),(R (R (R Z1234 u86 86) u96 96) u120 120)⟩,⟨Z2040,Z6362,Z2040,Z2040⟩,⟨(R u57 Z2951 57),(R Z7092 u74 74),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4265,(R Z7842 u64 64),(R u78 Z629 78)⟩,⟨Z1469,(R Z5404 u120 120),Z1469,Z1469⟩,⟨Z2319,Z6666,Z2319,Z2319⟩,⟨Z3242,(R Z7306 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4662 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1623 32),Z5746,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2623,(R Z6838 u64 64),Z2623,Z2623⟩,⟨Z3471,Z7441,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3749,(R Z7627 u110 110),(R u68 Z164 68)⟩,⟨Z1102,(R Z5064 u86 86),Z1102,Z1102⟩,⟨Z1954,(R Z6100 u64 64),Z1954,Z1954⟩,⟨(R u53 Z2809 53),(R Z7000 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4092,Z7721,(R u68 Z361 68)⟩,⟨Z1300,(R (R Z5285 u48 48) u112 112),Z1300,Z1300⟩,⟨(R u57 Z2102 57),Z6450,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7117 u64 64) u74 74),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4310,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1499,Z5557,Z1499,Z1499⟩,⟨Z2413,(R Z6733 u74 74),Z2413,Z2413⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z7352 u64 64),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨Z899,Z4704,Z899,Z899⟩,⟨Z1724,(R (R Z5820 u48 48) u112 112),Z1724,Z1724⟩,⟨Z2670,(R Z6877 u64 64),Z2670,Z2670⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3803,Z7649,(R u65 Z208 65)⟩,⟨Z1163,(R (R (R Z5131 u48 48) u86 86) u112 112),Z1163,Z1163⟩,⟨Z1984,(R Z6162 u74 74),Z1984,Z1984⟩,⟨Z2878,Z7034,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R Z4134 u86 86),Z7761,(R u65 Z430 65)⟩,⟨(R u91 Z1368 91),(R Z5309 u120 120),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2189,Z6498,Z2189,Z2189⟩,⟨Z3096,(R (R Z7144 u64 64) u74 74),Z3096,Z3096⟩⟩,⟨⟨(R u11 Z718 11),(R (R Z4488 u48 48) u112 112),(R u11 Z718 11),(R u11 Z718 11)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5661,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2444,Z6784,Z2444,Z2444⟩,⟨Z3355,Z7398,Z3355,Z3355⟩⟩,⟨⟨(R u91 Z958 91),(R Z4919 u86 86),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1802,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1802,Z1802⟩,⟨(R (R Z2713 u100 100) u120 120),(R (R Z6900 u64 64) u74 74),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3589,Z7481,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3647,(R Z7521 u64 64),(R u65 Z28 65)⟩,⟨(R u68 Z1012 68),Z4978,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1877 53),Z5978,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2742 117),(R Z6945 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z303 u3 3),Z3860,Z7675,(R Z303 u3 3)⟩,⟨(R u32 Z1193 32),(R (R Z5183 u86 86) u120 120),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2020,Z6322,Z2020,Z2020⟩,⟨(R u121 Z2937 121),(R Z7076 u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4226 u48 48) u112 112),Z7818,(R u4 Z564 4)⟩,⟨(R u91 Z1429 91),Z5384,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2266 u42 42),Z6561,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3183,(R Z7170 u74 74),Z3183,Z3183⟩⟩,⟨⟨(R Z754 u75 75),(R Z4606 u120 120),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨(R u91 Z1598 91),(R Z5721 u120 120),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2582,Z6822,Z2582,Z2582⟩,⟨Z3422,Z7427,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3727,(R Z7566 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1067 117),Z5042,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1925,Z6050,Z1925,Z1925⟩,⟨(R u53 Z2759 53),Z6980,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z333,Z3883,Z7699,Z333⟩,⟨(R u57 Z1254 57),Z5234,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2053,(R Z6386 u110 110),Z2053,Z2053⟩,⟨(R u57 Z3000 57),(R Z7105 u74 74),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4280,(R Z7852 u64 64),(R u78 Z634 78)⟩,⟨Z1473,Z5417,Z1473,Z1473⟩,⟨Z2336,(R Z6710 u64 64),Z2336,Z2336⟩,⟨Z3246,Z7330,Z3246,Z3246⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4669 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R u32 Z1630 32) u64 64),(R (R (R Z5798 u48 48) u112 112) u120 120),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2645,(R Z6852 u110 110),Z2645,Z2645⟩,⟨Z3489,Z7447,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3775,Z7634,(R u68 Z169 68)⟩,⟨Z1135,(R Z5071 u86 86),Z1135,Z1135⟩,⟨Z1966,(R Z6114 u74 74),Z1966,Z1966⟩,⟨(R u53 Z2819 53),Z7006,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4104,(R (R Z7729 u64 64) u110 110),(R u68 Z371 68)⟩,⟨Z1310,(R (R (R Z5294 u48 48) u112 112) u120 120),Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6466,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3052,(R Z7122 u74 74),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z4392,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R u32 Z1504 32),(R (R Z5567 u48 48) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2417,(R Z6737 u74 74),Z2417,Z2417⟩,⟨Z3317,Z7364,Z3317,Z3317⟩⟩,⟨⟨Z914,(R Z4720 u120 120),Z914,Z914⟩,⟨(R u106 Z1743 106),Z5826,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2674,(R Z6885 u74 74),Z2674,Z2674⟩,⟨Z3538,Z7466,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3809,Z7653,(R u65 Z218 65)⟩,⟨Z1167,(R Z5137 u86 86),Z1167,Z1167⟩,⟨Z1998,Z6234,Z1998,Z1998⟩,⟨(R Z2883 u64 64),(R Z7055 u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4160 u86 86),(R Z7768 u64 64),(R Z464 u42 42)⟩,⟨(R u91 Z1378 91),Z5334,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u11 Z2207 11),Z6512,(R u11 Z2207 11),(R u11 Z2207 11)⟩,⟨(R Z3100 u122 122),(R Z7152 u74 74),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u11 Z723 11),(R Z4500 u120 120),(R u11 Z723 11),(R u11 Z723 11)⟩,⟨(R u32 Z1557 32),Z5682,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2448 u112 112),Z6788,(R Z2448 u112 112),(R Z2448 u112 112)⟩,⟨Z3373,Z7402,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4930 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1813 u100 100),(R (R Z5852 u48 48) u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2718 u100 100) u120 120),Z6924,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩,⟨Z3595,(R (R Z7485 u64 64) u110 110),Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3617,Z7499,(R u1 Z14 1)⟩,⟨(R u4 Z984 4),Z4940,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5859 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z6930,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R Z250 u14 14),Z3829,Z7658,(R Z250 u14 14)⟩,⟨Z1177,(R Z5160 u86 86),Z1177,Z1177⟩,⟨Z2005,Z6286,Z2005,Z2005⟩,⟨(R u57 Z2917 57),(R Z7062 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R (R u11 (R Z517 u3 3) 11) u27 27),(R Z4166 u86 86),Z7785,(R (R u11 (R Z517 u3 3) 11) u27 27)⟩,⟨(R u91 (R Z1391 u75 75) 91),Z5352,(R u91 (R Z1391 u75 75) 91),(R u91 (R Z1391 u75 75) 91)⟩,⟨Z2221,Z6533,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7157 u64 64) u74 74),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z734,(R (R Z4528 u48 48) u112 112),Z734,Z734⟩,⟨Z1568,(R (R Z5690 u48 48) u112 112),Z1568,Z1568⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6795,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3382,(R Z7410 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3683,Z7533,(R u65 Z33 65)⟩,⟨Z1023,(R (R Z5005 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1900 117),Z6002,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2748 117),Z6957,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z315,Z3868,(R Z7683 u110 110),Z315⟩,⟨(R u32 Z1202 32),(R Z5192 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2026,Z6338,Z2026,Z2026⟩,⟨(R u121 Z2942 121),(R (R Z7081 u64 64) u74 74),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z599,(R Z4240 u120 120),(R (R Z7829 u64 64) u110 110),Z599⟩,⟨Z1447,(R (R Z5397 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u106 Z2284 106),Z6578,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7297,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4634 u120 120),(R u32 Z764 32),(R u32 Z764 32)⟩,⟨(R u32 Z1609 32),(R (R (R Z5734 u48 48) u112 112) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2605,Z6827,Z2605,Z2605⟩,⟨Z3430,Z7432,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3737,Z7586,(R u4 Z155 4)⟩,⟨Z1090,(R Z5047 u120 120),Z1090,Z1090⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z6988 u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4052 u86 86),Z7710,(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5261 u48 48) u112 112),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R Z2078 u100 100) u112 112),Z6402,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u57 Z3013 57),(R Z7110 u74 74),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z644,Z4294,Z644,Z644⟩,⟨Z1481,(R (R Z5535 u48 48) u112 112),Z1481,Z1481⟩,⟨Z2347,Z6720,Z2347,Z2347⟩,⟨Z3259,(R Z7339 u110 110),Z3259,Z3259⟩⟩,⟨⟨Z864,Z4682,Z864,Z864⟩,⟨(R u65 Z1689 65),(R Z5807 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2661,(R Z6868 u64 64),Z2661,Z2661⟩,⟨Z3500,Z7454,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3784,Z7640,(R u1 Z180 1)⟩,⟨Z1151,(R Z5079 u86 86),Z1151,Z1151⟩,⟨(R Z1974 u110 110),(R Z6130 u74 74),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2844 117),(R Z7021 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4116,(R Z7740 u64 64),(R u68 Z379 68)⟩,⟨Z1319,(R Z5299 u120 120),Z1319,Z1319⟩,⟨(R u121 Z2128 121),Z6486,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3078 u64 64),(R Z7128 u74 74),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u11 Z711 11),(R Z4406 u120 120),(R u11 Z711 11),(R u11 Z711 11)⟩,⟨(R u32 Z1513 32),(R Z5573 u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2425 u48 48),(R Z6746 u74 74),(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3331,Z7380,Z3331,Z3331⟩⟩,⟨⟨(R Z940 u3 3),(R Z4907 u86 86),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1765,(R (R Z5841 u48 48) u112 112),Z1765,Z1765⟩,⟨Z2683,(R Z6891 u74 74),Z2683,Z2683⟩,⟨Z3564,Z7472,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3633,Z7506,(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z4949,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),Z5866,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2735 53),Z6936,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z256 78),Z3833,(R Z7663 u110 110),(R u78 Z256 78)⟩,⟨Z1181,(R (R (R Z5172 u48 48) u86 86) u112 112),Z1181,Z1181⟩,⟨Z2010,Z6298,Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R Z7069 u74 74),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u11 (R u4 Z551 4) 11),(R (R Z4176 u86 86) u120 120),Z7794,(R u11 (R u4 Z551 4) 11)⟩,⟨(R u32 Z1405 32),Z5361,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2239 u75 75),Z6542,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7161 u74 74),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z741,Z4546,Z741,Z741⟩,⟨(R u91 Z1591 91),(R Z5694 u120 120),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6806,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3390,Z7417,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3690,Z7544,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1033 53),(R (R Z5029 u48 48) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u117 Z1909 117),Z6022,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2752 117),Z6971,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z322,Z3876,(R Z7687 u64 64),Z322⟩,⟨(R (R Z1231 u86 86) u120 120),Z5200,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R u57 Z2947 57),(R Z7087 u74 74),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z626 78),Z4252,(R Z7837 u110 110),(R u78 Z626 78)⟩,⟨Z1458,(R (R Z5401 u48 48) u112 112),Z1458,Z1458⟩,⟨Z2310,Z6646,Z2310,Z2310⟩,⟨(R Z3234 u64 64),(R Z7303 u110 110),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z786 78),(R (R Z4656 u48 48) u112 112),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u32 Z1617 32),Z5741,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2610 u122 122),Z6832,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3462,Z7436,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3743,Z7621,(R u68 Z160 68)⟩,⟨Z1099,Z5055,Z1099,Z1099⟩,⟨Z1948,Z6090,Z1948,Z1948⟩,⟨Z2806,Z6992,Z2806,Z2806⟩⟩,⟨⟨(R u4 Z351 4),Z4076,Z7716,(R u4 Z351 4)⟩,⟨(R u121 Z1280 121),Z5280,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7114 u74 74) u110 110),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4302,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1496,(R (R Z5552 u48 48) u112 112),Z1496,Z1496⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),Z6729,(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,⟨Z3291,Z7344,Z3291,Z3291⟩⟩,⟨⟨Z888,Z4690,Z888,Z888⟩,⟨Z1706,(R (R Z5817 u48 48) u112 112),Z1706,Z1706⟩,⟨Z2667,Z6872,Z2667,Z2667⟩,⟨Z3527,Z7458,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3799,Z7644,(R u65 Z202 65)⟩,⟨Z1158,(R Z5112 u86 86),Z1158,Z1158⟩,⟨Z1979,(R Z6146 u74 74),Z1979,Z1979⟩,⟨(R u117 Z2848 117),(R Z7030 u64 64),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4126 u86 86),Z7754,(R u1 Z392 1)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5304,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z6492 u64 64),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3086,(R Z7139 u74 74),Z3086,Z3086⟩⟩,⟨⟨Z715,Z4416,Z715,Z715⟩,⟨Z1533,Z5585,Z1533,Z1533⟩,⟨Z2441,Z6779,Z2441,Z2441⟩,⟨Z3351,Z7395,Z3351,Z3351⟩⟩,⟨⟨(R u91 Z952 91),(R (R (R Z4914 u48 48) u86 86) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R Z1788 u3 3),(R (R Z5845 u48 48) u112 112),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2696,(R Z6896 u74 74),Z2696,Z2696⟩,⟨Z3585,Z7476,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3641,Z7516,(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4975 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z5966,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2739 117),(R Z6942 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z281,Z3854,Z7671,Z281⟩,⟨(R u32 Z1187 32),(R (R (R Z5176 u48 48) u86 86) u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2014,Z6310,Z2014,Z2014⟩,⟨(R u57 Z2929 57),(R Z7073 u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4186 u86 86),(R Z7807 u64 64),(R u4 Z560 4)⟩,⟨(R Z1418 u27 27),(R Z5369 u120 120),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2250,(R Z6553 u110 110),Z2250,Z2250⟩,⟨(R Z3179 u64 64),(R (R Z7166 u64 64) u74 74),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z751,(R (R Z4596 u48 48) u112 112),Z751,Z751⟩,⟨Z1595,Z5699,Z1595,Z1595⟩,⟨Z2560,Z6819,Z2560,Z2560⟩,⟨Z3417,Z7424,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3719,Z7555,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1062 117),(R (R Z5039 u48 48) u112 112),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1917 117),Z6038,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2756 53),Z6976,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z329,Z3880,Z7695,Z329⟩,⟨Z1235,(R Z5204 u120 120),Z1235,Z1235⟩,⟨Z2042,Z6374,Z2042,Z2042⟩,⟨(R u57 Z2953 57),(R Z7093 u74 74),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4266,(R (R Z7845 u64 64) u110 110),(R u78 Z631 78)⟩,⟨Z1470,Z5410,Z1470,Z1470⟩,⟨Z2320,(R Z6670 u64 64),Z2320,Z2320⟩,⟨Z3243,Z7314,Z3243,Z3243⟩⟩,⟨⟨(R u1 Z819 1),(R (R Z4664 u48 48) u112 112),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1627 32),(R (R Z5789 u48 48) u112 112),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2634,Z6842,Z2634,Z2634⟩,⟨Z3472,Z7442,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3754,(R Z7628 u110 110),(R u68 Z165 68)⟩,⟨Z1129,(R (R (R Z5066 u48 48) u86 86) u112 112),Z1129,Z1129⟩,⟨Z1957,(R Z6106 u74 74),Z1957,Z1957⟩,⟨(R u53 Z2810 53),Z7002,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4093 u48 48) u112 112),(R Z7722 u64 64),(R u68 Z365 68)⟩,⟨Z1302,Z5290,Z1302,Z1302⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6453,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3039 121),(R Z7118 u74 74),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z4374,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1500,(R (R Z5559 u48 48) u112 112),Z1500,Z1500⟩,⟨Z2414,(R Z6734 u74 74),Z2414,Z2414⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),Z7353,(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z905,(R Z4714 u120 120),Z905,Z905⟩,⟨(R Z1734 u42 42),(R (R Z5821 u48 48) u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2671,(R (R Z6880 u64 64) u110 110),Z2671,Z2671⟩,⟨Z3533,Z7462,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3805,Z7650,(R u65 Z212 65)⟩,⟨Z1164,(R (R Z5134 u86 86) u120 120),Z1164,Z1164⟩,⟨Z1986,(R Z6164 u74 74),Z1986,Z1986⟩,⟨(R Z2880 u64 64),(R Z7035 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4136 u86 86),(R Z7762 u64 64),(R u65 Z431 65)⟩,⟨(R u91 Z1369 91),Z5329,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2191,Z6506,Z2191,Z2191⟩,⟨Z3097,(R Z7146 u74 74),Z3097,Z3097⟩⟩,⟨⟨Z719,Z4490,Z719,Z719⟩,⟨Z1553,(R (R Z5673 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2445,Z6785,Z2445,Z2445⟩,⟨Z3357,Z7399,Z3357,Z3357⟩⟩,⟨⟨(R u91 Z961 91),(R Z4920 u86 86),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1803,(R (R (R Z5849 u48 48) u112 112) u120 120),Z1803,Z1803⟩,⟨(R (R Z2715 u100 100) u120 120),Z6917,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩,⟨Z3591,(R Z7482 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3649,Z7522,(R u65 Z29 65)⟩,⟨(R u68 Z1013 68),Z4994,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1879 53),Z5982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),Z6947,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z304 u3 3),Z3861,Z7676,(R Z304 u3 3)⟩,⟨Z1195,(R Z5184 u86 86),Z1195,Z1195⟩,⟨Z2021,Z6326,Z2021,Z2021⟩,⟨(R u121 Z2938 121),(R Z7077 u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4228 u48 48) u112 112),Z7820,(R u4 Z566 4)⟩,⟨(R u91 Z1430 91),(R Z5386 u120 120),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2268 u42 42) u48 48),Z6562,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨Z3199,(R (R Z7171 u64 64) u74 74),Z3199,Z3199⟩⟩,⟨⟨Z755,Z4614,Z755,Z755⟩,⟨Z1599,(R (R Z5725 u48 48) u112 112),Z1599,Z1599⟩,⟨Z2585,Z6823,Z2585,Z2585⟩,⟨Z3424,Z7428,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3729,Z7567,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5043 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1928,Z6054,Z1928,Z1928⟩,⟨(R u53 Z2760 53),(R Z6981 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z334,Z3884,(R Z7701 u110 110),Z334⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5251 u48 48) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2055 u48 48),Z6390,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u57 Z3001 57),(R (R Z7106 u64 64) u74 74),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4285 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1474,(R (R Z5525 u48 48) u112 112),Z1474,Z1474⟩,⟨(R Z2342 u110 110),(R Z6713 u74 74),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3247,Z7332,Z3247,Z3247⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4670 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R u32 Z1632 32) u64 64),(R (R Z5799 u48 48) u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2646,Z6854,Z2646,Z2646⟩,⟨Z3491,Z7450,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3776,Z7635,(R u68 Z171 68)⟩,⟨Z1137,(R Z5072 u86 86),Z1137,Z1137⟩,⟨Z1969,(R Z6118 u74 74),Z1969,Z1969⟩,⟨(R u53 Z2820 53),Z7007,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4106 u120 120),Z7730,(R u68 Z372 68)⟩,⟨Z1311,(R (R Z5295 u48 48) u112 112),Z1311,Z1311⟩,⟨(R u121 Z2121 121),Z6469,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3072,(R (R Z7124 u74 74) u110 110),Z3072,Z3072⟩⟩,⟨⟨Z705,(R (R Z4393 u48 48) u112 112),Z705,Z705⟩,⟨Z1505,(R (R (R Z5568 u48 48) u112 112) u120 120),Z1505,Z1505⟩,⟨Z2418,(R Z6739 u74 74),Z2418,Z2418⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨(R Z915 u86 86),Z4722,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1744,(R Z5834 u120 120),Z1744,Z1744⟩,⟨Z2677,(R Z6886 u74 74),Z2677,Z2677⟩,⟨Z3540,(R Z7467 u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3823,Z7654,(R u65 Z219 65)⟩,⟨Z1169,(R (R (R Z5141 u48 48) u86 86) u112 112),Z1169,Z1169⟩,⟨Z2000,Z6238,Z2000,Z2000⟩,⟨(R Z2884 u64 64),(R Z7056 u74 74),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R (R (R Z4161 u48 48) u86 86) u112 112),Z7776,(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1385 91),(R Z5336 u120 120),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2210,Z6526,Z2210,Z2210⟩,⟨(R Z3101 u122 122),(R Z7153 u74 74),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u11 Z724 11),Z4506,(R u11 Z724 11),(R u11 Z724 11)⟩,⟨(R u32 Z1561 32),(R Z5683 u120 120),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R Z2449 u112 112),Z6790,(R Z2449 u112 112),(R Z2449 u112 112)⟩,⟨Z3375,Z7405,Z3375,Z3375⟩⟩,⟨⟨(R u4 Z976 4),Z4931,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1814 u100 100),(R Z5853 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u53 Z2721 53),Z6925,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3596,Z7486,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39977 ok39977)
