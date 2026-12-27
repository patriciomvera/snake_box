import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s22749 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 229381) (lf 90117) (lf 90117)) (node (lf 12416589993) (lf 1144034160575987766) (lf 12416589993) (lf 12416589993)) (node (lf 14698537163) (lf 124809335308356) (lf 14698537163) (lf 14698537163)) (lf 1908945)) (node (node (lf 81000834017453136398098436) (lf 15435874332) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 131404458745999) (lf 17046683744) (lf 131404458745999) (lf 131404458745999)) (node (lf 14698569923) (lf 6936768483318561112078) (lf 14698569923) (lf 14698569923)) (lf 66527500640313)) (node (node (lf 118208171548823) (lf 963857188119035934) (lf 118208171548823) (lf 118208171548823)) (node (lf 136351858458776) (lf 1144052852273938528) (lf 136351858458776) (lf 136351858458776)) (node (lf 8523620383) (lf 6936804522011184791584) (lf 8523620383) (lf 8523620383)) (lf 3293455)) (node (node (lf 87046200935750735069642768) (lf 9371873826633658515502) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 1022431475360464928) (lf 13624729795) (lf 13624729795)) (node (lf 9150634525732254580904) (lf 990910678431367236) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3244369))) (node (node (node (lf 1335443) (lf 13690830853) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 8043708259921224646714) (lf 12550758539) (lf 12550758539)) (node (lf 130306155323533) (lf 5903597691702104670220) (lf 130306155323533) (lf 130306155323533)) (lf 2056437)) (node (node (lf 113810124955787) (lf 117654187327516) (lf 113810124955787) (lf 113810124955787)) (node (lf 11879686289) (lf 981896875395989580) (lf 11879686289) (lf 11879686289)) (node (lf 119311441748119) (lf 7969714098252183502870) (lf 119311441748119) (lf 119311441748119)) (lf 1007707)) (node (node (lf 12416393367) (lf 112161729380396) (lf 12416393367) (lf 12416393367)) (node (lf 1126004373065261226) (lf 124809334849548) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1585320401054597152) (lf 990906277968871456) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3211559)) (node (node (lf 12013887651) (lf 119858847760436) (lf 12013887651) (lf 12013887651)) (node (lf 125358017388738) (lf 1022420480646676518) (lf 125358017388738) (lf 125358017388738)) (lf 2056431) (lf 3539291))) (node (node (node (lf 139271) (lf 17046683655) (lf 139271) (lf 139271)) (node (lf 130304812916909) (lf 119860592590926) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300615) (lf 7969714092754625363980) (lf 114912858300615) (lf 114912858300615)) (lf 8121131109)) (node (node (lf 5436088337) (lf 8412499010814847860766) (lf 5436088337) (lf 5436088337)) (node (lf 11363716799950966136882) (lf 9150611994532729618510) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 103971162662587912732344344) (lf 846764694902669338) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 139104664395965)) (node (node (lf 33537319477275) (lf 963864884700430380) (lf 33537319477275) (lf 33537319477275)) (node (lf 139100906021045) (lf 1022413882503069718) (lf 139100906021045) (lf 139100906021045)) (node (lf 128108474179749) (lf 990895283255083046) (lf 128108474179749) (lf 128108474179749)) (lf 3424565)) (node (node (lf 1026919682631049378) (lf 9150611980239078457396) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 8486466157489704943750) (lf 124809335144496) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941733) (lf 3539307))) (node (node (node (lf 1138699) (lf 12080021532) (lf 1138699) (lf 1138699)) (node (lf 91276186993368266130636814) (lf 14362083414) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12396576851988690042896) (lf 990900779068473356) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 8121147495)) (node (node (lf 1728659) (lf 126454441230366) (lf 1728659) (lf 1728659)) (node (lf 93696104730989123407855654) (lf 1135024762163822678) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 137453652033738) (lf 120958896013338) (lf 137453652033738) (lf 137453652033738)) (lf 3416479)) (node (node (lf 2080595983) (lf 8043618181331607306286) (lf 2080595983) (lf 2080595983)) (node (lf 69823216672799) (lf 124807320944666) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870067985174806694) (lf 7231979464182001549372) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473723)) (node (node (lf 3288670247) (lf 963882476215304246) (lf 3288670247) (lf 3288670247)) (node (lf 14027399365) (lf 1022421581634715708) (lf 14027399365) (lf 14027399365)) (lf 1958119) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 10603446277) (lf 155659) (lf 155659)) (node (lf 3154485291) (lf 1144039658134208566) (lf 3154485291) (lf 3154485291)) (node (lf 1679437) (lf 124809335324742) (lf 1679437) (lf 1679437)) (lf 1071986469257216176)) (node (node (lf 112159850864778) (lf 1026932871938015260) (lf 112159850864778) (lf 112159850864778)) (node (lf 8781505959783715651726) (lf 139653278580836) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12544308436063486623812) (lf 7305766415188206534670) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16712130793)) (node (node (lf 963853893275631750) (lf 9371927861033094037534) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638710399003) (lf 124803965206540) (lf 34638710399003) (lf 34638710399003)) (node (lf 8523571279) (lf 7674692299359418548256) (lf 8523571279) (lf 8523571279)) (lf 3277079)) (node (node (lf 88521290481808) (lf 9371927869829187059758) (lf 88521290481808) (lf 88521290481808)) (node (lf 55530505150531) (lf 1044959918857977888) (lf 55530505150531) (lf 55530505150531)) (lf 909411) (lf 3424597))) (node (node (node (lf 106501) (lf 1106004) (lf 106501) (lf 106501)) (node (lf 26941055082509) (lf 9150611983537613340730) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132676) (lf 6124994649384040972300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2056439)) (node (node (lf 7600842263877932630150) (lf 1144034160575987740) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 3959857203) (lf 1144026463994642508) (lf 3959857203) (lf 3959857203)) (node (lf 135804116066455) (lf 990888685111476246) (lf 135804116066455) (lf 135804116066455)) (lf 2056411)) (node (node (lf 1777817) (lf 119858310889516) (lf 1777817) (lf 1777817)) (node (lf 33539064504365) (lf 124804099424270) (lf 33539064504365) (lf 33539064504365)) (node (lf 811075) (lf 1044956070567280672) (lf 811075) (lf 811075)) (lf 3375405)) (node (node (lf 55528357437477) (lf 136351522422836) (lf 55528357437477) (lf 55528357437477)) (node (lf 98530627489893313900199942) (lf 1022431475763118118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1859755) (lf 3514795))) (node (node (node (lf 79791760605869320014184452) (lf 117654187327493) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 6936768500368374268044) (lf 136353267253326) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 113813078204559) (lf 7010510422517748121612) (lf 113813078204559) (lf 113813078204559)) (lf 8389566549)) (node (node (lf 11879456911) (lf 927828389891850270) (lf 11879456911) (lf 11879456911)) (node (lf 12148170917) (lf 1035947767908483156) (lf 12148170917) (lf 12148170917)) (node (lf 136354006221000) (lf 120957016735770) (lf 136354006221000) (lf 136354006221000)) (lf 17114783935)) (node (node (lf 18144022454295) (lf 1116987273641721900) (lf 18144022454295) (lf 18144022454295)) (node (lf 1135011022429913260) (lf 1022425977131155478) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9003056068993060733092) (lf 990906278371524646) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3359031)) (node (node (lf 56628540203047) (lf 1116994970222805046) (lf 56628540203047) (lf 56628540203047)) (node (lf 5973286983) (lf 855785090914435128) (lf 5973286983) (lf 5973286983)) (lf 16980484325) (lf 3391859))) (node (node (node (lf 9597722763) (lf 136347495350300) (lf 9597722763) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 138552827412566) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858316945) (lf 1044956069225103372) (lf 114912858316945) (lf 114912858316945)) (lf 8523800663)) (node (node (lf 1245330) (lf 8486421095098641645598) (lf 1245330) (lf 1245330)) (node (lf 31339772813337) (lf 9150621006130030886998) (lf 31339772813337) (lf 31339772813337)) (node (lf 16913244378) (lf 120959567183898) (lf 16913244378) (lf 16913244378)) (lf 3178761)) (node (node (lf 88521357582479) (lf 119858445107246) (lf 88521357582479) (lf 88521357582479)) (node (lf 140200551768223) (lf 124809065988122) (lf 140200551768223) (lf 140200551768223)) (node (lf 57731273498665) (lf 990896384243122236) (lf 57731273498665) (lf 57731273498665)) (lf 3244349)) (node (node (lf 3825541157) (lf 981897974504865846) (lf 3825541157) (lf 3825541157)) (node (lf 15638077641) (lf 1022435875286089788) (lf 15638077641) (lf 15638077641)) (lf 17114718439) (lf 3416479)))) (node (node (node (node (lf 548883) (lf 11678048302) (lf 548883) (lf 548883)) (node (lf 11745468587) (lf 117660227125306) (lf 11745468587) (lf 11745468587)) (node (lf 12249124496039062568972) (lf 138003474939984) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 958515)) (node (node (lf 1171471) (lf 113256140750876) (lf 1171471) (lf 1171471)) (node (lf 26941189365777) (lf 138555109113976) (lf 26941189365777) (lf 26941189365777)) (node (lf 1761367) (lf 747680004065935382) (lf 1761367) (lf 1761367)) (lf 16712114393)) (node (node (lf 2214797335) (lf 9298194927933650157598) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550600218) (lf 1022413881831981068) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 5839118367) (lf 7969849211738563002400) (lf 5839118367) (lf 5839118367)) (lf 3178785)) (node (node (lf 10805772432) (lf 12080037940) (lf 10805772432) (lf 10805772432)) (node (lf 55531042086981) (lf 1022420480512458788) (lf 55531042086981) (lf 55531042086981)) (lf 614443) (lf 3178841))) (node (node (node (lf 122887) (lf 786439) (lf 122887) (lf 122887)) (node (lf 90673421238057828838834188) (lf 119860458373196) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854107422429315212) (lf 828739301008424972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056419)) (node (node (lf 1140973581) (lf 139646433230876) (lf 1140973581) (lf 1140973581)) (node (lf 12148170915) (lf 963883576398102606) (lf 12148170915) (lf 12148170915)) (node (lf 9076770979996205891734) (lf 7010609507207108591638) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14020088513050675347516)) (node (node (lf 32437673631771) (lf 136350985551916) (lf 32437673631771) (lf 32437673631771)) (node (lf 68723570860077) (lf 1022413881966198798) (lf 68723570860077) (lf 68723570860077)) (node (lf 1859779) (lf 7010609514903689986084) (lf 1859779) (lf 1859779)) (lf 3522863)) (node (node (lf 88255274414891845003001860) (lf 8043744285419708792884) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151171) (lf 1044959919260631078) (lf 118211393151171) (lf 118211393151171)) (lf 9224444023323630321834) (lf 3506533))) (node (node (node (lf 1646727) (lf 1117010364392734806) (lf 1646727) (lf 1646727)) (node (lf 8707709974640019669132) (lf 14630469716) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781587041621250719886) (lf 6936804511016068513804) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 16980582645)) (node (node (lf 14026940557) (lf 7600896314765679738910) (lf 14026940557) (lf 14026940557)) (node (lf 16443187381) (lf 138546787385428) (lf 16443187381) (lf 16443187381)) (node (lf 1117012018962432152) (lf 120957419438106) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 2089213)) (node (node (lf 18144022421519) (lf 8412526041208705155118) (lf 18144022421519) (lf 18144022421519)) (node (lf 1564735) (lf 138003474464790) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798918) (lf 990899681972748336) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178809)) (node (node (lf 127005338427555) (lf 14362001462) (lf 127005338427555) (lf 127005338427555)) (node (lf 7047028805) (lf 1022431476971077688) (lf 7047028805) (lf 7047028805)) (lf 16980484269) (lf 3252619))) (node (node (node (lf 13624270987) (lf 927843783054671900) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 126458467762266) (lf 105015240155303) (lf 105015240155303)) (node (lf 941365585509941392) (lf 120955808727054) (lf 941365585509941392) (lf 941365585509941392)) (lf 7986667575)) (node (node (lf 1237015) (lf 927828391100006430) (lf 1237015) (lf 1237015)) (node (lf 11511025036863824265240) (lf 9150612001129799385178) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305359) (lf 127558113624090) (lf 6510305359) (lf 6510305359)) (lf 3293449)) (node (node (lf 855771900802154638) (lf 136351119769646) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1144019321196232862) (lf 1022407286104293408) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 13282196222757233557544) (lf 7969930291925018607676) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 3227973)) (node (node (lf 7046897705) (lf 6443139126) (lf 7046897705) (lf 7046897705)) (node (lf 6107537483) (lf 1022431477373730878) (lf 6107537483) (lf 6107537483)) (lf 17114718383) (lf 3539325)))) (node (node (node (node (lf 1335431) (lf 126452897726518) (lf 1335431) (lf 1335431)) (node (lf 11745452195) (lf 126456320278586) (lf 11745452195) (lf 11745452195)) (node (lf 121509793849485) (lf 138003475005528) (lf 121509793849485) (lf 121509793849485)) (lf 811059)) (node (node (lf 81605370651179753903570950) (lf 1135020364117164060) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 11879702701) (lf 8486430127586663841868) (lf 11879702701) (lf 11879702701)) (node (lf 47834326425623) (lf 6125039690877872898070) (lf 47834326425623) (lf 47834326425623)) (lf 16711884985)) (node (node (lf 5972959257) (lf 11543167020) (lf 5972959257) (lf 5972959257)) (node (lf 105016045559979) (lf 1022424876948422668) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288977) (lf 990899680899006496) (lf 6510288977) (lf 6510288977)) (lf 3522851)) (node (node (lf 11476967587) (lf 112162266251316) (lf 11476967587) (lf 11476967587)) (node (lf 125907840344261) (lf 1022435873675477028) (lf 125907840344261) (lf 125907840344261)) (lf 2056429) (lf 3359067))) (node (node (node (lf 1171591) (lf 16643981317) (lf 1171591) (lf 1171591)) (node (lf 103915460059277) (lf 138552156323916) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535523106831) (lf 1044912086343434252) (lf 44535523106831) (lf 44535523106831)) (lf 1728691)) (node (node (lf 2214731789) (lf 94568603549726) (lf 2214731789) (lf 2214731789)) (node (lf 837768498751226002) (lf 9371927887421373104206) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332287348821) (lf 7969930271034297679894) (lf 53332287348821) (lf 53332287348821)) (lf 1711436585663037500)) (node (node (lf 50031738707987) (lf 9150503889449974857772) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570810909) (lf 1044959917650018318) (lf 68723570810909) (lf 68723570810909)) (node (lf 107598678076773038304280644) (lf 6936768496512700645414) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260721)) (node (node (lf 125906229502117) (lf 9371927873127721943092) (lf 125906229502117) (lf 125906229502117)) (node (lf 7896134315035445444742) (lf 1022424879364341808) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 7315693613) (lf 3211625))) (node (node (node (lf 1384601) (lf 11543085084) (lf 1384601) (lf 1384601)) (node (lf 26941189316623) (lf 16643981396) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 7969840193544191967244) (lf 1712209) (lf 1712209)) (lf 16980549813)) (node (node (lf 1204243) (lf 117658348077086) (lf 1204243) (lf 1204243)) (node (lf 34638441930791) (lf 981902372954128470) (lf 34638441930791) (lf 34638441930791)) (node (lf 1126020867820241098) (lf 120958627545114) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3195139)) (node (node (lf 4228128799) (lf 1035923578652377134) (lf 4228128799) (lf 4228128799)) (node (lf 69823216705583) (lf 124805710135322) (lf 69823216705583) (lf 69823216705583)) (node (lf 131407143297191) (lf 7674692312553558081592) (lf 131407143297191) (lf 131407143297191)) (lf 3309881)) (node (node (lf 1035923583082487942) (lf 15435874358) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 13490512069) (lf 124809335210040) (lf 13490512069) (lf 13490512069)) (lf 7449927759) (lf 3449251))) (node (node (node (lf 42334217805837) (lf 14362001436) (lf 42334217805837) (lf 42334217805837)) (node (lf 131403519221903) (lf 15301640288) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107619411) (lf 8560009904213916385294) (lf 6107619411) (lf 6107619411)) (lf 17114783975)) (node (node (lf 84023517546404981246148614) (lf 963857187447930910) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 136901614280873) (lf 1117018059967332448) (lf 136901614280873) (lf 136901614280873)) (node (lf 8523620439) (lf 8560036935707285307424) (lf 8523620439) (lf 8523620439)) (lf 3260685)) (node (node (lf 104464276177038) (lf 7896134300734210031662) (lf 104464276177038) (lf 104464276177038)) (node (lf 5570617411) (lf 1022420480244023328) (lf 5570617411) (lf 5570617411)) (node (lf 16712016101) (lf 7969930293024530235454) (lf 16712016101) (lf 16712016101)) (lf 3342663)) (node (node (lf 15637749927) (lf 119853210615862) (lf 15637749927) (lf 15637749927)) (node (lf 13758980291) (lf 1044959920871243838) (lf 13758980291) (lf 13758980291)) (lf 1958065) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 229383) (lf 155653) (lf 155653)) (node (lf 15637815465) (lf 136347495694390) (lf 15637815465) (lf 15637815465)) (node (lf 13893197963) (lf 1044959921273897028) (lf 13893197963) (lf 13893197963)) (lf 1908913)) (node (node (lf 112711552835723) (lf 16643981340) (lf 112711552835723) (lf 112711552835723)) (node (lf 7010555477762724118670) (lf 126459138850916) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14698569875) (lf 990888684574605326) (lf 14698569875) (lf 14698569875)) (lf 13872496543863466164312)) (node (node (lf 118208171532435) (lf 9150548917749667250206) (lf 118208171532435) (lf 118208171532435)) (node (lf 136351858360472) (lf 124805710831654) (lf 136351858360472) (lf 136351858360472)) (node (lf 6107619407) (lf 7969822190140798730272) (lf 6107619407) (lf 6107619407)) (lf 3162391)) (node (node (lf 10625756950164884619280) (lf 8043744282121173909550) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14161600707) (lf 1022435873407041568) (lf 14161600707) (lf 14161600707)) (node (lf 909421) (lf 990910679236673616) (lf 909421) (lf 909421)) (lf 3342673))) (node (node (node (lf 1597587) (lf 13691314252) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 102261024522298) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121509793800333) (lf 6493893502061884063756) (lf 121509793800333) (lf 121509793800333)) (lf 2007267)) (node (node (lf 113811198828687) (lf 1135024762163740700) (lf 113811198828687) (lf 113811198828687)) (node (lf 797232803100295312) (lf 8486484170782192386124) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 135804250415303) (lf 990879889018322966) (lf 135804250415303) (lf 135804250415303)) (lf 1007675)) (node (node (lf 14563877015) (lf 113261241024556) (lf 14563877015) (lf 14563877015)) (node (lf 1126003273486450858) (lf 138003474382860) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1859683) (lf 8560226086891635212320) (lf 1859683) (lf 1859683)) (lf 3227943)) (node (node (lf 8338730055520019054755) (lf 12080382004) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125358017413317) (lf 1022421580158320678) (lf 125358017413317) (lf 125358017413317)) (lf 1958091) (lf 3162463))) (node (node (node (lf 204817) (lf 17046757502) (lf 204817) (lf 204817)) (node (lf 130304007577741) (lf 13825212494) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912858300559) (lf 990879888347234316) (lf 114912858300559) (lf 114912858300559)) (lf 8121131093)) (node (node (lf 5436219409) (lf 9297942726354516951070) (lf 5436219409) (lf 5436219409)) (node (lf 11363716799950764785700) (lf 9150621001731984375886) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 103972048137830297584074776) (lf 855771894291628058) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 9371909854331165917228) (lf 33537051025421) (lf 33537051025421)) (node (lf 139100906021037) (lf 1022418280549646358) (lf 139100906021037) (lf 139100906021037)) (node (lf 9003074085041039229124) (lf 990896382766727206) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3473717)) (node (node (lf 1026919682631073957) (lf 9371972909123995729972) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1646665) (lf 138003474677808) (lf 1646665) (lf 1646665)) (lf 2072813) (lf 3285391))) (node (node (node (lf 1006739467) (lf 442396) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 125358687682646) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396644407632502292496) (lf 7969930265536739541004) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8121147479)) (node (node (lf 12013723795) (lf 136350046027806) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 1144031961552781398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 139103053766861) (lf 1044938474622779418) (lf 139103053766861) (lf 139103053766861)) (lf 3514795)) (node (node (lf 4228112411) (lf 9371783754641110941742) (lf 4228112411) (lf 4228112411)) (node (lf 105015911243935) (lf 124807723647002) (lf 105015911243935) (lf 105015911243935)) (node (lf 1908841) (lf 7305766440476973973564) (lf 1908841) (lf 1908841)) (lf 3506491)) (node (node (lf 3825541159) (lf 981896874993221686) (lf 3825541159) (lf 3825541159)) (node (lf 14564270277) (lf 1022424880169648188) (lf 14564270277) (lf 14564270277)) (lf 2089199) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 10603446279) (lf 286731) (lf 286731)) (node (lf 3959791659) (lf 112162668904506) (lf 3959791659) (lf 3959791659)) (node (lf 44535388872717) (lf 1044959921408114758) (lf 44535388872717) (lf 44535388872717)) (lf 974965)) (node (node (lf 918828891648401546) (lf 1035940071326973980) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8781505959783715618958) (lf 136354877866086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1531287650886656082) (lf 7674701296663068655630) (lf 1531287650886656082) (lf 1531287650886656082)) (lf 16712130777)) (node (node (lf 963857191877664902) (lf 1144001175227203614) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 33539064487963) (lf 1022405085738827788) (lf 33539064487963) (lf 33539064487963)) (node (lf 6107553823) (lf 7969840204539308245024) (lf 6107553823) (lf 6107553823)) (lf 3293463)) (node (node (lf 10805821592) (lf 1135002771931267118) (lf 10805821592) (lf 10805821592)) (node (lf 55531042021443) (lf 1022408385884373028) (lf 55531042021443) (lf 55531042021443)) (lf 909355) (lf 3473749))) (node (node (node (lf 303109) (lf 14362001413) (lf 303109) (lf 303109)) (node (lf 33538124849165) (lf 113263388508236) (lf 33538124849165) (lf 33538124849165)) (node (lf 8117504253868195217548) (lf 7010438364923710062604) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2023651)) (node (node (lf 7600842271574581174406) (lf 125351037239324) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 3557187619) (lf 9150611993433217990732) (lf 3557187619) (lf 3557187619)) (node (lf 1108004270019068102) (lf 6936804516513626652694) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 2056379)) (node (node (lf 12416458905) (lf 11543511084) (lf 12416458905) (lf 12416458905)) (node (lf 33539064504349) (lf 1022405085873045518) (lf 33539064504349) (lf 33539064504349)) (node (lf 811043) (lf 990883188492779556) (lf 811043) (lf 811043)) (lf 3457325)) (node (node (lf 55528894341157) (lf 138550545711156) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1022435873809694758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2056395) (lf 3391845))) (node (node (node (lf 1187975) (lf 117656804655190) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486564) (lf 138552290541646) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532684431) (lf 990883186882166796) (lf 131405532684431) (lf 131405532684431)) (lf 8389566517)) (node (node (lf 14026940559) (lf 1026907583170396190) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 125351037239380) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311374549144) (lf 1044923081459761178) (lf 119311374549144) (lf 119311374549144)) (lf 17114718399)) (node (node (lf 18144022454287) (lf 1135001672419639340) (lf 18144022454287) (lf 18144022454287)) (node (lf 138551150198964) (lf 1022431474689376278) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 7010609521500759752752) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183)) (node (node (lf 88858040197222780681601030) (lf 13690830902) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 7047028807) (lf 1022421581366280248) (lf 7047028807) (lf 7047028807)) (lf 15906676941) (lf 3424627))) (node (node (node (lf 11476770955) (lf 138546787041308) (lf 11476770955) (lf 11476770955)) (node (lf 97318524510375) (lf 139652339056726) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448465) (lf 675618011176157198) (lf 14027448465) (lf 14027448465)) (lf 8523800631)) (node (node (lf 12080840850) (lf 9371864810638310735902) (lf 12080840850) (lf 12080840850)) (node (lf 66524279136309) (lf 9372081014206750490710) (lf 66524279136309) (lf 66524279136309)) (node (lf 138553297944780) (lf 972891874627551258) (lf 138553297944780) (lf 138553297944780)) (lf 3211529)) (node (node (lf 105014166282391) (lf 11677728814) (lf 105014166282391) (lf 105014166282391)) (node (lf 105015844126878) (lf 15235514394) (lf 105015844126878) (lf 105015844126878)) (node (lf 66527500755017) (lf 8560145037491505184828) (lf 66527500755017) (lf 66527500755017)) (lf 3277117)) (node (node (lf 7046766629) (lf 113256140750902) (lf 7046766629) (lf 7046766629)) (node (lf 15638143177) (lf 124809335242812) (lf 15638143177) (lf 15638143177)) (lf 16040911055) (lf 3441021)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12080021509) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234467) (lf 119859250413626) (lf 11611234467) (lf 11611234467)) (node (lf 121510062301387) (lf 1044959922079203408) (lf 121510062301387) (lf 121510062301387)) (lf 974947)) (node (node (lf 43433863553039) (lf 1026933971449659420) (lf 43433863553039) (lf 43433863553039)) (node (lf 11215841098488869093392) (lf 139654620758136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5973401671) (lf 846759197344481302) (lf 5973401671) (lf 5973401671)) (lf 16712114361)) (node (node (lf 3825410071) (lf 9372080983420424912926) (lf 3825410071) (lf 3825410071)) (node (lf 94905178115550791936065562) (lf 1022418279878557708) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 8523538463) (lf 990896382364074016) (lf 8523538463) (lf 8523538463)) (lf 3211553)) (node (node (lf 2617548835) (lf 98962489393204) (lf 2617548835) (lf 2617548835)) (node (lf 97926090784102505085681668) (lf 1022424878559035428) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 109412288176133264657432618) (lf 3227993))) (node (node (node (lf 188423) (lf 1106016) (lf 188423) (lf 188423)) (node (lf 97318390292621) (lf 13690994764) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854109071898083468) (lf 936825693675929612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056403)) (node (node (lf 2214731791) (lf 1144040757645852700) (lf 2214731791) (lf 2214731791)) (node (lf 12148170899) (lf 9371909873022863589454) (lf 12148170899) (lf 12148170899)) (node (lf 1108004270018969750) (lf 990895282181341206) (lf 1108004270018969750) (lf 1108004270018969750)) (lf 1711436586065756220)) (node (node (lf 50029859676187) (lf 138550008840236) (lf 50029859676187) (lf 50029859676187)) (node (lf 68723570860061) (lf 1022420479036063758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1859747) (lf 990899681167441956) (lf 1859747) (lf 1859747)) (lf 3178801)) (node (node (lf 99517413499043) (lf 963869282746941492) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 1022418282294476848) (lf 127007486173379) (lf 127007486173379)) (lf 1941613) (lf 3359079))) (node (node (node (lf 1253521) (lf 139646433230853) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488437388) (lf 786516) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071971074416656526) (lf 990893082486964236) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 16712114405)) (node (node (lf 11879587985) (lf 112160789856286) (lf 11879587985) (lf 11879587985)) (node (lf 12685058213) (lf 139646433230932) (lf 12685058213) (lf 12685058213)) (node (lf 136354006106264) (lf 846773490995822618) (lf 136354006106264) (lf 136354006106264)) (lf 2089209)) (node (node (lf 34636831121431) (lf 11677384750) (lf 34636831121431) (lf 34636831121431)) (node (lf 34638576148527) (lf 1044959918186889238) (lf 34638576148527) (lf 34638576148527)) (node (lf 108203214782563847118798886) (lf 7969930285327948841008) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211577)) (node (node (lf 783718705347707014) (lf 14630469686) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 5973352521) (lf 972878681226281016) (lf 5973352521) (lf 5973352521)) (lf 15906480301) (lf 3375481))) (node (node (node (lf 909820592747806859) (lf 13690830876) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 97318524477583) (lf 136354072559706) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 6493974567954688507918) (lf 1728595) (lf 1728595)) (lf 17114800375)) (node (node (lf 47832447049751) (lf 8486430102297896402974) (lf 47832447049751) (lf 47832447049751)) (node (lf 94300641405253634983526424) (lf 9298194960918998990938) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 8523620443) (lf 990882088712699936) (lf 8523620443) (lf 8523620443)) (lf 3326217)) (node (node (lf 87971601760398) (lf 138550143057966) (lf 87971601760398) (lf 87971601760398)) (node (lf 139650795946142) (lf 1022408385615937568) (lf 139650795946142) (lf 139650795946142)) (node (lf 15638257893) (lf 990906279847919676) (lf 15638257893) (lf 15638257893)) (lf 3293509)) (node (node (lf 11342766245) (lf 117654187327542) (lf 11342766245) (lf 11342766245)) (node (lf 5167996939) (lf 972881979761164350) (lf 5167996939) (lf 5167996939)) (lf 16040714415) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 12482723845) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 136351925076026) (lf 12550791339) (lf 12550791339)) (node (lf 121510062301381) (lf 1044959922616074328) (lf 121510062301381) (lf 121510062301381)) (lf 679987)) (node (node (lf 81605370723245044590043142) (lf 1144027563506122780) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11879702697) (lf 9298086866831360507980) (lf 11879702697) (lf 11879702697)) (node (lf 5839052823) (lf 6789122477532624715798) (lf 5839052823) (lf 5839052823)) (lf 9187586568371679461560)) (node (node (lf 5973155865) (lf 918828887084285996) (lf 5973155865) (lf 5973155865)) (node (lf 105015911276715) (lf 1022425976460066828) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510288929) (lf 7674737335355692335136) (lf 6510288929) (lf 6510288929)) (lf 3178789)) (node (node (lf 12013838499) (lf 113261777895476) (lf 12013838499) (lf 12013838499)) (node (lf 112163609419970) (lf 124809335046180) (lf 112163609419970) (lf 112163609419970)) (lf 1941707) (lf 3391835))) (node (node (node (lf 1237127) (lf 16912449541) (lf 1237127) (lf 1237127)) (node (lf 103915728511141) (lf 139651667968076) (lf 103915728511141) (lf 103915728511141)) (node (lf 5436465167) (lf 6493974566855176880140) (lf 5436465167) (lf 5436465167)) (lf 9224480056518695862450)) (node (node (lf 3288473613) (lf 6641611579735509680158) (lf 3288473613) (lf 3288473613)) (node (lf 1482805) (lf 1117005965339394126) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 990906277297782806) (lf 66526426882133) (lf 66526426882133)) (lf 16980549853)) (node (node (lf 50031738707979) (lf 8043708252224643252268) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570745373) (lf 124804636295190) (lf 68723570745373) (lf 68723570745373)) (node (lf 107598678076773038304280612) (lf 990888686185218086) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3309873)) (node (node (lf 810742502202319010) (lf 1135006070466150452) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486430125394151096454) (lf 1022425978875985968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 8389501005) (lf 3309929))) (node (node (node (lf 1646745) (lf 1135001672419213340) (lf 1646745) (lf 1646745)) (node (lf 61026184060967) (lf 16912449620) (lf 61026184060967) (lf 61026184060967)) (node (lf 53331750412365) (lf 990895281510252556) (lf 53331750412365) (lf 53331750412365)) (lf 16443547829)) (node (node (lf 1812127763) (lf 119857371365406) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 9298140915524447191126) (lf 34638441930775) (lf 34638441930775)) (node (lf 137453719216338) (lf 855787287454646298) (lf 137453719216338) (lf 137453719216338)) (lf 3260675)) (node (node (lf 17044242358287) (lf 102266258800686) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216705567) (lf 124806381305882) (lf 69823216705567) (lf 69823216705567)) (node (lf 9076870068535266394310) (lf 7969840217733447778360) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3359035)) (node (node (lf 1035923583015338118) (lf 16643981366) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14027399367) (lf 120958628094008) (lf 14027399367) (lf 14027399367)) (lf 7449927727) (lf 3473785))) (node (node (node (lf 80999653353768227677749252) (lf 14630469660) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 15435874400) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698602707) (lf 6936723447322287325198) (lf 14698602707) (lf 14698602707)) (lf 17114783959)) (node (node (lf 84023517546408279848181766) (lf 86867861733406) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136901614280857) (lf 1135032458745249888) (lf 136901614280857) (lf 136901614280857)) (node (lf 6510272543) (lf 6936768493214165762080) (lf 6510272543) (lf 6510272543)) (lf 3326221)) (node (node (lf 1318945) (lf 8043708253324154880046) (lf 1318945) (lf 1318945)) (node (lf 13356277955) (lf 1022421579755667488) (lf 13356277955) (lf 13356277955)) (node (lf 15638241481) (lf 990910678028714046) (lf 15638241481) (lf 15638241481)) (lf 3457357)) (node (node (lf 11879653541) (lf 1026940568519524406) (lf 11879653541) (lf 11879653541)) (node (lf 14698520779) (lf 1022425980218163268) (lf 14698520779) (lf 14698520779)) (lf 1941737) (lf 3473791))))) (node (node (node (node (node (lf 548869) (lf 112155286536199) (lf 548869) (lf 548869)) (node (lf 15637881001) (lf 138546787385398) (lf 15637881001) (lf 15637881001)) (node (lf 14698504387) (lf 1022431477910601798) (lf 14698504387) (lf 14698504387)) (lf 15638077617)) (node (node (lf 112711552868493) (lf 16912449564) (lf 112711552868493) (lf 112711552868493)) (node (lf 8781505959783715651750) (lf 136354743648356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 981902380672499858) (lf 7010609502809062080526) (lf 981902380672499858) (lf 981902380672499858)) (lf 13872496543863466164280)) (node (node (lf 711652314142883974) (lf 9371909846634584522782) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1116994424494424216) (lf 1022395190134030348) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 8523571287) (lf 990893083829141536) (lf 8523571287) (lf 8523571287)) (lf 3211543)) (node (node (lf 10625756950164750401552) (lf 981880382721572910) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14161633475) (lf 124809335013408) (lf 14161633475) (lf 14161633475)) (node (lf 893027) (lf 8560262142076933308496) (lf 893027) (lf 893027)) (lf 3375445))) (node (node (node (lf 1597603) (lf 13825064965) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 9298140900131284402234) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 675616911664529420) (lf 130305886822541) (lf 130305886822541)) (lf 2007251)) (node (node (lf 6420178585566483398790) (lf 1144031961552699420) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1466419) (lf 1117004865827766348) (lf 1466419) (lf 1466419)) (node (lf 119311441649815) (lf 6936723451720333836310) (lf 119311441649815) (lf 119311441649815)) (lf 2072827)) (node (node (lf 1319065) (lf 11543412780) (lf 1319065) (lf 1319065)) (node (lf 1126004372998078634) (lf 1044959917515800588) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 827491) (lf 990910676015448096) (lf 827491) (lf 827491)) (lf 3260711)) (node (node (lf 1351717) (lf 125356405981236) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1022424878693253158) (lf 1630279) (lf 1630279)) (lf 1958059) (lf 3318163))) (node (node (node (lf 335889) (lf 6443139077) (lf 335889) (lf 335889)) (node (lf 103915460010125) (lf 125358150811726) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 6936714439023520940044) (lf 114912858267791) (lf 114912858267791)) (lf 8121131061)) (node (node (lf 9731956877) (lf 98966650126366) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 9298194954321929224270) (lf 101716973740197) (lf 101716973740197)) (node (lf 136903762043081) (lf 936836688792256538) (lf 136903762043081) (lf 136903762043081)) (lf 2089087)) (node (node (lf 33537319477261) (lf 981879283209945132) (lf 33537319477261) (lf 33537319477261)) (node (lf 139100905971885) (lf 1022420479572934678) (lf 139100905971885) (lf 139100905971885)) (node (lf 9003074085041039229092) (lf 990899681301659686) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3506485)) (node (node (lf 1368103) (lf 12482723894) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1044959919931719728) (lf 4899528773) (lf 4899528773)) (lf 1941709) (lf 3482023))) (node (node (node (lf 1812045835) (lf 113254932594716) (lf 1812045835) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 126458199326806) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396644407632368042000) (lf 990906276626694156) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 8121147447)) (node (node (lf 14161207443) (lf 138549069316126) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 8486529212276024311894) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 120959030247450) (lf 138553297944780) (lf 138553297944780)) (lf 3547567)) (node (node (lf 2080563215) (lf 11677630510) (lf 2080563215) (lf 2080563215)) (node (lf 140200551866543) (lf 124807857881114) (lf 140200551866543) (lf 140200551866543)) (node (lf 66527500755045) (lf 7674701321951836094524) (lf 66527500755045) (lf 66527500755045)) (lf 3522875)) (node (node (lf 7046766631) (lf 1035940071326974006) (lf 7046766631) (lf 7046766631)) (node (lf 15638012101) (lf 1022425979681292348) (lf 15638012101) (lf 15638012101)) (lf 1958095) (lf 3375485)))) (node (node (node (node (lf 548875) (lf 10604306462) (lf 548875) (lf 548875)) (node (lf 3154468899) (lf 113262180548666) (lf 3154468899) (lf 3154468899)) (node (lf 12249124497688531386436) (lf 1022435876628267088) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 958563)) (node (node (lf 112161729912970) (lf 1117004865827602460) (lf 112161729912970) (lf 112161729912970)) (node (lf 1450033) (lf 138553901154406) (lf 1450033) (lf 1450033)) (node (lf 1531287650685304900) (lf 990896381156114446) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 16712130745)) (node (node (lf 963857191810515078) (lf 8486529181489698734110) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 94905178124558541550665770) (lf 1022407284762116108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 8523571231) (lf 990895282852429856) (lf 8523571231) (lf 8523571231)) (lf 3326231)) (node (node (lf 10805821584) (lf 1144009971320225838) (lf 10805821584) (lf 10805821584)) (node (lf 46734412161093) (lf 1022413883442593828) (lf 46734412161093) (lf 46734412161093)) (lf 811083) (lf 3490133))) (node (node (node (lf 565253) (lf 14630469637) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 13690896460) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707800064226900869260) (lf 990874390789013516) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2023635)) (node (node (lf 7600842271574514024582) (lf 126450683084828) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 3959873587) (lf 9150621000632472748108) (lf 3959873587) (lf 3959873587)) (node (lf 972895731106496662) (lf 7969822184643240591382) (lf 972895731106496662) (lf 972895731106496662)) (lf 2072701)) (node (node (lf 14563942553) (lf 125355869110316) (lf 14563942553) (lf 14563942553)) (node (lf 68723570860085) (lf 1022407284896333838) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 990888686051000356) (lf 1876195) (lf 1876195)) (lf 3506477)) (node (node (lf 88253503491431971867082756) (lf 139650057355316) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 124809335062566) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056363) (lf 3424613))) (node (node (node (lf 1253511) (lf 1026938371845161046) (lf 1253511) (lf 1253511)) (node (lf 8707655931444491223180) (lf 139651802185806) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071971074416656582) (lf 6936768482219049484300) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 7852564565)) (node (node (lf 10805715085) (lf 1035914782559354910) (lf 10805715085) (lf 10805715085)) (node (lf 12685090997) (lf 126450683084884) (lf 12685090997) (lf 12685090997)) (node (lf 136354006220952) (lf 120957285203994) (lf 136354006220952) (lf 136354006220952)) (lf 1148555360443678910)) (node (node (lf 34636831121435) (lf 1144008871808598060) (lf 34636831121435) (lf 34636831121435)) (node (lf 138551150198956) (lf 1022435872735952918) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892455) (lf 990895283926171696) (lf 1892455) (lf 1892455)) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 13825065014) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436416069) (lf 1022424879901212728) (lf 5436416069) (lf 5436416069)) (lf 15906676909) (lf 3506547))) (node (node (node (lf 13624254603) (lf 139646432886812) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155307) (lf 14630518874) (lf 105015240155307) (lf 105015240155307)) (node (lf 14027432137) (lf 5903633721598635327502) (lf 14027432137) (lf 14027432137)) (lf 7986798679)) (node (node (lf 1474706) (lf 7896134291938117009438) (lf 1474706) (lf 1474706)) (node (lf 66524279136297) (lf 1135026961187078234) (lf 66524279136297) (lf 66524279136297)) (node (lf 16913244364) (lf 120960238354458) (lf 16913244364) (lf 16913244364)) (lf 3227913)) (node (node (lf 105014166282383) (lf 125356003328046) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650796044462) (lf 16846127130) (lf 139650796044462) (lf 139650796044462)) (node (lf 13282128667113555558440) (lf 990899682778054716) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3350935)) (node (node (lf 3825606697) (lf 1026933971449659446) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 138003474776124) (lf 1663051) (lf 1663051)) (lf 16040911023) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 1144013269854748677) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 12483035194) (lf 12550774955) (lf 12550774955)) (node (lf 114912724082829) (lf 120960775381080) (lf 114912724082829) (lf 114912724082829)) (lf 974899)) (node (node (lf 43433863667727) (lf 1035941170838618140) (lf 43433863667727) (lf 43433863667727)) (node (lf 1369121227842846736) (lf 139654889193596) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 5973401623) (lf 855766396733440022) (lf 5973401623) (lf 5973401623)) (lf 16712016089)) (node (node (lf 5972893719) (lf 95669054717996) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124557991190806554) (lf 1022420478901846028) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8523472927) (lf 7674728328156437577760) (lf 8523472927) (lf 8523472927)) (lf 3244321)) (node (node (lf 87650737709102135901454371) (lf 1135006070465806388) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 97926681079912863791333380) (lf 1022425978070679588) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1958125) (lf 3277145))) (node (node (node (lf 319495) (lf 15301927012) (lf 319495) (lf 319495)) (node (lf 103915460059301) (lf 126457528238156) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695823) (lf 972854491231764492) (lf 1695823) (lf 1695823)) (lf 1859795)) (node (node (lf 3288473615) (lf 1144052852273938460) (lf 3288473615) (lf 3288473615)) (node (lf 12550824099) (lf 981897974907617358) (lf 12550824099) (lf 12550824099)) (node (lf 1108003719927611542) (lf 990896381692985366) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1711436586065690684)) (node (node (lf 50031738724379) (lf 139649520484396) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661785629) (lf 1022431474152505358) (lf 33538661785629) (lf 33538661785629)) (node (lf 1876069) (lf 7969930278730879074340) (lf 1876069) (lf 1876069)) (lf 3211569)) (node (node (lf 99517413531813) (lf 9371909858729212428340) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 1022420481317765168) (lf 127008023044291) (lf 127008023044291)) (lf 8389501029) (lf 3424615))) (node (node (node (lf 1384593) (lf 10603446300) (lf 1384593) (lf 1384593)) (node (lf 1433647) (lf 15301640276) (lf 1433647) (lf 1433647)) (node (lf 1071971074416623758) (lf 7010609501709550452748) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 16712114357)) (node (node (lf 14027071633) (lf 113260301500446) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 1117018059967332436) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12765696388194831515674) (lf 120958090608666) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2072825)) (node (node (lf 2214846487) (lf 927837185984872494) (lf 2214846487) (lf 2214846487)) (node (lf 34638576148511) (lf 124805307432986) (lf 34638576148511) (lf 34638576148511)) (node (lf 108203214782563297027211302) (lf 990906279042613296) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3227961)) (node (node (lf 8486285992611741450374) (lf 786486) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7047094345) (lf 1022435875017654328) (lf 7047094345) (lf 7047094345)) (lf 1957999) (lf 3408249))) (node (node (node (lf 1155085) (lf 13825064988) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 138553095848026) (lf 105015240155279) (lf 105015240155279)) (node (lf 5839167571) (lf 7969714093854136991758) (lf 5839167571) (lf 5839167571)) (lf 16712130791)) (node (node (lf 84022336846697872777953286) (lf 9298086841542593069086) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11511308765289750265880) (lf 9372063002007264231514) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 6510305311) (lf 7010510433512864399392) (lf 6510305311) (lf 6510305311)) (lf 3195149)) (node (node (lf 104464343359638) (lf 139649654702126) (lf 104464343359638) (lf 104464343359638)) (node (lf 4765294659) (lf 1022413883174158368) (lf 4765294659) (lf 4765294659)) (node (lf 136904835916005) (lf 990910677894496316) (lf 136904835916005) (lf 136904835916005)) (lf 3162439)) (node (node (lf 11879653543) (lf 1026938369496236086) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1022435875420307518) (lf 6107553867) (lf 6107553867)) (lf 1958121) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 12482723847) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 138550948364346) (lf 11745452171) (lf 11745452171)) (node (lf 114912724033677) (lf 127558584336488) (lf 114912724033677) (lf 114912724033677)) (lf 111830139851395718072385586)) (node (node (lf 113810124972175) (lf 139646433132572) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 112156629172300) (lf 11879702673) (lf 11879702673)) (node (lf 103367511405016791359471638) (lf 6936696430122569564182) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1024123)) (node (node (lf 1253527) (lf 981879282806997036) (lf 1253527) (lf 1253527)) (node (lf 9224227824150620029098) (lf 1022431474018287628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510223393) (lf 990900780410650656) (lf 6510223393) (lf 6510223393)) (lf 3195173)) (node (node (lf 11476983971) (lf 12080283700) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878649893058) (lf 1044959919126413348) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1941675) (lf 3440987))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 13825114190) (lf 97318390243469) (lf 97318390243469)) (node (lf 43435743043599) (lf 6789122472035066576908) (lf 43435743043599) (lf 43435743043599)) (lf 2007157)) (node (node (lf 5435957261) (lf 783713200205316126) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 1135020364117311566) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769431) (lf 792721498568917018) (lf 66526963769431) (lf 66526963769431)) (lf 16980484317)) (node (node (lf 85232590831888008332066826) (lf 94564443127852) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11658900734476825231388) (lf 1022405086409916438) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 107598678058756990325784612) (lf 6936804525309719674918) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3375413)) (node (node (lf 1026915284316102818) (lf 1144013269855109172) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 8486466154191170060422) (lf 1022431476434206768) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 8389500973) (lf 3359083))) (node (node (node (lf 1646761) (lf 11677319196) (lf 1646761) (lf 1646761)) (node (lf 34637904994319) (lf 17046683732) (lf 34637904994319) (lf 34637904994319)) (node (lf 12396644407632502292552) (lf 990896381021896716) (lf 12396644407632502292552) (lf 12396644407632502292552)) (lf 1135043461982748852)) (node (node (lf 1237139) (lf 10603986974) (lf 1237139) (lf 1237139)) (node (lf 31339772698647) (lf 9371927891819419615318) (lf 31339772698647) (lf 31339772698647)) (node (lf 137453719216330) (lf 936852081955274778) (lf 137453719216330) (lf 137453719216330)) (lf 3293443)) (node (node (lf 34636696870935) (lf 7600896323561772761134) (lf 34636696870935) (lf 34636696870935)) (node (lf 34638307647519) (lf 124806918242330) (lf 34638307647519) (lf 34638307647519)) (node (lf 9076870068535266394278) (lf 990895284463042616) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3391803)) (node (node (lf 1384489) (lf 16912449590) (lf 1384489) (lf 1384489)) (node (lf 14564270279) (lf 138003474743352) (lf 14564270279) (lf 14564270279)) (lf 8523735119) (lf 3506553))) (node (node (node (lf 81000833945388945089052676) (lf 786460) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 16643981408) (lf 105015105904783) (lf 105015105904783)) (node (lf 14430134467) (lf 7305658328797149446158) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 84023517546408279781031942) (lf 1116979577060229150) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101716906541208) (lf 1144039658134208608) (lf 101716906541208) (lf 101716906541208)) (node (lf 8523620431) (lf 7969786161343779700768) (lf 8523620431) (lf 8523620431)) (lf 3162383)) (node (node (lf 53328528793629) (lf 927837187193028654) (lf 53328528793629) (lf 53328528793629)) (node (lf 13624713411) (lf 1022424878290599968) (lf 13624713411) (lf 13624713411)) (node (lf 16712016073) (lf 990900782826569796) (lf 16712016073) (lf 16712016073)) (lf 3490125)) (node (node (lf 12416524453) (lf 1035947767908483126) (lf 12416524453) (lf 12416524453)) (node (lf 13758980235) (lf 1022431477776384068) (lf 13758980235) (lf 13758980235)) (lf 1941713) (lf 3506559))))) (node (node (node (node (node (lf 90119) (lf 113258757996572) (lf 90119) (lf 90119)) (node (lf 1400875) (lf 139646433230902) (lf 1400875) (lf 1400875)) (node (lf 14698504331) (lf 1022435875957178438) (lf 14698504331) (lf 14698504331)) (lf 1712305)) (node (node (lf 94567664820362) (lf 17046683676) (lf 94567664820362) (lf 94567664820362)) (node (lf 8781442908838841073806) (lf 138553766936676) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369477) (lf 990895281644470286) (lf 48933972369477) (lf 48933972369477)) (lf 13872496543863466033208)) (node (node (lf 7895918115861830975622) (lf 981871586628550686) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1531963) (lf 1022399588180606988) (lf 1531963) (lf 1531963)) (node (lf 6107619359) (lf 7010609512704666730528) (lf 6107619359) (lf 6107619359)) (lf 3227927)) (node (node (lf 88521290481808) (lf 8486484154289517969454) (lf 88521290481808) (lf 88521290481808)) (node (lf 1613893) (lf 138003474546720) (lf 1613893) (lf 1613893)) (lf 892971) (lf 3391829))) (node (node (node (lf 873787397950750854) (lf 13825531982) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 33538393350181) (lf 1116994970223116346) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306960629901) (lf 5903633720499123699724) (lf 130306960629901) (lf 130306960629901)) (lf 2007219)) (node (node (lf 7600770206283894702214) (lf 119853210615836) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3691421747) (lf 1135019264605683788) (lf 3691421747) (lf 3691421747)) (node (lf 135804250415255) (lf 990883187553255446) (lf 135804250415255) (lf 135804250415255)) (lf 2089211)) (node (node (lf 1515673) (lf 117659287601196) (lf 1515673) (lf 1515673)) (node (lf 1548349) (lf 1022399588314824718) (lf 1548349) (lf 1548349)) (node (lf 843875) (lf 8560262115688654241824) (lf 843875) (lf 843875)) (lf 3309863)) (node (node (lf 55528894275619) (lf 126455917625396) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687948871) (lf 1022425978204897318) (lf 56630687948871) (lf 56630687948871)) (lf 1859787) (lf 3490145))) (node (node (node (lf 598033) (lf 6443139079) (lf 598033) (lf 598033)) (node (lf 130303739076749) (lf 126457662455886) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967695) (lf 990882087370522636) (lf 131405666967695) (lf 131405666967695)) (lf 8389566565)) (node (node (lf 10805715087) (lf 10603642910) (lf 10805715087) (lf 10805715087)) (node (lf 12685058227) (lf 9372062995410194464846) (lf 12685058227) (lf 12685058227)) (node (lf 136903762043033) (lf 972865486348091418) (lf 136903762043033) (lf 136903762043033)) (lf 14093884496544902529086)) (node (node (lf 1302559) (lf 9371927868729675431980) (lf 1302559) (lf 1302559)) (node (lf 103916332548268) (lf 1022424877619511318) (lf 103916332548268) (lf 103916332548268)) (node (lf 8707908163813707907236) (lf 7969930279830390702118) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522869)) (node (node (lf 56628003266595) (lf 1026922976333217846) (lf 56628003266595) (lf 56628003266595)) (node (lf 5436416071) (lf 1022420481854636088) (lf 5436416071) (lf 5436416071)) (lf 1941677) (lf 3359091))) (node (node (node (lf 1812062219) (lf 126450682740764) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 136353804124246) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448525) (lf 990910674673270796) (lf 14027448525) (lf 14027448525)) (lf 8523800679)) (node (node (lf 12147957907) (lf 139648580960286) (lf 12147957907) (lf 12147957907)) (node (lf 31339772813353) (lf 9150611998930776129622) (lf 31339772813353) (lf 31339772813353)) (node (lf 14832845004) (lf 120959432949786) (lf 14832845004) (lf 14832845004)) (lf 3383707)) (node (node (lf 4228112407) (lf 117659421818926) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866527) (lf 124808529051674) (lf 140200551866527) (lf 140200551866527)) (node (lf 57731273498697) (lf 7969849227131725791292) (lf 57731273498697) (lf 57731273498697)) (lf 3195197)) (node (node (lf 3288670245) (lf 1117004865827602486) (lf 3288670245) (lf 3288670245)) (node (lf 14564335817) (lf 1022431477239513148) (lf 14564335817) (lf 14564335817)) (lf 1958063) (lf 3391869)))) (node (node (node (node (lf 286739) (lf 11543085061) (lf 286739) (lf 286739)) (node (lf 3959808043) (lf 12482936890) (lf 3959808043) (lf 3959808043)) (node (lf 12249124497688531386380) (lf 124809335406672) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 958547)) (node (node (lf 112161729937549) (lf 981897974504865820) (lf 112161729937549) (lf 112161729937549)) (node (lf 26941189365801) (lf 139653412798566) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531287650886656068) (lf 720658405899059222) (lf 1531287650886656068) (lf 1531287650886656068)) (lf 16712114409)) (node (node (lf 1253401) (lf 9371972897029367824414) (lf 1253401) (lf 1253401)) (node (lf 94905178124558541550665754) (lf 1022408384273760268) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8523538511) (lf 7674701306558673305632) (lf 8523538511) (lf 8523538511)) (lf 3244315)) (node (node (lf 88521290481808) (lf 837768490630168628) (lf 88521290481808) (lf 88521290481808)) (node (lf 55531042054213) (lf 1022418281489170468) (lf 55531042054213) (lf 55531042054213)) (lf 811051) (lf 3424599))) (node (node (node (lf 1105927) (lf 786437) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651596) (lf 117661435084876) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132620) (lf 792710503452590092) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023603)) (node (node (lf 1187857) (lf 136347495694364) (lf 1187857) (lf 1187857)) (node (lf 12550840499) (lf 8043744299713359953998) (lf 12550840499) (lf 12550840499)) (node (lf 1108004270019068054) (lf 990893083158052886) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1711436586065756268)) (node (node (lf 14564139161) (lf 126455380754476) (lf 14564139161) (lf 14564139161)) (node (lf 33539064438813) (lf 1022408384407977998) (lf 33539064438813) (lf 33539064438813)) (node (lf 1892579) (lf 990893084097576996) (lf 1892579) (lf 1892579)) (lf 3457327)) (node (node (lf 88255274378863047984037892) (lf 98962489638964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118211393167559) (lf 138003474595878) (lf 118211393167559) (lf 118211393167559)) (lf 1663147) (lf 3457381))) (node (node (node (lf 1384583) (lf 1035945571099918422) (lf 1384583) (lf 1384583)) (node (lf 8707709976289488486540) (lf 14362001492) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 936862535504150670) (lf 990888684440387596) (lf 936862535504150670) (lf 936862535504150670)) (lf 7852433461)) (node (node (lf 11879456909) (lf 102265185058846) (lf 11879456909) (lf 11879456909)) (node (lf 12416622757) (lf 136347495694420) (lf 12416622757) (lf 12416622757)) (node (lf 1117012018962432152) (lf 855775192826560538) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17114833145)) (node (node (lf 2214846491) (lf 98967723868206) (lf 2214846491) (lf 2214846491)) (node (lf 138551150149804) (lf 124809334931478) (lf 138551150149804) (lf 138551150149804)) (node (lf 57731273252903) (lf 990896383437815856) (lf 57731273252903) (lf 57731273252903)) (lf 3522871)) (node (node (lf 88859811120682653817520134) (lf 688182) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 1022425979412856888) (lf 5973286981) (lf 5973286981)) (lf 16980484301) (lf 3539315))) (node (node (node (lf 11476787339) (lf 12482723868) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 125358956118106) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027432081) (lf 720654007852548110) (lf 14027432081) (lf 14027432081)) (lf 7986798647)) (node (node (lf 1474712) (lf 8043708244528061857822) (lf 1474712) (lf 1474712)) (node (lf 66524279136281) (lf 1144034160576036954) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510305367) (lf 120960775290906) (lf 6510305367) (lf 6510305367)) (lf 3260681)) (node (node (lf 105014031999119) (lf 126455514972206) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796044446) (lf 127558583386138) (lf 139650796044446) (lf 139650796044446)) (node (lf 13282196222757367775272) (lf 8560172059089269456956) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 3547567)) (node (node (lf 7046832169) (lf 1144027563506122806) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1044959920737026108) (lf 5302231115) (lf 5302231115)) (lf 17114718415) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 1105974) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 125356808634426) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 124809335472216) (lf 112713566560397) (lf 112713566560397)) (lf 811091)) (node (node (lf 81604190059559036492267526) (lf 1117005965339246620) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1369121227708629008) (lf 8043708269816829296716) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 48934106488855) (lf 120956345597974) (lf 48934106488855) (lf 48934106488855)) (lf 16712016057)) (node (node (lf 3825475609) (lf 98967589650476) (lf 3825475609) (lf 3825475609)) (node (lf 105016045559987) (lf 1022421578413490188) (lf 105016045559987) (lf 105016045559987)) (node (lf 12913288357932064948254) (lf 7969876233336327274528) (lf 12913288357932064948254) (lf 12913288357932064948254)) (lf 3277089)) (node (node (lf 11208532131) (lf 102266661453876) (lf 11208532131) (lf 11208532131)) (node (lf 125907840311491) (lf 1022431475628900388) (lf 125907840311491) (lf 125907840311491)) (lf 1941731) (lf 3342681))) (node (node (node (lf 581639) (lf 15435874309) (lf 581639) (lf 581639)) (node (lf 95119232770189) (lf 136353133035596) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465223) (lf 120955674509324) (lf 5436465223) (lf 5436465223)) (lf 1859763)) (node (node (lf 5435957263) (lf 6420241643651337650206) (lf 5435957263) (lf 5435957263)) (node (lf 12550824083) (lf 9150566958536455831630) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 990899680227917846) (lf 1777753) (lf 1777753)) (lf 14020088513050675347516)) (node (node (lf 50031738740763) (lf 8043699245025388494892) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570810925) (lf 138003474399246) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731139018789) (lf 990906278237306916) (lf 57731139018789) (lf 57731139018789)) (lf 3244337)) (node (node (lf 125906229469349) (lf 981883681256456244) (lf 125906229469349) (lf 125906229469349)) (node (lf 127008023109831) (lf 1022421580829409328) (lf 127008023109831) (lf 127008023109831)) (lf 7315693645) (lf 3457383))) (node (node (node (lf 1646737) (lf 94561624227868) (lf 1646737) (lf 1646737)) (node (lf 34637904994343) (lf 15435874388) (lf 34637904994343) (lf 34637904994343)) (node (lf 1071970524325265550) (lf 7674692288364302270476) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 16980549861)) (node (node (lf 14027202705) (lf 10603888670) (lf 14027202705) (lf 14027202705)) (node (lf 34638441930803) (lf 1117019159478976596) (lf 34638441930803) (lf 34638441930803)) (node (lf 121510733439179) (lf 846777889042399258) (lf 121510733439179) (lf 121510733439179)) (lf 17047716088)) (node (node (lf 2214846479) (lf 981880382318624814) (lf 2214846479) (lf 2214846479)) (node (lf 69823216705591) (lf 124805575901210) (lf 69823216705591) (lf 69823216705591)) (node (lf 128108608413863) (lf 7010609525898806263864) (lf 128108608413863) (lf 128108608413863)) (lf 3277113)) (node (node (lf 1035920284480454790) (lf 15301640246) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7047159881) (lf 120958627897400) (lf 7047159881) (lf 7047159881)) (lf 8523735143) (lf 3424633))) (node (node (node (lf 24740957921293) (lf 688156) (lf 24740957921293) (lf 24740957921293)) (node (lf 131404458762415) (lf 139652607492186) (lf 131404458762415) (lf 131404458762415)) (node (lf 6107603027) (lf 990879888481452046) (lf 6107603027) (lf 6107603027)) (lf 16712130775)) (node (node (lf 84023517438318590189256710) (lf 9371873817837565493278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11511308765289616048152) (lf 9372081016405773746266) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 6510272591) (lf 990883188224344096) (lf 6510272591) (lf 6510272591)) (lf 3244301)) (node (node (lf 104464343359630) (lf 9150503890549486485550) (lf 104464343359630) (lf 104464343359630)) (node (lf 5570601027) (lf 1022418281220735008) (lf 5570601027) (lf 5570601027)) (node (lf 16712016103) (lf 7674737351848366751806) (lf 16712016103) (lf 16712016103)) (lf 3260743)) (node (node (lf 12416524455) (lf 1117010363385823286) (lf 12416524455) (lf 12416524455)) (node (lf 13893214411) (lf 138003474792510) (lf 13893214411) (lf 13893214411)) (lf 1958097) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 12483354682) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 139650460008506) (lf 12550758563) (lf 12550758563)) (node (lf 121510062301325) (lf 138004280344680) (lf 121510062301325) (lf 121510062301325)) (lf 2023669)) (node (node (lf 96217938911371) (lf 981902372551442460) (lf 96217938911371) (lf 96217938911371)) (node (lf 11879686313) (lf 963882476886474828) (lf 11879686313) (lf 11879686313)) (node (lf 119311441748167) (lf 7010483406417541988374) (lf 119311441748167) (lf 119311441748167)) (lf 1040507)) (node (node (lf 10805780631) (lf 102266124582956) (lf 10805780631) (lf 10805780631)) (node (lf 1126004373065261234) (lf 1022435872064864268) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 53332287299617) (lf 7969930276531855818784) (lf 53332287299617) (lf 53332287299617)) (lf 3162407)) (node (node (lf 12013854883) (lf 117659824472116) (lf 12013854883) (lf 12013854883)) (node (lf 125357748953282) (lf 1022418281623388198) (lf 125357748953282) (lf 125357748953282)) (lf 1958115) (lf 3473755))) (node (node (node (lf 1630343) (lf 17046683653) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 117661569302606) (lf 103915728511117) (lf 103915728511117)) (node (lf 5302181903) (lf 7674566187574735667212) (lf 5302181903) (lf 5302181903)) (lf 8389599349)) (node (node (lf 3288604689) (lf 95668115193886) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 1144027563506270286) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769429) (lf 828750296124751898) (lf 66526963769429) (lf 66526963769429)) (lf 16980353213)) (node (node (lf 18143888236557) (lf 8043744281021662281772) (lf 18143888236557) (lf 18143888236557)) (node (lf 103916399665325) (lf 1022408384944848918) (lf 103916399665325) (lf 103916399665325)) (node (lf 107598678076771388835266596) (lf 7010609516003201613862) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3391797)) (node (node (lf 1026919682362613922) (lf 8486529193584326639668) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 8486466157489772093574) (lf 1022435874480783408) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 7315497005) (lf 3457387))) (node (node (node (lf 900812294652559494) (lf 98959670804508) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 34637770711055) (lf 119861129461846) (lf 34637770711055) (lf 34637770711055)) (node (lf 101553310987325458780586000) (lf 990899679556829196) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 8523817079)) (node (node (lf 1466515) (lf 125354929586206) (lf 1466515) (lf 1466515)) (node (lf 34638307581975) (lf 1026938369496318038) (lf 34638307581975) (lf 34638307581975)) (node (lf 1126020867820241098) (lf 972880879511109658) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3326211)) (node (node (lf 2080595991) (lf 7896044228741662457902) (lf 2080595991) (lf 2080595991)) (node (lf 69823216672815) (lf 124807186710554) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076843046387410583718) (lf 990896383974686776) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3440955)) (node (node (lf 2751782949) (lf 17046683702) (lf 2751782949) (lf 2751782949)) (node (lf 15638012103) (lf 1044959920468590648) (lf 15638012103) (lf 15638012103)) (lf 8523735087) (lf 3539321))) (node (node (node (lf 81000834017446539126980612) (lf 15301640220) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105872015) (lf 16912449632) (lf 105015105872015) (lf 105015105872015)) (node (lf 14430134419) (lf 990883187016384526) (lf 14430134419) (lf 14430134419)) (lf 2039929)) (node (node (lf 118207768879251) (lf 8043744273325080887326) (lf 118207768879251) (lf 118207768879251)) (node (lf 136351858458792) (lf 1117019159478976608) (lf 136351858458792) (lf 136351858458792)) (node (lf 6510207007) (lf 990888685782564896) (lf 6510207007) (lf 6510207007)) (lf 3244303)) (node (node (lf 10625473221738958618640) (lf 8486430111093989425198) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14161584323) (lf 1022425977802244128) (lf 14161584323) (lf 14161584323)) (node (lf 16712016041) (lf 7969930296323065118788) (lf 16712016041) (lf 16712016041)) (lf 3178833)) (node (node (lf 15637749925) (lf 1117012562409111606) (lf 15637749925) (lf 15637749925)) (node (lf 13893198019) (lf 1022435875822960708) (lf 13893198019) (lf 13893198019)) (lf 1941681) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p22749 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x74e01e81d283ab00f40ea41d7807a075a0edc03d03b50ef601f83bc878300fc1e043bb807e0eea1dcc03f07710efe01f83be8d9b1a9c36641d9807a076226ec6a909b9136e35484da864b1aac19244e18d52138226fc6a909bd36862718da0834714cc0d140a9807202a2056c039015915862978560820f00ec083410980760422086c03b0219042e01d810a815700e405540a580720292053c039014d041601d81048a8b14b42a245498a5a15222afc52f0abd1576297855c8ab714bc2ad431d8d560c7218fc6ab063d0c86355832086471aac1914d9b8d3a366a2a3c52d0a8d152e296854a8d871a943614e8380723a0a512c69d144939ee34e8e7a8a8717042a14e198d5238626fbc03d1bed3a2e052806f1d1301c42d84e87877a14c41c1863a9d0b16a4110821f0c7611fe23e847f004d01ce2d485a700e637ba741c0cb088639fa740c44107030e041dd4e7f80e2029a512c6a10d4628926efcddf04d139f61fd84e09cf71a8434f8af68d8f19dc2f2852f0aee1b1a73cc03f095939de29985a9037e093273acd190a6e33ca739c12d032139c62f28e6f87ee114a736ccc91946056c63b46b78d3a1ada2a9c5270bb619bc2a94de18b6a191c10783591bc1154e0e485529bc3177c3adc69d1bc11b9e373875a9cd7191c2da86b18d3a1ac2734c52f1cd11cae3e2872a8d671a743594d95841e3652734c5770cea3972733c1c5051a098a6f0c6b10c2b378430a4e659ad614dc6b046b78d6e1d6a731c49f0c753986351820f06a60c3272fc1ab172139360ef8bb08103012472680809cbb17842ae45438a5a194c2bc85428f5f1f143d74e5b8d4e1aac13a83709cb3233c1b089c48aa3175c2a84e578d4e1aac13a836c8ddb1f4437680489c5b38b40244e33809238cc0d64e558f5a1f643f5427184e207523c8c7910e071f843814e39825638e23e4c7e90f921872729ce53123e0cb448b4e5386620cdc4cb4e5180921bb43e887370529393e0c08e3d9c7a1c1a726ce3b0dd5061638a81848e031cec3d287009c97392c27784f109e62aca725ce4b157e140c5714e4b8a0a14245584e49956a143c56c4e4795ba13dc55c4aaf89f213f45574e459502390e5368e418a0a29826dbc6a71b6d3746091810495db2bb42828ae08deb374437a474d8fb21d323e5c7d90f96187239fc7e90e7d1e4e3e887929c7f1c4437ec7e10df938f63e887149c771f8c37a4e3981a6017a71bc6a909d138d63c2848a9c671c7437546ef80921bbc3ca4e318232147c717c04908ca38b637687d10f0138ae065805e9c5304bc02f4e27950e16f44964e258532388e2f382889c4311ec1c183b889b31aa42f784010d9a18b426c4e1f856e0ad46f8478f8fb21e3a70ec0d700bd36d635181351b691d963b787648f6f1f143db4de58d460d5c6f247f38d460ab41aa830c8d8f0edc2ad46158fe61d6c34f86c70c2a0c3270dcdab0fc90e9e29383a69c33169c31a84de9c2f16fc03c840e9b13119c2284d878d56361c1918d891c2b0ad415b8df29c271c5c708c6ef0091361e35585af043e08846c347558fa21d52707c3eb00bd1d663d287589c1b155c2c046e78dce1ca23dfc7bf0b251f9e2e384011c051b8637087e69c17086c2d84e0987ee1e9e05184528f331fd43cc46e38bca3702266c6e30f4d1326264805b0999381e35583670d9912ce3558300895b12cc31684ac9c0b177c34f866b06be1b1a701c5e50b61380620183ff004d37fe34f86af0e6237f634f86670bae1b1a2aac5270aa937ee1fb8dec8d7316ec32486b89bf307e40f985449bef14bc29981d48f7b1b9c3de85929beb164c3f287f50f791e6e3f4879a9be7101c20280269be30ff41fc80268f6b1ed43fc4def8a6214cc013477b8f8a1dea6f6c5d31b8137ae34f86c69bd3028c10d836305111cc66f087f28dcb1b9439847b58fb21ed26f3c20f04c50e9e1d385549bcb0ab41864de38f3237863fa87e48e5f1f143974ddf8e5e1f143fd4ddd83a617b40eb4ddb807a074c2f6800c8ddf1f0c3774dd986f60eea6ebc0d30321375601e81f504e2074a6e9c23f010d37463f187129b9f11ec26d4dcd81c2037c31d4dcb855e0c72693c65501dd348e6918d2707aa347a691c3d707a6348a68dc3c907a6346a6e4c12700bd156629785590b61371e01f838107ee0ee26e2c1f503e6092a6e1c19d0445370635582150b6136fe1b585f106dd36f60f682f09b7708442e98db987f616c239ac735052536de355836e8e6b1cd438ec7e30e3900360f9800c831f04ac0c7400d807a065c0eb400784e200f40fa81d88003003400380010eeb01241d486e90fc21dd235bc6e70fca1ada6dac3130c3613526d9cdb30d6e1f94373875b0f8e0c342c7861c9b6716142c3861d061a1f2c3ec875e9b6303740764d9d8d5236726d7c053099536b62f984569b571fd43ad440f88b60fbc207418d831a13826cbc5bf1b2d36a60ba827502e5369e29685429b4b0694146822c9b471aa41fd84de9b431a942e783fb0d86189426f4d9f8d5211ec6cec40109b1363e3548d8e9b37192c2de83370d6136663fb875d8fd21d726cbc07904613656154830c9b271bf43f0877e9b2312fc3434d8f88020c0623d84e085ff0c0402c82fe9b1b18fc2dd86b09b171fd43f94d8989be18e41914d8789be06362408483004d062e0c580530319) (ReplayFast.packedGroup 6 0x3d166f58d999b320c3279fc40109c13cb60fd81be8023384402487090ef203e400883a89cdf26ac499832914392be61b680a306dd0b162f284670b8a0b1430486971e892b5657c84b915a935c66b8851d1a1538e62c18dea9bab0ab43e242c58bca119c1fb8453089a0b142e28603040203247988e391cde16c41098f3f1baa1b242ae8f2c9cdf17942338e6e9c73179423383f708a60b141008f311bda09d4369836c88c7036c07a445d80ce026218dc45d008e118a162c3f708ce1794297852d058a1a5c102858107be1132162c62b0c6214bc299862308ce17141fb85e50c1238e47388039019209d4050816f089a199c162831a9e6717942294e3987ee38e479984529e970f4c6094f338c5618c429783f7019209d479980a50f9e01a42164bab980e2eac2a78c1a9cdf395c7374f498dd61e8c2b84f4780b601741814f4180aa3d02162c5c508ce179436986c905fe0b147968608858b1f3c01f820507be160432d8e87058a152a7a2c2051e851ed674e86b28ccf11fc25745518cce37f43da85509e87049c1814f4180a60c0a796c20107ee1a9c364845304ea3cc479987cf085a08cc03485b1014a3cb479ac05b06051f3e1ec87ce9e67080401f83f707620ebc02f8121095e189431c86351e663cd41cf842c9e7f16c4136836d1b820a8a79ec19303593cee11e81bc9e730cbc4304f379e6e0ca419588589e6f247c19a886e9e6b16c422982331e613cce01f852d0a8a16c431d819908a601bc23f4f3184ea03241514f2f8c8e37fa795c33910b10c6e01f83f706da0dcc3558f2b1e5a16c418d83191dee3a1a796c5310c6a0ef4229816f095d3cae100805700b60a8c17e8f29842a0cfc7754ec186463b0418f4f278b7a1ad2790c0ed042a3c82792c12901dd3c8e31383229e430adc1914f1f897211d42454f1d819a023a78dc5eb0b613c66062808e9e2f18fc3594f15867619247464f1384360c92788c5bb0d693c3e02980e89e1b17ac33e83b70ab53c2e15387ca9e130cb43dd4f078c921aca782c211049d3c0e10882889e0308442d84eff8be20d943664efd872214fa77dc2af1d0a372a77cce010b611cde39b875505ed3a4632d8e909def3a141914ef58cfa18ea758c5eb1d613bce32d8da69de301a40134eef8b7a1aba752c64b1d493bb608e81049dd70abc1914ee983721512773c1c904c53b96293866f0f953b8e157831e9dc30ce432586b28fe7082c19887f29dbf1bc43f24e139c2605fa76ec05d1db701642694ed98c7e36d276bc5af049d0c3e156830e9dab048c0854ed3819a10b2768c1f703b13b3e09583029d9b04c41874ecb8cf61b32764c1b90b9a152a763c47509113b1610a831c9d870abc31d4ec184360dca75fc789091538b671684609d7b16d432386ae9d7701bc0564eb9842a372a75bc06b010d3ac61db844c9bf30dfc1cd455f8ab6157c2ca85ed1bf23ac40e94eb58ac612dc34147318e621ac2759c78d0fdd3ac60cb85449d5f0dec1dc4ead8d62386c1874eab8b6e12e43268475072212242068ea98ef61e2a753c1f903a53a9619c86b09d4719246da4ea18eee1f4a1ccc5cb0732369a74fc2e505a93a7637087d49d37080417e4e9985120a2c10c81d69d2f049c0754e9584360c72749c5650fb316dc3ec4e9183720b52747cde30d613a362de86b09d170e4425c84750c9a122273ec0f91cef1c0c36f4e3987ee11326dac5bb0d5d36ce70d83109b2b032c05547f581aa06223f4c643097e1a0a3f1c6eb0e760a5a3f0c47b09bd1f661c885388faf12f434147d1819202aa227c5a3089d1f3e1bd83bc8f9b12ec34147c78d5639f2040c02901011f1634e8db28f8700e474547c18a5a39da3dfc3f11b690636354818c8f771a8c6ca45518a4e1542138c03d04e11ece1008e388f57048417e43118d460c4229cc5250a7106be01581ae836300ac0d841ad805606b21cac02d07290e4e016839280ff00a403f407b805201ea03ec02900f903e601980f881ef00cc07b40fd806603f207dc03301f503d601980f4812f00c404b40998062026204dc0310135073601a81cc839f00d40e741cb806a072a1d5c03707550eb601b83ac875300dc1d447878fd21e1a3d4c7e90f551bc63fa86f08eef1fd43d947498fea1d2236dc7c30db51c963e187248df31f0c37c47398f861ce23b8c7c30eed1dbe3e887708e471f4439147078fa21c1a0cac76f03291d3e3b7874e8e8f1dbc3a3478d8f521e323bec7a90ef91eb63e287be8f4b1f643eb47418fb21d023c4c7d90f111e5e3ec87ac8edb1db43cb47838eda1e0a3bcc76d0ef11e8e3d287ba8e771e9439d47278f4a1c9a36cc7e30db11d9e3f187668e3f1f843d147198fc21c7a30ec7cf0c391bce3e6861c8de31f1c30e45938f82164a0cac7190329012637980488dd71bc402446e98dd6012236fc6e90091004e36f80128db71b6c00946dd8dba004a36cc6d900250c36351830c862b1a8c18a430f8d460c3a189c6a306251abe34e86ae8d6b1a7435a4d8d8d3a363226ac6a109a914ee292853a8a7b149429e453f8a4a14fa1c0c03f07013a0601f8e809cff00e473f4dd18076374272ec52f1cb939c62338e709c4300fc7104e25842238926edc1f31bb5377601e8ddc9ba7033c6e94df98a5a37e26ecc03f1bb137a62f98de886031aa41804dcf8d52373a6e5c6ab1b95)) (q (ReplayFast.packedGroup 6 0xc2c6fe876f0ff61fe429d87af0f4a1f2c2db853d0d06121c1bb839296cb2d9401b8be59e5a07b45da814116b52d965f2814116c93cb608b8f5d02822ed47968be29ebb045c5ad8b631e5b00b47eb44b18a5a14cc796427184e212c457fc12909a52ba600d80e895af016c7ae44b184e213241ee8fe71fb90bce1f1839e84e33ff42e88623034e1b0c31586350a5a14bc299853105e6401c1cf805700b601741f283d91fc609c40c88b7717062e245b98b7f0d02153c7f38ad715fe12c425c8ae89fc714c429682f3073e016c02b8ffd1fc606445bb4fe38ba2069c31186c305e614b429883a1073e138c02b805b07ca18dc2d4831d03222e0c5c48fe316a9402e29685311ff5401e2d4852d0a623fec1274fe7823a03740744fe38d023f3c53981351435348e06988ac955b401c0df497786d21b32179cfe71ffa17440d38603053e181c1508299115a14cc29781d50b4e14b45bb8b8316fa2e245c08d2316e6046c01681f10d0200d47f18f3b037e2c2c21682bb017a102c7088aad12ee1d5c0e482f29fc72de45bb86370a5a188c5b882d5057a3f8a7f3cffd0ba2188c0d386c30b3e16a4296852f044a093c125900720122ddc5c18b7d16ea046c01683cf03da3f9c3048b810b02030c1ef87e3006e2dfa7f3c52d0c02107c5c486811fce28dc1c88a84a01304940668190a00f01640da80eea00b2f9c28f8be89ffb3ff479ac52f0a5a081479a8580a007107c0444ffd8ba2069c2cf8ffd1fee1822800c1eb03ca2e2a7ffc3d507a22ff2719c1931c653ff62d48ffc9f9f14b42978fcf11053ff63038ff9049522be29685310741222e05c80c116390c3e18788ae9113222c2b288889ff7108c1d04ff9859e0fa27fbc1271feb08041814ff39826147c60d4ff180d202a26e2cdc503ad3fbe7f68b830a322e027f6c51d0a36303237ac0b900ca1bd27f5c12501dd3fa607b879109813f9e296852f14b229542b28a569fc714dc4e04fd990e621dc1c8887e9db71bf404b46f580f61bd40c047c1886e38b20d3c3450ba2069c3e086bf17091f063e088ad824a0642418c83114f522ae1f08fbe9063159453c43e98a5a14cc106430f8a5a14bc45685651155069e1f481a7061e14b42978a7914f615947ec43e9834e0c3c33f852d0a5e1744418858107d20f9435f852d0b4e10a453c8a3314a60e446004831840608140ee8edb061e069c1a282250c0220bc41889a31fc63f9617589d49fc72f545e88bb302320f4c7eb4edb861e19fc297852d07d63b6a7f0c01b01113b6e76d85809fbf14dc5be4fdd8c5618d425a4fdb822203da182c12f0609069e1a28f25034d3f5e05f87e2834f0c3c7eb81a71fb21a0433f83450d7e0bfc5ec4fd98d7e30720d3c601034d3f5e35f8c169fa718ac31a84ae834f0c3c33f83450a5a14bc2e88fd3034e1f04739819100b601642c086bf183a3f5660b868117b13f4e35f8fd19f922e127e7c8810aca21fa7e6c09d08a53f2e297853303ad3f2628e8c0e9f8f2e147e2cc0f0a3e305a187c6bf061d3f0e2c884d49f8314b429981ff037d3efe2968531073d3ef63d186ea9f77106c1f0839c861f0d0c36a86d1061e220a7dcc2dd16790c3e19389db0b4e18d42978a8b1526286c1ab8dfd0fee1d74187813509be29ca7dbc12701dd3ed65c2851b182d3e9e5c78537179939263768fa69563143c47842ab8a2a2ac2106c1fd037d071e3628e4b1c91069e3e08f5e832b08340e381a7055606523e0c05501a603343e04fb380aa06427d8c6570d853ba632d8ee89c1b0f7c70646ef8dde13027d7c7710f293eb62e68da69c1b07e47064fab86f60e7a7d4c40108a53e9e38a81829f4b07dc0eb4fa381ba04740844fa1832e06ea7cfc0cf010d34e612f8d389f3b1584753855a9f37152c0ff8da69f33174c12840d7819e035c2164f978d1a1a4c31d4ed381aa3b4a7cace151f273e441924e158c7238527c8c5af043e08840c64f8f81a639ca7c6c3f708ce3ac20e1c1fd03853e2e2f78e069f131abc74e86829ba30edc7868f85096a15846e881f90042074a3bbc7770fc9385670a84e09f0f11ec2554f85876e19f425541858dda061229cc3870a713e0e3b287ff1bd53e061fd83009eff07ec1514f7d8f521a0a39fc73f0fa93dee6f5858b06193a7e3a082c08f6310443be87b08a771fec3fc87af0f4a14ec34281a51d3d3de60dc85cd04951ea63d487d49eef18b434d4f758c960cb43584ee98b9a3ba277dc6ab1df5199e32486ae81ff008400d80ff0ccd3dce6e68f6a9ee302cc0a5817e9e370ef41dc8dc71e353dbe08480e381ca038c31d4f6d80d2031404380891e9e02942f6c3f70be6260a0e8c21903a217b414244339ece1b7a215c4330b3610aa213c427083216c215ac2b5043e0c8a7b5c12501d1006610280189ed3153c0e64f678e061c6407a81cb028e09540524e0f805202f436f4019803204bc70744558ef21c32227c44f08a93d962f486cc9ec701642684f6181ea003c0e54f5f825606427aec0570321260e2e98f0092f325e427784f712f525e64c184f112f13d6e0668e729eb30f2c3764f578b3616bc1254f558ba219643614415882a10842d8419b833606fa7a9c1f303a53d462a0839e839f0b740c981ce8aeb0dec3e78575073d1c3e0298470827b036c09e80f70e0e1c3a7a7c069018a029a7a6c6130c32) (q (ReplayFast.packedGroup 6 0x1a1617586650d09000e01980029def1aac77b4011879200423b5c1e90ed5001601b80049d0b1aac7424e87807e3a1a7a6c66b1f05117e1e9845e9d8f19247634e4f81b6393a3b3c1110ecd1bd609f86f49ddb037477645898b123d327b4c2ad20993cf62f4904a8843107c2104ae7816e2b9a03fc3d100fd200e08a880280c702dc03141958a4a065279dc1e51ed115d61f285749e730ca479c4f2b866e3caa267c3e3099d048e0919016820f04740834edb83be3cf2399c1fb1e750a5605a82951db61cca223c069088d3eae1ec8faa9fe303147f84f6587c63efa764c6791ec93abe32d8ec89d030f647574ddb87b63a020cbc1971bb537661ec8dd89f070d5c7c18de4a09b082c1ab830ca09719e47ce502f856640ba824c983082e0932823c2991e0941163b287f10d6515ee6d5830c873315ec1cc4fdd9fba156a2c1c5830b0e3d12714c2011c51405e25381088e971f243a582e085a3049c07782d11ea10e7e1cd9017073d3ebe068808e81f3124c28c80f91f5e130207cc493086e0ea2008c037092e000e008800500061c2407c4ef383763bcc0de4e898ca6151229dc0c9015214ec74450438bca18242cd845288bf146421d845ea083171c304503f81d203bc00d8017036a021a81ec5a50b5e115a81dc0d5032140e613e85b0890f052c243503786fa0e6a81ac677096940ce06a8e72a063032c054502f8562009a816c02503793d4e0cb8f52a057032c23850298bca0fdc813c5c50b6110362dd83f108193b0e3558ec2a04b17141fb8e7104f309e4811c0c90f8540861f7840ca03f0f6c1dd428b824a061a141c28b0b4a0a0a7d8c5c91f61108635484211c322f9280dd01b085140763f687af0a7d3e4e31c8f92a037174c043842aa03317042a24be980b2132a1dcc3b917d20ef27d9c0591f65405e2e58544846f08dc2d850158326072a809c4150111404601683cd1c21403e1ee805ea01b1c0c8064ae780ce2b9a726c13f005203040888e4ca01b125407b500381a2400a803c6ff0131094e2488fda849309242ce8252a00b0fac26950018b82369a181c01b010d04be09783029c7b38f40c14fff87ca0e7a7d6c3df077906fe0dd8fad037d3ff621180889fc703340434fdd86f60f641cd4fcf87c6132a7d0c06500f93dc633d8ad49c9f04440a48e4f01ed0bd608981f101ea0bd43acc7590e153d760fb82fc9eb301a40628088820f03740b781069eab00dc7ac4017802e017a693cd2701d13d466e680e89e5b0f1c21b845e9cb3014c02b84d29c9b00cc0a48e129c9303ac693cd271b9936be33b86750779300e102858097d317ac2ae4be580d601b42d84b6587ca3d42578c1f31f412b9e21c809880ff0dd42a783aa80c7018c205807e888f031404344438886111c2d84ad58bde1b32514c63f0d6127061a28f548897112422585b084f309bc13c85b09007125c07b423d83c608f23d5c0350edf1bac3b5c75905e11d9e0f482db05e11ce609480e88e27015c6d741b183be064c0d840058ee2384400283a88df302fc724453d8b8a10c229dc06f04de02a2243c067012d01ee36a807a87271be40a2814116110dde10087aa86b7146c60d433d867a287c4ef835511cd0cf672c835706b6231a187ca1506ae2752185c0b3166909c67f38b3c847b0b6417841ad9ffe300c1e68c12834f40047268b9c801f003c0d6407b8ba2069c2d482250d5a3ff4138837706160c3c03d824b047a0e4c08b84871f9e2f145b781ed017e14ec5a9853d067a1dac3b387390e260a4c7b8817f04aa2ce40a380c500d2029229ec2bb1b6114ee08b852f01b605240bf87110e0603d416e800d176108f60d385310a5a0e7c112853b1fce14f40a08bef17c608f45a2453d96de2d8c59d823d87a200cc5f2407b861e18dc2d481a7064614c429685d10c461b0c185839f06ee09c47fe85a7047a0b5403d853b0a7a3c945f78b5f17222f8c5f485370d0228a409a8af106022b54573407b9ffa0ddc1c9829f00f50c3e185837704e23ff42e88623034e1b0c2d48251049e07ec3b7807b15fe0c3a3b7c53d0df32d7c09f8b14861f2f7c5ea830f0c0e147c5e8430b87860ddc1388ffd0ba2188c0d386c3044a0c2c29d81170df2401c3b7814116de2d6c5b181f1017e00b47f3880316751dbe08b83c300a22fbc5da8be303e202fc016876f1bde03745a2880380661f8a3b7c05b15d11da670886810eae0bda37cc1a704e20c2c02d83771ffa174431186c30c6e14f45af813f162a08f416a80ee8a7b14ec31b852d0a62188c0a2814116122dbc11e8ffb05aa2d5c5b18f25057a14dc5b48681138114ee5e3814116b90c2e02e83771ffa0c2c1c9807b834e0ddc1388ffd044a1ab47e7852d0a662fbc5b7807b037e2e7415e886080f72fbc31b852d0a66188c15d82d5067a3cec3b58b250df202e4032807a861716a40d383c300ba0ddc2e8852d0a66089412581a5037e1ab4368830b090f3f3c5f7430b8c6e16a419185230a5a14bc3118fcf06162dba1c9cfcf17bd0dde1388ffd0ba2188c0d386c30b5214b429782250d5a158c30086d10c06092c80381a51f8207fc2c083c307d60f7c1bb8bc717aa2f445ae851f028221f21bbc6370b520c8c291852d0a5e188c5b2837706162d6c0f688031eb90dde802887c86170aec19e888310fe21bc44088870ed2198432086a30612) (ReplayFast.packedGroup 6 0x65c2eb85dd14f615845214197a1fe29b423d82d71af6170c50a89d515020d5c3528665106637ac3fd87af0f6e21f4781832706560cbc4d1892b0cb201ec4e084e31466065c4b590871be63bd453d508793aa3a4c53c90870aa53c0e1ab8deb0fee1d742e182ad0d4a3d147a68f6912d6081c49585e71e020a646e783fb0d7e3c0a87fd08b142a35ec6efc9d515020d5c1568665156a29ec2848a431c8215862f0867d076e3c342b08601038a377c227508b9af62a0446e850d14da144c28a8a611b1e290a749c6431d2535ee36882d78cfe1b5c53f89d50c8619fc87f84c914c212ec8808a15220629b428190751d92290c3158a7b0bde21f46bd82d70fd636d478a8a331bf624aa16bc7a521160b5c8355103a20228544198f94a203275415690ff14c211d453f869d0c863b2453d8ee50fd643bc43e50ff8cf641d277dc65906823bea82dc46720b5430623a90c0a1571e943c48643091e42ac34150bf8de21e143e990be956317942338ab11f5610a285dc5cf21753d161ac85df041e3d1287ec64308ea12ec71ac6f11c6943ee73884ec9af713a46bd50f99b3e42e427650f78b4a093a87ac5c7049938e671c86ae9d6b3c3475a8f84a1e7171c12750f18a0a24026efc091014625ac1ac85df041e377c6f54db39b661aca877c3330d651eee19687baa1db29fc46e8a791d7a1f943cc850b20da290c85c8a32832f0a640cb50eb9dd20e6c0dc8603003e022412450e98cae1512873c67b0c7541d62f186cc896741d425950e589da367a871c47b0d5242ce8598300a1c3087410c818c8f2f0e4432187970f121f64340848ea1bf04740854f9d876e19f42f58f9ca1bb0c9431786cca1b7178477e50d98b861b0a7eec5731e193d5e1db8f0d0c02113a77ec5731fba369a3d8c5b70722170c35285e705323c0410883ed1eae093c0d280750f623bf256cc51315b1357e35f8d5ea1af085481450bb89c61b0a822c5e720891a7e2f284670c11162634f8588a12f028c73850898bbe37aa822ce19212e137a558c46721764212155c2ab0a262ac2155c2ab120118763af90448b13162430e87cb0eca41163fc8f7a956b37f484487f68b13163c2c448f191e2411428a850d15694116577850b157d1eee82287ba91e3242c483850911e1382e2f38e0a9eeb179c7ba50d587c6134a23ec4af095a11f41dd50d383ea0a8a4c9c2a9132536ee35385f11b7541ce1b390728f3f119c3cf50d18ae61822867c67b1c0d425e2408483212e16c2842c5c508ce4212704c5e308ce382285cc4672171433623383f7085939de73b80f6a1970da456a4f419e823d7a1dac3b51f39109e213824ea1930d9474a50c78bd2156a780c5d100f63c0236dc6db01ed431633d89778be225da5ebc2a717ad412e23a904aa187071472e4da58b8218246d28544a18312ec85fc591217b42ac24450b987ee17942e2844d1ce23eac85c842ca177111c22850b98106021405250b788ee1fac246c789091942d66f18ebca16737cc858c5a70c751f1615686490f8937ce1588df2a15f40bc31d508b8c921a7423a908a8f8b11d43e24321864a0c84157834e9eef18947bb50ad87224082855c563070e369a854c6750ab51f1633887c4862336ac3cc8477026a0c42853c5af04991c960e587250e1137563328dd4a14b01740ea50a3874a1552850c2a71d3d38fe71f8180a13f00b4246509d8cb63bda845c5272115426e6e680eca133100426e5097843a086401347a788021e9a84ac65b07311b6e36d8708a12717848204f9b80f2316a379c4890f1a1bca3e6c47b0c750e5e01283971f35164632187cc862313542c88310a0d7190c83550898c864222848c13520d91f3633187cca11f1d7c832c4d50b1a1f2a0cbc21120ca3c0c0cb824aa11b3f9c0ba508b8cda1f2a844c5270cc2417a843c5631dd1173615885cca09712ec24550498d461e743d087cb0eca163c18a4e9f8c863a7a1fac47707ea13522e6c21320950f96108837d0ba608442968eaf037241221bec52d0b9a3abc1be839b9d5e3ba41f2839aa10b0fdc21750838b3618226dcc5c51b7142061608bd70e793c2e3328f0aa0ff19f472e422f80f216fc117507d80b2014c151507b87de104283cc20105453ae619f8eb8a0ef3e4470a8322a0eb16bc1915073864a16942d786cd084b18b42704417882e10942d84f1386ca3c4a838c5270cde07243a5506d88ee41b2837ccd91a0a04fc629506d87e213521bec37d0b6133ee1be83a099a7334c67d4dcb86c6372a65eccbd028630ea669cc4d027e334a2a4c5450a920f641bd85cb073541ae33184bb0d0d41a62b181a50a89419e09480ea876b00fc1da802697b7168c2704bd797b62f5c3785065849e3d64141506388ee1352781c24f1eb23c0a830c3850909417e35084770f91417602c80e89f37152c7cd81baa0b717142f283f71ce211342238fab08591e9e2f987a6a0b3086c1b183248f3f0fdc2e28e71088e10ba2c9c3f10b261eb43b2879f0f7d399e2f086091cce39726e5c21b1b95415e1fd84dc9be718e41598df309c1415626d84dd0906101c01350538902101426f505187f637b2827cf4305a94136013803f1e79412e0d981a2a02f08541254f838aca154a2bdc7e50b1615ea7bac2110b8e16c2371c5c708021b8a622c079066a3112398c7311bd53c267ba8e1b1e11)))) (q (q (ReplayFast.packedGroup 6 0x269e27e8efb148921ce43f879710e5269683f831920fe19943fc87a50fd212fc2b1868705d642244d285250aca31444d38f0d19ad422633287f9097e15842e88657215541fe74a856110ee3d344ce86590ff20d1c33282ad0d46294c85d839b14aa14943e584fd08e63cfc51e439ba1d60e6c029802301d13d3615682eb1e990d865378ee90ac615cc3018a7106c2154c4b4506589da4262824c5e121a138e62f085731b4e106c30445398c1210a42b185388fa71f543e986e11b1638e2785c7a51e153be62f28ef89fd304547f44fc3806a00cc1714f4d8ff21d0484e47b98e3a1ee23c3c3910c82199417586870faa1e1c2474f0b897e1e5c34346858c8a1a126f2c1351bc93bee79f8e4188e6122a6f2c6a30c8611dc8244ddf86da05da2f9c5f31bc9156e1db855a94f708442f3829905090d1e53d8347064e296c332863f0f6129ee6ef83471c8229ea6f2c0a3050d29ee1a38a7b0c8a26726efca7b0c820d1c193820b1e9a17742eb8a5309f2295452b8a3d1fba293a53dca7b068e37946ef8e9594a613cc5284de5868e3794720c345124937961a3899c9bbf0c9c3328357055a1624239820b0d7e0c9c7a685dd068e137c2008a3c94f70c9c3328357055a18743a082eb05810d1e1a385618d8a43821a3c327068e0d142b08a7b0c860d5c33282ad032e12fc2c4861d08ee11d43d2892914be1a0c10585631e9a3c342eb8a709bab04d48324a7b8ac21004321832706ae199415686bf0b1211cc26f4823945e208c85f8a348ac30d1c1a28643064e0d5c33282ad032e1624239847708ea15845208a7b125115861a286590d4a0c9c35f8dd51246209c51f820b1e9a137c2eb85a7080e10142b08a469bab17747a6820b09fa248a1a3c6a50c860c9c1ab8665055a065c2c48f451c8211dc4d0894f068e01ec7ba840119af13f44cd4c518c86199415686a30e821f2c23a88790f8a267a1a3c307068d2ac61db84b494f7082c2ee8f4c8f8b190c15690a08f630ab41ab85830d623794398474998a2340409f8cd68de714941c886f28ac340bc74a437d9fce12ba18cc19713a9099632190c0832f0df4332819706a2190c132832706320d044d182eb054e0b0439e87471b161d243ef82e10d0a41ac0e2856314c215841b286cb0d9225ac2ae81c914f515865408dfd20fe29ea18cc37d032e190c33f8a7f0dae0d9c46e8319146636d43f2879910fa13b42b08a6d026641b22b0c8dd17e6137453084010a22290a18cc37d032e19fc36b836711ba1b2c13283190d561584536887d09d204cc5b5850b2052290a2b0cdb907f618d427042658f621b443d8856114da11dc350837d0cca065c3218a810b86143446e836312d63de43fc85091486099427390d91f62196453c89a30a4a3c2a132c5e50cca2a040cb837d06c625ac7bc87fb0f6e1cbc2ef86ab06a20fdc23387c514f214b42d882071ce202441328269051a0724304857314f51f162f2819706fa0d8c4b585351f0629ec2978dfb20b51ec62b08a6d06fa065c321867f14fe1b5c1b383650d92237443e84e90266141c53087c50f623f0c51947b190661ec48448a788f8b19fc4d182ff05d60ce46ae47b18b8a237443e81330a6a43b4558850b148515861be883320ed0df62b086d106f9158653f8a15032e0d44321887d066637543e2847714c22fcc536437d942a065c1b7836d21c20df41938a810cca065c1a886431bbe390453689a3068a21f42b0892a86fb43843528a810cca065c1a886431bbe179c5368da10f6221f42b0892b04220df477d89a28ac30ab42b047b1832e368451982ad0cca0d443218a7910fa1ec44958561865e082c2c48f4d08ea158453050e18cfe1b5a847c33310f91cc62c187309bcb1f942c58dab1bc92ac61fb8ab0a09341248478314a17f1aa46f9852f1d2906e60dc8eaf08460922850c2eb213b0cac160508b855a199487e5089855e427235bc6b706191fce19886b70fe5421e3a082bea103196c781504b8c86412a82fc58d0f32418a802c2011b913b7e2928edf1d793f0e6da8de320d93de61af90889e0712ec32190be9df70cac7204ef59be63a5623d8ef49c830bac1ab82ad0cbe428430e4e1f865e3da26d6c20b1e9935ee0e4875f0e9a0b826afc5c30cae436a5fac0e302192fce23d84e117e6373a2adc67d08f612d4255855b020304048024bf387f613b25e4c12102111d2e006828486c308447bc4315826a0b5e7e18314832f1d2c0cb89d510660b5c6bd8a8106c20d7c46e896b1c2a416216bc67f05ae065c4ea8bc90682268c17f82eb1abd2f260cb8ee301da2ad615b831e8e9729b46bd8a81156a1d2c7204ab58cfe29b46bd8a8108ee065c16b89d50cca20cc321835f12d62ad45e4832706821afc4d182ff05d642025e4c5c30d4a3a54313863721b2382c70f84e6956b0a941538e950682268a3a5ca6d032e0b5c4ea874b054a0a9c4d18341063d1d2e33f8d7b150211dc350819705ae275433288330c862ad453d867d1df6268c17f82eb17921d2c82f81c50faa39742b186848fc30fec27187e08ac3177c2eb85dd12d629ec52180a3076e10046d64197a1fe29b450a89d51af62a041ab82ad0d460b5c35286651066190c33f85c3032e132453084750976143c5f98bf514861f2c20085e50ff216c46f585df21c225aa0cbcd7b21162a0450a89d50cca) (q (ReplayFast.packedGroup 6 0x1e1450f86ab0cca0c9c1a08529135a0a9c160873d0e8a1e343a18a770d4211dc378904b0f36149c2918a6b0d822a3c33e909a8e870c9c52e8785143e1e1c54a8341135a190c4438529054e0b043a2878d0e861dec1a189350e8e28ec8258a6b1b1e293470b8a808e8f0c9c52e8785143e1e1c54a8341135a190c29482a705821d1c3ef84e31b4611ec8358a6a8f43014c075479d83922a3a07cc3c901f11e6e332867f05fe14a45eb89ac8f2f366c19b81ab210e1faa036c08d088e3ebc03684528f0f1ab48704785862a04e452e477d87e21eb23b9c6ab1c151b761b38f948b97192487743978b960e5a32bc6a91b71117e05b845e81ff013407f460f8b8241222e4c5c52199163e3528f008b1b19343ec4433806a10ca2c2c6451d7d15b601587aa8a9316dc3bb4545855a35ec3ae452985d626b2208c679218d0c4e22387cf21990bb63ce87a10f961d942c7831284d7119c22641978b7a1fca09dcf530a9104e613582ed08ea04ec09c86430cca21e487783330fd61f946d5875d0dba259c46c85f106d23b243668a650c3e065c25f83e514c617048554395833a076a176c1390c86199433f82ad0d4609ac3568edf072a065c26484bf0f0a0bb432186a30f961fac8778860872b190c33286a3055a09ac76f86ad027219fc0cb84c9097e1044176c5270b0a14a460a86af09da1fac20487890f4a12243f4868707a20bb41ca87730f4615b2208c6430d463b7c3e587eb21de1abc2d98879210221fa135c13b027219fc208826b05fe065c26484bf17a60bac2a2426b882204ec09c867f032e132425f826b0da204ea2a2c6d11355104620886a32115104609d81390da229a21fac4bf063109ae2f186a70a4a149c60a8a87151a170432d86790ae63bf4863855d0a8a42546e38e390ab209ac7a9413b82720c5409d847514d504ee09d81390c860c5433282ad0d4629ac4438a3b0976195c30789ad0b82196c78185270b0a163454785731dd2369c49a838700f21224754841082771e1c3be85c50c860c5433282ad0d46221c32b89ad02762a5476f90ef0b922a2209dc31507ea29dc1fd86a90efa221c32b89ad1086171433282ad0d46196427190bb064e065c09d875f0eba41144ba478782720c54535477d82720c5425d8a6a84cb09943f54641897e190c3e486408b931fac32d82658f121e9413243e58b923af209cc13907ca1b445f943e587ca43823bbc3910c391cb63f6877b0c390f963bb8315032e0f9418388e706de062c1aa813102fa330a1f2c7770cca0c5409c8197097e195c3c387e11476170c4d6872d0ae60f94547472d9dd243a449a81a504160cbc6cb872d0efa385c6c78a4c87cb1aa433285630bea180430187e90fb61dec3db855312ea1e9c1f28a4d1c2e24d23c3c7e11476210c54489ad0cb21e1c85f8a8e8f0f159474987a90fd11dde18a88868b9315942e4461d88b6408209cc6430c3a04e443d86d114ea0ccc87787e51b561b743ae88db218a25a239fce1b0eb904e630e81970bc604e43cb46dd855a0d5476646578c86199417587c50e7e1a1a30ec31514ee0fd623b8643062a199415686a3110e379409a835506a6239c4ba861d152a065c09d879d07ea42445269097147504ee321813b0f96149454444278b86179c352807b13820a641088345084d187609a84770d4643bc3f587e520be1f2a2e4ce9d0fd114ae75e87771f050b5e75087e88277172432b84bf0c861e243d2861c8273190c33284770d460ab476f84bf0cf61b341a887870a4e1614294852b0d5e1fac3f287890e9a1e943cc8dab213e12247e187e90d0e0b5c1e882ed027604e42b687a30db91e5e36881970f0e14942938a87151a3f742788a4a8f0f12fc332864308ee0ab43518e348f0b1994175832d0f6a1a1a3aec2ad1cc1190637887d50f0a187685e87e88c1f2a243798a3a8ac3083c18643478cfa2ac218ac561062a18740cb83470cca3de41ab8dfd0c1d18761a38e948c1f140427984f911b629c44b48a5f01463d5a2b0c347062a0d5c3328deb0bba156e52084f314850d1e2b08347062a368435283570cca37ac2ea8f790cfe156c3078401032e12fc27c85c30c3a14bc2d886411b1e132443c892712ce28bc1978079043a023462c46418422084c7ce89668c3b0c542ad83570c1e065c27c8dfd1b1e2992307c3570cca0c546f585dd1bfa291c2978561068e368451588270ab61a940cb84bf09f228fc33e8d5f148a1e1c4cd86591de9156e18a83570cca37ac2ee85d51bfa19fc51e8a5714a6140427c88d70ab6293a1cdc74d0c390d8614c9040862b0c543fb875d06c2190c30743618c8215841b08659062a1fdc3ae87f90f4a0d1c332819721b213cc25f86870736138c3cb88731c3e2484785892c8f2f199432081970ff212fc2b083610cb21724855439b873621ea320c3150fee1d74307c8771c3e24921cdce1f125213cc4954361862a1fdc3ae836110b23d3448b43619e723da218ac5610fee1d743cd834706ae0ab42e883610c7a183c32086430c8a1b0c43b8a55133a0c5452884e307350d864d2907f055a19943fc87a50ff61edc1a386a3032e13cc3f485630f2e0d8429285650f9629c423a8a5f1e1a13f45204797934a199483f87f90f4a065c3f485631dd212fc34385610cb21e241a382ad0d4642ec4d385250f2e15943e584751045) (ReplayFast.packedGroup 6 0x236427f8829147d233652f88bd0c2a025418c84f511b122f630f848d0f96185404a87df917a28422f5c615012a17ac3ef88bd827227423efc5eb091a187c5088eff12cd17ae2c885ea8ce3231c27f86708f8b03cc4f245eb91e6185404a85eb0f8a1f7c4ab813912c11f7e1318615012a0c640cb87eb0f4a0f9432a862509e213d43ef895512b2040445e47df8c2a025433281390fbe28623e2c2630c2a025418c81970fd61e941f2848d0c7a43144ae840d09e213d431088cd0cca04e450c87c511a123364648f8d1199257630a80951293274c09c8a128bd7123430f8eff04c6185404a831907ca12342f190cf117e189430f84ff09ea25ec2f5898691e719644b9848d0c2a025432c861f1dfe23a650e813913b91cf601a873c90531ec432f46dd91ea0f94479462181e623a230ac9cf0dba283c30a82630b6a18f41568621041e0d4c414887690e72f6c36646218c42123430f897712c920a619986b68c431b74507861504c616d431e82ad11ae0d5441486211d5920a609888768dbb21cc24686590c4a188c52988290bc61b7446b8f910cae13b46ce84ff147921ce24685e30cb2294430f84e910e63e2c8678a3d0a06293a439ca5310ee235c0c5813302fa3322413ced31ebd1f5e33187d690470f7c1dd47fd8b8e411a1f2c66107c91f760cc82228b1b1f742c647fb8666221a3fcc5af08511e3e064827321a50b0616089de8b6713fc55c435f8272272a079ca2d01e602544e58139141503ce32c8a390b6628ec76480f306ce0d941af88d3093a142c515449d8c4a187c2f5435f86ce03cc4698507145d03ce516809504c63b241b387f9145e234c4e580f308ea198c25d8ebd0fda1fac3d7878f0f4a0d7c24e8563074a10423fcca310b2319645f9435f8b1a1644517435986b20d7a3f9c9e9062a28823f1c4bb0fc30e447518eb31d8d1f7e4ae87c512bd1f7672a8ea28fb7196453a435f86be27123eccd8b1c091f4e511831513e11ed62f2844c8f4719644ee467193a627446c789cc87630ec42264621866621da30ac65914b516ce362848d8caa123204ac655012a123632c86d6832f16d43334095812a178c13187a30b6a195431e861f032e238c4ed86cd12ee0ab41a88971041e16ca0cbc65514fa13fc0cb865514e61954312848c812b065c32a862514e60254246cf3f1491025632a819714e619645f9861f0bc612340cb865514e6381c52c8a7d04c6132453384b9012a0fbc51b4095886a238c53e86230b8a0fec32b87731106062c75d897102fa025463a448d8caa286a0cbc1970caa13c453e41978caa296423b848d0caa1e8c34e82630c7a189430f8ebd0fd6065c7c589db14360ab476f8ee50ce22a2c0808a66881b3af43f587890fda1dec23b8391081a1464244448d8caa29220cbc65511c619543d182630cb6123430a90b514b204dc31e86230c42418c27a83ed14063dd40cb89488c2b185427a8aba8c2b04dc0a387b10f6a185427a8a328f6b13d4567448d8caa296432a861f20ea123427a8a26891b0d9423b81470caa1e8c131865b0c7a13d455d87b11d7a2a943f5839109191ec685c905a8f37196c32c879a8f5311d43d447ab9cca34c23d4c4b909111e8e32a865915211e3632c86250cbf13b46ce45b38d6e0ccc44142638caa196c1318a848b0f19ac3d8448f8bce195a131c2630cb62952131c48f04c61ed2247c7a90f560c62131c78d0f520c642ef865f0fb237ac3fb86e10cce16cc2c3863d1dde1ff426687f90f121fec39784bf0fa61a1c3f487a30c7a1f6c0f885630c3e399c72e8459038a14841318269022e02fc01887e307a2123a3ecc7a906a20d641af83190f5213cc32d89c714de20d47ca47c58c7a189475a47a98f520c623d6c3fb09c10d1e78686011d6104067868f8502020d1a3d4c7c50f52187c77f83070fb11ea632d87ac8bd717ac6e84615a0da378c75145cb8bbe083c1ac83330c2a172a3d1c7a30cb62a243d4865b0f1a2a0c2ed86610fbe285c1ac8deb0fee1b843ee47df8cb61ea454187df06be275a3efc78d0c7a196c32c8dff1e52389a3edc02d091d1e8e18c87a30fb51f762e5887e8f47196c3d147db8f5209543ecc65b0cb2187c50b85e31c0e237c27a84ff09f629bc522879b14c51f2e2f18e068f9317143b947a98f520c623e2c65b0f46285a3dac65b12d91ea632d896d0f52196c3d587ad858228223d5c4fd0a0213e4279865b0cb2189c46f87ab0272416450b47ab93f627b44fa8d9f014643ea3d4c65b0c3e25b44eb81391dfe285a3d1c13913ad1e6e6cf84ed21f2416a3c6c65b0cb22a1a1f7c45b07de3aaa2b7cfbd0add1e2e2f7844c8f0f0f741de47478cee1a6a3a2c12d00be0f741f3844e8e8719cc366473d83be38ca391c7070e463d82378c23b15e114a606490230bca02aa082c10b020a19dc071452387ee119c21442c18a460b04421878520ee287a291c2c10f0e2a5429185290d83196486c45298a46221c1608785143e19fc17f8529135a357419a8f211269148e53b852314d613bc540452394ee1994291878d0fba1b0452e86431b222a02360c78d0fba1e2c3db8a5d14ee0b043c28a1f0cca14a43608a3b150213c43f484f5149a158c47385e507ee119c7868dcb151e25d422681c90bb6428a360c40909cd148e52e84770c86122c25f8a80858329743218787152a))) (q (ReplayFast.packedGroup 6 0x14b47d5495982560bf402a8f5e859725645bf40d781ae3d9406b852d1f560b2a429c85307ae0f5460648539e96306a165c2cb0eb714bc54742cb81ae209c4bb8bab0eb60b2c455895c85970f2401b882712ee0b2c0d380d70a5a14c47df83a10812214c56b895890a7046428f80c110a638ba4d3c52d0a623eea4aecc130a9e2ea24accb730a9e2e223dcc40907411d6e41389770596069c06b852d0a62302c5d38b9507ae00d40158fbf0742015c1f08409180a30242118b1b017a3d7c7188b7e8ae3016c7df42cb83fa14cc29681bd00f6069406b838714062a542da8647203a3af206bc57101ae0b2c1f440d78a5a035c5444227824e1d6a06bc227104e22f429780d70f72153c54748278a5e14cc7d240d792b2089c29785310f9a13b4443882710e6035c1ed84670775035e4bb80d70ae2167c2d386370b2e1824216823f069a41e482c895d1501035e2cf85a70b2e11bc06b8608904f169c2cb882692b315c411386bf0f991ee65fd8537172915c611385a90c6e14b42cb89a50daa049c7fc857105fa08041258323134e2f8c4e38b908ae33fe44d286d50cfe089c4bb852f0a660aec17c81d7034e25645f18b9117420f4429b81b10f7215c2501c52d1511089e50189770b52165c0fe8201173a2f144f68bef0496089c49a4a03940625dc093875b12b22fba504c5a90c6e0c8a501c6d51e8527d603d893493db0b347db49e990e62e224e3c5371511269e7298a94934b0b0454949878f3a25d24bbc6971e691fee50f87fb152925664ac8a948f3b1e744ef496182da063a4afca1f06a6277a101c2030af51f5629685330fa925760be88e692b316a431b83230ff6287a4abc59f0b2e255634b860892932cec594815116a907560fc81d4866f18dc296862305aa2a2419b8a9492232dc45bb82bd16f123d61f5857a91e7015c02a857a91a318ac31186010d352336540888711ce05f429043378b52165c12589ad066e24d2464cb8d0a6e2ee220ec41d073912962978531094a0ef245ecb8b0a6e2e9219bc3371cbd21ce7ef8b70905302842294823835624d23f0c52f0a62208a3edc4ef14ed01ce06e80728fb314b4299823b0fab07ec0de47cd973614dc60047c78b4e14b42cb853107c21f1621783a08f4729f418c8ad28f370f9c715478d99e633fc1148c428eef0c6453e475b859a0bf22bec57d0afe017a398c91f00f221ba379c67b08f619b236ec5e5007e00e41fb8d888d5f0f741f3844c8d07414c82a46718aee42a2336c03b007e12d232dc5191a1d1966839862f0c7221ca044c089011e171c5f24655807e403a310c5d10d85162e0f68fd684cf1934379426184ce162c13046158ba20d0c10a8f230d8518461ed83bc874f19b41d3460b812a1aa42d38407215d17ae35490b109c117a604a86a908f619ec859458988ea19a42c445458cde15122ecc4030142115a292c5250b6a37d473545918fca1ad22bdc52f0a5a16022b9c7d90fc915863ad85610c2236622b0cdeb0c161d6a2afc66b1ef515760ff81bc874f17641d342c38c9e0b0a2a4c6a90f9912ee2c187310af61ac2234c4691f9912767258e46891b04e44634311812a0b4416a42d78a3a35e209dc6790bd204ec20842638ae6157c09dc13b0ab9065e70d856081e70ccc188409581e6025430a819709de0c62079c49d0a921964312848d0cbe123404a8615032e12ec33182630cb218f407982d70fc22a641f2831885af2b1454d85651efa3a4a079c0950c2a065c25d82d704c6196407987e111ea13ec18c448d8bd6025430a819705ae123432d86230b220c6427d88c88bd7025430a819705ae1234131865b0cb2188c2f586550b22188232ac5eb012a18540cb82d704c619643c68621863213ec36e45eb812a185409c819709760b5c24682630cb6196431286230bd603cc3f08f3f149517ae2c887c7141916463d88dbb20b515262c8854d04c6025430a819709761f6c3f087a3093a29042da848d0cc6196c32c863d0a920fdc31e86830ac610442e284671f5613a421445918cb229c453a82630b6a18f404a81970cc6185425d85651f1115263ea86e10d5d127604a8615032e13dc18c42d785ae025430a8197091a187c24e8f8b063213bc4a4449d85ae065c30a8095063213bc27b8a4085af12343139073012a18540cb862506323cfc27b89cd027228320cbc615091a025413186550c4a187c414831905ae065c1f287ed0ef619c409c849d0f9628640808a0d0a9213c40798f811425127624e859110511276310809504c6185418c82d7032e1fb43bd83e50b6a20a42f582550f361e8c3bb8a41093a29c23d1c0f315451e6e31080950c2a0c643cd8a4109fe236a3cdc5eb04aa196c3d84621812a098c30a831905ae18f41f285eb04aa196c20684f109ea18843d888d48ce31e8c3cd80950c2a19c418c47a38f36025430a831909ea231a3cdc263012a185418c82d7032e1fb43bd83e510521954312879b020227342a484f10f8a3e044e9479b84c6025430a82d706320f944ec426b87ee09aa16bc7a3091a187c16b87cb11790b5e13180950c2a17ac18c879b0cca159416b8f828f371e6c46680950c2a0c6432c84ff11c91e6e04a8615063220a42f582550cb21274488879b09ea2bca466c659149522f630a80950cb223a2414c0950bd6095430a865b0cb2189445e88cd0632) (q (ReplayFast.packedGroup 6 0x18d429685331fce13a424c8b47051212bc03d8b1900660a7408a83551092228456f89410f2a01dc70881dd035206f45c94363866e18ac31a86370c4604a42f5836320762df21b1c499163204a41f384cb09222d8c21e80b91c9e0d8a24cc41f09cd10f609f83c189ce107c58c4337866e2ff431586350c6e188c28e83c116f90cde19b8b7d0c5618d431b8623078317ac2d385971ed613a4273801b00f610b47698086866f0cdc08883639fce2d1a19bcbfd16c6053c06081830e221c543818793066e2ffc39c80d901ba2d1c14e8fda866f2ff41e98355053a0cdc06e8b4686ab13041fa84c2866f167c2d3852f0a62124414e8493168e2fec01d90df078220a46f7432583ea09cc6fb4289878618ac31b86310a5e188c5ff83c91fa60a22186c6d31fe90a76248852f0a62125424d8bff0f0e2fea14dc0290edd09161228446852b01a46e942899d0e2fea0adc1e305ba072a06bc35712b501ce05980bf166101860ad814902962c9a003c0d705360de4003835105120a540308975053a0b9c03989a5066e0c9c2cf85970c12116431586230d3612dc2968a95151239ac3f784cd11990a6e0038351052a01844ba89df0b3e16a431b8285134a239c1aa8a1f05360c72030c2950512001c1a8897500c20a762cf85a90a5e0034258828480c30b9c14486db13be001c2d4852d0b2e14bc299830d05b20a745c88ba11b8a018214ec289053a0b9c1a5430d85ce0a2436d829d01ae0d2c5e3429d852a0d8c4ba429593be001c1a885a90c6e0a52144c9df000e0d442d4863705120a561a98325143d0a264ba800706a2167c2d4852f0512003414282990fa90a2614a829913be001c1a882951d72287c1aa88e70c46035c4d2852d151218ac2cf85a90b2e0a14144824d00e6027c34d8f650c12400c3e68c1c852b035c31b862305aa0b9c00383510b520c941a64007800e277a0cac16d030d001e4d2819512ea0a54003830d05370d8c2978a8f0a5a2a241bc87d901ae18ac311860305360a7434d843d02523d947768655117a3e9c16e8498887b035c5ef8bb105ba3bb45a9430d8a5a2a241738a95052a001c1938a1f055a39ac3f28dab061a082c14c893486f314bc29981f503ad0ba61bc8b76852b1494174875b0ace0dbc0a3879d000e0c9c0ca859f0b5214b429785331512287c2da8647055a10f414381d700e607745e28b391d5a019c14a443d8a4a159c31b80d7143e0ba43ad836f0c5618d4311816f087a17ac53b8135110d159e443852506c6239c540818b02fa208c5aa43638c6e4162174c2e90ac61e742928007064e065406b862b0b3e14b42cb862315122694735869b15021fbc25b8609099a116429088cd06c62052174c2e70ac6035c1748007032a18ac2cf852d0b2e188c1a582d315122694464869b0ace2102464c56301ae18ac2968623151226944648f650d3521067b28609206621ca2b3c0bf03de158c06b862b0a5a14bc31189ad151e2a244d2883f10820b4c2b3869b1ca23d9408b8fa6902b035c296852f17962edc0f88117017e2a3c544883f1082261a3cec2e715290a2e063828a82b72cf40ad8b2a85d30aec17380070a4a0ba440a879d104718ac31a86370c46239c44381330bd629da40ac2bb05ce001c2d48637064a0d2a174c2bb0a4a0b9c00382e916c21e761b1834a85d30aec2d4859f0a4a0b9c00380d70a5a14bc2998db1087a0a1c0eb807300aa01640ee8b5d16522d6c5b782e900620d3c0c38a8f151208945aa8567107e3f5a21ecb6104fe10f23adc59f0b520a140398bf88d6f082c35b4525832a25d2173c6d5134901ce297853303f2075a003c1950eb614940038be080c326b44118a88800f16a431b832301ae2f1c3ce862b0b3e18d42d486370a5e188c0038b4505ce0b540068eed01ba051c0b5816f1bde2d7c2f58b79166601cc030811701660a1c04b896313121bf409a817f8e2205fa173c2e7135901ce31b852d0a66188c16a873300e5001e17380d7178e18dc296852f0a66188c01982dd02262e840eb81db04fe001c00681dd03f22ccc5da82d517de02d440a89c3130f159c72842e781ae2f1c297853305760b9c4c38ba103ae076c13f800700b22ccc5da89c7168a2d7c033815b0529271e06e80ea930f035c5e382bb05ba36c45a2479d807600f44e346db935a2a5419c88868a4b221c2d486370a4a0c8c50f4525860e0cbc4fa87fa89332cfc5a9854f169110f65ac8b3b05ba2d721bccfb916e50656297853304aa076c0ca836d130e2e8a0cac2550b5218dc192837306f20c8c297853303b614b45448843134a1e745ac8887087a2dcc069816d165e019c0ca907d032110f63ec852d0a6204fc5d68b0f1ff6033c11f88bd20fa15f45d8437984aa14bc4c3843c832b14bc547866f0bb620fc420852d151214cc12a81db16b22e8c1b981471606035c5cf807b1e52280c54a89ad0fda1fac3f88647054e065417487b70e9a0b8c772855501b612641bc86da887b14bc54789a514120c9c06b862b0c4610f47948a030fda1edc2a985631e4a1a6a21ec52f151e19bc2ed89a50a5a2a2412a853303b62c0c2cf86350b2e24d410486d5152a39ac29287ed0e5e1edc13485530aaa158c21e8609149a3cfc2338a7707e228ea501c52d151201ec7948a95110e26b42da8ea4938f2d1416e8ba092ef016c02e82fc92bb) (ReplayFast.packedGroup 6 0x37bc06c814b17e2061438d8043087a2d2a021c043008a02bc16f8f66830b064c02281af044a3e7a0a5c073030a080406085330a5a1ccc03e8b9706160c945d48193007201a46f780d900860114057827502963cc40528433169608940a38dc9035e0f7438d900d1819061603e80c100e60c2c1928ba9052a2f9c299852d0e662e5c02180450c6e14bc3118bd105aa0af44df81b10e3a1d4c178823d03922fc413a895080eb010c0238074830311142978531203d052e0b78275014901f6303807280eb01d407b40778e4a03d203ac7090ee20ea2039c0bf018201cc2b48bbd00d2400c5e0406587963842024c0771eca01dc29685311ffe01240328ff9104e069a024c07700fa269c42980750a5a14c40248c0d1ff62c7c5b48e4d1fce2d32024c14b009102063748e3b0839012603b852d0a621ee403b807d134e01d40c0807d00ee269c42980650102061403a811905ca11741d084230dd2012471d8783083a269c2328b668847061403a811905ca0e840248783084511768058076884701dc4d38b1d1e5a2c6a20ec13f1f410e86015802908390616413845c830302bc185888b00d23ff2040c95d00ed019603b807d0a5a14c4040806503023fec592418180ee01f404080650c56188c34d8075134e14b429883a108462c7c58e8b130d02147c53e40818b5214b42cb852f0a66077404081ef03e207ac0f28bb3171e2e7c0de87d91b8902060ee852f0a662f7c0f181d7176101960a58075030201dc03e89a710a601940c28075017200a403b852d1f560204605418580ea04fc5b7406580ea01940c2813f16b9061603b807d134e01940a58075017200a40c0885312ba2f3c040c037030901960a58075017200a431586230d36060403b852d0a6202041d08fab0812301c7aa8b690dee04fc032414b80ea01dc03e89a71fd901f603b88ab0295019603e806516d110765868ff91625052e03b852d0a62165c0a585a70f89052e03a8077083a052c0608c0e829715c4077856700ea0b340a583d996d605045f5414b8b2e159c7fc8077083a117c42980751f8a167c30486db02963f9c243414b8b3e165c03b841d0c12033c1008ff900ea052c38b81a70d9e00e42238dc905320f6421946cf965a1b3c597471784023f2a36dc2010a5e14cc5b78b6916ae04640f586cf03ae2d62367c02b006a061221ec03b0879159e367845f00ee10742cf86370a5a165c29986230c121ccc16a8dd30036159a367c0ef0ae315c403b4569817e02e45884487823204445a6445d806e00d45d341818232045c5ea414b806201d403b852f0296121c0c082550e221c5c37e845d086a37642b48e1100562e5c5738b948ad307746fb81a6890f052c71f84868617030418544338b3e169c2268ff084e3031c0c8407580ee15a403a413d81b63fa203ac13d00ee14b42988b2b1ffe22ac2928b810a5a14c403a80bd16163fec5c240818d0229f203ac08116e20c945b9819301923d945c18b8917020f540f5802b007216a431b85330a6201d45858069004e036406e8b3d022a10cc16f82dd16f62ddc13a8201024e089c7fa8ff106461b4c57c407596e600d45c48b8107aa2dc40f5802b04e21bac393807516ee2dcc5c481eb0a5a3eac7f382cb039e2cf203acb8907aa2dc40f58b73006a00ac13886eb0e4e01d40c985a9040237241ec8b7f1e7622bc12a82271f320a8a138cf6517060454138408197123fe45bb81f111562e041ea852d0a6614c47b28b830236149439987d90faa2c2c5bc822507423eac5aa80bd08122dfc0a18037010114962cf85970c110f861028dc8827b01dc297813d086a37647df83e10a4915a656b8fbe88a310d427e88f0838f10d427e81c6827b01dc09e84510ad118462cf85a708a515a62968fab16fd114603b88ab08a2117e308807688a3167c2cb81251bae182209ec13d012201dc315859f0b4e14b42cb852f0c460e9422f85690c2222ac2288c131eca225444988070aca225c34d860915ae1eca2b4c8ab1701117e09e85a7074a167c048845908a221d209ec077027a117c8058b8488bf2d5401880910c56167c2d3852d0a62188c58580290162050c7b28b8516f22e0c4d3845f13da346c5c0845116fe0e847ff8b770d3610e42048b8902361a042b4413d812201dc2cf85a7027a1b3c7b289a708be114436d8fe70926149451f4739809a064236dc45f1eca18ac31a84aa88bf269c2cf85a70a5e117a09ec09100ee167c2d3852f083a04f422fc4531bb104f603b841d019a04f4739852d0a620e842048c1716d605846048c0f08be364c573413d8c6e188c31586350bd601dc066842302791076296853107c21072367c7c71f7d195655781c689271954249849516911956603849b1699184629685311ffd15a6296852f15862b042b48e2c8acf3efc02d80e88a4b10ec21f8c04894b0f7425244c180723bc2258c24d069d126620f84ec887b03746f743c18a5a14bc444436395d2021a19bc41f1f5d01de60083370c5618d431b86230bd601dc1e0429d81a2107c09ec08f00f613aa03bc6370c4618ac31a85eb16c601dc19b8065053a0f9c09484cb09a612448198b7d029e10f434c8bcd022e3f9c2748b470d9e04f42798006853b01dc19b8bff0a362df4144c125207501de31586350c6e188c2f58076835314bc298861080ef0d8c5ff83370c56))))) (q (q (q (ReplayFast.packedGroup 6 0x5c21f0c2af10dd0eae6f88dec8297082c0a5413d9b56362c15683570abd035e06d83d3027a0fd406b41d7807e0f7c1f04063878a0dd421c806307561de437d419f833e075a0a8c0f11cda05240a88c708f731b143cd87b912891f1e4508505114d1e6e3cd84f309f224fa3cdc94709de250a3cac7950f36242c571850715dd1f160d0822300360ae23ddc03d03f2017a243c117090d1ee628289408f5b1eb427984f913611eb64db850513651e764de89b909de26d23cdc79b15b2241a3cdc50d21e108ae11587978a6e24b20c4c32f03111e563ca850109f613d456e47958f2a242427789048f2b13e427988fe8cab19ac17044ff89fe13ec55942ab8556140427e84f911d91276725849c88a31144279850111dd16fe02e8be8893b195424e8aee8313082c2df81888f2714dc1e88f488f23157416a47838bca3ea23bec64b065a161a391c47b0db51bfe05680ab003a01540e9460b812a0d0486c4405880a182a17ec05305f9130e17586650d0d0f262a18a8886b313e42798ada86ab0b5415881d2856f2f9480942b5822a0f2424b835481af045426187910399025e19182b50c6e0adc77c407786b2035c4a9400b8a5a194c31d400983c21c8c37f80970012002c03b477182523f3a3adc17515f205ca39ec1fb05a91cde1ed844520551c963698a7c88bb04d422e446b88d63f32390c6a10ef91be634580448de320e4392872110561cdc3788f8110411bc62dd86f90de2363c4124737905a20bc36984f3107d1c9636a883a8df31dec3f686f88e4320bc36984f9107d1be62dd86f90d6914fe015802d0b6a14fa38dc5791dd11c5e0fe82fc8df3200419c83330676204c40d8f29101d1bde6e690668de300a4016907a8a7f191c29f46eb82ba044c16d86b70eb236f2374c00d050d1b9e0898737052d1b6e35390e68db318d431686330c4a2fd2367c3e71c391ade08980f484c71784131440d8c9a1032338c02b0e7916de2db90ac8cbb0c643e946598c961e5a328c63300891146362845088d30fdc234454586a615122c9c1df202915ce1b386588ae3025476142d5812a0b522b6c0950cb914e62e285388ad3079c2b645678bca40922b0c64b0f7515662e090da80230454008454b812a3732260c2d30de1121e0f686f888cb119447384ff14991196280845f89fa2352174c2e906760ce448b445d866636ca219c5731b69108e3278f1e883b194436143a9881634621d3c119022e1a1a1d0c03f007611ec81a43798f0a238a192c32507ea29f425c8902864b23ec47c84bd11f90c3674180ab014e11c403785e7204d0c2e21a845111e213c4484408180520202184c14901ed0ba67958860857f00a405e86ea857b02e420e40458252011214ac25d04b2350a11ecc8318fe095c64641cd822a03da0e3c5c10af23a220d8c6491d1e418a0d7c75d1c3636320d5c209065e08bc373875c835331e412c8cf8834f07241d341898d42164a0c2c5e10ce1052e1988560823b19241c890b6820f0bac15382be816f00cc73e40af8b82152a049c1ab188901fe0af8c6c80fb39d469440738b7a1ada033c0a9003e007403780710ab242941dd40459e4a02547a8404389da1eb42744013808e004c03e8b3c808318ac31a86370c4617ac274401380264024039401380e6011c2d486370a5a14cc08e8b5501b6004c5c080b701862cac5ba8069064a041c2238733052a089419180431f6e2de448882e9131e0ccc42f4013808e2d5406d80730296011c5aa8073015e01241c3852d0a66041c5958061016a019c5ba87330c0a2dc44f48379002600fc0d483db1fa605cc71482e91195004e024804716fe0dd45c48041008a00b45b982cb0326004c36c87790e4201fc04981cc823b01cc023811d030a041c59580b50c0e2dd20c2c11d008e01cc0a5c01b20062e1208ec04716aa036c03985a90c6e14b42998b81016e030c5958b7500d20c9408384470e660a54112807b06460474021c04716e20c945b981930c6e188c15d82d501ce3b6c38d804316f609d4186836c823b3edc17489111329041e2998531098101ce08380bb023a052c7e981a9030a2eec5a080bb177e125c024837501622cc40238b75015e18ac2cf86350c6e188c0928b5b0312036c0a3816d00e601d20c2c6070297047408380bb016202f402380af17022d2c59a8bbd064a2ea40c28bd105ba30345a5862b0c6a052a0c2c325175230345a5862b0c6a25845f882df029712bc24a89d0823b041c08e80bd008e2e0405d8f8f177904760578e73020e02ec058804716562dd40c080470c0a0c941658b8916fe00e459e8049070e18ac31a852d0a5e12d424d8ae510e607ec094879a820f011c585807d824a02bc0c840738d9a17ac0e38006808f011c02480b9016601cc03e888b160a18141928b25161e060458d83750a9e041c5838b0901b6052408e83ad08aa3f6a08ec18109362c6a083c07d017201cc0598b05064a2c3c4458605164a060458d854f0072012431586350b5218dc296852f161204740a58b15064628641848b1702de041c255879b029e07ec48685371619052e03e80b900e602cc5828325161e222c3028b2503022c6c2a780490a5a14bc3ec8b0d0a6e2a0a03ec0c100fa012429980730a5a1ccc5cb814b0a6e180c609414b818214cc039852d0e6601f45cb830b064a2ea40c9803900d2) (q (ReplayFast.packedGroup 6 0x43941e44523823a142e29c8464879329342dd845b0d621fb43bd85b7079218720d8c11d0362142c536850d8a02236a285c11d03620fb627983e28363297419386d514ee12dc23b81b11602242c324850b157e14e41f641b189ea06c21e4c387079106c623b84b71226192478387eb0f12122427881b087c7143446e43a1896e148a0d8c38711ee150c29c890f081a23aa08ec677036204741d08e150c35047608e83e31d2910ce32589ae87c71b5408e81b107c61a7c36389d5148628cc53f8de90c9210cc4b546c7836204741f1869f0ab637a4363864909e628c44e9843312d11b1e2798a748d3f14e42ad43e3886a047427e88aa823b297436a8e7b0d3e06c425b811d0b8e0cfc52685e50d8e14e46e083e30a86277c53b89ad14762a3c54482a708ee19bc133411d8cee1314193834f0ae2210c6fc854302390c3e2f29083089904764438a9514ee28ec544811d061d210e29c8a4c8d3f205454045398d2a122e2e2869e87db2aa42dd86b10fd61e2424483870722150c57e41b18daa210c193834b069a1c6c0d88a5b141e29543238587139d06c65f9834b069a1c6c19384e9091629fc43e8a6d142a29e432481350b6a39ac08e88ab03621fb451985e507da1ebc23385388917122c421c4b70daa148e50f88430cee0c9c1a5834d152a1c6c5448e6b0fca36ac29186a908f610144ef8f750eba25d2291c7eb0f12297454a8649150213a453b8477023a13c42448a3b149a0e1c291461b8d221522245c32709e629d450986490b0e274a187cf151cd624b2161c48b0c360b0a13bc30f150109b613682770b6121c6453897c904729f418c8a9c8afb226c44b8871062a219203bc07712be15f21d6c375078a0eb20b2c3cd0ce101fe0b2807f02aa208a45ec6bf09d9077e06d81de8f170fdc3c548a989d23e04276488b94fa1f4e18c8a5288a313d428088a886170c2c478845111ed1bce768888a89ff140427f446b8bca11aa184c0d31efd077e0888308839f077c0e7427b80de09ea0bfc0cd02fd0ffe1ff87d284d7179413546518c5a19422f4c6f30bd1020605c8080876b19f41da48b1812a438a457c13f164116ce47884510b6522ae5408a430a1229b2380c0bf0182355232ecfe702e50a4e53e865d0f45026e05a809b0e020a4a450c8151141229e45384fd09e625ea453c98909e22602448c891114e226c279888e914f13c427e88a89143156c52648919162224428488a6913f3c6c0ce83b88f8f0d6457b47b98f721e6c4a6427b84f6370a20bc38700920a0413e84168b432aa45508505153d157e2af88b10b4222922afc7c70b42157a449cbed02822db2445cf5303b60ac416a43a98752310a444c889029e055464b48899992057c65148739ca639ba0bfcfe11ed502c60bf80b090530cbc199893287df24b44908923124a249c1f7892a83a706740e9406180c225220bfc0bf02fd1e5e13a87d089a320a43cb8d0c852b33c409f8c6884bf014402684d0847b0a5411e825f1a9d217e0758e490036021c420485388020fdc2724849932e26744c88139135100260898008905320a462d813f19c120a60a088288853165c2d384289083165c2d38430907f16ac6a6425f84be34ea41dc8e914b520e6109818c80130b74004482f90de217443085611109123624688e287c70f8c81b415182ca054464b482d90aa233c19988e4905701747b14829828a30da3cbcc43028633220aecca31a2605746644295852a08f2195c32b06722872041c083010a406a3a5c2d3049909462cb85a904a1090e61f8143198908ce11982430b61093e2cb85a9049d17c62cd8ed68b2b165487b42df9d9217c43a5406380920b2c5958b8116fe018c58542479956355c16f8d3c846f091c11b41bf8b36429a0d7c997132226ac4d4894f035e2662018c037006a00c463e419b837e066c3cb4827889e0f74410422b809209245888bb5178a08ac5c647f98b3a1fe2412c15d1981208e0ab8c6a904317bc40cc4531027113c1ff83bc8f5b3b242f88e988f2f14cc31d46af83e21aba0adc19302b50dae6df903906d502c63cb8c73016230ea3cec54f12fd1e5e05c80b318451da649484ef124d1bf6114892c8dd708a43cb417f816a02ec610409981321bf40bf4065806e0192357c3d70ed116ae06d86ea8afb01dc4ba45238b8a148a08fc6a50d52047c2be84e9170d168627c84ef115115f635486a509d215f22ccc7ad0f3915f628e8c10825b153c16e8818823f047c40986a90d4e16ac2d08519093a1664096857c8b331aa435284e9183115f635784ca823f047c6eb86a50d4e1b5c410811f0c6618a433688130b5616842cc88230c1212ac2bb857d1bb23b4c35486a509ca20923f9c4f309fa1fcc55b48258a323062411c6a70b42166435286d70d2a1822410c5ab0b42114c0638191023f18cc314811f025a12ba2d9c4f50b65205627884fd14ed204e60886a51c6d203e2cb85a70859201e0b78eec900331040a18cc68ecf0254164863a8ea733dc0f18d048e3b09cc07ac1f503a5003e0f482db0ece1d443a987030e3a003c07a47598eb20bc2004c259001105960a7807e826f21bc42a813710f501fe0b2816100fd05966378165191d05f646289a302fa21823ecc7131ce51f4e2f783b08ef321e437dc4ef10f5157e279889e87c3218c36886d507c21e1444141098212) (ReplayFast.packedGroup 6 0x39c403645dd8a4e176c39045c9804a0ef22c4c9a113a60bac53945758bca39c41898dfb088d04262dd8920811f3c9c78b8f1112710236046808f088e006c029810889ab2a5c03c893a8977274c25d8a5084ef082c11787290f3236ac3df418987e206241978276897704e4539435f86be28da13bc60d04ed0d7e1af8a2c88f304847b742778c2e184c30c827709a910ce41d8a9087371f943cc87eb0d3a11e46ea41bf8532389453d8f751eb200340df43138b921f3c135422d845a1b4c445422d90fa2a04722822d06260fec27086350d5620cc40f8f9120510c4e721845720ca204c53042ed8dc618d479f422d88ae08b213bc6a305d9099e2e28e71062609aa116ca1504ce2b84580866915a21ddc5028357055a2bb435488291e8a04f42c4858313161ca431e864f0c9a179c4dd8afb0a5a071c2bc871b034a252c6d6820b1b4a17746cb822d0d1e2af4553828d0ae9099e54083330d2210cc14982671086192432389f1159a1c6c2eb883c84cf0a4c04a8267066639a42bb8675038a1a6c13b82e513aa0ab41cd86548867099c19982770866161c4c984ba9087161c4ea483d9b5a24f2219c6490865191e324864715950b7e02184da849b171c14c821105be093241cc41307911a4634884c8906b3484676813f18c920a653f833314291a4636986908df3010c328c6350ca11a4672286a90d22204437c45cf809214b42e748118c6a18ac408481f94c22a04409c50f1485204631b85ea801302d400446fd8dfa352a407ccc102be32720b3c7931986059c64747f980920e1c40747df849e1d9c12441fd94ea13bc53441bb83fa06ea3d5c6230c561a6a2bac48b04d615d42e446fd8f5634c437e8c548a231f7c28890428fcf166c2d186088fbf179422990430aee204a0c7c0d5031d1f6e7408dc70a791f1e2ca90408f7316742d286088f27057c0b18c9e8b431aa420088390a1912fe2d084bf14d51ade16d86b68df7030405f8d528a230f7c22742ab85562b8c4858511157d1b0608a86c08d1f03443478fae8d83046c64d46af822e0444656468f9d6e1052210cc670a36310a043c421010d02ce34786890c75026605980988d07046c35746218226328229cc5b117ca1f7228ac1f703a5025e29c80970c4618dc2cb86c30b522fac19185148b9f29e45298391146514e67da809684cf19a433589f2812f099c04b84578daa222a194c4f90fb5099e1338d870652107652f84f314d50ca604b82671b0e1b543418d251aea1bec0a08cee84cf025c19482670362287a133c2670b9e107422b426784ce1f6c53542678d820aa47d886d504cd0aa62798a5e84cf19a4341853909de1a8c53789a114a20aa4133453989e628c2194c32914d6287c31089350a720cbc44346218c4218946ce84bf89ee2932194cda106510fbe3418a4f097e299a194c6c10f260fbc5088927133e0ca429c43ef8f260fbc4cb8f370a710fbe3c983ee84cf11d413343ef9f621b5486c86250d0636741f78d75065213dc4cd47938f2618823cdc4fd147d1e4e3128d9d0b411c3e2778a128d8f299c34fc7df149d1a0e25e84b914b116de1ab8862812f025c6c385b714c214546ba84951fce32ca2dbc0971b0e16da174c2e9110a24cc19a89aa8b6f16dc29c861d8c3a20a448f833b1439187643788590662221230dc61b0a3614746c1461b9a4a1464690446f88de11b402f45d980b61c3a2dbc0971b0e16dc29c41eb83d61e4a2dbc0970d06084c29187fb0b4313f427c8a3e8b33084c01345238d521f9a1acc1b30621025e29185b706b2166404b849d0b4217943dc849d00da3e6c2af40978b8e08543558097093916661ac859914fe24ac19d887c8b330d6445585230b8e1aac10a809686b314e429183590abe0ce419d85991e521e6a2dbc5230d56127486b879e8a473914291835986b22bac27787c68a4739142918a111426141450f45238a4614e66ba851b1a19148e1998887066621ec199850510f1145650a908f14fd0f262fb83c88a1b171c701450b8196104c3e480a8898f2e1c09f8b2286f3231c1bc88ce894b269450989d3062a29ca235c9eb0a1227e222fc5c50b5e08843fc843108de021a22bc9a507c70f441f184f313a50f8e3c281b087a313cc539430d81960c321e4c5fd0b6105760ae83c902a6052467243c9992e053465a43a1878e0f346be42a18bca115a05dc2a119fe02ec62142a1817e02e4627418182524352096c04907a20f14605411d8daa04744548e19023a06043698007025a0f8c5364181915204740248491028e1a5434c8c1d17b20f440f88b6b1fce01240168013169e00cc1d0412d97e604b436983c8825b13a408e852f0d2a1a6460e8bd9030200ec01e803f169e2eb40968c088303047427486d3000e169c31a867708be11ac1508e7302e612d45c281811f91117e27e855a8793047400384f30a190e8608980db1ced0a862cf84a5020617646f7429f807200fc227411d823a1aac33b80448477178c867411d8da61b5408e41b189e6284a08ec11d098e131419383a1069a0a6411d81b1038e20f440f88111bc220d20d8c29f0542017a08ec6d30362294c0d8811d14ba140446b41b18daa0f240d8811d1502237428590e508bd142e08e83c911ba2a0429c845f8a2a290a1e4c3c903620474280850b21ca117a1e4c1b1064e2a5432485231476))) (q (ReplayFast.packedGroup 6 0x1eac300862b0c6a3fbc1be822d095612bc3f0843d014218421bec62b0c6a0df421e90df00d212ac30887e086fb3fbc315859f0b4e18d42978531095e3eb422684931e9e01fc480429d8c6e188c31a862b0bd61b0414e862b0c6a3fbc1be822c8d8327b41ecc3d917091aee2cf85971ebe035406989548c9f188c4084499893201ec19b43938726193c585814316a91a8e3518b84865f007c0c34277865e09da0a2c14519c514e611b85388d5f20c453e441f81a2107c04441bd91262e1a0a2cc39028a332a028cfb30379013e028804f0af51a8e4578b6a8cd319a45bb8113167919a60888117168504ce10c82a2826304cc0988a128ca7238c1fa88d682930524463463d8b021ee216cc13f189505260a482db05b230a4648813f193105260a482dd189233d409f8cce8c331864669442b88561d220a6c8c511c60bac4634149993e30ac09f8c94803705240a688251939005600e80150036085c77c4621826a236a25cc4b913ed05360a9814d192505266838cb10292336a150c2a11a4907e60fc81d2810f021c7d744238cd21abc3108d02872f0e5c4008145028230d212ec25d08451856054817287032a444d582eb13b9091e1c0824719620b7469f450589fa13cc55b444b95ea13c456342a1827e319a00fc01f1a460a84282801f1b6236a40ba81731e4a12b42ff85f91cae0db407f862b0a76112c10a907d01dd024e51989a31256024c53c43ef853201ec29d4381848e0b6c16c8ca486070c0c0a2814118490c0e6138143191d0a4e016802b1a6507562ab81d4803f007c1508dcf0a0a007c1f786d505263fac17f838120dd0a4e8048db107de18f436a86a5003e14140b98175088e3d6430a807b04720db42f384151e4a186c149405381de03b402983028c7b0fbc2e1801f05421b0c30f80fe8c531a3c174821521e5185e43888a7130a14244c645899d4e424c0ed42b781a20ada1f7c50505421b5c33b80fe87af357466c814318a50bd616d868105e90e062c489a509e629f47f289a2803f0a841f78d8f06020f5c2d1859b1fd6007c07785d90fcd007e6d88f2502e605d425683df0fc203fc314867d07020eec2d8801f004609f43d080a8885710ac31e8c3c8aa3147c683442b8282051461843ef89ce0f5e7f58db10c2e0f5c1508505085622a435f86d50d7618043fc86a5213619f479282430ac60d4425683ef074a1e8c3bb8551159918f60a18cbe87af36c43298419085617d41eb858f0c790f5e32986bf0d4a106421585f50b8a14140b98175088e0f5c1b6465391520a82215c2a11f02122c282865284bb095c12e43d78856405a12ccd3f1a96096464243cf87ae0f3c6b744bf897e35c2215cfc1046d020e2158df101051a7e689813f18b9130e53e8319108a211c26146918946398a1f7c3ef0a3a146440046758cea347c1e78d148ceb0f4c1e68d168cd3046436043979a160e5c66f42238152088c2254655941a29243c289cc8ca7228445543ef87de147c6b8446b88d6281a327c39316f10e5e09f8c5884bb097463d4243872e090c0a0814518650e5e62b8cdd027e0e5a326c1f71bb9172e109847e8aeb07847084505854219ec07f4009990e002465944e394360bac4e244c387a61bba07fc0ef01da3c9407f44bf8a36146468444239a72320217ec05505f90fbe1cb84590c361afc28c8d0a872f348435f8d088553012c39c42a1845a0aa41f782a10da6299a150c2a1055228fc1f784230ae60e5a211c2a90d3d0fbe1548a6b05421e6a195cac9027227f2154c22d09ee08b415082a909de2902154c2a106560aa42b9839b941a292451e813913990e5e2788a5e86571b4c154c2a1097e08b2150c2a10da20cac4cf82a1045a0aa41958423069e0ba44d489ab13220fbc78b86630c7e0e5c4cb862d055a0e6c79f89a088471a9c4d489ab1322198c31f83970c56108c4cb8333055a3c5c1cd87e5134236ac200875d1eea253a211c5730cd10e5e4c88f8b2196265c4a783330eba386c78b432b872e0aa4174832b14ce29a44e88ee1054e0bac3f58e9f149d0cae1cb82e9069e0aa4116832b07df0a8411683670ae63e2c76483ef0c5615d4275439785520e5c363839705520cac11643ef85fe3574277858886570cac1a582ff09920fbc2198d5b1dc219d432643998c8a130a1cbc2a1066b17bc1b3821521b90aa636982a1845a0e5c15089a5055208b41cb84f913490a861508397045a183421184c907de0cd4271879e866b0e6427c8a2f133e0cd44934399926a26b451d8335866a01e463386bf18b10a861cc822d0d22108c03d84010a460a8410b85a088470e5c36b4399934a0e5e116864f0caa172c1cb82a90daa0e6427989a08733141477087eb09e61e242118a50872f171423386dd07ee1aa43c1826b20b60284296865307320e5c2bc818d1b5e227a2e5c6550c9e08b42e5869189f20aa22e5c4670f4e0bb427c8a4f12ce28442e586d514d119d675984228cab193c11686750caa0aa2046cf1d011919d633a864e8d1f0cac4cb8333135519d627c822c8cd313bc4d045058a0a29d232ac6d520c9193e36a864e801335340048d40854300e401f82a08c9f26b41168a9514d63b843f5878908462972326c99d14b20bac4e7464799fe335409f8c4e8c7b111c0b94619997a05040a28c2e8c2f36c40ba461382d2114a306c5e5088e) (q (ReplayFast.packedGroup 6 0x88e00382228863001c23c41bf800e06fa214c0070b41105600387668817001c24740b3800e02ca1acc00706b108ce00382328793001c1e443e9800e148a1ecc0070a190f060038f968757001c2854393800e14e2136c00704d90e260038f6e846f001c11b437d800e0eaa1b5c00706d50d8e003872286b7001c37b4339800e1f22186c00706190cde00386da808b001c0224089800e022213cc00704f10c6600385488623001c1884105800e0412168c0070a510b2e0038772853b001c2f6425f800e195a128c0071ee9093e00390508457001c29d4203800e0b420fdc007205107ae003856683cb001c2b841d7800e110a0e0c0071ea106b60038d2681c7001c0714189800e152a0bfc0071ed9059e0038f7282b3001c4c14155800e10520a9c0070f85052e0038dcc826b001c6f64131800e3702096c0070b610466003863a81ff0ccc50d40f98976284a07ac135031103be2f38360819f04c4049c621119d0216437878510c502062e0860880f7249c19d8a6880e7171c10882990e961ff2015c02b1a61018e407814f02aa324a017c02f02ce055464a405382b2059a028c88310ee218c09c886e809f37ac6fe866b10cd012670a8df30695011e47283391189010607a8588807f42143ed403d842a117a007c111001d00be0a78792801f054c007402b805607aa009c5bd0295001e01780070b3e165c01e8f8f00e5001e003802f00920e1c00982890851004e003802f009200f460e817f1642004c2058289181d00f6031802e8027001c0178b6b1fd6004c02483870a5a00fc0a18beb13da0b4c7ea87cd155500be017803d0026396476e812900be0f9c009852f0a5a001c76e8041183a3f443574041802623d201fc3c10026223201ec007002614bc296803d1f6a1aba01ec03d000e307201ec00700920e1c01e8601085100f63008013000e3f1c411852f0a5a14c45c28c17181e011c08c803d1f5a0f7c70684910406300c5d680ef098500f600380490a5a004c53e831915960e245c28c17023203e4604402f8026013c01f803d007618ac31a852d0a5e19b412f849310a2212c426884f0aca0d6c1654007800e348c0038607000e00bc03d87d5019e021431b8fef00820b5402987f90b9d01060288006805f001c3038007010a3fbc028852d0a6600bc399824e805f18ac067863705aa03fc1164007800e0a242cb802f00c6001e020807b01020cdc35f86d1000e193c049839301a713cc43d4093872621f2040c0810a490216009862b0c6a132457f83dd1fce12d2040c0130102010404280cf0c021fe431586d100f6034c2cf85a70c6a3fbc049843d03ae193c255844d0939024e299852d0aba024c43e40d3802623ca042c07b002614b42978053087a049c601805706c502061f58afe80c7004c0314073a0661822031cad71f6615ea030c1691dd901460098ff6806f0cc40394013802600dc8198050806f00dc468805184561b540098049070e169c2cb8051201210b2028c62306f900de35d8012805f167c30440138382181c0e080d30c6e00dc14e82d50faa089429685330e6601440428695010200f40f2803f025a00bc01d803900c6012401680130cd2018470940818382034c31b8037053a0b54042812903f61b3c29685330e66094434a805100920e1c0d685a70b2e10c45c28c1d17b2303c5908b6b022e07c4205880501010a76792808484a3021406981c1006e09420f2c29d03e207945cf429d97be078c5d84251825218dc29685331e4a0b5439981fb0faa1b3c03d824f8ff213b20e0c037010a01241c3863707d20a74214884107ce034406981c105aa04a481f41c18a5a14cc1278aad0381093e14e8049070e0fa44208085025210a406880370b2e18ac2d486310496217a01bc0cf0a5e14c4042811d0f0e0144024802d170a30240238037078a1a6434a8bd9183a07c408b8e13028e3b540aa8b4e8457014402483870852093a069c699010b021446880d281df078c0f08bb2810b021402886971ff201242968b9b098a3072042c0851ff214b424c80ef04a21a5c303822b07b216a431b83230daa1872077c499024e0b3435f8e9b01dd02160428ff900a201241c3852d0d2e27a443f40858d2e3fe402880490a5a02147f984b1098b14dc43f44b19732147c5cb43e980a2093a1ecc0490a5a2c545c886eb17dd0a7636a8040849f01242968fd881df16a42cb83e90961034e7f7808590fa014614e808501a618dc29685330d323e3c1ec82d501de093c02843d9810a007c0c5429d81a604743ec808481df02147ad80d2810b03bc1c980ef010a12641ec40ef81a604a404283e7023a132a067c6bf0081021606980cf023a0f6406980cf023a0e4c09480ef098a0a7402483870c6e165c299869905aa40fc02a8ef300f6021427640cf819e0e4c0678049070e169c2cb842d117a1a8a067c29d01a618ac31a86370c4617ac067869907b201241c386370b2e14cc79284e90b7e0b5403d8ef2819f034c2cb859f053a182409480cf047e0d8a1bec81109d50a7634a80d3853a0a2414e862b0c460df434d8f5f01a6255a1bec29d00920e1c31585a70c6a165c34b818b003e0df42168fe7095e1844116443d8c6e14b4299843c8c23184460b8519181d184631b852d0a6613b421ec07b0d7e1e421bed009053b0a7431a86a307261afc021429d853a) (ReplayFast.packedGroup 6 0x140478432800b01ec02987e51b561d7450e8a1114163f747868a170ac616345074001944a051c0488001143a282c50d8a19123e284c08483f11db2149c2ed82091be900061468435055a1d7410787610ebe1d8c3b2872f0f6e1d3426687f1015e19bc2ed855303921514171856303e215541348113074a0f2c05a8005061e0004079875708b2026415d82f70d021482079c75d0eca1fc41c081090d6902be5468f171515024600f84eb069a1bcc6a081c904b628644978a7101ea28d203ec75d0e1d01d67d9817680bf14cc817831108ba1f72029c6d113ba1ab402989530da6276c02f822d0d5a0da486586791c1201d402f807b0bde27440518e25138a01f4198891880fb18fc0518e25012a1ab403e87eb0f4a1f5c83284ef0ac6389403e87ed0e5624744fe845f041615944fd90191b4a0034303828280eb017c03a90cb0c5a27544e88f3f09de274a03ec63f1d1a363448d4075803e1ab4029885c80bf1ab402990c512a5014e4e786d30eee014c7b8867b015e16d4369807b0cce1fac3c4805f0c02119c786807503fa367c03e83e514320cac20689e480fb279c20689fe80eb0d442da84b707ea130c4e489e71e1210344d488b113fd017e05785b50cce1f940298f7106a219ec369807b0bde1a9c14f83ff00be0fd44e48f09135222c44ff80f310d1017e14f85b50cce1fb43d7853f0fd61e241a885350ada192412a805f02f603f41fb840300ea024408c407588e612241c889ca80bf16d433387eb0f12192402f80751c82040203ac53505e63b740978e590b6a199c3f784cd0a420a7c1a884910ada192412a8435028e076407e885300fa113c1d0816d02de34143a98d191946347466481130716036c03a800280fb100c29a83af093e11242c085330e8a066c03e40fd853e1ed4229849f087a0284048c533054a123c0cb89c480bf024402f845302da03e6454861a80bf14d41fb8cfb10a6017c6c04091868e0edc42984b50959014e12a80af0a6a1b4c2b685b50c9201ec2f786a7099203e411686670fda1fac3f787af0e5e1e24266853f00a619e476481d302f61484048840107ee33ec4298d810722278c27789e081230d4429a8435028e1ed42298fab012205b40b78d170cea3284663839101b607e406184610f021c1c78f80fc83f333f41308603218505ee0bd861b10a6147429a81470f6a114c7d5816f1afe33ac65c838f072200cc14081110e0a1c2471d82bd18c607e42e285c71e3107e609683931a6a14dc6c2860303f21bec6a985751a8d074e33c86a708b218042908e5d082205ec22084450792074c02c838902e5014e05785b5045a199c3f5878900a6119c12b4053815e16d4369822d0cce1fac3c480f909920a7c029861b03fa13a4214826683fb1924272865f08e6122402fc39113ce0f944f24053853e2b5c7d98053024a017a07cc3f5097229f2057c07b138a07f412a86d300f617bc35389d513b603e44eb84010b8204b405783510d921584424809504c62764293866104ca0c044e84265902e192434e84750c820a9408c84810906055c48c833104ca3a32057c4010bde1a9c56a8ec91ee2136430f862d0cbe0c4c1338523046e02ba0fec9d503fa0d447b884ef13a107f6107864903f914ee39f86b28a730cc40cb44bb87ee12ea299c095205e0462297c5d3042604b225dc5d3025911762e9812d042e172a12bc9cb13a23a2c4e741fd88ba218a06aca1d00f712ec2f7807b003e433c2b9877880f70d9c2f787431d92433c2b98eb903fa14e4036822d09d614cc297853b0a92027403d80d504ae13bc518425780f213bc49440d598ba313c12b8c4a80f701ec517808f0b761fb43b48a650412177452f409d92ce13bc4b4405381aa0274029453b8a660d9c75c907d1bae14ea299c5391bd2028c29945498ae617bc8678779045914ee2b9853906ce13ac2f790cf045a3ae43a186070a66186c04e882b054514e61b38eb91d9217bc86782668a670d9c76485ef219e15cc303822d09d620644138ad70c3507f62f790cf0ae607f4116453189de29d2297c1db03b2008482e45238f9e106c3c5435b8d1e0d6c44244298b8e1aa4003842886b71a3c291835a895f1f8c50b435b8d1e21820f1ceed06b612ba0cbc1970d6106061e98e0e816f078c16e80b6823b060408e87708a5b146c46e4529892a03ea033c0cb0e6e11142e280668a4b0b1c08c4463824e1c5a140c11108c507561ef81d50aae172206bc4950a32035a032c1f100c905560ba81731fe209f414081548a470cb4437430b8b660c2a287c8d509e2236a286c01f10c1142e00f8886889b22d4451850f113107d60fa844c898b0f9c26944c3807639e2071c0e3021906de0db81c6897717bc867822c815b007c43e40719d7601c4056413d8b0604f42c844b582d6186a226cf5306a90ef67648f7107790586226896482af085c2cc414f82ae31c40a78c7682af055c0b08cc8896305cc0ba8369015112ae31f8f88821316f408440538bca2062005cdf9001500be029802e8933025482744938b8e04c2247c849065a27121d8ce010762009a23cc5df0025117e2de85bb126d11364ad8953027225c2038c07102590d7e1af8a0a80e70d2c039834c834f21d42878878802b2294436889b034e22ca003c0070029107e003841e856f001c15b4443800e20e221ec0070d21)))) (q (q (ReplayFast.packedGroup 6 0x49c26381f9006641bc08980db02ba1a7c35b819b027e1c0c0c0883503561c2c39d864701761e3414b41ab85a62bc400f823503433a0c1e4419b83d207b40fd84c10c8d05261e987090e0638440c080c11885018626880c7024a018419782bb033603ac0a4827303e9066e26880c71ebd05261eb81a10336050c41f8d6881d703ac093c12504e103ae07580f11fce07e2078c0f102e903ae07584d1059a41bc16981fb03d20aec776815d03f206ac10540eb9b62081c0758127029103ae07580df01c2081c2638db10292088e1e082fe8293057400f814920dd082e62e813f0516344a103c125018e0cba0ffc2d919ed07f668c813f18bd07ee679813f188d07e6616813f1945076631681c083a71aa426d81678c5a059a0e5cc67028635d20d0c1a1185906be1f587ba8357036c16d81130eb21ada0d0c1431965066e6168c4f186e31742d58c5282bf057c06b401390ce21b442b85d70025065e0ff8541205a2d920c4c80308aa06220c6c3e7099619dc2694189892e0eb20c3ca610a262a020bdc5b710dd058614c821121e9055e14e87b08277072c39382be827305e40ba80c7015102062bc8080826b16942ce80cb02a500e601c8532825f00e421441098072055a080c0390761012601c8048810700e404140ff8072401204bc039012d03f601c846e81f300e41be40f580721012079c0391f29035601c8f90816f00e483b40af807222c2050c0391be5027601c902e813300e47c9409180723852047c0391ded01f601c847e80f700e4742405f80721eca026c0391be100f601c818c804f00e40134037806e178c36886a7009a00e40f28095029601ec7c8805f06fe13a401e407b8b8a097c830812c80bf00e404a8221043e052c013404d8072013401b85e31c0e1b4436982af012a1a9c742836303f6062c274888b1112143a026c0370bc6381c776404b8a360b5a01bc6c91d721b4419086d30cf6222c26480370d9218b436885c5008608842d7842f0c363ae47f140378da21a9c02580390826110c110821f006d012e369860708ce19e4364867b0c5a012c2d7822104360e5426f9031111608f44bc404b8da21b2475c8320807702541b184e88073017c025804d030e00e401d807f1019017e01c803b00bd01d62f1812c80bf0aa40b9405386860c8a00cc113016d001e2dd872d0ccd001636886dd0d4e17bc1fb80010a5e171c0038053000a09ac36e800107ee17bc09a86a70a5e12ec14e85c7000e08e400c80750f9e0dec33d805e80eb1a9c00085c7000e0a742f783f70a5e09ac0028237097608e400c823309160f7c3698eaf1806160416a8059056603a2036c88301fe2a4200cc6a70cf20ecc0c4904c800b00041fb85ef026a1a9c25d801900da08e41ad800480db1b7400083f70bde1a9c29785c7000e014e8428037831a13a200cc01f0da6014c44182eb10c100162f7805307ee39c423380010d4e0a7429780410da60bfc01b8409028e10d43628d5900320c6c3bf871f000a145a000c6d1000100de0b68613048d00666ac851d1a0100060008e71014209ac35381fb0b8a382436985ef08d201ec1118025034200dc03690791e8e122c1de8019058901b63ee834d05a900de01b800104ce19e403d801f0002382456a8351105d00de0008e71014209ac35381fb0b8a382436985ef08d2014c7b890cf1f1a1b441a8827b0446068401b834910e60bfc2198161109215842718a19039234f201bce7102da09ac2338095087a03e44454001806e000436880d4800301b42008001084a432a000c03700021b4451c8053126625cc0d5888480db1b4401b8001126628e453a8277110900de029806d055a023c31f813900ea2b541a88037124901d603a805300da023c31f807d055a1ab4084807b0c5a19ec04c83530c3a065a03ad0cb218a0da405180750cf2181c4108ad702ed023e000806d0da628dc49883310416023c3f6872b045e220a03ec72500da042431f807d218a08b203ec053055a25ac49583530a7101b6356807b123e1b4c50d8a0b0212000402985ef0d4e285476c87ed0e5e01b45088f71218a19ec1a8895b041201f40488a190bb63b9a048c6d3020101f6505862508f6284c50785dd081a28642ac8a1680db282c76c87ed0e561ab42778a130802247c505834d0c3a01b44378731045e313410385ff02590006368807b00023dc456a862d00fa285450884ef1e7e284a03ec00115aa18b47b886d300fa299c53e84ef1e7e29ca03ec053055a01f40848001051a18fc03a8091015e02744b540af80a60ab403e810900022b543168f710132024404ec353032d026679f809c80eb028c03a87ac80031b4403d861d00010246368807b0c3900061b486d100f61b4c0b086d300fa0004445407d8da201ec369843280031b4403d86d300a600043ae87650fe20d7c76c86b914b1000608480010da201ec48f829104120a3c03e90e5142101f603d8a0b0da6286c76c87eb0f4a1fb439787e50c7e014c332881d10361a741b48351028e10d425e87d70d0e0e642b182ef035e025403e8a19027612bc507407d8a4e176c0e4856b0f7a09a437683f3200d0006368807b0da6014c00080910a62023c3f28dab00f902460008005892208b2000c6d100f6014c0008a7f0e4a00143f28dab0eba2852002c109145100061b483510da201ec36980530002) (q (ReplayFast.packedGroup 6 0x1ea41c3900111be1f8c46981eb0915024e72d8f3104ea171c1684087887610dc644400b80160e8a041c4ed012d01d635380748097012c32d8d1080cf072c6774065834e221a030c357055a19ac09e4047815617940a9400f8d4a003a01fc467075500e60678136806b18940ec402d8c8a041a014c01f008d00860688086803316b409a401784921bf2007c5d107dd00162e082790c1d000e001800f02fe00145fb8b6d02c61aa435580928023027401c835900f9003e001800f018a22b2007d08d000b000c2238f5900d20314010801f02da05bc794800506da00440018f59018a01a400c802102da111c00f816f000a415c0a385d3014609fc13a827d082e05542e680830052092c16781b501ce005c1e1803f001e00cc0168cf6801f00d40168d0505ba003a016c1411a9a35b46b9851d1aba00b4243403f99660504651402980060064010816d1eb205bc00880a302aa105c13a827f04aa007c0a38447044a09141498029006a00fc6518cbb196e32a428e83cd090e0b34657403f803e0aec01f8cff1a32348467983cd018619c408982cd1a0900fe00f82bb0e02044401f8d2d1aaa05946a8403f806a0a4c00f82bb028e078439a8edb1a6e34cc28e83cd059a121c69740299a5634ec6538cf71a8a35240f380bf00660444808851d0e1208b424881de8023000c7ac80c500d200840b68447003e05bc00290571e520aec0a381bd170e2d4411f82cd17862f7400882dd06da09fc5d740219b6e05fa00cc00300d203147ac8b6d02fe05b40b78019000b0014258401980062db40bf816d199205bc64b81110066111c00f8f29028e3d641b6875b1b5209fc20b815519aa1c0466885cd19ce020c67681e101b21474808822d0e12094a008c111017e07b417887510eaa1c0c38a80fb0652060a001c003002200640938cc9003e13441668cd9022e0b4c66681e9186e02e415d814703061c543aa87d305ed004600c8b6d0022201c64b80330006049c664801f09a20b3466c811705a633340f48c37017200a428d851d19de33b43288045023a02f436484db19ce33a440a837509360f143ba40118032049c6648003003e13441668cd9022e0b4c66681e9186e02e415d814719ca004417887550e2a060c6648b6d0a3605d467780dd02460112008c2db1fce325a007c9d3139a14244ef4003851600647768c97186e3324268803f05760b4c1668ccd19b2018400180110c8e08a40078ce504fe1bfa008c2730fa1000e030801909a200fc1668cd905a633340f482bb19922db47768c97186e000c6768021002233bc022806519aa032413980a5003a1c72032c1e901720444019802904521dbc00783c707aa33946748cf104fe128c0ea40218032000c03084d1007e0b3466c82d3199a33247768c97022200cc16d8ce504fe019400e80211e1e0292032c01919da332461b80290e3a3a9c3238cf104520f542c5400380c20064268803f059a33641698ccd03d23bb464b80cb088a426400182db19ca09fc052801d03b63e7479e87948007325c2228ce90936032c21a8c37199202e40888011000633bc1e58129035e33c2030c01909a200fc1668cd905a6333415d8c3719922db47768c97022200cc66882dd00c233bc022806500ce33b4222888919d2126c0ad80fa80cf019c1e183c7079a33a467384a306f636bc075406783d202e414d40658326325c16e81e9199202e4088803300ce33b403283c7079a33a467384a31d01019e5b683e70619018664b8cd105ba07a461b8cc90172044401980290022019c6768d9504aa164c38c86df07860182033c19303d20f4c032c13b0ad209543e88cd4802330dc66480b9192e04440198029086a0044674844519da22240a4852880c32db4186403f81da036400c8c37199202e47768f251112325c664811119de146c24a8e3d0399006606384d1098e00641668e9701c2037c11140198176031c83780190542046c030880703f2036c26888890182125407b88350e12019c116803f00ca04fa01fc3db007d019e40384ad07b6111424882a10236131c1868147003e05bc16981f9095a11f40fd80db01ee1534385872701e2073c03381fe8177031c00c82a100c2201c06080bb106a035c256867d088a37646ed853c81af031c3168061100e006415080bb018220d426d86c908ce127205dc0c700c2201c0fc80db20de0064150811b1112030424a80f7106a1c2438687370eda04fc15a80658236108428d86070c0200a469480bb00c903060fc888901ad006606384c7025201140c68018817b0f9c251803f807e1cda00cc0c7098e01140948019027e128c1ee84ca8033031c030880703f241bc24d883509a204740fe83cd005a044c06d80330182310c1d480bd003207fc0cd87c081830f34016811301b600cc26880c103be006438481ff0336404209fcd1d027e31820adc76b0e1503c612a827f02b607fa075c129099d031e03080c7024a0652030cfe700c203ac093815d03f2036c34f80f1054204540d5906f03021adc62187030e220bd414a8421030602ec0608605106906ae0fb822681e303ac0308127098e011434580f1059a07dc18240f181d6018409384c703f21a7c078864720de16ac15d8f2481e309cc3c7824101e20b420c0c0eb00c2049c837819b03f2036c0ae869f0d6e1c0c0898033030220d430380eb00c2) (ReplayFast.packedGroup 6 0x1b4405d400f801e008c008800f0c4e18bc31c86a503c50046368800f0022008e042850c80230044007818b06de032c19e80070072330a008c21500a5003e368800f0022003c1a286a5000e270427381eb0372055a008c0070615003e1a289c10ba21a9436a800f1e520134096858f042e084c3688011072608cc20f87b900620acc0808ff12012377a008c9c1000e0044011846709cd008e0078011068e1a942e8804d025a084c10b858f1e521b441b686d50202040c1598175068a2b5c7d98ecf1d22348c31e40118d4a1744007804d025a085c2c78f290da20db40089031051205da008c6a50ba2003c026812d0426085c2c78f290da21b541a28041002219f41b680770272129c254802310fa15f40258169010d008e1b68077000e011a008c6a50ba2003c026812d0426085c03e858f1e521b441b680770daa0d1404a80070022046401183e1076a011e02e8055008e185c3c281c9143101362d28f29001e0d1435286d104a20f641e4803f0bf20db43e38ff1201205da007cf290b461b544e08345018e19ec05580bd07ee013420c8427020617c41b6800f1a4605c2063c9c1000e031c00386a5068a270400883f909cd031e1fe84e6817b270427380078daa02f41838006817b035c04280bd018e283427e8456817b02f406940d78da20b9a069c6d51116031c368846481a313fc15540cf89ae03d2065c08502f9031e84c86bf1fce031c0c586d1000a02dc1b7802e818f1b54063800791161b4400340c7810a02f62868341016d021e0438c8b087e35da05ac353055a083c372874f04d2379c17082e3016a07b437340b9810a0d0405c4085810a1b4436a8a9314fa0aec441801f0179031627a850114ed02fe0c384fb0a0229aa056c3350001021636880ad010a0aec05f801f0183034c43e40ad8576142c05f4085857602fc00f80ad010a373c35f80b6815b02b415d80bf003e221c05f82bb003e13e443c40ad857602b405fc67f11161b4416080bd8a02001205cc50d000900b63d287410d0a41a401640b182e636a411540ab856217340d982d503ee1262051c25d04b102760178004812f0254292408f872e146412140758316007c305818b003e0abc1448dcb016e3ecc35e83231e5216bc11084e71fc610b436a8499032e0c243dc4065880e009a02ecccf1a7e050c624405594fa1414225404788d61fcc50084f113dd011627b84ef111d00fe2fa85fb025900c616a8205093100863558e8301960b2c023401980320abc7608019008a0a240108097055e02dc19182211f4600c200cc0190d923b8a00cc0b700320d9c7714019855e00642ce832280331aac04a82af023200dc01080e1090a41841c18075003217640744019a192006481e4021855e0254010867b011d008615783230042086c1b98ee280430abc2598095044216740108289007d00c601884e6807f1b5c36184e71fce00c601f81728043011404a802105f61b4c01886010e8d00c60228021024a1b540188467010500c601082fb01ce0abc16a8045006206cc2fb80f90bb100c6300812500b21aac2fe85d9012e110c20d821f1de5008636a867f008a0abc04a82bb017201740ee809d05f206dc2bf80a305aa1d1c73481b50da617dc7d18eeb0442086c02a848b077e40c401880ab00420a2421180970162106c18f83510de202f403283970c3210ac17b86830eae05140d48e1102820f3a05ec96d122a25d44b9896f0b723cba055c0b905f2011404a857f0e8e0abc04e805509161b4c24e405581720be402280950afe1d1c3698f7700ba015436a84711e7e02aa05dc329083902e61578095017219dc04740b98da603f436a8045016e02ae2758289012d011609480450989028e0fb81f305a9011634586ab00890276100873c805305ec4434007934a0f8c4d2800709f21b1a003c9a509fa363c32a400591ba001c00288d90da602aa002c00711ba001405e88da800b00a400280a321c900a600386d308ca2372003c00511a6237405188e511c63b643f6877b11ae16ec04e88d5081e1fbc266865308b6148405c80070722237c1c683870fd61e943a087890c92202c40485c101761fa434383a70ac607c480085471c2602540d280290586231205dc8e30cca231a04ec00511a6235c003839111be238c04e88d9017e19847ee88e0813b02ec46e84ef013a236a05fc8e311ba028c00288d311ca3b643f587a511ae1fa42b180bb000e0e4446f83870ca6027480088db012a11dc2c288c48177028c36b4007800a234c46e80a311ca238c76c87eb0f12194c46b8649000e1ea424488d511b211dc87288da8147237405188d90da202ae27c88e6814702ac6c780a281571b4447384f311b5001605f88dd08ca02ec6c780bb07f602ac35585e508ce124c19c8e710f62001413340bf81760fec18088dd017602fc46a84f711b102fe369809c817702ec36980c111b502ee05d88d711b602ac05f80c187da239a05fc8dd11c600dc46285e30cf6190c23b86a11dfe1b34463814d117e0d44153907111c213c47c688d4817b13cc36988e68177237446d84ef11b102ae05588cf11ae1b4c24640ab91ae02ac472864911ce233c4168587118d02ae36a83788147235436888e709fa237204ec6d108021aa447188e50c7e235c6c788d9064a198c270812f0c4a22e446e85bd1dde12ac3f585630f12))) (q (ReplayFast.packedGroup 6 0x10c15b81d70dd20582021c43517ee307c5e1836f15f207bc0a3809b166d00f6369802710ba15dc01e821100863c341f4855e80870614369802710ba15dc01e80ef11220f6c10885c70bce010a022c6d3110d010e3548e2104a20adc07a80170ff900f63698033110e0104437806110c5009e0198027044a19fc4378863007a0cb402985df0cd638143ff80b5038a07247348880807b1d743b287f10ffe3c1c702889c804f00a44378041004e00f4436847910ad00f63ae87650ffe38144434027804e010c01e85df1b5900b601084dc804b19cc4458025005a0114016804f004900b602f8025005a01aa02fc02500be12f4339867b00da01bc035857306ce02b4046801d0992319c27b84ef09a901be0128045009d01b6012806d009e01b401280458ae602b4022406d804a01ac01b801e80d713ec002405f804a19cc02f8573015a29cc2818a4880bf19cc01288e30a0e29cc36480f2809f13ec42a402d86ce3ae400f4025804a19ec53040258cf618bc0128f1312cd0096012867b009e249c2de867314ce18fc33c8a6513a2187c104805f064e3a343f687eb0e561edc2a98f830ac6298c2e09019005a06944cf8231006e28bc03c887880bf19ec4e8867914ca072412a804f124e009431786c9063a0e5402f80050ae602b452f84f1147d017e1ae8d3f067621e2027c0250cf619cc533867914ca2744317861f009e259c2e3805f0d923b1202fc327067e267c43c8ee10fd614ac0168a62809f19ec35383651d7221e400f8e2502fe0932012c67b0049006e001814e8017002c17d868d0d5206b200ac36f06720dca007c047008212fa005c9590016006c007806b01320bf423d848317920d4431c90590ae6007c19380390a1a217400a909909ba101c30a401588f6135c17684930baa178402f864b0d661fb43f287b71b16013c00a406b80361aa404883c0800f001c37c4069800e18a201dc00700750196003835a80bf001c226405d800e01ca02dc00700d90126003804880af001c4544055800e0b7a029c0070ff501360038bf28097001c36b4047800e0d32021c00710b500f6003886a8067001c442402b800e13a2013c007116900960038a688043001c276401d800e13aa007c6930d1a1aa400d800b003a0c5c18c800f000a062c003834f00fe0084276824f0d960bb4068402189ba426420382fd014d0076079801b800e0d2c0054017800e0d2a005c0b70d521a3400586930295002e00d82fd00421a5c01285e70816002c00e801706c2022a00bc0270016009400d803d0ffa102c2f380210102074414281c303ee067c00b4027804a179c4bb80210da61aa41b787a7004e17fc02f83770161009e005801b004a102c2f380210d2e1f9c82080810386005c31c84e0802f001c369868d0d261a6418c81a31eba04ac041400b800e006c012840b0bce0d6c4bb80210da61aa4346869705720f0400584810086150c013812d041a17fc00b836f0f4e027c7108287030a3e9200bce23013e01a419e8016804b001c00d835b12ee008436986a90d1a1a4c34c86970cfe0db403b8d651ad6359c1e9803d1a96030c0f7802505720f0418c8481086232c40198115008e097c8208081073a06ec0158d60808f17942f0864d1c4234fc6b1854f106e15ba012cd6b1aca25dc17e8025003a011c02585e50bc202a476883bb190a34fc0518d6308721e72025c25f0102022c1ce81c3002d011e2e38463049500f64bb82fd01fd006e17e80210d2e1ee4100801b007a084c099401b800e008434b87b91d360484087897700be16bc2d2835b0da61aa434c84830782011c1b680770f8a006c6b28d6719b6341c11282330a3e1bd462a40478b5e1674136826f003605c446e833d1aca15446b3403d84020bf435482b9078212040848027043a0a8a010c03d0bee17f4025804d0042011c0a386930d1a1aa40298431025a181c36986990d2e0154241848100ae06640ce8219073e0ee41b680771ac235ac6b38cb11a7e336c6b1854f01b6062202bc109004e06ec10e806b038e0e7c1b68077002d015602684e0807b17dc2fe804d0d5204b4110821f0079011e00380468043001c2fe85f7009a0084023c35b02620ba2010c6990da6063c010833d06de359c68380470a59008600380530da6063c349868d0d5210c42fe85f7009a04b430382e502620b2c110821f004206ec1b98515038e2ad4051802709020f04152801b1176230445b86591185014e180804d809610041fd82fd08e1012e34686d30d320f6c7c3869900ae016c23680070322020a023c1471dda00ba021c38509060192020c0070c3900e6003834e80633bb40a84023800e28441998a688033001c021400f82420412003c6d10072051c17380410cfe001c44584f3001e02e4252400f806200e400f80950b861b0c00782e7008219fc44584fd000e156c30680bb09e6008c02384a50032079404784a304d6139a023c0310072007c011800f000e1a9431c862d0ca20c442738fe7011e05cc0ba8019088609f403787dc8073115c00380c50009008e1738041004600c40c5801f007219fc44580070361008e020804700460102023c67f09e6222a011c3150045010602086d50da22a4a01cc0390061010636a8a7d000e0f4201cc34100e900c63688887000e0302011c00713a500460ba809c801f1b54007888b000e) (q (ReplayFast.packedGroup 5 0x104004400d803e02541638337009500060068003003e08b47d18179001e0004144811f0066049404a805d06da1b240e040019f461f6411681251bae019c1448001093a0094013805b097a008a013cce11966057c6b940019e6617c4000804a801f000c0928dd7001a1b4c14485110939003600f809503a5002e116804b00161aa400680d5007e3ddc02a400d801e09441b64005801a21e443e84f900090036006804d10f5003643e84f3000b00140068050800b221c43e80170ef2221c00b887b10fa08ec27a80048043012c00bc0170025006e3168054802f005c01286d31116015423d86d3073613dc3634017825e000200ac62d0031004e7768013000a062c01588888027005c270847b0db2004c05b801703160014008802d00360052009c0170316001403f84e108f6137435480130042009a00bc04d006e062c01c80350802168c2cd86a9000a004403f817f0f2e01c401d8049002e3c4c02587e70166135c30d822c802f16bc2cd80170e96011a01dc063016e3c1402040398316100401b804d000a01fc3898e7e806b10047418034806f00dc0728054806f0134086403587f6176400287f500fe01340854033804a012a018c5ad0051005e00b8033006200140328db100c500ce018818a801b00340094031803e1434032886f002600cc862885d0062218a019c01f006621bc28688870efa218a018c0330c9614ea006c6770019006e365824f003600e2017c633006900a604b87de804300640a3802b0906015c010810d005d00860a38021003218cc01583fb06d600842e98046804f018c776828b013a009c06482750126029402c8ae8804f05fc193828b0052001c1cb802700d200c402085f10b2a092401082c902b20dc424a803b004500c605b802a80530a2c193817f09a1009e1458eed02fe0c0a012c0250f95007602381e50071004e0098878803702540a386ab055e062c00d802b004e00744448451004a038c0a7802503161aac19b807b0942068430d401d828e062c00e40278056051c43e801d800600c200dc01d009a051c0c5801b006e02fa00dc0210035007643e850110fa221c2f484fb10f1004e009888709f221f2009c6d300a1003643e86d3001a004c43684fd10c9004e3698033007a0034009802910fa21bc022877d003a21843fb871b0dc23af443f40138052004c437401d9bfa13f444a400d807a00cc369802910de0034009c04100260184443400d807a1b4c013887d0086180408f86d3004e00f402186950c02217410883e90532179c43e829d037e00741b785f3001a058404480cd0c35010e42e821107d20a642e382250bce00a4077848b003a) (ReplayFast.packedGroup 3 0x280130006000400380190c66080a003c0150001000e004801b003e00240508017000600040038095015e17ac0678fa3002200847bb86010015002601580008007000401581251bae0a2400f80950002005c00180cf0fce1a2402540038d52059c27040018002402400180128003004c000800380061972000c1250006007c6eb8001005e002433b800d05a6007404b85ad21e9003600f8125005e19dc0f2800f00820032007c03121e5003633b8125003e02545f681c0801304947d9802f1bae007c0a38f41001a0f5c02586a70bc608ec33d90c51d9600a420a835502d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22749 : (runProg 6 (evenMask 217) (s22749,get4 s22749 0) p22749).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h32 h46 h47 h64 h74 h77 h78 h91 h96 h106 h111 h112 h120 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s22749 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1013 68),(R Z5487 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1911 117),(R Z6614 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u128 (R u120 Z2902 120) 128)⟩,⟨⟨Z254,(R (R (R Z4833 u32 32) u78 78) u96 96),Z254,Z254⟩,⟨Z1175,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1175,Z1175⟩,⟨(R u121 Z2126 121),Z6972,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3072⟩,⟨⟨Z526,(R Z5022 u112 112),Z526,Z526⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5852 u112 112),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨(R u47 Z2411 47),Z7434,(R u47 Z2411 47),(R u47 Z2411 47)⟩,Z3388⟩,⟨⟨Z780,Z5267,Z780,Z780⟩,⟨(R u65 Z1698 65),Z6326,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2716,(R Z7808 u46 46),Z2716,Z2716⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4421 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),Z5534,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1966,Z6716,Z1966,Z1966⟩,(R u121 Z2931 121)⟩,⟨⟨Z322,(R (R Z4869 u78 78) u112 112),Z322,Z322⟩,⟨(R u120 Z1224 120),(R Z5680 u112 112),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2219,Z7197,Z2219,Z2219⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z5115 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u77 77),(R Z6014 u46 46),(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7475 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3500⟩,⟨⟨(R u65 Z854 65),(R (R Z5344 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1763 u66 66) u106 106),Z6410,(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u117 Z2743 117),Z3741⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4467 u32 32) u96 96),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1117,(R (R Z5600 u32 32) u96 96),Z1117,Z1117⟩,⟨Z2004,Z6788,Z2004,Z2004⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z352 4),Z4931,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1311 u10 10),Z5740,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2264,(R Z7297 u77 77),Z2264,Z2264⟩,Z3203⟩,⟨⟨Z655,(R Z5158 u112 112),Z655,Z655⟩,⟨Z1533,Z6186,Z1533,Z1533⟩,⟨Z2602,(R Z7593 u46 46),Z2602,Z2602⟩,Z3566⟩,⟨⟨(R Z915 u66 66),Z5405,(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1817,(R Z6478 u46 46),Z1817,Z1817⟩,(R u120 (R u117 Z2780 117) 120),Z3809⟩⟩,⟨⟨⟨Z175,(R (R (R Z4786 u32 32) u78 78) u96 96),Z175,Z175⟩,⟨Z1150,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1150,Z1150⟩,⟨(R Z2053 u56 56),(R Z6865 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R (R Z4986 u32 32) u96 96),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1363,(R Z5800 u112 112),Z1363,Z1363⟩,⟨(R (R Z2347 u77 77) u111 111),(R (R Z7358 u46 46) u77 77),(R (R Z2347 u77 77) u111 111),(R (R Z2347 u77 77) u111 111)⟩,Z3331⟩,⟨⟨(R u47 Z720 47),Z5227,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1572,(R Z6258 u77 77),Z1572,Z1572⟩,⟨Z2665,Z7733,Z2665,Z2665⟩,Z3594⟩,⟨⟨(R u4 Z976 4),(R Z5445 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1857 68),Z6534,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u120 (R u117 Z2833 117) 120),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4069 u32 32) u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1027 53),(R Z5498 u91 91),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1924,(R Z6638 u46 46),Z1924,Z1924⟩,(R u120 Z2908 120)⟩,⟨⟨(R (R Z276 u66 66) u78 78),(R Z4843 u78 78),(R (R Z276 u66 66) u78 78),(R (R Z276 u66 66) u78 78)⟩,⟨Z1179,(R (R Z5642 u32 32) u96 96),Z1179,Z1179⟩,⟨(R Z2157 u46 46),Z7002,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u128 Z3083 128)⟩,⟨⟨(R Z543 u91 91),Z5035,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1450,(R Z5966 u77 77),Z1450,Z1450⟩,⟨(R u47 Z2415 47),Z7447,(R u47 Z2415 47),(R u47 Z2415 47)⟩,Z3427⟩,⟨⟨(R (R Z806 u78 78) u112 112),Z5291,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨Z1718,Z6342,Z1718,Z1718⟩,(R u53 Z2726 53),Z3710⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1088,Z5574,Z1088,Z1088⟩,⟨Z1971,Z6751,Z1971,Z1971⟩,(R u121 Z2935 121)⟩,⟨⟨Z330,(R Z4882 u78 78),Z330,Z330⟩,⟨(R u57 Z1242 57),(R Z5692 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2235,(R Z7234 u46 46),Z2235,Z2235⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u74 (R u68 Z587 68) 74),(R (R Z5119 u32 32) u96 96),(R u74 (R u68 Z587 68) 74),(R u74 (R u68 Z587 68) 74)⟩,⟨Z1505,(R Z6038 u77 77),Z1505,Z1505⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7484 u46 46),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3527⟩,⟨⟨Z877,(R (R Z5349 u32 32) u96 96),Z877,Z877⟩,⟨Z1787,Z6426,Z1787,Z1787⟩,(R u117 Z2748 117),Z3763⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4593 u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1123,(R (R Z5605 u32 32) u96 96),Z1123,Z1123⟩,⟨Z2016,Z6809,Z2016,Z2016⟩,(R u57 Z2952 57)⟩,⟨⟨(R u68 Z366 68),(R Z4955 u91 91),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u74 Z1322 74),(R Z5763 u106 106),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z7303 u46 46) u77 77),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u128 Z3244 128)⟩,⟨⟨Z706,(R Z5175 u112 112),Z706,Z706⟩,⟨(R Z1548 u96 96),Z6206,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2610,(R Z7619 u46 46),Z2610,Z2610⟩,Z3572⟩,⟨⟨Z935,(R Z5428 u91 91),Z935,Z935⟩,⟨(R u4 Z1827 4),Z6497,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2784 117),Z3835⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4810 u78 78) u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1155,(R (R Z5623 u32 32) u96 96),Z1155,Z1155⟩,⟨Z2060,(R Z6879 u46 46),Z2060,Z2060⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R (R u74 (R Z488 u66 66) 74) u78 78) u106 106),Z4997,(R (R (R u74 (R Z488 u66 66) 74) u78 78) u106 106),(R (R (R u74 (R Z488 u66 66) 74) u78 78) u106 106)⟩,⟨Z1397,Z5808,Z1397,Z1397⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R Z7379 u46 46) u77 77),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3351⟩,⟨⟨Z736,(R (R Z5239 u32 32) u96 96),Z736,Z736⟩,⟨Z1599,(R Z6274 u77 77),Z1599,Z1599⟩,⟨Z2670,(R Z7737 u46 46),Z2670,Z2670⟩,Z3601⟩,⟨⟨(R u4 Z984 4),(R Z5456 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1863 68),Z6550,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2843 117),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4204 u32 32) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1053 117),(R (R Z5512 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1949 u46 46),(R Z6660 u46 46),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u57 Z2918 57)⟩,⟨⟨Z281,(R (R Z4852 u78 78) u112 112),Z281,Z281⟩,⟨Z1185,(R (R Z5650 u32 32) u96 96),Z1185,Z1185⟩,⟨Z2189,(R Z7175 u77 77),Z2189,Z2189⟩,(R u128 Z3090 128)⟩,⟨⟨(R u4 Z551 4),Z5049,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1471,Z5982,Z1471,Z1471⟩,⟨(R u47 Z2419 47),Z7456,(R u47 Z2419 47),(R u47 Z2419 47)⟩,Z3469⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z5314 u32 32) u91 91) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨Z1729,Z6362,Z1729,Z1729⟩,(R u53 Z2735 53),Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1101,(R (R Z5590 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1975,(R Z6768 u77 77),Z1975,Z1975⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z335 4),(R (R Z4888 u78 78) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1270 121),(R Z5718 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2239,Z7248,Z2239,Z2239⟩,(R Z3180 u64 64)⟩,⟨⟨Z602,(R (R Z5124 u32 32) u96 96),Z602,Z602⟩,⟨Z1509,Z6054,Z1509,Z1509⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7522,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3543⟩,⟨⟨Z888,Z5382,Z888,Z888⟩,⟨Z1802,Z6442,Z1802,Z1802⟩,(R u117 Z2752 117),Z3782⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4612,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1127,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1127,Z1127⟩,⟨Z2026,Z6829,Z2026,Z2026⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z373 68),Z4968,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u74 Z1330 74),(R (R Z5772 u106 106) u112 112),(R u74 Z1330 74),(R u74 Z1330 74)⟩,⟨(R Z2293 u112 112),(R (R Z7328 u46 46) u77 77),(R Z2293 u112 112),(R Z2293 u112 112)⟩,(R u128 (R u120 Z3292 120) 128)⟩,⟨⟨Z710,Z5202,Z710,Z710⟩,⟨Z1553,(R Z6220 u46 46),Z1553,Z1553⟩,⟨Z2634,(R Z7663 u46 46),Z2634,Z2634⟩,Z3581⟩,⟨⟨Z956,(R (R (R Z5434 u32 32) u91 91) u96 96),Z956,Z956⟩,⟨(R u4 Z1834 4),Z6510,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2788 117),Z3854⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z4815 u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R Z5627 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2078 u112 112),(R (R Z6928 u46 46) u77 77),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3015 57)⟩,⟨⟨Z493,(R Z5005 u112 112),Z493,Z493⟩,⟨(R Z1415 u32 32),Z5825,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u47 Z2403 47),(R (R Z7393 u46 46) u77 77),(R u47 Z2403 47),(R u47 Z2403 47)⟩,Z3357⟩,⟨⟨(R Z752 u77 77),(R (R Z5244 u32 32) u96 96),(R Z752 u77 77),(R Z752 u77 77)⟩,⟨(R Z1603 u96 96),Z6294,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R Z2692 u56 56),Z7754,(R Z2692 u56 56),(R Z2692 u56 56)⟩,Z3635⟩,⟨⟨(R u4 Z990 4),(R (R (R Z5466 u91 91) u106 106) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1879 53),Z6578,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2847 117),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4352 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1062 117),(R (R Z5516 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1959,(R Z6676 u46 46),Z1959,Z1959⟩,(R u57 Z2927 57)⟩,⟨⟨Z303,(R Z4857 u78 78),Z303,Z303⟩,⟨(R u120 Z1212 120),Z5658,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2204,Z7189,Z2204,Z2204⟩,(R u128 Z3097 128)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1475,Z5998,Z1475,Z1475⟩,⟨(R u47 Z2459 47),(R Z7464 u46 46),(R u47 Z2459 47),(R u47 Z2459 47)⟩,Z3486⟩,⟨⟨(R u65 Z843 65),(R (R Z5340 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1750,Z6382,Z1750,Z1750⟩,(R u117 Z2739 117),Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4457 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1110,(R (R Z5596 u32 32) u96 96),Z1110,Z1110⟩,⟨Z1984,(R Z6777 u77 77),Z1984,Z1984⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z345 4),(R (R Z4908 u32 32) u96 96),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1282 u91 91),Z5731,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2243,Z7278,Z2243,Z2243⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨Z618,Z5135,Z618,Z618⟩,⟨Z1519,Z6094,Z1519,Z1519⟩,⟨Z2581,Z7568,Z2581,Z2581⟩,Z3548⟩,⟨⟨Z908,Z5396,Z908,Z908⟩,⟨Z1813,Z6462,Z1813,Z1813⟩,(R u53 Z2760 53),Z3794⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4755 u32 32) u78 78) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1135,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1135,Z1135⟩,⟨Z2030,Z6843,Z2030,Z2030⟩,(R u121 Z2979 121)⟩,⟨⟨Z387,(R (R Z4982 u32 32) u96 96),Z387,Z387⟩,⟨Z1346,(R Z5789 u112 112),Z1346,Z1346⟩,⟨(R Z2342 u111 111),(R (R Z7349 u46 46) u77 77),(R Z2342 u111 111),(R Z2342 u111 111)⟩,Z3319⟩,⟨⟨(R u47 Z715 47),(R Z5217 u91 91),(R u47 Z715 47),(R u47 Z715 47)⟩,⟨Z1568,(R Z6242 u77 77),Z1568,Z1568⟩,⟨Z2658,Z7691,Z2658,Z2658⟩,Z3586⟩,⟨⟨(R Z968 u91 91),(R (R (R Z5438 u32 32) u91 91) u96 96),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1848 68),(R Z6518 u46 46),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2818 53),Z3861⟩⟩,⟨⟨⟨Z248,(R (R (R Z4829 u32 32) u78 78) u96 96),Z248,Z248⟩,⟨Z1165,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1165,Z1165⟩,⟨(R u57 Z2095 57),Z6944,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3036 121)⟩,⟨⟨Z517,(R Z5012 u106 106),Z517,Z517⟩,⟨Z1435,(R Z5840 u112 112),Z1435,Z1435⟩,⟨(R u47 Z2407 47),Z7421,(R u47 Z2407 47),(R u47 Z2407 47)⟩,Z3376⟩,⟨⟨(R (R Z757 u77 77) u111 111),Z5259,(R (R Z757 u77 77) u111 111),(R (R Z757 u77 77) u111 111)⟩,⟨(R u1 Z1674 1),Z6310,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u120 Z2703 120),Z7782,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3651⟩,⟨⟨(R u68 Z1006 68),(R (R Z5481 u91 91) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1903 117),Z6594,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u128 (R u120 Z2894 120) 128),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1015 68),(R (R Z5491 u91 91) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1913 117),Z6622,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u128 (R u120 Z2903 120) 128)⟩,⟨⟨Z264,(R (R (R Z4835 u32 32) u78 78) u96 96),Z264,Z264⟩,⟨Z1176,(R (R Z5638 u32 32) u96 96),Z1176,Z1176⟩,⟨(R u121 Z2128 121),(R Z6978 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3073 u64 64)⟩,⟨⟨Z532,Z5026,Z532,Z532⟩,⟨(R (R Z1445 u91 91) u96 96),Z5903,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u47 Z2412 47),Z7439,(R u47 Z2412 47),(R u47 Z2412 47)⟩,Z3422⟩,⟨⟨(R Z783 u32 32),Z5277,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u65 Z1700 65),Z6330,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2721 53),(R Z7833 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4424 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,(R (R Z5544 u106 106) u112 112),Z1070,Z1070⟩,⟨Z1968,Z6719,Z1968,Z1968⟩,(R u121 Z2932 121)⟩,⟨⟨Z327,(R Z4874 u78 78),Z327,Z327⟩,⟨(R Z1229 u96 96),Z5682,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2223,(R Z7198 u46 46),Z2223,Z2223⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5116 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u77 77),(R Z6016 u46 46),(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨Z2507,Z7477,Z2507,Z2507⟩,Z3501⟩,⟨⟨Z859,(R (R (R Z5345 u32 32) u96 96) u112 112),Z859,Z859⟩,⟨(R (R Z1764 u66 66) u106 106),Z6414,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 Z2744 117),Z3750⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4468 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1118,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1118,Z1118⟩,⟨Z2007,(R Z6789 u46 46),Z2007,Z2007⟩,(R u57 Z2949 57)⟩,⟨⟨(R u4 Z353 4),Z4935,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1313 u10 10),Z5744,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2267,(R Z7298 u77 77),Z2267,Z2267⟩,Z3209⟩,⟨⟨Z660,Z5164,Z660,Z660⟩,⟨Z1535,Z6190,Z1535,Z1535⟩,⟨Z2607,(R Z7601 u46 46),Z2607,Z2607⟩,Z3568⟩,⟨⟨(R Z916 u66 66),Z5407,(R Z916 u66 66),(R Z916 u66 66)⟩,⟨Z1818,(R Z6480 u46 46),Z1818,Z1818⟩,(R u120 (R u117 Z2781 117) 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R Z5619 u32 32) u96 96),Z1151,Z1151⟩,⟨(R Z2054 u56 56),Z6869,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4988 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1367,(R Z5801 u112 112),Z1367,Z1367⟩,⟨Z2382,(R Z7360 u77 77),Z2382,Z2382⟩,Z3337⟩,⟨⟨(R u47 Z721 47),Z5234,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1593,(R Z6262 u77 77),Z1593,Z1593⟩,⟨Z2666,Z7734,Z2666,Z2666⟩,Z3595⟩,⟨⟨(R u4 Z978 4),(R Z5446 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1859 68),Z6538,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u120 (R u117 Z2834 117) 120),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4071 u32 32) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1032 53),(R (R Z5509 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1937,Z6646,Z1937,Z1937⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z277 u66 66),(R Z4844 u78 78),(R Z277 u66 66),(R Z277 u66 66)⟩,⟨Z1180,(R (R Z5644 u32 32) u96 96),Z1180,Z1180⟩,⟨(R (R Z2159 u10 10) u46 46),Z7003,(R (R Z2159 u10 10) u46 46),(R (R Z2159 u10 10) u46 46)⟩,(R u128 Z3084 128)⟩,⟨⟨(R Z544 u91 91),(R Z5041 u112 112),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1453,Z5970,Z1453,Z1453⟩,⟨(R u47 Z2416 47),Z7448,(R u47 Z2416 47),(R u47 Z2416 47)⟩,Z3428⟩,⟨⟨(R (R (R Z807 u78 78) u96 96) u112 112),(R Z5296 u112 112),(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨Z1720,Z6350,Z1720,Z1720⟩,(R u53 Z2729 53),Z3712⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4433 u32 32) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1093,(R (R Z5587 u32 32) u96 96),Z1093,Z1093⟩,⟨Z1972,Z6755,Z1972,Z1972⟩,(R u121 Z2936 121)⟩,⟨⟨Z332,(R (R Z4883 u78 78) u112 112),Z332,Z332⟩,⟨(R u57 Z1244 57),Z5695,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2236 u111 111),Z7238,(R Z2236 u111 111),(R Z2236 u111 111)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z589 68),(R (R (R Z5120 u32 32) u96 96) u112 112),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1506,Z6042,Z1506,Z1506⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7497 u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3531⟩,⟨⟨Z882,(R (R Z5350 u32 32) u96 96),Z882,Z882⟩,⟨Z1788,Z6430,Z1788,Z1788⟩,(R u117 Z2749 117),Z3776⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4596 u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1124,(R (R Z5606 u32 32) u96 96),Z1124,Z1124⟩,⟨Z2022,(R Z6814 u46 46),Z2022,Z2022⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z367 68),(R Z4960 u91 91),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,(R (R Z5768 u106 106) u112 112),Z1325,Z1325⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7305 u77 77),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u128 Z3246 128)⟩,⟨⟨Z707,(R Z5176 u112 112),Z707,Z707⟩,⟨(R (R Z1549 u78 78) u96 96),Z6210,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2611,Z7643,Z2611,Z2611⟩,Z3574⟩,⟨⟨Z938,(R (R (R Z5431 u32 32) u91 91) u96 96),Z938,Z938⟩,⟨(R u4 Z1828 4),Z6498,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u117 Z2785 117),Z3837⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4811 u78 78) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1156,(R (R Z5624 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u120 Z2066 120),(R Z6901 u77 77),(R u120 Z2066 120),(R u120 Z2066 120)⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R u74 (R Z490 u66 66) 74) u106 106),Z5001,(R (R u74 (R Z490 u66 66) 74) u106 106),(R (R u74 (R Z490 u66 66) 74) u106 106)⟩,⟨Z1398,Z5816,Z1398,Z1398⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z7383 u77 77),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3352⟩,⟨⟨Z737,(R (R (R Z5240 u32 32) u96 96) u112 112),Z737,Z737⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z6278 u46 46) u77 77),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2674,Z7739,Z2674,Z2674⟩,Z3602⟩,⟨⟨(R u4 Z986 4),(R (R Z5457 u91 91) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1864 68),(R Z6554 u46 46),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2844 117),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4261 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1056 117),(R (R Z5513 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1952,Z6666,Z1952,Z1952⟩,(R u57 Z2920 57)⟩,⟨⟨Z291,(R Z4853 u78 78),Z291,Z291⟩,⟨(R Z1203 u32 32),(R (R Z5651 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u47 Z2194 47),(R Z7178 u77 77),(R u47 Z2194 47),(R u47 Z2194 47)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u4 Z554 4),Z5056,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1472,Z5986,Z1472,Z1472⟩,⟨(R u47 Z2420 47),(R Z7457 u46 46),(R u47 Z2420 47),(R u47 Z2420 47)⟩,Z3470⟩,⟨⟨(R u1 Z814 1),(R (R Z5320 u91 91) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1734,Z6370,Z1734,Z1734⟩,(R u53 Z2736 53),Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1105,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1105,Z1105⟩,⟨Z1976,(R Z6773 u77 77),Z1976,Z1976⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z339 4),(R Z4897 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1271 121),Z5724,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2240 u111 111),(R Z7253 u46 46),(R Z2240 u111 111),(R Z2240 u111 111)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨Z603,(R (R Z5125 u32 32) u96 96),Z603,Z603⟩,⟨Z1510,Z6062,Z1510,Z1510⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7542 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3545⟩,⟨⟨Z895,(R Z5383 u112 112),Z895,Z895⟩,⟨Z1803,Z6450,Z1803,Z1803⟩,Z2753,Z3784⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4669 u112 112),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1128,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1128,Z1128⟩,⟨(R Z2027 u111 111),(R Z6835 u46 46),(R Z2027 u111 111),(R Z2027 u111 111)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4979 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u74 Z1331 74),(R (R Z5773 u106 106) u112 112),(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z7333 u77 77),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u128 (R u120 Z3295 120) 128)⟩,⟨⟨Z711,(R (R (R Z5209 u32 32) u91 91) u96 96),Z711,Z711⟩,⟨Z1564,Z6226,Z1564,Z1564⟩,⟨Z2635,Z7673,Z2635,Z2635⟩,Z3582⟩,⟨⟨(R Z964 u91 91),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u4 Z1836 4),Z6513,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2789 117),Z3858⟩⟩,⟨⟨⟨(R Z225 u77 77),(R (R (R Z4826 u32 32) u78 78) u96 96),(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1161,(R (R Z5629 u32 32) u96 96),Z1161,Z1161⟩,⟨Z2083,Z6934,Z2083,Z2083⟩,(R u121 Z3026 121)⟩,⟨⟨Z512,Z5007,Z512,Z512⟩,⟨Z1418,Z5830,Z1418,Z1418⟩,⟨(R u47 Z2404 47),(R Z7407 u46 46),(R u47 Z2404 47),(R u47 Z2404 47)⟩,Z3359⟩,⟨⟨(R (R Z753 u77 77) u111 111),(R (R Z5245 u32 32) u96 96),(R (R Z753 u77 77) u111 111),(R (R Z753 u77 77) u111 111)⟩,⟨(R (R Z1604 u91 91) u96 96),Z6298,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u120 Z2693 120),(R Z7755 u46 46),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3639⟩,⟨⟨(R u68 Z999 68),(R (R Z5474 u91 91) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1881 53),Z6581,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u117 Z2848 117),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4369 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),(R (R Z5518 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1961,Z6682,Z1961,Z1961⟩,(R u57 Z2928 57)⟩,⟨⟨Z306,(R Z4858 u78 78),Z306,Z306⟩,⟨(R u120 Z1215 120),Z5661,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u47 Z2207 47),Z7191,(R u47 Z2207 47),(R u47 Z2207 47)⟩,Z3102⟩,⟨⟨(R u4 Z566 4),(R Z5090 u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1484,Z6002,Z1484,Z1484⟩,⟨(R u47 Z2461 47),Z7468,(R u47 Z2461 47),(R u47 Z2461 47)⟩,Z3488⟩,⟨⟨(R u65 Z845 65),(R (R Z5341 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1760 u66 66) u106 106),(R Z6386 u46 46),(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u117 Z2740 117),Z3735⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4461 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1113,(R (R Z5597 u32 32) u96 96),Z1113,Z1113⟩,⟨(R u47 Z1986 47),Z6781,(R u47 Z1986 47),(R u47 Z1986 47)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z346 4),Z4921,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1288,(R Z5735 u112 112),Z1288,Z1288⟩,⟨Z2245,(R Z7279 u46 46),Z2245,Z2245⟩,(R u128 Z3196 128)⟩,⟨⟨Z619,Z5140,Z619,Z619⟩,⟨Z1520,(R Z6170 u77 77),Z1520,Z1520⟩,⟨Z2582,(R Z7574 u46 46),Z2582,Z2582⟩,Z3550⟩,⟨⟨(R Z911 u66 66),(R Z5401 u112 112),(R Z911 u66 66),(R Z911 u66 66)⟩,⟨Z1814,Z6466,Z1814,Z1814⟩,(R u53 Z2761 53),Z3799⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4766 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1136,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1136,Z1136⟩,⟨Z2032,(R Z6844 u46 46),Z2032,Z2032⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4983 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z5794,Z1347,Z1347⟩,⟨(R (R Z2344 u77 77) u111 111),(R Z7353 u77 77),(R (R Z2344 u77 77) u111 111),(R (R Z2344 u77 77) u111 111)⟩,Z3323⟩,⟨⟨Z716,(R (R Z5222 u32 32) u96 96),Z716,Z716⟩,⟨Z1569,(R Z6246 u77 77),Z1569,Z1569⟩,⟨Z2660,Z7692,Z2660,Z2660⟩,Z3589⟩,⟨⟨(R Z969 u91 91),(R (R (R Z5440 u32 32) u91 91) u96 96),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1851 68),(R Z6519 u46 46),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2819 53),Z3862⟩⟩,⟨⟨⟨Z249,(R (R (R Z4830 u32 32) u78 78) u96 96),Z249,Z249⟩,⟨Z1167,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1167,Z1167⟩,⟨(R u121 Z2121 121),Z6961,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3037 121)⟩,⟨⟨Z518,(R (R Z5014 u106 106) u112 112),Z518,Z518⟩,⟨Z1436,(R Z5841 u112 112),Z1436,Z1436⟩,⟨(R u47 Z2408 47),Z7424,(R u47 Z2408 47),(R u47 Z2408 47)⟩,Z3380⟩,⟨⟨Z758,Z5260,Z758,Z758⟩,⟨(R u65 Z1689 65),Z6314,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2704 120),(R Z7787 u46 46),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3675⟩,⟨⟨(R u68 Z1008 68),(R Z5482 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1905 117),Z6602,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u128 (R u120 Z2896 120) 128),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4003 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1016 68),(R (R Z5492 u91 91) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1914 117),Z6630,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u120 Z2904 120)⟩,⟨⟨Z270,(R (R (R Z4836 u32 32) u78 78) u96 96),Z270,Z270⟩,⟨Z1177,(R (R Z5640 u32 32) u96 96),Z1177,Z1177⟩,⟨(R Z2131 u106 106),Z6992,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z540 u91 91),Z5028,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1446 u96 96),Z5954,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u47 Z2413 47),(R Z7440 u46 46),(R u47 Z2413 47),(R u47 Z2413 47)⟩,Z3424⟩,⟨⟨(R Z784 u32 32),(R Z5285 u112 112),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u65 Z1703 65),(R Z6334 u46 46),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2722 53),Z7835,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4425 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,Z5564,Z1076,Z1076⟩,⟨Z1969,(R Z6748 u77 77),Z1969,Z1969⟩,(R u121 Z2933 121)⟩,⟨⟨Z328,(R Z4875 u78 78),Z328,Z328⟩,⟨Z1235,(R Z5690 u112 112),Z1235,Z1235⟩,⟨Z2224,Z7217,Z2224,Z2224⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u74 (R u68 Z583 68) 74),(R (R (R Z5117 u32 32) u96 96) u106 106),(R u74 (R u68 Z583 68) 74),(R u74 (R u68 Z583 68) 74)⟩,⟨(R Z1499 u77 77),Z6022,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7479 u46 46),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3503⟩,⟨⟨Z864,(R (R Z5346 u32 32) u96 96),Z864,Z864⟩,⟨Z1765,Z6418,Z1765,Z1765⟩,(R u117 Z2745 117),Z3756⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4561 u106 106) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1119,(R (R Z5602 u32 32) u96 96),Z1119,Z1119⟩,⟨Z2010,Z6796,Z2010,Z2010⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z4939 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,Z5745,Z1316,Z1316⟩,⟨Z2276,(R Z7301 u77 77),Z2276,Z2276⟩,Z3211⟩,⟨⟨Z666,(R Z5165 u112 112),Z666,Z666⟩,⟨Z1544,Z6194,Z1544,Z1544⟩,⟨Z2608,(R Z7608 u46 46),Z2608,Z2608⟩,Z3569⟩,⟨⟨Z917,(R (R (R Z5418 u32 32) u91 91) u96 96),Z917,Z917⟩,⟨(R u4 Z1822 4),Z6486,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u120 (R u117 Z2782 117) 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4802 u78 78) u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1153,(R (R Z5620 u32 32) u96 96),Z1153,Z1153⟩,⟨(R Z2056 u56 56),(R Z6870 u46 46),(R Z2056 u56 56),(R Z2056 u56 56)⟩,(R u57 Z3003 57)⟩,⟨⟨(R u65 Z428 65),(R (R Z4989 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1394,Z5802,Z1394,Z1394⟩,⟨(R (R Z2395 u106 106) u112 112),(R (R Z7366 u46 46) u77 77),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3339⟩,⟨⟨(R u47 Z723 47),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1594,(R Z6266 u77 77),Z1594,Z1594⟩,⟨Z2668,Z7735,Z2668,Z2668⟩,Z3596⟩,⟨⟨(R u4 Z980 4),(R Z5449 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1860 68),Z6542,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u120 (R u117 Z2835 117) 120),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4072 u32 32) u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1036 53),(R (R Z5510 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R Z1945 u46 46),Z6654,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z279 u66 66) u78 78),(R Z4846 u78 78),(R (R Z279 u66 66) u78 78),(R (R Z279 u66 66) u78 78)⟩,⟨Z1182,(R (R Z5645 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2161 u10 10) u46 46),(R Z7005 u46 46),(R (R Z2161 u10 10) u46 46),(R (R Z2161 u10 10) u46 46)⟩,(R u128 Z3085 128)⟩,⟨⟨(R Z545 u91 91),Z5042,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1469,Z5974,Z1469,Z1469⟩,⟨(R u47 Z2417 47),(R Z7449 u46 46),(R u47 Z2417 47),(R u47 Z2417 47)⟩,Z3430⟩,⟨⟨(R (R (R Z808 u78 78) u96 96) u112 112),(R Z5297 u112 112),(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨Z1723,Z6354,Z1723,Z1723⟩,(R u53 Z2731 53),Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4437 u32 32) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1098,Z1098⟩,⟨Z1973,(R Z6760 u46 46),Z1973,Z1973⟩,(R u121 Z2937 121)⟩,⟨⟨Z333,(R (R Z4884 u78 78) u112 112),Z333,Z333⟩,⟨(R u57 Z1248 57),Z5699,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2237 u111 111),Z7243,(R Z2237 u111 111),(R Z2237 u111 111)⟩,Z3158⟩,⟨⟨(R u68 Z590 68),(R (R Z5121 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1507,Z6046,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7508 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3533⟩,⟨⟨Z885,(R (R Z5351 u32 32) u96 96),Z885,Z885⟩,⟨Z1789,(R Z6434 u46 46),Z1789,Z1789⟩,(R u117 Z2750 117),Z3778⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4600,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1125,(R (R Z5607 u32 32) u96 96),Z1125,Z1125⟩,⟨(R Z2024 u111 111),Z6819,(R Z2024 u111 111),(R Z2024 u111 111)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u68 Z371 68),(R Z4961 u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u74 Z1326 74),(R (R Z5769 u106 106) u112 112),(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z7316 u46 46) u77 77),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R Z3263 u111 111)⟩,⟨⟨Z708,(R Z5177 u112 112),Z708,Z708⟩,⟨(R (R Z1550 u78 78) u96 96),Z6214,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2613,(R Z7648 u46 46),Z2613,Z2613⟩,Z3575⟩,⟨⟨Z940,(R (R (R Z5432 u32 32) u91 91) u96 96),Z940,Z940⟩,⟨(R u4 Z1831 4),Z6502,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2786 117),Z3840⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4812 u78 78) u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1157,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1157,Z1157⟩,⟨(R u120 Z2068 120),Z6902,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u57 Z3013 57)⟩,⟨⟨(R (R (R u74 (R Z491 u66 66) 74) u78 78) u106 106),Z5003,(R (R (R u74 (R Z491 u66 66) 74) u78 78) u106 106),(R (R (R u74 (R Z491 u66 66) 74) u78 78) u106 106)⟩,⟨Z1403,(R Z5821 u112 112),Z1403,Z1403⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R Z7384 u46 46) u77 77),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3353⟩,⟨⟨Z739,(R (R Z5241 u32 32) u96 96),Z739,Z739⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z6280 u46 46) u77 77),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R Z2689 u56 56),(R Z7744 u46 46),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3613⟩,⟨⟨(R u4 Z987 4),(R Z5458 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,(R Z6556 u46 46),Z1871,Z1871⟩,(R u117 Z2845 117),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4309,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R (R (R Z5514 u32 32) u96 96) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1954,(R Z6673 u46 46),Z1954,Z1954⟩,(R u57 Z2922 57)⟩,⟨⟨Z301,(R Z4854 u78 78),Z301,Z301⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5652 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u47 Z2196 47),(R Z7179 u77 77),(R u47 Z2196 47),(R u47 Z2196 47)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u4 Z555 4),(R (R Z5060 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1473,Z5990,Z1473,Z1473⟩,⟨(R u47 Z2421 47),Z7462,(R u47 Z2421 47),(R u47 Z2421 47)⟩,Z3471⟩,⟨⟨Z833,(R Z5325 u91 91),Z833,Z833⟩,⟨Z1735,Z6374,Z1735,Z1735⟩,(R u117 Z2737 117),Z3729⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4448 u32 32) u96 96),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1107,(R (R Z5593 u32 32) u96 96),Z1107,Z1107⟩,⟨Z1977,(R Z6774 u77 77),Z1977,Z1977⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z340 4),(R Z4903 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1279 121),(R Z5725 u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2241 u111 111),(R Z7261 u46 46),(R Z2241 u111 111),(R Z2241 u111 111)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨Z609,(R (R Z5126 u32 32) u96 96),Z609,Z609⟩,⟨Z1517,Z6078,Z1517,Z1517⟩,⟨Z2560,Z7552,Z2560,Z2560⟩,Z3546⟩,⟨⟨Z901,Z5389,Z901,Z901⟩,⟨Z1805,Z6454,Z1805,Z1805⟩,(R u53 Z2758 53),Z3787⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R Z4738 u32 32) u78 78) u96 96),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1129,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1129,Z1129⟩,⟨(R Z2028 u111 111),Z6839,(R Z2028 u111 111),(R Z2028 u111 111)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z4980 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1336,(R Z5776 u106 106),Z1336,Z1336⟩,⟨(R Z2320 u46 46),(R (R Z7339 u46 46) u77 77),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 (R u120 Z3301 120) 128)⟩,⟨⟨(R u47 Z712 47),(R Z5211 u91 91),(R u47 Z712 47),(R u47 Z712 47)⟩,⟨Z1565,(R Z6234 u77 77),Z1565,Z1565⟩,⟨Z2639,(R Z7674 u46 46),Z2639,Z2639⟩,Z3583⟩,⟨⟨Z966,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z966,Z966⟩,⟨(R u4 Z1837 4),Z6514,(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2806,Z3859⟩⟩,⟨⟨⟨Z228,(R (R (R Z4827 u32 32) u78 78) u96 96),Z228,Z228⟩,⟨Z1163,(R (R Z5630 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u57 Z2086 57),Z6941,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z3027 121)⟩,⟨⟨Z514,Z5010,Z514,Z514⟩,⟨(R Z1419 u32 32),Z5836,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u47 Z2405 47),Z7414,(R u47 Z2405 47),(R u47 Z2405 47)⟩,Z3373⟩,⟨⟨(R (R Z754 u77 77) u111 111),(R (R Z5246 u32 32) u96 96),(R (R Z754 u77 77) u111 111),(R (R Z754 u77 77) u111 111)⟩,⟨(R u1 Z1663 1),Z6302,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2694,(R Z7759 u46 46),Z2694,Z2694⟩,Z3642⟩,⟨⟨(R u68 Z1002 68),(R Z5475 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z6582,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u128 (R u120 Z2890 120) 128),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4371 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),(R (R Z5519 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1963,(R Z6694 u46 46),Z1963,Z1963⟩,(R u57 Z2929 57)⟩,⟨⟨Z316,(R (R Z4867 u78 78) u106 106),Z316,Z316⟩,⟨(R u120 Z1218 120),(R (R Z5665 u106 106) u112 112),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2213,Z7192,Z2213,Z2213⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u74 (R u68 Z574 68) 74),(R Z5094 u91 91),(R u74 (R u68 Z574 68) 74),(R u74 (R u68 Z574 68) 74)⟩,⟨Z1495,Z6006,Z1495,Z1495⟩,⟨(R u47 Z2463 47),(R Z7470 u46 46),(R u47 Z2463 47),(R u47 Z2463 47)⟩,Z3489⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5342 u32 32) u96 96) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u66 66),Z6394,(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2741 117),Z3737⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4464 u32 32) u96 96),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1114,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1114,Z1114⟩,⟨Z1990,Z6782,Z1990,Z1990⟩,Z2946⟩,⟨⟨(R u4 Z347 4),(R Z4922 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R Z5736 u112 112),Z1299,Z1299⟩,⟨Z2248,(R Z7295 u77 77),Z2248,Z2248⟩,(R u128 Z3198 128)⟩,⟨⟨Z621,(R (R Z5150 u106 106) u112 112),Z621,Z621⟩,⟨(R Z1526 u32 32),Z6174,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2584,Z7578,Z2584,Z2584⟩,Z3563⟩,⟨⟨(R Z913 u66 66),(R Z5402 u112 112),(R Z913 u66 66),(R Z913 u66 66)⟩,⟨Z1815,Z6470,Z1815,Z1815⟩,(R u53 Z2762 53),Z3801⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1137,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1137,Z1137⟩,⟨(R Z2051 u56 56),(R Z6852 u46 46),(R Z2051 u56 56),(R Z2051 u56 56)⟩,(R Z2998 u106 106)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R (R (R Z4984 u32 32) u96 96) u112 112),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1349,Z5795,Z1349,Z1349⟩,⟨(R (R Z2345 u77 77) u111 111),(R Z7356 u77 77),(R (R Z2345 u77 77) u111 111),(R (R Z2345 u77 77) u111 111)⟩,Z3325⟩,⟨⟨Z717,Z5224,Z717,Z717⟩,⟨Z1570,(R Z6250 u77 77),Z1570,Z1570⟩,⟨Z2661,(R Z7693 u46 46),Z2661,Z2661⟩,Z3591⟩,⟨⟨Z970,(R (R (R Z5441 u32 32) u91 91) u96 96),Z970,Z970⟩,⟨(R u68 Z1853 68),(R Z6520 u46 46),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2820 53),Z3863⟩⟩,⟨⟨⟨Z250,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z250,Z250⟩,⟨Z1169,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1169,Z1169⟩,⟨(R u121 Z2123 121),Z6964,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3039 121)⟩,⟨⟨Z519,(R Z5018 u106 106),Z519,Z519⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5842 u112 112),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R u47 Z2409 47),Z7429,(R u47 Z2409 47),(R u47 Z2409 47)⟩,Z3382⟩,⟨⟨Z762,(R Z5261 u112 112),Z762,Z762⟩,⟨(R u65 Z1692 65),Z6318,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2709 120),(R Z7799 u46 46),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3677⟩,⟨⟨(R u68 Z1010 68),(R Z5483 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1907 117),Z6606,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u128 (R u120 Z2899 120) 128),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4008 u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1023,(R (R Z5493 u91 91) u112 112),Z1023,Z1023⟩,⟨(R u117 Z1917 117),Z6634,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u128 (R u120 Z2905 120) 128)⟩,⟨⟨(R (R Z275 u66 66) u78 78),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z275 u66 66) u78 78),(R (R Z275 u66 66) u78 78)⟩,⟨Z1178,(R (R Z5641 u32 32) u96 96),Z1178,Z1178⟩,⟨Z2138,(R Z6997 u46 46),Z2138,Z2138⟩,(R Z3075 u64 64)⟩,⟨⟨Z541,(R Z5029 u112 112),Z541,Z541⟩,⟨Z1447,Z5962,Z1447,Z1447⟩,⟨(R u47 Z2414 47),Z7444,(R u47 Z2414 47),(R u47 Z2414 47)⟩,Z3425⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5287,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1712,(R Z6336 u46 46),Z1712,Z1712⟩,(R u53 Z2725 53),Z3708⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R (R Z4428 u32 32) u96 96),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z1087,(R Z5569 u112 112),Z1087,Z1087⟩,⟨Z1970,Z6749,Z1970,Z1970⟩,(R u121 Z2934 121)⟩,⟨⟨Z329,(R (R Z4876 u78 78) u112 112),Z329,Z329⟩,⟨(R u57 Z1239 57),(R Z5691 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2225,(R Z7223 u46 46),Z2225,Z2225⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u74 (R u68 Z586 68) 74),(R (R Z5118 u32 32) u96 96),(R u74 (R u68 Z586 68) 74),(R u74 (R u68 Z586 68) 74)⟩,⟨Z1500,Z6034,Z1500,Z1500⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7481,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3505⟩,⟨⟨Z873,(R (R Z5347 u32 32) u96 96),Z873,Z873⟩,⟨Z1782,Z6422,Z1782,Z1782⟩,(R u117 Z2747 117),Z3762⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4563 u106 106) u112 112),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1121,(R (R Z5603 u32 32) u96 96),Z1121,Z1121⟩,⟨Z2013,(R Z6802 u46 46),Z2013,Z2013⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4953 u32 32) u91 91) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u74 Z1320 74),Z5751,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨Z2278,(R Z7302 u77 77),Z2278,Z2278⟩,(R Z3233 u64 64)⟩,⟨⟨Z705,Z5171,Z705,Z705⟩,⟨(R (R Z1547 u78 78) u96 96),Z6202,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2609,Z7618,Z2609,Z2609⟩,Z3570⟩,⟨⟨Z930,(R Z5425 u91 91),Z930,Z930⟩,⟨(R u4 Z1825 4),Z6494,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u120 (R u117 Z2783 117) 120),Z3833⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4808 u78 78) u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1154,(R (R Z5622 u32 32) u96 96),Z1154,Z1154⟩,⟨(R u120 Z2059 120),(R Z6874 u46 46),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u74 Z469 74),(R (R Z4990 u32 32) u96 96),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨Z1396,Z5804,Z1396,Z1396⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R Z7373 u46 46) u77 77),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3341⟩,⟨⟨(R u47 Z724 47),(R (R Z5238 u32 32) u96 96),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1595,(R Z6270 u77 77),Z1595,Z1595⟩,⟨Z2669,Z7736,Z2669,Z2669⟩,Z3599⟩,⟨⟨(R u4 Z982 4),(R Z5451 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1862 68),Z6546,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u120 (R u117 Z2836 117) 120),Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4137 u32 32) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1038 53),(R (R (R Z5511 u32 32) u96 96) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z1948 u46 46),(R Z6658 u46 46),(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R Z280 u66 66) u78 78),(R Z4851 u78 78),(R (R Z280 u66 66) u78 78),(R (R Z280 u66 66) u78 78)⟩,⟨Z1183,(R (R Z5646 u32 32) u96 96),Z1183,Z1183⟩,⟨(R (R Z2162 u10 10) u46 46),(R Z7173 u77 77),(R (R Z2162 u10 10) u46 46),(R (R Z2162 u10 10) u46 46)⟩,(R u128 Z3089 128)⟩,⟨⟨Z546,Z5046,Z546,Z546⟩,⟨Z1470,Z5978,Z1470,Z1470⟩,⟨(R u47 Z2418 47),Z7455,(R u47 Z2418 47),(R u47 Z2418 47)⟩,Z3445⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R Z5313 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1726,Z6358,Z1726,Z1726⟩,(R u53 Z2732 53),Z3719⟩⟩,⟨⟨⟨Z88,(R (R (R Z4441 u32 32) u96 96) u112 112),Z88,Z88⟩,⟨Z1100,(R (R Z5589 u32 32) u96 96),Z1100,Z1100⟩,⟨Z1974,(R Z6767 u77 77),Z1974,Z1974⟩,(R u121 Z2938 121)⟩,⟨⟨Z334,(R (R Z4886 u78 78) u112 112),Z334,Z334⟩,⟨(R u121 Z1268 121),Z5717,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2238 u111 111),(R Z7244 u46 46),(R Z2238 u111 111),(R Z2238 u111 111)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z592 68),(R (R Z5122 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1508,Z6050,Z1508,Z1508⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7518 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3540⟩,⟨⟨Z887,(R (R Z5375 u106 106) u112 112),Z887,Z887⟩,⟨Z1796,(R Z6436 u46 46),Z1796,Z1796⟩,(R u117 Z2751 117),Z3780⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4604,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1126,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1126,Z1126⟩,⟨(R Z2025 u111 111),(R Z6825 u46 46),(R Z2025 u111 111),(R Z2025 u111 111)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u68 Z372 68),(R (R Z4966 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u74 Z1328 74),(R (R Z5771 u106 106) u112 112),(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R Z2292 u106 106),(R Z7323 u77 77),(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 Z3291 128)⟩,⟨⟨(R u47 Z709 47),(R (R Z5195 u32 32) u96 96),(R u47 Z709 47),(R u47 Z709 47)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6218 u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2623,(R Z7656 u46 46),Z2623,Z2623⟩,Z3579⟩,⟨⟨Z941,(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),Z941,Z941⟩,⟨(R u4 Z1833 4),Z6506,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2787 117),Z3841⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5626 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u120 Z2072 120),(R Z6917 u77 77),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u57 Z3014 57)⟩,⟨⟨(R (R (R u74 (R Z492 u66 66) 74) u78 78) u106 106),Z5004,(R (R (R u74 (R Z492 u66 66) 74) u78 78) u106 106),(R (R (R u74 (R Z492 u66 66) 74) u78 78) u106 106)⟩,⟨Z1404,(R Z5822 u112 112),Z1404,Z1404⟩,⟨(R u47 Z2402 47),(R (R Z7388 u46 46) u77 77),(R u47 Z2402 47),(R u47 Z2402 47)⟩,Z3355⟩,⟨⟨Z748,(R (R Z5242 u32 32) u96 96),Z748,Z748⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z6286 u77 77),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R Z2691 u56 56),Z7746,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z3620⟩,⟨⟨(R u4 Z989 4),(R Z5463 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),Z6562,(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2846 117),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1059 117),(R (R Z5515 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1957,(R Z6674 u46 46),Z1957,Z1957⟩,(R u57 Z2926 57)⟩,⟨⟨Z302,(R Z4856 u78 78),Z302,Z302⟩,⟨(R (R Z1208 u32 32) u56 56),Z5655,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨Z2198,(R (R Z7184 u46 46) u77 77),Z2198,Z2198⟩,(R u128 Z3096 128)⟩,⟨⟨(R u4 Z563 4),(R (R Z5075 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1474,Z5994,Z1474,Z1474⟩,⟨(R u47 Z2426 47),Z7463,(R u47 Z2426 47),(R u47 Z2426 47)⟩,Z3472⟩,⟨⟨(R u65 Z840 65),(R (R Z5327 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1744,Z6378,Z1744,Z1744⟩,(R u117 Z2738 117),Z3732⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4449 u32 32) u96 96),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1108,(R (R Z5595 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u47 Z1982 47),(R (R Z6775 u46 46) u77 77),(R u47 Z1982 47),(R u47 Z1982 47)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z341 4),Z4904,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1280 121),Z5729,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2242,(R Z7268 u46 46),Z2242,Z2242⟩,(R Z3183 u46 46)⟩,⟨⟨Z615,Z5130,Z615,Z615⟩,⟨Z1518,(R Z6088 u46 46),Z1518,Z1518⟩,⟨Z2576,(R Z7553 u46 46),Z2576,Z2576⟩,Z3547⟩,⟨⟨Z905,(R Z5390 u112 112),Z905,Z905⟩,⟨Z1808,Z6458,Z1808,Z1808⟩,(R u53 Z2759 53),Z3789⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4753 u78 78) u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1134,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1134,Z1134⟩,⟨(R Z2029 u111 111),Z6842,(R Z2029 u111 111),(R Z2029 u111 111)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z379 68),(R (R (R Z4981 u32 32) u96 96) u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1342,(R Z5780 u106 106),Z1342,Z1342⟩,⟨Z2326,(R Z7343 u77 77),Z2326,Z2326⟩,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨(R u47 Z714 47),(R Z5214 u91 91),(R u47 Z714 47),(R u47 Z714 47)⟩,⟨Z1566,(R Z6238 u77 77),Z1566,Z1566⟩,⟨Z2649,Z7688,Z2649,Z2649⟩,Z3585⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5437 u32 32) u91 91) u96 96),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u4 Z1838 4),(R Z6517 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2817 53),Z3860⟩⟩,⟨⟨⟨Z242,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z242,Z242⟩,⟨Z1164,(R (R Z5631 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u57 Z2089 57),(R Z6942 u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z3028 121)⟩,⟨⟨Z515,Z5011,Z515,Z515⟩,⟨(R Z1420 u32 32),Z5837,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u47 Z2406 47),(R Z7419 u46 46),(R u47 Z2406 47),(R u47 Z2406 47)⟩,Z3375⟩,⟨⟨(R (R Z755 u77 77) u111 111),Z5255,(R (R Z755 u77 77) u111 111),(R (R Z755 u77 77) u111 111)⟩,⟨(R u1 Z1668 1),Z6306,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2697 120),Z7776,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3647⟩,⟨⟨(R u68 Z1004 68),(R Z5478 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1900 117),(R Z6588 u46 46),(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u128 (R u120 Z2893 120) 128),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4372 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),(R (R Z5520 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1965,(R Z6696 u46 46),Z1965,Z1965⟩,(R u121 Z2930 121)⟩,⟨⟨Z321,(R Z4868 u78 78),Z321,Z321⟩,⟨(R u120 Z1221 120),(R Z5673 u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2217,Z7193,Z2217,Z2217⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z5102 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u77 77),Z6010,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨Z2472,Z7474,Z2472,Z2472⟩,Z3498⟩,⟨⟨(R u65 Z851 65),(R (R Z5343 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6406,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u117 Z2742 117),Z3738⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4465 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,(R (R Z5599 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u47 Z1995 47),Z6787,(R u47 Z1995 47),(R u47 Z1995 47)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z351 4),(R (R Z4924 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,(R Z5737 u112 112),Z1310,Z1310⟩,⟨Z2254,(R Z7296 u77 77),Z2254,Z2254⟩,(R u128 Z3200 128)⟩,⟨⟨Z654,Z5157,Z654,Z654⟩,⟨Z1531,Z6182,Z1531,Z1531⟩,⟨Z2585,Z7588,Z2585,Z2585⟩,Z3564⟩,⟨⟨(R Z914 u66 66),Z5403,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨Z1816,Z6474,Z1816,Z1816⟩,(R u53 Z2763 53),Z3806⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),(R (R Z4784 u78 78) u91 91),(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨Z1146,(R (R Z5617 u32 32) u96 96),Z1146,Z1146⟩,⟨Z2052,(R Z6859 u46 46),Z2052,Z2052⟩,(R u57 Z3000 57)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R (R Z4985 u32 32) u96 96),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1358,(R Z5796 u112 112),Z1358,Z1358⟩,⟨(R Z2346 u77 77),(R Z7357 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3327⟩,⟨⟨(R u47 Z718 47),Z5226,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1571,(R Z6254 u77 77),Z1571,Z1571⟩,⟨Z2663,(R Z7701 u46 46),Z2663,Z2663⟩,Z3593⟩,⟨⟨(R u4 Z973 4),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1854 68),Z6526,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2821 53),Z3864⟩⟩,⟨⟨⟨Z251,(R (R (R Z4832 u32 32) u78 78) u96 96),Z251,Z251⟩,⟨Z1172,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1172,Z1172⟩,⟨(R u121 Z2125 121),(R Z6967 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3052⟩,⟨⟨Z523,Z5021,Z523,Z523⟩,⟨(R (R Z1442 u91 91) u96 96),(R Z5844 u112 112),(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨(R u47 Z2410 47),(R Z7430 u46 46),(R u47 Z2410 47),(R u47 Z2410 47)⟩,Z3385⟩,⟨⟨(R Z779 u32 32),Z5263,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u65 Z1694 65),Z6322,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2710 120),Z7803,(R u120 Z2710 120),(R u120 Z2710 120)⟩,Z3689⟩,⟨⟨(R u68 Z1012 68),(R Z5485 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1909 117),Z6610,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u128 (R u120 Z2900 120) 128),Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22749 ok22749)
