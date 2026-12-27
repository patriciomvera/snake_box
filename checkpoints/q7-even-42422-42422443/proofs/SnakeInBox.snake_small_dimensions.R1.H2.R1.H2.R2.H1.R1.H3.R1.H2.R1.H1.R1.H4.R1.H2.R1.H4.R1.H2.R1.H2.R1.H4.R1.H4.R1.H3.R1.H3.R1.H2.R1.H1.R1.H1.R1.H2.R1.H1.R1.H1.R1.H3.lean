import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s20657 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 8053882910) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 936849886958518284) (lf 11611234443) (lf 11611234443)) (node (lf 14899962010) (lf 936849888300695584) (lf 14899962010) (lf 14899962010)) (lf 3473719)) (node (node (lf 1812045835) (lf 1008908577555300404) (lf 1812045835) (lf 1812045835)) (node (lf 97318457409704) (lf 792711605917188110) (lf 97318457409704) (lf 97318457409704)) (node (lf 57731139018789) (lf 6936804530807277813808) (lf 57731139018789) (lf 57731139018789)) (lf 3375473)) (node (node (lf 819738705199775878) (lf 139651667968076) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 68723570810925) (lf 855780690384781332) (lf 68723570810925) (lf 68723570810925)) (node (lf 15906480301) (lf 1153043563551637572) (lf 15906480301) (lf 15906480301)) (lf 100064484245558)) (node (node (lf 1297089471455674392) (lf 8322416726) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 981896882577490058) (lf 8191201127926667378710) (lf 981896882577490058) (lf 981896882577490058)) (lf 1153061708313116862) (lf 119855828041818))) (node (node (node (lf 1335435) (lf 11543543852) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 999877188910219278) (lf 95119232770189) (lf 95119232770189)) (node (lf 69825498701911) (lf 936857584882204704) (lf 69825498701911) (lf 69825498701911)) (lf 3260741)) (node (node (lf 9887797121270329483268) (lf 1144034160575987764) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1499191) (lf 7969849201842958352398) (lf 1499191) (lf 1499191)) (node (lf 62129454243941) (lf 1044949474571255856) (lf 62129454243941) (lf 62129454243941)) (lf 3219847)) (node (node (lf 12416393367) (lf 123159932829786) (lf 12416393367) (lf 12416393367)) (node (lf 140200551833775) (lf 5903651740395191353366) (lf 140200551833775) (lf 140200551833775)) (node (lf 1657386792662171752) (lf 1044957173300133982) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 1106006)) (node (node (lf 88255274414891845003001860) (lf 8322482288) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 936861435992506508) (lf 8560262110191096102934) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227913) (lf 11677319198))) (node (node (node (lf 319495) (lf 11677581358) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 6493947546356924235790) (lf 1433647) (lf 1433647)) (node (lf 139653010940122) (lf 7010555471708161441828) (lf 139653010940122) (lf 139653010940122)) (lf 3277145)) (node (node (lf 1187857) (lf 100061330128950) (lf 1187857) (lf 1187857)) (node (lf 66524279136309) (lf 999877188910809102) (lf 66524279136309) (lf 66524279136309)) (node (lf 15638249640) (lf 1044949475108126776) (lf 15638249640) (lf 15638249640)) (lf 1089566)) (node (node (lf 12684845197) (lf 1015908) (lf 12684845197) (lf 12684845197)) (node (lf 47834058006599) (lf 7969714098252183502870) (lf 47834058006599) (lf 47834058006599)) (lf 8523800679) (lf 1106044)) (node (node (lf 8486285992611741450374) (lf 846777891659677752) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1008921229187940496) (lf 1153018271965249562) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3326229) (lf 14630469662))) (node (node (node (lf 1253511) (lf 95665565319214) (lf 1253511) (lf 1253511)) (node (lf 105015105872015) (lf 8191075022739054264334) (lf 105015105872015) (lf 105015105872015)) (node (lf 123710025113761) (lf 6789194543922755797030) (lf 123710025113761) (lf 123710025113761)) (lf 3424613)) (node (node (lf 14027202705) (lf 102262903586874) (lf 14027202705) (lf 14027202705)) (node (lf 94905178124558541550600218) (lf 114359544266772) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1958125) (lf 999902477678247996) (lf 1958125) (lf 1958125)) (lf 94564711235591)) (node (node (lf 52229017165839) (lf 123151745466446) (lf 52229017165839) (lf 52229017165839)) (node (lf 13490512069) (lf 792716003963699222) (lf 13490512069) (lf 13490512069)) (lf 1711436586065559612) (lf 8926462030)) (node (node (lf 12416524455) (lf 936826797213990924) (lf 12416524455) (lf 12416524455)) (node (lf 66526426882121) (lf 6493992592248802672672) (lf 66526426882121) (lf 66526426882121)) (lf 3227943) (lf 139646433083422)))) (node (node (node (node (lf 548875) (lf 8322416670) (lf 548875) (lf 548875)) (node (lf 12550758563) (lf 114358605283340) (lf 12550758563) (lf 12550758563)) (node (lf 68725987057755) (lf 8560118000500578123808) (lf 68725987057755) (lf 68725987057755)) (lf 3309881)) (node (node (lf 9597722763) (lf 639028) (lf 9597722763) (lf 9597722763)) (node (lf 3691421747) (lf 6936804512115580141582) (lf 3691421747) (lf 3691421747)) (node (lf 1892455) (lf 1153022671488221232) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 1253401) (lf 15435874382) (lf 1253401) (lf 1253401)) (node (lf 34638576148527) (lf 140749836845076) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523751535) (lf 999913479773864006) (lf 8523751535) (lf 8523751535)) (lf 12482723845)) (node (node (lf 15100813465) (lf 119855089746010) (lf 15100813465) (lf 15100813465)) (node (lf 12249052438445024641036) (lf 855766398747000854) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 17249059040) (lf 8926396516))) (node (node (node (lf 1597603) (lf 11543740460) (lf 1597603) (lf 1597603)) (node (lf 103915728511117) (lf 5903633721598635327502) (lf 103915728511117) (lf 103915728511117)) (node (lf 69825498701855) (lf 999913477223727136) (lf 69825498701855) (lf 69825498701855)) (lf 3457357)) (node (node (lf 13758734477) (lf 837769594302578742) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 936856484162600974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 62129454243913) (lf 1153043562209460272) (lf 62129454243913) (lf 62129454243913)) (lf 3441021)) (node (node (lf 14564139161) (lf 14630715482) (lf 14564139161) (lf 14564139161)) (node (lf 139650796011694) (lf 7305604289999667413014) (lf 139650796011694) (lf 139650796011694)) (node (lf 1657386792527921200) (lf 140752387293276) (lf 1657386792527921200) (lf 1657386792527921200)) (lf 15033171975)) (node (node (lf 94569275629700) (lf 846754801915494414) (lf 94569275629700) (lf 94569275629700)) (node (lf 52232104501263) (lf 1153049058022850582) (lf 52232104501263) (lf 52232104501263)) (lf 3195149) (lf 426014))) (node (node (node (lf 1368199) (lf 11677761582) (lf 1368199) (lf 1368199)) (node (lf 34637904994343) (lf 7969687072256372719630) (lf 34637904994343) (lf 34637904994343)) (node (lf 17047478490) (lf 936852087592419364) (lf 17047478490) (lf 17047478490)) (lf 3391835)) (node (node (lf 2214731789) (lf 12482887738) (lf 2214731789) (lf 2214731789)) (node (lf 11511308765289616048152) (lf 1153049057485979662) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 15638003880) (lf 1153040264211398712) (lf 15638003880) (lf 15638003880)) (lf 9060515870)) (node (node (lf 12617777306) (lf 15436054630) (lf 12617777306) (lf 12617777306)) (node (lf 109964519030918) (lf 1153009475603660822) (lf 109964519030918) (lf 109964519030918)) (lf 7986798647) (lf 112159112216652)) (node (node (lf 2751782949) (lf 882808887701962812) (lf 2751782949) (lf 2751782949)) (node (lf 1769668) (lf 1153022670011826202) (lf 1769668) (lf 1769668)) (lf 3277079) (lf 917534))) (node (node (node (lf 1253509) (lf 981880383795314734) (lf 1253509) (lf 1253509)) (node (lf 8781442908838841073806) (lf 936838891976294414) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 141302345441441) (lf 7010591501604692099110) (lf 141302345441441) (lf 141302345441441)) (lf 3424615)) (node (node (lf 1812127763) (lf 102262903701562) (lf 1812127763) (lf 1812127763)) (node (lf 105016045559963) (lf 855771894291628052) (lf 105016045559963) (lf 105016045559963)) (node (lf 1958059) (lf 114361960726590) (lf 1958059) (lf 1958059)) (lf 1035923580867362862)) (node (node (lf 52228882915351) (lf 119854284357710) (lf 52228882915351) (lf 52228882915351)) (node (lf 14027399365) (lf 6936804516513626652694) (lf 14027399365) (lf 14027399365)) (lf 14093884496544902529118) (lf 119855693643862)) (node (node (lf 15637749925) (lf 6936651388628737638412) (lf 15637749925) (lf 15637749925)) (node (lf 15101272265) (lf 8560027928508030550048) (lf 15101272265) (lf 15101272265)) (lf 3375405) (lf 8053768222)))) (node (node (node (node (lf 1204357) (lf 11543150636) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1153043559793541132) (lf 26941055082509) (lf 26941055082509)) (node (lf 1567320846489067610) (lf 8191201133424225517600) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3473723)) (node (node (lf 10403045515) (lf 819252) (lf 10403045515) (lf 10403045515)) (node (lf 33538930286629) (lf 8191183109130111352846) (lf 33538930286629) (lf 33538930286629)) (node (lf 108203214782563297027211302) (lf 936856486444302384) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473779)) (node (node (lf 5972893719) (lf 17046683726) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705583) (lf 114362363183124) (lf 69823216705583) (lf 69823216705583)) (node (lf 7449927759) (lf 1153043563685855302) (lf 7449927759) (lf 7449927759)) (lf 102263507566650)) (node (node (lf 11208532131) (lf 123152819322976) (lf 11208532131) (lf 11208532131)) (node (lf 114912724082885) (lf 8191237156723686408214) (lf 114912724082885) (lf 114912724082885)) (lf 3227907) (lf 139647037456484))) (node (node (node (lf 172037) (lf 95662746533934) (lf 172037) (lf 172037)) (node (lf 130304812884133) (lf 7010438366023221690382) (lf 130304812884133) (lf 130304812884133)) (node (lf 69825364451407) (lf 1153040262600785952) (lf 69825364451407) (lf 69825364451407)) (lf 3490127)) (node (node (lf 43432789794827) (lf 119858981978166) (lf 43432789794827) (lf 43432789794827)) (node (lf 105015777091735) (lf 8560181040999756775438) (lf 105015777091735) (lf 105015777091735)) (node (lf 62129454227529) (lf 936853188446240824) (lf 62129454227529) (lf 62129454227529)) (lf 3359103)) (node (node (lf 12550627475) (lf 126458870415456) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1153006177068728342) (lf 1613893) (lf 1613893)) (lf 811091) (lf 917509)) (node (node (lf 88858040197222780681601030) (lf 846759199962005526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100949364644899552838074382) (lf 936836693758312474) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3162383) (lf 12214255646))) (node (node (node (lf 204805) (lf 11677958190) (lf 204805) (lf 204805)) (node (lf 91277957943850287122169870) (lf 6493974567954688507918) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 53332690018337) (lf 8191237164420267802660) (lf 53332690018337) (lf 53332690018337)) (lf 3539291)) (node (node (lf 10805715087) (lf 12483067962) (lf 10805715087) (lf 10805715087)) (node (lf 101717040758936) (lf 828744798566531092) (lf 101717040758936) (lf 101717040758936)) (node (lf 893003) (lf 1153043562746331192) (lf 893003) (lf 893003)) (lf 9060679710)) (node (node (lf 18144022454295) (lf 17046683760) (lf 18144022454295) (lf 18144022454295)) (node (lf 126457193447558) (lf 8191093041535610290198) (lf 126457193447558) (lf 126457193447558)) (lf 1693419988264484920) (lf 8926183502)) (node (node (lf 3288670245) (lf 999902478013808700) (lf 3288670245) (lf 3288670245)) (node (lf 52232775720983) (lf 8191210137324945391642) (lf 52232775720983) (lf 52232775720983)) (lf 3244321) (lf 981896874993221662))) (node (node (node (lf 1384593) (lf 95665833934894) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 6494001589552452780046) (lf 1450033) (lf 1450033)) (node (lf 1153045214564909216) (lf 1153025969352065062) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3211625)) (node (node (lf 10182836929063844724740) (lf 13690912844) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 104466222637210) (lf 1044923081459761172) (lf 104466222637210) (lf 104466222637210)) (node (lf 8389533805) (lf 140750239793214) (lf 8389533805) (lf 8389533805)) (lf 1089588)) (node (node (lf 34636696838159) (lf 7517012046) (lf 34636696838159) (lf 34636696838159)) (node (lf 15638077641) (lf 7969822184643240591382) (lf 15638077641) (lf 15638077641)) (lf 115457101795695841518534718) (lf 9060614230)) (node (node (lf 8560118009301034123428) (lf 936836692818788364) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52233044189211) (lf 7010555469509138186272) (lf 52233044189211) (lf 52233044189211)) (lf 3522863) (lf 119854284357662)))) (node (node (node (node (lf 1204359) (lf 11543363628) (lf 1204359) (lf 1204359)) (node (lf 90673421238057828838834188) (lf 720654007852498958) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 53332690034767) (lf 8191210140623480274976) (lf 53332690034767) (lf 53332690034767)) (lf 3547567)) (node (node (lf 1155085) (lf 1015860) (lf 1155085) (lf 1155085)) (node (lf 11363464596172608782372) (lf 8191201123528620867598) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 130857454854342) (lf 8560181059691454447664) (lf 130857454854342) (lf 130857454854342)) (lf 3424633)) (node (node (lf 3825475609) (lf 917590) (lf 3825475609) (lf 3825475609)) (node (lf 69823216607263) (lf 127557308317716) (lf 69823216607263) (lf 69823216607263)) (node (lf 7449731119) (lf 140751985573976) (lf 7449731119) (lf 7449731119)) (lf 13691297868)) (node (node (lf 1351717) (lf 8322416740) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 1153030366324899862) (lf 114912724033677) (lf 114912724033677)) (lf 3547567) (lf 8926494832))) (node (node (node (lf 1351813) (lf 95665833541678) (lf 1351813) (lf 1351813)) (node (lf 8707655931444491223180) (lf 8191029986742780477454) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232641437727) (lf 1153043561135718432) (lf 52232641437727) (lf 52232641437727)) (lf 3490135)) (node (node (lf 783705509597364358) (lf 12214730806) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 104465954168982) (lf 1044949472289554446) (lf 104465954168982) (lf 104465954168982)) (node (lf 66528037642281) (lf 7969885253729721565240) (lf 66528037642281) (lf 66528037642281)) (lf 3473791)) (node (node (lf 14698373275) (lf 139653010145376) (lf 14698373275) (lf 14698373275)) (node (lf 13758931139) (lf 6936696430122569564182) (lf 13758931139) (lf 13758931139)) (lf 8523817079) (lf 1089656)) (node (node (lf 127005338427555) (lf 114360215953444) (lf 127005338427555) (lf 127005338427555)) (node (lf 1008921229187940496) (lf 1153009475872096282) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178773) (lf 102262634922014))) (node (node (node (lf 598041) (lf 918829989817319470) (lf 598041) (lf 598041)) (node (lf 97318524477583) (lf 7305631307199385174030) (lf 97318524477583) (lf 97318524477583)) (node (lf 123710025179345) (lf 1044949473765949476) (lf 123710025179345) (lf 123710025179345)) (lf 3408225)) (node (node (lf 11879456909) (lf 12483264570) (lf 11879456909) (lf 11879456909)) (node (lf 34638710399003) (lf 114359275798548) (lf 34638710399003) (lf 34638710399003)) (node (lf 811083) (lf 1153030368875036732) (lf 811083) (lf 811083)) (lf 94566925893676)) (node (node (lf 18144022421519) (lf 1144026463994495052) (lf 18144022421519) (lf 18144022421519)) (node (lf 7047028807) (lf 1153012774138593302) (lf 7047028807) (lf 7047028807)) (lf 1007707) (lf 126452763508814)) (node (node (lf 7046832169) (lf 122059750137950) (lf 7046832169) (lf 7046832169)) (node (lf 103367511432038939215151126) (lf 140751448260634) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260709) (lf 123151745400862))) (node (node (node (lf 1646761) (lf 95665834098734) (lf 1646761) (lf 1646761)) (node (lf 11215841098488869093392) (lf 8560036925811680657422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 827491) (lf 140751448358950) (lf 827491) (lf 827491)) (lf 3441003)) (node (node (lf 47832447049751) (lf 126457528238156) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548349) (lf 114360215437332) (lf 1548349) (lf 1548349)) (node (lf 7315693613) (lf 1153030369411907652) (lf 7315693613) (lf 7315693613)) (lf 8053489671)) (node (node (lf 1318945) (lf 119854284357718) (lf 1318945) (lf 1318945)) (node (lf 6107537483) (lf 7231970436092025864214) (lf 6107537483) (lf 6107537483)) (lf 140203773386943) (lf 139646903238742)) (node (node (lf 3959808043) (lf 8191093036038052151308) (lf 3959808043) (lf 3959808043)) (node (lf 104576584816600607743361050) (lf 8560081971703559094304) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309873) (lf 1035951066443415582))))) (node (node (node (node (node (lf 155655) (lf 126451354222622) (lf 155655) (lf 155655)) (node (lf 11745452195) (lf 1153022669072302092) (lf 11745452195) (lf 11745452195)) (node (lf 122060489179290) (lf 7969822190140798730272) (lf 122060489179290) (lf 122060489179290)) (lf 3522871)) (node (node (lf 2885787659) (lf 102261292744756) (lf 2885787659) (lf 2885787659)) (node (lf 97318457409680) (lf 8191147080333092323342) (lf 97318457409680) (lf 97318457409680)) (node (lf 13134568226422340206660) (lf 7010591507102250238000) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3408241)) (node (node (lf 83573018345606) (lf 704590) (lf 83573018345606) (lf 83573018345606)) (node (lf 12685107373) (lf 114361020842004) (lf 12685107373) (lf 12685107373)) (node (lf 15906472108) (lf 1153049061109858372) (lf 15906472108) (lf 15906472108)) (lf 100064618528822)) (node (node (lf 1297089471455674384) (lf 139646433362006) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 1679437) (lf 8560136009401529499670) (lf 1679437) (lf 1679437)) (lf 140203706269886) (lf 119855693889626))) (node (node (node (lf 1597579) (lf 126455380754476) (lf 1597579) (lf 1597579)) (node (lf 103915460059277) (lf 1044913185855012878) (lf 103915460059277) (lf 103915460059277)) (node (lf 53332690001951) (lf 1153030366995988512) (lf 53332690001951) (lf 53332690001951)) (lf 3342661)) (node (node (lf 13758472331) (lf 139646433361972) (lf 13758472331) (lf 13758472331)) (node (lf 31339772698647) (lf 8191210130727875624974) (lf 31339772698647) (lf 31339772698647)) (node (lf 66527500755045) (lf 140751448440880) (lf 66527500755045) (lf 66527500755045)) (lf 3375485)) (node (node (lf 14563877015) (lf 14630551642) (lf 14563877015) (lf 14563877015)) (node (lf 105015844192430) (lf 6789095455934860443670) (lf 105015844192430) (lf 105015844192430)) (node (lf 13577312605488510992432) (lf 140752388227166) (lf 13577312605488510992432) (lf 13577312605488510992432)) (lf 14630821978)) (node (node (lf 88255274414894044227608580) (lf 139646433460344) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1062963875027697804) (lf 999881586957320214) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3260681) (lf 95665028186142))) (node (node (node (lf 581639) (lf 11677646894) (lf 581639) (lf 581639)) (node (lf 26941189349415) (lf 6789095451536813932558) (lf 26941189349415) (lf 26941189349415)) (node (lf 15034212570) (lf 8560081973902582349860) (lf 15034212570) (lf 15034212570)) (lf 3293529)) (node (node (lf 1140973581) (lf 981884782647132214) (lf 1140973581) (lf 1140973581)) (node (lf 66524279136281) (lf 140747018567694) (lf 66524279136281) (lf 66524279136281)) (node (lf 128108541313192) (lf 140751448506424) (lf 128108541313192) (lf 128108541313192)) (lf 1105950)) (node (node (lf 12684894349) (lf 17046683748) (lf 12684894349) (lf 12684894349)) (node (lf 56630687948871) (lf 720658409925640214) (lf 56630687948871) (lf 56630687948871)) (lf 8523800663) (lf 17046741118)) (node (node (lf 8486322021408760414342) (lf 114361558130744) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107619411) (lf 7010591495007622332442) (lf 6107619411) (lf 6107619411)) (lf 3162391) (lf 15033171998))) (node (node (node (lf 1384583) (lf 95665565384750) (lf 1384583) (lf 1384583)) (node (lf 131403384938639) (lf 8560009904213916385294) (lf 131403384938639) (lf 131403384938639)) (node (lf 141302345490593) (lf 8191147093527231856678) (lf 141302345490593) (lf 141302345490593)) (lf 3457381)) (node (node (lf 1204243) (lf 981886980865081402) (lf 1204243) (lf 1204243)) (node (lf 94905178115550791936065562) (lf 1044919782924828692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1941707) (lf 140750105575484) (lf 1941707) (lf 1941707)) (lf 94566926450732)) (node (node (lf 52231030448159) (lf 126450683002958) (lf 52231030448159) (lf 52231030448159)) (node (lf 14027399367) (lf 8191147084731138834454) (lf 14027399367) (lf 14027399367)) (lf 14020088513050138345532) (lf 9060679758)) (node (node (lf 15637749927) (lf 738667307118788620) (lf 15637749927) (lf 15637749927)) (node (lf 12691792317210438467608) (lf 7010501426313609642016) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3260711) (lf 119852807929886)))) (node (node (node (node (lf 286739) (lf 139646433361950) (lf 286739) (lf 286739)) (node (lf 12550758539) (lf 1044949472155336716) (lf 12550758539) (lf 12550758539)) (node (lf 68725718605901) (lf 1153022670414479392) (lf 68725718605901) (lf 68725718605901)) (lf 3359035)) (node (node (lf 10403029131) (lf 704564) (lf 10403029131) (lf 10403029131)) (node (lf 3959857203) (lf 7010591488410552565774) (lf 3959857203) (lf 3959857203)) (node (lf 57731273252903) (lf 1153024870511509552) (lf 57731273252903) (lf 57731273252903)) (lf 3359091)) (node (node (lf 1677910037) (lf 917582) (lf 1677910037) (lf 1677910037)) (node (lf 34638576148511) (lf 114361826246676) (lf 34638576148511) (lf 34638576148511)) (node (lf 7584211023) (lf 1044949476047650886) (lf 7584211023) (lf 7584211023)) (lf 12482723847)) (node (node (lf 15100813457) (lf 1035947768579670106) (lf 15100813457) (lf 15100813457)) (node (lf 12249124496039062568972) (lf 8191210135125922136086) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 2105568) (lf 8926462052))) (node (node (node (lf 7158066364012550996100) (lf 139649520484396) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304812916909) (lf 6493929531958414721038) (lf 130304812916909) (lf 130304812916909)) (node (lf 52232909938767) (lf 1044949473497514016) (lf 52232909938767) (lf 52232909938767)) (lf 3408207)) (node (node (lf 7527046280383705464964) (lf 112162400469046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93696104703966975552176150) (lf 1153029266276384782) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 62129454243881) (lf 1153049059767681072) (lf 62129454243881) (lf 62129454243881)) (lf 3473789)) (node (node (lf 1269787) (lf 14630748250) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 936833394954944534) (lf 4765294659) (lf 4765294659)) (node (lf 974947) (lf 140753058463836) (lf 974947) (lf 974947)) (lf 15033491552)) (node (node (lf 1368103) (lf 114358739558414) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339946054) (lf 6789122479731647971354) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 3244301) (lf 5234917406))) (node (node (node (lf 1630343) (lf 126455514972206) (lf 1630343) (lf 1630343)) (node (lf 26941189316623) (lf 8191048001141289992206) (lf 26941189316623) (lf 26941189316623)) (node (lf 1843297) (lf 1153024869706203172) (lf 1843297) (lf 1843297)) (lf 3440987)) (node (node (lf 3288473613) (lf 12482953274) (lf 3288473613) (lf 3288473613)) (node (lf 101717040758936) (lf 693636807732150292) (lf 101717040758936) (lf 101717040758936)) (node (lf 909421) (lf 999900278654992440) (lf 909421) (lf 909421)) (lf 126452897726494)) (node (node (lf 103364831690892) (lf 139653412798566) (lf 103364831690892) (lf 103364831690892)) (node (lf 1035937878814244998) (lf 6789140491931134230550) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7986667575) (lf 112159112331340)) (node (node (lf 3288670247) (lf 891816086956720188) (lf 3288670247) (lf 3288670247)) (node (lf 48934106587207) (lf 1153024869035114522) (lf 48934106587207) (lf 48934106587207)) (lf 3162395) (lf 983070))) (node (node (node (lf 1384581) (lf 981880384332185646) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651726) (lf 8191093037137563779086) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 141302345375905) (lf 8560118003799113007142) (lf 141302345375905) (lf 141302345375905)) (lf 3457383)) (node (node (lf 10403111059) (lf 102262903799866) (lf 10403111059) (lf 10403111059)) (node (lf 103916399583387) (lf 114359946969108) (lf 103916399583387) (lf 103916399583387)) (node (lf 1663147) (lf 999913479236993086) (lf 1663147) (lf 1663147)) (lf 95666572230702)) (node (node (lf 34636696870927) (lf 1144034160575987790) (lf 34636696870927) (lf 34636696870927)) (node (lf 14564270277) (lf 7010591492808599076886) (lf 14564270277) (lf 14564270277)) (lf 14093884496544902529086) (lf 123154362794070)) (node (node (lf 12416589993) (lf 936831195260567564) (lf 12416589993) (lf 12416589993)) (node (lf 15101272217) (lf 6494001599448057430048) (lf 15101272217) (lf 15101272217)) (lf 3457325) (lf 8322203678)))) (node (node (node (node (lf 1335429) (lf 100067101294636) (lf 1335429) (lf 1335429)) (node (lf 33538393350157) (lf 1153049057351761932) (lf 33538393350157) (lf 33538393350157)) (node (lf 1567320846489067596) (lf 1153024869437767712) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 3506491)) (node (node (lf 11476787339) (lf 15435874356) (lf 11476787339) (lf 11476787339)) (node (lf 33538930286613) (lf 1153022669206519822) (lf 33538930286613) (lf 33538930286613)) (node (lf 131407277777095) (lf 7969876242132420296752) (lf 131407277777095) (lf 131407277777095)) (lf 3252619)) (node (node (lf 2214797333) (lf 14630469718) (lf 2214797333) (lf 2214797333)) (node (lf 69823216705567) (lf 114362497417236) (lf 69823216705567) (lf 69823216705567)) (node (lf 7449927727) (lf 1153049061244076102) (lf 7449927727) (lf 7449927727)) (lf 102263507779642)) (node (node (lf 11476967587) (lf 123153624629344) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082829) (lf 1153029266813255702) (lf 114912724082829) (lf 114912724082829)) (lf 3260675) (lf 126452897808486))) (node (node (node (lf 303109) (lf 95663283404846) (lf 303109) (lf 303109)) (node (lf 130303739076749) (lf 7305586271203111387150) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232909873183) (lf 999887084515459104) (lf 52232909873183) (lf 52232909873183)) (lf 3408215)) (node (node (lf 43433863667727) (lf 123157516910646) (lf 43433863667727) (lf 43433863667727)) (node (lf 101717107859607) (lf 1153030365788028942) (lf 101717107859607) (lf 101717107859607)) (node (lf 62129454227497) (lf 8560145035292481929272) (lf 62129454227497) (lf 62129454227497)) (lf 3383707)) (node (node (lf 14698111123) (lf 15033303136) (lf 14698111123) (lf 14698111123)) (node (lf 11953832472922519257092) (lf 6051252714582900473878) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 811059) (lf 1089648)) (node (node (lf 88859811084653856798556166) (lf 846761398985261082) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 123709085556937) (lf 7969714100451206758426) (lf 123709085556937) (lf 123709085556937)) (lf 3211535) (lf 12482723870))) (node (node (node (lf 204817) (lf 139649654702126) (lf 204817) (lf 204817)) (node (lf 91277957943849737030778894) (lf 6789122473134578204686) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 53332555800609) (lf 936857585150640164) (lf 53332555800609) (lf 53332555800609)) (lf 3342685)) (node (node (lf 11879456911) (lf 126456320278586) (lf 11879456911) (lf 11879456911)) (node (lf 101717040758936) (lf 846759197344448532) (lf 101717040758936) (lf 101717040758936)) (node (lf 892971) (lf 1153049060304551992) (lf 892971) (lf 892971)) (lf 9060712478)) (node (node (lf 18144022454287) (lf 1015928) (lf 18144022454287) (lf 18144022454287)) (node (lf 1646665) (lf 6936723451720333836310) (lf 1646665) (lf 1646665)) (lf 1693419988264353848) (lf 9060401230)) (node (node (lf 3825541157) (lf 1044938474623098940) (lf 3825541157) (lf 3825541157)) (node (lf 48934106488855) (lf 1153025968546758682) (lf 48934106488855) (lf 48934106488855)) (lf 3277089) (lf 1008918473160097822))) (node (node (node (lf 1646737) (lf 1035923579860729902) (lf 1646737) (lf 1646737)) (node (lf 62125695688749) (lf 7305658328797149446158) (lf 62125695688749) (lf 62125695688749)) (node (lf 1153045214564843680) (lf 936856485773213734) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342697)) (node (node (lf 1243022086067363844) (lf 119860458373196) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 855787295844155546) (lf 140748226035732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 7584194637) (lf 1153043563148984382) (lf 7584194637) (lf 7584194637)) (lf 1105972)) (node (node (lf 52228882882575) (lf 126451354222670) (lf 52228882882575) (lf 52228882882575)) (node (lf 15638143177) (lf 8191183113528157863958) (lf 15638143177) (lf 15638143177)) (lf 141304358887647) (lf 8926462038)) (node (node (lf 1400875) (lf 8560009903114404757516) (lf 1400875) (lf 1400875)) (node (lf 104576584825608357357961290) (lf 936845490254118944) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211569) (lf 119855089664030)))) (node (node (node (node (lf 1335431) (lf 11543429164) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 792711602964168718) (lf 103915728511147) (lf 103915728511147)) (node (lf 69825498701915) (lf 8560145022098342395936) (lf 69825498701915) (lf 69825498701915)) (lf 3178821)) (node (node (lf 9887652990688889487364) (lf 17046683700) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11363464596172608782356) (lf 8560136005003482988558) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 130857454854310) (lf 1153030368069730352) (lf 130857454854310) (lf 130857454854310)) (lf 3449251)) (node (node (lf 5972959257) (lf 983126) (lf 5972959257) (lf 5972959257)) (node (lf 105015911309487) (lf 17181573140) (lf 105015911309487) (lf 105015911309487)) (node (lf 17114718439) (lf 122059750096988) (lf 17114718439) (lf 17114718439)) (lf 1089614)) (node (node (lf 55528894341157) (lf 8322482276) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306155323533) (lf 999913476552638486) (lf 130306155323533) (lf 130306155323533)) (lf 3383707) (lf 139647037456508))) (node (node (node (lf 1613957) (lf 100067235512366) (lf 1613957) (lf 1613957)) (node (lf 8707709976289488486540) (lf 8559964868217642598414) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 69825364418591) (lf 1153049058693939232) (lf 69825364418591) (lf 69825364418591)) (lf 3178841)) (node (node (lf 79174434898054) (lf 12214796342) (lf 79174434898054) (lf 79174434898054)) (node (lf 101167352037526) (lf 140751448162318) (lf 101167352037526) (lf 101167352037526)) (node (lf 108807456308923179341512744) (lf 8191246182614638837816) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3506559)) (node (node (lf 981886983751221386) (lf 15435874404) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13758963909) (lf 7010483406417541988374) (lf 13758963909) (lf 13758963909)) (lf 8121147495) (lf 1106040)) (node (node (lf 127005875298467) (lf 846767996055027750) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912656949392) (lf 7010555466210603302938) (lf 114912656949392) (lf 114912656949392)) (lf 3195157) (lf 13690830878))) (node (node (node (lf 598057) (lf 95663283617838) (lf 598057) (lf 598057)) (node (lf 105015240155279) (lf 936836692953006094) (lf 105015240155279) (lf 105015240155279)) (node (lf 141302345490649) (lf 140751448342564) (lf 141302345490649) (lf 141302345490649)) (lf 3490145)) (node (node (lf 14026940557) (lf 139650460008506) (lf 14026940557) (lf 14026940557)) (node (lf 33539064487979) (lf 999881586956746772) (lf 33539064487979) (lf 33539064487979)) (node (lf 811051) (lf 999913479102775356) (lf 811051) (lf 811051)) (lf 11543085061)) (node (node (lf 34636831121431) (lf 112158508351564) (lf 34636831121431) (lf 34636831121431)) (node (lf 5973286981) (lf 6936768487716607623190) (lf 5973286981) (lf 5973286981)) (lf 1007675) (lf 126452897726542)) (node (node (lf 7046897705) (lf 17181573219) (lf 7046897705) (lf 7046897705)) (node (lf 103367511432038389123694614) (lf 999883785980575770) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3309861) (lf 7516831774))) (node (node (node (lf 7379454317793767374980) (lf 12214255668) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524526761) (lf 1153012773601722382) (lf 97318524526761) (lf 97318524526761)) (node (lf 843875) (lf 8560262118987189125158) (lf 843875) (lf 843875)) (lf 3457387)) (node (node (lf 84022336846697872777953286) (lf 13691125836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 33539064504365) (lf 114360349671444) (lf 33539064504365) (lf 33539064504365)) (node (lf 8389501005) (lf 114362363379780) (lf 8389501005) (lf 8389501005)) (lf 8926494772)) (node (node (lf 53328528793617) (lf 1144034160575987798) (lf 53328528793617) (lf 53328528793617)) (node (lf 6107553867) (lf 7305757412386998288406) (lf 6107553867) (lf 6107553867)) (lf 140754603065566) (lf 139647037456470)) (node (node (lf 11745468587) (lf 1153011673955860492) (lf 11745468587) (lf 11745468587)) (node (lf 104576584825607806998102042) (lf 1153018272367902752) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3424565) (lf 123153624596510))))) (node (node (node (node (node (lf 155659) (lf 126451891093534) (lf 155659) (lf 155659)) (node (lf 12550791339) (lf 1153024868095590412) (lf 12550791339) (lf 12550791339)) (node (lf 14698496154) (lf 828750298540867616) (lf 14698496154) (lf 14698496154)) (lf 3211577)) (node (node (lf 5033271307) (lf 102262098051124) (lf 5033271307) (lf 5033271307)) (node (lf 97318457376912) (lf 8560081961807954444302) (lf 97318457376912) (lf 97318457376912)) (node (lf 13134568226422340206628) (lf 936849889374437424) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3441009)) (node (node (lf 100065759912070) (lf 14630469710) (lf 100065759912070) (lf 100065759912070)) (node (lf 12685099180) (lf 140749299908628) (lf 12685099180) (lf 12685099180)) (node (lf 1957999) (lf 972891882009591878) (lf 1957999) (lf 1957999)) (lf 100064618741814)) (node (node (lf 10625756950164884619280) (lf 9371954915616207143002) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 51132458639373) (lf 1153024868766679062) (lf 51132458639373) (lf 51132458639373)) (lf 2105598) (lf 119855828140122))) (node (node (node (lf 1335443) (lf 11543642156) (lf 1335443) (lf 1335443)) (node (lf 103915728511141) (lf 140747017977870) (lf 103915728511141) (lf 103915728511141)) (node (lf 69825498701903) (lf 972891879459455008) (lf 69825498701903) (lf 69825498701903)) (lf 3162439)) (node (node (lf 11611021453) (lf 102266795671606) (lf 11611021453) (lf 11611021453)) (node (lf 34638307581975) (lf 8560145012202737745934) (lf 34638307581975) (lf 34638307581975)) (node (lf 57731273498665) (lf 1153040263674527792) (lf 57731273498665) (lf 57731273498665)) (lf 3391869)) (node (node (lf 12416458905) (lf 126458467762266) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044470) (lf 6936669408524805292054) (lf 139650796044470) (lf 139650796044470)) (node (lf 1657386792662171696) (lf 140753059315816) (lf 1657386792662171696) (lf 1657386792662171696)) (lf 14630838362)) (node (node (lf 774711505958748292) (lf 846753702403866636) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1062962225558880396) (lf 8560289131788860375062) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3293449) (lf 95665565057054))) (node (node (node (lf 1171591) (lf 119858445107246) (lf 1171591) (lf 1171591)) (node (lf 34637904994347) (lf 7010456380421731205134) (lf 34637904994347) (lf 34637904994347)) (node (lf 139653010940122) (lf 1153018272636338212) (lf 139653010940122) (lf 139653010940122)) (lf 3342681)) (node (node (lf 2214731791) (lf 100063880609846) (lf 2214731791) (lf 2214731791)) (node (lf 66524279119913) (lf 8560289127390813863950) (lf 66524279119913) (lf 66524279119913)) (node (lf 128108541313192) (lf 8191327247407931654200) (lf 128108541313192) (lf 128108541313192)) (lf 9060335646)) (node (node (lf 103364831690892) (lf 15435956326) (lf 103364831690892) (lf 103364831690892)) (node (lf 98530627489893313900199942) (lf 8191075027137100775446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8523800631) (lf 17046757502)) (node (node (lf 8486322024707295297670) (lf 140749837197368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 5839151123) (lf 828747000005984282) (lf 5839151123) (lf 5839151123)) (lf 3211543) (lf 819230))) (node (node (node (lf 1646727) (lf 95665833820206) (lf 1646727) (lf 1646727)) (node (lf 7010555477762724118670) (lf 1153009475066789902) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 141302345441489) (lf 8560081975002093977638) (lf 141302345441489) (lf 141302345441489)) (lf 3359079)) (node (node (lf 1543675923) (lf 1008908578629353530) (lf 1543675923) (lf 1543675923)) (node (lf 94905178124557991190806554) (lf 792721498568917012) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1941675) (lf 1153043563014766652) (lf 1941675) (lf 1941675)) (lf 11678031918)) (node (node (lf 17044242358287) (lf 7516897358) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564270279) (lf 8560081966206000955414) (lf 14564270279) (lf 14564270279)) (lf 14020088513050138345532) (lf 139646903238734)) (node (node (lf 11879653541) (lf 882782497342128140) (lf 11879653541) (lf 11879653541)) (node (lf 12691900403601495359512) (lf 936838893184253984) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 3309863) (lf 123151745466398)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8322482206) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1417261) (lf 140751448145932) (lf 1417261) (lf 1417261)) (node (lf 68725987057741) (lf 936852087323983904) (lf 68725987057741) (lf 68725987057741)) (lf 3391803)) (node (node (lf 11476770955) (lf 14630469684) (lf 11476770955) (lf 11476770955)) (node (lf 3959873587) (lf 936849887092736014) (lf 3959873587) (lf 3959873587)) (node (lf 108203214782563847118798918) (lf 8191210149419573297200) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391859)) (node (node (lf 2214797335) (lf 983118) (lf 2214797335) (lf 2214797335)) (node (lf 69823216705591) (lf 140750105313300) (lf 69823216705591) (lf 69823216705591)) (node (lf 7584210991) (lf 140751448621126) (lf 7584210991) (lf 7584210991)) (lf 12483354682)) (node (node (lf 123156108083344) (lf 119855089909850) (lf 123156108083344) (lf 123156108083344)) (node (lf 12249124504285601153036) (lf 8560145016600784257046) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 3162371) (lf 8926494820))) (node (node (node (lf 1089541) (lf 94565516886060) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 6789077437138304417806) (lf 130304007577741) (lf 130304007577741)) (node (lf 69825364451415) (lf 140751448309792) (lf 69825364451415) (lf 69825364451415)) (lf 3440975)) (node (node (lf 1171471) (lf 12214452278) (lf 1171471) (lf 1171471)) (node (lf 93696104730988573316399126) (lf 936857583674245134) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66527500754985) (lf 936852088934596664) (lf 66527500754985) (lf 66527500754985)) (lf 3506557)) (node (node (lf 50031738740763) (lf 139652607492186) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 693636812161368086) (lf 13356277955) (lf 13356277955)) (node (lf 974931) (lf 1153049062854688862) (lf 974931) (lf 974931)) (lf 1089636)) (node (node (lf 30239724216359) (lf 103360737280020) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322920480632667160590) (lf 7010483408616565243930) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 3260685) (lf 7516618782))) (node (node (node (lf 204807) (lf 11677859886) (lf 204807) (lf 204807)) (node (lf 34637904994319) (lf 1153006176531857422) (lf 34637904994319) (lf 34637904994319)) (node (lf 53332690051161) (lf 8560145024297365651492) (lf 53332690051161) (lf 53332690051161)) (lf 3473755)) (node (node (lf 3288604689) (lf 119859250413626) (lf 3288604689) (lf 3288604689)) (node (lf 12416630952) (lf 720658405899026452) (lf 12416630952) (lf 12416630952)) (node (lf 893027) (lf 1044936275599786040) (lf 893027) (lf 893027)) (lf 8926396446)) (node (node (lf 12617728140) (lf 983152) (lf 12617728140) (lf 12617728140)) (node (lf 1035937878814244998) (lf 6936714444521079078934) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 66527500640313) (lf 112159112429644)) (node (node (lf 3825541159) (lf 114361826566204) (lf 3825541159) (lf 3825541159)) (node (lf 48934106587159) (lf 7969849208440028119066) (lf 48934106587159) (lf 48934106587159)) (lf 3178785) (lf 1015838))) (node (node (node (lf 1646725) (lf 981880384600621102) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715618958) (lf 8560027918612425900046) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1153045214564909264) (lf 1153022670817132582) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3506535)) (node (node (lf 10335994003) (lf 1144016568390123578) (lf 10335994003) (lf 10335994003)) (node (lf 105015911211163) (lf 87967104499732) (lf 105015911211163) (lf 105015911211163)) (node (lf 130857723052202) (lf 140751448555582) (lf 130857723052202) (lf 130857723052202)) (lf 95666572296238)) (node (node (lf 52228882915343) (lf 1144037459110920270) (lf 52228882915343) (lf 52228882915343)) (node (lf 15638012101) (lf 7305739397988488773654) (lf 15638012101) (lf 15638012101)) (lf 14093884496544902398014) (lf 8926298198)) (node (node (lf 15637815465) (lf 8191029985643268849676) (lf 15637815465) (lf 15637815465)) (node (lf 123159866572952) (lf 936839992695898144) (lf 123159866572952) (lf 123159866572952)) (lf 3522861) (lf 139646433148958)))) (node (node (node (node (lf 1597573) (lf 102266124582956) (lf 1597573) (lf 1597573)) (node (lf 33538124849165) (lf 675618010907705358) (lf 33538124849165) (lf 33538124849165)) (node (lf 1826911) (lf 7969849211738563002400) (lf 1826911) (lf 1826911)) (lf 3522875)) (node (node (lf 13624270987) (lf 917556) (lf 13624270987) (lf 13624270987)) (node (lf 31339638464533) (lf 936852086116024334) (lf 31339638464533) (lf 31339638464533)) (node (lf 128108608413863) (lf 1153029268558086192) (lf 128108608413863) (lf 128108608413863)) (lf 3375481)) (node (node (lf 3825410069) (lf 15033172054) (lf 3825410069) (lf 3825410069)) (node (lf 34638307647519) (lf 13959397396) (lf 34638307647519) (lf 34638307647519)) (node (lf 8523735119) (lf 118761215197272) (lf 8523735119) (lf 8523735119)) (lf 102263641997370)) (node (node (lf 11476983971) (lf 126451891093604) (lf 11476983971) (lf 11476983971)) (node (lf 112713566560397) (lf 936857584211116054) (lf 112713566560397) (lf 112713566560397)) (lf 3416479) (lf 126452763656294))) (node (node (node (lf 565253) (lf 95664222928942) (lf 565253) (lf 565253)) (node (lf 6936768500368374268044) (lf 936831195394785294) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 69825364451359) (lf 140748226527264) (lf 69825364451359) (lf 69825364451359)) (lf 3424599)) (node (node (lf 81604190059559036492267526) (lf 12214632502) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 105015642742935) (lf 114358739501070) (lf 105015642742935) (lf 105015642742935)) (node (lf 66527500738601) (lf 936856486981173304) (lf 66527500738601) (lf 66527500738601)) (lf 3408255)) (node (node (lf 12550627467) (lf 15033368672) (lf 12550627467) (lf 12550627467)) (node (lf 11953940559313576148996) (lf 6493974572352735019030) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 679987) (lf 917511)) (node (node (lf 88859811120682653817520134) (lf 846764697520144416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 123709085556881) (lf 720660608948895770) (lf 123709085556881) (lf 123709085556881)) (lf 3244303) (lf 102259816349726))) (node (node (node (lf 598033) (lf 8043699246124900122670) (lf 598033) (lf 598033)) (node (lf 105015240155307) (lf 6936696425724523053070) (lf 105015240155307) (lf 105015240155307)) (node (lf 1585320401457348696) (lf 114360215896100) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3318163)) (node (node (lf 14026940559) (lf 12483166266) (lf 14026940559) (lf 14026940559)) (node (lf 12416516248) (lf 855766396733407252) (lf 12416516248) (lf 12416516248)) (node (lf 909387) (lf 1153025970828460092) (lf 909387) (lf 909387)) (lf 139646903238686)) (node (node (lf 34636831121435) (lf 17046683768) (lf 34636831121435) (lf 34636831121435)) (node (lf 4899528773) (lf 7305658333195195957270) (lf 4899528773) (lf 4899528773)) (lf 1024123) (lf 119855693643854)) (node (node (lf 7046766629) (lf 114361960783934) (lf 7046766629) (lf 7046766629)) (node (lf 52232641372183) (lf 1153030366593335322) (lf 52232641372183) (lf 52232641372183)) (lf 3178789) (lf 112158508154910))) (node (node (node (lf 1384601) (lf 1035923580129165358) (lf 1384601) (lf 1384601)) (node (lf 62125695688721) (lf 936839991487938574) (lf 62125695688721) (lf 62125695688721)) (node (lf 9445746397715736690848) (lf 936857585284857894) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3359083)) (node (node (lf 1237015) (lf 123158993305676) (lf 1237015) (lf 1237015)) (node (lf 103366643761306) (lf 792723697592205332) (lf 103366643761306) (lf 103366643761306)) (node (lf 7584194605) (lf 1153049060707205182) (lf 7584194605) (lf 7584194605)) (lf 6711312391)) (node (node (lf 52231030431767) (lf 8322416718) (lf 52231030431767) (lf 52231030431767)) (node (lf 1663051) (lf 8560117995003019984918) (lf 1663051) (lf 1663051)) (lf 141304358887615) (lf 9060679766)) (node (node (lf 3154485291) (lf 1153009474932572172) (lf 3154485291) (lf 3154485291)) (node (lf 104576584825608357357961242) (lf 7969786161343779700768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3244337) (lf 1144034160575987742)))) (node (node (node (node (lf 1597575) (lf 119858310889516) (lf 1597575) (lf 1597575)) (node (lf 97318390292621) (lf 855761998686879758) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332690034719) (lf 1153025968949411872) (lf 53332690034719) (lf 53332690034719)) (lf 3195205)) (node (node (lf 9887797105876965343236) (lf 7516897332) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11363446580124630417428) (lf 1153024868229808142) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 130857387475110) (lf 114361021202480) (lf 130857387475110) (lf 130857387475110)) (lf 3473785)) (node (node (lf 5973155865) (lf 1015894) (lf 5973155865) (lf 5973155865)) (node (lf 140200551866551) (lf 140752387293204) (lf 140200551866551) (lf 140200551866551)) (node (lf 16040911023) (lf 127557308317788) (lf 16040911023) (lf 16040911023)) (lf 1105998)) (node (node (lf 88253503491431971867082756) (lf 126452159610982) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 1044949472826425366) (lf 130305886822541) (lf 130305886822541)) (lf 3178761) (lf 11543085086))) (node (node (node (lf 122887) (lf 102266258800686) (lf 122887) (lf 122887)) (node (lf 8707709974640019669132) (lf 1153003977508569102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 69825364353055) (lf 6789194542823244169252) (lf 69825364353055) (lf 69825364353055)) (lf 3211609)) (node (node (lf 95667176464518) (lf 12214829110) (lf 95667176464518) (lf 95667176464518)) (node (lf 104465886920854) (lf 8191327224318187470862) (lf 104465886920854) (lf 104465886920854)) (node (lf 108807751456828358694338600) (lf 8560181064089500958776) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3539327)) (node (node (lf 10805797005) (lf 917604) (lf 10805797005) (lf 10805797005)) (node (lf 918844288368394372) (lf 7305631311597431685142) (lf 918844288368394372) (lf 918844288368394372)) (lf 8121147479) (lf 1089660)) (node (node (lf 127005875364007) (lf 114360350171174) (lf 127005875364007) (lf 127005875364007)) (node (lf 123159329734800) (lf 936845489851465754) (lf 123159329734800) (lf 123159329734800)) (lf 3277077) (lf 639006))) (node (node (node (lf 79791760605869320014184452) (lf 1035923578652573742) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 131404458762415) (lf 7969714093854136991758) (lf 131404458762415) (lf 131404458762415)) (node (lf 123710025179297) (lf 999889283538714660) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 11879587985) (lf 102262098214970) (lf 11879587985) (lf 11879587985)) (node (lf 94905178124558541550665770) (lf 140747554865172) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 614443) (lf 140751448539196) (lf 614443) (lf 614443)) (lf 11543814188)) (node (node (lf 52229017165847) (lf 112158508515404) (lf 52229017165847) (lf 52229017165847)) (node (lf 7047028805) (lf 7010555464011580047382) (lf 7047028805) (lf 7047028805)) (lf 1711436586065690716) (lf 8926396494)) (node (node (lf 11342766245) (lf 5903597691702104670220) (lf 11342766245) (lf 11342766245)) (node (lf 1777753) (lf 1153043560733065242) (lf 1777753) (lf 1777753)) (lf 3162407) (lf 8053702686))) (node (node (node (lf 1138699) (lf 12482723892) (lf 1138699) (lf 1138699)) (node (lf 97318524526737) (lf 7010555459613533536270) (lf 97318524526737) (lf 97318524526737)) (node (lf 811075) (lf 1153040263003439142) (lf 811075) (lf 811075)) (lf 3506539)) (node (node (lf 84023517438318590189256710) (lf 13691191372) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 68723570860085) (lf 828759092217905172) (lf 68723570860085) (lf 68723570860085)) (node (lf 8389500973) (lf 1044949475913433156) (lf 8389500973) (lf 8389500973)) (lf 12214902838)) (node (node (lf 1297054836638023696) (lf 1144037459110920278) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14698520779) (lf 936852086652895254) (lf 14698520779) (lf 14698520779)) (lf 140754603065534) (lf 119855693725786)) (node (node (lf 11611234467) (lf 936845488911941644) (lf 11611234467) (lf 11611234467)) (node (lf 122610245001371) (lf 6936804522011184791584) (lf 122610245001371) (lf 122610245001371)) (lf 3408183) (lf 1144037459110920222))))) (node (node (node (node (node (lf 286731) (lf 126452159528990) (lf 286731) (lf 286731)) (node (lf 11745452171) (lf 936856484028383244) (lf 11745452171) (lf 11745452171)) (node (lf 53332555817037) (lf 8191183119025716002848) (lf 53332555817037) (lf 53332555817037)) (lf 3227961)) (node (node (lf 1812062219) (lf 13690830900) (lf 1812062219) (lf 1812062219)) (node (lf 97318323159184) (lf 1153018271159943182) (lf 97318323159184) (lf 97318323159184)) (node (lf 13134568224772871192612) (lf 8560118009296671146032) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3457393)) (node (node (lf 100065692762246) (lf 15033172046) (lf 100065692762246) (lf 100065692762246)) (node (lf 1564735) (lf 114361557778452) (lf 1564735) (lf 1564735)) (node (lf 7584211047) (lf 114362497597510) (lf 7584211047) (lf 7584211047)) (lf 100064484622390)) (node (node (lf 1297089471455625232) (lf 1035947767908565082) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12249124504285601153092) (lf 936853186164539414) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 17249059040) (lf 1144037459715145824))) (node (node (node (lf 1597587) (lf 11543707692) (lf 1597587) (lf 1597587)) (node (lf 97318390243469) (lf 5682272792713718054926) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332689936415) (lf 114359947460640) (lf 53332689936415) (lf 53332689936415)) (lf 3260743)) (node (node (lf 13758505101) (lf 8264979114614571089974) (lf 13758505101) (lf 13758505101)) (node (lf 93696104730989123407855654) (lf 1153025967741452302) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66528037642343) (lf 140749300269104) (lf 66528037642343) (lf 66528037642343)) (lf 3416479)) (node (node (lf 14563942553) (lf 14630649946) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044462) (lf 7010456384819777716246) (lf 139650796044462) (lf 139650796044462)) (node (lf 1657386792662138928) (lf 1153049062452035672) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 15033475168)) (node (node (lf 92370051022980) (lf 720654012348891150) (lf 92370051022980) (lf 92370051022980)) (node (lf 1062963875027648652) (lf 1153043560464629782) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3326217) (lf 102258474123294))) (node (node (node (lf 1237127) (lf 123156980039726) (lf 1237127) (lf 1237127)) (node (lf 26941189349391) (lf 7305604285601620901902) (lf 26941189349391) (lf 26941189349391)) (node (lf 17047486687) (lf 936849888569131044) (lf 17047486687) (lf 17047486687)) (lf 3359067)) (node (node (lf 3288473615) (lf 112162668904506) (lf 3288473615) (lf 3288473615)) (node (lf 11511025036863824265240) (lf 1153043559927758862) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 128108541313192) (lf 8560262128882793775160) (lf 128108541313192) (lf 128108541313192)) (lf 9060401182)) (node (node (lf 10738679948) (lf 15436021862) (lf 10738679948) (lf 10738679948)) (node (lf 98531217821732469624815622) (lf 8560009908611962896406) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 7986798679) (lf 112159112151116)) (node (node (lf 1384489) (lf 855787289937690684) (lf 1384489) (lf 1384489)) (node (lf 1777861) (lf 8191183115727181119514) (lf 1777861) (lf 1777861)) (lf 3227927) (lf 15435874334))) (node (node (node (lf 1187973) (lf 8265123225404600696878) (lf 1187973) (lf 1187973)) (node (lf 8781505959783715651750) (lf 6493992582353198022670) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622460577) (lf 1153018272770555942) (lf 123709622460577) (lf 123709622460577)) (lf 3408231)) (node (node (lf 1812111379) (lf 102262098395194) (lf 1812111379) (lf 1812111379)) (node (lf 105016045559979) (lf 828750296124751892) (lf 105016045559979) (lf 105016045559979)) (node (lf 1958091) (lf 1153049060572987452) (lf 1958091) (lf 1958091)) (lf 11678048302)) (node (node (lf 34636696870935) (lf 139646433149006) (lf 34636696870935) (lf 34636696870935)) (node (lf 15638012103) (lf 1153018271696814102) (lf 15638012103) (lf 15638012103)) (lf 2089087) (lf 139647037456462)) (node (node (lf 12416524453) (lf 114358604693516) (lf 12416524453) (lf 12416524453)) (node (lf 12691900407449987383320) (lf 8191093047033168429088) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 3326247) (lf 7516897310)))) (node (node (node (node (lf 1138821) (lf 95669054717996) (lf 1138821) (lf 1138821)) (node (lf 33538393350181) (lf 1153040261258608652) (lf 33538393350181) (lf 33538393350181)) (node (lf 1567305453124927564) (lf 846764697050382368) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 3440955)) (node (node (lf 13624254603) (lf 15033172020) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 828740402936217614) (lf 31339638579237) (lf 31339638579237)) (node (lf 108203214782563847118798886) (lf 1153025970023153712) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424627)) (node (node (lf 3825410071) (lf 1015886) (lf 3825410071) (lf 3825410071)) (node (lf 34638576082975) (lf 1044939574134423572) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523735143) (lf 1153040265150922822) (lf 8523735143) (lf 8523735143)) (lf 102263507501114)) (node (node (lf 2617548835) (lf 1144034160576266330) (lf 2617548835) (lf 2617548835)) (node (lf 12249124504285601103884) (lf 1153025968278323222) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 3195139) (lf 139646903238756))) (node (node (node (lf 106501) (lf 11677368366) (lf 106501) (lf 106501)) (node (lf 103915460010125) (lf 6936651389728249266190) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232909938719) (lf 8560262115688654241824) (lf 52232909938719) (lf 52232909938719)) (lf 3457359)) (node (node (lf 43432789811215) (lf 12214517814) (lf 43432789811215) (lf 43432789811215)) (node (lf 105015777091751) (lf 8191246159524894654478) (lf 105015777091751) (lf 105015777091751)) (node (lf 66528037642341) (lf 1153024871048380472) (lf 66528037642341) (lf 66528037642341)) (lf 3539325)) (node (node (lf 10404368998033136959498) (lf 15033204832) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 8191048005539336503318) (lf 13624729795) (lf 13624729795)) (lf 974899) (lf 15436144742)) (node (node (lf 56628540203047) (lf 13959454740) (lf 56628540203047) (lf 56628540203047)) (node (lf 12322920488879339945998) (lf 7305631313796454940698) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 3293453) (lf 837769590141796382))) (node (node (node (lf 335879) (lf 11677925422) (lf 335879) (lf 335879)) (node (lf 34637770711055) (lf 6051252710184853962766) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332690051105) (lf 936856485638996004) (lf 53332690051105) (lf 53332690051105)) (lf 3490139)) (node (node (lf 9731956877) (lf 123157785346106) (lf 9731956877) (lf 9731956877)) (node (lf 12416630936) (lf 738672804676943892) (lf 12416630936) (lf 12416630936)) (node (lf 1007725) (lf 140749837140024) (lf 1007725) (lf 1007725)) (lf 9060614174)) (node (node (lf 12617777292) (lf 1015920) (lf 12617777292) (lf 12617777292)) (node (lf 126457260597382) (lf 936838892513165334) (lf 126457260597382) (lf 126457260597382)) (lf 1693419988264484952) (lf 112159112495180)) (node (node (lf 7046766631) (lf 972880880249536572) (lf 7046766631) (lf 7046766631)) (node (lf 52232775721031) (lf 855768597770256410) (lf 52232775721031) (lf 52232775721031)) (lf 3211553) (lf 17046683678))) (node (node (node (lf 1253521) (lf 1008901982364893230) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 1153011674090078222) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1013431976446263456) (lf 1153024869840420902) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3539303)) (node (node (lf 1243006692703223812) (lf 13690847308) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 104466222637226) (lf 999887084514967572) (lf 104466222637226) (lf 104466222637226)) (node (lf 7584194661) (lf 8560262132181328658494) (lf 7584194661) (lf 7584194661)) (lf 102263507337268)) (node (node (lf 52231030431771) (lf 126450683117646) (lf 52231030431771) (lf 52231030431771)) (node (lf 14564335817) (lf 936849887629606934) (lf 14564335817) (lf 14564335817)) (lf 14093884496544365527102) (lf 8926396502)) (node (node (lf 15637881001) (lf 6493974566855176880140) (lf 15637881001) (lf 15637881001)) (node (lf 1794139) (lf 6789194540624220913696) (lf 1794139) (lf 1794139)) (lf 3457327) (lf 1008926169741606942)))) (node (node (node (node (lf 1138823) (lf 112161729380396) (lf 1138823) (lf 1138823)) (node (lf 90673421238059478307651620) (lf 693632409685622798) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 53332690034775) (lf 855771896305139744) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 13624369291) (lf 983092) (lf 13624369291) (lf 13624369291)) (node (lf 33538661720085) (lf 846754801445732366) (lf 33538661720085) (lf 33538661720085)) (node (lf 131407143297191) (lf 936857585955946544) (lf 131407143297191) (lf 131407143297191)) (lf 3408249)) (node (node (lf 5972893717) (lf 15435874390) (lf 5972893717) (lf 5972893717)) (node (lf 69823216672799) (lf 122059750096916) (lf 69823216672799) (lf 69823216672799)) (node (lf 8523735087) (lf 999917878491463768) (lf 8523735087) (lf 8523735087)) (lf 102263507877946)) (node (node (lf 93469629776035) (lf 126452159529060) (lf 93469629776035) (lf 93469629776035)) (node (lf 130306155323589) (lf 8191246163922941165590) (lf 130306155323589) (lf 130306155323589)) (lf 3514795) (lf 126452897906790))) (node (node (node (lf 1155205) (lf 1035923578652360750) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488486564) (lf 675618015605342222) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 69825364418639) (lf 8560289137286418513952) (lf 69825364418639) (lf 69825364418639)) (lf 3473751)) (node (node (lf 81605370651179753903570950) (lf 126456051843126) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 104465954168998) (lf 999913476015767566) (lf 104465954168998) (lf 104465954168998)) (node (lf 66528037642313) (lf 936857586492817464) (lf 66528037642313) (lf 66528037642313)) (lf 3441023)) (node (node (lf 14698111115) (lf 15033401440) (lf 14698111115) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 6789122477532624715798) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 13651140118577370775602) (lf 1106032)) (node (node (lf 100617059360931) (lf 846766896543399972) (lf 100617059360931) (lf 100617059360931)) (node (lf 123159329734856) (lf 8191075029336124031002) (lf 123159329734856) (lf 123159329734856)) (lf 3260687) (lf 102262098051102))) (node (node (node (lf 335897) (lf 8265060175009817395246) (lf 335897) (lf 335897)) (node (lf 105015240155303) (lf 7010483402019495477262) (lf 105015240155303) (lf 105015240155303)) (node (lf 1585320401457348640) (lf 999913477492162596) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3375457)) (node (node (lf 10805715085) (lf 12483231802) (lf 10805715085) (lf 10805715085)) (node (lf 1531963) (lf 891795194289242132) (lf 1531963) (lf 1531963)) (node (lf 909355) (lf 1153029269363392572) (lf 909355) (lf 909355)) (lf 139647037456414)) (node (node (lf 52229017165851) (lf 17046683772) (lf 52229017165851) (lf 52229017165851)) (node (lf 5973286983) (lf 8191102048734865047574) (lf 5973286983) (lf 5973286983)) (lf 1040507) (lf 8926298190)) (node (node (lf 3825606697) (lf 999907975571947590) (lf 3825606697) (lf 3825606697)) (node (lf 103367511432038939215151174) (lf 999913476821073946) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3195173) (lf 5772001310))) (node (node (node (lf 1646745) (lf 95665834033198) (lf 1646745) (lf 1646745)) (node (lf 62125695672337) (lf 8191102044336818536462) (lf 62125695672337) (lf 62125695672337)) (node (lf 1153045214162190496) (lf 999913477626380326) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3391851)) (node (node (lf 30238650327059) (lf 13691027532) (lf 30238650327059) (lf 30238650327059)) (node (lf 104466155389082) (lf 882795691481792532) (lf 104466155389082) (lf 104466155389082)) (node (lf 8389501029) (lf 936857587298123844) (lf 8389501029) (lf 8389501029)) (lf 8926462004)) (node (node (lf 52231030431759) (lf 8322482254) (lf 52231030431759) (lf 52231030431759)) (node (lf 5302231115) (lf 1153022669743390742) (lf 5302231115) (lf 5302231115)) (lf 141304358756543) (lf 9060712534)) (node (node (lf 3959791659) (lf 936838891842076684) (lf 3959791659) (lf 3959791659)) (node (lf 104576584825608357357895706) (lf 8191147090228696973344) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260721) (lf 123152013983774)))) (node (node (node (node (lf 1204363) (lf 123156845821996) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 114358738911246) (lf 103915460059301) (lf 103915460059301)) (node (lf 53332690001999) (lf 936856485370560544) (lf 53332690001999) (lf 53332690001999)) (lf 3227973)) (node (node (lf 9887797121270128132100) (lf 139646433148980) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11363464594523139899412) (lf 936853185627668494) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1908841) (lf 999913478297468976) (lf 1908841) (lf 1908841)) (lf 3187075)) (node (node (lf 10805780631) (lf 17046683734) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866543) (lf 140753058463764) (lf 140200551866543) (lf 140200551866543)) (node (lf 17114718383) (lf 17181573212) (lf 17114718383) (lf 17114718383)) (lf 1089622)) (node (node (lf 88255274378863047984037892) (lf 126452159676518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1062963875027697860) (lf 140751448227862) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 3211529) (lf 94566053412894))) (node (node (node (lf 188423) (lf 112161863598126) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 5903651735997144842254) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 140202833862875) (lf 6936768495413189017636) (lf 140202833862875) (lf 140202833862875)) (lf 3227993)) (node (node (lf 95667109314694) (lf 139650191573046) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515577) (lf 1153040261392826382) (lf 1515577) (lf 1515577)) (node (lf 15638249672) (lf 999913478834339896) (lf 15638249672) (lf 15638249672)) (lf 100064618266654)) (node (node (lf 12684894363) (lf 983140) (lf 12684894363) (lf 12684894363)) (node (lf 1630279) (lf 936836693489877014) (lf 1630279) (lf 1630279)) (lf 8121147447) (lf 1015815)) (node (node (lf 6715398561535624495238) (lf 846773493613166640) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 123159329702032) (lf 792718202986954778) (lf 123159329702032) (lf 123159329702032)) (lf 3293461) (lf 704542))) (node (node (node (lf 1187975) (lf 95665028448302) (lf 1187975) (lf 1187975)) (node (lf 105015105904783) (lf 720654011879129102) (lf 105015105904783) (lf 105015105904783)) (node (lf 141302345490641) (lf 1153043561404153892) (lf 141302345490641) (lf 141302345490641)) (lf 3391845)) (node (node (lf 14027071633) (lf 102262098280506) (lf 14027071633) (lf 14027071633)) (node (lf 94905178124558541550665754) (lf 720660604922314772) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 109412288176133264657432618) (lf 1153040264479834172) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 11543830572)) (node (node (lf 34636831121423) (lf 119852807929934) (lf 34636831121423) (lf 34636831121423)) (node (lf 7047159881) (lf 936845489583030294) (lf 7047159881) (lf 7047159881)) (lf 1711436586065690684) (lf 9060614222)) (node (node (lf 11879653543) (lf 6493893502061884063756) (lf 11879653543) (lf 11879653543)) (node (lf 66526963769431) (lf 1153049058291286042) (lf 66526963769431) (lf 66526963769431)) (lf 3211559) (lf 8322138142))) (node (node (node (lf 1006739467) (lf 102260353220660) (lf 1006739467) (lf 1006739467)) (node (lf 797232803100295312) (lf 936845489046159374) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 811043) (lf 1153049059096592422) (lf 811043) (lf 811043)) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 13691224140) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 846773490995822612) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315497005) (lf 140751448604740) (lf 7315497005) (lf 7315497005)) (lf 12214919222)) (node (node (lf 10625756950164884619280) (lf 126450683117654) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14698504387) (lf 7969840199041750106134) (lf 14698504387) (lf 14698504387)) (lf 140754602934462) (lf 119855693824090)) (node (node (lf 12550774955) (lf 1153018271025725452) (lf 12550774955) (lf 12550774955)) (node (lf 14899962058) (lf 7010591498306157215776) (lf 14899962058) (lf 14899962058)) (lf 3424567) (lf 126450683117598))))))
set_option maxRecDepth 524288 in
private def p20657 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14d42ab82e109ba14bc26b85710c931ad4353864907f536962ab8da485bb156c16e42e58ab60b9216fc55b05bd0b8e2ad82e28abb15542ae45638aaa158a69cc5551a7115c62ab857087ef15641fb43fb8ab20fea1f9c55907e50fd62ac83f487f315641fc448588f21212243c479090d38760258e1c9c37011470d4de7808e379a6e2c0451b8936ae2808daa9b63147c6d84d75809635d2141c0470505365628a8d94869b078c1a641bf809206fa0e0c0490381070e02481c2838b01240e2435180960d421a5c04b06950d260258348869f012c1a74d2f809634ba05fc045017d040e0238102820f011c0834105808e041205ec045017902e602280b88177011405d40ab806e02aa080c0470201069601c81a4835300e40d441a78072069a19ec03b0679351e2aa8d469c3f011470f498f8aaa263a4fdc213041e27ea2c6c58d0019389605c80931c4702542764bdf9592054c5ef4e21929e214413988289a67053c0a4808b015518c62ab8515075e15c469986309c3f035470d4e1d865e0d2a70dc09501753866102831b04d5385e27c819b042d263e2ac8557131d38561bb83ae98e32a9c1258c709c2707fc181813d047538464a4834312392f9e5f38aef052a301a707c04700920af2706c47b0a2615240d7848e9c1713dc2afc5550abd17ae34485ea9c13312c5868295195d381e034806708ba0632634c1af18d115862aa85609a8307e46a04e05843613b2701c43d0e3518be344862e9c0310b42b44dff806e053a6f9ca53052a28626a9cd530a6d028602e8df3014119a6334869b0c59198e34486629bfb1ecc18b88a48b431a4c2d0805c9bf7198434d86a88c7f1a4c31f83e69bf3048403d45c38d3e170a346c6a70d1a14da6fbcdf7102a0bf44084df785fe0c0443e45a38b4601726fac63d0b771a842dd4df38b52167a6f8c5d1030d37be07280fc9bd337a420b84190836259a6f4cde912da10ac4be4ded92f6107c4b5495f884210944af4deb924237a621689149bcf048c0804de592ae0c4442845ff8d3617fa347c69b0d1e14da6f1c5cd0b631a7c2d84de18cd618422d4c6a10b51377e09380dd00f51b6617f82fd0db11e4606f807a8b47168c077867f0b791e3e3c7879100f53776094807a9bb713f44104dd985c218541fd4dd7857a0adc07581210205375606f818d00ee0efa179c30305e5368628f8da08c2b185430c86509ba7146c2be4dc38a96370a6e8c0dd031918d634d86348cef142c26f86770755373e32e863098bf34042408c5e9b9b186430a466b8d1219aa6c2c55b061a36126e5c55b051a0c2c16e4dc99aa21a8a6e3c55b025a10741fb4d8988f63622287c5410a1e15a26e2c0d30175370e07c82ac9b830d0c2464dbf898236f60f582d49b770db403d4db99b6a0bd22e5c69f0b9536de2e98d779aee01726dac4eb0809181e2e886930c0d36ce0f484c68cef19dc353862a8c13195430443d987860f626d8c31f0b0136be28485688cf719ec26f46a5827210022cac5950d49363e2ac84fb1b1d365e10284ec8cb70c7c28f85828b37156432d859b1b2d36b6102831f05dd191e28086469b5707fc1818647815208ea2cdc6470b361a8c2ae4da98d66191a6cbc55907ee0fd426a8d968adf155c2b74da78cb2115a6d2c5150add1ac62a2856c8cb7155435886b50b36165435186491b49165e2cb865a9b4b0fdc268855c850703ac0834281850601c41404da384e21492248c47b0921368618f857c9b3f0c842be4d3b9a7615a233ac59b0cea137a6cec4df0d461acc33a464f8b2e193a6a5c4fb081610c42ab855d0d46166c32386b11a95366e3538648877b0ef43244d998942123a6cbc52d0ad136562a184370ad118a634486289b271a9435386829b2334d43404d8f8d62166c351840b0ab915ae2ab856a9b1b08141354d7b815208e22f8cd7b0d6116662cc85f09b171a6c33442cf859e137a6c4c3430921361e054823c9b0b0a3416e4d8389a613742928247075d36060fc828d05c915a62ab85689aff04a416a4d7d8c8e35ee35986a28bdf1a242f74d79817e02f400f806f020535de33f85a29aeb0cb41a54d73807207740c881a69ae316ec35085ce9adf0d8c1dd4d6d9ada2fbc0ed8bf89adb075c0ec8c08869b12541b3834c892f125c2764d6b809635aa6b4cd69185535ae19783489ad30d7460f4d5d83f635721a6c0490699359e02481e100f53596191851f0649358e0eb82c69ac307ec280837d09d90d360e180290699357e1b183be9abb14741344d5b80960d9c03d45d78d42175a6abc1dd1aad3566092818c9aaf01240c881c28c4b1a7c31243b3876601ea2b2c55507ee191c2cd86a30ac9182e2aa860b0c26166c2cb86a30c9e0fdc26885649aab0dc403d44cd899a134c29b82dd1aa71a3c34d860e9aa31acc30543bd8b2a1ad21dbc3b700e60ef26a7c377071934fe23c84f91a7d35361be84049a97155c28a837b0ad214b41f94d49825a0b9232bcd350cad351e27e83010abd35162ab856f0996157a6a1c6b50c1b1a9c3064d4185160b7269fc19b090d34f62ab86470c92166c2ca86a30d6a1574265856885e707fc1794d3b89be1ad4167c6a70ced0b361678075059934e627d855e9a6f156409682e09a6b1acc3584d338b2e1aea698c51d037a1272697c32f06a113060378075050d12fe25f80790981) (ReplayFast.packedGroup 6 0x9e404d85a90be53cfe2a78e3d09193cf633086848a6f19e429b4f3b887e15ea79cc1e903513cde14485a69e6b0d0c6ca84370d7218bc1d54f33832206fa301c5090a7212bc301856a8cbb19743414edb9db61ada34bc4af090a1a5c2a84f31895e120a34bc65d0d2d3cbe0938f2d81be0632795cd350ad1364617e855e8c07364429042ad9c1a06bc33786030559067614a819c9e53048c08143a781ca03c21d0c3a709c60e82793c20905e93c9616386098c1216fa791c355065603bc78683329e430e641dc4f1f8242078415982d09e3b0e5c19e449389260d2a78dc0c9005e00fc07285a29e33010c01f8b969dff146c2c145d59dfe175278bc4c71e2b01d41f64f1381c20f02693c06f07d91a7e34f8d269e23036c1df4ec180ea3b02787c0fb001606c2786c6230b813c2e09383ec9e1301e403883be9e0f0d642d04f0580f20a121cdc51d037a126a1c9c393073613b2781c1d3006600fc0878d769e0307bc1b984c89dff17740d94edd819e3b7277ec02706913bee07280ee8b5f016402a805b033a176c2df85af1df303c4002809a9def016402a800700163bda261c49509853bde04d8ec301dd3bd607380ee9de70d4c7284ef18cfe3bbe2e28eed8b7603ba775c0f30bb616fa774c2a3031e06d2773c5a90b653b9604480cf01753b8e2b58d4305b93b860f281a69ab303746ac4dbb807636ea76fcdf7113220a417d88d89dbb02240554edb8cc215426fdcdfb090514be29782dc9db3031c0628bf295ef00c401a803315ed3b5e15881049aeb0d846ba4ed58cc21ada769c18f0339195e2b7865708ad3b4608f81049d9f034405e4ecd8b761712765c5170ae13b260b28a569d8f07546bb4ec5863a3ab47574ec38b5a16f2760c06f05093afe18d8ebd840a0bda75ccd771d713aee29c856c8d771aec32f4eb98c820f9275bc0eb02053ad614482a884a307d41284eb383fe0c0c1774eb181f20aa2757c31d0af93ab627482f69d570c4c46a4ea983e60bd2753c19b0909197e18b865e9d4b13741724ea186323a82751c2fd0d0d3a8628b856e9b3f147c6cf4e9f8a761a3a74ec30f03f21a22135c1fb04d53a6e09682e29d3307941424e9786f614641d84e95877a0fda749c4fd1d2538be27d8e2e9d270c042b14e91861623b2350c5190d410946059851904a13a3e14182f09d1b169c3514e8b8a6219e26dbcdb702f93a261468dc29d0f13ac11d43d981f2152c1ec4e8586f602cc28c83ae9d07048c0824e818a3e15f273fc073031939f619e83c89cf713741fd4e799afa0fda73bc12505a539d6054814e9ce701bc1e04e33860638ca738c23109d939be08f81009b7304e46dc4e6d86fa0e8a735c1391a9939a60ff82ee9ccf0bd410283289ccb16542ae4e6389ee1572730c093017d397e1be83fe9cbb0f343474d3d8a3615ea1d1c50101520e8a2f8cd3d07e6134426a855d0be215a272dc49f067e126272cc5f10abd395e28e84989cab0a2c729c2fd1c99394619683489c9f10346f78d819b021ab2726c55f1b920b7a725c51b06ca0dcc24c4e498a36127424c81e30991391e0a88b8e9c8b1ab42ae4e439b360fca720c3330c46017271fc54f1c7b189c34a4e3b812202e271cc5950d2d38de09081009c6b128c2a84e3383fe0bd26e7c1ef098d19b61bd83c30cce19b46cd8dcf0c720fec1d8816507b517e62fc859e99df08141774c2f985e2e840ad8cee9c63024405f4c31987630c42a68c0a9c5f35f42b14e2d8b1e16ca715c0911b8938a604880ba8b03147c2c04e2585160b926f7c40d1bb313ec2ae4dd789f6102c6bc8d7d0ab9370606a80bc9b0f18bc3264d8382a6115a6c0c59708a935e61e1840b06f20fca6a4ca6502b628f26a0c1e50351343e1bd83f298fb03ac08046b387be153a358c1f905c918d60f684c687af18b431a83d68d4f034c05e46a183ea19e234fcc7d0916343a34dc58d0b25028601780a08d33156c6ec467786ee19da349c5191b051a460228e24899f383c6eb44cd899e1332345c5471b811a262ad8d488d0f156c6a0467f807e37ba33ec0471af119ee2808d868ccb0c246c0465f8aae1ac2170c55b05c1120e23c8482891b11ec246419f8066067a0d0c03303410676019819c866f00d419b4333806a0cca19ac0350669027e017809e813700bc04d409d805e027207fc03f01fd03f601f80fc81f700fc07d40f1806203c205ac03d016902de01e80b6836701040d941b5808206d20d8c041036103ce01880f2834700cc0d140ef806203ba1a3c043068d0d1602183448adb155c2b6448f88f6123a32ec6a70cbd169e35985a68c4f1acc332400d8cfe0032310c67f0c41178e33f85e28bb319fc2ec45ad8cfe16b22fbc67f0bed16de33f85b68c3f19fc31345918d26164230cc6930c3d178634985e08b8f1a4c2e346038c32180a2f6c6190bd918e632e86388cf31a2433d46738d121a1a330c69b0d3117ee34d85fa8ca71a6c33046178c2e194a311c6170c45195630b86728c8b185c32245f98caa17e22f2c6550bc9176e32a85da8b1f1a842c7461d8d4218722c6c69f0b19177634f85dc8a6f1a4429b45a78d1614da26fc67d09bd169633c84de80bb169c02e459f8b4a01722cec59f00b9164e2ce805c801b164c00645918b2200322c7c58f0019121e0cc84869b33141c23d8d989c4f10d4189812d05be)) (q (ReplayFast.packedGroup 6 0x189e3138680997333145b883d5197137161338dc504dd3f6e17784e90b053f6629d8507094e123c71e8550892314441a1866d092118e631c83da9faf19ac2484e439c020f0c2168e430d693f562f786009fa706f47e482bd056e009c09081029fa3054c54e4203840606dc0cb413786fe04dc200437f86fe0ffa7e7c37d015214041d24e7986f2102c73c8e6287670ed41d94fcd9db619027e5ceaf09d23a1234cc435025a15bc2b684d709aa14b434c4fc99a623e9c1cd4ee1895e3f12357c5011eba3b8411d456586f2102c2b245ed860207d41398d471c2e17b43574e599cb215aa7e3c4f10a72190425786b90d6e1ad433186610b2a12142a882910abd3a8e6c88dc91d453f16160853f0aa1199e23d86668b43044c2d0433386b60cca6adc10d1ab518f608b863c9c830d547204f83839e3e0a7bcc1131ef119b6219866c8cef13cc33b462186ae18827d2c5391e9d3cd62278fa49e37043478d4f178a2a3cd22a4c3731e2d0ab62a482ac8b2f109c2cb4e5186d239427a9c5091ea52b4e1af8ad293d304544f44791808e1e427b5c1c91ed53dde0698f769f87044c077419d83a6067271ac53b1c69089e06c82269e3b0dc478e4fb183d2069a7cbc1271f2d3eb60f782d09f570db419e4f8f83c63eaa799c4671f1d3b4e0e48ed29e6313bc798449386ce124a345c5110d153b5e0908ed68cff042c33f46658ab6199277bc1dd1e65131601e84c49de70d8c70e4ee382b205745484e85863a0bba711c4331d09377626584d31dc52dfe0f58ddc844f0794113828696f707b4264462182220cac1e983350c420f925bcc1cf0902098e0c7819e840f081c1318e2296b703547144b5383d63b041694b2581ce045c0774ad3823a15341f343c181a638ea02cc05916f20d6c5bf8b7d16b601645bc835b16fe0d4c1f6806f07822df22d7cef70b5d27a614a80f287830d4c1df405996fa3bcc06f8b7b00b22d4c5928ad301ce03bc2de85ad00aa0d4c53783c11f6227a27b9ce49097d3bce5a981489dd7054c7b94b8389c213a411b4b7b9de62dec5be835716fe2d6e2328b8496a73bcc5bd835917062df402c805b15a63f0c5a68fc503de078c0f68b6916a62d6c14a818f1f5a27a40458fb3041a3bac7694fc59de62dec1ac8b8306a613222fbc5f70ba53f0e7798b7b06b22e0c1a98fc183d213227dfc0d501713ece06d8fb29aab07b46aa4fad842216ba4b5c0e107751e4608f879086673eb4199438786ee0e1a4b3cd930a491f864b387ed0fc210ac3fa496792d6259c219897a92d710e4217896a84db147c2bd426584da13a41324fbd957a0f4c5574fbb81a238a27dcc4f11b213bbe0728eee9f6f042c77d4fb582420ac40804fb3873202aa04ec07f01860272110c22109d93ec61c180809f5f15dc2224eed803e02ea11fc0d5017508d611a84e5047d18f61f28eed0c793eb631083e285a304a41684fab892a070a7d4c36306913e9e1b383488103020404e4fa5822605746ad4f6d83de01ea777c10b1dde3db27d1c0d101753e860728f9f81de16ec2e7817c9f3b0d941a44f9b8b9e061a6adc0e51ef11b5e0f48d5a8dab1b5c36a807a9f3307bc16a4f9786de119c1f64f0780863c1a7cac011003201ea7c9c00f002e01ea77cc5a91df1358e08a82931ac6182630480f29f2301bc03983ec9f1f0dbc7c6c0df0771199e346866709213906021832b1c813e2e0898ef4811f023404784ec8b4300c40c385cf0ba216ec2d0800301dd3e2612780b4834b07740d245a38062168a7c3c1231d6d3e161b7846507813e0e02083590916167c2f281b49f03039c6fac11701de37d41f14f7f81d6379a7bec1271cff39fc7854f7b8392063c0d04f7982fe35c4077436186c239426aac0e11aa93dde12c81c1004202e27bac03506b635da7b9c087016937f66fe88db117e0c2c3e74dfd9bfa0c3418987b09ee30c4c3d44f6f82163db607280fa9277129c49d4f6b852e3b4a067c5bd01dd022606780889ed3020404d4ef98b763be2044c08901713d9e2e480fc9ecb01c403782d49ec701dc03c82d48c0713bc3014f218942251a6abc4dd07f1349e1b78d27077d29be1b480db1e4106162d081848bf317e413c4a259ae6099a4b0c9610fca10dc3ec4961887610f44b046f98ca2373416f46f581c20efa09bc137026600aa320c5090a7215aa262c03f147a010c559804114f6131424a8ac91e3e35cc5498a6f0df22afc1e38641155513160208a7b144a0acc549804114f6010c5598d75155635cc53784c51592190624086410de913160f184c4944b010c559804114f628940e180251bce2afc6ab8a6f1e3e2a4c37c8ac9098b0d9c26246f98a9a1be2512c043156601e403a834b004e040237cc6f90c830a5451246218c4219020c2c5d1030906960c881a49ec3069c6b981e909353d7e10482ee9ebb140411e4f5b81a238ea7acc37d08053d5e1e183fa9eab0c742c14f538a8a15aa795cf2b0d2917c62a183c30be13d466bc8e2f881638ba7a7ce590ad117c620485f08d1711ec3454cc9858233226c1c11f020535f66be83f88b2f0dec28584f10812157435586a30d5a18bc6d48597075e360c1fb4e458c9e13c47224f4d804a06fa7a5cf3d0a413d261b1834e9e8f1aac33985209e8b01bc0804e018a8638026f8c5a11be13d0e257854e9e830a4424245f38196) (q (ReplayFast.packedGroup 6 0x412424d507b895e128c4a2507995262ddc0ac8c0a9d3b156c74e5077825a3a6c29a83f4a0eb0f0c09683fa9af714046bd4e9d88663a727fdc4791aae1a047f54e9d825a0dec7fd86110c9a3a7429a83fa9e7f14f41a185111e7d41ce61a857718651ace29e86b29fd7142c7f54d578ab6355a838c4eb073d41be21c89109c7338e42af506d816628f279fc4a31e7d41ae21888c88433086406582169dab3b54232846718713b5669184691851181e08c81870c0e0b1a2b7c53920523b547a1456d861e0b82167c1f5059d14be2b7856d09ae14ba7fdc1f91ff5136e26d83faa0d31ae47504de19bc20f6a833c4a110094196284856e8cdb151c33650639d823742830cf0512d535e62178d78a0bf1ad4750504986ce3f0279dc43f20923cea711cd871c453b6e29c8edb2051417649484af1245416e21f83ff09ce160a82cc4a70942266a561c15f1585415e284843b0a8615a282ac3391f9d414e7618fb6a0a3024409d5047887a3692809cd7507913db61b88f6c9f072b1c0ac8ba69ea31084787c5431b5d3af62048e628bc318bc1d845c78b8e17847874eb180fe02d2667c18f1f051a5e19883c886530364143419f92ae0a8416690470d2e24b4488819f11b6333c1948852999f1f3c0cf88db0d2e24b409c853f11360a2475886a90bfe333c75e4eb18d2e24b40cf88db11363fdc6a3882a999f247c1838eb0865304e415082411ea20ca410582f68d2f411c15082cd0d2e24042058cce9ea31f3c1508853065202fc059831515151a5e34b882b208e226c14483011a8e1aa42fd82990336250a222c4451a51333e2c28cce8d2f067c46d81ff060619ec0cc853f208e250c34b89509a1f0ca475949c5885e375a2dfc64f20250f361e1842b1a1d0f162158f50833f1a2c0cf905110a60c24345889b1d4613dc4a1429b81ca168a0cfc2410d160a342ad82d70a7e0a848288585059a411c82789c5195e0c14106889b123e25447dc86a90bf617fc330868f05320a6c7e28553078a0f3408b80ef09720aac0cf85bea0a31a2c4ab504f85fa226a309c3130c2506ce0e481b28be3106c2f84d858a8636124adc4f112b53a9e27c8ea6a09b0dcc6e7504b80e21322824c4e707fd411e160889aa08b10fc72f4d658af635942bf504180ee41027ebc3071fad410e3398fee9e7b12bc7a18f3d1fdd410603783ba88ab196422a45998b32094a81fc807094e202281ec895105e09cc408503b858220ba1fcc30b07f13ff64a184af12a13fb627989a09d4b142c7f6468b861a14fc345856b0a2a1904485468b9d4a1a2c17e830d1122180c44a4e278c1a366c7134ea58d6e17fc186853f051a24743e680f905520b0444c4e3589e614926b0c51d1ac1389e75283fa9b9b06447d84d5389f63ff235ec4e707491a662ad81f709ea19e20cfc18f033d184e7138d430d3113566e686bd0c26193c1e1842d0ae213541fd468b8a7e354a2eac4a70d1506ce0c785d50341067e2f285db036638d40cf5039886e244a6eec515086215c26c2c515086e15c26a9c28d061a37742af8d531b0940de0fd826884a309cc1285035816610f4551503381663a5a75ac2c11d6936166ee8e589aa71a8c26b8d511b090fe61468559025a40b41fc8d52a063139c1344fd783560a9a7dac51b1f69396e278855c830700ec01b83a483030ddc2908e5b0755014e0c08053030537867eb86368ccb19946f08e0ca05f0c0472c43b986e20ee26abc1f92049354e6ab82e48d13137426c8d530d1140b6185828d025a136a815c4a7091940a629c8dae877b0ef4700428f890a0a3c2a85027815a09ba665c12d0ab63a7426d860f19960fea812c51906ee19d27fdc37b1ff5408e221857ea04313a411d501f99de3d7c0e0501d83f20b8a746c28b1d1a364280dc4ef0cf140660a4814f011604ea7bbc1df1eed405e1878ea2a02b337c673854d195d2d765f88b5d02b229f2809c6ad1bb1404669a8640a01f2a740b08c1284ff077c13f4d978a3e365a782c0731e09403628f8d60a017339454e817317092af60598439157940260fd8646a00f049c0c6500583fe3a1279bc53f1e6d400e28d84989d3f11ec74f5001824236f26ccc5471b3113062608eb69fff152c7584ffd86ee19e27fdc5190cf1178e024804b093917262758238836306c42f185c89ff301e40e04ff7860636e27fac1910381378e6f1817e9fe735c40bf4ff1894e14ec2a84ead863a3ab47aa4639863a3f6a26fc54708f60dec21583430c72137a7f7c50b0a413fb62778feb895e148232ec65d0a410fe630783f91997136434746518a36126a26dc55b0c9619443478dcd09b60b92547cccb02da2a3a336c3430cda1a2a7f4c43f026d30de61b8a6302e62d1a7f3c4e309d608f27f2cee502953f8e01c803704690b6e16d868e9fc3147c19085829f6b06ac24d4ee382c229f2649cc9308ca32424adc4f309de256a608c02702752e06059843315212ce606c80aa94ab295459c817318212a660758fb494bf297c5a18173186528be54c8b8102c228ba54cc15d02b22a62577caef180e2cdc0b98a5295df3b8c5b98161145928665668aef02e628625b5c15116d53f7e1bd83fa9343142c292499f82c228aa4ccc9a11332128c4ce439d895e267a1cac395073a13b27eec31f1d791a5e277869699df0c6c6774e679cce0bc2662c1e10381) (ReplayFast.packedGroup 6 0xb43a1427f89f217a212cc12b029900b639e877904fe1b643998037007200ec1e483dd0cea421417c8259005a1d3c37b81831a8e3d74371402d8ade00b233ac7330d521a8c3308d350d8214e47a1867520511b0639985090ee638043c1427f8e6600ec1e483dd0dde1a8c13f8d350d811bbe37790848db31ccc36c90850ae21c8c377c2f90022019c01b806b029a0a1409c8fe31bed1b663518d3500760f241ee827f0d831dcc6ca876084ff1a8c69a86a90cc21ccc2b3806900ce01ac036853920523d0c13f44ff80221b92261c2890d1d0a6e01f829a84ff130c3b6404f8a1213c47a7401599263252008c01100d2019c01d806b00da1de413f87470e92005437d878d03361c7c38b868b0e0e013c27f86c1079113fe01c803b0e4e0f2200ac74904fe13fc3a3871f0db21a8c69a80148db3351c2af82ff0ddd0056008820d0aae005428a83771b2a1c443b681f70db215b200ac01100d2019c00a806b00da1c3c3458701009e3f2428787588e3f1de438f8723006e00ec1e48139028e1174200471f802209fc38f842d1bae1cf23a4c74704fe00442b3806b00da1d242c284c90eaa1d2c6a5874c8eab00dc01d8d0314260e14695474d8eae12bc3ae47498e8e09fc3bc80110ace01ac03686dd0b0a132438d85390706019c03683bb1a4a1d543a587490eda12bc3b7474b8f1a12bc3cc4749886e00ec1e48515006e00e427d8f4f05f23f9c1ff845d1bfd1d1e3b9827f00220054035806d09921d841a483771e2e395c3ca427f8ef2004401b8039007601ac03687470e9e09fc3c547478ef200443a3802d8e96159c0348067006e00b400a803b00d601b41e483a108ca116426487890eda0d242618a111daa34b458e8d011a22044c06484b91c811d1e3bc8011006e00e401d806b00da1d1c13fc3c90742119422c84c91cbe096462f8d2c84b3159c12c827e8e8f004429c877d07ba1d1c34a8f430e991d1e3a480111a6a36543a3477d80760f223aac77f095e1df239cc297052a38e2393c72718ba116462a4727807200ec1c28c5108b2313a360c037007227e422c89f68d1f11e434740118e86004436046fd89e2158a008c03b079201a403380370022003c035878f0e4e040c3aa873912e2051c09d843f1fc202ec37e82cb15de0b0437849719c0e11a47f08d648f1f112c3bcc03b079201a403683ec8ed3371c26e90768acb13ec2b2476782da05945a2476594c205a4514475580d200ec03683c91b42196c22d83ec8ea32eb47648b3a83ab0754370c35d1e350fd609686f907e91b5603f80c312e23ac233ac76d085a1df22f4c4790cea17a470b44c38f1e10dc3ab449783f60a1a13fc769086e1d5212cc27f085a096213fc77908621d4212cc42b0ec9013e027807b0d82013c03d8e03082a3f843a1404f882a3f840498767082a3f84049804f0da9081e024804509d6139c137409381261b1c21b86c4812710ec21e8752809f10e43bd4001808200f478c8b571472024c000820713da013c12c81a5012a2d445d2827f16c60844370848117360e5c5c8427f81a609fa12cc03d14723c645cd80d51add013e78c804f0126140401e8a39173603541dd4207800200f40448a38812b078c1b384c2809f0d8c5cd40019e3201045ab803d147209645b18241012613942708001009e2e6c06a836307760e4c28089ed034a429c5a84093807a28e404980d51735024e01e8a3900822d5c78c82070172008c0108093012a125c7fc834a840f00f451c804116ae081c05d509d862620f27a0c1d721393b6e257850909ee14e46d786b91f4a3b6c3318f4084b7151414682e48363096c05c40fb836203ea029c5bb0b9e014a761c0cd030d02060648f8b1d86020285bc0e702a63de285ac3591aed3e6e07985bb1f3542be06990aea167039c2d14dbb83de36ea2fbc1870bee09e26f1c1531bc63baa109c1cb0426092c2f950ab88ba401a6f5c2a31ddd0a6e085829a92bf257c6f54ee7823e3ada4b8cee7013520161b783ec8fd342ac4b847dd900a1fa41a187dca16316ec7db50af84b638ea856c25b0d4d42ae25184a1129942a6022804904dd429e10885f29b27148c6c99084833f067c4aa50a592ae428e82788da9c7338e42a850a183c6070284fc2f706090fde1bd83f6a13b0334303509b92960d0c488509985160bf414c4e3f90a609cc41544df8786137a247c53b094638fc247509786de0efa84ac0c902fb044c0be509386f20dec4775091908a09cc40e508f88a63462846cabb0752343236bc5950ae1178e28d85e2859f13f416740f180721b5a005c0f1001606823afc75f0eba00aa4b2c95112ca10ec21b87da92cb1f9c21e89649c5b38b405b508b8f92242c21c8918830713ac27281829fab04e417942539b863f54129502f881a347a813c1ab204d3a260908eb69c4f13f481745718816376226bc30b1d1113560a98aa285cb10b41e184d51c4e0b9435a84d70ae13f7e1e18fdea113150c21d85709b13151c6c441bb8a3606ec24e43f788660fda80dc479203515b623c84f71b3a382a1c7c1f90ad90e261c784d10711421e6e981c0a10b13c42af432f893a126c1978fa68413082417b5083970a056454e4a89951205645b450819b420a026c4c5111b1141fe2a08f4ea0fb150c7a74c69862a31a235dc64f0d7537b66f48dec833f067c45f5049893a)))) (q (q (ReplayFast.packedGroup 6 0x2e36410827310912dfe5d4815915912d460b0815917492c760b0815915b52b560ac815f15a92c3e0ac815f17192ba639784a70e752a967c98fb2952b010c85a4a1d903e09cc4234a11822603cc6b88ec2941f03941e88df49407044c7cd49fb86ba0a6a4dec16d137927e60ad8a1c93db0fc43e049d5822a3c9407949c38cfe3b347db49bd810e04ba4dcc9b9137a07640e58c6a937b26e463081cf190d26e60e681db03ae31924d7cc6d039632222e3c3930155106e78682fa87b30f7c1ec42c388363a542e342a985860aa4088855293572c9c5d681591489261618a883c92f725ec0b5815502ce28a24bdc75102a6054451840078496001a2f7c7650bde05440ab8a3880130ea4004476592f617bc3b2497b947e2c840b98bb692e3414c04d4961960e2c2c57c820f16051fb61d487ec92bf33fc50683851a3d0b866518a0d157633b41708bd88bd3074c0eb8c44870317a44fd838090bb328c62d8cc3041e3372129c1af08720d0c12947f5818a2a522a5c12d1b52354473d8d3687f3152c1e1840b07f1096e096825a8bc311c423684ff824a037c27f406b8d56198c0358ea68adb0dec285856c84a702cc28c8dc304a6180426e85e08fdb030c004400b822a0a5400547678aaa3a322f7c1530ecd09462f782508fc7296c5f6824b17e518c614586308f33034c03d479593ce032457546318512229a0f1c04903c601ea211c50d0a16141c42e4421816618c220bc4170852108c20e897a882f10843fa84170fd91086210841b0fc51e4627284e121510b8612682e0854f1514153478f884a258238dcde90e351e365ff8be3052a2ba23c5cb2f02b2292a38dc95f0e3626123c4cb0f052a32ca12fc25f1c3e13b23c1c1390eff36d417b477d973e3b4461647799da22e3a3b9c0bf017a008403881be8a9f0c742bf448d83ae37c21e5c53d1b16198474f848d0796153a3b7cf4b0d651db666d8b17052e315a18dc51d040a0c6c0de8ebf1b8a024413746d580ee39ca107c20f05222042308c1eb03ce08d22e3c539083615a2170c16b0da90b7617e82dc83ef07dc34c861105c116d647d8273107d03ee0248191026d02d60188113019a164a003c1cb0b8e16d405a8005000e03ea3b0c3111d951d761bc8571081635f23acc1dd1fe9023e04780aa871300bc01a83888eaf036c1dd475586d20eea3a7d04108dd1d3646382fd110d1c5e1268716874f3dac14b85d90b7a0e9a1ebc54706861444215837b07860f5c1d5400f801e3fa21d9c00f076504de00781368e97003c3c84749801e2dfa3a3c00f1aa91d0e0078d328e7b003c6ef4733801e359a015c00f005501ee007807a870328141088c4a812f025c1c046959f8a3cdc34a472d88f20a2434647278a3e146c0e047239b3e421a38fcd4902e2057c5a444df8a22137a372c1610dc90b3e2aa82ce8adb15542b642e58a860b9238dc44b1bd901a602180688e330c6484e432f89ce0cba336c5110cd90f6621783d8874f042c1d341b181a606c238bc0c51dd51c4e0618eb0800300fc0004711861e332a387c5551aa51c1e18c90348e0314e47e646fb856638da004c173021603941ea80091ecd18de3e687b305fe1e72212c429084a1ef216ec5950c1a0a2c6c884d305b90f6e1e183db1d2e18bc31b46698cd21d1237bc15f02e22cfa378c0e50ddf042c79146698e3a1b0c395842500c2017c2238669031a30a2057c377015e0eba372c0470c3d1b760af815b14711b36030805f031919a60228047156e187e0ac8b9a8bd703ac7a28e3a8b6f03541df44ff801e3db2034c35900d113e606290b6868b03146f140b79406284c2a68a0e801316dc30f80b700120d121d6c115052a0b1a17dc32b06aa0cd2157c16102fd0a7e01780c30b2501ce0398071098d091e29e850b0686129c24686690755090e09183ec843313bc29e83df1e79085e3dd87c909e6085c33987cb1fd61f1210bc7c909e61aac3e685711a721f0417c8db90f6636443d4419b8a7a0f7c7a1419388be0eda0c0c50b0ce618bc0c041838cc217fc29f82c11f8a0a9c07ec49f1f6901b61bb850b075501ae17d81f70516066c27c86ab0d521a8c33185eb0bf6354469f82170432426414f82e306ba075c08a90b280d300cc7634067822203f201dc20504cd00e611a823b0326069a01bc00f008e37e2008c4e109d208f2007c73d001e1c6401b86dd00221b9437887330bda1cb201bc01100ce01ac1428037007214040c18238805b2b2467a824f18fd004e059830f1549003e38d84ff00261e6427d86f10aaa1464033806d07060eec016800f002202e4034806b048e00ec50f89ab04860a546ec8a8d0d561a8c6a98d57050a0b2c3898a7f063a091454f403b802600ea123c06700da0e0c1dd800f002202e401c8a69007702cc36640138e7a13cc033806d07060eec378803900761554009855f0aba091c1c28c4f052e2c42123c0370072279c14b89f6848700dc01d8aa9070a2782009c4f30a320ddc033806d07060eec016800f002202e4378801300d61aac351862f0ce61494290849f048e0eb44d5833f204a400c12181c114e9091e2798011002600e4035824d048e092c81289bd13aa26bc4dc81bf055e0a544e146e389e2405a184c4f106123a8a36cc15f02e22cd2360c29517c119d618e82b68bd3322c4ff8215188915be2778ffa805b) (ReplayFast.packedGroup 6 0x4a416a81c71eca3d8c3998f010ca20d3c11440a380b20b34756808d860a052202cc3c707ba02341d3858b07d611941f48ee50282162c22580a3014e02a410784b315f62bbc02c897b1429016611383290502071c6d686c500b2287a362c0c50fea279c53444b38b16112c72f89ed12f61b1403d8afb02fe173c2dd896103d212cc0d289fa92c329b44b04413827618dc071841293db0a046d6813b0c6e038c3fa84139ef22c2a107c1410b16112c05380a9070627b45778a5f14aa286414989f501e6170430b84131bee36b41408c571926068c1078d6318a207a459980f9111527b605380a913da315c0d181e3142e3dcc25f8d6b0a360e7c27282690f4127b60a080a9050236b460643a79dca0e9a13ac27704ea203a1d3c08d1cbe02a42c5844b08ca27b41d381488f431e845c643a78a060c146a98afb0cb625ec581817f2122173c2dd8ae11f160e9a4f6c7651daa309c4f68bb08d8b178c36247a18f3a1ea43e685ed0f41140e5eb815102ae2e6a046cee5011a0fa42c5408d811a162c22584650a060504513897b15f6085c5778a15940e075c50a8059830e173c2dd8fb700b203ca4fdcafb02fe173c2dd85d10ca226e41a78b9d13f62c4458980351e0d27ee5f18fb713f60a4c5be4a6d9f6e2ef2513c5030b1611941f5808d078e315c0d18141144e083405281e318a207a458a4a27a0961d0a50bcbef166a2fac6f58ae48347068c57546f793f62c1a364c161144d140e2c58465011a325c4bd844b042e2bbc08c81870b9e16ec2f78a17074f3edc595422998e605220d1cd6d1aad023606c82271f0a068c046820d0452162c1f58b4d162a085c6358a350dee2e1a046c32905022ce40ef851f011a09ba0d1c0d91f0a0f1c281820d0452162c1f586c9044e03645f28b4d042e2bbc1d38a1f03462d3c0ac8a68874f2d4453c8a23147629b41d38a9a96f32bdc0bf8b9d0b9e174478385d719ee31d45bc8c5297af2f5c0ae8b2a96ab00fc5aa4cb5875232da364c0d90a06162c1f58b4d045208347c2822716291b1636586c70da21b1479f86c8993f08a40a445038aea0364281406980d22be253fc0cd194125ee0668a7e8ea31d444bd8a3f02e22c82606c637181931ce6a98be197c2315e62b8a7e80b30a4c02c85a098d7056c0ae8cea98b305440ad815d17a117de06685f6960729fc5814bbd969603ca503ca071a5a05845b14b03993e2c0c5de80e71ef1313e14a89d497c3308459f8aeb17c230aa621c0a500f52f960f68c50962b2cfc5758c0d17ca0e9c5f64afb82263402505cc6b126d28060e981db188527ee65a8b6f19820d740ec829a93ef2d3c62c89fb189d0b266b68aeb05922f920eacb6f160e330465a8c4703aa28023cac1190f2912061488887112222644478481081a33ea4f3c2911bee22623cacb4f15f227dc6278c59007e0394064835d03b6168a050c1d3023200fc3ca81df0f32355404d89e7162a2c441c280a106ba2c6204dc29501351e561a487951a3a2c645058cfd1a1603941c286ee8f2b068c3ca8afb16260a8c66741a383a60a544f485bd0bb2068c769848118e50b2614a82c89acb2bac6abcd6905362cfa5aac04300822d525b4c1d303b62fa25a6c04903be01ea5a5cb4d16960a5c5b44b4d85260a545a64d5384520a0419483050a3e077c102831f04dd32465438bc102ca2d9a5afceb717812bce5fd8a8702b22d9a554cbfb02a22d9a503ca2b1a5a056c2bb8a7c8e3f1c7c5538c1d02b22e3a4fac1150226042c59b49eb86ba3c0a259cb03194232446428d5316bd12ae25c84b309562652370ca6513ea01fc579409b823203cc2de85ad13d6026c03f8ab9155228d40ed86e093d7282c5038d5313d51e6602287989aab03044f0804500f5354e0ed89fa935725ec4d5815f02b6289a6a5c36f0775352669283591a1934fe0b68d2293fb2fcc06489fc93df3e1c0a349df93be294406189ee93c3278469f89f093c3032406289e09a7f030c52d440f87e2103a69bcbb914ca05945a44c978eca085a50bc5ef142d2a566508a95192d34ce59f8173185134b60ac815d150534ae55d8159173d187e30f8d11946a2ad479a8ab68c3f058430f4a15963a2854681c15d1441340608c810d15a1327e64e844f193d336e7c3814895ab031455d4a7f9db229fa4fccad513f22852665cd1f211e30b2552c369154932ce0af8159170d324e5288b3502e62fda4efc0c9018a277a10bc2170f79321e3e584af0f8921ce1c1809c90d7035465145298312062c03d452786e60fb2265c5290996149a431c90f129219b4495486190c2218c43587a50cda21ca636c4f11b2513e65438bfb160a13e45e04c6b91ea102c4904af393ea2bcc4b88b4898cb1e844228843109619b44204aa581b62a92630cdfb1c1516d62da881698bf09cc4274a1f95d62b640ac8a1e98bb1b9c13986de95bf2f646168151173d2b2e234814e8c130d247b942c9822a18241644a17942e2b7c0ac8aca98af031c52d4c51898e178c03d45038a06023a570cae1162a0fc458b4b9d963234746908f3517392b6e1b283ec80d301a45894a11889628424f9c0cd1855277601e8a3283a327cc06581d08b5f031c06589dc81ff039407f41d197d22d1c4f981d1042216bc14d4ad7959e2b6c56b8a1500d2174c1574be382263fcc0794be186b20a6a5c8cf930275)) (q (ReplayFast.packedGroup 6 0x1e623fac95311ae213c37187ca8fcb14f429d8916852f12ac14b82931879095e12b8284843700fc10d47e382ba2b12393c1910e4d08ae1158e048fb32d0c60b816717691e663fa87f90fee1f943ec8f3f1269138e2718e868f2b1384810420f95f6083a3c6c365069d087e10f8e708f133b0478283ec8edb07ec730460998be209a2e4cf9517211326180881689670c2c4c242698a3e09a2255cc3f19020a5457f44a1880e24aa1cfc31d057107de09681f685c720ec139881284871e24626423390f60c0440942218466088211cc4e30b91085e27884ef1281029646984a111a1016642082731031004e009812708d239fa009c0a5002601647b18242814b004c02c8f1f024636f4225846507d2116c7b282cd1e020b547f08651038e0d3c1e38229017a026c0528a7f0b422c62052cbed18561f8c610848b1095028e0a38149014a0c12009c0a30026016410b85750246040c0758e831eaa051c0a4822f060908c6708890e842f004c02c81231ae60adc082401380260dcc02c81230206009c30440138b16004c2ba805902460fa4081801f01d6051c0a482170362354a10bc105008e0ad47aa81f118860c12009ceff097e004a0bec17d1ae23e2a0d1c76d03462c2c14a8c488027162c1e385830a3e141427384e909c23bfc02c812307ba112c23283e907fe0d3c1cf82290462004c7c3909f0291004e77f85830a3e13a427080471d662e0c11c81411dca029403d81c705c6026c255887d1112004c10b44ab90c220d441888371e7e20ca171c09b194227cc10b85d30b422b8c0a98a228463256c091827105023acc247812b18fa0b8c15b81ab169a02940a782f90136148c34286831b1618342ca84ab096608c429a901c891f327c0a342e385023acc138812307ba04ac63e82b703562d34052814f05f20b8c04d852285c71a143418d8b0c1a165484284c905160b8c0fc887110f2123c43a46c195ca1b045f7476d83460a4c1488af88d8b13c430fcf472109174e3c68be702ee37cc527439da0b20e744cb44c991a623846cc88e889672264443875d111912ae46988831b3221fa118c8351c1620e20d1cc47160e0a5c65640918086010401e8a7280b3024402c812903ce0b5202cc0a300b10286010876c80b30f1c04881a31dfe0b246b980590462162c225846507d22b2c2c1851f069e2d5411484ab137209ec0508afb1be112ae1128280895301e478a42c986e636ca0d1c575078e024402c858b089611941f48acb1f8235cc32881a2846300c401a802f13c9068e0a382e9060a089413d81a315f635cc10f823109da12cc70e89b916aa08a46f8427b8ffe0b22114c4a91a160d5467e421b80862772107c9f5159a043c57341d58886074670d840481a70dcc2648f7300ea2b6a048c0a30121026e114893b127d024604881291eca01641e382cd1fc236f404d84650742051c71d861e81430b246b2409b82523d8c1f640918142024404d8eff097e162c232844b00b2034c3ff81d481a712fc0e840a18122026c77f84bf0b16119422580591aea00cc0e88afb0ffe061c2e984bf173a12ac0348a948123026c048865b1d660a02048c0590b160fac23283e901360f1c1d080d30122083c1068eff097e112c2c184e70a3e0ffc35387fb13c202846598d1113f1083e02c858b060a2b2a069c14b041e0c140698751042d024602c858b08ca0f1c1d0809b0122083c32d83c10d8a085a107c2f30cb60a02069c0d30f3209ec05e4091878e026c77f858b07d211941f580591596051c10783050122034c3cc827b0171026e2c583e908ca0164565814705d20c1404d821b0f2a132425f8f73012a01c415d8e291aba0c8a3cac7ff08960f1c0eacafb03aa2e743ca81870b9e174c2dd89e915b227ac58847ff819a27f210dc14707d2086c0e884c900e238a2164c7ff13f907465f98d6d15d607444f88c01167e032c16484b70535086e1f48961097e3dcc04a8d5d05760c8a04dc58b00b22b2c0a382e9060a15d41f48465089642bc115821b09da2dec4b083c7013635ac72440a195f627840bf85cf0b7600cc0ea879513d2028456c409b96f642bc4f082e9060a08346978b9d15f6278425587ef15de265404d89f6932b2b5c58e8d0292c30f1c4f08aeb185630040ed8d56841f278425f820f1ac900ce0188033005e278a0e8cbe918122fe4578829503a11ffe06589f08ff7008c60847f59a42113c68e47f38fde30aa30fc61f042d01a62e981d900d2173c2dd85d100623edc7838b948963298c2588b468fdf1fcc40084a70ffd12c60b88c1a895312c425b84a913291f4e0ad8b6e8ddf30845758c1f0dde2cfa3a1c7d30e861fba3a8c9ab0ea11fce25790668edb009409d474388161fea30fca1f0d8a25ec30f46c59a66296a259c031006a2c42209c36f1e210e9e203840d0fe50ca62729070841f12fc5b484ab1811016602c80a388b6162a02cc0591ec604a47b287331b7a3c0416a8651038e079c2c584651dca0d3c051814101162f844bd820f0152085c5038a1f1a2228440b0876c841f36f44bd8f650e86397c16686390b16112c7b28f630e6619447f08dbd0826281c7108b8d1bee083c114c4af1e41083e5a88a9a814701640948f651ec61ccc7808651078e162c2328ee5069e112c16a81e7038e36f4051820d041e25ec2818b790226043456c420f9dca) (q (ReplayFast.packedGroup 6 0x1ef2053c7bd0f821f1c1eb87be800f01cc06b8013000e029c0f582851b3e39da053c01300e6035c0348d3d000e4134803846716361e3477280a6800f004c0348073000e34f43c681d501ae050c803813d044e119c13d87d503461eaa13dd08d1a45001e03980d7024e04f480384671dca004c13d837303c6001a13dc0731dca004c0348d3d0f1a09a2003c7d5000d09a60538b1a8013339c54e8c13161a2e146728cd9043a031400440a79a922aec6868b9f1a46328c0638008800f029c00341239f22036c239407380d2004c03981230af5097e04d80ab815630da115cb49187205cc532420f86de25aa0ead0ad0b021a9a039c07303aa004c034820f04da1e22107c47307d225aa039c1d513de01ca04bc25f0d2101ce13d836f03aa004c0348d3d07ba0edc1dd844b00e2030403980d5029e051c6bf8f3b041e36c40508305012e07ec134420f9a7a051c0a782f9052e02841828097041a26e41e2822915de21b419182a1041e1b845bf85f70c0e08ac3fa86e3094e252214bc2f905d221b213dc01303aa01a42398f9104f638a40a3427b802601a469e878d03aa11cc2a489ef04f507567be8297002601a469e83e903aa05347c38f970f1a05347dd8d3d0c6a09ea14bc01300d234f43c681d51f2e05347c38fbb04f60b24826823510b9075603480131a7a12fc009806904da3b3c00980691a7a1e347cb8b1b027e2f64073827b1da215fc15883c703a909ee6a48b9f141a2c6c6868d230fda2aea133c4f112ce4212114c229192508b62d789de8457234c46488cb07ae2332114cd2d133e2d8a110cdf10226043456e421d86ba0d6467c41f18226046458441d592be330c58d8d0d19fe045479141c387522ad20e0cd3f157506a6598815d17b9048e1e386bc81b30dbc1d040d397f22d940ac8a84814f2e7c63c82a31985022e8418c1280d301a4772808a81470a5c255408b8026028c045837300d203640a080a9014e034c22c83eb1e723c045f2885c81b3022c1b981f10146004c0698f87087e048c0e0408b8386004c04583e907d6087422c845d087e112c05180691f0e075406c8b4d0ca21e340d485790502075406c828703d6083c0e38d41028213141c182551b420e5480c8af701c6219c377421d838602a403441d5845e30b458d87ff1ab62e7a0e1c0130146022c21f845908ba3e1c0e0c4150ffe07520d4c71f0fde2b2461d8ba9163e03146ad408b80d2104c045801309523e4403480a31f0e02a409e8287028206a458d87ff173e0b4442e408b9f22028c0348f8702460504045813d038215e40e183fd044208741178013043e3494725900307da0d8462d8ca319ba04a424086f6843b0874116421f9a4a1ffc3f741c380d2028c09e801302463e1c1d341c180d2028c09e801302463e1c6e9878d05361c7c56a87f280d301a422c8d2680d301a41e383a0812f070c6cf81c080d30bac0518069087e1fec7ce81230026099c2bc843f0ff6025c22e814f08963e1c1f483050456087c13d80331ee6392419e8229185a12847148e3104c23d945aa89b9041e37c2250c20d0941099e0098dd305d611740a7843f00d2028c18284f91c5238ac71890510eda01c46cf851f04ce00940e144f990de0baa14dc71f1a1a349414d84b90fb90bae7be80131f2201a409180a31f0e053c182820d05d50e9e68f87ff074d0bae71489e109f10b4677782a105a101a63fb845d087e112c09180a31f0e004c0a782f905d20bac1818dd30f1a21c44378e291c5638c40608f650a3e099c0d2820f185a352458d83c510ea061c2d080690bd2334a43acb6702b6323a438c3731ee521be22e8013029e0be421f80a31f0e21b638f83c48fef1fdc05148679a922b546f84857881a101c436483790de219c2058856906b2aac0ac8b92894309ec27c4315894223fa129c31504a508b611684ec8fff34ac61644f99576283403f87fe8147028c41a844b08ba21c477281490152004c41b88331aa61d0c6d087a109f121c641a845d028d21860ca81be90730df422148379d063b144194297852e2bf41488af4906b028c6a684428b5f03342d748339066052211dc501047520ce0a380a906091af627086bc845f25ec62b4007994631e46618b9f1576031c08780068147028c11781488fab2aec5ec8165173d1c461e187108fa32a045b08165177d149e2938bd302b62cc2293c1551c8d028e051822f028e123c76e8d52845f11747be40a38246028a0f8c45d1e15048e1b784590daa0fb2051c12308ba051c1f483eb087e004c29387d1008e3ca47418ed7056a009c7628f9d060a028c7b9822f03e201ea3e8c1471dca0be43a183c58f7e1ef43e087cd078a1eea293c12308ba051c772843f089610540098dd30a4e3ca40718bd9185a1f443ea483182a62a9a3eac4bf185a25ec3f78f79163d149e0a38ee50e8607563df87c10f9a375c3dd41239f22004c3ea9007088610140ea8ca310661d0c0918e83056a149c197883090672aec58d8c2d17b2031c0be4831985a026c5ef47d58afa408c27384048fa3054c0aa8aa68e8734dc3a18a4d02b22cc23a1c15302a228f21d3c743074e1f5420487d083ab3b940a380d103a90a6e5cf8b1b1a920a6a1fac3c307e91ffe5cf8b1b12e228323fccaa917811f8e5ed8151174502ae5a887e31475022e04580aa8fef04e422147998fde) (ReplayFast.packedGroup 6 0x17e21f5c43507d51db672283f68bf3141c81545bf83b217e226ac79910350f5e2f485bf0eda3164593416f82c61db20b5c3d702d605bc0b18177147d05ae1eb84d5176e05ac53043d78f1621741eb8bac90bb055c0b08a448f17135460c46bd860e1af2378c0710f150ef621683bc8d9304ac37845bf82ae1b220e0c1d703810fce2058d8f1b5e0de429685bf07e50aa629f82a887b710ac1ed48378a8e37820e0c2bf0381137e26f88368017074c0054859823e3cb23a4c0e106de1d2218ac3151415215e38686f305fa1d023b4c769135d1af635e815f02aa29323d0c7a10f9121560d3823490771ea43e582c10f61059e41d816702b62eaa41dcb3702aa2c8a255ce610ea10af625582bd14a6059459b42bd82a6054451642b9857a0ae22fbc0df1abd0db65448bfc823b39f41b683c8821f04742fb810f180520d64a688b910161a2c3db4833822e046c57247dd8fba221a1e2c95311320b0445e424f878a323c633824f150d1ff65808c83052a31023f6c9350fda223a3fbc5390a8a22ea3fac7e310f91826304894c8fe720ec81d884e8fdf2fd42a68bf8823b046c08e47ed858222ca3f1c8d7058222923eec8fd058222aa250c4a1121900e62808038872b0e541e447d9a122249a0d4c4ef03510ef61e183bc8fa710c43e3c42d12051ece3048f3117191eae81c89048f3b24744a78899117a24ac4a489530786129c2ac847b0d291a8644688b1058224a2288c4fd0d410ec628883430c5e19ac1d890271b111e6613988428f1f38f47f8478b83be07b4328439d873a2662307c24f1d2d060e0c1860e8c3f13c4253861e8f1314740dc849c8d1f13c42848788851f198427784af051e1a3a3c4c4371e9d060e14481828c4f189c29042bd998a0af23b0ccdf170a0f44672418189e60602172c28b05c91c6e7058ddb0abd1a1e2538c6c89032874499431186221204343430d8ec2350c186424d849a093c63146a78e3634a22f4c5e90d4e30623b6c6c9175a05d4590421380fe084a3b4c1cd03ae319a36ac6d51e591d9604d893d20f625323abc07700de0efa393c91d11960bf444546f78f3a1f3418087a88de31bc4377816714711ac60fd8a248cbb1ac4529420b8cba305432e8bb302d62972076cf27041603b401546f182d61bba2f4c6a70bd11bbe5518bd102ca2e2a370c3c906d239f236cc36d03c5095612a8326847f08fc0118fa889ab1b640aa84d48db32f440af8a4a8d4f1a9c62c8b2f02c62c9a364c16902de2cea35ecbb914ca05ac60e46b1975605ac5ff46a782aa05445c5465d8cba2f340a98aa08cbb05540af8a488c931ea43e682fd0f6518de5518b8b02b2306231ac78f12fa1ff421c896c823b044408e8b368bef04640868b708bd32edc0b38b44861b0c443584085810a22e4748880a810b22e418685e88107021404186788bd30c5c3db410f821e2d0226bc1ab09ad0ff627e83fc88a314e47958550877b14241de83fa889b11346138d1b08a23452226c44d0bd117be0fe802a8bd317a4614444d889a113c61245e988a6345a2e3c37b0c9237722d7c937119e0bf444745a194c205c45a2459b929a22e416088948b03162c8404549825236f227cc0db0b8d13d65cc8ba909162d6218ac3150812103447944df90ae2154204885889572c8c5218159175512a63ec84a902b605445e744a9965a05545c4436b9736056c67540d986d60362250c8ad05822222248c31311b112066a1876087fb13dc41043eb89e2166a12ac25504ba13b210eca5f043a2e8c0ac8ac087d313c44b386fc87af05b452b43c598e209241268a7a875b05d40bb8a3c874f0e9c1d6816702d628f21d6ca4d02e22cc21d3caa7171e05945e9434786560d541a343a5874a296459e8165175d0e961d28a4702b22ca21d2c15302a228ca1b9c2e10eca1e2c0ae86c8845740fc4064015845600547c142af818a0aba175ca2f14a9095e2ac84de83bf077c12b42e1825617ba12dc30d04b50b4627b8c60859310cc819429f89e23fba01ec03d053d0a6e2189038852f074c1d6426d8a8e12420e4c1c91dd103fe08580fe84c707241314269823e37420eec1dd0e4d08e620e876884431f4c658421f96ba1b64515815b14a108760ae8161146d086e6468ee317e1083e10682e083ab140411c83a483872e5c5d2848b16ad07064dc81a5140106a632e84848347031455b412389de13d441040a7814e1f8c0ab815d1659029e5da8b4302d230ca034c06917722d240b48c3880e7035471d4069835205440ab8ba68013070c6834007800e004c034807300123e5c7c38e830a9e20ca039c07300120dbc3ab4035908a102c4284009800e068c0398ee51f0e004c5ec80690381001e0398009002601a400380a904da0a02003c01300d200240ea80071a7a083c2398549043d00560b0815d14790026134836f002601a403980070246002469e878d1dca0eec84b821b045212fc1cc844b015608ac41a821d03b200d411580cd04410026009806900e6001c0918d3d07ba1e3414b84bf0536425c1cc80a907063b940538141001218dc6d887a1002a2c12053cd3d1eb2029a14dc01300d234f425f83dd08e61e646164297802601a403980070246352c134c0731dca004c0348d3d0f1a001c239854904d1089e2178902802b005464d86f116cd068e009806900e63b9469e878d04f6))))) (q (q (q (ReplayFast.packedGroup 6 0x10821bac0bf0e0d08f622f8aa68267222416d888d112a21f444c8375209e142427886f31dbe0be43248f71087a369435c866307e2221c7e78501015204cc4488331090e08f21f8c6730c5e18a4106837700da02bc7f78fed075e0d640ec80b3016209e42f985f50716186419583351d4a225a1bacedf06ea16bc16d888d11320be401c874d0b160b121bac88905b6223444a843f0c920dfc379800f1132225c21f855510fa222c003843907e20d9c4eb83ff1cbe0dd43a68677048e07e44498789105d0d9e1a48f6306c60d9c65f8d210a9a345a1f8c33f0686224c1c8ceff03771e240dd832285b722644458895078621f42aa8649111204b4217837b0a163d5c326864b112e14f4448847905b6406a1c0c1f909990b161db902e807339b47e7836901523c2437a8038857738bc6bc41198232033424642b598162f240ab8cd0855f24fc44882c11169085660e883117a5078e3048002833b2fc453e81531775063e0378e2882fb0de41de412f81d639ba079c41b01dd027639080611576011c51e804b15660f4c55f83d5158e1164402400382fa2fec09780f3013a32440688003031a01dc2db8ca2813b063c0be8bfb025e2d9c001813d160a27fc08580ef0b7a16b42268a87013a328c1c186d4831f05f40c78bfa81e703cc65281e3033a328a0f1cb0502fa2fec0798ca5025e1f1c5b3419d82fa2fec06f812f16ce000c1e98d5f193503ce0be8bfb024e03ca0bec1e3194a08544ff80c902fa2f040ce82b51f0e2d9c7d08b04842b078c65280030826328a0bec391056a05f458241e3856a000c35787c2831f04bc5b380e51609061611a87950d6104be08f80f380063cb46514053881a1d32001c00300a62fea001c19d0005014e0018b05022e03ca001c05316ce000c65282bb194e000c6528ca308b232a41f8818517f60ad40298b670896063c5438087055e17342e58f2901c604ba0c7c0d50176007c7944185800603ce65284671945000e0018b0481af0dc40f1400380a62d9c22580030242035c5fd82b507223de40738b5e81af000c1ee805316ce011c06b8ca908da1784655835f00a62d9c2258ee717823e041e78c9b06c63bf46c140d788c2328a001cc8901ae2c945e0800301e60a4c09f8c8a8007035c644803107ba112c5fd8477056a3f0c1c8867b01e6000c1c08185021b1744162863e81af112c2dd85cf01ae2fec1c8838081af322408689ff00a62d9c22585c10c8a2b4c65586170b7a17642dc85cb1dce2f040738ca301ae014c5b3811f194e112c1b884610e96078c65481e918ce0fc42078c450706063c4de8a86821b112c2e0864515a616ec2e786170b7a17642d68ca3021a015406480c307c62fec5438461047e32a41e78c9a821b32ac1b88ca70132014c5b3844b07022fec08f846101be1d2c08681e3195207a45e08c6707e231142078f6908220a547bd8385042a0b421c0c2b502fd04361b8811f01be1d2c0f181e918ce311414a8ed3027e0e02029c0531946112c2308467195232942948c9506b60432294ce5108c232a42338ca50896326c1ab810d941e2c12029cbfb08962c1408682b500a63bea15ac179056a1fe4579844d96b6328a1c8c0c9018a27fc7728a86856b05e465187e1089a3294651867b0722040c0908b05020e131454380c502be323c15a87690a521abe2298ca68cf70d6c1ab8c951ca2326a294c031033a37c21c8c0eb072111367c38f2907232f0400f8153150e21ac05d42bb9f0e2f020cec1131609063e76e820d031e06745824269997e32d4546425d8f6232e206cc25d060607fc33d8dab03ca02a406c83b3060636ac05482691ab2053a134c44d07220ecc35781ff0606140412e84ed1b5619ec0c88db9107202a40a78269057614a43f68cbe889b0ecc18186af1b563d7c0ff867b03ca02a4226828501ba053a1c8c3b306061abc7af873d0722113618f858687230c0c6dc86af1ebe0ecc39e8faf1b5607fc33d80a903ca0e441d083c7089a0374142473d860636e412e85290a0209741d981ff072213b441c8d228a5310542bd829a8723097418181ff0cf636ac0f280a901b30e441e480d90e7a053a1d9c30303fe19ec6d581e5015223840c4852907660cec1d048e1860639d212ec4e706061abc7af83a31b56097418181ff0cf607940708284910704c471946af83fe0c0c05486ae90db07642cb8db690cf04fc6d647e19dca2d6c0a3475798263f445e5828301151c4621787108d1b1d5c0824667800e11c2288c5550a21151e1d7862f20d113362a384cc8c1f13cc7f74537818a0eba11cc409047113361a1847b0ab60f0c1bd868d0cce14dc315860f099917be1ef8d188a971a8c8424397878610bc2a5420189fa157a099cd4d0266415410085ee87230e5c1c884ec8f8f04440728ef08f630f4c1e88cba8bd323344658dd7118d0f5e6688c0b02ba2dda0b7c5e902de0f5a3d5c86d10cd0a6e14d87e08f331ec43cc88ac85371eac3f0829b0f8d21fe17e888c90f30bf445248758a7e3ad2438c84d19de22e2437c0f911791a06808868090db10ec21e890290cf41bc48f42c986860b22431c107020a007c03780ba895712ac17b4837862e3d4a29ac535106d2176431891c8f3322bc458866d116d1e3e141871e8f170a24129475d86f213c42aa8e5b0eba3a2c35545f9886a0fca29dc78f0a76) (ReplayFast.packedGroup 6 0x7400b801b08d6117c2f1806300ca131c02280470e6e1b0c57480aa805b0c0436f401d80361d1400e805f00c600b414281fd0bc6005c02480450e5e1cdc37f86c30dce06bc0258dab0e3a31740598a708097017c03283ba805b0c7c103401d803a0be4182802d0bc6012402287410e5e1cdc38686ff0de6141c18486e70a3e40dc13886870e7500b66cf80450d861b9c04e871c803b007442b8d9f0bc61d0439786c30e6e1c34373871d08f600b42788e9d0e4900b60228047087e402a00ec01710ae018c03082cb008a011c00e87050e061afc003876108c21d5a00ec049008e2e1463782a3195d006e00b805f00ca0efa00bc093002e012c022871d04f6074468686c30e4206ec1e9845d1a31005e00b86688033094435c40178126005c36186cd0375005e2f1806300ca131c00e801700321b4436386cb094e095200cc01b038600b40c64017803600b4025804504f61b3c38a85e30f26012c00c8017087e1dc43c0813b068604b45ea401d803600b42f18019002e001c3c9801d087e11743b886cf02760d0c0c8401d8386006e00c8017003600743af80070bc61d6c00e801b002e00643af8763094e018c03284c70ea609560258049008e344c34f83d309e9070e025804504f500b60e1802d19d908f60598a9e83870c7c373823d0bc6070c397423d8dfe07f618e8e0e805b1cdc0fe83070bc6018c03284c700920114574802c813b02cc04e41c3835e070a0fec30703fa081c376830703fa081c37585e30dd2018c03284a7098e3492103c2070f22365a0fec1fd0dce1c3418786c283fb0c1c02f8049008a018c13282070f22147c24b84ec83a3011c5cf418d808a018402f804700c601940dd818d087e17243ea41c3809231e20ddc045008e1ffa049c0930b15068e1bc82c28127068c049846308b616142bb873b00c6122403284c70e6e129c39086c3009601140238c2f09622c3c51d83d31561068e2c285e30e5d024e04985e30e5e012c049806100be018c0328c51034634840e88d088347018402f806301260194628871d0346070c1d48173037607f402583d1047a34120e1c06100be018c049806518a2070c38e423d800e1b3a0fec771094e1dd20e1c04b009201140dd8a7509162ab20d1c04b0092011402381c303460ea451a41a38096011c5ca40938e3a024c0fe81a304aa08f42f8872a847b0114025823d0f0d09560d1809303fa1c7402580450ed608f6204800883471c84049871d008e10ac5cd874503461b0a0fec0470e3a1e6c2188b9b0cd21ddc36981a388620dec0258045008e36541e186b51b360fec170816508d23ef2049c71d00960124022804701261e6c3c2866907fe08f436984e708d210f4614877717360564557849d06861e5a049c66903fa1c9420081390e1a1c7436180930d6a068c118c313208d024e38e809303471dec21c82308127100409c823d0e1a11a40228093062630a416e81a314062c5a11ece5f003a019473e4231808a012c0238b9b156e342437283d31daa345a0fec44b0cd10746024848b18ed06ee02580451a160ea455c41918096011402383a4830b36042b140098012346a0c1c6f1050902be44588af0582246a052c007129d026621f840080a710fc200812b1cbe00e444c88d9129e254c47f8053117a0f1404c8949046214ea04cc28b1dfe0c1c0c182de80a723644878fe110a215bc4a04039814a014c44c828b013223fc4a780390b5e215c057800f087e0dfc324855b0e4e243c21c895306ee001c012853d048e252477f81bb067e0d24036807706c618b408189d91a2e39745cd40af80a6253c02990a50a1200e42d78185064a0c9c18380990c92243c21e88ff0e4e422435c862f00da0cfc69882308133014c42b80390b5e3b7c17c809903a2061201ccedf05f2112c01c80530896253c1db80af000e1c9c22589530b1617ba058c517211102be32490a50852112c2c384471a45029646c805382660bf446a80af2146215c76f82f900a602643a6405382660bf402988c8813300e405881fd001d014e27880af214604cc17e8edf05f208f42d780531bde1aac31486731a9e3fbc7f6809904e208d43ca81911ec202920c8c49f03221944052423d86ee02bc851813305fa215c007843f0c9200a439380070872235c1b382470722234a029cedf05f216bc01c80528163403405841fb8a163852058c0a91cda0ed43238e991eb902be09982fd1dbe0834464851503f61d341bb84fb0c9210f446a823d04de01b41d780af0162095435c86290ce63fbc29281d906b209e42f985f50716186419583351db6235a12ac13305fa232446a8649087a0952137c13305fa232446a8649087a18bc35c82559e1e1c9a11ec43d0a2a02cc2a341fb82660bf446a8edf02660bf473688c90a2a159c42b82f909e200e432481d10e4e415c35c867303f620f46e08719016608f412a41fb9b4640220c2cedf11b209f432482f912ae12443938185129e243c21e851503f6361435c86b70d6a18bc2ff860d061a23fc036833f04621474698826f09ae22f2186c90f11320df46b08405046204ac1d584dd1c4909f6099864911b2379476f82f9214a0a2c428890f087a1c9c2a1830d02561d044288255087a0fc40a484611cd9095609b802106e90746193837d0a02095480441859dca061413e8e2b03a10fc647f885106ee)) (q (ReplayFast.packedGroup 6 0x1044e489cd000a26c422c89d107aa031a05ac9ad139a00144d880b508ce26d404f89c2816b27340208a6f139101564d98005136200fc026847f01d200c423e800d010e26a403e8fa2808f11fc23e8e2c801701044e4800513620f4c0054041808e273c23c847d00820992023c04108fa11e419a89cd06de01544da812701be01140e389ad06ba0d5402389d31396177c03080f10bae27040d089b680ab273400289b1135a0394020847d08f2027c05a844b1ef2015419a409f800a027c4d840b5939a0dbc05a89c102520fb205ac9ad008200144d8847d08f20cd417d8eef06ba272c15082a313a60d344dd409f82a205644d98b5b1351015e0eb81d913823eb44e94047800a26c423d835b06ba0d544e789cd13a6272c09380df01ae018407889bb138207244db40418c46170400289b11f6e26b2002c0051da226d40028041139e3dfc0a44041800a26b402089c906b6015c31185c11f160302020c9cd0082273c0028e8280830da402389bf000a013404f89b5008202044d680b50242270405c80c79ca2272a05cc1d7019a010c1ab8d770b7a041c0718fc2816b00140228c7d01b60512040c0311359012e19684931e3a3e3c24a81951de613b2020c1c700ea01c404f89b506d2011c4df800508fe11f463e81011366007c07189ad010200c44e0804b0e66274c4dd835f008202ec05a89a9010e163204fc369008e26fc002804d08fe11f408f874b025e037c0e389b31cde007c07189ad006202044e0804b0e66274c4dd835f008202ec4d480c7010e1a6a040c9ad003e11ec23c808113a607a406b89b713760a540d98241049602e44d44081935a26cc08b867100a316ec5924047939a0da402889c1010226d408f874b008e071c0f289d3136e3e5c4e781170ce2175c0d089ac8103273400289ad013e0e0c1cc89a50102030614189b2813f2734070875480a307ac04f400b86c2272a002c00b137600140908051039e072c4e989bf008e273204fc36901c200da028c00500a2079c150847f08f6002c4dd81b50bba17344d680d113920ac44e389cd06d21d2c01b89b501b603544d289a902be4252028c2a108fe11ec00589bb036a177c2eb80d1139200140908051139e11e44db8263041a027c1af89cd13a6011c0f789bf154a08444d2409f854211fc23d800b137606d42ef85d708f226dc13180050bce19542f289ad006203444e48121008201342cf80c10096274c25d8277200226fa002c00b137601444e782a108fe11ec4e081cd036a177c30e800504de2722002c9c1001626ec0e682a108fe11ec0da85df0bae26b40d089b700a2273c2f38655022e274c2dd85a9009a3ce47d8820d00523eac1c180a901de2694002809e834311fc23c8295034109be23e847904cb0d6c19a400b8566270402889cf054226b400586050ce2045c4e98dcd052e26da08bc47b08f215340ed835f097903460288696801726b44e084790b76175c00580d080af11f423c833480a301444da89ad054211fc23d8117056626ec02b826e822f01444da89ad054211fc23d89c1022e09944dd826f836a177c2dd8f8b1f0e26ca132c2a11ae6313c4db4117839a074c4dd80d19ae626da02bc1cb0a9226fa028c9ad078e272402886230b82015c77389b280af013477a405188fa11e419a833706a60e0c4e684671f19013602689b5022626b2026c9ad021626c408b89cf1d0601344d8810b135901361508051009a015c23f847d08f603444d48d8301c603ac4d989ad010e04542c789c10bbe0acc0da89ba81a303447768d8284bf1f0c3e084090f9905a6377825f02da05a4518425f948a05cc59342558cba05540af8a4284a71424285891084a307e42f9423184a603e421c83430a69081e07c828316962b441488ace819f0c3c1bd8433025a3a74298852b0a66136a006c00d019d07f6217907483a3058454b41c38946129c47341b987be070a07ec42b085e1ed2007c8d9001e0e0c46485e9119610ac466407b9d06041c08283c9004e01dc19e400f91b201ec00788c880f707443e187b90f4e10fc2008fe100f61eba007c8cb08720ddc0e881fd11aa10e41bb851f01fa10fc007840107fe0a0c0dc88d31a5e0d0c1238b9701f222a20dcc1b9065d03f621c8377126a2204453853d048e0b0431880f911a60604300869d055603f47e241fd9fc20c8421f893511ca091c7e988d283a3235c46583df1192070e20f8e4e837712fc04d8d20832f331c63d82a31741064625f825e831b241411887c0826f03e45bb409781aa025a076c12d05160bf437c8f5681b30a0400140ab8a72389a04ec35f1a15024e27484e501aa1a4203dc43f001e0a2429f82c10272192469c86a90bf617fc14c819907fe13ac0cb8fd720b5005e00b83b280cb005c06c4063802e1d22030c01709fd017e00b80ec8097005c6dd400f802e003a024c017026d011e00b87468057005c0154045802e01ea016c50b0c3d00760b88b2e8037057452b40178036005c16b87410e6e13c428488570e42150c7a7843b0d85005e00d856700be012402280630b0a1d0439d873709e214e428486f3002e0a1c01680031cb231741838264802f1c34719812b00361c8400b8725003a1cda00bc047002e017c0328e5f0775011e3a084150e6e13c400d85090ace1c842a18f4f10ae04e4224401d877a0dec38e401b8e8a) (q (ReplayFast.packedGroup 6 0x2c7c04080cb022a3be430282c6810f08d43ca807f1ae6412425f80610332021c2c28cd3033e0abc2cd85090351021e11a87951ae641243b24081801a0a4c58f407f8c22053c09282d480cf1d9448c890b0f92249c336894480c31e542bd858b200a053c0c480610c220b4a030cdad03fe08d43ca823b200a0bd42bd858b029e3d6c235846900be04e477b806100f207a4328834f0eca1e743cc80630012065c1348cbd16ea0f4c48140619b5a07fc11a87950476401417a857b0b16053c7ad846b02723bdc42a8029009a0d44030806391e21eec47787650f32221c632878b11f1018625f87650f3a3304004c6a10942102c004405f825e053a02ec8f10872256202dcdb90071015e6e386151d35015630586a31b5208e2028c3051dbe0032026c49d1f4e126a025c7c1116203e44894047851a07e428981af1c1a1994156866f02ca1662022c4d51231010e07a825c80830a842cd402f85ce00ba005c4e5001500fe1ab809c807b009407582b88063194c147402f85da017a006c00d00fe013466f802f170a00c41e98cd90ec2337423085f6806300340178b85007a00c454e80c302ca015c502403d809a337c0178b850f8e2c32006ccdd001a00bc5c28b0d01ca042c01e8081182500f601e844b007e17dc66c403f801a00f4225804d19be00bc5c28b0d01ca042c01f835707a6168c02180df0082335c0268cdf005e2e141e98357161a0394085863d1e4603cc1c184b50772339a021cb0d005e2e1404589c280830da4020400d807a010c66c800d19b901060e38041024a0112006c04d19be00bc5c2844b1dca16dc502836906e20032021c03d089633741b185b6807b010c0268cdf005e2e1458680e5021637d407789c306b60d7c1ab803d0b72337466b8ce719b23c742e1849301fe0a840258c6f054a0a8c66a8caf012e01840454043809a337c0178b85161a0394085803f07a6336407785bd00863dd40234043805e2e1458680e5021603bc2e08645009a337c1e98cd90ec2016c1f380551826010c6579015039a025463740438086339c0ec805080ab00bc5c28b0d01ca3de40bc802f170a022c0a8815b1796335402e8e30809b019c031805518260134225802f170a356c586406780aa304c0178b8502a22f2c0338cdc80c7018c66e408181163e7a031c0631f2e0522033c02f16b6022a031c06300ce037c8554067961a304c0268b5b005e022c5c280e502163e7a031cce51e5e338c586802f170a304c0ae844f009a356a02ed0ad04c201740014057827a2f2a023c36119ad00be0178057008e019c040847500c502060338057005e11c40338057079229bc0a7407f809a304a033c05718260134040804700ce05fc58685cf0b76015c6098f8b00fd019e02b80671825020602b8c13005e33940ab807f9f0e2f2a033c1131619018e02b8c13005e33943e18635201e055c33e8bcb1b3e0a0a023c057182600bc0238ce480af015466f802f19ca3b9c5e58d83004e2c3402b844b00c6338c59285c10c2e1b841c1840e80c7015c02a802f08d901760e58c6e80ab3e5c66e402f805e015402bc85919b901562308cdc80a3322c66e84611ab1010e0308cdc80633eec772814c805f304c0178cdb00aa337a017c03119b2010c609802f1d122f2c02e8ed719aa013466f811b02fe17342d88fe5153a021c1a287171f1209046458c6f03d60acc7a686fa805f00c466c802f047e3372017c03119b2014466f802f18260134262805680a300c466c804386ca3bf479440319826010c0288f8717962c340188063195e019c0a981551e523a0c54e8cd5004a007c15081b1000604647a083591c123ec4673406780a23e1c5e58b0d01ce304c0268f7880c701447c38bcb161a039c609804d00ba3de2028ccdf06ae304c08d8043009a2c3402b8e89179601740bf80510b9d01760aa8ed719a9015e586805719bd010665781d30081015e6098031023637c46578c130236061c0868a0280830104625404d819203140268a0480ab114c671402f807a3ea466e400d82220f4c66b8ce706b200bc01f80551916003417d86210c36188c31283470912122c2568c6f00ae0172006c03f19ce335c1e9811100aa322c1ee832b06b200bc03186250c760f9480a84b50b2603240068c1280c701546458359005e0d1c244848b094612946378eb900af3ddc0618a9c80ab0d6401780cb03b216742c98eb90c3a189417d84a3068d00360888cd71ab2112c0068332809b3b9454e4047889e338a020ccaf039a076c6378dcd19cd00f61ab835b19b20cb466b400d870a338a005c4e90446023a002c9cd135a002c04f89b5000a269409e8054800b26b44e6800b013e26d406f800513620394040803f009a11fc23e800d00fa01fc05d89a8801700144d889ad01ca00f44e7800b00ce171400289b1216226b201ec03d016a053a01ec03d135201044e489cd06d2119c2db403d88fa11fc00289b1135a0394040803f016a269403f858f0b8a16cc2c680c1139627340268047017219fc7b7871306820a84120803d035a26ec77b89b700ae074c4df8063138102e64e68005136202044d680e5016a269401f847d08fe01fc2c885ab013e26d44398f32808f00144d889ad01ca020401f80b5134a01fc06189cd008e027c05c40c1808227241968f9c81733e5c4da40b5808227244e68a6f016a) (ReplayFast.packedGroup 6 0xcec17c82af06620d841688e490ec900fe0b7883a805700fc000800b082a116c21f859b09421a841bd812b015e3d5c32786ad078a375c3ee908505f204d409883c91ebe0ce4015403f806e007400580011076166c003846f16b63bfc0c84037850600740058001006e116c22f8573087e3a3c083810505ee3f7417c802701c601dc03a8ec11076166c1e284a10d4207cc0ff88611cc201341a584c7041615b40e08091007e2e34045403780020bdc32d801d00160004741846f012605ac41d401d9da20004231800b003a04fc7ed401d8802010c41d80810d9205a400e8a4a8017002c23180371d5a04fc31c403780163b4400582cd0002118c234846b006e196c200804305e6018a021c65b1d9d00de01b88671eb500de77f813f1ebe36b40e280372026010c1348963118231a43eb4037a026010c134885a8027147c6c6400b806e017c009800b013e2bbc07580bd00be00dc04f801300162bbc0438fe1050502f60ff83031cea3a140808de70e9d021e01b81350002017c352809f0026002c57780eb1dfe0a0403987d91c42182404382f90c72053c6f3846f1f660f22043c02f210a1aa43308ff110962e04484405f88be004c005800100be027a037cec11d6d017e6008cb102be2a3201bc0130016000404f865d04aa2f0c0a98a8a8027002c00080370cfa38c40094009801217aa01bc0370cb5010e0218cb916e60f3c5b6403780163f74714806f1d6e117c000809f04423002009c09f02ce2f0c5b58bfe80173d9400580bd1c523f72005c05f1b7e004c2b980011b1a021c17b820905e2002c01b84ab013d00de0908f1f1f321942005c2f91b7e10fc22f845b059a3d947b18dcf069e0ae46628121006e024408181c7028e038c0058329066200bc04f820b007e022c71090850d56198c3d9408b845e0674419808b0b462baa045c15f02aa2902017c94f124e21344858519005d021e009843f08b63d8c1e4808b010e019a045c3611c91021e166800100263a2426781e1035604ac02f8dbf0ae6363421f845f082a3d8c80f8dcf069e108c17c8141010e022c060821f04ce08ac40387df0fd60d0c64c40c18f421f6471082bb0089021e04383a0811716d410f809e810f0cc409180871fb2022c2af839d1c42034c403408b8d561a8c3318da91e62261c4b78fdf12fd021e3048897043e1e7c3d2880d0bda200202fc0011d65004e166863906060b34756863905f200047f08eff007a3d943528e291b7e0b342c185051dfe3f8404f801300be01ce10d807302ee058c52840739506057c5fb405f9c4213c484286ab0ce6026c29040139b7e0b342c185051dfe3f8400987d91c4200be2ac884d128a242c412889508f60dec0fa84fd1b3a351a009c2cd1fc2087c10d86fb124e21344858433018100267f08e30800315dc18e831f0002002400982cd028e022404f802f14862f1c0b08baa805f00bc5298157152100be0a9816d180d004e18e859b00260c7441d800900020c7c2ba857708de00bc0a3814905ce0e4c03d402f9b820dca004c31f1d9e11ac000831f063a15dc017800900be0a041668c851c421e842da80cd081610043ec405f83160c7c18e8ff70606023c7828183069e01cc04f4009805e062c235831f063a15dc02f8ff706060f140478f0503060d3c00487dc80bf00042bb805f08020c74350405f813e00bc18f805f1c4216d44e2804480bf00bc02f831d00f5017e04f831f050200bc000831d01a21f42017c46908d6000418e85750aee3b4418f831d00be0f2419c802f0729018e1408c850fb21e84022842f178e2a440b28b7280bf005c7ac8063059a022c02f406387423d6406d859a80030c7c18e8577025604e4000846b08d204f47ad809f00c6021c2cd86a101ae0e8406dc08106760d8472481ba81af0f143f9850d0fba102c4e2875d03ea206a043c2cd010e022e1d0836104d232fc481842f1209021e0398361079101ce166808b04d2240c47789c5121d018e18e82e900020b3418f8f5b031611ac09c8577010e01947828183050a07b41a7808b00c61d943ce80090816333202fc2810f423212000c09f063e01cc09c85770aea0c7409a82ed05d2017c14080d704521f64022842f0896000414082290c120b34577859b0fe6075c250801304ea09cc55e80b3021e1b6c1f08df114c1035e044814e80bf017c7bf84f908dd01ce1748139063e0c74032807280ff02241e0807e80e715dc0398f7f029e022406b809e80e711bc039809f00f6035e166821d15de1a84068c3c508161f72066ca8f1789032e2818b9b06d605648578ab681932a44510829514d5031e6a38820818b0c847e940c390de2472060c24d14ee092454140b988ca005404f40b58d7a085204fc7c90f96027c354809d0f8215643d487bf078614f401887c4813f1f34278809d0f8215c4842855d0f76097c32480170ded02763e48097000e027421f904506fe1b843e58097013a1f343e487bd208a1eec279843f06fe1efc29e80070a161ea43e28c87023a06a439c8b18813b1f243df87cb0f7a1f0c10c87c4812f025c2c2805b0019025e17c87c90f9a13c43de87cf0a121f2c7d284370f7d025672f8e7c811f07fc04382f481171a841348904810f04f403f40819076128421986a080ff01fc0308795046a08346b99049097e26e404382a10b0a1d940018cd31426)))) (q (q (ReplayFast.packedGroup 6 0x11c423b8415011a017c82082d320f202bc3508dd70fb9009e18184e10af20bcc09e80111c25008e04f80010116008c013831d1d8a133c0d580cd1231009e0008023013e368405e8918804700a4000851b1d5e3684013809f00460c0c069800e8053000428d8eaf1b423bdc328804d03d200a40d340238002146c75788b91a7a3684013809f00461dcc166804108ba062c0c483c906c21b6480140418002010483c40239172000469e851b004e194424e804d06c2008c1e480bf08ba3c0402082bd06da24641038894814b027c0008da1014a0c7406040a58002368405280d708ee370404c8883020e030a06bc0011b423b3c76880c3921e030c836885081a70b3445c859b026d02f645c884d128a02f448540d18f1e02d2066c945121609b449340c9816a3b441d340c5807e021a060ceb30131024e0498e3105ed003e01f800e817b06bc289823081632f745d38165158d028e11988bc8133388406c401b82e6006a049c2051cc1024622086a6811b37047678476811704e404c40878502078a007c281001d020668d857719d101e684d891e80e7367c038c7a10005019e189809e80c71424340852080bf01e403883ba80a70a043ec8002809714b46d483fa808b3adc0a340438c26027a01fc5850002162a017c313025a0b9200cc319003202c2016cf4908ed009e082810700ea009c01281bf009900ae21f86668023147c74c8010803b412425f400f808a000a005c00f1079000600e800b000200b446c88bd013e156c29f8053125600ac48e402d803a002c000809f005a229445c88af005e10fc45688b106f607f432786ad1f7221ea017c8af013e21ec29e84f1114a155443c8fb905161aac351866b005e22c4200812b115a39342ea83071dfe22da017cda9078607f426c85a6805b027c00e800b000200bc01f830b051a010c0258913025a00b2025c01d013e0004005802f007e010c146830b080204ac01640438002002c00e802f007e027c185853f0aaa03e401b8043208a2234015c28d061600aa021c01d0002002c017803f013e0c2c07c8037110e007418580f9006e0a3400084fb07f22234200812b0072393201fc09f007e233420090450506231c46488cb001e10e407c832309662e2a01fc8d511960f0c2aa88d108f212bc34a887c805f007429f809f0aaa000420a845f08c615cc21f802f119a232446580f91bae0f0c463800911a621f41608289007e0aac0d5832f009a0e8c3fd808c807f21f42fe872d11a100be21f809f003a002c185802f0096223401bc2dd0bfa21d2017c28d0616007429f8555025a00b4015c3c30d1200aa016c001123213c43938e4c805707f41e1902c803b002c00088bb12a6235c00e843f0055007600088d712a6002c45d894d121a00b404f801d12520dfc2008283000e246c21c80f90dc22e6a016c9530002235c00588bb208a00ae494809f003b0a344a684f1061604b472988968017027c000800b129a253c46a89190a7a0074015884d018a019a015c01d124e1c441458894803b10fc8228fe111f6213444a84fb202d002e04f8001003a13c4005843f08020ffc7f0812b09ce00e42c18307210a1aac35186731aa200ac46b88c91d4a2342015ce4d071e0a2c417400b803a0004278809f005a002c01588cd202e2232015c50d09e2155404f802f1196232429e80fd0786375c1bd802b118e146c43e88d1095e17b40188037102a1a1435481f30a0202a4291908509da09c417c84e2806f11e401885a4805f13c480b80cf1111002e494800b11ad00b62788555013e00b4494891b109e235c486842f0a3e0c84062850b06f6251c0fe847b0c9a19e40f983b0805b027c01680c5005500b6420883d108621141bd81fd0c9e00b4417402b813e00ac4698917121224941bd81fd0c9e224c016c6ad1f7100ae2788507094e00ac48989050c4e1752015c4a70fca00ac4818727005900ae23d84f1013e19b41e188c90ece222200ec09f12a600744288fe1087e03144a484a710b9007648e800112a6027c29e88d91132014c14587111255002e067890c8013070c3364001803a0004759878300160afc33a839f01ea112c0048eff037a105422d845f08c60a0433e822f034a00ac01b809f105e22240598a511406286a015c7a11c421f6430480450aaa14f481e802b1216209442687310e6a0dec05983db1a8e13f40fa851906821aac33c8119134d00ae3048dd70b6a14f41e1851b0056206440780b307b60cfc1e4849906763dca015c53d0aaa351c13986a900622122004c01d00023acc00582bf073e0a84225800908be118c2b9802b050212fc0e0803f005e3d044ea8aea805f00740008eb300160afc1cf80090ae600ac01f8e2107fa01143c187d9097e19d40d280f5005e1d941218c6504e6091440c8257104500fe00e80011d66002c15f839f001215cc0158281097e0704231845f0cfa08bc33a81a508b60a84225803f112e028c1e482f906621d9449f82d112a500fe25f80370c0e1fba01bc2bf0ffa1b0404f815f14ce0a5450d402b9fba13047ee8e19031e3ada004c01d1d5a18e409f80011d663f84140800b057e0e7c00486750eb21e0c25f809f00e600ac408882f04e600ba015c2bf0ba61d94121816302be032200ec01d0016000401b802b01321a8401f845f013e1d442548ee5078a102c3ee814b0742) (ReplayFast.packedGroup 6 0x2144423883f0256107473c88488023001c00e800309be004464e8003003a0eda008c0270fb21e84240808f1c41000e00180110cb639ac22140039cd600fc00e8065050201c4140802700a6026400180590b2e1202042c303003f021404f8009000e009c00f851f1082214442385971089007e0428009003d02167ea8dad000e203c4288069060220ba034c03f001900a620c80731b4d001e01f8006803f110c2c14015884e0eba003c085003e0074120809f000e110c09c8ec5002a00a47678dd50fa900a60498742802b220c0834007804e001c2bd854f002a01f4034868d199500561418e31002a418c0144085803e00743e180890a9e0b343f6808507ae0a0c15a40899fee110a00fc01d004e001c12080c50b02000c1398481207a007c00782cd1992204a042c7c304823b3c54980b3120d01be21885c680af0dfc04a401b82ea006a00fcda1003d00ae000802a80270c7c009402d885e03b2013c02d004d00de01f8da0805b015c01b809f025a01bc016894f12a2422c44a800905160c1c48c8e4d09a203b202bc89500de027c01b894f0516021426984d1017a102402b4085929e00dc04f806f1b221a8c6d48d51047224ca03dc4431fc101be01b894f004e0b5c17e82da804f00b44a88037129e009c20480a6804f01bc46a801d004e24cc48c807b0c66027c45c803707b2253203dc94f0b2a398c49e406f92a200b604f802d006e01bc30988d480df027c0168eab006e10d41f7894f11aa0114037402d80f60a8404f8037086a253c04286b51b1e165447d893d08f2382c75e82f9126621c400b8825005a242a042c07b013e00dc21a8ea10a1e213418d894480f700dc2b383ef129e02142c3807b0121021604f88b9006e10d44a78085123223ec35d8d78810b22e4042809f006e235412d8918810b005c04f88b90a8a00dc21a894f0cbe1ad42ca8085078622542ca85550e5a031a042c94f113a351c416407b881224ca01bc919012e0a8449380371a9a027c141803f01a500de03d8037126501ee4a6894f1232030c47d4037924e00dc045908b012e0a8409c8e6b1b723fdc01f877f00f60b342cd82f9060e2ddc05b86a31a6a02244c180f9101500de04b82a1018220d404e80f912ca02144a680370d16197c35b85ff10ea221201bc097013a03e44a7894d11da00dc451409d929a025c46f868b1305013607c82a1009a2e3c43180d0812f249c48c88b9013a025c4a8890b0a2a03244a680ab060e1e0a055c94f112a02ac7fb8824819310ec46a8eab129e011444a40c38372242a04ec09d007e22544a78d9f109a24f427b8027202e2352060c0011e7502f64a784f7132102de38d894e816b0c4c02240a79266007446a40a5863e1dfa050cebf1c66026203ec30300f9026e85780939b822b7a047c59710810236495890f11b2033c4284089a0ca3aec4a6408799e62b1c0b88ba680bb10ec02e408189d640c2007c03f001e0f7c043407f9b5a087403f80a680fb418c04740758102347a039c4091cc901be16d888c80bf210c75f88ae809b03e43bc40479e8e37ba022c2dd0d6a0bf42978dc91a890106298852d1a7500f62058db9125100ce6708c0f01120742016c37b0a2e0b3c82f40238852195a008c31f0013000474080110012008c82d87f08047002400880011ba6008c82d897910d2262c1a180b30afe00b47678461003a0112016c0330f1a00b2019cab3184619f4718852680470024008905b12d100260088023002200046e9804d00121e8c40187db0fce1edc28c842b00821eb2004c0011ba600441f7800912e6217c46e830f025a017c5e980ad01421fa467a8047214222e41278033007a1c7a004c011109a00046e980110166017c46988df0012253202fc30f025a2a9c7188bd2809b20244ba898110ee2674475837b0592361c0fe404591c61fc44348969061e08f2019c0dd1d8200ca020c2fd05160e0201ec06f091e0a02014c13d027e1e52008c09f0002001c0468029016a004438f801d00023a2475b8ec1000611dc82080751ba600f42be84e920b60234050813b00a202a46bd872300fa08347d8824f0ed217cc05b884e80530004008905b1ba600740148ee701420ae2014c189031600040038011003a15fc230857d09d21384046805100520034019823703ba093c6768bd905b220f2014c001000e02340088189031600742bf8461028600a4019cf05169a36f415b40298002083c0284011803a0004003808d0afa0344064813f031604f402880110f29009e00e80270b16367a013c03f003f0c74759801d1f963b1409f813502720a0405f809900a6000c0398481081230d45618cf0803b112c0008da1014a027c0118007003a0c747e58ec50afa374c759809305f20504267813f0a0a1d640198281045a021c262871f0d8a0114744849f096e12e40848df1186100760118007013e00046d0801d005211c423b808d004e034408382830af2007c0a4814705ce13e2014c0011da2009e140800f010e000c166903d05c603e41608b76803b008c003809f014a00046d0808b1106005c1818107001a00a40c58ecf00820134013857d00be02f411a80031dee0074824809b18f228341098ac8817b077c5a98285030607b43b28ba919a631fc151879880bf04f4719404d8002368400b83030082008c003846c80831184830808e8053)) (q (ReplayFast.packedGroup 6 0x3654487402d92a612bc4a0401d88960fbc2c38417003900ae04f841d0896001c2c3801c804b04b420480550ac1008604f800901820c84046401591fe027c00a8025060a231c40b82ff00d100560108901004a231c011888705160054479802b001223c4183842f005a0fd2015c025118e0054479812d0046009c47a8315006500564438025118e008c01384f10042240406088ef076e23d42858fb90d561a8c80b862f0ce6354441f89a10a3e09c401588ab0616372c72a84dd0256005420080ad02ca054c13585770ef900ae01f8d9e804b008400389008043009c04f88ff09e214242b38021002223c402d907c8043027c4798435005622ac012883f1d421ad42ca8020805723dc479809f0aae151441b86b7110e130c1e188f0804b23fc2788509004a33bc18d82f920fe23e2010c8ff09e2009400780210abd0096012802b082a003404f843511e500ae46388ff013e02d44434025918e019c47f88c7004a01144434025884a23d2010c887099223fa00dc8cf0dc6211a006c0c1003601240108fa3013e009401f800d0272360c3d580b0801b006c01f804900423e8c04f8025001a360c015400d803600fc060804900423e8c1928327040606dc01c8051001a089409f80568057021c1d68aa702e62e3a00dc04100560124010805d1f7e027c00d8373027201842388001064d01860158049004201747df8041017101762398001005601240108041013e02fc1b98061003500ae0158049004202ec06a803f08e5016e02e88f08057010404f804906e6006c09c805b040600aa02dc04101f6027c1b9813900720bac182822501020ffa015c3250056009a02bc08108050106024802502063ca403b8056807b254c01e89351252102404f8007008204b401180328083001c46b403d9252001c46b809f123600241838953000e008c1cb854a807713c4204807308321152016c40b2126231c016888680470bf4099401b804600ec00d8a3102c22cea011c05b0c6d003e01380039fee001c007892d00ca000c003800f1c6604ac04f890108161db4488400f8006019400783031c6623f401e8ff7013e04ac1f58928801f0c0c03e806f00ea0c0c0018fc70c821ad42ca85711b72248a001c06511fe13cc0038ff7131e018c2848003060633bc495837903fe027c21a800f02560bbc18389530c821ad46cd83fb008205f435c86730c5e243c34988648007018c7fb8075000626344628023086225da011c5451fee26342848007131e15a435b899b09860f0c48d400380c63fdc001802300e2027a011c09f0006018c011807500fe12bc7fb898880ff12dc25785390896083421a90290d6e17ec2ff86610aa622d414483171ffe0a9c154887507c603dc3218df50bb6098c14e407180e21c0418b88c28047008c031c00712ad008e03288ff00ca3fdc03f84f300463acc1838063095e264a011ceb300ca3fdc03f83070c06008c2038988804714240328ff700fe14e4183856b0d7219cc71a862909e6018c25b80070b120e240118085001e24ac09581a2810b001c6874023860e1424181820d048233bc04f82cd004605ec0f8873f0b7d01fe00389a3131a257449a850906f2101c721891a80eb226444b8ff700de0c0c04f807500fb0c1c7344075800e01d445089c5113d01d632086b50b2a15c4446406f80ca221c03788fe80e314243e9845080df001c03289011d660c1c7e3806511ed018609c832680b71b742d040599122019402c803f0266003202cc4ef112e12bc05482f900b6120c24283310332075413884cb0d06165402c405b85f213bc32986a900b3157c44c40538a0e187a01dc01b02c605dc5144033883a015437e40138132367c4ab850900a23afc095831b0272027c4a4892b0a8210d42b486b51b3624747ab837b121d003e01f80a08007007c019800301821a82001c01f0066003c00987dd015e002418383c51076000c3fa83970a96009a019c83b0fda0f14250842700661f7427d8def1c9e103435583dd0c521a5c1c34033803e0f1401980111cd6353415787f50256382c3518d51071e1fcc01bd00d006b00fc0284033878a12843508597004d007e019801f004d00ce41d819f087a128200fc19f078a007c008800f0d41007e3fb804e803b0fbc204844480230be402d400f815e007400887dd000602bc007887b1076007444b853d05f20f0c0cf8317094201bc0958e66801f00741e2801f00ca003c3ee401f878a0c0441382c1014500761e282db05fa1f8a009c0af00230f14007c9c51075001e00e80370022001c001883f006a027c422885100260c740078f051d820a048318f13108e107436b88830cb2040422b80cb0aee026c6954013801e00dc0428280802300dc0078ff70501003e0088ff7000e004c4178851003a000c4078301001e1a94008400f908e214441f840d004e13c420a800f0309004e0088139014900460198011013e147c18f803b003e0c0c0d2801300063b7400e865b1b42064c18a8027141231541088819103e20742cb88288067004432d8da10006064c00e83151939004604f80110606007c003801d0006137c029800d0aee018403e803280a70044181801f000e007400184df00a6016420a807d00fe052454c8c0515da0a4c41740598606007c183801d000641cc36a807480a7001c00e800300220c0c0bc8149108a) (q (ReplayFast.packedGroup 5 0x1c129800d1c021ad42ca800f1112009404f837b00320ef4417812b040a080417c82f4801f004c00382531c021ad42ca86b9001601942aa8d47210a206417c837b077a04ac4108ea92035003600580650026001c1f7829b1206206c445837b1a8e0c0401086ab009e04ac29585450a22017a004c0090056004a004c009000a2322004c01308120014278850b06f6106401d802900e6007408d862b0d06001c1d58537053e2684384870b06ae21b2002c01f00260034007801309e2001448388890012027c183812d1ca9001600f800f05ae004c278850b06f600541068305000a1a643558d91111e002404f830703ed005604f8025001e0fbc00984f1019e008c4238015061601ec45940238046009600580591021008e0078009060e0056096801309e23952006c00d013d003e007801480434214027804b0d45007e00982d70045005616b90a5002624442788955210a1aac7fe9042801f0b5c00980230085003620e80248017003c00380130016008c0068015013e04b400f84330ac9007e113856480170054009800d0816003c003800b119623241e68e23013d00360078007001a005400984f1119a21fc482850b00420c5449083b70ac6011c355801f07d100860068905001e244c00388cd013e10e40048307002a0ddc009887f111a13c401e855f1d46091c3558845124a147c0c0400f813e004c010800f001a00542fc802f911a20746a386a31a6a415c4894021802a0034496800f1056027c009840b11363a4c3518da91af2247a007c00f0042003449680150026102c46d802309e2158c3518da911b6027c09683f712210086007800d002613c4010888d119a00b66c886a31a6a0632010c013002a1f4c1f9401f83b20ddc00984f10c520e3400f803f13b5007e1bb850b09e2155434c870f01060942006c01f002a0044060809f001a1054129801309e2157c35586a30c5e34d401081fb00da02cc19f802d033e01e46988852805b13c47878fa5123500864888f0f1205007e009801f122a00fc1628014803f007c008801500260edc0108939120e027c21c8013210a1aac31786730c1e127c036833f0686400c4984021807e40ba00fc0110ace161c2a18013002a0edc817868f120d004e4a988991282085c2578013117a3b8434e9043121d004e4a98013000e00fc4a084af042e367c428850d123a00843b789368027254c44c89570a7214242ab803f123a00e449b80330d721adc3398661005a154400f8013001e236414583cb12920104017892b0022243c188860f10a2358400a402f805e027a020c415085a00344954039923a254c4ab8f510d6e198401686b28067) (ReplayFast.packedGroup 4 0x270006001400380010026027c004802f125900260028e6b0015000e00180058016004c002800d001200d4106809f1cbe009420a80b48013003c006809f0012094c002801309e2004444d89550d8a405c029849f10a60e6c4a5400f813e002448f803f1bfa22fc192804c801b00240028001125a000400984f1005a2232004c01309e200140048001111a3644355890500260004278905d2085002600480130016027c0028d4d002204ac84286a31aa20e3c01b88431082212410c884e8013004c005809f018200143948011111e24bc842801b00d6403440f40059196004c2788001119a0044002855f0d52198446788d10336235a002c00b0002233472f84150022004c27880c11196236c129907c8003002c00984f10aaa0fbc0028009001a233c00788db00022324285837b10fa232c1e1803d00a214f405488d108f200c425786850d521694291855f03e609c417c823a801f001400688cb001e004c284800b000a003427885431e9e0be476f80a911920dec12c83bc801f0014835800d800e002400580130aaa094c006891112720dec00b882b11360c0400788531c7e07d413f8942801f001c006801307de0a6c488800b001224e400b882b1136247c1e1837b1a8e1a8c6d483fb02563afc0cf400d8026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20657 : (runProg 6 (evenMask 217) (s20657,get4 s20657 0) p20657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [48] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h32 h40 h64 h74 h78 h79 h96 h103 h106 h107 h110 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
  have good : Claims4 f s20657 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5044 u79 79) u114 114) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u117 Z1059 117),(R Z6833 u40 40),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z7438 u40 40),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3577⟩,⟨⟨(R u1 Z180 1),(R Z5333 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z6978 u110 110),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z2576,Z7633,Z2576,Z2576⟩,Z3826⟩,⟨⟨(R Z540 u79 79),(R (R Z5597 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1518,(R Z7109 u74 74),Z1518,Z1518⟩,⟨(R u117 Z2789 117),(R Z7816 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩,(R Z4326 u103 103)⟩,⟨⟨(R (R Z781 u14 14) u32 32),(R (R (R Z5812 u107 107) u120 120) u126 126),(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R Z1919 u103 103),Z7254,(R Z1919 u103 103),(R Z1919 u103 103)⟩,(R Z3261 u125 125),(R Z4636 u120 120)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5121 u32 32) u96 96) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1108,(R Z6898 u74 74),Z1108,Z1108⟩,⟨Z2407,(R Z7468 u40 40),Z2407,Z2407⟩,Z3637⟩,⟨⟨(R Z254 u14 14),(R Z5396 u90 90),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1341,Z7004,Z1341,Z1341⟩,⟨Z2667,(R Z7676 u40 40),Z2667,Z2667⟩,Z3868⟩,⟨⟨(R u68 Z580 68),(R (R Z5625 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1597,Z7173,Z1597,Z1597⟩,⟨(R (R Z2880 u40 40) u64 64),(R Z7840 u40 40),(R (R Z2880 u40 40) u64 64),(R (R Z2880 u40 40) u64 64)⟩,(R (R (R Z4436 u32 32) u96 96) u107 107)⟩,⟨⟨Z888,(R (R (R Z5869 u120 120) u124 124) u126 126),Z888,Z888⟩,⟨(R Z1972 u110 110),Z7285,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z3353,(R (R (R Z4924 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R (R Z5236 u32 32) u96 96) u103 103),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1129,Z6920,Z1129,Z1129⟩,⟨(R (R Z2448 u103 103) u107 107),Z7503,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,Z3729⟩,⟨⟨Z334,(R (R Z5455 u103 103) u107 107),Z334,Z334⟩,⟨Z1398,(R Z7031 u110 110),Z1398,Z1398⟩,⟨(R (R (R Z2714 u114 114) u120 120) u124 124),(R Z7721 u40 40),(R (R (R Z2714 u114 114) u120 120) u124 124),(R (R (R Z2714 u114 114) u120 120) u124 124)⟩,(R (R (R Z4070 u32 32) u79 79) u96 96)⟩,⟨⟨(R u78 Z686 78),(R (R (R (R Z5641 u32 32) u96 96) u114 114) u126 126),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1770,Z7197,Z1770,Z1770⟩,(R u57 Z3010 57),(R (R (R Z4464 u32 32) u96 96) u126 126)⟩,⟨⟨Z966,Z6493,Z966,Z966⟩,⟨(R Z2082 u120 120),(R Z7342 u64 64),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3420,(R (R (R Z4983 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z5265 u103 103) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1172,Z6943,Z1172,Z1172⟩,⟨Z2489,Z7567,Z2489,Z2489⟩,Z3778⟩,⟨⟨(R u68 Z379 68),(R (R Z5557 u107 107) u126 126),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1471,(R (R Z7062 u40 40) u74 74),Z1471,Z1471⟩,⟨(R u117 Z2737 117),(R Z7763 u110 110),(R u117 Z2737 117),(R u117 Z2737 117)⟩,(R Z4167 u114 114)⟩,⟨⟨Z714,(R (R Z5718 u103 103) u107 107),Z714,Z714⟩,⟨(R u68 Z1848 68),(R Z7234 u110 110),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R (R Z3181 u58 58) u64 64),(R (R Z4542 u103 103) u124 124)⟩,⟨⟨(R u68 Z1004 68),(R Z6725 u40 40),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2250,Z7399,Z2250,Z2250⟩,Z3501,(R (R Z5011 u79 79) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5052 u79 79) u120 120) u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u117 Z1067 117),(R (R Z6870 u40 40) u110 110),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2351,Z7442,Z2351,Z2351⟩,Z3586⟩,⟨⟨(R u65 Z202 65),(R (R (R (R Z5341 u32 32) u90 90) u96 96) u103 103),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u57 Z1239 57),Z6982,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2613,(R Z7642 u64 64),Z2613,Z2613⟩,Z3830⟩,⟨⟨Z546,(R (R (R Z5603 u32 32) u96 96) u103 103),Z546,Z546⟩,⟨Z1564,(R (R Z7127 u64 64) u74 74),Z1564,Z1564⟩,⟨(R u53 Z2808 53),(R Z7820 u40 40),(R u53 Z2808 53),(R u53 Z2808 53)⟩,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨(R u78 Z797 78),(R (R Z5826 u114 114) u126 126),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1946 u40 40),(R Z7261 u110 110),(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R (R Z3315 u96 96) u120 120) u124 124),(R (R Z4678 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5125 u32 32) u96 96) u126 126),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1116,Z6902,Z1116,Z1116⟩,⟨Z2411,(R Z7476 u40 40),Z2411,Z2411⟩,Z3675⟩,⟨⟨(R u78 Z274 78),(R Z5428 u124 124),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1364,(R Z7010 u40 40),Z1364,Z1364⟩,⟨Z2672,(R Z7686 u64 64),Z2672,Z2672⟩,Z3876⟩,⟨⟨(R u68 Z592 68),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7181,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R (R Z2885 u40 40) u64 64),(R (R Z7850 u64 64) u110 110),(R (R Z2885 u40 40) u64 64),(R (R Z2885 u40 40) u64 64)⟩,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R (R Z916 u90 90) u114 114),Z6061,(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,⟨Z1995,(R Z7292 u64 64),Z1995,Z1995⟩,Z3373,(R (R (R (R Z4939 u32 32) u79 79) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z5241 u32 32) u96 96) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1134,Z6927,Z1134,Z1134⟩,⟨(R (R (R Z2453 u79 79) u103 103) u107 107),(R Z7525 u40 40),(R (R (R Z2453 u79 79) u103 103) u107 107),(R (R (R Z2453 u79 79) u103 103) u107 107)⟩,Z3735⟩,⟨⟨(R u4 Z345 4),(R (R (R Z5510 u32 32) u96 96) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1420 u32 32),(R Z7036 u64 64),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R (R Z2718 u114 114) u120 120) u124 124),(R Z7726 u64 64),(R (R (R Z2718 u114 114) u120 120) u124 124),(R (R (R Z2718 u114 114) u120 120) u124 124)⟩,(R (R Z4100 u79 79) u114 114)⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R (R Z5645 u32 32) u96 96) u126 126),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨(R (R Z1813 u103 103) u107 107),(R Z7201 u64 64),(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,(R u57 Z3014 57),(R Z4478 u107 107)⟩,⟨⟨(R u4 Z973 4),Z6537,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),(R Z7352 u64 64),(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110),(R (R u106 (R (R Z2184 u74 74) u105 105) 106) u110 110)⟩,Z3427,(R (R (R (R Z4987 u32 32) u79 79) u96 96) u120 120)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z5288 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1178,(R Z6953 u40 40),Z1178,Z1178⟩,⟨Z2499,Z7579,Z2499,Z2499⟩,Z3787⟩,⟨⟨(R u1 Z398 1),(R (R Z5575 u114 114) u126 126),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1476,(R Z7073 u74 74),Z1476,Z1476⟩,⟨(R u117 Z2745 117),(R (R Z7783 u40 40) u110 110),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z4236⟩,⟨⟨Z718,(R (R Z5728 u103 103) u120 120),Z718,Z718⟩,⟨(R u68 Z1857 68),Z7238,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R Z3232 u64 64),(R Z4590 u107 107)⟩,⟨⟨(R u68 Z1012 68),Z6754,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u106 Z2279 106),Z7409,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3527,(R (R (R Z5026 u79 79) u107 107) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5075 u32 32) u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z6882 u64 64),Z1088,Z1088⟩,⟨(R (R Z2371 u14 14) u42 42),Z7450,(R (R Z2371 u14 14) u42 42),(R (R Z2371 u14 14) u42 42)⟩,Z3594⟩,⟨⟨(R u65 Z212 65),(R (R (R (R Z5346 u32 32) u90 90) u96 96) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1299,Z6989,Z1299,Z1299⟩,⟨Z2639,(R Z7661 u40 40),Z2639,Z2639⟩,Z3839⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5607 u32 32) u96 96) u103 103),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1568,(R (R Z7146 u40 40) u74 74),Z1568,Z1568⟩,⟨(R u53 Z2818 53),(R Z7831 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R Z4386 u107 107)⟩,⟨⟨(R u65 Z840 65),(R (R Z5839 u114 114) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1951,Z7269,Z1951,Z1951⟩,Z3321,(R Z4692 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5197 u90 90) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1120,Z6908,Z1120,Z1120⟩,⟨Z2415,(R Z7482 u64 64),Z2415,Z2415⟩,Z3686⟩,⟨⟨Z296,(R (R Z5435 u32 32) u96 96),Z296,Z296⟩,⟨Z1373,Z7020,Z1373,Z1373⟩,⟨Z2678,(R Z7699 u40 40),Z2678,Z2678⟩,Z3880⟩,⟨⟨(R u78 Z631 78),(R (R Z5633 u32 32) u96 96),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,(R Z7187 u64 64),Z1712,Z1712⟩,(R u57 Z2926 57),(R (R (R Z4453 u32 32) u96 96) u120 120)⟩,⟨⟨Z938,Z6193,Z938,Z938⟩,⟨Z2003,(R Z7301 u40 40),Z2003,Z2003⟩,Z3382,(R (R (R Z4953 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R (R Z5245 u32 32) u96 96) u126 126),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1153,Z6934,Z1153,Z1153⟩,⟨Z2461,Z7543,Z2461,Z2461⟩,Z3741⟩,⟨⟨(R u68 Z365 68),(R (R (R Z5515 u32 32) u96 96) u114 114),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1444 u90 90) u124 124),(R Z7042 u74 74),(R (R Z1444 u90 90) u124 124),(R (R Z1444 u90 90) u124 124)⟩,⟨(R u53 Z2724 53),(R Z7731 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,(R (R Z4112 u79 79) u124 124)⟩,⟨⟨Z706,(R (R (R Z5649 u32 32) u96 96) u120 120),Z706,Z706⟩,⟨(R (R Z1817 u103 103) u107 107),Z7212,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,(R (R Z3074 u58 58) u64 64),(R (R Z4518 u103 103) u107 107)⟩,⟨⟨(R u4 Z982 4),Z6557,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2196,Z7367,Z2196,Z2196⟩,Z3471,(R Z4994 u79 79)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z5301 u114 114) u126 126),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,Z6959,Z1182,Z1182⟩,⟨(R Z2503 u110 110),(R Z7604 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3794⟩,⟨⟨(R Z464 u42 42),(R (R (R Z5589 u32 32) u96 96) u107 107),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7080 u74 74),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R u53 Z2755 53),(R (R Z7793 u64 64) u110 110),(R u53 Z2755 53),(R u53 Z2755 53)⟩,(R (R (R Z4262 u32 32) u90 90) u96 96)⟩,⟨⟨Z722,(R (R (R Z5739 u103 103) u114 114) u120 120),Z722,Z722⟩,⟨(R u68 Z1863 68),Z7243,(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z3237,(R (R Z4608 u107 107) u120 120)⟩,⟨⟨Z1018,(R Z6787 u40 40),Z1018,Z1018⟩,⟨Z2299,Z7425,Z2299,Z2299⟩,Z3543,(R (R Z5032 u79 79) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5116 u32 32) u96 96) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1101,(R Z6886 u74 74),Z1101,Z1101⟩,⟨Z2403,Z7458,Z2403,Z2403⟩,Z3620⟩,⟨⟨Z228,(R (R (R (R Z5350 u32 32) u90 90) u96 96) u126 126),Z228,Z228⟩,⟨(R Z1310 u58 58),Z6998,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R Z2660 u113 113) u123 123),Z7671,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩,Z3860⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z5621 u32 32) u96 96) u107 107) u120 120),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1573,(R (R Z7161 u40 40) u74 74),Z1573,Z1573⟩,⟨(R u53 Z2822 53),(R (R Z7836 u40 40) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4422 u32 32) u96 96)⟩,⟨⟨Z864,(R (R (R Z5858 u114 114) u120 120) u126 126),Z864,Z864⟩,⟨Z1963,(R Z7277 u64 64),Z1963,Z1963⟩,Z3339,(R (R Z4714 u120 120) u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z5206 u90 90) u126 126),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1125,Z6914,Z1125,Z1125⟩,⟨Z2419,(R Z7487 u64 64),Z2419,Z2419⟩,Z3722⟩,⟨⟨(R Z328 u79 79),(R (R (R Z5439 u32 32) u96 96) u120 120),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z7025 u40 40),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2684,Z7713,Z2684,Z2684⟩,Z3884⟩,⟨⟨(R u78 Z635 78),(R (R Z5637 u32 32) u96 96),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u106 Z1743 106),Z7192,(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R u57 Z3000 57),(R (R (R Z4458 u32 32) u96 96) u124 124)⟩,⟨⟨Z956,(R Z6377 u40 40),Z956,Z956⟩,⟨(R Z2078 u103 103),(R Z7306 u64 64),(R Z2078 u103 103),(R Z2078 u103 103)⟩,Z3412,(R (R Z4976 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z5256 u126 126),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1161,Z6939,Z1161,Z1161⟩,⟨Z2485,(R Z7555 u40 40),Z2485,Z2485⟩,Z3759⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5519 u32 32) u96 96) u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1450,(R (R Z7047 u40 40) u74 74),Z1450,Z1450⟩,⟨(R u53 Z2731 53),(R Z7753 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,(R Z4126 u90 90)⟩,⟨⟨Z710,(R Z5662 u103 103),Z710,Z710⟩,⟨(R u4 Z1828 4),(R Z7226 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u53 Z3122 53) 57),(R Z4534 u103 103)⟩,⟨⟨(R u4 Z989 4),(R Z6661 u40 40),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2212,(R (R Z7387 u40 40) u64 64),Z2212,Z2212⟩,Z3493,(R (R Z5005 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z5310 u124 124) u126 126),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1203 u32 32),Z6969,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7622 u40 40) u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3805⟩,⟨⟨Z512,(R (R Z5593 u32 32) u96 96),Z512,Z512⟩,⟨Z1500,(R (R Z7089 u40 40) u74 74),Z1500,Z1500⟩,⟨(R u53 Z2760 53),(R Z7802 u64 64),(R u53 Z2760 53),(R u53 Z2760 53)⟩,(R (R Z4303 u90 90) u124 124)⟩,⟨⟨Z758,(R (R Z5792 u107 107) u120 120),Z758,Z758⟩,⟨(R u53 Z1879 53),Z7249,(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z3257,(R Z4618 u107 107)⟩,⟨⟨(R u53 Z1038 53),Z6803,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2320,Z7432,Z2320,Z2320⟩,Z3550,(R Z5037 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5047 u79 79) u120 120),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u117 Z1062 117),(R Z6838 u64 64),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7439,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3579⟩,⟨⟨(R u1 Z181 1),(R (R Z5334 u90 90) u114 114),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1232 u96 96) u120 120),Z6979,(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R Z2581 u58 58),Z7634,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3827⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R (R (R (R Z5599 u32 32) u96 96) u103 103) u107 107),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u78 Z1534 78),(R (R Z7112 u40 40) u74 74),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R (R (R Z2805 u114 114) u120 120) u126 126),(R Z7817 u64 64),(R (R (R Z2805 u114 114) u120 120) u126 126),(R (R (R Z2805 u114 114) u120 120) u126 126)⟩,(R Z4336 u107 107)⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5813 u107 107) u120 120),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1924,Z7255,Z1924,Z1924⟩,(R (R Z3263 u123 123) u125 125),(R Z4638 u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5122 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1110,(R Z6899 u74 74),Z1110,Z1110⟩,⟨Z2408,(R Z7473 u64 64),Z2408,Z2408⟩,Z3641⟩,⟨⟨(R u78 Z263 78),(R (R Z5414 u90 90) u120 120),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1349,Z7006,Z1349,Z1349⟩,⟨Z2668,(R (R Z7677 u40 40) u64 64),Z2668,Z2668⟩,Z3873⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5626 u32 32) u96 96) u114 114),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1600 u79 79) u96 96),Z7177,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2881 u64 64),(R (R Z7841 u40 40) u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩,(R (R Z4438 u32 32) u96 96)⟩,⟨⟨Z890,(R (R Z5872 u124 124) u126 126),Z890,Z890⟩,⟨(R Z1974 u110 110),(R Z7287 u110 110),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3355,(R (R Z4933 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z5238 u32 32) u96 96) u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1130,Z6921,Z1130,Z1130⟩,⟨(R (R (R Z2449 u79 79) u103 103) u107 107),Z7510,(R (R (R Z2449 u79 79) u103 103) u107 107),(R (R (R Z2449 u79 79) u103 103) u107 107)⟩,Z3730⟩,⟨⟨(R u4 Z335 4),(R Z5486 u126 126),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1404,(R (R Z7033 u64 64) u110 110),Z1404,Z1404⟩,⟨(R (R Z2715 u114 114) u120 120),(R (R Z7722 u40 40) u64 64),(R (R Z2715 u114 114) u120 120),(R (R Z2715 u114 114) u120 120)⟩,(R (R (R Z4072 u32 32) u79 79) u96 96)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z5642 u32 32) u96 96) u114 114),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1782,(R Z7198 u110 110),Z1782,Z1782⟩,(R u57 Z3011 57),(R (R Z4466 u32 32) u96 96)⟩,⟨⟨Z967,(R Z6509 u40 40),Z967,Z967⟩,⟨(R u57 Z2095 57),Z7344,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3422,(R (R (R Z4984 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z5282 u107 107) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1174,Z6944,Z1174,Z1174⟩,⟨Z2490,Z7575,Z2490,Z2490⟩,Z3780⟩,⟨⟨Z387,(R Z5562 u120 120),Z387,Z387⟩,⟨Z1472,(R Z7066 u74 74),Z1472,Z1472⟩,⟨(R u117 Z2740 117),(R (R Z7765 u64 64) u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩,(R Z4178 u124 124)⟩,⟨⟨Z715,(R (R Z5720 u103 103) u107 107),Z715,Z715⟩,⟨(R u68 Z1851 68),Z7235,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z3182 u64 64),(R (R Z4544 u103 103) u124 124)⟩,⟨⟨(R u68 Z1006 68),(R Z6734 u74 74),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z2264 u42 42),Z7402,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3503,(R (R Z5021 u79 79) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5053 u79 79) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1069 117),(R Z6872 u40 40),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2356,(R Z7443 u64 64),Z2356,Z2356⟩,Z3589⟩,⟨⟨(R u65 Z206 65),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u57 Z1242 57),Z6983,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2623,(R Z7651 u64 64),Z2623,Z2623⟩,Z3833⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z5604 u32 32) u96 96) u103 103) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1565,(R (R Z7131 u40 40) u74 74),Z1565,Z1565⟩,⟨(R u53 Z2809 53),(R Z7821 u40 40),(R u53 Z2809 53),(R u53 Z2809 53)⟩,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨(R u78 Z799 78),(R Z5828 u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1947 u40 40),Z7262,(R Z1947 u40 40),(R Z1947 u40 40)⟩,(R (R (R (R Z3316 u96 96) u120 120) u124 124) u126 126),(R (R Z4682 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5126 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1117,Z6905,Z1117,Z1117⟩,⟨Z2412,(R Z7477 u40 40),Z2412,Z2412⟩,Z3682⟩,⟨⟨Z277,(R (R Z5431 u32 32) u96 96),Z277,Z277⟩,⟨Z1365,(R Z7015 u64 64),Z1365,Z1365⟩,⟨Z2673,(R Z7687 u64 64),Z2673,Z2673⟩,Z3877⟩,⟨⟨Z599,(R (R (R Z5630 u32 32) u96 96) u126 126),Z599,Z599⟩,⟨(R u1 Z1663 1),(R Z7182 u40 40),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2920 57),(R (R Z7851 u64 64) u110 110),(R u57 Z2920 57),(R u57 Z2920 57)⟩,(R (R Z4444 u32 32) u96 96)⟩,⟨⟨Z917,(R Z6077 u40 40),Z917,Z917⟩,⟨(R Z1998 u40 40),Z7296,(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z3375,(R (R (R Z4941 u79 79) u90 90) u103 103)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5242 u32 32) u96 96),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1135,Z6929,Z1135,Z1135⟩,⟨Z2454,(R Z7530 u64 64),Z2454,Z2454⟩,Z3737⟩,⟨⟨(R u4 Z346 4),(R (R (R Z5512 u32 32) u96 96) u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1441 u90 90) u96 96),(R Z7037 u74 74),(R (R Z1441 u90 90) u96 96),(R (R Z1441 u90 90) u96 96)⟩,⟨(R u53 Z2721 53),(R Z7727 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩,(R Z4104 u79 79)⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R Z5646 u32 32) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R Z1814 u103 103),Z7204,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z3015 57),(R Z4490 u114 114)⟩,⟨⟨(R u4 Z976 4),Z6541,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2191,(R Z7361 u64 64),Z2191,Z2191⟩,Z3441,(R (R (R (R Z4988 u32 32) u79 79) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z5289 u124 124),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1179,Z6956,Z1179,Z1179⟩,⟨Z2500,Z7586,Z2500,Z2500⟩,Z3789⟩,⟨⟨(R u65 Z424 65),(R (R Z5582 u120 120) u126 126),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1481,(R (R Z7076 u40 40) u74 74),Z1481,Z1481⟩,⟨(R u117 Z2751 117),(R Z7784 u40 40),(R u117 Z2751 117),(R u117 Z2751 117)⟩,(R Z4240 u120 120)⟩,⟨⟨Z719,(R Z5731 u103 103),Z719,Z719⟩,⟨(R u68 Z1859 68),Z7239,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R Z3233 u64 64),(R Z4596 u107 107)⟩,⟨⟨(R u68 Z1013 68),(R Z6758 u40 40),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u106 Z2281 106),Z7411,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3531,(R (R (R Z5027 u79 79) u107 107) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5089 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1090,(R Z6883 u64 64),Z1090,Z1090⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7452 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3595⟩,⟨⟨(R u65 Z213 65),(R (R (R Z5347 u32 32) u90 90) u96 96),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1300,(R Z6991 u64 64),Z1300,Z1300⟩,⟨Z2645,Z7662,Z2645,Z2645⟩,Z3854⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5617 u32 32) u96 96) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1569,(R (R Z7152 u40 40) u74 74),Z1569,Z1569⟩,⟨(R u53 Z2819 53),(R Z7832 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩,(R Z4406 u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z5841 u114 114) u126 126),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1954,(R Z7271 u64 64),Z1954,Z1954⟩,Z3323,(R Z4696 u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z5199 u90 90) u107 107),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1121,Z6910,Z1121,Z1121⟩,⟨Z2416,(R Z7483 u110 110),Z2416,Z2416⟩,Z3718⟩,⟨⟨Z301,(R (R Z5436 u32 32) u96 96),Z301,Z301⟩,⟨Z1375,(R Z7021 u64 64),Z1375,Z1375⟩,⟨Z2679,Z7703,Z2679,Z2679⟩,Z3881⟩,⟨⟨(R u78 Z632 78),(R (R (R Z5634 u32 32) u96 96) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1734 u42 42),Z7188,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R u57 Z2927 57),(R (R (R Z4454 u32 32) u96 96) u120 120)⟩,⟨⟨Z940,Z6253,Z940,Z940⟩,⟨Z2067,Z7302,Z2067,Z2067⟩,Z3384,(R (R (R Z4966 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z5246 u32 32) u96 96),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1155,Z6935,Z1155,Z1155⟩,⟨Z2467,(R Z7546 u40 40),Z2467,Z2467⟩,Z3749⟩,⟨⟨(R u68 Z366 68),(R (R Z5516 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z7043 u74 74),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u53 Z2725 53),(R Z7732 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,(R (R Z4116 u79 79) u126 126)⟩,⟨⟨Z707,(R (R (R (R Z5650 u32 32) u96 96) u124 124) u126 126),Z707,Z707⟩,⟨Z1818,Z7217,Z1818,Z1818⟩,(R (R Z3075 u58 58) u64 64),(R (R Z4520 u103 103) u107 107)⟩,⟨⟨(R u4 Z984 4),Z6561,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2198,(R Z7369 u64 64),Z2198,Z2198⟩,Z3472,(R Z4995 u79 79)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5304 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1186,Z6964,Z1186,Z1186⟩,⟨(R Z2504 u110 110),(R Z7606 u40 40),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3800⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z5590 u32 32) u96 96),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R Z1497 u125 125),(R (R Z7081 u64 64) u74 74),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u53 Z2756 53),(R Z7795 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩,(R (R (R Z4264 u32 32) u90 90) u96 96)⟩,⟨⟨Z723,(R (R Z5743 u103 103) u120 120),Z723,Z723⟩,⟨(R u68 Z1864 68),Z7245,(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z3245,(R (R Z4610 u107 107) u124 124)⟩,⟨⟨Z1023,Z6791,Z1023,Z1023⟩,⟨Z2316,(R Z7428 u40 40),Z2316,Z2316⟩,Z3546,(R (R Z5034 u79 79) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5118 u32 32) u96 96) u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R Z6889 u74 74),Z1104,Z1104⟩,⟨Z2404,Z7459,Z2404,Z2404⟩,Z3632⟩,⟨⟨(R Z249 u14 14),(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1311 u58 58),Z6999,(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R Z2661 u113 113) u123 123),(R Z7672 u64 64),(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩,Z3861⟩,⟨⟨(R u4 Z564 4),(R (R (R (R Z5622 u32 32) u96 96) u107 107) u124 124),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1590,(R (R (R Z7162 u40 40) u64 64) u74 74),Z1590,Z1590⟩,⟨(R u117 Z2843 117),(R (R Z7837 u40 40) u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R (R Z4426 u32 32) u96 96) u103 103)⟩,⟨⟨Z882,(R (R (R Z5860 u114 114) u124 124) u126 126),Z882,Z882⟩,⟨Z1966,(R Z7280 u40 40),Z1966,Z1966⟩,Z3341,(R Z4732 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z5209 u32 32) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1126,Z6915,Z1126,Z1126⟩,⟨Z2420,(R Z7488 u64 64),Z2420,Z2420⟩,Z3725⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R (R Z5440 u32 32) u96 96) u124 124),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨(R (R Z1391 u89 89) u123 123),(R (R Z7026 u40 40) u64 64),(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2689,Z7715,Z2689,Z2689⟩,Z3885⟩,⟨⟨(R Z651 u79 79),(R (R (R Z5638 u32 32) u96 96) u114 114),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u106 Z1749 106),Z7193,(R u106 Z1749 106),(R u106 Z1749 106)⟩,(R u57 Z3001 57),(R (R (R Z4460 u32 32) u96 96) u124 124)⟩,⟨⟨Z958,Z6409,Z958,Z958⟩,⟨(R (R Z2079 u103 103) u120 120),Z7334,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,Z3413,(R (R (R Z4979 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5259 u103 103) u107 107),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1163,(R Z6940 u40 40),Z1163,Z1163⟩,⟨Z2486,(R (R Z7556 u40 40) u64 64),Z2486,Z2486⟩,Z3762⟩,⟨⟨(R u68 Z373 68),(R (R Z5520 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1452,(R Z7050 u74 74),Z1452,Z1452⟩,⟨(R u53 Z2732 53),(R Z7756 u40 40),(R u53 Z2732 53),(R u53 Z2732 53)⟩,(R (R Z4137 u32 32) u96 96)⟩,⟨⟨Z711,(R (R Z5696 u114 114) u126 126),Z711,Z711⟩,⟨(R u4 Z1833 4),Z7228,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u57 (R u53 Z3123 53) 57),(R Z4536 u103 103)⟩,⟨⟨(R u4 Z990 4),(R (R Z6669 u40 40) u64 64),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2215,(R Z7392 u110 110),Z2215,Z2215⟩,Z3495,(R (R (R Z5008 u79 79) u103 103) u120 120)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1209,(R Z6970 u64 64),Z1209,Z1209⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7625,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3806⟩,⟨⟨Z514,(R (R (R Z5594 u32 32) u96 96) u120 120),Z514,Z514⟩,⟨Z1505,(R (R Z7101 u40 40) u74 74),Z1505,Z1505⟩,⟨(R u53 Z2761 53),(R (R Z7804 u40 40) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,(R (R Z4306 u90 90) u126 126)⟩,⟨⟨Z767,(R Z5795 u107 107),Z767,Z767⟩,⟨(R u53 Z1885 53),Z7250,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R (R Z3258 u123 123) u125 125),(R Z4620 u107 107)⟩,⟨⟨(R u117 Z1053 117),(R Z6805 u64 64),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2321,(R Z7433 u64 64),Z2321,Z2321⟩,Z3566,(R (R Z5040 u79 79) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5048 u79 79) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u117 Z1064 117),(R Z6847 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z7440 u110 110),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3582⟩,⟨⟨(R u1 Z182 1),(R (R Z5336 u90 90) u120 120),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R (R Z1233 u96 96) u120 120),Z6980,(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2582 u58 58),(R Z7637 u40 40),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3828⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R (R (R Z5600 u32 32) u96 96) u103 103),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R Z7117 u64 64) u74 74),(R (R (R Z1548 u90 90) u96 96) u126 126),(R (R (R Z1548 u90 90) u96 96) u126 126)⟩,⟨Z2806,(R Z7818 u40 40),Z2806,Z2806⟩,(R Z4356 u120 120)⟩,⟨⟨(R Z783 u32 32),Z5822,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1942,(R Z7256 u64 64),Z1942,Z1942⟩,(R (R (R (R Z3312 u96 96) u120 120) u124 124) u126 126),(R Z4644 u126 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R Z6900 u64 64) u74 74),Z1113,Z1113⟩,⟨Z2409,(R Z7474 u40 40),Z2409,Z2409⟩,Z3642⟩,⟨⟨(R u78 Z268 78),(R (R Z5418 u32 32) u96 96),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1358,Z7007,Z1358,Z1358⟩,⟨Z2670,(R Z7681 u64 64),Z2670,Z2670⟩,Z3874⟩,⟨⟨(R u68 Z589 68),(R (R Z5627 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1602 u79 79) u96 96),Z7178,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2883 u40 40) u64 64),(R (R Z7842 u40 40) u64 64),(R (R Z2883 u40 40) u64 64),(R (R Z2883 u40 40) u64 64)⟩,(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R Z911 u90 90),Z5989,(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R Z1975 u110 110),Z7290,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3357,(R (R Z4934 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5239 u32 32) u96 96),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1131,Z6923,Z1131,Z1131⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z7511 u64 64),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,Z3732⟩,⟨⟨(R u4 Z339 4),(R (R Z5506 u124 124) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1409,Z7034,Z1409,Z1409⟩,⟨(R (R Z2716 u114 114) u124 124),Z7724,(R (R Z2716 u114 114) u124 124),(R (R Z2716 u114 114) u124 124)⟩,(R (R Z4080 u79 79) u103 103)⟩,⟨⟨(R u78 (R Z699 u74 74) 78),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1787,Z7199,Z1787,Z1787⟩,(R u57 Z3012 57),(R (R Z4468 u32 32) u96 96)⟩,⟨⟨Z969,(R Z6529 u64 64),Z969,Z969⟩,⟨(R u57 Z2099 57),(R Z7349 u110 110),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3424,(R (R (R (R Z4985 u32 32) u79 79) u96 96) u114 114)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z5283 u107 107) u126 126),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1176,(R Z6945 u64 64),Z1176,Z1176⟩,⟨Z2497,Z7576,Z2497,Z2497⟩,Z3784⟩,⟨⟨(R u1 Z389 1),(R Z5568 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1473,(R Z7070 u74 74),Z1473,Z1473⟩,⟨(R u117 Z2741 117),(R Z7767 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,(R (R Z4202 u32 32) u96 96)⟩,⟨⟨Z716,(R (R (R Z5721 u103 103) u107 107) u120 120),Z716,Z716⟩,⟨(R u68 Z1853 68),Z7236,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R Z3183 u58 58),(R Z4550 u103 103)⟩,⟨⟨(R u68 Z1008 68),(R Z6740 u74 74),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z2266 u42 42),(R Z7405 u40 40),(R Z2266 u42 42),(R Z2266 u42 42)⟩,Z3505,(R (R Z5022 u79 79) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5054 u79 79) u124 124) u126 126),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1076,(R (R Z6873 u40 40) u64 64),Z1076,Z1076⟩,⟨Z2362,(R Z7447 u40 40),Z2362,Z2362⟩,Z3591⟩,⟨⟨(R u65 Z207 65),(R (R (R Z5344 u32 32) u90 90) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u57 Z1248 57),(R Z6986 u40 40),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2634,Z7657,Z2634,Z2634⟩,Z3835⟩,⟨⟨(R u4 Z551 4),(R (R (R (R Z5605 u32 32) u96 96) u103 103) u124 124),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1566,(R (R Z7136 u64 64) u74 74),Z1566,Z1566⟩,⟨(R u53 Z2810 53),(R (R Z7822 u40 40) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z5835 u124 124) u126 126),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1948 u40 40),Z7263,(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z3317,(R (R Z4686 u114 114) u126 126)⟩⟩,⟨⟨⟨Z35,(R (R Z5161 u107 107) u120 120),Z35,Z35⟩,⟨Z1118,Z6906,Z1118,Z1118⟩,⟨Z2413,(R (R Z7478 u40 40) u64 64),Z2413,Z2413⟩,Z3683⟩,⟨⟨Z281,(R (R (R Z5432 u32 32) u96 96) u103 103),Z281,Z281⟩,⟨Z1367,(R Z7016 u40 40),Z1367,Z1367⟩,⟨Z2675,(R Z7691 u40 40),Z2675,Z2675⟩,Z3878⟩,⟨⟨Z615,(R (R Z5631 u32 32) u96 96),Z615,Z615⟩,⟨(R u65 Z1689 65),(R Z7184 u110 110),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2921 57),(R Z7852 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R (R Z4446 u32 32) u96 96) u114 114)⟩,⟨⟨Z922,(R Z6129 u74 74),Z922,Z922⟩,⟨(R Z2000 u40 40),Z7298,(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z3376,(R (R (R Z4948 u79 79) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z5243 u32 32) u96 96) u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1137,(R Z6931 u64 64),Z1137,Z1137⟩,⟨Z2455,Z7537,Z2455,Z2455⟩,Z3738⟩,⟨⟨(R u4 Z351 4),(R (R Z5513 u32 32) u96 96),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R Z7038 u74 74),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R u53 Z2722 53),(R Z7728 u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,(R (R Z4106 u79 79) u120 120)⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R (R (R Z5647 u32 32) u96 96) u120 120) u124 124),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨(R Z1815 u107 107),Z7205,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3072,(R Z4498 u120 120)⟩,⟨⟨(R u4 Z978 4),(R Z6545 u40 40),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2193,Z7365,Z2193,Z2193⟩,Z3469,(R (R (R (R Z4989 u32 32) u79 79) u96 96) u126 126)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z5290 u126 126),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1180,Z6957,Z1180,Z1180⟩,⟨(R Z2501 u110 110),(R Z7587 u64 64),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3791⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R Z5583 u120 120),(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨Z1487,(R (R Z7078 u74 74) u110 110),Z1487,Z1487⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R Z7786 u40 40) u64 64),(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩,(R Z4244 u124 124)⟩,⟨⟨Z720,(R Z5737 u103 103),Z720,Z720⟩,⟨(R u68 Z1860 68),Z7241,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R Z3234 u64 64),(R (R Z4598 u107 107) u114 114)⟩,⟨⟨(R u68 Z1015 68),Z6761,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R (R Z2293 u107 107) u124 124),(R Z7417 u40 40),(R (R Z2293 u107 107) u124 124),(R (R Z2293 u107 107) u124 124)⟩,Z3534,(R (R Z5028 u79 79) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5102 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1093,(R Z6884 u74 74),Z1093,Z1093⟩,⟨Z2401,Z7456,Z2401,Z2401⟩,Z3596⟩,⟨⟨(R u65 Z214 65),(R (R (R (R Z5348 u32 32) u90 90) u96 96) u120 120),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1302,(R Z6995 u40 40),Z1302,Z1302⟩,⟨Z2649,(R Z7666 u64 64),Z2649,Z2649⟩,Z3858⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5618 u32 32) u96 96) u107 107),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1570,(R (R (R Z7159 u40 40) u74 74) u110 110),Z1570,Z1570⟩,⟨(R u53 Z2820 53),(R (R Z7833 u40 40) u110 110),(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4408 u120 120)⟩,⟨⟨(R u65 Z849 65),(R (R Z5854 u114 114) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1957,(R Z7272 u40 40),Z1957,Z1957⟩,Z3331,(R Z4698 u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z5202 u90 90) u114 114),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1123,(R Z6911 u40 40),Z1123,Z1123⟩,⟨Z2417,(R (R Z7485 u64 64) u110 110),Z2417,Z2417⟩,Z3719⟩,⟨⟨Z302,(R (R (R Z5437 u32 32) u96 96) u114 114),Z302,Z302⟩,⟨Z1384,(R (R Z7023 u40 40) u110 110),Z1384,Z1384⟩,⟨Z2681,(R Z7706 u40 40),Z2681,Z2681⟩,Z3882⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5635 u32 32) u96 96) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1736 u42 42),Z7190,(R Z1736 u42 42),(R Z1736 u42 42)⟩,(R u57 Z2928 57),(R (R (R Z4455 u32 32) u96 96) u120 120)⟩,⟨⟨Z941,Z6309,Z941,Z941⟩,⟨Z2071,(R Z7303 u110 110),Z2071,Z2071⟩,Z3385,(R (R Z4968 u79 79) u103 103)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5250,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1157,Z6936,Z1157,Z1157⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R Z7553 u40 40) u110 110),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3756⟩,⟨⟨(R u68 Z367 68),(R (R (R Z5517 u32 32) u96 96) u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R (R Z1446 u90 90) u96 96) u124 124),(R Z7044 u74 74),(R (R (R Z1446 u90 90) u96 96) u124 124),(R (R (R Z1446 u90 90) u96 96) u124 124)⟩,⟨(R u53 Z2728 53),(R Z7740 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,(R Z4118 u79 79)⟩,⟨⟨Z708,(R (R (R Z5651 u32 32) u96 96) u124 124),Z708,Z708⟩,⟨(R u4 Z1822 4),Z7220,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4522 u103 103)⟩,⟨⟨(R u4 Z986 4),(R Z6577 u40 40),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2207,(R Z7382 u64 64),Z2207,Z2207⟩,Z3488,(R (R Z5000 u79 79) u126 126)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5305 u126 126),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1192,(R Z6965 u40 40),Z1192,Z1192⟩,⟨Z2505,(R Z7612 u40 40),Z2505,Z2505⟩,Z3801⟩,⟨⟨Z493,(R (R Z5591 u32 32) u96 96),Z493,Z493⟩,⟨(R (R Z1498 u89 89) u125 125),(R Z7083 u74 74),(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u53 Z2757 53),(R Z7796 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,(R (R Z4291 u90 90) u114 114)⟩,⟨⟨Z724,(R (R (R Z5748 u103 103) u120 120) u126 126),Z724,Z724⟩,⟨Z1871,Z7246,Z1871,Z1871⟩,Z3246,(R (R Z4612 u107 107) u124 124)⟩,⟨⟨(R u53 Z1027 53),(R Z6792 u64 64),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2318,Z7429,Z2318,Z2318⟩,Z3547,(R Z5035 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5119 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1105,(R Z6892 u74 74),Z1105,Z1105⟩,⟨Z2405,(R Z7460 u64 64),Z2405,Z2405⟩,Z3633⟩,⟨⟨(R Z250 u14 14),(R (R (R Z5386 u90 90) u107 107) u120 120),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R Z1312 u58 58),(R Z7000 u64 64),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R Z2665 u113 113) u123 123),(R (R Z7674 u40 40) u110 110),(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩,Z3862⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z5623 u32 32) u96 96) u107 107) u126 126),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1592,(R (R Z7171 u64 64) u74 74),Z1592,Z1592⟩,⟨(R u117 Z2845 117),(R (R Z7838 u40 40) u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R (R Z4428 u32 32) u96 96) u103 103)⟩,⟨⟨Z885,(R (R Z5864 u120 120) u126 126),Z885,Z885⟩,⟨Z1969,(R Z7281 u40 40),Z1969,Z1969⟩,Z3351,(R (R (R Z4908 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z5222 u32 32) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1127,(R Z6916 u64 64),Z1127,Z1127⟩,⟨Z2421,Z7501,Z2421,Z2421⟩,Z3726⟩,⟨⟨(R (R Z332 u79 79) u103 103),(R (R (R Z5441 u32 32) u96 96) u126 126),(R (R Z332 u79 79) u103 103),(R (R Z332 u79 79) u103 103)⟩,⟨(R (R Z1393 u89 89) u123 123),Z7028,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2690,Z7716,Z2690,Z2690⟩,Z3886⟩,⟨⟨(R u78 Z680 78),(R (R (R (R Z5639 u32 32) u96 96) u114 114) u120 120),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1761 u114 114),Z7195,(R Z1761 u114 114),(R Z1761 u114 114)⟩,(R u57 Z3002 57),(R (R (R Z4462 u32 32) u96 96) u126 126)⟩,⟨⟨Z961,(R Z6425 u40 40),Z961,Z961⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z7337 u40 40),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,Z3417,(R (R (R (R Z4980 u32 32) u79 79) u96 96) u103 103)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5263 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1164,Z6941,Z1164,Z1164⟩,⟨Z2487,(R Z7561 u110 110),Z2487,Z2487⟩,Z3763⟩,⟨⟨(R u68 Z377 68),(R (R Z5538 u103 103) u120 120),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1469,(R (R Z7052 u64 64) u74 74),Z1469,Z1469⟩,⟨(R u53 Z2735 53),(R (R Z7758 u40 40) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z712,(R (R Z5705 u124 124) u126 126),Z712,Z712⟩,⟨(R u4 Z1834 4),Z7229,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R (R Z3179 u58 58) u64 64),(R (R Z4538 u103 103) u120 120)⟩,⟨⟨(R u68 Z999 68),Z6716,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2242,(R Z7396 u64 64),Z2242,Z2242⟩,Z3498,(R (R (R Z5009 u79 79) u103 103) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z5327 u32 32) u90 90) u96 96),Z175,Z175⟩,⟨Z1211,Z6973,Z1211,Z1211⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7626 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3808⟩,⟨⟨Z515,(R (R (R Z5595 u32 32) u96 96) u124 124),Z515,Z515⟩,⟨Z1507,(R Z7107 u74 74),Z1507,Z1507⟩,⟨(R u53 Z2762 53),(R Z7806 u40 40),(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5801 u107 107),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u117 Z1905 117),(R Z7251 u40 40),(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R Z3259 u123 123) u125 125),(R Z4626 u114 114)⟩,⟨⟨(R u117 Z1056 117),(R Z6823 u40 40),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2336,Z7434,Z2336,Z2336⟩,Z3574,(R Z5041 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5049 u79 79) u126 126),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1065 117),(R Z6857 u40 40),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2350,Z7441,Z2350,Z2350⟩,Z3583⟩,⟨⟨(R u1 Z186 1),(R (R (R Z5340 u32 32) u90 90) u96 96),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z6981 u64 64),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2585 u58 58),Z7641,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3829⟩,⟨⟨(R (R Z545 u79 79) u107 107),(R (R (R Z5601 u32 32) u96 96) u103 103),(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨Z1553,(R (R Z7122 u40 40) u74 74),Z1553,Z1553⟩,⟨(R u53 Z2807 53),(R (R Z7819 u40 40) u110 110),(R u53 Z2807 53),(R u53 Z2807 53)⟩,(R Z4362 u126 126)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5823 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R Z1945 u40 40),(R Z7259 u40 40),(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R (R Z3314 u96 96) u120 120) u126 126),Z4672⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5124 u32 32) u96 96) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,Z6901,Z1114,Z1114⟩,⟨Z2410,(R (R Z7475 u40 40) u110 110),Z2410,Z2410⟩,Z3647⟩,⟨⟨(R u78 Z269 78),Z5424,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1363,(R Z7008 u64 64),Z1363,Z1363⟩,⟨Z2671,(R (R Z7684 u64 64) u110 110),Z2671,Z2671⟩,Z3875⟩,⟨⟨(R u68 Z590 68),(R (R (R Z5628 u32 32) u96 96) u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1603 u79 79) u96 96),Z7179,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R (R Z2884 u40 40) u64 64),(R Z7848 u64 64),(R (R Z2884 u40 40) u64 64),(R (R Z2884 u40 40) u64 64)⟩,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6041,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,⟨(R Z1976 u110 110),(R Z7291 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3359,(R (R Z4938 u79 79) u90 90)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5240 u32 32) u96 96),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1132,Z6925,Z1132,Z1132⟩,⟨(R (R (R Z2452 u79 79) u103 103) u107 107),(R Z7516 u40 40),(R (R (R Z2452 u79 79) u103 103) u107 107),(R (R (R Z2452 u79 79) u103 103) u107 107)⟩,Z3733⟩,⟨⟨(R u4 Z340 4),(R (R Z5509 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1415 u32 32),(R Z7035 u64 64),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R Z2717 u120 120) u124 124),Z7725,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,(R (R Z4088 u79 79) u107 107)⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R (R Z5644 u32 32) u96 96) u124 124),(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1789,Z7200,Z1789,Z1789⟩,(R u57 Z3013 57),(R Z4470 u103 103)⟩,⟨⟨Z970,Z6533,Z970,Z970⟩,⟨(R u122 (R u106 Z2176 106) 122),Z7350,(R u122 (R u106 Z2176 106) 122),(R u122 (R u106 Z2176 106) 122)⟩,Z3425,(R (R (R Z4986 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z5285,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1177,Z6947,Z1177,Z1177⟩,⟨Z2498,(R Z7577 u64 64),Z2498,Z2498⟩,Z3786⟩,⟨⟨(R u1 Z392 1),(R (R Z5573 u114 114) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1475,(R Z7071 u74 74),Z1475,Z1475⟩,⟨(R u117 Z2744 117),(R Z7768 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨Z717,(R (R Z5724 u103 103) u107 107),Z717,Z717⟩,⟨(R u68 Z1854 68),(R Z7237 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,Z3211,(R Z4552 u103 103)⟩,⟨⟨(R u68 Z1010 68),(R (R Z6742 u40 40) u74 74),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2268 u42 42),Z7408,(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3506,(R (R (R Z5025 u79 79) u107 107) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5060 u32 32) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1087,(R Z6877 u64 64),Z1087,Z1087⟩,⟨(R (R Z2370 u14 14) u42 42),(R Z7449 u110 110),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3593⟩,⟨⟨(R u65 Z208 65),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1290,(R Z6988 u110 110),Z1290,Z1290⟩,⟨Z2635,(R Z7659 u64 64),Z2635,Z2635⟩,Z3837⟩,⟨⟨(R u4 Z554 4),(R (R (R (R Z5606 u32 32) u96 96) u103 103) u126 126),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1567,(R Z7143 u74 74),Z1567,Z1567⟩,⟨(R u53 Z2817 53),(R Z7826 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4378 u103 103)⟩,⟨⟨(R u1 Z814 1),(R Z5837 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1950 u40 40),(R Z7264 u64 64),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z3319,(R Z4690 u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z5195 u32 32) u90 90) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1119,Z6907,Z1119,Z1119⟩,⟨Z2414,Z7481,Z2414,Z2414⟩,Z3684⟩,⟨⟨Z290,(R (R (R Z5434 u32 32) u96 96) u107 107),Z290,Z290⟩,⟨Z1372,Z7019,Z1372,Z1372⟩,⟨Z2677,(R Z7696 u64 64),Z2677,Z2677⟩,Z3879⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5632 u32 32) u96 96) u114 114),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u65 Z1698 65),Z7185,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z2922 57),(R (R Z4452 u32 32) u96 96)⟩,⟨⟨Z935,(R (R Z6145 u40 40) u74 74),Z935,Z935⟩,⟨(R Z2001 u40 40),Z7300,(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z3378,(R Z4952 u79 79)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R (R Z5244 u32 32) u96 96) u124 124),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1146,Z6932,Z1146,Z1146⟩,⟨Z2458,(R Z7540 u40 40),Z2458,Z2458⟩,Z3739⟩,⟨⟨(R u68 Z361 68),(R (R Z5514 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z7039 u74 74),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R u53 Z2723 53),(R (R Z7729 u64 64) u110 110),(R u53 Z2723 53),(R u53 Z2723 53)⟩,(R (R Z4108 u79 79) u120 120)⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R (R (R Z5648 u32 32) u96 96) u120 120) u126 126),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨(R (R Z1816 u103 103) u107 107),(R Z7209 u40 40),(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,(R (R Z3073 u58 58) u64 64),(R Z4502 u124 124)⟩,⟨⟨(R u4 Z980 4),Z6549,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2194,(R Z7366 u110 110),Z2194,Z2194⟩,Z3470,(R (R (R Z4990 u32 32) u79 79) u96 96)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z5296 u126 126),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,(R Z6958 u64 64),Z1181,Z1181⟩,⟨(R Z2502 u110 110),(R Z7596 u64 64),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3792⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z5587 u32 32) u96 96) u103 103),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z7079 u74 74),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R u53 Z2754 53),Z7789,(R u53 Z2754 53),(R u53 Z2754 53)⟩,(R Z4258 u90 90)⟩,⟨⟨Z721,(R (R Z5738 u103 103) u114 114),Z721,Z721⟩,⟨(R u68 Z1862 68),(R Z7242 u40 40),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R Z3235 u64 64),(R (R Z4606 u107 107) u120 120)⟩,⟨⟨(R u68 Z1016 68),Z6781,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2295,Z7423,Z2295,Z2295⟩,Z3540,(R Z5029 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5115 u32 32) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1098,(R Z6885 u74 74),Z1098,Z1098⟩,⟨Z2402,(R Z7457 u110 110),Z2402,Z2402⟩,Z3613⟩,⟨⟨(R u65 Z219 65),(R (R (R (R Z5349 u32 32) u90 90) u96 96) u124 124),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1305,(R Z6997 u110 110),Z1305,Z1305⟩,⟨Z2658,(R Z7667 u40 40),Z2658,Z2658⟩,Z3859⟩,⟨⟨(R u4 Z561 4),(R (R (R Z5620 u32 32) u96 96) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1572,(R (R Z7160 u40 40) u74 74),Z1572,Z1572⟩,⟨(R u53 Z2821 53),(R Z7834 u40 40),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4414 u126 126)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R (R Z5855 u114 114) u126 126),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1962,Z7275,Z1962,Z1962⟩,Z3337,(R Z4704 u126 126)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5203 u90 90),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1124,(R Z6913 u110 110),Z1124,Z1124⟩,⟨Z2418,Z7486,Z2418,Z2418⟩,Z3721⟩,⟨⟨Z303,(R (R Z5438 u32 32) u96 96),Z303,Z303⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z7024 u40 40),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨Z2683,(R Z7712 u40 40),Z2683,Z2683⟩,Z3883⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5636 u32 32) u96 96) u126 126),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1737 u42 42),Z7191,(R Z1737 u42 42),(R Z1737 u42 42)⟩,(R (R u57 Z2929 57) u58 58),(R (R (R Z4456 u32 32) u96 96) u120 120)⟩,⟨⟨Z954,Z6361,Z954,Z954⟩,⟨(R (R Z2077 u103 103) u120 120),Z7304,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,Z3386,(R (R Z4975 u79 79) u120 120)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5251,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1160,Z6937,Z1160,Z1160⟩,⟨(R (R Z2478 u40 40) u64 64),(R Z7554 u40 40),(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3758⟩,⟨⟨(R u68 Z371 68),(R (R (R Z5518 u32 32) u96 96) u124 124),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1447,(R Z7046 u74 74),Z1447,Z1447⟩,⟨(R u53 Z2729 53),(R Z7747 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,(R Z4120 u79 79)⟩,⟨⟨Z709,(R (R (R Z5652 u32 32) u96 96) u126 126),Z709,Z709⟩,⟨(R u4 Z1827 4),Z7224,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z3116 53) 57),(R (R Z4530 u103 103) u114 114)⟩,⟨⟨(R u4 Z987 4),Z6641,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2210,(R Z7385 u40 40),Z2210,Z2210⟩,Z3489,(R (R (R Z5003 u79 79) u103 103) u107 107)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z5308 u120 120) u126 126),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1198,Z6968,Z1198,Z1198⟩,⟨(R Z2506 u110 110),(R Z7620 u40 40),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3803⟩,⟨⟨Z505,(R (R (R Z5592 u32 32) u96 96) u114 114),Z505,Z505⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z7087 u74 74),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u53 Z2758 53),(R Z7797 u40 40),(R u53 Z2758 53),(R u53 Z2758 53)⟩,(R (R Z4302 u90 90) u124 124)⟩,⟨⟨Z725,(R (R (R Z5750 u103 103) u124 124) u126 126),Z725,Z725⟩,⟨(R u53 Z1874 53),(R Z7247 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,Z3247,(R (R Z4616 u107 107) u126 126)⟩,⟨⟨(R u53 Z1032 53),(R Z6800 u40 40),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2319,Z7431,Z2319,Z2319⟩,Z3548,(R (R Z5036 u79 79) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5120 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,(R (R Z6895 u40 40) u74 74),Z1107,Z1107⟩,⟨Z2406,(R Z7462 u40 40),Z2406,Z2406⟩,Z3635⟩,⟨⟨(R Z253 u14 14),(R (R Z5389 u90 90) u107 107),(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R Z1313 u58 58),(R Z7003 u40 40),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2666,(R Z7675 u40 40),Z2666,Z2666⟩,Z3866⟩,⟨⟨(R u68 Z577 68),(R (R (R Z5624 u32 32) u96 96) u107 107),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1594,(R (R Z7172 u64 64) u74 74),Z1594,Z1594⟩,⟨(R u117 Z2847 117),(R (R (R Z7839 u40 40) u64 64) u110 110),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R (R Z4434 u32 32) u96 96) u107 107)⟩,⟨⟨Z887,(R (R Z5866 u124 124) u126 126),Z887,Z887⟩,⟨(R Z1971 u110 110),(R (R Z7282 u40 40) u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z3352,(R (R Z4918 u79 79) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z5235 u32 32) u96 96),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1128,Z6917,Z1128,Z1128⟩,⟨Z2430,Z7502,Z2430,Z2430⟩,Z3727⟩,⟨⟨(R (R Z333 u79 79) u103 103),(R (R Z5442 u32 32) u96 96),(R (R Z333 u79 79) u103 103),(R (R Z333 u79 79) u103 103)⟩,⟨Z1394,(R Z7030 u64 64),Z1394,Z1394⟩,⟨(R (R (R Z2713 u114 114) u120 120) u124 124),(R Z7720 u40 40),(R (R (R Z2713 u114 114) u120 120) u124 124),(R (R (R Z2713 u114 114) u120 120) u124 124)⟩,(R Z4064 u79 79)⟩,⟨⟨(R u78 Z681 78),(R (R (R (R Z5640 u32 32) u96 96) u114 114) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1765,(R Z7196 u40 40),Z1765,Z1765⟩,(R u57 Z3003 57),(R (R (R Z4463 u32 32) u96 96) u126 126)⟩,⟨⟨Z964,Z6453,Z964,Z964⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z7339 u110 110),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3418,(R (R (R (R Z4982 u32 32) u79 79) u96 96) u107 107)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z5264 u103 103) u120 120),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1169,(R Z6942 u110 110),Z1169,Z1169⟩,⟨Z2488,(R Z7565 u64 64),Z2488,Z2488⟩,Z3776⟩,⟨⟨(R u68 Z378 68),(R (R Z5555 u107 107) u120 120),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1470,(R Z7053 u74 74),Z1470,Z1470⟩,⟨(R u53 Z2736 53),(R Z7762 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,(R (R Z4140 u32 32) u96 96)⟩,⟨⟨Z713,(R (R Z5717 u103 103) u107 107),Z713,Z713⟩,⟨(R u4 Z1838 4),(R Z7232 u40 40),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R (R Z3180 u58 58) u64 64),(R (R Z4540 u103 103) u120 120)⟩,⟨⟨(R u68 Z1002 68),Z6719,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2248,(R Z7397 u64 64),Z2248,Z2248⟩,Z3500,(R (R (R Z5010 u79 79) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z5331 u90 90) u107 107),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1229 u96 96),(R Z6976 u40 40),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7632 u64 64),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3823⟩,⟨⟨Z517,(R (R (R Z5596 u32 32) u96 96) u126 126),Z517,Z517⟩,⟨Z1509,(R Z7108 u74 74),Z1509,Z1509⟩,⟨(R u53 Z2763 53),(R (R Z7807 u40 40) u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R (R Z4320 u32 32) u96 96)⟩,⟨⟨(R Z780 u14 14),(R (R Z5802 u107 107) u114 114),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u117 Z1914 117),Z7252,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z3260 u123 123) u125 125),(R Z4634 u120 120)⟩,⟨⟨(R u117 Z1058 117),(R Z6828 u64 64),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z7435,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3575,(R (R Z5042 u79 79) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20657 ok20657)
