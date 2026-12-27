import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s36955 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195157) (lf 7010609525898806263864) (lf 90117)) (node (lf 3825606697) (lf 1106004) (lf 3825606697) (lf 3825606697)) (node (lf 918844288368394372) (lf 139646433132598) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 57731273498665) (lf 972880880249536572) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812062219) (lf 3293511) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994343) (lf 1035953267547095140) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249124496039062568972) (lf 138552827412566) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 792721504877281294) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 3424633) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 136347495596062) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6107586627) (lf 9150621006130030886998) (lf 6107586627) (lf 6107586627)) (node (lf 2007219) (lf 828750302433181718) (lf 2007219) (lf 2007219))) (node (node (lf 156134677889044) (lf 12080021509) (lf 156134677889044) (lf 156134677889044)) (node (lf 105015911211163) (lf 139649654702126) (lf 105015911211163) (lf 105015911211163)) (node (lf 14698569931) (lf 124805711134758) (lf 14698569931) (lf 14698569931)) (node (lf 16712016089) (lf 936849888300892216) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1335435) (lf 3195173) (lf 7674728343549600366652) (lf 1335435)) (node (lf 3959808043) (lf 16107044869) (lf 3959808043) (lf 3959808043)) (node (lf 8486430125394151096454) (lf 125356808634426) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579048063176) (lf 1044959922079203408) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 112709673787531) (lf 3424599) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 94561624227870) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707854109071898132676) (lf 131956697071716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175194343) (lf 990888684574605326) (lf 16175194343) (lf 16175194343))) (node (node (lf 98966248267908) (lf 3408255) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002839869819446395028) (lf 102266124582956) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12544308436063486509076) (lf 1022424876948422668) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121131061) (lf 7969840199041750106134) (lf 8121131061) (lf 8121131061))) (node (node (lf 10805772432) (lf 1080962875676033076) (lf 10805772432) (lf 10805772432)) (node (lf 8389107765) (lf 112162266251316) (lf 8389107765) (lf 8389107765)) (node (lf 14631485646) (lf 1022413883442593828) (lf 14631485646) (lf 14631485646)) (node (lf 1711436586065690684) (lf 936856485370658884) (lf 1711436586065690684) (lf 1711436586065690684)))) (node (node (node (lf 188423) (lf 3211569) (lf 188423) (lf 188423)) (node (lf 26941055082509) (lf 1035940073541779532) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 119860458373196) (lf 14027399367) (lf 14027399367)) (node (lf 109412288176133264657432618) (lf 792721504743063564) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 113811198697611) (lf 3490145) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914660876304) (lf 98959670804510) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16040730831) (lf 1144026463994544204) (lf 16040730831) (lf 16040730831)) (node (lf 13577312605488510795824) (lf 792721505279934484) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 5972893717) (lf 113258757996574) (lf 5972893717) (lf 5972893717)) (node (lf 31339772813353) (lf 7896125292435443646508) (lf 31339772813353) (lf 31339772813353)) (node (lf 14430036119) (lf 124805308383252) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 6936714446720102334490) (lf 8121147495) (lf 8121147495))) (node (node (lf 95119098552483) (lf 9060483126) (lf 95119098552483) (lf 95119098552483)) (node (lf 69823216705583) (lf 98962489638964) (lf 69823216705583) (lf 69823216705583)) (node (lf 1859747) (lf 1022431475763118118) (lf 1859747) (lf 1859747)) (node (lf 2089207) (lf 8560081973902582349860) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1384583) (lf 3277113) (lf 1384583) (lf 1384583)) (node (lf 103915728511117) (lf 126452897726548) (lf 103915728511117) (lf 103915728511117)) (node (lf 13758980291) (lf 139651802185806) (lf 13758980291) (lf 13758980291)) (node (lf 1941613) (lf 7010609501709550452748) (lf 1941613) (lf 1941613))) (node (node (lf 14026940559) (lf 3457387) (lf 14026940559) (lf 14026940559)) (node (lf 3959857203) (lf 786462) (lf 3959857203) (lf 3959857203)) (node (lf 132505178595533) (lf 1026938369496236116) (lf 132505178595533) (lf 132505178595533)) (node (lf 8892402629997261095088) (lf 7010510426915794632724) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6107160603) (lf 94563637493767) (lf 6107160603) (lf 6107160603)) (node (lf 1531963) (lf 11677384750) (lf 1531963) (lf 1531963)) (node (lf 136354006221000) (lf 1022418280549646358) (lf 136354006221000) (lf 136354006221000)) (node (lf 2039929) (lf 792724804620124198) (lf 2039929) (lf 2039929))) (node (node (lf 88859811084653856798556166) (lf 102263507550266) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13624713411) (lf 13690830902) (lf 13624713411) (lf 13624713411)) (node (lf 57731273252903) (lf 1022421581366280248) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195139) (lf 6936804525309719674918) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548875) (lf 3277079) (lf 990896383974686776) (lf 548875)) (node (lf 11879653543) (lf 14630469637) (lf 11879653543) (lf 11879653543)) (node (lf 1026932878649892996) (lf 139646433230902) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807456308923179341512744) (lf 972881979761164350) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 91277957943850287122169894) (lf 1144039658738401380) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 126458467762266) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906480301) (lf 891800696679612430) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013756563) (lf 3539321) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995749) (lf 119853210615838) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 1117019159478976608) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 936836693490270230) (lf 2023603) (lf 2023603))) (node (node (lf 17044242358287) (lf 918833288956182580) (lf 17044242358287) (lf 17044242358287)) (node (lf 9224227824150619963546) (lf 927837187193028654) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 139103053766861) (lf 124807187529788) (lf 139103053766861) (lf 139103053766861)) (node (lf 1024123) (lf 855787294031331388) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1597603) (lf 3162407) (lf 990910678028714046) (lf 1597603)) (node (lf 12550774955) (lf 16644087928) (lf 12550774955) (lf 12550774955)) (node (lf 1646665) (lf 138550948364346) (lf 1646665) (lf 1646665)) (node (lf 9150666052579047833768) (lf 127558584336488) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3293529) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 1144008871808172062) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854107422429315212) (lf 131956831289446) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 990895281644470286) (lf 17114718439) (lf 17114718439))) (node (node (lf 84023517438318590189256710) (lf 3539327) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 31339772796951) (lf 113261241024556) (lf 31339772796951) (lf 31339772796951)) (node (lf 12618104419557713788998) (lf 124805308334094) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7852564565) (lf 990906277297782806) (lf 7852564565) (lf 7852564565))) (node (node (lf 11476967587) (lf 1144013269854748677) (lf 11476967587) (lf 11476967587)) (node (lf 139100906021045) (lf 119858847760436) (lf 139100906021045) (lf 139100906021045)) (node (lf 193520556769360) (lf 1022425978070679588) (lf 193520556769360) (lf 193520556769360)) (node (lf 16980484317) (lf 120959567921222) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1237127) (lf 3391797) (lf 1237127) (lf 1237127)) (node (lf 90673421184014633310388236) (lf 113255335444487) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14564270277) (lf 136353133035596) (lf 14564270277) (lf 14564270277)) (node (lf 1941707) (lf 936836692819181580) (lf 1941707) (lf 1941707))) (node (node (lf 927837190414786694) (lf 3424613) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849705) (lf 113254932594718) (lf 132503030849705) (lf 132503030849705)) (node (lf 16040714439) (lf 9150548943038434689100) (lf 16040714439) (lf 16040714439)) (node (lf 16175194321) (lf 882793497827508244) (lf 16175194321) (lf 16175194321))) (node (node (lf 12416393367) (lf 126452897726494) (lf 12416393367) (lf 12416393367)) (node (lf 11511025036863824265240) (lf 1116987273641623596) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287348821) (lf 828743701940862996) (lf 53332287348821) (lf 53332287348821)) (node (lf 8523800663) (lf 7010609509406131847194) (lf 8523800663) (lf 8523800663))) (node (node (lf 125906229436579) (lf 131950455947318) (lf 125906229436579) (lf 125906229436579)) (node (lf 69823216672799) (lf 8412697181293080428596) (lf 69823216672799) (lf 69823216672799)) (node (lf 107598678076773038304280612) (lf 1022418282294476848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 2089151) (lf 7969822192339821985828) (lf 2089151) (lf 2089151)))) (node (node (node (lf 1384581) (lf 3440955) (lf 1384581) (lf 1384581)) (node (lf 130304812884133) (lf 138547525812308) (lf 130304812884133) (lf 130304812884133)) (node (lf 14698537163) (lf 15301640276) (lf 14698537163) (lf 14698537163)) (node (lf 7584194605) (lf 6124985643284297842702) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879587985) (lf 3441009) (lf 11879587985) (lf 11879587985)) (node (lf 12148170899) (lf 16643981342) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 125351037239380) (lf 132505178579089) (lf 132505178579089)) (node (lf 958515) (lf 7674674278363839266836) (lf 958515) (lf 958515))) (node (node (lf 120409073868939) (lf 1144008872412823596) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178124558541550665754) (lf 8855274920576303972398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 136354006106264) (lf 1022425977131155478) (lf 136354006106264) (lf 136354006106264)) (node (lf 13872496543863466164312) (lf 120957420437542) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8486285992611741450374) (lf 1080966174076698682) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161633475) (lf 14630469686) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777095) (lf 1022431476971077688) (lf 131407277777095) (lf 131407277777095)) (node (lf 3514795) (lf 7010609516003201613862) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1204357) (lf 3391773) (lf 990910677626060856) (lf 1204357)) (node (lf 12416524453) (lf 786439) (lf 12416524453) (lf 12416524453)) (node (lf 98531217785703672605851654) (lf 1135033558256894006) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 136904835916005) (lf 1022431477776384068) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476885643) (lf 3293521) (lf 11476885643) (lf 11476885643)) (node (lf 97318524510351) (lf 1135033558995271782) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323589) (lf 139652607492186) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211023) (lf 1044923084010487822) (lf 7584211023) (lf 7584211023))) (node (node (lf 5704425491) (lf 3391869) (lf 5704425491) (lf 5704425491)) (node (lf 103916265447573) (lf 1135032458745249822) (lf 103916265447573) (lf 103916265447573)) (node (lf 48933972369429) (lf 15235022971) (lf 48933972369429) (lf 48933972369429)) (node (lf 1859795) (lf 6936714444521079078934) (lf 1859795) (lf 1859795))) (node (node (lf 1288046537603203086) (lf 98964972666932) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 33539064504365) (lf 1144009971320225838) (lf 33539064504365) (lf 33539064504365)) (node (lf 138553297944780) (lf 124807724400708) (lf 138553297944780) (lf 138553297944780)) (node (lf 2072827) (lf 120958896832572) (lf 2072827) (lf 2072827)))) (node (node (node (lf 172037) (lf 3309863) (lf 8560262135479863541828) (lf 172037)) (node (lf 11745452171) (lf 17046683653) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 963872581281824826) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 990869992742436876) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 3473755) (lf 1171471) (lf 1171471)) (node (lf 1450033) (lf 11677319198) (lf 1450033) (lf 1450033)) (node (lf 12322920481182758551622) (lf 136355548954736) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 17114718383) (lf 990910674807488526) (lf 17114718383) (lf 17114718383))) (node (node (lf 963853893275631750) (lf 95666571690014) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 34638307680295) (lf 11543511084) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384967) (lf 1022420479036063758) (lf 14564384967) (lf 14564384967)) (node (lf 16712114405) (lf 846764701211131930) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013887651) (lf 1089590) (lf 12013887651) (lf 12013887651)) (node (lf 138551150198964) (lf 131953475846196) (lf 138551150198964) (lf 138551150198964)) (node (lf 193520556769360) (lf 1044959919126413348) (lf 193520556769360) (lf 193520556769360)) (node (lf 139104127525053) (lf 120960775880792) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 139269) (lf 3522869) (lf 139269) (lf 139269)) (node (lf 103915728511147) (lf 1026933973798649934) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638143177) (lf 117661569302606) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 6493992581253686394892) (lf 1958091) (lf 1958091))) (node (node (lf 3288473615) (lf 3424615) (lf 3288473615) (lf 3288473615)) (node (lf 797232803100295312) (lf 12482723870) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1712209) (lf 1144027563506171982) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 1044923084413141012) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14563877013) (lf 139646903238686) (lf 14563877013) (lf 14563877013)) (node (lf 136901614280873) (lf 1135001672419639340) (lf 136901614280873) (lf 136901614280873)) (node (lf 66526426865737) (lf 1022425976996937748) (lf 66526426865737) (lf 66526426865737)) (node (lf 7986667575) (lf 990910675612794906) (lf 7986667575) (lf 7986667575))) (node (node (lf 6641602578041397330052) (lf 139646903238710) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650796044462) (lf 9371972909123995729972) (lf 139650796044462) (lf 139650796044462)) (node (lf 128108474179749) (lf 1022425978875985968) (lf 128108474179749) (lf 128108474179749)) (node (lf 17114800369) (lf 7969840206738331500580) (lf 17114800369) (lf 17114800369)))) (node (node (node (lf 1646737) (lf 3195197) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488486564) (lf 1080981567373705302) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8043708269824413548682) (lf 16912449620) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8389501005) (lf 6124994650483552600078) (lf 8389501005) (lf 8389501005))) (node (node (lf 1204243) (lf 3391859) (lf 1204243) (lf 1204243)) (node (lf 1482805) (lf 981897974504865822) (lf 1482805) (lf 1482805)) (node (lf 1080978823360118928) (lf 1144039658134208596) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 811091) (lf 990895282047123476) (lf 811091) (lf 811091))) (node (node (lf 119859250946186) (lf 11677319173) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559987) (lf 117659421818926) (lf 105016045559987) (lf 105016045559987)) (node (lf 1558312547386998810) (lf 124805308432410) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 13872496542763149099064) (lf 855780696961564720) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1384489) (lf 13690830853) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 16107044918) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870068535266394310) (lf 120958627897400) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227913) (lf 7231952435987167510576) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1204359) (lf 3359007) (lf 7674701321951836094524) (lf 1204359)) (node (lf 15637881001) (lf 15301927012) (lf 15637881001) (lf 15637881001)) (node (lf 118211393151171) (lf 12482936890) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835899593) (lf 1022435875957178438) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 3020038157) (lf 3473749) (lf 3020038157) (lf 3020038157)) (node (lf 131404458762415) (lf 1135043454465704056) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323533) (lf 16643981408) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449927727) (lf 7674593210272011567118) (lf 7449927727) (lf 7449927727))) (node (node (lf 810731505810817156) (lf 3506557) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103915996881045) (lf 95669054717996) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544308436063486623812) (lf 1022407284762116108) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2007157) (lf 6936768487716607623190) (lf 2007157) (lf 2007157))) (node (node (lf 10805772432) (lf 1026919680013271092) (lf 10805772432) (lf 10805772432)) (node (lf 68723570860077) (lf 1026919677798301748) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114554583) (lf 15235514528) (lf 17114554583) (lf 17114554583)) (node (lf 2072701) (lf 936853186835775550) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1220741) (lf 3457325) (lf 8560262136579375169606) (lf 1220741)) (node (lf 1417261) (lf 112159112200268) (lf 1417261) (lf 1417261)) (node (lf 5973352521) (lf 9372062984415078187066) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 7010438364923710062604) (lf 909355) (lf 909355))) (node (node (lf 81605370651179753903570950) (lf 3375457) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695672337) (lf 1080959575597105182) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027448523) (lf 139654620758136) (lf 14027448523) (lf 14027448523)) (node (lf 62129722695761) (lf 720660612706942996) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1677910037) (lf 245765) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855654) (lf 136350985551916) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804250415255) (lf 1022431474152505358) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 936836693758705690) (lf 16443547829) (lf 16443547829))) (node (node (lf 88253503491431971867082756) (lf 8926167094) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148527) (lf 7600977391653600460852) (lf 34638576148527) (lf 34638576148527)) (node (lf 811075) (lf 1022421580158320678) (lf 811075) (lf 811075)) (node (lf 14093884496544902529086) (lf 6789194542823244169252) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 598057) (lf 3473719) (lf 598057) (lf 598057)) (node (lf 103915460059277) (lf 117656804573268) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107537483) (lf 126457662455886) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 7010510422517748121612) (lf 2056395) (lf 2056395))) (node (node (lf 5436219409) (lf 3309929) (lf 5436219409) (lf 5436219409)) (node (lf 1080961229026295952) (lf 13825064990) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62128917192781) (lf 9150611994532729618510) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175145169) (lf 7674584206371291693076) (lf 16175145169) (lf 16175145169))) (node (node (lf 7969822190145161576596) (lf 837764097616855084) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136351858458776) (lf 810743594062610478) (lf 136351858458776) (lf 136351858458776)) (node (lf 103971162662587912732344344) (lf 137999447932950) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 17114783975) (lf 846766900637040676) (lf 17114783975) (lf 17114783975))) (node (node (lf 8412526040113757855876) (lf 12483354682) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 139650796044462) (lf 9372062981116543303732) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003056068993060733092) (lf 124809335144496) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 17047716088) (lf 6789194543922755797030) (lf 17047716088) (lf 17047716088)))) (node (node (node (lf 7379454317793767374980) (lf 3293509) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8707709976289488437388) (lf 125353386082400) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531386436) (lf 125358687682646) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980517101) (lf 720660612304289806) (lf 16980517101) (lf 16980517101))) (node (node (lf 1812127763) (lf 3539315) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 117653516222494) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 1144050653250650196) (lf 5839167571) (lf 5839167571)) (node (lf 2023669) (lf 7010456384819777716246) (lf 2023669) (lf 2023669))) (node (node (lf 4093861909) (lf 95666437783598) (lf 4093861909) (lf 4093861909)) (node (lf 103916399648923) (lf 126455514972206) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853195) (lf 1022420479841370138) (lf 14832853195) (lf 14832853195)) (node (lf 136905775325369) (lf 120958091526192) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 7046766631) (lf 13825531982) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115943860034904068) (lf 1135020364117164086) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1908841) (lf 1022421581634715708) (lf 1908841) (lf 1908841)) (node (lf 3195149) (lf 7969849220534656024624) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286727) (lf 3277077) (lf 7674692312553558081592) (lf 286727)) (node (lf 7046832169) (lf 14362001413) (lf 7046832169) (lf 7046832169)) (node (lf 8412634141899923931268) (lf 1035945568885194806) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642343) (lf 1022435875286089788) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 26941189316623) (lf 1117018060839911524) (lf 26941189316623) (lf 26941189316623)) (node (lf 12249124497688531337228) (lf 139652339056726) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906676909) (lf 828750301896310798) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 3449251) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447603) (lf 138546787287070) (lf 103916265447603) (lf 103916265447603)) (node (lf 14698602707) (lf 9150666042126304673878) (lf 14698602707) (lf 14698602707)) (node (lf 2056439) (lf 846764700942696470) (lf 2056439) (lf 2056439))) (node (node (lf 156134677889036) (lf 12080685108) (lf 156134677889036) (lf 156134677889036)) (node (lf 102816351084699) (lf 7600977388355065577518) (lf 102816351084699) (lf 102816351084699)) (node (lf 14698569883) (lf 124806382223408) (lf 14698569883) (lf 14698569883)) (node (lf 16712016057) (lf 972878685319921720) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1597579) (lf 3227941) (lf 7969876248729490063420) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 16107217008) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8486466154191170060422) (lf 126456320278586) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579048063144) (lf 120960775381080) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552835723) (lf 3490135) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 837764092583575582) (lf 131403384938639) (lf 131403384938639)) (node (lf 8117504253868195217548) (lf 136354743648356) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734831) (lf 7305739393590442262542) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 3441023) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 8043618180232095678508) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1761367) (lf 1022435872064864268) (lf 1761367) (lf 1761367)) (node (lf 8389566565) (lf 990895282181341206) (lf 8389566565) (lf 8389566565))) (node (node (lf 10805772432) (lf 1116991672560844852) (lf 10805772432) (lf 10805772432)) (node (lf 8389107757) (lf 113261777895476) (lf 8389107757) (lf 8389107757)) (node (lf 17047437526) (lf 1022418281489170468) (lf 17047437526) (lf 17047437526)) (node (lf 14020088513050675347516) (lf 972885282389688388) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 319495) (lf 3244337) (lf 319495) (lf 319495)) (node (lf 33538393350157) (lf 1080976069815566412) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564270279) (lf 13690994764) (lf 14564270279) (lf 14564270279)) (node (lf 1958125) (lf 828750301762093068) (lf 1958125) (lf 1958125))) (node (node (lf 783705509597364358) (lf 3514795) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526761) (lf 12080021534) (lf 97318524526761) (lf 97318524526761)) (node (lf 14027448463) (lf 8412679180088710447180) (lf 14027448463) (lf 14027448463)) (node (lf 16175194345) (lf 828750302298963988) (lf 16175194345) (lf 16175194345))) (node (node (lf 5973155865) (lf 9060384798) (lf 5973155865) (lf 5973155865)) (node (lf 66524279136309) (lf 963864884029325356) (lf 66524279136309) (lf 66524279136309)) (node (lf 16577650839) (lf 1022407285298987028) (lf 16577650839) (lf 16577650839)) (node (lf 8121147479) (lf 7010510430214329516058) (lf 8121147479) (lf 8121147479))) (node (node (lf 99517145063587) (lf 125353251864630) (lf 99517145063587) (lf 99517145063587)) (node (lf 69823216705567) (lf 1026919677798547508) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876069) (lf 1022435873809694758) (lf 1876069) (lf 1876069)) (node (lf 17114783935) (lf 6936804524210208047140) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1646727) (lf 3309881) (lf 1646727) (lf 1646727)) (node (lf 130304812916909) (lf 131950321729620) (lf 130304812916909) (lf 130304812916909)) (node (lf 14698520779) (lf 14362001492) (lf 14698520779) (lf 14698520779)) (node (lf 7584194661) (lf 990899679556829196) (lf 7584194661) (lf 7584194661))) (node (node (lf 10805715085) (lf 3285391) (lf 10805715085) (lf 10805715085)) (node (lf 3959873587) (lf 15301640222) (lf 3959873587) (lf 3959873587)) (node (lf 132505178595529) (lf 1035945568885194836) (lf 132505178595529) (lf 132505178595529)) (node (lf 974965) (lf 6936804515414115024916) (lf 974965) (lf 974965))) (node (node (lf 6107389979) (lf 1026915281966759980) (lf 6107389979) (lf 6107389979)) (node (lf 34638710399003) (lf 95663954509870) (lf 34638710399003) (lf 34638710399003)) (node (lf 119311374549144) (lf 1022420479572934678) (lf 119311374549144) (lf 119311374549144)) (node (lf 66528440164409) (lf 828753601639153702) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 88859811120682653817520134) (lf 963872583764852794) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161584323) (lf 13825065014) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 882806688678707256) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3326211) (lf 7231952430489609371686) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 286739) (lf 3293463) (lf 990899682509619256) (lf 286739)) (node (lf 12416524455) (lf 14630821978) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 1035953265466703926) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487591464) (lf 124809335259198) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403045515) (lf 3490125) (lf 10403045515) (lf 10403045515)) (node (lf 91277957943850287122169870) (lf 1080990363332509798) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 131956025983066) (lf 112713566560397) (lf 112713566560397)) (node (lf 9298240007367613317292) (lf 936836692953399310) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 14161240211) (lf 3187075) (lf 14161240211) (lf 14161240211)) (node (lf 103915996995733) (lf 1080983764853276702) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 1117024657037197408) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 972865490509299734) (lf 2056419) (lf 2056419))) (node (node (lf 34636696870935) (lf 918833289090400308) (lf 34636696870935) (lf 34636696870935)) (node (lf 9224218816401005428890) (lf 8486430111093989425198) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553297944780) (lf 138001327063100) (lf 138553297944780) (lf 138553297944780)) (node (lf 1040507) (lf 882808891795603516) (lf 1040507) (lf 1040507)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 8560181070686570725444) (lf 7158066364012550996100)) (node (lf 11611234443) (lf 16912449541) (lf 11611234443) (lf 11611234443)) (node (lf 4899528773) (lf 139650460008506) (lf 4899528773) (lf 4899528773)) (node (lf 9150666052578913616040) (lf 720654015100207116) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7527046280383705464964) (lf 3359067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959783715651726) (lf 810743593928343582) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8707854109071898083468) (lf 136354877866086) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 990896381156114446) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546404981246148614) (lf 8925921287) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 11543412780) (lf 34638441930791) (lf 34638441930791)) (node (lf 12618104419557713788950) (lf 137999447867406) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7852564533) (lf 747685509408800794) (lf 7852564533) (lf 7852564533))) (node (node (lf 12013838499) (lf 102263507337270) (lf 12013838499) (lf 12013838499)) (node (lf 139100906021037) (lf 12080382004) (lf 139100906021037) (lf 139100906021037)) (node (lf 193520556769360) (lf 1022431475628900388) (lf 193520556769360) (lf 193520556769360)) (node (lf 16980484285) (lf 972891879459455056) (lf 16980484285) (lf 16980484285)))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 90673421238059478307651596) (lf 113258758045774) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15638012101) (lf 138552156323916) (lf 15638012101) (lf 15638012101)) (node (lf 1941675) (lf 972865489838211084) (lf 1941675) (lf 1941675))) (node (node (lf 927837190347636870) (lf 3457381) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849681) (lf 126450682740766) (lf 132503030849681) (lf 132503030849681)) (node (lf 13893165199) (lf 9371909871923351961676) (lf 13893165199) (lf 13893165199)) (node (lf 16175194289) (lf 936836693356052500) (lf 16175194289) (lf 16175194289))) (node (node (lf 14563877015) (lf 131950455947294) (lf 14563877015) (lf 14563877015)) (node (lf 94300641405253634983526424) (lf 8412679162496524402732) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 66526426882133) (lf 1022418280415428628) (lf 66526426882133) (lf 66526426882133)) (node (lf 8523800631) (lf 7969840201240773361690) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413531813) (lf 136348368306230) (lf 99517413531813) (lf 99517413531813)) (node (lf 69823216607263) (lf 1080962874132398132) (lf 69823216607263) (lf 69823216607263)) (node (lf 107598382910851810972958756) (lf 1022420481317765168) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 17114783935) (lf 990893084097576996) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1646725) (lf 3473723) (lf 1646725) (lf 1646725)) (node (lf 130303739076749) (lf 139646903238740) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893197963) (lf 15435874388) (lf 13893197963) (lf 13893197963)) (node (lf 8389501029) (lf 7010429358823966933006) (lf 8389501029) (lf 8389501029))) (node (node (lf 14027071633) (lf 3457393) (lf 14027071633) (lf 14027071633)) (node (lf 12550824099) (lf 16912449566) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823360118984) (lf 131948912312404) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 974947) (lf 990893083023835156) (lf 974947) (lf 974947))) (node (node (lf 102264984453258) (lf 810743599498428462) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124558541550600218) (lf 112161863598126) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 1022431474689376278) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 1044926383753330726) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1035920284480454790) (lf 1116994971095728186) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8338874188302428700867) (lf 786486) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 135805324288167) (lf 972878681226281016) (lf 135805324288167) (lf 135805324288167)) (node (lf 3383707) (lf 7969840207837843128358) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1335429) (lf 3440925) (lf 1044956072177893432) (lf 1335429)) (node (lf 15637749925) (lf 1106016) (lf 15637749925) (lf 15637749925)) (node (lf 98531217821732469624815622) (lf 1135043453861691446) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136905372803303) (lf 1022435875822960708) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624369291) (lf 3375445) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155303) (lf 1144040758250029158) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724033677) (lf 15301640288) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584210991) (lf 7305649321597894688782) (lf 7584210991) (lf 7584210991))) (node (node (lf 5704687637) (lf 3416479) (lf 5704687637) (lf 5704687637)) (node (lf 101716973625493) (lf 1135033558256893982) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734814781461) (lf 124807187226684) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 6936723451720333836310) (lf 1859763) (lf 1859763))) (node (node (lf 1288063580369010710) (lf 98965106884660) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 4094124085) (lf 837768490630168628) (lf 4094124085) (lf 4094124085)) (node (lf 138553297944780) (lf 124807858618438) (lf 138553297944780) (lf 138553297944780)) (node (lf 2089211) (lf 1044938478381236284) (lf 2089211) (lf 2089211)))) (node (node (node (lf 303109) (lf 3162411) (lf 7969930297422576746566) (lf 303109)) (node (lf 12550758563) (lf 17046741118) (lf 12550758563) (lf 12550758563)) (node (lf 5436416069) (lf 981886979791339578) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 720657313635139596) (lf 892971) (lf 892971))) (node (node (lf 43433863553039) (lf 3490139) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688749) (lf 927837185984806942) (lf 62125695688749) (lf 62125695688749)) (node (lf 100949364581849158054887438) (lf 138554572243056) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040714415) (lf 1044956069359321102) (lf 16040714415) (lf 16040714415))) (node (node (lf 117657945956486) (lf 98965106622494) (lf 117657945956486) (lf 117657945956486)) (node (lf 34638307680279) (lf 125355869110316) (lf 34638307680279) (lf 34638307680279)) (node (lf 16577667287) (lf 1022421578547707918) (lf 16577667287) (lf 16577667287)) (node (lf 16712114357) (lf 855771900465889306) (lf 16712114357) (lf 16712114357))) (node (node (lf 8338730055520019054755) (lf 112159112134710) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 138551150198956) (lf 136351522422836) (lf 138551150198956) (lf 138551150198956)) (node (lf 1859683) (lf 1022413883576811558) (lf 1859683) (lf 1859683)) (node (lf 9335178535360133824700) (lf 1044953871544025176) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 204817) (lf 3359031) (lf 204817) (lf 204817)) (node (lf 97318390292621) (lf 1135020364855738446) (lf 97318390292621) (lf 97318390292621)) (node (lf 8560262142083443769540) (lf 119860592590926) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1958059) (lf 6789140486433576091660) (lf 1958059) (lf 1958059))) (node (node (lf 5435957263) (lf 3457383) (lf 5435957263) (lf 5435957263)) (node (lf 1080961229026328744) (lf 1080966172666970142) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 53331750412365) (lf 8412679181188222074958) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175177937) (lf 6493992585651732906004) (lf 16175177937) (lf 16175177937))) (node (node (lf 12416458905) (lf 139647037456414) (lf 12416458905) (lf 12416458905)) (node (lf 136901614280857) (lf 8855464070661142249516) (lf 136901614280857) (lf 136901614280857)) (node (lf 66526426865689) (lf 1022431474555158548) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114800375) (lf 747687708834709540) (lf 17114800375) (lf 17114800375))) (node (node (lf 8412490009117514285188) (lf 139647037456438) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17047216314) (lf 9150620987438333214772) (lf 17047216314) (lf 17047216314)) (node (lf 9003074085041039229124) (lf 1022431476434206768) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 16980582641) (lf 7674728330355460833316) (lf 16980582641) (lf 16980582641)))) (node (node (node (lf 1384601) (lf 3350935) (lf 1384601) (lf 1384601)) (node (lf 8707655931444491223180) (lf 1135024762902249558) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1679437) (lf 17046683732) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 6936651389728249266190) (lf 8389500973) (lf 8389500973))) (node (node (lf 1543675923) (lf 3424627) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 1035941170838618142) (lf 33538930286629) (lf 33538930286629)) (node (lf 1080978823360086160) (lf 1117019159478976596) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 811059) (lf 990899680093700116) (lf 811059) (lf 811059))) (node (node (lf 981886983751221386) (lf 11678031918) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559979) (lf 119858445107246) (lf 105016045559979) (lf 105016045559979)) (node (lf 12765696388194831515674) (lf 137999447965722) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712130793) (lf 891809493980594224) (lf 16712130793) (lf 16712130793))) (node (node (lf 2751782949) (lf 13691297868) (lf 2751782949) (lf 2751782949)) (node (lf 55531042086981) (lf 16643981366) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870068535266394278) (lf 124809335210040) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260681) (lf 8560118009296671146032) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1335431) (lf 3408159) (lf 7969849227131725791292) (lf 1335431)) (node (lf 1400875) (lf 15435874309) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 117660227125306) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835899561) (lf 1044959921408114758) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5167521805) (lf 3490133) (lf 5167521805) (lf 5167521805)) (node (lf 131403519221903) (lf 1144050653720461432) (lf 131403519221903) (lf 131403519221903)) (node (lf 121509793800333) (lf 16912449632) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735119) (lf 990883187016384526) (lf 8523735119) (lf 8523735119))) (node (node (lf 83572884127876) (lf 3539325) (lf 83572884127876) (lf 83572884127876)) (node (lf 6936804533563976614036) (lf 98967589650476) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544182333624451366932) (lf 1022408384273760268) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8389599349) (lf 6936804516513626652694) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805772432) (lf 1035926879268028468) (lf 10805772432) (lf 10805772432)) (node (lf 8389107771) (lf 1116991671687888948) (lf 8389107771) (lf 8389107771)) (node (lf 17114554575) (lf 16846127264) (lf 17114554575) (lf 17114554575)) (node (lf 1711436586065756268) (lf 972881983854805054) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 1351813) (lf 3522861) (lf 8560262142076933308496) (lf 1351813)) (node (lf 26941055131685) (lf 112159246417996) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047094345) (lf 113263388508236) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 990874390789013516) (lf 811083) (lf 811083))) (node (node (lf 81605370723245044590043142) (lf 3408225) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11215841098488869093392) (lf 1116988373152940062) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 114912858300559) (lf 139654889193596) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129454063665) (lf 6789095454835348815892) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3825410071) (lf 1089566) (lf 3825410071) (lf 3825410071)) (node (lf 93696104730989123407855638) (lf 138550008840236) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14430134471) (lf 1022435872199081998) (lf 14430134471) (lf 14430134471)) (node (lf 1135043461982748852) (lf 972865490777735194) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 88255274378863047984037892) (lf 9060384822) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148511) (lf 918833286473154612) (lf 34638576148511) (lf 34638576148511)) (node (lf 1876195) (lf 1022424878693253158) (lf 1876195) (lf 1876195)) (node (lf 1720444884832141374) (lf 6936768495413189017636) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 79791760605869320014184452) (lf 3178809) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 103915728511141) (lf 9060483156) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107553867) (lf 131955220676686) (lf 6107553867) (lf 6107553867)) (node (lf 2056363) (lf 7010555458514021908492) (lf 2056363) (lf 2056363))) (node (node (lf 9731956877) (lf 3342697) (lf 9731956877) (lf 9731956877)) (node (lf 1080961228892078224) (lf 688158) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192721) (lf 9150621001731984375886) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175145137) (lf 7969732111551181389844) (lf 16175145137) (lf 16175145137))) (node (node (lf 1269787) (lf 11543085061) (lf 1269787) (lf 1269787)) (node (lf 1116994424494424216) (lf 98967723868206) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103972048137830297584074776) (lf 1022407285433204758) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 17114783959) (lf 855774099891798052) (lf 17114783959) (lf 17114783959))) (node (node (lf 1368103) (lf 918836587491065914) (lf 1368103) (lf 1368103)) (node (lf 4765294659) (lf 12482723894) (lf 4765294659) (lf 4765294659)) (node (lf 9003074083391570215076) (lf 1044959919931719728) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 17047716080) (lf 6936768496512700645414) (lf 17047716080) (lf 17047716080)))) (node (node (node (lf 1138699) (lf 3342661) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 126452897726560) (lf 1433647) (lf 1433647)) (node (lf 12248998395249496195084) (lf 126458199326806) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177933) (lf 7010456380421731205134) (lf 16175177933) (lf 16175177933))) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337380) (lf 6443139102) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 6107603027) (lf 1144052852273938516) (lf 6107603027) (lf 6107603027)) (node (lf 2056437) (lf 990876590483390486) (lf 2056437) (lf 2056437))) (node (node (lf 4093861901) (lf 95666572099630) (lf 4093861901) (lf 4093861901)) (node (lf 103916399583387) (lf 131953073193006) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853147) (lf 1130507970409906202) (lf 14832853147) (lf 14832853147)) (node (lf 16712114409) (lf 1044931881311469616) (lf 16712114409) (lf 16712114409))) (node (node (lf 3288670245) (lf 688133) (lf 3288670245) (lf 3288670245)) (node (lf 112713432342723) (lf 6443139126) (lf 112713432342723) (lf 112713432342723)) (node (lf 62129454243941) (lf 1022424880169648188) (lf 62129454243941) (lf 62129454243941)) (node (lf 3244301) (lf 990896383437815856) (lf 3244301) (lf 3244301)))))) (node (node (node (node (node (lf 155659) (lf 3162391) (lf 7969840217733447778360) (lf 155659)) (node (lf 7046897705) (lf 14362386518) (lf 7046897705) (lf 7046897705)) (node (lf 1026930679425286276) (lf 1117010363385823286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66528037642341) (lf 1044959920737026108) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403029131) (lf 3375437) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994319) (lf 1135032459349426276) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912724082885) (lf 14630518874) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 846764700405825550) (lf 16980484301) (lf 16980484301))) (node (node (lf 12013723795) (lf 3473785) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740197) (lf 139646433132574) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134467) (lf 9150666044325327929434) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 855771900197453846) (lf 2023651) (lf 2023651))) (node (node (lf 1279055281267048460) (lf 12080021511) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 9224227824150620029098) (lf 918829987938271278) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14698504347) (lf 124806919094328) (lf 14698504347) (lf 14698504347)) (node (lf 16711884985) (lf 120958628397112) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1335443) (lf 3309861) (lf 990899682778054716) (lf 1335443)) (node (lf 11745468587) (lf 16107233392) (lf 11745468587) (lf 11745468587)) (node (lf 8486466157489772093574) (lf 131953878499386) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855486620552901755048) (lf 124809335472216) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552868493) (lf 3178841) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 11543085086) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707800064226900869260) (lf 138553766936676) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194319) (lf 7010609502809062080526) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (node (lf 9002857885867424645268) (lf 837764095133827116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48934106587159) (lf 124809334849548) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566549) (lf 990896381692985366) (lf 8389566549) (lf 8389566549))) (node (node (lf 2617548835) (lf 1135006071070359604) (lf 2617548835) (lf 2617548835)) (node (lf 11658900734477227950124) (lf 12080283700) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 17047437518) (lf 1022420480512458788) (lf 17047437518) (lf 17047437518)) (node (lf 16980549853) (lf 120959433703492) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 581639) (lf 3309873) (lf 581639) (lf 581639)) (node (lf 33538124849165) (lf 1117004866700378188) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638012103) (lf 125358016593996) (lf 15638012103) (lf 15638012103)) (node (lf 1941731) (lf 846764700271607820) (lf 1941731) (lf 1941731))) (node (node (lf 927820697673220230) (lf 3375461) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 1080962874132037662) (lf 97318524526737) (lf 97318524526737)) (node (lf 13893198023) (lf 8486466156383682871372) (lf 13893198023) (lf 13893198023)) (node (lf 132507192074449) (lf 846764700808478740) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268893333) (lf 9060483102) (lf 10268893333) (lf 10268893333)) (node (lf 66524279136297) (lf 94564443127852) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076770979996205891734) (lf 1022408384810631188) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147447) (lf 7010555466210603302938) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517413499043) (lf 126452763508790) (lf 99517413499043) (lf 99517413499043)) (node (lf 34638307647519) (lf 1116991671688134708) (lf 34638307647519) (lf 34638307647519)) (node (lf 57731139018789) (lf 124809335062566) (lf 57731139018789) (lf 57731139018789)) (node (lf 2089199) (lf 7231952429390097743908) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1187973) (lf 3359035) (lf 1187973) (lf 1187973)) (node (lf 130304007577741) (lf 136348368306260) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980235) (lf 14630469716) (lf 13758980235) (lf 13758980235)) (node (lf 8389533805) (lf 990906276626694156) (lf 8389533805) (lf 8389533805))) (node (node (lf 11879456909) (lf 3375473) (lf 11879456909) (lf 11879456909)) (node (lf 12550840499) (lf 15435874334) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595473) (lf 1080981565829988436) (lf 132505178595473) (lf 132505178595473)) (node (lf 958563) (lf 7010591491709087449108) (lf 958563) (lf 958563))) (node (node (lf 50031738740763) (lf 1080958477495304236) (lf 50031738740763) (lf 50031738740763)) (node (lf 33539064422427) (lf 1116988373153005614) (lf 33539064422427) (lf 33539064422427)) (node (lf 136354006220952) (lf 1022421579084578838) (lf 136354006220952) (lf 136354006220952)) (node (lf 66528306077753) (lf 855775199403425830) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005338427555) (lf 981886982274367546) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 688182) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 1022424879901212728) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3416479) (lf 990893084231794726) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3326231) (lf 990900782021263416) (lf 77978150488493595035746308)) (node (lf 15637749927) (lf 786437) (lf 15637749927) (lf 15637749927)) (node (lf 56630687948871) (lf 1144039658134208566) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751488355205353373736) (lf 1044959920871243838) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 11476787339) (lf 3457359) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510375) (lf 1080990363466727526) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 136354072559706) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211047) (lf 972865489972428814) (lf 7584211047) (lf 7584211047))) (node (node (lf 7748434236364146507923) (lf 3219847) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1135026961187029022) (lf 99517816152213) (lf 99517816152213)) (node (lf 981902380672499858) (lf 9372063007504822370404) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056403) (lf 120957017702422) (lf 2056403) (lf 2056403))) (node (node (lf 34636696870927) (lf 927840488210939956) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227823600260169882) (lf 1144009971320127534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14832845004) (lf 124807321747518) (lf 14832845004) (lf 14832845004)) (node (lf 1007707) (lf 936852087324147772) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1089541) (lf 3227943) (lf 7969930296323065118788) (lf 1089541)) (node (lf 11745452195) (lf 16912523388) (lf 11745452195) (lf 11745452195)) (node (lf 5436416071) (lf 102261024522298) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 6124958620587021942796) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715618958) (lf 95661135872030) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695823) (lf 138553901154406) (lf 1695823) (lf 1695823)) (node (lf 16040911023) (lf 990900779202691086) (lf 16040911023) (lf 16040911023))) (node (node (lf 83573018345606) (lf 1105925) (lf 83573018345606) (lf 83573018345606)) (node (lf 34638441930775) (lf 117659287601196) (lf 34638441930775) (lf 34638441930775)) (node (lf 103367511405016791359471638) (lf 1022408384407977998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7852433461) (lf 792721505682587674) (lf 7852433461) (lf 7852433461))) (node (node (lf 11476983971) (lf 102263641554998) (lf 11476983971) (lf 11476983971)) (node (lf 139100905971885) (lf 125356405981236) (lf 139100905971885) (lf 139100905971885)) (node (lf 23623114840) (lf 1022435873675477028) (lf 23623114840) (lf 23623114840)) (node (lf 16980353213) (lf 120960239009872) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 90673421238057828838834188) (lf 963883579015348302) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14564335817) (lf 139651667968076) (lf 14564335817) (lf 14564335817)) (node (lf 1958115) (lf 120957017620492) (lf 1958115) (lf 1958115))) (node (node (lf 1187857) (lf 3506533) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 136347495350302) (lf 132503030833321) (lf 132503030833321)) (node (lf 16040714383) (lf 9150621000632472748108) (lf 16040714383) (lf 16040714383)) (node (lf 132507191877809) (lf 972865490375082004) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10805780629) (lf 136348502523934) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289750265880) (lf 8855401020266358947884) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 66526963769431) (lf 1022420479438716948) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 990895282449776666) (lf 7986798679) (lf 7986798679))) (node (node (lf 125906229469349) (lf 138547391594550) (lf 125906229469349) (lf 125906229469349)) (node (lf 140200551866543) (lf 8486529193584326639668) (lf 140200551866543) (lf 140200551866543)) (node (lf 107598678076771388835266596) (lf 1022421580829409328) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 17114833145) (lf 7010609514903689986084) (lf 17114833145) (lf 17114833145)))) (node (node (node (lf 1253521) (lf 3506491) (lf 1253521) (lf 1253521)) (node (lf 130304812884109) (lf 139647037456468) (lf 130304812884109) (lf 130304812884109)) (node (lf 14698504387) (lf 16107044948) (lf 14698504387) (lf 14698504387)) (node (lf 7315693645) (lf 7305577264003856629774) (lf 7315693645) (lf 7315693645))) (node (node (lf 14027202705) (lf 3482023) (lf 14027202705) (lf 14027202705)) (node (lf 12550824083) (lf 17046683678) (lf 12550824083) (lf 12550824083)) (node (lf 941365585509941392) (lf 139646433230932) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 974931) (lf 7010609506107596963860) (lf 974931) (lf 974931))) (node (node (lf 119857170497674) (lf 95666437537838) (lf 119857170497674) (lf 119857170497674)) (node (lf 94905178115550791936065562) (lf 113261375242286) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1558312547387064394) (lf 1022435872735952918) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 13872496543863466033208) (lf 828759099197292592) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1035923583082487942) (lf 1135009369605242938) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1613893) (lf 15301640246) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 1022435875017654328) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178761) (lf 990896382766727206) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597573) (lf 3490077) (lf 7231979464182001549372) (lf 1597573)) (node (lf 12416589993) (lf 15301640197) (lf 12416589993) (lf 12416589993)) (node (lf 118211393167559) (lf 112162668904506) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803301) (lf 124809335308356) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7453250302387237781643) (lf 3391829) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318524477583) (lf 1135039056419192944) (lf 97318524477583) (lf 97318524477583)) (node (lf 130306960662733) (lf 15435874400) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735143) (lf 6936723447322287325198) (lf 8523735143) (lf 8523735143))) (node (node (lf 83418980840614172431630340) (lf 3441021) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 134702591025317) (lf 1144046255204073502) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327403610181) (lf 1022398488668962828) (lf 64327403610181) (lf 64327403610181)) (node (lf 1728691) (lf 7305658333195195957270) (lf 1728691) (lf 1728691))) (node (node (lf 1288063580369010702) (lf 963869285229969460) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 68723570860085) (lf 12080037940) (lf 68723570860085) (lf 68723570860085)) (node (lf 16913244364) (lf 124808529707088) (lf 16913244364) (lf 16913244364)) (node (lf 2056411) (lf 882809991307231294) (lf 2056411) (lf 2056411)))) (node (node (node (lf 565253) (lf 3375405) (lf 8560226107782356140102) (lf 565253)) (node (lf 12550758539) (lf 17046757502) (lf 12550758539) (lf 12550758539)) (node (lf 5973286981) (lf 1135009369001033786) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 6051198665889813790732) (lf 909411) (lf 909411))) (node (node (lf 43433863667727) (lf 3539291) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688745) (lf 95663149137950) (lf 62125695688745) (lf 62125695688745)) (node (lf 12322920481182758551566) (lf 139654083887216) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1974385) (lf 720658413683654676) (lf 1974385) (lf 1974385))) (node (node (lf 117657878806662) (lf 9060139038) (lf 117657878806662) (lf 117657878806662)) (node (lf 30239992635415) (lf 126455380754476) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384919) (lf 1022425976594284558) (lf 14564384919) (lf 14564384919)) (node (lf 16980549861) (lf 882793498230161434) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 113258623778870) (lf 1351717) (lf 1351717)) (node (lf 138551150149804) (lf 138550545711156) (lf 138551150149804) (lf 138551150149804)) (node (lf 827491) (lf 1022418281623388198) (lf 827491) (lf 827491)) (node (lf 2089087) (lf 127558114082920) (lf 2089087) (lf 2089087)))) (node (node (node (lf 335889) (lf 3408183) (lf 335889) (lf 335889)) (node (lf 103915460059301) (lf 1144027564110495822) (lf 103915460059301) (lf 103915460059301)) (node (lf 1663051) (lf 13825212494) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 7231862344203410636812) (lf 1859787) (lf 1859787))) (node (node (lf 3288473613) (lf 3211625) (lf 3288473613) (lf 3288473613)) (node (lf 8855234388183685070992) (lf 1144016568389681182) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 62127843434573) (lf 8486466157483194499150) (lf 62127843434573) (lf 62127843434573)) (node (lf 16175177905) (lf 6936714443421567451156) (lf 16175177905) (lf 16175177905))) (node (node (lf 14563942553) (lf 810742499986800684) (lf 14563942553) (lf 14563942553)) (node (lf 101716906541208) (lf 8855473077860397006892) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769417) (lf 1044959918052671508) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130791) (lf 792723705108496420) (lf 16712130791) (lf 16712130791))) (node (node (lf 8412526037914533249156) (lf 12482723845) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 139650796044462) (lf 9371981916323250487348) (lf 139650796044462) (lf 139650796044462)) (node (lf 9003074085041039229092) (lf 972874283179769904) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 139654890193136) (lf 990906278237306916) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1646745) (lf 3547567) (lf 1646745) (lf 1646745)) (node (lf 8707709976289488486540) (lf 119855827910746) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 42336231399437) (lf 119861129461846) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 7305586271203111387150) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 3473779) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 1080977167783411742) (lf 33538930286613) (lf 33538930286613)) (node (lf 1080978823225868432) (lf 1144040757645852756) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 679987) (lf 990906277163565076) (lf 679987) (lf 679987))) (node (node (lf 981886983751221386) (lf 11678048302) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105016045559963) (lf 11677728814) (lf 105016045559963) (lf 105016045559963)) (node (lf 12765696388194831515674) (lf 1022413882771505178) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 16712130777) (lf 936845490254381104) (lf 16712130777) (lf 16712130777))) (node (node (lf 3288670247) (lf 13825064965) (lf 3288670247) (lf 3288670247)) (node (lf 97926090784102505085681668) (lf 16912449590) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076843046387410583718) (lf 120958628094008) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293449) (lf 7010609521500759752752) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597575) (lf 3490079) (lf 990896384243122236) (lf 1597575)) (node (lf 3154485291) (lf 15436128358) (lf 3154485291) (lf 3154485291)) (node (lf 127008023109831) (lf 119859250413626) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905372803273) (lf 1022435876628267088) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5167751181) (lf 3359063) (lf 5167751181) (lf 5167751181)) (node (lf 96218744414351) (lf 1144050653854679160) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 17046683744) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 6936768483318561112078) (lf 8523735087) (lf 8523735087))) (node (node (lf 810731505810817156) (lf 3359103) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 11543167020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308436063486623764) (lf 1022413881831981068) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8121131109) (lf 990893083158052886) (lf 8121131109) (lf 8121131109))) (node (node (lf 1319064) (lf 1035926879402246196) (lf 1319064) (lf 1319064)) (node (lf 4094074925) (lf 102266661453876) (lf 4094074925) (lf 4094074925)) (node (lf 17114521807) (lf 127558583844968) (lf 17114521807) (lf 17114521807)) (node (lf 14020088513050675347516) (lf 120959031050302) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 1613957) (lf 3457327) (lf 1613957) (lf 1613957)) (node (lf 26941055131661) (lf 963882479503720524) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047159881) (lf 13690896460) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 720660612170072076) (lf 811051) (lf 811051))) (node (node (lf 96216999387275) (lf 3440993) (lf 96216999387275) (lf 96216999387275)) (node (lf 91882494582086001678942224) (lf 1135002771930857502) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14027448519) (lf 963882476215369804) (lf 14027448519) (lf 14027448519)) (node (lf 13577312605488510992464) (lf 7674539170375017906196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893719) (lf 1105950) (lf 5972893719) (lf 5972893719)) (node (lf 93696104730988573316399126) (lf 139649520484396) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 14430134423) (lf 124809334865934) (lf 14430134423) (lf 14430134423)) (node (lf 2023543) (lf 120957017735194) (lf 2023543) (lf 2023543))) (node (node (lf 88255274414891845003001860) (lf 117656670355510) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 927840485727911988) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892579) (lf 1022425978204897318) (lf 1892579) (lf 1892579)) (node (lf 1720444884832075838) (lf 7010555471708161441828) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 1187975) (lf 3211577) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 125353251864660) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107521091) (lf 136353267253326) (lf 6107521091) (lf 6107521091)) (node (lf 1663147) (lf 7010591487311040937996) (lf 1663147) (lf 1663147))) (node (node (lf 10805715087) (lf 3359083) (lf 10805715087) (lf 10805715087)) (node (lf 1466419) (lf 14362001438) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 9298194954321929224270) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 990882087907393556) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2080595979) (lf 11543814188) (lf 2080595979) (lf 2080595979)) (node (lf 136351858360472) (lf 9150395804158429397038) (lf 136351858360472) (lf 136351858360472)) (node (lf 136903762043081) (lf 1022408384944848918) (lf 136903762043081) (lf 136903762043081)) (node (lf 16577781975) (lf 120957286219812) (lf 16577781975) (lf 16577781975))) (node (node (lf 56628540203047) (lf 927843786745823290) (lf 56628540203047) (lf 56628540203047)) (node (lf 5033730115) (lf 102261024309302) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 1022420481854636088) (lf 1892455) (lf 1892455)) (node (lf 17047683312) (lf 990888686185218086) (lf 17047683312) (lf 17047683312)))) (node (node (node (lf 1006739467) (lf 3162439) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 138547525812320) (lf 26941189349415) (lf 26941189349415)) (node (lf 100344827885064449117683724) (lf 131955757547606) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177901) (lf 990876589946519566) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403094675) (lf 3375481) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 125351037141022) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933443) (lf 8486529212276024311894) (lf 5704933443) (lf 5704933443)) (node (lf 2007267) (lf 747685509140365334) (lf 2007267) (lf 2007267))) (node (node (lf 4093812749) (lf 1144009971924451374) (lf 4093812749) (lf 4093812749)) (node (lf 105015911276715) (lf 136351119769646) (lf 105015911276715) (lf 105015911276715)) (node (lf 121510733439131) (lf 1044959918455324698) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114393) (lf 846777895753318456) (lf 16712114393) (lf 16712114393))) (node (node (lf 3825541157) (lf 1089620) (lf 3825541157) (lf 3825541157)) (node (lf 125907840311491) (lf 125351037141046) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 1022425979681292348) (lf 66527500755045) (lf 66527500755045)) (node (lf 3162383) (lf 990910677089189936) (lf 3162383) (lf 3162383)))))) (node (node (node (node (node (lf 286731) (lf 3227927) (lf 990895284463042616) (lf 286731)) (node (lf 11342766245) (lf 14362001415) (lf 11342766245) (lf 11342766245)) (node (lf 1026932878448541828) (lf 1135024762163740726) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 66527500738633) (lf 936853182742134846) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 11476770955) (lf 3440973) (lf 11476770955) (lf 11476770955)) (node (lf 34637770711055) (lf 1144039658604183652) (lf 34637770711055) (lf 34637770711055)) (node (lf 121510062301387) (lf 125358956118106) (lf 121510062301387) (lf 121510062301387)) (node (lf 16980484269) (lf 855771899660582926) (lf 16980484269) (lf 16980484269))) (node (node (lf 14161207443) (lf 3506553) (lf 14161207443) (lf 14161207443)) (node (lf 101716973740181) (lf 1117010363385823262) (lf 101716973740181) (lf 101716973740181)) (node (lf 14430134419) (lf 9372063002007264231514) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 891800697216483350) (lf 2023635) (lf 2023635))) (node (node (lf 156134677839884) (lf 12080701492) (lf 156134677839884) (lf 156134677839884)) (node (lf 9224227824150620029082) (lf 9150503890549486485550) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224362949183415074970) (lf 103364831240252) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9187586568371679461560) (lf 1044936279357980728) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1597587) (lf 3326245) (lf 990910677894496316) (lf 1597587)) (node (lf 11611234467) (lf 16643981317) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 136351925076026) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 1044959922616074328) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774698310208405636) (lf 3277145) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 1116987273641295902) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8707854109071898132620) (lf 139653278580836) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194287) (lf 7969840194643703595022) (lf 16175194287) (lf 16175194287))) (node (node (lf 84022336846697872777953286) (lf 3506559) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638441930803) (lf 112161729380396) (lf 34638441930803) (lf 34638441930803)) (node (lf 48934106488855) (lf 1044959917515800588) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566517) (lf 990900779739562006) (lf 8389566517) (lf 8389566517))) (node (node (lf 11208532131) (lf 1135006071204577332) (lf 11208532131) (lf 11208532131)) (node (lf 103916399665325) (lf 117659824472116) (lf 103916399665325) (lf 103916399665325)) (node (lf 17047404750) (lf 1022424878559035428) (lf 17047404750) (lf 17047404750)) (node (lf 16980549821) (lf 936857584882286662) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 1171591) (lf 3375413) (lf 1171591) (lf 1171591)) (node (lf 90673421238059478307651620) (lf 1135019265209892940) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027399365) (lf 131955086458956) (lf 14027399365) (lf 14027399365)) (node (lf 2056429) (lf 855771899526365196) (lf 2056429) (lf 2056429))) (node (node (lf 7600842263877932630150) (lf 3391845) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 442398) (lf 132503030849709) (lf 132503030849709)) (node (lf 13893197967) (lf 8855401037858544992332) (lf 13893197967) (lf 13893197967)) (node (lf 132507192074417) (lf 855771900063236116) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10805780631) (lf 125353386082334) (lf 10805780631) (lf 10805780631)) (node (lf 66524279119897) (lf 1080958476085788716) (lf 66524279119897) (lf 66524279119897)) (node (lf 1777753) (lf 1022413882368851988) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 7010591495007622332442) (lf 8523800679) (lf 8523800679))) (node (node (lf 125905692565667) (lf 131950321729590) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216672815) (lf 9150548929844295155764) (lf 69823216672815) (lf 69823216672815)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 17114718399) (lf 7674674287159932289060) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 1253509) (lf 3391803) (lf 1253509) (lf 1253509)) (node (lf 103915460010125) (lf 138547391594580) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198019) (lf 786516) (lf 13893198019) (lf 13893198019)) (node (lf 7584194637) (lf 720657313769357326) (lf 7584194637) (lf 7584194637))) (node (node (lf 14026940557) (lf 3408241) (lf 14026940557) (lf 14026940557)) (node (lf 12148170915) (lf 16107044894) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579145) (lf 1117010363385823316) (lf 132505178579145) (lf 132505178579145)) (node (lf 958547) (lf 7231952420594004721684) (lf 958547) (lf 958547))) (node (node (lf 120409073868947) (lf 1080958476085460999) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550665770) (lf 102266258800686) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1117012018962432152) (lf 1022424877619511318) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66527500640313) (lf 936839992696242214) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 783718705347707014) (lf 1026922978548154426) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14161600707) (lf 14362001462) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563297027211302) (lf 1022425979412856888) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3449251) (lf 8560118003799113007142) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1138821) (lf 3375389) (lf 990906279579484216) (lf 1138821)) (node (lf 11879653541) (lf 1089632) (lf 11879653541) (lf 11879653541)) (node (lf 98530627489893313900199942) (lf 1117019159478976566) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404901) (lf 1022425980218163268) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 13624270987) (lf 3244369) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155307) (lf 1135033558861054054) (lf 105015240155307) (lf 105015240155307)) (node (lf 121510062301381) (lf 138553095848026) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523751535) (lf 120957017636878) (lf 8523751535) (lf 8523751535))) (node (node (lf 1220629) (lf 3375485) (lf 1220629) (lf 1220629)) (node (lf 103916265447589) (lf 138546787385374) (lf 103916265447589) (lf 103916265447589)) (node (lf 48933972369477) (lf 9298240003512342544486) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056371) (lf 1044923084547358742) (lf 2056371) (lf 2056371))) (node (node (lf 34636696838159) (lf 927840488345157684) (lf 34636696838159) (lf 34636696838159)) (node (lf 1548349) (lf 1080959575597514798) (lf 1548349) (lf 1548349)) (node (lf 16913244378) (lf 138001461280830) (lf 16913244378) (lf 16913244378)) (node (lf 1007675) (lf 972880884343177276) (lf 1007675) (lf 1007675)))) (node (node (node (lf 106501) (lf 3260711) (lf 8560226106682844512324) (lf 106501)) (node (lf 12550791339) (lf 16912539772) (lf 12550791339) (lf 12550791339)) (node (lf 5973286983) (lf 1116994970223018042) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 7010402336126691033100) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 3440987) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959233624260750) (lf 837765192095219742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523106831) (lf 139653412798566) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 990906276760911886) (lf 17114718415) (lf 17114718415))) (node (node (lf 963853893275631750) (lf 94567060045854) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 119858310889516) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384979) (lf 1022413881966198798) (lf 14564384979) (lf 14564384979)) (node (lf 16980582645) (lf 828750302701617178) (lf 16980582645) (lf 16980582645))) (node (node (lf 12013854883) (lf 442373) (lf 12013854883) (lf 12013854883)) (node (lf 103916332548268) (lf 126455917625396) (lf 103916332548268) (lf 103916332548268)) (node (lf 23623114832) (lf 124809335046180) (lf 23623114832) (lf 23623114832)) (node (lf 139104664395965) (lf 1044949473497514064) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 139271) (lf 3506485) (lf 139271) (lf 139271)) (node (lf 97318390292645) (lf 113258758144078) (lf 97318390292645) (lf 97318390292645)) (node (lf 15638077641) (lf 13825114190) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 1044923083876270092) (lf 2056431) (lf 2056431))) (node (node (lf 1140973581) (lf 3359079) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 139646432886814) (lf 132503030833297) (lf 132503030833297)) (node (lf 8781587041621250719886) (lf 1117005965339295822) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177961) (lf 120957017686036) (lf 16175177961) (lf 16175177961))) (node (node (lf 12416393365) (lf 138547525812254) (lf 12416393365) (lf 12416393365)) (node (lf 11511308765289616048152) (lf 9150548925446248644652) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1022424877485293588) (lf 66526963769429) (lf 66526963769429)) (node (lf 7986798647) (lf 990896381961420826) (lf 7986798647) (lf 7986798647))) (node (node (lf 125906229502117) (lf 138547525812278) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819316910) (lf 9150611980239078457396) (lf 12819316910) (lf 12819316910)) (node (lf 134705812644005) (lf 1022424879364341808) (lf 134705812644005) (lf 134705812644005)) (node (lf 17114833137) (lf 7674692301558441803812) (lf 17114833137) (lf 17114833137)))) (node (node (node (lf 1384593) (lf 3522875) (lf 1384593) (lf 1384593)) (node (lf 6936768500368374268044) (lf 117656804655190) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698504331) (lf 16643981396) (lf 14698504331) (lf 14698504331)) (node (lf 7315693613) (lf 720658413281001486) (lf 7315693613) (lf 7315693613))) (node (node (lf 7674638256168252850316) (lf 3359091) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 837768498751226002) (lf 113255335444510) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 8855378520966094717072) (lf 1117018059967332436) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 974899) (lf 7674692292762348781588) (lf 974899) (lf 974899))) (node (node (lf 119859250946194) (lf 837765197128482862) (lf 119859250946194) (lf 119859250946194)) (node (lf 94905178124557991190806554) (lf 11677630510) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1558312547387064346) (lf 1044959918186889238) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 113643491687329514818043960) (lf 846773497706807344) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1035923583015338118) (lf 1144016568994218042) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 55531042021443) (lf 15435874358) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143297191) (lf 972878682836893752) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211529) (lf 990906278371524646) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1138823) (lf 3522845) (lf 7305766440476973973564) (lf 1138823)) (node (lf 15637815465) (lf 15301910628) (lf 15637815465) (lf 15637815465)) (node (lf 127008023060679) (lf 113262180548666) (lf 127008023060679) (lf 127008023060679)) (node (lf 132506789388489) (lf 1044959921273897028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1155085) (lf 3424597) (lf 1155085) (lf 1155085)) (node (lf 105015240155279) (lf 1144046255808168048) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301325) (lf 16107044960) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449927759) (lf 7305658328797149446158) (lf 7449927759) (lf 7449927759))) (node (node (lf 99516071190675) (lf 3473789) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025301) (lf 1144050653250650142) (lf 134702591025301) (lf 134702591025301)) (node (lf 48933972254741) (lf 124805308317708) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056518695862450) (lf 990883187553255446) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1288063580368977934) (lf 981883683739484212) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 4094124077) (lf 98961684086836) (lf 4094124077) (lf 4094124077)) (node (lf 14698602703) (lf 124809066578008) (lf 14698602703) (lf 14698602703)) (node (lf 2056379) (lf 891817190561988670) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1155205) (lf 3440941) (lf 990910678565584966) (lf 1155205)) (node (lf 6862972516324592599178) (lf 927853682484691020) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7047028805) (lf 9372026955618059157562) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 720658413146783756) (lf 909387) (lf 909387))) (node (node (lf 81604190059559036492267526) (lf 3318163) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688721) (lf 1026916379263352862) (lf 62125695688721) (lf 62125695688721)) (node (lf 12322920480632667160590) (lf 138555109113976) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856716849) (lf 7010438369321756573716) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1253401) (lf 102263641554974) (lf 1253401) (lf 1253401)) (node (lf 34638307581975) (lf 131952938975276) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441649815) (lf 936826794463068174) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980549813) (lf 891800697484918810) (lf 16980549813) (lf 16980549813))) (node (node (lf 55528894341157) (lf 113258757996598) (lf 55528894341157) (lf 55528894341157)) (node (lf 1564735) (lf 139650057355316) (lf 1564735) (lf 1564735)) (node (lf 843875) (lf 1022420480646676518) (lf 843875) (lf 843875)) (node (lf 1720444884832141422) (lf 6789149506826970382372) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 598033) (lf 3424567) (lf 598033) (lf 598033)) (node (lf 95119232770189) (lf 117653516222471) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 125358150811726) (lf 5302231115) (lf 5302231115)) (node (lf 1859755) (lf 6494001588452941152268) (lf 1859755) (lf 1859755))) (node (node (lf 5435957261) (lf 3228009) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 13690830878) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62128917192783) (lf 9150548944137946316878) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057660081) (lf 7231862348601457147924) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139161) (lf 94566925910060) (lf 14564139161) (lf 14564139161)) (node (lf 136351858458792) (lf 9372062976718496792620) (lf 136351858458792) (lf 136351858458792)) (node (lf 66526963769369) (lf 124805308399638) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130775) (lf 828752502127525924) (lf 16712130775) (lf 16712130775))) (node (node (lf 8412526040113556504708) (lf 12483338298) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17047216302) (lf 9150666023434607001652) (lf 17047216302) (lf 17047216302)) (node (lf 8707908163813707907236) (lf 1022435874480783408) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 139654890193136) (lf 1044956070835716132) (lf 139654890193136) (lf 139654890193136)))) (node (node (node (lf 1646761) (lf 3195205) (lf 1646761) (lf 1646761)) (node (lf 8707709974640019669132) (lf 1117012563281772634) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535388872717) (lf 14362083414) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175177957) (lf 990874390923231246) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 3506547) (lf 3422724115) (lf 3422724115)) (node (lf 31339638464533) (lf 1135020364117164062) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728595) (lf 1117024657037197396) (lf 1728595) (lf 1728595)) (node (lf 111830139851395718072385586) (lf 720660612841160726) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1812111373) (lf 918829990421299246) (lf 1812111373) (lf 1812111373)) (node (lf 103916399648939) (lf 125356003328046) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832853203) (lf 828747000475746330) (lf 14832853203) (lf 14832853203)) (node (lf 16712130745) (lf 972874287273410608) (lf 16712130745) (lf 16712130745))) (node (node (lf 3825541159) (lf 13825515598) (lf 3825541159) (lf 3825541159)) (node (lf 97926681079912863791333380) (lf 17046683702) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 1044959920468590648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326217) (lf 7969840213335401267248) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1204363) (lf 3178789) (lf 8560145037491505184828) (lf 1204363)) (node (lf 3959791659) (lf 15436144742) (lf 3959791659) (lf 3959791659)) (node (lf 7896134315035445444742) (lf 12483035194) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136905372803241) (lf 124809335406672) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017446539126980612) (lf 3408215) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 783720896249823262) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 126459138850916) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449731119) (lf 7674638246268285353998) (lf 7449731119) (lf 7449731119))) (node (node (lf 98966046916740) (lf 3383707) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857885867424759956) (lf 94564442882092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308434414017740820) (lf 1022420478901846028) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131093) (lf 7010609507207108591638) (lf 8121131093) (lf 8121131093))) (node (node (lf 1319056) (lf 1080962875541815348) (lf 1319056) (lf 1319056)) (node (lf 68723570810925) (lf 837768493180338228) (lf 68723570810925) (lf 68723570810925)) (node (lf 139652608213198) (lf 1022408385884373028) (lf 139652608213198) (lf 139652608213198)) (node (lf 1711436586065756220) (lf 1044939577892864062) (lf 1711436586065756220) (lf 1711436586065756220)))) (node (node (node (lf 122887) (lf 3178801) (lf 122887) (lf 122887)) (node (lf 33538393350181) (lf 112159246516300) (lf 33538393350181) (lf 33538393350181)) (node (lf 13490512069) (lf 117661435084876) (lf 13490512069) (lf 13490512069)) (node (lf 614443) (lf 738678309214519308) (lf 614443) (lf 614443))) (node (node (lf 113811198713999) (lf 3473761) (lf 113811198713999) (lf 113811198713999)) (node (lf 11216124826914795094032) (lf 1144009971319816222) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 114912858267791) (lf 1117004865827668044) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 738678309751390228) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3825410069) (lf 112159246352414) (lf 3825410069) (lf 3825410069)) (node (lf 1515577) (lf 918828887621337132) (lf 1515577) (lf 1515577)) (node (lf 16577650887) (lf 1022399588717477908) (lf 16577650887) (lf 16577650887)) (node (lf 8523817079) (lf 1044923084815794202) (lf 8523817079) (lf 8523817079))) (node (node (lf 88255274414894044227608580) (lf 119855693643830) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 34638576082975) (lf 963869282075836468) (lf 34638576082975) (lf 34638576082975)) (node (lf 1859779) (lf 936839988602601510) (lf 1859779) (lf 1859779)) (node (lf 14093884496544902529086) (lf 7231916400593078714404) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1253511) (lf 3227961) (lf 1253511) (lf 1253511)) (node (lf 130304007577765) (lf 126450682986503) (lf 130304007577765) (lf 130304007577765)) (node (lf 13893214411) (lf 138552290541646) (lf 13893214411) (lf 13893214411)) (node (lf 9224444023323630321834) (lf 7231952416195958210572) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 11879456911) (lf 3391851) (lf 11879456911) (lf 11879456911)) (node (lf 3691421747) (lf 14630469662) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 9298239990318203011150) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16174948529) (lf 6789149498030877360148) (lf 16174948529) (lf 16174948529))) (node (node (lf 3959676955) (lf 11543830572) (lf 3959676955) (lf 3959676955)) (node (lf 1116994424494424216) (lf 837765192095285294) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 136903762043033) (lf 1022413882503069718) (lf 136903762043033) (lf 136903762043033)) (node (lf 1144050661371723990) (lf 1044925284241702948) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 88858040197222780681601030) (lf 927843786880041018) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13356277955) (lf 1135009369000722486) (lf 13356277955) (lf 13356277955)) (node (lf 65427989127207) (lf 855785090914435128) (lf 65427989127207) (lf 65427989127207)) (node (lf 16913465584) (lf 8560081975002093977638) (lf 16913465584) (lf 16913465584)))) (node (node (node (lf 1812045835) (lf 3211591) (lf 1812045835) (lf 1812045835)) (node (lf 26941189349391) (lf 139647037456480) (lf 26941189349391) (lf 26941189349391)) (node (lf 12249124497688531386380) (lf 136353804124246) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980484325) (lf 747685508603494414) (lf 16980484325) (lf 16980484325))) (node (node (lf 12013707411) (lf 3408249) (lf 12013707411) (lf 12013707411)) (node (lf 93091568007182266614972436) (lf 131948912214046) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 2007251) (lf 792721505414152214) (lf 2007251) (lf 2007251))) (node (node (lf 156132396138508) (lf 98964972421172) (lf 156132396138508) (lf 156132396138508)) (node (lf 105015911276699) (lf 138550143057966) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733373595) (lf 124805576917028) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712114361) (lf 855785095008075832) (lf 16712114361) (lf 16712114361))) (node (node (lf 7046766629) (lf 688135) (lf 7046766629) (lf 7046766629)) (node (lf 125907840344261) (lf 126450682986550) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 1022431477239513148) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244303) (lf 1044956071641022512) (lf 3244303) (lf 3244303)))))))
set_option maxRecDepth 524288 in
private def p36955 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ee83d88aa867b1d4419e48a1920622828c9c0ed00f1464643a886e90b32164469c8ed11a543e63c783bd21f1463e3c782e307760d9a48ec41d0be1219648e88650f731e2c3dc86ef06cd463645d85aca317420c487518985620a9a8c3c4ff0ad946163c781650ae1460e03b82daa303447432f517f922622ea891c797079a1ac432f858508de11b4891838c8bcf16dc2f3517d848a396a8bdc7470d2a1eda8bcc0df0189448e1759122a2bf19543888586867b049419e47eb8fd6457a8bbc675013a41e28bac4e1099d45ce22f84a0a2e3112c03c51318f2e067c1c5903f05d60bb4898516f8cf21f723f9c7f300b5067e3cb865d046608d40cf485f91f6217a8b6c2130c51218e45b8862a2d713fc29548e18d1e1eda320c8e10c8145a633e916788d2453a3f2c7e51221459626a86c0a21f1e3422c8671221d458e117865ea2c3247c455515f8f1a15c42b78637223d1ef63c587bca2bb1e5c11a81690715456e03880750335456634d87bca2af1a9486148c18e961eea3f5c789123a24843f587e5121e22b48ab47e98fd22302873c05b21ce0d3a8abc5710ade18c4373879aa2ab040c09a51418d1e1d2c3db45658a9214aa2b0c67322821eda16bc56100ea1592169c2d700de0b4a8a9c67d0769454634e878b0e960f1c3dc514f8d4a197a8a6c46b08ce00aa8a5c78b0f3643f48a4c78b0e8e1a543dc5147842e189a8a2c5bd0d5610743ae85f6a287117c8885141a1fa1e8289fc20d040e175289ec5bd0b8207a246ec7eb11ba1902459c7e9116544ee3c591370f3644e648787eb11562474833513788b61a6c3c586e30dce1edc278856ca26b244c456513188de44c2899c09302ce44c6236802aa25f1194230802aa25b1edc278c4f1115944ae013816ca2531c5c893c09307d2042c015512587561a1c138512385da00aa890c5fb0bc923464688922a23f1bb43db511d8b7e1704015511b8e921eda88cc917111323b444451178cd2135422b809d08fd445635f91139222244c47351118d12430a887c9210fca22b448e87eb121e1e6c373856ca21b1a3c885c78b0f714426340865ea20f16ec39a867f0ba944160d781eea20708bc15551018b761a0c86150ff96ba0f1c5cd50fda1de2472468c90311a10d661ac86408bcf10342f350fb81ca0b6287cc2e306cd43de319863f0d8209fc25a50f584420b8c1b747b78f161eda879c8ab123e2212878c8ab21df247c487483d91da20f2097c0cb0192007c036812ea1db079c35681eaa1d7012c0f386ad212543a61a6805b21cf21843f9c8e30fe543961ef8420864b00ec10381a703a90c6e18d87010649438e07481a2814f00dc13080a6a1c3040407f8716a1bf0b941c250dd8d4e02bc053867b011208c432f50db80721ccc09050d98a5e14cc38b50d7a1ae3db41028f7aa1af08041018f869f67042c2c1850c9f5f3ebc7d9843b1f553ebe21e84391f5d3e9e21784391f4d435601c814f00f117be2de85ef0cbd434e0d381d2a1a301341f2845f083d433e0258225044e07a2866cf9708623e7a865c209040e09c2864c4c507ca107a863c1ad046d431610181ff1eda09747ab50c38f2e08a432f50c18d5642fe22f865e9ea707e40ff8f52823303f408c50bd879e1ac41e950bb84020d2285cc16b02da0e0485bc5850cbd42d607e814f023142ce3ca9099015242c61128689212f118c32f400183f6001c000823f0372425c15d50af80e201bc02e81eb0052108a856c53f0a761c5a855c6d909e942a6026844500f1429e13082daa14b1e5c1e950a384ce4262850c35d06aa1ccc191509fa13202a43448270a13b038c0cc509b889e1e0c36c8628a13300dc0535097908220864868820a123012c8485093840e424a84ac1530341424e02581a703d521f6149887ca12307ac009807890fb012c10481ec90cf242c43e481b90ce244c40d47a38f12219443687eb0fd2243c459856f0ae21b9c31887a2a11f0efc05a81948fcf06dc1ce87e6a11b1e2c3a583c90f7d422e2278078a11342243d1890f0fd6219447783670c7a1bda844c62f0c661bdc1b3907f91e6240c434505181f6047a41bc78b078641fc83147e787e61ca404e85b50b9a23243f38837110e414431f8480a10f01b42b1508589f215242945083923e2192840c78b05c61d2c1b7907fa0ae1ee283ed05f0b5141ee48f88b889e31f9449044eb89d601c4278507989a641de22b847ea0eb134c2d750738f16219c43687e50fd2248445987b70c6e15c2828c67520a141362da872b0cde4132838c2e5064541be2a485a8a0db16ec2e9506b900e23ec3ff50698f2a118c2c350678f161a6c22d87b70dda15b2832c7910d0a118c3d986ff0b0d418e3c583c302be0e5c10f836aa0c305941b7505fa08222e282ec1250325416e3938673073e1e7282cc78b0f761ef4371862d0f39414e3c5815f20a61fac487879f0dc61ba43dd836920af248482ac91310cd414e3c58865123a0da437787baa0a30274126504f85c20d9a826c1b70b99412e26985a8a093112c31448df8f1622ac45687eb0fca243c490879b0c5a1eda1acc91311bd0d5e1ac807306ad411e171836ca08b1e3427d856ca0870f7c21f87310809410648f891ca07f161c38a838a833f161c284850b005506760ce806d033d40f622b840d0961188e036807305b5188631080770c45) (ReplayFast.packedGroup 6 0x12409748eb877243d2460c78b1181238e2978fb291af0394853436b8f1e0daa2e3c5b50b8d178e2db85e2837700cc0dd41bd806606f20dcc03303710fde01a83f687eb00d41fa409f805e027a095c041025504a60208128824f010409341158062045205bc03f016d02e601f80b8817700fc05d41e1808607820f1c04303c5077e02181de87f300d41fc41bf806606fa467c78f208d1046022841088270114209440f808a103a3ddc78b0f7517962db85e49023244c408489592262252463c913118d1fd648f87f49187247c467489d923e2272429c91f10a5206648f8818905f238c417487591f6235a416c8fb1059201e47d880690a321d4428483b90ea20ea40bc875102d228e46188a29137230c44d488b9186222a40ec8c31039205646188148c8323b432048db91da23aa464c9031201212e481884a912f240c44b487b92062322439c87310f5236643988da910721cc44148b7916e2362422c8b7108920c645b8830904b22dc41247e1921a1f8243bc90d10ed21c648688708447242c1114829921620a237bc8f90ded20ce47b86f68fef23d437b47f591de1bda111c8330445016e3fb805a8fdf1fd402d47ed8fde016a3f1c7ed00b500363f1800c8fc31f84006486f90de21d4494910aa2431a342db9120915b0f0c0b283690dea1e2c1b5863f0dde18e48858921122622b42b951598f1645621b3c78f06cd0dbe3c7836e86d31e3c1b4436d8f1e0db23cdc7890f351e863c487a08ae31e342b8456d8f1a15b22b7c78d0add15ce3c685728b9316d42e445cb8b6a172a2e6c5b50b991f9e33a87e6a427011c90951bf809246fa8bcc04722f147462de91d0a33f01348cf51a3844a468a882c04b220943ae10390eaa1db012c87640a781ca029a89fc5bb227d439602690e4a24b08a4892515580924552914c69b2235437e3cb90dea193013486450d3840e434a85ac0392169046601c8118a137086484d41e78096079a0f4c04b03d107ae02581ea83df012c0f74423809a108a213c04d084d10860268420883f013420f4425809a10920f6c04b03d9074e01d81d2871b1e5c1c645878f2a161a832c58920c902b601b80ac815300dc05441b38b8206ca1f5c5bf07d5047e01c811e823700e408d40c7808e031a065c047019517de2de85f6a0a300e48284131809204c209ac049026904ce02481328193011c06440c3808e030a062c047018902ae01b80aa815f00dc057411d80720472096c0490259048601c81208bab16ec2ea45d98b7617622fac5bd0be917ce2de85f28be316f42f841d1807607420ecc03b03b1075601d81d483af00ec0eb4403807a100a200c03d0801101e01e8406880b00f42024409807a10221c2c79707090e1e3cb838687131e5c1c4438b8f2e0e2a82dc78920b5175e2dd85d68bb716ec2ed47b38f221eca25dc0470975174e33b85d2a3b719f48ed515f8f2a457a89ec04b2279410e01e90428f7f0f2c3df522781860234912c08f0cbd488e2bd816ea44332cc5bf82b316750f9e21185bf07ce1c5a71bce371d6a05dc77b521b8e2e043490d521f8cae08d41198717243b1414283802aa437195c32a809522394866013801f08e1485e25c84eca42b1a542f244bb81c212ec909c08f01894846023804b0551483e33781b7048d24763ab86a50b7a184c48e47bf8d321d1c3df520d8b82195c0ea8272a41705540d152099f2e3a1c2578f98a40f39e471581771ccd481679e8f0d03123a3a901c017003205b2900d17b23ff41044625091a1220a9a8fec5b70d321d3c8ff517f8cd61c8c11083c123f924468bf8910a3ff07742f251fd8d3a21963c48864a3f71c8c335879d8f121e728f5c5bd23d547e61148272a3ef0274726483991da20e28fac45b208947ce0bb8d70a3e300e401d8d4d1b4a0bdc6ee51ef807200ec3999070a3db3cb476081771c811e7e3c4879ea09f088482751eb8c261d548e851e984a2197a877c4ff0add21963ce90ef10c9479e8f3901e911b23b444651e78b8a40528f2ce4502ee3cc28f1c4a913e547861778716a3bf1e3c11083b906cd477617d88cb919623b442651db806e00ec163822504e5476641e886aa0ff41fc37b51d7836e36928eac1f31b8d474e148829707193ede01d803d1f6e3f9c2e28fe2a3a31a842f948ab9156247c45c85a8a1e743cc23c45d38b761cc430a85d2a39f23b446551cd8f261e5c14b83d4a3972b448e4c3c917b5471e1de8ac68fe323ec3f8805aa35b46b402d51af80b646bc0dc4d739192240c48a4d59852607a2695cd731a5615040c48d58900b242c40251b582a646d2478c91311e21bda526c4af0a4e29328e2d1c516420e5458d51c587320e7c5ce51c380b61fc447d8843057d20064868800a38303cc09451bf829604b28dec85f1085215e4818856a3771cac479c90311e61bda424c91310911ff648587fca3730f4c15351b791a621aa3fcc90d0ff146d60748078a3671e542c751b1912614728d7c8210fdd46b63f888fb111d46ae23b8c44a3531e5c1d9482391f6208a543ca87151201e28d3c15700f105c63ca879702df05c400f816ea34b32943398b32a3470b1c8d0c6a70555466682287250c621e6a2bac36b233215d28cfc50307ce107a8ced15f0b0e197c28585090456089c015519b85da0bac897519990de21d445a51978f1e0ef446051958b5e)) (q (ReplayFast.packedGroup 6 0x15969ad85652772162464b8cb526e6248c49388a10fd216bc9e0939917e14f062cb93bf988e134c62d53bd85ca4eee1c592d7070d4ee62b287daa76f0e8c33987a0a76b054409053b384520e229d8c4f926d14ebe176838aa75b152408993ab89f214729d4c0e3015d4e9e355865ea74b02140b653a3811605b29d0c69d22154e7e0c48e86a73b044c17e538185be4ca22b2cc9717e24e0409287510aca31b29c0d35b0b3231f22b2c549270215929add35b19154e6e1d1924d8e4a49329cccc9718da4c5c63e53978a9216b29cac66d26994e4e2628544a72301b416c538f845e0e329c6c45909014e2e089851ea7131cfc3dd538782161434011816c99cb4e1c672854f1a054e1e2a6854919ed4e1690f8384a707040c09853818b5a227445c537f8dda18dc2b6537d8f7a1eec31686e30f354de61d48bb0a6b74de4459892726b64dee9b98cb4a6f34d4463653778e962fc29b3c8b5116646444939366a6eb01b408d5373a6d62fc29b8c6ab0eba10742f8536f88a218aa9b6c1b70e5617229b5c3c911814da616f88f2a6cf0f0c3de87bb0c721bbc1b7536587964d9247dc39511f54d9634e87bca6c71dec2f853618e4a1e7a9afc7c91e654d760b0856ea6b74d743e68c9719624d6c636535d8ad6163a9adc4fb0a9e48fa9acc22504e94d5e11282aaa6ab089432f5353836e0bea9a8c161269f13ec2b7534d87e617329a5c1cf06454d26172921f21bd12de22d869f096d4d1e1bc8716867b077419e5345a29a197a42fc84310be0d3a929c73924a54d0e3cd90fd0f754d0644a89208f470e6c0b187a2a67f487c1c5533d8eba1c5a99dc73920d94ab639892aca67318ec2b65337912a227a99ac08300554cce339879aa5171c9c94553318d364232997c1250a57152c295532d85ca0e2a995c1cf0ba9216642c8338a65316dc3a788f2a64f0b941c34c37877630da992c235071146160b2836f0c7e4612991c3a10e4e1e7a8c7c21f0732463a990c13522aa04141c3531f8fea243a98ec077263701cc2b45319914614aa98bc1250ea2159627c8564a62b1c6c91c5313824a45aa988c65d04e94c3e092875122d54c3617183688f471e8c1b4530b829604ca5b4c3c507762da2984c0e309494c1e22f85a0a60b082c0f6530380de4c06039819aa5ff17e42ea518182d2059c1c09180a2531f1c3e1912921854bf68788570a5f71fa448351bda37a0b0297cc06d09e94bde0af8368a5eb0b9418f426984d2197a400c14702591fb640087eca5e7073c978c6830bb54bbe392923921e24372976c6310f354bae1d487b2a5d3087c1b552e78d66197a972c4f90a314b8e3a485490f764b8682f85aca5bf0e8c2b04d598786356296ec22907094b6e1728716a5b324442d652d7845e0f5a8d6d1ad09bd4b5645989270f754b4e49092d18fca1e6a967c66b0e461e6a966c08d01954b2e11490dea593021c84c52c7838a09c2958c4fb25614ab63aa92aca58b2464961c81503054b0639287490a924ade95b85aca57f0f8c20048df91be15b431886370f3643f43db52b18e4a418446f856d12424ac295ed0570f754aee10d836ea57315342d652b7917622e43f29041256b1e6c31687b6a56741042b692b18c6e1eda957c5f9081617c2956c6110be94a86459856e8beb17c42fa86430d5a44fc95081e6a55743f43ce52a98d5a17c2953c1ab03a14a9608983a10a3e1e74951c89b12314a860d385d4a53f0f7c20f529da472134c916d22d12314a6e3ce918b06d14a6633685490e5213e41f9851908f2226644488989147228c41952978d521d6422184510be14a5635487590bee17c4106862a817b08c405e82aaa5270dc41e95291825a1512947c20d03cd4a3689a856ca5170e843ce52898e4a48e2943c3f510e6016a942d09f099d230e46188fca50717e43b452818fca227a1ffc68107fe41b293fc8b31065491633f9244a4ab0fcc92a527d8116030a93dc7e511fd49e6108835ca4ef0524096527582ae15a2939c71d0bfa1daa938c549231b41848c6526f8c4649b610a8354a4d70aac156822d03d549a645088aea4cf18c43ce5265908a1fba931c14f023949861178384a4bf17f43b7525d85de00840b5525b8116032a92cd0e10239495e2fe91998cda466292ad20d21b9494e0e7831ca4a344d486e524fa1e21e72926c6730f3948fe0b0923ea0c344d43f29060a49719fc83652498256491e40287e2a48b1cd48365243811645e2920c08b018948fe2b7923da0f616b291dc89b119948e6338879a921b134c48652378ce248ac91ad0f10f3548ce07080c8a463153c2d4522f81d6066a916c7e90b5148ae27f922788b215b2874c20121d1485e10b8624a42b116c2b6520d8a32474e44b88aea383040c09651b58e3e153c3b4519d8fde2114160519987e6171a8c3c54d0ed1448e10b8628a1ef037c06450f587be108a877c54b0ed1437622c9044a18b1e548ce50b3845e448a2bac78f0ae9429e34f90f68ac31e242b050898f12422284fc047244d42062dd920ca0c31e248cc504f806e4372823c037216540fe01b909ea07b08148624fb38f2e40fa6acc39b20a5247e3c7906092270ef4840490d8d2e40f23dfc78b0f7d242e2439216920716dc90a49018f2e474a47dc78f209d23e602091c091ef012c6ac48f5842a46d2477c78b21dd23b63c69186825f) (q (ReplayFast.packedGroup 6 0x15345a14b4f969215245a754058d124d52a01c07700de13caa00c103237d4ffe074930105b144563329114a7f701dc16c53f78c92197413853ef8d0e1cdc3d950cd8912126432f449183fa00cc020813b0fe5106e46987f680b301647cd841b0852124486685310ac54fb60848716a53f06ac0ea45cf8b9e0752852c20703cd3a1e29185628bd303f408d44bf8f5a3e22248c0591f36106c21487810ad1016621c842f1f323e5c02c80e11d0e4fb425e93ee890b17442024059a7fe3c1421a8f95085e3e5c1ef804d08723e6421e8f9f083610a46c68d8f214a08341098219042e3d947ad8f7f1ee2069419793f708e6124c24284911c8e090402c8e87097e10842f4929f0cbd016602b8059050601f4a0081dea7ef0f7c9fd8402a7df10f47cf84351f2a10bc7cb83df0852100c2e88f5b0b8610e47cc805908424fbc2ee85ed01ce03b47b28e471ee2069414193f6a7ff10a421c8f99085e3e5c21a8f9507be4ffa9fbc24103c24fdc0dd5401813e1fe441553ff897a150420f53fd810a02a29fdc4bd27dd4fd6048816ca7df108430784ee8837106c7cd84351f2a10bc7cb83df0852100420d8f9b27db10d47ca843927e94a7e04680c488370164214814b02ae05447828f7f1d8e4fb494f93ef1f3210b4219843b1f2e3e547cf90f5083617b42ee8f65065e10142e185d11eb60bdc0d281bd03c64fde414881ea7df4a7c9f793ed27ed4fe619781a503c54fde3c082d6a7df12f486653eb8d06197c12b85d4a53f4fb4214929f1f324fbc7ca843708563e7c7cb842500da4fac27953f380da13b29f7d3ed253e3e64036842909da4fb49fa929f885210b42198f97253e3e529f6c06d08524fbc9f684ed1f3210b42198f971f2a0f7c20053efa7de3e549f993f59f32123c7ce53f3885a14c47cb53ef8abe01b40398429086e10ac2198f9f1f2e3e649f793f18db213ca9f7c41d09c218a29f6c42927de4fb48558f98a7db10a4216843327da3e5a9f7c4291f3e433421b93ed883210047ca53eb8c260b5a9f4c08301b603123dcc78f0dd6190443589250f711bae37586f327bf442c9e4d05706cd4ee604380e701514e9e10781d4a22b44543cd51cda29a4e9a8d9c21103a545c60749094a14b00f48b8487591921daa3afc62d22151bbe3fa88fc89bf1bbc1b3405189c21a9433d84df0dc21f2402890a508be197c14783d689bf117c33d84e10d4a1e0c10c84df099e11143af84e108be1a9426f84cf0db617b443a4ed781a23dd269dc14f06220d7a696c08101712d2e0698e80912300c401a80331dad21d63e483d70d4a1f24154822f07a5137e3e480510cf6117c35291b280a3117c33d84e10b7a16ec388870500a21e0c10c8627088a4f22028cb4b09c219ec35286b50dc216ec2df845f239a4f7c256845f0b7a4ee48e684cb1a7608542dd85c108e603949e893e90ec2224484a8d9d008610f40fc860b10ea223c6ca84df00a601449f548919b3e37046e38d2d03fe10e4069860b09be22dc44853e9842a1f242e085bb27a24fa43ec53eba35a034c69453e98e261bf41ab83d306ba0ea49f1c14f064534ee10a85bb0b8211cc70e8dc31c4e010c0fc843b1a76034c26f888f10ea182c3b093e327a236b401987f1026e0d729f1c5bb0b7e4f7e252843f0809473622f84cf052e1f241eb4b4b89c219ec22f86a50bba2d2c26787c9239a16ec388870527921b8414b83d6a7af38646e185e11c4d4f263e487830432189c9f1844b0a8a4f5c25051cd89c2117c3528b4b099e1f2433d91b3a14a1f2432f829f07ad3d4e06f8297239a427a5a5c5dd09c219ec22f86a50d6a2d2c29190f509424f249ef87610fa61e0c2e986e11ea646cc32f53e78f2a168a7a9c45f0bba148c87a84a501ca4ee410a85bf0b82108c9e880750852132c0d081331b2e36546c08d911b3a3d4c6bf8d571a52010c01a85c5027a034c9f2c7ef116e18329efc67b09c2117c2ee8b4b0a4643d425087c927af1f642c485a2a7ab01d403b835ca79319ec270845f0bba2d2c29190f5094a1a9432d8657010e1f249e493d527ae42649ecc06f27bd4f5e3e48657222208941e853d58f060d4437080e527ad4f2633d84e108be17745a5852321ea129435293d506ae4f243c1828f0dc14f56037806d01ca0d7c3c186e0a79319ec270845f0bba2d2c29190f5094a1a941ab87830dc208549ea4b4b8bba19ec27086a516964f649e486e0a7c705241ae53e180da030a9e4c44504321d7e3af8626a54b1c9c952475f8b76117c3e487d90f221cd432f835727c243d43af85db060a4f229f0d0ad06fa0f4a9eccb4b042a4f649efc06d06b94f663e493d8a7bb01d41ae50f5887e43d29edc8c912454f6610a8b4b08be19ec35287d90f220d5c1ae8737029e4f5c2e085bb0e260f5c1e982c70752074c19153d78cbe0a3c1e890c305a14f5612982d0a7a706940dc53d184ba074a9e7c393073a2c829e6c7a50e6a4f2e20284a0a7931e4402683e721ea1e942504b4b8fa61f443c1877f16954f1e83683ff21e94f0e14b80df05a12d2e27086a50cf61b842ee83b707ae0b1c9e183ff082a32045a58c8318f24f16391914a969719ac3398b4aa7870f5c14783d308be1e5c32f85bf0b76108c2cb840508be4f062c784a0a7730a4c982508f877e0884847881b06d54e663a59342a6e71ef49add05f0b5d) (ReplayFast.packedGroup 6 0x7fc0fc8d9e9c2310ec21b8e10a35f06948d75535829e17a2a99c6871c4a195c13b95272a1e0c4ca9555318b7616fc203552d82fa3502a93c153034603a40718274a1971a1c37e8e250f66195c865952704e209dc10a952d029e0d72a97c49b080d54b638985bb0b7e1bf4191951f06be055c0a4952d0936100aa66d4cd19cd54b638886fd0e0a151438983231b1235046c98d7f1aae53b46cb852705f22efaa93c6870dfa38943d9950f0626549ca95849709d616342cd87dcaa4f543c1898e252a4e0974a95cd891a8254a60be8d16aa4f084486585bd0b8207ac2de8d9d1b2a364c6c08d830bc21aec65454fb802e017405450cb8d0e1bf471287b30cae532c86594fb04e25496189950ea9f71a1c71286fd0f66532c865814f29c708541ae54cb809a195c2de85bf0882108ca05827704ea00ec10880ed299653ec03c50cb8b7a16fc86593d50841432e3438e250cae16f42e094e3219607aaa71ce2529c6085438985bb0b821bf46c48d4102fa345c9e8832306ad538e11c84cb29ca36cc7d78d971b3a35046ca8d831b0234a40a0803101b21aec02194e29b6736cc6ed81f51b8d36ce10181f91b65539622194e4aa4735442938d3eaa4301bc036835eaa3f01d403b835e9bb3387c35d8dd8a1030194840551d829a0482a8dc3690302205443655198bf632c26dac5e11b69545e07e811e995717ec6554bd78b7616f46378c690bfa31aa5e7cbd3179e17ec5eb55158b8a2f3aa89c7fd016d50ce3319432a9bb1d842dd85bd0b82537484081a300ea01cc0a681d50c4e537c5d55511888e53a2a87c5bb0b825322a86d083108d542e1a18beaaa13007c05455078b8a3642a82c59d0fb9540e02280411ad1540600f811ca9ff1eb471454fd8b7616f436c8620a9f70524a6254cd8b7616f467185fd19c1531638287110b7a16fc2a284bd08413896a668761075a16ec2de868729ea5314a6e90812416068c03a80730c4e1eb47148e250ece37caa7cc5bd0b8207aaa7bc7c90fb953d63d68d98a99b1eb4a6654f386da53c631f8572a9df16ec2e0821303a9474e8e9851ca9db364428b8d96a9d713fc2b754e98b7616fc20254e7916e1fbaa72c5bd0b7e14c421154e385060af2a6ac48f088e100aa66c3ab299a1f4c3e794d4a9c30cbc6ab54d5871e2fcc32a87110b7a32ac65c8c27077a45244909055261a056c0b185871919530e01c94c2a99b5354a664cef8b7a16ec3108cf719de2f1467985fb29bf36c46aa82f71bed53760328067034553362de85bb0c4232ac65194cd19615356a6a806500ce068c6cc54d58d0e0eb4a6a54db829e0482a6cd17b0786535e490905506d153566cc94cfa98a1c1437e9081299e068ca69d4c10f0d53466d185c51bc9533e840920aa99b17ec71454c5a98a054c03281a2a817039ca055265a4ca0aeaa65c15700f208541088272a99308440ea54c79b0a35fc17b8d40a98b420484a54c381fa021488e54c18b7616f403a80730c49420603780e901c64202a5fc45b0ae152f622786dd297703b427954b98e6a1ecaa5bc68f0e7e442a995c739265552d63f78863217552ce321864b055552c6341906ca95f0f7c20254ada85204d2a55c20b03d552a607d81450261529e0d381d0a94b039484c54a3850e3f6aa50c2eb04660e12a4fc5f7251e17c2a4ec5db042641b25c1c4d909ae2e0aa4dc68904ed52660b49324a87f1c74a1f53638eaa4d8c38b549781ca03b425254958eee1dfc38b530981d64c22a49c67b09ce0fec252542f8a9e1cfca1785aca9231b5c366865ea91f03a4905548d8e96442aa45c21103b1237e3a484ff11bd522638a85770b06067c1c654878f3643c490a548591564852a41d07b246149ee3cd927b0ed1520616f87510fe951fe26b86650f3651f648c87e90b5d51ee01281e6a8f3517c35e5477829204caa3ac06d025951ce0e29442a8e3160c898546f8c0a1da2a36c085071143062de90c0a8d70fb42e35469a08245ea420c3d707091fe63fc8840a87b50f43b454678ed2230c2f15465909223faa31d10b0c720d9aa30c84b119223cc17e85110ed9517e46488e8a8bb1d9c28c47f78c821fdaa2dc4811117222c466545984260762a2bc2df0fe951563088786a8a710349148925111a12c2a28c3ed08f1513e45989190f4151362cd84eaa8971a3c33384d90d7951262fc82b10d7d511e10c835ca0bb0f2482e54458e120c72a19d4331249510e1729071063a053c08d5441839e1a0c13848c7918e239a43ac875124550fe30285c6a87b231c47f543b82aa48baa1cd041221550de13c8275038a08ac015543587361e82a19c8db0d7d50c63838786872b1c9c1ca879ca85f417c3db532b8d064caa9a4c797269150b6392879a83730bdc0dc542b826250a608381050e2d509e04180db213202a49f480c3284b117c359940483cb08b40f286ad054d508ea0c87e28957190c32884a4894712ac32484a2a843127c246865ea83f0bac119838aa83b209443c541b8bc2078285fc40508021a0485f54199052077c13d80c2a82f00bc06b87e2a82b192c32e84a6a8271b44362865ea8231ce42ed480d91062032422c10f05ee145c1908bc2857b1fbc42282bc8acf01cc2b3540f81da13d2a06c06d0acd502e24b84f4a813039c279539180e64e42a03c1270016077a5a7c6430ca2129a5a1cb4f0a9e)))) (q (q (ReplayFast.packedGroup 6 0x16f4661825d1b0633146c88035074a36743c194ef0426361417890810c4a08041a78429088a113c4308d931b2a011406c87f2874b33146c88cc304ba360c7128d890d0e1bf407487d30cae2f0c3d987050b76170411c87990bf2080c4018d850f0e0e945c381d51a8201dc17a940b1762216e35d8d94874b36146c487610e2616f437e82f121020c7c1a7815110b621745cd811b100a21c46ab80f101fa0e946b8815f024e0cbc8498d80900710dc10180350b7a543c3c28e1305e20c4c6cb90931a82145c6c08179008635c40428e11022a200c3f980cd01b202a424b8d94998b330c12e8d8301d21f4c2dd85bd0b7e10142258447087e36746ca8d9321261aec6c085e11951330e7128d890d0e195c13a8d171c1a330c189952c99871a1c32b8e2504ea0ac468b8d890dfa03a43e687d30e0a195438887130b7616f418f8d011b2e1e1c2fc9217088a112c2278d931b2236542528477207a048c2938545198a332c6618cc70d1a50cc8bd4d0182a23402840c7130dfa384c18f8d85027640f65cd8d569c270c4c3c28d410282365a708c0f101e644740248d569bcb04e4079812699df180c64f4ccd9c22385c2198e20979f54dc8ea8db0979b0be49e94bc981b6020c0614b878b7617045c34bc3807600dc13b48f78cae1c4c2dd85c10dfa09d413894c319dd1d9600f811a82231fcc3b38861069d03a62dd85bd11ee37948a390cb0d0e1bf471280e90f66379432b871311ee342418f8e0d04ee03949058d851a8204fca638d7f0b7e16ec1a58d911a2216f411c8d9d207a36d4a768ccd086e056c3b285c508e616240df8bcd17862f245e782d70ad2207c088851307ba148c0a588050ae6355c09588af06524ca2706c5bb0b824e9a6f2c5bb0d0e1bf471280e911ee342438990cb063e195c2e08271263607526dad53b1b1134260a8856891ef16ec34386fd1c4a03a486586570e261704038807500ee23dc684827504e202a40ea801f1acf046c18f4d0980ee01d403885bb0b82456c6c48ccd27a254ac68b8d01823603f4679c17b1ae133366c486570e261bf413b831d27fa4ed4a9d48f781d211342218451085201dc2df85bb0d0e1bf4712834b2196195438985c108e6129447b831f03aa456c6c88d93298e35fc1ed8d9d179f08e481e85c5037e50741fb48f78b7e16ec34386fd1c4a03a41a58655089a1294221845100ee01d403890cb0c9a1c4c2de85c1276a17a418e93d10dc223dc6e48de91bee379c35d8ca903d636d247bc64d0cae16f42e094f703d60a9c5af81a31b1a360c6ca8d8106561aec5f8434b88921012074d0cb0d0e1bf471287b30e0a1c442dd85bd0b8216fc0748bcf080a01c403a8077089610fc1a588f7080e126c0d18d851b2e36746c08d932a561d9c2f08b9b19e634242a285491a010d2e2df85bb01d2101403a807121960d2c0d18d8486971a1c71286fd0f66432c0748bcf0cae1c4c2dd85c1199a09dc1a5820f19df0c7c0ea434b8b7616fc20384050b1201c403a844b023603f43898657070a068c6cb8d9d069635c2666ce250d0e1bf43d980e917af16ec2df952e979f195c2dd85bf2a5e09d25afc7130cae0e147028ddb1c1a371c6be828106560d8c5af4b9b828a2d7607d811a86971d9c6468163184d051e84e814d21c609d2074d0cb0d0e38945eb8b5d033a365c6c887130b76170437e8035086a051c178831d063e072c01d93d1069603a45ccc14d03450d2e2de85bb0c4217046c28d891b3a345c0a182050ece05ec6b880fd0236017c0a2911d1aae022c0208d29019e1fcc430834b065e07ac6c041478b7617040a3819d1b0a362417a82f31a8235fc5c3d53d03a9051e5c3814721024c020a3cb872a3a195c2dd85c103aa09dc07294f9028d2e1e2de85bb0c4236145cc8d9c828f16f42dd8621170e2e646ce8d550346145c0a38ccd19dd2e662dd85bd0ece2f3a5c3c5bb1a9637dc28b94d117852d765eb90cb0d0e1bf471287130b7616f42e086db059a1b7c16782c703d22e1c0d18147029a0c7c0ea8b5d1bba37b46f28d4b1bee368c28b94d105f22f0a5aec7130dfa0c7c2dd8bd316ba36b47138e131b8635b42e2832f17312d766668b5d173636ec1978d66999b1d9ca6e854f1b8e35bc1978b9697a72f4c6a682f31a852f4e17a82f71b492d762de8bc517362f4c5ae851703ba35125c3c5c10b7a07a432a85bb1b0a365c6c88d9d1b2a3ebc6c08143006a08143b3804329da4f440ea8d17094a0bc406b84770fe633345c3886103ba0d2aa76cd891b0a1c4c2dd86fd1afe0c74179951497af432c34386fd1c4a1ecc32686570b7616f411c827504e253b4a9e909d1b0a365c6c88d83028600d4a9f843504021ad45eb86e11b2a189c06c8445233a01146c94bd78b761b6424b8d9d0ece2f5aa9fcd851b2e16ec2de86211b3a54fc3b3849717af2f5c62483f3194542760a6909caa7f16f42dd86211b0a365c6c18d9d1b2a1aec3b38cb0aa7b01cc0e58120a9db1a1c32b8e2504e2432c37e87130b76170418f81d500de01cc0d18d851b123504a7682f51749432e86595398b7a16ec9eec21927ba189aa99c4970151432e34386571c4a1bf43d995271b1254cc86595390dbe125c073827127fa543c189953b9ae205e46a055398d0e195c71286fd2a4e54cc865864d0e261b8410a825d27c70d5c9f1835caa6f) (q (ReplayFast.packedGroup 6 0xacc82d920f1076246a47dd2ab221521663a781dd10b256aa1cac395231623eaad5c5fb23f956a6170839325ed569e1a187450ed547362de91cca67f1e5c99f53858f2e4e128c0c797230156663329598ab2f1994acb4e13829e384a1b2c06106c94d8e2de936291ef191447b53cd8d0a4f329f5c5bb27d54cbe3a8932ea43f1e5c90f43e7809a0f9aad0c74b2b414b9639292e49a03062468051d58f2e4752296c54b0a5914563228514a8a71a6ca2954718aee51c29e3c681278d1bae31a86eaa4ab1ca492a559f85c6567aad2c6a92b395236347948c825704f40955551892e5542661c0d51985332e21b8ccaaa9b11b4aa64bcd83e62f32a0dc1f9283506e60fe81b8a4e71d049395559898648caaa4c3a92ab1173e10985ceaa271194aa454dd841a53729e9c1f327a5524e2309492a87f198ca1f41bf8c8a06fa9e8c20f27a13b5e0698ed6969703645a549038e8e240a47cc13911f123ae3c788ea91c70f8c47148d7842a235a15fc0d1057e20fea89883e90ff020c43f47f781be1fdaa57c43f295d568e22494e8a5e71ce497950eb834e43aa872c43f21c9434e01d90d2ab430ef443790f8ab3f087c1de8366ab3b1d64a4f559b8c22183c3ee5599a5a65232ab3c2e92acd565e955948cab2b0b1c9ac55938c2e0ffaac8c1630ae1563ea4285f0ab1b15c4278910a8c6718b431993dea34f08548d3558b841e074242ac8f110aa0ce218bc14f02420c5c18a55458802551420247e3887203643f1558981ce02ba095c52701f204aaac3c041027a1fc299dc1d12676074aac2c7310ba9489635282d8854708c41519224ab0708342f587730c4d560607084c3248155fe35984ceaafb19f4370557b8236048400f91cb03964262abcc0e52a9555de06f927caaeb039c24b93fcaae71ad4277429f853e197aa9ec1512a7a046aab8c6430ca609c2ab7d0d905ad55b607080c68d73085c35c556b8126024432f5569a27e07aaab3c2e7005542960d390a4aacb130c07084ecaac71a9422f95618cf6197a96dc79725b5557e148955d81be427aaadc45708f1545688986c0a5174a2c16f931ea81b11042104d019a0203e4a8a42ad80e25032152c2ad0ca60a92145c693051552e633f94b8aab3437c39b95578c961ecaaaac92120aa4c32aa9c5870a06169aaa8c795093202148af8d2caa8f551c2505043a23a410c1ef871705d600aa40ec917239e17320cac81d0329553e06e9240a0bb4dac82e881d903a249aaa6c023004e14240b58586aa97021484c5549814608ac04a49138442244aaa3c6892132128a3f9c7f3114e156a708c41f1c22108a9f6c10b27d9551634085d4aa87095c32f541d87b65072aa0c1a503bd54fe86680a8aa7b00640088151089a01e2a9dc44300f148be0a6922eaa6f06747b7553381ce54caa96c4c301c203121a7c77d0eea50a213cc863069d09be137864b04f1549e2288568aa3b04ac4068412aa2b41ac09354ed803e4262a6ec5ed03d5533e2bd858ea997112c20254c7888a108aa53c1d129620752071c0e3213152161ef843f080150ce2248562a83b10b420753ef90c6202a994c20b06a902e603e80cf01714c6e221841e92a7020c06d80a892a3254c4a88078a603021481f527f81fa21c28eac73305ca43628e5c011003201e28a3c00f002e01e2845d08b02350c56870811a860b0c541828716a19701b40388568a15750a48df50a9823a422e86d90e0a10f1d5c3aa8422a103113c8554e258432189a709c11d060e0c5c38b4e118d5617ca6a5c311216934b604380890cbd0fe6226814b07f1121622584849a23081ca534d01831234b2665c3db0bc2104243fc0db213121de22684f487eb10ac1ed840f07ea21dc43f452d8e8613e438f876d11fa22742964cc7875a4fba14dc3e3080d0a46148829b0cbd33160738489011202aa661c241013d2e1e03980750bda18a20f1c83103c52366038806f080a00a40ea4873898e484a438c15102352186265841e90bb01c484348298b4e11a42c341bd83e606940de482789964902401d27f0ae51fde0468291018d1ae6076908a888f111c24784008bbf09c413b80e50151145632b85bb0b8206fc054806f01ca075413844fd8af616321fcc5350ac50f76045911c837f195c0df43a589f652121b2c04700ba0abc16c4223844630ac5fb833587762bb2111d1cb077a0f0c5634147983e0ef45f540e997a6368c6ee82f91a95002634386fd1c4a03a43e986570e2600241119527028e0c7a111c6571786533a0dfc2771c1a09d2004c6870dfa389432b87b30b7616fc1d28277001254bc6c84009874a35fc11c8e250d0e1bf432b8bc301d21f4c138827701ca200c6ce81ff1a2236243e687610f661c4c2d985bd0b82171421b885d042a1e1416c8d9704f62184178832306a606fc2f481eb103e209c1c58d711b0220a446c8873034a0784306941b03be1a342ef8d93009a532c6ca86b910e2447405480fb08e6355c1fb83f9066a002427e83dd0a2a1fdc1b2822290e3193432b808307a60aba430cd8910c20be4a6d8d4090c316ec5d6485d9b3a35fc2e28d890e2616ec37e8d85063a0bcc5d648039afe00cc6c487610e2616ec2de86fd0f06485c3c094c1042e42a46c2831d0852113c6cb8d9305e607f46ca8143008a0d3c5d88bab10c2136c3f943a59c4a03a43e987610b76) (ReplayFast.packedGroup 6 0x4372ac7c60f2b1e41b2a2dc66d07e619e43c886a7058e48ec112845527ee09d40da809728b64d329b3c16526ce15baaf0c2c72bc15ba63d69008adcf16243d956e58d4e59a2b71c8f3226a4ce2b70c6a509c21b8237bc78b0ded5b7e96a88eeacd3457cb348586a96f243c82094b6ad3f1384b4f96c2a87350e448756dd8fca1e7ab6dc7950d4e42c276ec7ad1db95b6638082dd0f660e3c1b3546390d2518a37bc6eb0dee23cc8c894639246518ab1fd1492c7e2482375c63d0dd55b5e278934eadab1eb4798409f8d4e458a03ec07d019e027aad8c6a72b615b4e2248568ada31e4c3589162ad9f05a40b3911cad9b1cd42ed53fb80e24feab65c7930d6242c2b64d461122948d691a91f4a11f057c847569bad360e32b63c37b0cbd5b1630786e0acd3142428596690cbd5b0e33d84e12c5d5b06270845f09494bfe0da873525fd5afe3e48f70abfb0ea4afe562daad658b2b5ec17d1c794b2e39b879300124b2cb0d87c30f8e5aeeab595e8ad730eac96e523da47a4d3ab5bc3a92972331c39b83a905ca1ecc32595c6a907135ca4191f4ac97549c228964aa8af515c47e56b5879a4982a2bc74528ad4d5635485f0a4771a1c00493548ee31c7c30286632d6a1dc419f831d24760c7ab5ac90511fe473c44a85c90a3a06d40878322ad67112420456b1807a00ec2ed523b821e06d428e923b0b9157f61e695c2a0f741ec86e551f8bf257f292ac4fb24a949d6a8f92749be30b7c6f856af867e57dab1dc4f92c755ab67228f8d08ee3e2ab55c3f31f295aa623184a6a8bb46641f9945cad4f152cb52d0ef2d475a0428c56a18d4e0f5ab4fc87f099d590669680aca71b243c8b0961109f6245444b8917111259049c6569da1e24b3a844c2e30e4a4222b4dc22907691bce379836cad33559c38b508989f24222b4bc38d07125a5617283b4ad271a042525691845e0e341c482eb05da576c328846f08da5764025802aad1f1cc4a4e568d8e621e1aa18c6ff28615a2eb438f9cad1305dc726568786ea3e42b42c1251e455a0e1f9955aad0317e41f6906cacff1d542f8567d8e021c243c3567b8d025612844c751211159e63b4850f287d17de025804d0bed20be32e827283bf077c404c82f101159de3a282df28c159d639c92daace70b949c741a7834e07a22f2c68d0c061d042f256718d0241b228fc031006a147ab37c6810bad59b639c933eaa1301b4a84566ba1c2047a8f0c02700524782b34c231045a00aab33c4d52ab559963bb8e12ab271ce4ac956638a2e3ec2b30c6a12af9597e28c889b106559762db86970c81596e2818716acb300a41fe949ca1df1c7c87755f78e3e57dab1fc71f2c7d595e35984690cbd59561f9943eaca71014251565182c65842a79d161210653ca0c0c817030143be3a190eeac9f23fc1f688950a31593603a964b80e618aab24c6630c0a1af2b23c4d50d79591643485730c7623ca775d5171dd5590e0e796310046177ab20c1770a3d462635f91890bc958fe2db87412b9958f635487590be558ee2a5851cac731e3c45788b511e6464431e836ea8c31c7ca30563788921002b1ac03b006e09ba225d41108961752b19c023004e05aa295c7430a5558c6979932b0897112c200562f88be129ab16d3ed02e94d2e39c934a8de71bcc32050978cf6425a6bbc2fd1be2211a401c78d1aee200a9b4c74526d158ae3ae91d0ac53027433a824aac4f01cc03682d0ac4b115c24056238cea1902b10c17d1f21587e1f08470ac3b05e4797561b84520b941d3838aac330e9c96551658d224592b0bc1dd2ba158561e69613845e0e2224ec48b093a197a9c7c3cd271d584627d960f88b215cab06cd2d01511ff63fe87e2ac17177c0428276918f198c302943f118e1afab04c7f51189581e07280aeac0b190c32884a0ab8f571c1c55557aaae0e2ab01c6930d7d580630895ff8eaa17caafed45120d9574ea4e95d3080144ae011912aabf73cb40bd8e40abf31cc430892ad0baa176421f83df0d021002afbc7430a961db2afac151023957ce10581e8a313076c8c455f181ce552aaf7d0d3054e0abcaf6c20f2b914a1632986570cba4a126fac21705b537c66fa8df10fe957ae0498085094d57a69f6816cabcf01c48c155e5abba1c5a805d0111dd6145c8054def8a961db46f78deb0ddd578e27d8572abc309d44a99356abbf03b416d55dd87d21432aedc71506f2161aaecc2a722f20abaaebc0230189575617595ab0719574ea4e80770896574a89fd13f03d1574e0e885d4aba31d0434686030bca230c3b555cf9bd623fcae6c78d09f623c2891c68304b617542ed844b2245572e1ae8320ab93037c16d549d8bb652740e8528da23613fc9468920ab8f56ac6b351b3810a02b26b3c2e51ace03f483891b3063d359e172944303a601cc1088d66a88b1be4a2252c7844e4b1aae2c5f90d7d570e11790deab8351dc0998145063d56fe231867b230156f633587230b9156ee172915d02ce140c88e92daab73118c88852fd88b24bf496747eb82c21faaadbc67d045209c2adad5ab283d56ce2fe91fcab63089433e865e8aeb05943de87bb0c7218dc3768574ab5f1e7487e936aab5b1cac30295a6a2af19f42349156832b1a7405a819522154e9e344949b274e09d2ad5c021004a05b2a36c021044e177a955c0ad010e51b241dc39f043a))) (q (ReplayFast.packedGroup 6 0x4602a1ec71f287959e6359923a8a5b14b4479529b82be4a6aae3c73705ca571ab3bc5bd24ad59b60e792f3093609bab22c6a10eba183c2f8563f8686044c1c982fca6271d142a59312ac770b94b36489d85c61e3444e4803ac8a200aa1cc1050269463e1cc918f23161e722a9c5530c5e18d4a1c879a8a571c7c1f9852aac471a3cacb561190960beab04c6a12e05578e0b096d70f6d4e6e9cd81612df5578638f963aaba3377cae7c6650f35567631d91612bc5552610a90d4a9e30b9419180fd2885510689a84fb0ae618ecae6531f8b6a4c7c9675239a47243c4b08543d86860b7c1d0939ca6d310641f5533d85da059c1c353398ad21512957c54b0e3e5a922fad06d290a17d2934d6092ca9495e281933c8dd70d0c1de82e30e7e1e3ca3186eb2ced412697996312656073c824802300de085cb7b51b1872e567a844c21f11470ef4171858702b6228c3dd4ff9843e5682772c02502d5382622b86bd255e12c26f7c6790e6a5baa6efc915121e23cc8b093389bab21bc1b74d778736422248fc68f2b3120de0b18803a9e20dba363d1972dc6248c31a88f28a5b1c7c30296788a571814a1e943e86632fac2958331193a0f2457043318a560cc441b86c717d61d1438f876115c20f145ba95fd0b32200c5d5835705ae31dc1a184f91bdd14ae3b086c7106e2fac29587610d8e20dc1988beb0a5a2eac1ab834302263b9442ad517023e0bb41c3452daa920b942bd83868a570ea45d5835706865ba2198cc8509f61e345f587450e3e1d841988c9d10aa14b416b8c770a963824460892311422324479852b065257da42ac761190a0cc43ee8c9d09f620dc3638beb0e8a284c507871f078e2dd44018855071e0ea43d68bab06ae0d0c0898d7690ab19e43c892610e021c4c8b7809f23361632401c2dd05be49841d48baa8a5b32141988c9d09f620dc3638beb1426283c29682dd05be2eac1d4971d070e1d740ad8c952e224522296c76106621f7464e84fb0f1a20dc3638beb0e8a284c507871f2c7e32543ae971d17560d5c1a18ddf10aa57340ed88ff23a217e4ad34331906e1b1c5f587610f9e325c40182d718ee152c7fc891f066214b41d487ad17560d5c1a190108a5b1b1c41b854b192e1e345f587450e3e5ad41c28b7504522cc416982b31baa3fdc8d895cd073a043c47f96af17550cce092816122d649a42b74331906e1b1c5f5871f06660b7c19383310a5a2eacae8840b075257f486f8c952942194cace491f8f9e325c81487ad2d6a0e145ba8229123d3fe663b854b0ec20b5c5f587450e3e0b741728bab06ae0d0cae795f6923f2cc416982b31ff1200e41b86c717d61d145098a0f0e3e1d843ad859d2e3a31545d5835706860b7c570811308b613ec3c6816123ea200c45795171a9223ca47ec4572c4523ae38f9256906f20dc57048a3a0ae0dba41bc71f17d61d1460f88a3193a23f464283bd05c61b1c3b087dd232e248482a883702be18e41b74837a32e248482a8679077a0b8c3c8815f29ae20dc1b7838f1662086c004891f11d62dd248fc6a721625782451c8a3183d17960ee85e491472fac3a2871f15c223f464285990f1e1d8416b88a318ed23f61dd82e30f1e13ec44ec1652e3e15cc31f863b20fe247a363c6c710671d843ec45538f1223c44798921122a154a363c83318ee2fac64d86c7190a418444f87450a9645ac47f876105ae57dc19694408d8f4da460f883318ee326c57084f917d64cbc44e88fd113e1f945f5871f0d8e57dc1a18baaa6d320cc63b876105ae326c3c488a397d62b84171854b09f21d1438f83bb265e3824451483399361e245f587450e3e167462a8599190a2b8427d91f5115e22cc48c971f183e20cc3cd96190c5e4da45d5571f87760b8c0b296388bc7180c2f1511b8e7e2382477c8ef09e2446ab8ec73707524d22b8dc68f22355b8e3c687b712465b8c49056af8e6e5abc18f47718e6e1dc2379c397043e19a437956a789f25a9ab8cc8c9112e1c7c29096810ed15a963fa889311fa5a92b8bd4af09415b9e34296e6ae2b1a6ca6b550d85c2087c0db836d2a1a0c029efc1b7073a3b5295ec3c10d3a08849ef506387864af48315713aad605aaa6bc15f0786535c88551b18e3e13e42a587f523615c46278856eae1f1a7c22b88dc8c7b13ec089871f05c2058c1c9863d0ae618fc31d907f06d951062c790288d8f48e4621846327364b3c3cd879f1662324c332838f0452440499594410d8e325ab86c65304e95c2e33b906c8ebf19f413945538ebe1e6a1a3c71f0aa60d1c3b657098d361edab83c67d04e952d62fe936ca5db44d43f292ed2bc520ce38f8c8518aa2cc433992348ec70804a5a463d85c21c7c45788b51166225c42591910a3a0bf41b687630c7a20cab82c39b0f3d5c0e3a1854b09f222844648529255e43bab80c39924995bfe64d8c93259e243c8b091f52dfb167462a56fba1e24d3a823c6630c812ef68ab82290f2a027c35382c708de56dc13a93e9208e0aa40739093064a566cabe4bbb977a2eeab7cd32b2c62073c36d80232def02a41374bcb8e6a17525decbcb09aa2ef2b7ac0ad236602242c356f38eb61c5a805c03d0072402ab78c3090e2d5bbe5cd8544addb00ec01c8322a69b0cfc1f9871f10f6225c9a69199036a1d9c18d810f0a415bae350958ea2df45bc3d9512da25a) (q (ReplayFast.packedGroup 6 0x248482a80f30e3e20da079d049211206ec39b833b1242415449180f30f6a1d143b0833122de18cc2c4882523622c9c46a8b32904b1d144909055067641241988633124623242a7876d067e46d42fc8761211206ec39b87b501e645bc49387e90cfe5ac4b8c8bcb0fba043c0e4831f0e120ba433f85bb0f2216246f791b1077a0b8c4af8b27166a412c34a8b29104a14940bc92baa0930cec4909055106f46c45954633877a0b8c8d89073165d06ee19d892120aa46c40dd8b1a867742244909055226a03cc1de87b50ec20b8c34386330e321b9c38e871f0e421ecc6348ba5106e31942c487dd06764f64b7c49138ec2073c99592f32c864124a3685f9290a194c112876b293e0cfca2246338c660cc42a792e0915b1fa42d6463385c61d141de892120aa244c31988ad18c9244e844823903762e9439b80f318ce5b9c61e9463189e11a483b8b6f1226057c56d433b839e5be4b18831b00da009c08d41bb9246232442b83bd0e8a0b8c1a195a706760ce40fc81baab1b0f7c201551f858e1b82a6bc6a5099d489e3789226a8df135c360546b89b2199c36048fd8d3623f23fcc7f90575518e269935a91ab19b446a545b8d425b129a6c6a10c1e41b424786e0a68b1b8425085f928d52356464934c8a4b1a949a2447d8d7a5a0423e41bb924623243b6892120aa212c1c995a9257a0bec37b82fd0376149440588f89043208446a534d8a9e4d343b6545789b2547c35e542f8e42569a839c16320e622b2363c2e30f1e1b1a401c16310051b1e27d86c6a6bb13642d7530d8e3a51ba2d8c4d90b612ee626c8bb8a0ef1e44b3c49298d3650ba401c78f0e3e13ec40148ad86de18e431f958c91531acc9ab41bb834a06ea2bac8ad20ae15d23f6c2250d4e0b1c1534675813a19d483b46eb8d4e0aa2079c0f30dd60e3c3f68c709147197415447ed8e8a228a08ac7ed0229228e38d9256904b0b8c95e8b19077a5684885892104364154b2b930d02c62cba079c8a90dd6515c37580f30e422e92079c7b50ec203cc3ee41bb906220940f09273037503ce1c787450dd603cc4518639125243e2451c3bd2216248482a930d0c67058c63240f3871e1bac9ae8343077a0b8c3a29463109603cc33c82fd05e21bdc27b879106c20ebc00486330c721eb4451463385c60ef431992bd2b42442c10d89251242222482a930d16de5b6cb2b8c4f187a05dc83c535d871e2294375935d28af0eb4595535d8dd62e92454c38f114b24a4acf48a3871e568434d86eb0e8a228c2348c4e81e70e3c3a283bd05c61bdca3188c910ae212c95e86eb0686569c17e82fb0eda0cec19c81f901e604e421e8525034a156445488a5106220140f081290d2a535a965c1632c1d24a68c88929232d1bae37590898f6a20ca375c6eb0f6a401e3b087dc8dd70e3c37583ad200e422438f83bd0e8a0b8c198854f0dee518c27d84f911922cbc63a8769043e17e4ad093710d2a3222844d00708d21bac1d6871f071e0ef43a282e30f5a1bdc2cb84f709f2422459650078dd60eb438f838f077a1d1417186f709ee13ec27c900718a64b2c5975007875a1cdc3c8838f0f5a4d7459489f713f2314410f95a111461a5432a846f08da401c62c535d85c61a6cb8a95a125db087c55246eb8f221c7c1c783bd0e8a0b8c198854f0dee4af4a3186eb09f623243b48ba916b617e435392ed001256c416384692afa2e8c268869b20fa442a989d269174d4bb61b083aea597087c34d95a0a5871a6c88552698e3e0b8cb1f525785c60ef4319879d2c725aba928c2250551097e961886c849f093c12f865e883716dc20d91fca47316d41f9965ea00f559c92b49138d3a244a771c681225e00ac1fe84a090a70cc45f547718e3e5a9a199c22905a10cc6b6b874506620edc38f876106660e3cb7483a917560d0c16f811305fa211c428904110a6242419c95a72bee076c2fc8c770ee20f343e387c316ea17cc0ee8c948ee332743ee91492c563252199d6d70662516c642900724720f343e187cf16ea325c199877117563aee2c696b68ee3310c27d878d0e8a1c7c1a182df2c2e32543b88c930e6a19fc2fa85f92b4e494447f47718e3e16d49344333a00e48e419896d715c21f0c3e3945b190a1e5c5098a0f0ec21a14ada81610ee2324c2dd8735066631dcb3a8bab06ae59ac1a181131dc63aec1ce837f22522cc2199c4fb0e8a152c1994771a00e48e43e78c9728b6321427d878d0e3e16d43b8945717551dc62e1945b190a13ec80392390f9e325c34283310f865b5c5098a0f05ca1cdc96587712b8e152c90f8c76a473516c6428c9d15c213ec3a28331076e1eec490913526b9401ea2d8c852dae0cc438f876119361f643ef87c70f862b84ada858f02c24bb444f931318ee401cb7b923918855bde5098a0f0cf65bdcb3a8c92a00f1d845d5835706860e8480356758b761e5cb3a963b2ad64872b7bc5c32dfd516e19887c90ec25ba43ee86790ec25b5c3cb8a13141e0cc438f83d7045e1a9cb7d8c432dee2eaca2d8c930b7652e42bc865ea8b7516c3f38b30adef19e417296f6adf756fc83256f78e6e45bcb75c3d727761a9c2bf9180add30cc43b095ad8f921f62296c8c90e3e16d42965457a8ae56b2b6bd6d70f920cc2b6bc3d306615abe31988fa8aa713ec2a95639921e18e484190f8900758e440156a58b0a) (ReplayFast.packedGroup 6 0xc7c44c833f24be32ba428cc730e6e5b9c6268a35146652e48988cc7194e46cc6b38b3d07e600a404e84071cc5213e6398c9109f632742a7923f15d921362a78c9c908f31cc38f88331976380461587970e8a1d841c783a906ae0fdc5db82df02264e74423884f11362134648878d09f61fd4af08df10b6e16cc6a48c830f5e32bc3ae966a909b0e3c6398e01185620cc65d83a9176e1c7c1fb82df273a213c44d884d1112044c1d58b3d10a23134af08c830b2e31848bb8c9c90a30e3c6398e01185620cc65d83a9176e1c7c1fb82df273a21444848589233241a428195f7190546664198cbb0b1231cc7008c2b07522edc1fb81130ec20d5c7755197aad605b28c7c01f00da0472894c1dd195d43461148009075619e43cb91250bbe09dc858c6cb1a5917d61ce85f49be31d143b0835707ee37c45db5097a0b60e7c0db9049ac222452822c22f25cd410e27f9214a05356f46b992ce90671e644195007894e55e49a24e2382c652fa700c0f3051a31ca6f7c4590c8137ae9f482728aeb0f0c2ba4ddf8cde52d204fc797013d2f2e392970497431e548584b278d025962489c2332ba923c63ca9656916f1e5484b489f8cee516a44ec749258522663ca9676910f1ca49ca48798cf65b02434c791247521163949198900719bc9b6476f8086508a377c33f108918ee3cb91288c6b1c9c945462f809a410a304c06f0c5517d6337936d036e47722f9c66d2b390bee42588c905f64bfc3b745e5a0e646dc2f245b987722ac21fbc343176d0db627d8ddf0f3a18bc31888f3115e41121a2c75926a90cc6339918e851b0cc414684f9113a1c7cb82839b121e420c97b8adc86630d14198854f113a0a3427c9269174d0d16198854f0ec2227416b828d09f213ec1b68745190231d43e7873718fa0d142c487a9187e1364333852b232e31e463d87590bea17e48da890511b651e42cd8c50868b1f2481483bb15b90a3638f87450f1e0b8c146931f0f3222743b0833105ae153c2f985b70c5e16e4711879b0b2a24542398897119214648da876d086e0d141fb8879116e1824307c6b50fbd17ce38f878f11e62454b82428d86da22743a2876105c617cc2da828d06ae0cc416b854f1c4637ac1a18bb5175a1f3c8248def17622ea445e85b10b122e82146c5f306da22743a2876105c60cc416b854f0c1e18d414687de8c6b153c71186350c7618bc1b687450f9e1cdc3d487ad1c021bbc6f78887115e23a4476880328ae0e5c434932b12265124b364869964e16245974803991616241cb8913166d1bbe2a78e230f9e18ec2db85b51942327c35487592e0622bc45e88ed0b62321c2c48c448c1f153c71185b5190231e43e78def209231f445e8c750b62162461f45f38e3e1d14171878f11e223fc240876d0ed20d0c2fc85f30dde21a43c7874505c61c7c478889f265e1fd4449851907da200c3074869976a571c5d648038e6e492c57146ef8f1e1d14171871f11e20db424086ef0be6227c997860f0f9e2b9a307c78f0e8a0b8c38f88f1113e4cbc57545f385c61c7c3c787450fea224c1b68847090214641f688f111fe1da42fc889d19024c4c39b924b18f21bbc3e78c7c8903153c429428d8d461e4c2da85b71c46329465686770e721d64307958f26aa17cc2ea959321a24d342f7828d21490db644e80f306da13e4641436d86da401c44e871f01e61d14171878f190631342a5926917962edc33b8739255e16dc317863b195e183c995906d167a0fb404e8519113212021b6d60f2b9a401c33d871f01e61d14171878f24d22edc1b68cbb263e5c14a328ca686db03cc4018c9108c61e54ae69269176e28d451990070cf61d14171878f0e6e1624b738cc7071e2cf4198821f257621a4839836d1702056cb72560f913a03cc64155cd913a03cc2a58c8292271c7c489964f25e5412633f878f02c64122ae3c7350cfe4abaa32c9150e721dc644b88c90ee1227644e859928c92ae61dc8ab8ab4f19fcb58559f80d200ec01c806706ba0c6aa32d4650e3e03cc65d839b2e0a243c84192f715d956761f99462aab7183c2eb549f922e2224a315465913a03cc198854f24d251941b08aed07a606745db83bb02be3ccc7ce96330b121eb4b188f89072e2cf2a32c0f3113a0cc42a7836115da0f4c0ce8ca70776057c7998f9d1f3658cc2c4834b2d563132a31c4d32ab5517e33192e18c0a4c34a2f9478a32f1a343019196a473462c839489d913a518c1b0816f033a2b7c1dd815f26bd22763a2871f09f6518c970889d05c648e43e78aeaa88337bc45752e18662518c3a2871f09f622741718163288222ec2ce8ae725c22b6297bc2e307764bda934c71f0e8a0d0c93494650ed951e634884d70d7951b634686bca8c703cc4018c90a09313ec6f788af0ae61cd431d9048a5c3135c918480381e61d14171833510054aee38f8def11e616d4653523982c613ec3c79705122a243cace88f29187230c8da51dfa85204b26f7c67f0e6a153c38f8897119237ba8d8c3ed0bf24912824c54f09f61c7cae69048a32f51e48da516597622d6c1598b1aa1130d0c5ad489d87762272839c2e323bd41263fa88ff112637beb5191b49797329c91c8c4c8ddf16d4377930c91ab329c3028cb4906f08841b348258cce4592319c69109ae592219dc2c7055103ce079919683770b1cabe40f38676))))) (q (q (q (ReplayFast.packedGroup 6 0x102c464928306894bf6934859d18914b0e39b8c5e995318142fe8ca8a4d31bec93492c30e654aee95d8bf0a5374a6c60d52bb851a309294dc28d17cd181e30389290e664aec37d46078e6e2dfc62487330df61cdc3808607271e056c640859910a6120491e8c8e8c0f30a41468bf48b8f4b6461743f187e2181c2e34ccf8b3a313a399cbe50e66306466789290cd61c641718adb07764a6a945d18b23f5401e3a1840d0d2e4a2a399c73718e2312439987c92c311cce3998c490b321bec38c8c6718c62cac2a692d92665321e643961a8e671ccc636873718ca333c2c7892918ce4b3c48c87e9121e458448b91cf18921a8c33587190dfa2b6c0ce81611e7a15c497e85af08aa30f426891110cf6401a399c6b50e661cdc3ef52fba612425294dc39b2535461e3a19186a44b1a4491244b7816a12dc8fa48178cfa56520bfc81702fd48fe27d923ea1df43bc97d9396a4af19ac91a4845a4ae2112643cc872c314c3e32e84a0a5ff0bfc5fb52e58e6e4b9462552e78bf2102c1a252e5987a1bec961c9292577214c95bc48125b24b3a959c3c917e9492e1e0924aa55f0f245f452998a964a361f9928925464b92945c5fd28cd49a639b8c80a4bf595492bcd732511495639b8c8ea4970f1c5ed523b878e247a5fdcc2d01e62fea912c6052c8d479e12680d5048d47766089609180d35268b092b29a0b47d4278c4f12e1133de39b8bf499cf1a242504ccf8e6e31c265bc73f22364f6c9864c498e66312237dc7330df6312639b87d8985f19aca164b498a924eaa1b5c3bf06d518e61cc925689bf1ef43dd863909bd1bee3998ae90e662fcc3998c9918de1bec5a489290b6a1c64682859918fd1bee37d873319192d2637d8733191a2d242cd8c5c96931ccc37d8c8d0b3233dc3518b490df61ccc6468c6f193224a416b8c7f0a9230bc6a48c48985f12b457486fd0cf6118c45b809f033a4b345be80b51d192d263998c268df71bec3998cb7125219ac38c91dc8df71ccc57486fb0e66167462e46fb996e2d24617939b0df530be27d8cb7244a24a237dcb490e662ce46138cf712521ccc37e86fb0452326462e8c7f2ac6152492a8c4896931ccc65b8cf70d4624a438c86fd19ce333c27f91e7169248946179143246e32fa912c1652d3a15ba8f3c73318de4e6c65b51dda46a31ba8e9d24f23e943e627c90f8a35f24949b251a5a3ce3f3287cc5490a3141fe3c582e320fe43e288cc66307e64464944518d92421f9496751778e962fca879c66307e6116486e84d921e51b1e3a586c699ef1ccc5f9873319ee45dc1e48ae8a2ef33dc65b87190e66247c6584d0b8d1e1ef267bccf72349340e488939699ef33dc3998c5d1a0624a465b866b22ee1ccc637859d0b3650b463f8c8d122a1524450930f17e5341627c85492319340e3998ae899ef24a465b866b0e661c648d78cf71a0648d46824d03a35e1ccc67b8cb722ee342c49492cf12321fa49cb85991a0546be4948cb70cd61ccc8d284d718de51f4a1651a58e6632628ccc4d7285a41be488906e996f1ccc39b8cb6a31b1e3c17181250ea24c6288cd1192ccd45de3998cb892531ccc39c892919453bae3a59256994b1a9c45b492992521ce463449299252214c46a8ca4925324a44294c458cca50b2606c4a50b2924a68d7854f194a24a460686a90e721cdc37e8c44981b1ce46064c8787024604b0581c5226512de458888d096d24a642991770e72329c8cc8739194a327c34c8741125230841e0910b12421f945e549298e72466464f8929078e2fb2494c741194a4ac438c854f1dd61ce439b86fd2296328464391a522ae24a462b517790a6463439c9176a31b153c65287390e32474c2a78ca50e721cdc37e8c2119421a8c622d18d0b5a321c45d87e5251250b462295b92349474e7758c9ea36f19ec04f51af8e7245dc610519990a61ce45bb9199235e1c64652854f1dd61d0439c86fd181a4ac434a87b712421f9494493331666328464396db1889303617f8c0ca35f1ce464f51a78a6a0b5a8ccc54f25b21ce45bb8739194a1c643cf9177071e1c04b5a8c20a2ef0a345f64eeb8e821994301927a994b1ce439b8ca490a3116c42848758e7e21d488d4df198da31a43028c6e9a93134c22b92988c17539c3054d11a236242626c907c91ab1c942a7873f256d2336221842291971d5c3c3489ba3860804101876a912b1c9ca3f48518d364a32427c4d320dd213639f87b6909347d408984fb23a508b611688f0905b1b8433c87d883e707cc8d74807900e20b4a03484784c255e2419c25b1a211f9e06f955d244a032238fc133025a1d5ca144115889200f402380df234d03d60a080f50229177e07282da87ef117c27084a085ff38043a28761185620cc65d8c73108e213c428835707ee2edc16f811305fe313483285891dd50bfe38f8895022611cc42487010e6a457465387e7167a08a42ef81b505fe232c4434849909a212244ac6790d0e19fc46a8b3d0bea329a424c71f0eda23fc44a88490a420bfc1f683f3036a176c6534851908e380461582e5277631cc427883319763804615884710a232742a787372dce3134172915d146a28cc3a2876102ce53c42bf8aed033a44740da889b194e19fc0e787dd167a02b4b75809f013a391c1e28b8091371c7c1f98887119a473c44d89050a32148427c810f1906) (ReplayFast.packedGroup 6 0x145c68a4cd194d635f465c87d30b8216ec10881d31a4e543c1a9803b2a72193432b87130c8a1b8413a809701ce33446a68a351c0601e41c5808528b533465368ced00f2139c67d8a6d198219ac9678079122e138c4448cd09a4f16ec653433b867629ae3c2815706ba01dc2b4433baa72385c7138a6b067601d469392d52b65349e535833b00ea0d54a9c8e271c2e35f46939395062656ca9cad5390b7a17040f58dc70cae191413882c72a75349ea9c8e0514d60cec03a806329fe195c38985bb0b82074c6d890a1167a091469394c32a0d29aea9c86570c8a084410a8db11bb629ac7028271047e2cf2535d5391c4e385ca9c94e72b26355219dd5391c2e389c21a80351afa16f42e081eb1b8e010caca823906764e54ae3835525aa0bc41878d551b62050428b81f314d6033403c55c7aa72053cad953958b7a17040f595391b8e0cec9ca81531b394e569ca83548677193432b85bd008e0cec4be53958c8a195c5e1864d00f20b3cabe939504e15656a7f95392b8e053c96a83551c0a380c32b87130b76170437e9594ab8f54e47138e172b67539c6aa54ffaa7235f438985bb0b821bf400487d303a653fc9f1497d93a62a4c0ee897c9afb32d49a495391c2e35f4639559d80122cf2acacd670715564e18894da9afb54e43ed87dd1c521e143d68e271c0a145c6aa95351afa36740bd909d1a4d563e9b68d9ca5ff171465351c5a38a32ea65cd2ff197154ee8948b80aa731e0ca9c55078716380e615839b1975373e32b86451976517c13b83a3167935367018dfb0a2e35326ddcdcf1bad346e6dd84771a3544a68948bf6a9cf145c63954b58292472c93b548d98560ee45fb547f81d64252a3ed147213151ce2dd85c1265d519e6c1823f1b115196a478d9ca8bf28d432b871329860e2c1cd8c2aa8b701c427380a899a341e466854579a2e360c1208d7ea8930a0c6c05423841a07a2a03c87b122a416a8ebc7130b761bf418e8ca723ae32ea9edcd7f1b0a0bcc6c453c9a3e635029e0c06900ca0b429d7c07100de43ba9d5c1fd040236829cec7050dfa1b643c353958076195c32282750396039c03c45ab8b5632728ebc6570c8a09c45db91d7167914de2de85bf0a6e108a6cfcd9f0b8a36ea8ebc39f23ad4db6a838d7ea6ab132c8724bd58b7616f45e885fb17a9373e6a385171b9d4d360db8b3ca69716ec2de807100de18929a4c5bb0b7a329c2fd8caea68b2e041598b3ca67316ec2e0825b265f083c0e94dd99bb238a242dcd9d10b6360a70acdaf0b8a385270dcda91c36171470743dd82060f72992d0cb263f11342795313a626326267ccbd9022633e298cc0f72dda4d22989c85319d94c262268568a5fb214c64c50f18ade43c49b052e996e60acc59752e5ad360e1a25fc4bf1f394b561888354a2eb1a94026804708be45d2968c69b10994b0e7d484af1f594ade309967ea5070b7c1a19460a4f744743ca80f70e2e1424a39802aa4d31eb43ef4a018522427a0cac3cb032927f64fe8a0100f1495605480af0cfa34b2812c04d2a752d9609693388927117c24983df099d2b3656683c9078e2aea566cb6507962b32778c6870f65097e1cb809d04be3bc240dc81b03253bc61cb92e899bf40947788517204d1a6634c8cde90cb1a7443252538fca4c8a91fd469121d47763939236a3b3030c93e9324a2d7110421145e78e9a179a840c0f70f2a195423796988def13e43a486f6a08f16d4823436b84420daa241c0e7210111ee241863108f543be2de85bb0c4d401e9448d73110d219643290070dd24f22803d10b0dc62192687c3bd291933de332879c99bf0ee483981dd23b20a22644c0f7214a079c105831c990f084c0e94c4985d608cc1c64b139a5a029a494c20b27c523fe8b090410ae215bc31b86ed2215179e34b85e691871cb40898300901b047ca8b93ae8e6f0e9cb0d82e5269654d49294733810a00aa37dd2d50ae1181e33593c486530e9c19445c78f2a596a28ec0f7007600e419044b781ee01a401d803900ce572a208c28d158d0fbe07b831d062e0c8a194c0f705ca5bb464340f78e3224a437d84b70e661d0c27c854b0b8e1e34303866b259e4c7c48b8915121e473c44b88a1119245841f885190a3a1db43b491f507de03dc09f85fd26a214a48b584110652203409346078b8e1bec39984b70e6e152c575923f10a5171e30388ff0df61ccc25b8c490df2214c46186fb0e66214c25b89290b8e12dc37d87331892214c39b89290b3633742fe90ee91ff2c4c49486fb0e6612dc2a59255251a4b943038c530cd631243a187390e6e1c6447f845f0e321da498685f919160d1433d84e1295e4f02589c7371912323c494866b0e321bec25b87430e66152c2fe927a91ff4b4447f46078df61ccc25b89290c0e171c42946078df61ccc25b854b12521cdc38c86f9200e181c67b8b132c12337a67bc4b70df61ccc38c89290a96401c39b86f919ee337e45e8cde99ef13e429188a1265e477266fc6fb0e66214c9cb84b68c0f1bec39988530e3224a437d8733096e152c256874318921cdc37c945f0c0e230e3549703117a4e5a2e3c54b0b8d181e687900719bd12de49486fb0e66214c95b8cf712521bec399860710a612dc3a285fd118656ca25bd2fd25861bec399848124d2181c62487370e3232b42cc8aeb0e8a323c8fa84b7115e)) (q (ReplayFast.packedGroup 6 0x29366ca8d970162193432a8049009a35a46ab84cf149a364a6bcd4e900ea046a6b4c7050e22012402685449ac7011c99a4d4f892e16526a6c44d1a11350e07d911c8ecb1d9484c4d318f5a1f6a693c2f120a1348624b95888b67011c2d9455b8b7a16fc8b545598ab212042ad4d13833a3642683c57b0f5a163a399c5c10b7e00dc3994ced84120a5489e4c39852e49f25eac7f10ffe02da2c9c57b0b252f4e10a829706aa4f0c1e7927d2c352f4629a813293531c4c37e9339063e38322d5c26105a514de04180a686cf0abc43e82aa86830ef45b341bd942e200c4ae41978bfa54620a2c1bd135221f40a283b7032e0d9c5c0853706820afc65c87db23ae0e3c32686450dc2134438286fd0f0e151c2dd8cbb194e47ec48c87e90b5526a60a283b706ce2e041a08bf70c9a195c38982a719722bb41dd8c2b13520e125aec04700960aba29bc64d0cae16f48498e0d054d0d9e5fb83670289065e5fb8145032e0d9e1e28aec832f2e041a08145076e193432b85bd032e424c1539473058e1f6a19ac6bf222633da0cbcbf7028a0edc0cb9619066a30aa0cbc1bd0e261bf4190831d068205141db864d0cae065c025887d055616cc1c683b2832f06f438986fd06420c741a08145076e193432b82a7055e011c0cb4341868214dc1b383a918550d9e1a083670a6f05141db86570e260e146154341868205145fb83b900120edc0de864d0cae1c4c2dd85bd0dfa32bc6538b81167a32e43a7866f043e1f4c65a95ef26921a3418e838f0f5a14dc467886b11a6236c8c445378caa1c440ad81631a4d0d0600485bb0b82075c59e8bb706820e446d283678f5a14da0cbc5b312020eca0a2cbf71972350c5c0819706ce05144d4ca330b7a32bc2dd8ca7197619ac43e933905620e3c0de87050e261bf48fd891711b62d7465a86db058e0b24165878717a226a40a895a3173640946cf94d1065e35a25e8c1bd0e2616ec37e8df71b62371c1a0832f06422e6c6b74b5d8b7a32bc9a48dac93530c841da487d8b7a170410481ea8847353c6c2419790fa16ec65387230846195c32689a9033a367415f82a90162065a4d4c3670bf221f40a2838f037a1c1432685bb0c8a1bf46538cb923f61e1c3ed89190a8e1b843f484d10b5521f61b38cba81bb03745cc46359aae06246944197833a0d9c0a2838f037a2bb465d866b0f3a36146c0890f065e20640cb45ff8d6a1f6a2d9c0390b8216fc04580fd0055108e6a18b8086cf05140048423075217fc1b383d119f60b4c6e64367997217fc0a28423075200241c781bd0e0a16ec2de86fd195e329c59e8c2b196a1d3c2fd821f05c60d9c43588d32242076c31a85b328ca1e1a31ac64d0cae46e22ffc7d3197116ce9a58df48847108c29bc5c1001216ec0eb83411b5d108e3d68144857f16f42e0820d03d505166a18ced1b4e37e40a28009037a16ec2e082bf03ae36941a0cbb7269a329a0a2c1bd1bba3484689874f0c9a195432b87130b6616ec322814507160d048f891811976329c648866b0c6a13ec6394341837a2edc15fc7131bba16f437e831d063e424c6a64145837a1c4c37e82bf1ac605145cd831e828b05145db42bf828a06f46ee87130b7616f42e086fd00820cbc09d8db703d607bc150887d212607c41068d311b960c7470280d113522f445ea85ff238505160de8ddd0b7a17041788341028a36dc0f581ef054221f48498073041a34c46e580e91c0a2d746b182bf023235e215fc08103124d2415f4145837a37741a182f10b7617041978d63084604b4039814503aa2f4a211c2f1037a377438285bb0b7a17042df86fd01f6040c5e98d7929de075470280770bc237f421084230a6e165c3c38b171a0e059461c4d218092012c6904da79b4e373c0048bb7073a2cf26e7cbb7074232ea6d3cced1a8606f432b87130b7619142e086fd063a0c7c0da8b81194e369c2fc8c87001232ec335945f2b7a09d440b887b056232d44748dad8d1a1afa6d3c1bd0e261bf418f8705197206f437e878702a2195c3898da7185617a41c54da786c20e5cace8e029ad335746b785e11ad135f66f08db9065e35926a7d4e11b0135365cd8d209a8b0f5c1c64d438b7a170413d81ef22520f5c6dc4d278b0e3242691d4c300ba552a690cd63065e36da68dc07500ee0d5268ac723246d33ee9a28cb499eb16eca574cc182a60d540379094903b33046c941bd837a16eca57881d19db16f4657481d903a2084a9c81bd29d2456c6604cd18b7616fca6a4cc19b0217846ce481d837a53a403890951b250cee3358723103a4b3a0dec1bd06760c3ca87433b8b760cec6534b8d829e4b52410c5bd0b8252aa19dc821067529ae2de85bf0846165c210433b867638542ca936d0caa191497d4821837a0cec3d68e148c1b383c2e28da8837b0cec6be86570e2616ec3228cb90fa629ac0a79525037a0d5410a90b504e20e2c8e28dfb25fe36920deca6b2a4a35f465c87d30ec20cec35a95390b7a1704178835103d62f3c6e78dfb1b4a36dc21b85c5037a20843064a6b94d60cec38985bb0dfa2e341918c731a9a329c6608da71a9e0be45db4cc18b8a30066d685171a852e365358d7d0caa16ec32285bd0b82424c10881d319a21b7c9e882c7094a33b467a8c01171a33040ee8d1b1b8133b62de8ced19f654ec6a24cfb82fa3532676cd211a46) (q (ReplayFast.packedGroup 6 0x20740d2800d0fc2220c4158ccb01660782066c0cd1b2a026c00540cd8016015406685bb0b82104a029c00b00aa03342dd85c100a60a5c6ca841381a603646948d8300ae16cc9e88c3917990a5e0058053013755d46cc40538016014c02a80cd00fe0fb42dd86450b821bf46b880f9052e104c02b8d290c6a03446c193d116a635fcac7809b0012562424b87b30dbe235c16982db04f608246c08423024e2024aa04413852e002c1b1c01f2a66366214bcd710016033432b87131b2a034c06c8d291b0633b443f85371b0200246c4838b12ce363419b836317bd078e6bf8ced1b02069406687130dfa0bc418e811727a6207c5e08bd31b19026e6b886350b762c4202bc0370b8216fc6b1400b979e03545eb8cd715fa156c0058dd11abe03546eb85271b0603345cc80d5019e34bc066807f07da351c6dd8177013635d41fa84ad2481002e66b8bd715fa156c5e780cf019a01fc1f685bb0b7a2d4c306800b10fa42546ab8d291b2e36746c0881d1b260cdc2938d8d19fa0a5c9b6927d2a4a4f22005c60d179e033c066800b19da4254694400b8c1a335c5a98bd715fa156c029805700aa033403f86ef212a365c6c0881d1b260f6c29384132a3a220400581e28ddf183406690951aad183666b8b5317ae2bf42ad80cd10fa1bbc30687050dfa1e1c3b38d848c1b21f45a98afd0ab626a4917860c8ecf16f46cb8d9d103a1d9c60749a9973226a2377c87d08461bbc8714afd8e0a1c445e885448ddf21f45a98075029a53144d4855b0c1a2bf403f87130b761bf46b68d6f1a7e356c6b08c7b0ddd2bf637e87050f0e2e5c5fe8afd1b8e0cbc6fb4afd8b76533463d812515f92ff603f85bb1802145c2408d552a46171467f4b979bda0cbc6e1460d80fe1bf438287870b7616f43068c01180a4f5c6058e268c1b1c4c37e83210b7616f45fe8bff172e1834a6f4c0580fe145c24095231809335e5eb8bcf01aa033c06b80cd00fe1c4c37e8d951ad634e46e98e1d19da370484a8de9065e06840a68d5313520c8428b8dab05ee2e5a5ebcbcf17ae035c6ca80d5291e374a605c5c518152f5e066920b17ad31ee03f83ed0b8a367ca68832f1ab52f5e2268bcf01aa033c0668d291b06130c36f84f297a31104a624bcf833a345a4b3c08312cd2f0602a80cd066e50625aac4bd16a9183603f83ed0c1a17846cf4b558b7a16fca064b53889e2f5a0efc1df024d29360a58bd092cf0a5c06148318b7617046d993d1179d18062dd85bd0c0243ba3b7c4e92695189610181fb040236c4a928df68c034e7431243dd8092350a0cbc045008636f208ac853178103ee36f87de80ff344c52686011a2616ec2df8d29299654446ce8cd71afe07fc0198047007a16f42e08d9508760454ad18d97032e360c66c80d900fe208cac38d5701f6447404194572956360469393d280ff16cc6b887fb1b3216ec2df952f080e345c239807f1985065e08a95a31b2e36546ce8047007a1c142de85c10b7e1bf46768d81032e035c68b8083005603ec6ab83dd1b0a1e1c3b3832f181e4d5440e43dd822a011c2df85c1007a36540cb80d71a2e020c01580fb1aae568c6cb8ced01be1c1438885bd042a435421f8d93103a15142938c7a832f335c6bf8ced1b02069406f81152b46365c2d98d9d1b2a10ec0ff8033008e00f432b87130b8216fc0cb8d17010600ac07d8d57027a1dbc19b832f1b1a361414b8215029e2e34a7182d9071607ce3e883d2832f36040218d9d1b2a10ec6bf81ff0066065c3f7883103e636146c08d9d03fe16eca578b9b103a4fe46ab41f39b3a10ec6bf81ff1b02010c01981970fde20c404b81a50cae085486a843f1b26506ca98827b171a526c1684197ab46365c09e903c822b36746ca843b1a8233cc68b80d7032e07cc09f81411b0a04546cb41f399ae35fc6768d81034a36740ff8033007a47cc6768d8101be011c04583dd1aae1dbc19b8c391b19065e6ca8cf31a2e035c6a08d9d0876335c6bf81ff0066011c01e87050c9a195c2dd86450b7a170437e8d8310b61b84a2b827316a6259c5aa819719ea0f746ab8139057a09ec0be8d991b12568c3d68787076a0bc41a881f303d2360267ad3c91a2d2f366c68d7f19da36040d2808301b6350438886570e261bf46ab810d066e211ca0c8d8906460e1440f82f9179a0e5c5c94cf392a6126c6cc4cd99b0a367438286fd0a8e1d9c3c38cd899af367466b8d852a221c142dd85c10dfa568c6cb87870ece33644d493d1267216cc66dcd1719e6362266cc64d0c8a216c3708cb099af543ca92830f1a82366466b849b12a5335ea948d8899ab086486a4cd1863253ba5ebc5bb0b7a1b7490b48218f921692300cd13104206743008bd71b3118066b8803f01621c1432686550b7616fc37e8d17005e4f24067817b2b4636646c48d9719a233d4ac98fa71b2a133c6c98407299636143c384af08e636740a187670c01334e02f81a291bf1c8c46f47338092040c39948219a2654446898821149b456ca7448219a26568c0588d130c9a19542dd8821295e133a410cd951b2e293468987050e2216ec2de86fd21ca364c2578cd90e66040c2a28d570a4e334c66a8cdb1b3a20742fe8cd710421e1a66dc5bb0b7e532a66ccd691a82345c0be8d891a0e3662300c5bb0b7a336c66c85fb0c0246b26bcc7ad0b2135a668980fd1af1) (ReplayFast.packedGroup 6 0x23ac47e89bd0bf227149b889b48a2300dc01e887925a226d21a3c3f11192087c39f878b05c206dc90783470a5a479c44d450f864e0bf431e80150be228a439f822f172e25fc82d81b7122e401c8e789b31bbe200c4e286050b7a1ab44e388b7256226fa193c3270be20e8c31e4327802a1e2c2f88a290e7e0bf42da80f30e3647ec48a890f2082143c19388f309f213ec2888b9713c627942cb92d113b914462f88a29002a1cfc17e85b50f1618f42a58982864f28a419f82fd0be200548fd8915112e245c8e7878b0e7e18f42da854b0ce61c6c01b803d0dea0b74193851d2c4623ec4cf869b131a21e4a2e89888a1f28a417e85f1002a47ec48a88c90f161cfc31e85b50a96170c38d879924e61db4afb850f11e60b741ae851d0e76266c4ca88992562265a1aec06700d20d72287c067007200f403485110a1e0d74773454ba0b60e7c1a182df2d910bf631e80150be228a438d873f0f16019c01e80690c062454464855106b6152c52e89c313320d0c1cf82fd0ed9152e2a88603121e410400a8a29007600f43b485d70cee1a0448189830c06245446480150be228a438d873f0a9618343b6454b8be218f41cf806900ce15441ad8603122e222448a85b7002a28a438d873f0f1600f42a582fd138a26f44e389b326e2445c4da42fd90960d0c16f946105fa145c6f14903a236298a3b4c603122a23242f88a290e36005439f85f90ed618344c185518c062454464891711b617c431e8673002a28a438d873f007600f4034806b05e203dc5cb89032822176433b86810bf218a43b58769067e151c28e87090e2a15444f089e913b6152c34786bd13c613545c989dc8aa3050c01680f3137224ac4e385510d1e1afc15cc2b90ec5240e52e89c3051a279a2dbc5f10c7a19cc514871b25a616dc301c5f114521c6c999863c8b6f00542f88a290c7a1cfc3c589150c0616dc50b4603922a232448b88d3002a17c451491490e361cfc3b58903065626c22dbc5b7007600f42fc86030bae176433b80f7138e298c4cf839f25051bbe33b85d68c7b25748ed8a23044a00542f88a290e3600dc01d803d0d1e199431e827317860ac41c78cf7122e236c35f85f90c0a175c50b463d85fe17c451486890d06285c92f89f28be328a400a873f145a1bbc2f8878b00ce0194034806b1346260c4fe89f312ba25943f08a0b0c7a275a4d1ca2d0dde0054acf83a9075a2d4c4ac46ef945a17c454c8a29134606dc522806900ce0bc41af81b700ca01ac37789fc948b019c0328039007601a403589fd02263b724d1c5b5002a2f3c5328a4513461ca4acf83a9071e27ac10f896514ee13ec4e5874b20fd25963428037007a25925e7cbcf2b3e260a5e7cbcf13060ea44eb4bcf802a03cc4d84a9986c6285a4b2c4630b1212a2377c067007200ec035856909023b6c7e882f51f9117c62f88363142e1bbc51448c78f5a398a377c2ff07e601a4033835d00ca1bbc4d8828d118e08e416d89650686299e4c18b9713ad259601b803b007a3f1472f82411fe1231e00a83f3006e00ec14689650d1e231c4ae82b1044a1a1c139496593d21f844b246efa3b6257417f8a67172e1bba533c3f300d2019c1ae8983007600f40db8fc50c1b0d0c4d845f194ce2a64239806700d217c45cb835b0c1a019c03585690b2a402a5e6c2ab21da0a925e0c04124912e6696890fd26292e5e17284b69727019c008841d25212d9e825905f25a12d4e079895696231bb44704afda082446a540c60315012a6e33b85da905720ac25449ed8b6a46ea4e8c6650f4127367ab82f91ef9258e799939f1e09005600a8a3300ce0194034806b13fa019c0328011001e258c0d1816d139a1f342c749cd807200dc4d249a98cca46624d2cecf2d123cf24b1c06700ca066c01c8037007a01ac2cc8563140a283c2a48fa31f623b342bd89631e75259e7d296631d9d258e0bb85171c95237626c8fd291071cc497848818d1209ca415c45f09e5207e1d491ee802b28a400a82ff0ddf275c14689b08be3273414689ec8ab71d0430191b485ff019c032806900d627f200ac2ff002a1e642f886ef045e0f343588011001e01a42ad82af055653e436a96d1101316140b646ef8f321f7a2f8c3cd045e5a5c8ed87de802b0bfc35883cd045e019401b800f002a00f403585f107120e343898a2d0f9e1eb43d588092da20aac26386ef09e6128c238480980ca01a43e783ab05b517c611782ff079a1f0451685f10fc30eac14b47678cd619cc4b145f18d620194009806900d61f3c1b182db0c560aac15388270be207aa377c065001e108a306c9cd134a0d0c54c455b80ca004400793a30847166c06242ff93a20bfc54d4413874e47ba207c5b511ba20d490743db8cca452a1b1c7352b4d0a5e11286871785078e02580470cba1944157405b87b6016c4418e87081d078621f958c834b1aec21d91c2819b01bc0399501213102ce876935703cd02065c0805587862d9a029d3b501ee0c52027c7910f2e0ec2006c2532591002e005819d1aad002e0ce800b0e22195c38985bb0b82014c066800d1b2a034c06c8d291b06020c676805710fe4f4429b810d04720e2c0f194db1b124f6c211839b172500360668d7101f2002c1b18d71001616ec2e080571a5203440408d8327a22d4c6bf887d16aa01fc6c983db1b3a013c02a80351b02)))) (q (q (ReplayFast.packedGroup 6 0x58f43e7862a8bcb14b43e785e48beb00444b98a1d13ae26c411086988bcb17d42eb838f002217f45148973143a275c2f289b08bfb27a465889c7051a298a207c40f150117d603485d70a5a0d8c008801300d60eac3e7862b03ce58f45148a17143a260c4d8895d0e4217f416f83430be9175e3e6852c8b6f00e401b91ec8aa31cac9a9454b8022019401d806904720acc0db82d51f8114b617f8a32881f18142fe8a8a85ff137c29684df05fe180c2a58a230022019403482d90d3a1ed43c58037007615444ae821d0566103c40f89d713620f447fc917d1f79103e1b18a170022019403482d90076260c0db840f073a3eea207c38f0f56103a2a8c4df05fe180c008806500d20b6434e803700761a1cb1a912504e60e3c4eb821b2b4226c22a5ca290e7e152c49288db0022019403482ff05b2180c1b184df0d3a00ec5118a170cc6181435f82b312ba16dcb1a91251306275c1c785f08a97154426f4475807600f4b5885d90cc25712193c0f720e10bfe17f8a2d08ea152c0338039006e00ec0348327071e08fc12185d70fa638d44c1835f05ea394a193c363142e152c1938983036e291401d806700ca068c7ac43278a960d8c50b866f0cf2137c10e869d00ce019401b803d00d201ac2eb83a90f5a275c1e087b913fa115419391e288eb152c23a838f0c060d8c2eb87d30c7208e40088067007200ec03493c1142e0d7c0db8fb905ea3b4a31cc475071e180c2eb89828be30b8495e447585fe28b42f884df0a96087434e878b0cf2103e1b18239002200dc01d803d2782260c50b866f036e103c7dd8e511f7e11543d6847523c517c626f854b0d3a180c2eb83a913ae3fe44d8454b85fe17c451686790c72152c4ae463989be17c417f8639145a175c4c18a2905c21cfc1c992bc8c730bfc3e98a2c8be30bfc2f88a2c8c070bfc51645f18be225743e986028c1b044c767460387560e3c4eb898309be0b8495e873f145117c61c784df0d3a0eb41d48959044256844ab45d78fa6567a2dbc01100ca01a41d682d92c69104e01d803d2cdd0bfe20982ff0e321c94391834714b90bfe26f89b124760bfa2a9c01100ca00dc01d80690d1208a416c82728827137c296841305fe16dc2a989b3139652dc94445538826154c48f82fe8b6f104c2a982ff0d1e56644dc45538e361c9453244138826019c032806900d6154c8f7838f0b6e1c944fe45b785fe1a3cacb89b08aa7154c2eb872705fe199401d95cf2296247c48789c513724104afc910d13861bb41f992a48aa70bfc51c85b71365104e17f8011082625dc4bc896f2512243c820855288270bfc20989e113561c9491d441385fe19941cd84128baf0bfc4bf89910b6f1c9448f44138782104a2a9cd0f12d915468a889b08a972f0c11489d68a5b0f1c4d8451d8d424ada209c22110c90bfe20982fe8a231c948e9450f8cee143a209c9b11446004420989728a1f00ec01e955a89bf00444b9441389be454449087e52512104c4f9803d0ba61c9401b84630cf6129436f879b26c21d9c1c796348827143c2098a668a1f4544288850f145114468a889210fca00f42e9942d0cd6285a287c923109650f226fc4df0e961c9400889731416260c1e382df0aa5137e26f80f70e961c940088039007625cc4eb83c7274241c4490838f2db9137e17183bd0e961c942a98a0a882703cc51443f18e4a19c492790dc852f43f4ae7402d82d6554a00ad08320820f0c26f4011852e00b400883f10826476c11282ff002a26c451189d7145a343c87e850e852f0fc400883ad052d143e2878037007633dc944838f293627ca1f8c02d00220bfc00a895d1362143c1f88a2d0ce614444eb91ef071e56bc49d45118e9618e21f8c95d002200b440f89d7072e00b400889b1103e275c1718015077a0bfc287895d1ff21bdc347869b140a0fc4511891d13ed143e3948725142e0d8c51643f1802a1a54347802d0fa62a2a1a3c03b007a1a042ed4327806e00f41f9809d118d0bf6335872507e64e3215cc68f0d7d004617f802d002a019c032803b007a01a403589830e5a004415c8a1706c6174c39885d90bb618445168a2305b6190c3258a1d07b60edc84842b992ba06dc17e8a2d064e1a1415c432785fe00b4032803b007a01ac4f983f30fa6283c27a88dd14450bf64ae81b70b6a0bfc00a839f23f6245c48a890f239e212c82689b10e5a1e2c3a582df0fea144c18042b985fe00b417e87d305710bf60db803900760e7408987ad1da90ae60328037007a01ac41584a28023260c17f802d002a019401c80370022003c009803b00d608948ed8a2305fa285c15c89f30d124e9c139838f05620c9c51687910fc200244b289d702e650945058a0f022627dc279816309ae3af2193c6630d1e00dc01e91fb122e236c36084d1094a117c23189f72276282a17ec03b007a220a15cd1db14460bfc01c803d07e60ae4516829702261eb477942b98b6a0bfc39680150f164464944884513ee24542fc85fb143a4dc44d88a050e964ec2016c0150be228a438d863d05fa00b44dc80f313c22e5c4c8905b073e06dc1a182df209100b617e85f10c7a19cc00a8a290e361cfc13d802d064e24ac28789ab0732087cb808917122a243c8e78839119241041f883470a3a26cc28889c70d1e1814986876b222a050c15c451da39e16d43c59299108a) (q (ReplayFast.packedGroup 6 0x134024854a803727e451785a50036276419c8986803719fc39a805d002e006c00e806307564264a4e96a90801152e281854a86730f0c8ac892120aa56a217dc3391282294c4c794b905f6120452542fb871e26dc390867f0e7e4dac1a182df05f6248a19cc33912661c84968892311921cfc2b9876d068624d22b9c48112850ce696889231192215c39f87610b4a017c026804900c215cc4d385a70a06175c2a2875d139e0d6c54883c9068650bc16f83390bc240322ebc7210a8e1db41a189ce8ae7284c2d292d11246232439f85b70bf246d42b989928b6f52e433f8735003600740308063248a551420081d104ce5aa22b9d1b5285e26ea2a9c3a92971152e3ab85448a5b017400b90988a43509c267451b988a43f4b8d45139c022ba2277c2910fcd137e26684c70cbd12de1d983b506f20c8607b8320896712cc2408c990a922c1a259cafb15f21534580447d829204b40998543285111d687b84cd2ab9106e25d80c9018a13cc276808d0d4e5582209c0df24fa031422f8290881f02142bd816c878301c4037862886c7003c35c86dd0c450d763bb877f27d90d1e219843b20550cd6018802f1c65014e0a8805285ff003cb6785c684ff198c3a1854d25c1088656e8ae70d222b5c22b84d50cce09fc576878b28a648a45728925111a236c1a3875505fe1ab45588221214e411c19a8ae2868f2b9c56b866709aa1a445769229124a236c35e85f91112115c57487d7244a2b8ca28924484ff2b9c56e834704fe2b821a3cadd15c222fc4278ada84ff199c13f422195622b44110878f15ce2b5c33384d508ae1a442568aed07aa48a41e089250c8213ac70343358cce135422b87310d220cd4576878b28a648a4572892512421d5417f8889111a236c3f286430ca62094853847d05620acc3208097154a1b9413a83ab071e33dc57543358cce1f345708aeb23322b6a13fc88d04fe243457242ff8d22236c44684d51c1109fe26c888d11b651e497384570d2212c213ec28505063fb213bcea11d360a0475542478cd2087415982468183003c387919b22c502ee06880d51c61025609e813b202101ae07b82e9064501a611880c10129019e29086e70a35019643691911166246c2b986310f4100f611782a680773a0c7b182831ed900e633b86152b0900de06984af0175004e1968de48023190c3298276801f09f4007801112e6275c01c835d006e0bfc008801300d2079c01e827f146625cc4d882e3077200ec19f8859143a1e0cb1e403b807a00444b9800f007326c43018037007200ec18d838f251641ca01ec27d13ad00de13e800f01ee00440328037002600ec01e806900ce25bc4f39411068e1764979867703ce26ac4ed895905aa27a4159806b13d61844611809d03ba395a035c27d0022019c4b7803d001e279c97989590076504433b89e905661a4c07b85d90bf2180c38d911480cf003c01e806725e6285a033c00f007600f40339411142d019e4ae83630c060e6420986030732137c008801300d2079c20d88e700ce01ac1dc90732322246c3ce871b066a2a0a035c9c30cee271a033c00f01ee0bfc033806500d201ac35a869305661afc23a85f9150e2a0cb1e840e8837180c82a87e520e61e7438d89ca8827003c13e80f7007600f450b85d90cee18442fa8a2286c7180c007803b007a1984a088766866b00ec01e800f01ee17642fc94110cee180c374871b106e32c4435861111a6271c8fe8a8a84fb09f400780f7007200ec838801105ca12dc1d3897312ba0acc13fc5d7144509f6007806500ce03dc01c803b20e2066400883a7278225cc4d8893b078a3dc41ba85b6837b3a441418f6a801f0d8c008801300d206f4296800f04fe17e413e8a95148e104c54285fb0bca2a3a13ec00f13e609f44ae801112e6260c13f85f90826152c41d8a1684ff06f451184df001e260c1b18693145a27cc393866504fa25741cf82b3066909f6008806500d206f416c83630aa6106a007c51313ee137c2a586030cce260c3c487270f361354333869f08ae019403581bd0a2611cc277852d001e0044063801300d2245c487888d11b61b0435e85f904fe12cc69b840b2e1e0d1413e81e91d3109fe26a86670022004c034827f05065c3c0f38dbe8a270bfc2898a328a9706f451145138b3a260c30187270f1206f42cd8a23140a282c4d884ff05be1d44ae8450f831e3bfa20dc3b12c6906f60de8982872b19f486141bd85fe28cc03480670bae0d7c0088065002601ac30187890e4e25cc514854b0bf206f450b850f13fa07a450e89b10e8200e401e82df0686106c0ee8fe30a263b7a0deca290a9617e42e1839513ae1b6c36785fd12ba501c0de45fd806e00ec8fc454b8c56285c31c8011002601a42a585fd1439152e0088973002601a42ee81e90a9518e60088973002601a43ac81e9143a152e4d883430a950e56335801112e60e540088973077e24ea315c03b007a1bba301c363145917f60f391d08baf0bfc3e88a328a9707747db43638bae14b41b1801100ca00dc01d80690f9a1f3cacf82d904de01a4035862b002225cc50b898312ba28a451186050a95175e2968363002201a403585d7075a4f043e687cf0f5a18ac4b98a1712ba28a4511860505663ffa2fac01112e6257415985f48bcb079cb1e45d78bae14b41b18011002601a403581e70bca) (ReplayFast.packedGroup 6 0x204a374c5490dd200d40188066881b283401888ed14121034518917b1246225c4ab451f8ce22552206c74d0b3627d420689fb0e4a13e484293370a3d255e4fd8725169123b65068031129e27ec3928b491126225c8b0891524ce23b24aac7a1129f0e841cd83a31302275439b895a929b1c9449b92a32b9d250e30a932a926b02140b5491b84220d52407c033006224d21edc38f006a01fc1d0839b074624b44fd8a09130227544ad87250f2a0b94b0c961b22ba0edc0b38699123607143a987e714620f5c1ed95b114411ba6a3488928b9b19ac2e691fa830b00bc01881630dd2203c0c245cb8cc6172a451c8a32afd250687095f483bb0f1c0ee493b806600d419d433d87360cf22e5c033006a17ec2e5439182be0e42409c4d908f5203e40984fb112e147a374c6e90dce00bc0188163030a53cc407493789f6147a49ac8971096147c37a83008b9b35cc2e6492b8f8259aa48fc02f006a58922e6c033006a1c8c2e643dd831604ec196812727de42ea007c00f07b9246e007927a921b003c8404903801e4092292c00f0a4923f60078ee291f7003cb1d48f5801e5a92475c00f2e392376007966891a3003cb4848c9801e56fa463c00f2b7522fe00795668c5f003c31746b9801e1ae244ec00f2911226e00794369107003ca38486d801e4732435c00f267d2196007938490b3003c90e463b801e18ea42bc00f243d213e007921a908b003c893483b801e23d241bc00f2335067e007819e9067003c8624825801e42ca40fc00f22611fd6007914c8fcf003c89945e7801e44ba015c00f005501e6007807883bb07742f347e184ea08ac114816a8faf1a8cb5047bf8f265bca387c00f0e1e0bb417582290a49179e2f388d111391ee638887070e1a1bfca56476d801e11348c941278276049a1b6c78906d91dae17293188cdb19b4b4147698e52495a3b3c85317f51d4639390968e871c9491a47198d4a1c6237bc65b0ded1a4e38680528c031e5c822405587960152235c44f0c010e461c8869280d311ac03447418a0a4da239dc0f725e91ce607b92da863b03dc18e432381ee0c8a18fc0f7063d1cae07b873a8b9f03dc2e746f38f1e1bca390c0f71acd1c6eab590b88e33117cb4f46f78c964a12377c0f72b811a76a7490be8d3303dca7846938e56543231ec74920c5112e39c844a86cb012c1b2463981ee510a315c3191065180e2e885fd87c6532a1cccaeb15a20e6455245d797b233e45ab93df1a1915ce1d183a1163514b635284e10cf6118c3ca85890b2e5b0c25083ed00fe509c69684cf21ea52bc44f80a729710dae34290c083431cb49d6402d801e5b3c8af401b808e013400d81a10b4611a426786a5005a289219ec15f06d500b6509833d003628d40d0804d008e168c234802d003a018c2b9917b1242249c3f287e92b9e175c250852d14e64e5c53445d7946a06842b9917b124e1fa49ae8a3d272e28ea2b9c01b009a011c0d085a308d2133c3558a1e8a5b14b439a8404867b006c51a81a1009a011c2d18469099e1aac38c86e3067a29ec4708921124e1f943f48573152214b49ae8a408ae73114530433d8dd2006c51a81a1009a011c2d1893d08d255fc2b98a6f12f61efc1e5892310ae0cf44e045738dc628d40d088e1124e1fa42b985d726ba28f22ebc6e3146a238449087e50e3206842968a73188a29622b9c6e3146a238449387e900be01740cd804d00923ea478685270b5914b600d804d008e06842d18469005a129c51a893d2afe017c02e8019002e5b9c29683ab033605ac1ea85d70ae506860d0893c8beb1cbc3d941a18036165c0d045e5a23647fca1f41a180be017402380490336480c902402d8c861924267401b80362954016801b009a179453f8a5509ae2a5c28e8a930b4a012c02385a703420ce47568e9b0f02178475945e58036295402f804700c62a74536856909020684758401b8036017c02e80470336068474742fb8df21bfc2a2402d808e0bea00dc01b003a018c4a08a51005a294c2f28403146e017c02e819b29f639347d6847788ee3e922f2c5a5003a018c2318685279500b68c685f48037006c01685e51282263c2fa89210fca292c1d093608beb4dac4db45e58bea1794509802d0036169402385a705f6140c2dd804d09ae17f44c589a120d259144c9815b133a1c943a3917b12421f9499989552db606544b545fd89ae01343018a432c8a17f452046038a061a04b549069012e056c1d092c5264517d6509802d0036017c0268019126604744a185a70bea135c4a59645129217f68bd9253124117d649981131de91796509804709a60bee75781a180be017402681a0805b284c2d2804b00920bec01685e5128224dc2698f291fde169c49a80f3065e25348078785067106860d092c2805b0bec2d28019002e179449f84630059179617d85b68baf0f241e189ac8b6f017c02e8019002e011c024819b02d6481217dc01b05ca03dc3cc85bb0b4a1e542d390d906721f6200dc01b05f628ba2a5c3d324110bee2d2805f00ba006400b867f0aa6331c0cd909902d65aa4aa982fb0032005c0b583d303c6152c2b9894d126e03cc49a4573808e01244b1454ba496015449842fb8cfe52e407b85bb003a169c3ab85c70612112a00dc5a505f6006c4a7894d0b4e013402485030eae15143c085b68037006ca5c8a2e8673))) (q (ReplayFast.packedGroup 6 0xacc5ba4111887a0442098c34f0261280e14082851cd127f607384f493f7150409a43dd81f20f724fcc3b706560a945b049f786822e021fbc67b07ed1a0e34189f58e6241b24f9c035250d05560aa94328c9f1e4c32786470f221f643ed87810dc127c63c993e693d70c34aa249e98c8a195425249e79c9605ec79d49e581ee0c3438b41f993ca07e410181f51fcd07e64f28fd903f23fca4f2c1f7040a08047ef47b98a7a1ee2481c14b1205278e24a888a93c308240f3401382720cb40098349a7de0d224eec4fb03bd276e3ae854493af3a1479881891e0527560bc817b1c6526ae8f28ec49157258c0c6818b1cdd001614180048de32b9c5708ab115b2135c4d546e58a9a22ac821469f8ce608743c4845b0d3e1b9432088b1122e485437393328dcb1bc437294868963115425849cf860e42d24e5cb3f0a922d0223cc66711b6222423c91b10d79271e396938a938b179c88840c18e2603023f5d361121e45843f548e781ee5bc21acc78d09b2116436088e7226a489c1ac425784ae270e0d481d0937f05040a18ec2937b195432684ce9377022c04882aa9373218426595d6936f113c9f8474581ee4baa106d0a5041a1d124dacbf1068632c24d9d71b26822d224d8c54920fa5c6a484c54912125c6a4ccc021133126b60d781ea93573a2c7b382831ee9269e3a587470e92300a4d1c1771d8d268606f8078933f0cb4680499d82be0584619425f82be097a4cdc45f0d56133a4ccc01f05dd265e00a8995917216b2379c09d0cd2087c22c965102c61ade45888b5111220e48c8847f2c521adc379499385be1d2cb714991a0ae342a4c7c04b041a01e24c6d35102c206060c088b4931706ac0eb49899c8e3e240be8ec6930f2e3c26a8b88848b09142e2c5c51665260e325864316b926064c08b5907962b024c0c3c707922aaa4bfc035006600bc72a481b824a206a4bccf9f0b8a3e524bbcf7f1eb60bdc763497382c6077a0b9d147239605ca4b7c07700e6158a4b6c5c5086e4f924b5cc870639259607b82e50752555a4aec6310dce15b2424c72d1091256e7e6900105ee3bb22bfc57f02d9256617381d292af140c3df495581ee0ea48b7490d88da24324a7c5af12221e824a6d5551a1d24ee1f780f700e6084418a831e86ab01b41aa49378bf6200a496c0fd02d9247e22c84d911d9241e240923c91f741ec91848ed82c246542b848ad82fa390a445c07525f120fe10982190641204e33384d928d9203e2e98ca6852f0a5cb8d4001847e03440fd82850576000441f4807842a08441374745863a0b9c0f345599a5a54fa095c041025610bc923452b827a10bc293855884ff2dd42958b6d0c6609fc4728afd170114ae5ba852b0e8a2dca3acc59d16e114ae2cb859b16e22e042a68cb684ff2dd413f8b7116de14ac2cc8b728e8b2dbc295cb750d6a14aa2adcb710b3a2db2295cb7b0a9e1d142ad852b29062db23a2c8ad120d14ae5bc87610e8a2dec3ef854f09f61d645b5852b21ba51045bb47598ec21f743ac86af0f261f7c2a786852182201c5b89703117a16b2403d145083a06b4ad247458e8a2d823ffc75711f50d06925834116c11ef62dd87310e2d077e950862c834b18b43dd87bd11664dfa05bc6832b09001e10181a4800b07d440387ff016e001400381de8f370544a19474d845e0aa2371c20f063918b649387bb124e342c371862d26ed1b8e493891926f918b649387bd0f3618b437189270d361eec46087490e991e6e371892722922304608462d8dc618b21b7c2e302c60dba316c9272712246431646e3924e23043e9938917e518b63dd87bd11821b8c316879b18251d36603891d17f11ba69bc8c248bd75b5479e45cd8f221a8433c865e817341ac05c45cb889e13d228fc5eb21251036159960287b71e346f7433b88c20faa19ac0ad015e007c9ba424d8d021e5c32f9111046a2c9c01541858eea014a066ca1b144e0934515888b019a28241268a2b081a280c19a838f13f606144ea83a913021cb440788af26a224e219ac757125a1f34518917b124a248c49091cf112e44d42e58a1513f624dc9a7872d02b6058c4c088fb13a903361268a2b019a28342c489f10fa61ba4510424d819a1034501824d0ad60cec510851f13e20f6c19a85cd14290cd63ca8757006a01fc01787310ba600e42e3849b033a391419a83092cd5147e49d8671142a147c48f859713e90cee01a803306762854332802f006227ec4a7942d123220540c3424d941209343a68a20849b204c50440cd941a0334504824d14561d3451088138fa228c43a392b113f51d364a689fa849b1f4c510824d13e21ba63a6888520821ba2126c02f00661a142fa87cd071e28c48bd89251246248441c8897226a27ec49b84fb0e5a15b44c0863f0c62331c12640cd881a280c3ab803500fe140c2cb88ed14561cbc3e985c705ba033423190690f9a5b9caed815b14620e3c49c94d913a903364fa8a0d1442135c0178033006227c427588131faa399477a8a1503560c34a5c8267019a074228fc889122e147a476c033006a1664518917b0676248450a87e513f6253c9b046e98f9a45ec518440d881a1ba2445c7d314411ba63748a149027172c445874c8dd324ec51587d314421f342e5920114611036506840d14561ba43e68a308dd31ba44fd424d849a256a3a6c02f006a) (q (ReplayFast.packedGroup 6 0x240c1328a510f9222aa074c15510ba02a401188cd0112254c9fe920b0d6a21dc3c280b70f261f243e284cf08e203a40a58a9488e30c7c18d871304d503a60aa885d015202244a986b510ee008c46687c5099e1f243c096370d0600849fe920b12de1df43c280b70f26529c0748bce800b0cbc0024155816e1ad43e487c505ae25bc3c287cd02aa191438986570caa568c5a081bf06ca0c7c0a8876d094a217441b415585ae1e4c0c282d70f9a217405b920b02aa163c2bd89aa82ab21749058afd016f1ad405b85bd02aa11c4130885d05ae25bc3c2920b10b627e63e4844d281221dc24b84c329f234f46e28e0b1be60a1c4fc41558f02055241bd20b0acd11c605b885d0012568c32a86450d6a482c23885678b2a3662238ca9d0951104642e920b0d6a21dc12a43e588222ba217cc041141d06bead5816f074e07520bac04500823c1a0aac4510ace18a205bc85d05ae1dd43be80b702aa096413693fd0f264fb43e282690cbe56e41bc95e482ab1e4c16b80b70efa1dd49f6878110ba1ad43e487c502aa089417c924102ea4d5c15796cb280a0d942f395dd035d0be63c993ed0b364e8c9ab8263232d05d63c9822510ba25bc9209357055e098cab5865f07ca1614238802903d505563e282d70efa1dd43c980b727da25bc3c0885d0d6a0b6417c86892ad605542cd914302e90556344896f05ae21743c9931f106e1a0c0aa84a4906f1a243c988e30e2e0de413442f990ba0b5c90587cd0f021ad443b896f05b209562ca81e882ab4fb42c282f92bba095205bc7c505ae1e4c41b87c910ba055412c879304da197c69682d724161e0413380b704c225bc3e687750f0a28dc54282a700a626b45ab4a85979222ac542859b08be2e3a542c5a108c602a241bc14b026105563e282d702aa1f3442e86b5106e1a245428a9d953a163a5e8c0252bb92a76231859b263e1292542ca85094520de16b87cd0b2a20da525c26323d120de3c982d70f021e143ba87cd0f92217435a8877106e25bc029920b16ae07a4131825105b2197c51b820910e60aba51bd297146d20de42e825b241607a212ac8e714b907a65258fac82ab0b5c3c0885d0efa1f340aa84490f262f442b1805f0296095405b94af068a5514014896f08c250140f486890d6a0b643e488370b1e123c2cd909f11561bc241bc96f10ba0b6454e931f098622ac7bc827d156109563c9825507c2101499583b1106e1f249724bd188925acc20080b707c209525e7c9530d6a04c454a4bc38af235e24eacecb02fa39224d5c9ab13aa5af475c4bbb95a20e6c5754bb995860e4c56849a1842e26825d7c39315852eb6726817b1e792e5e7868f9d03163cf213ec27d04ed2e4e455893c94a30c6c5618a4b14a12e3e5718ad715ba2b7c68a8aea971753944de4b8985020a1473f4b8595ca17ec5714b8387260e846144b5d81460294aa34b5786422d5a104c20913592d6608c8b57a5ca0ec25a9ce4902f63ce25a4c25304ca197a5a0c6450cae09d259fd54701512c9e7b786bb1f192c1e32493109603190cb864afd9d9e58847264af99f263b440be8e4e87cb4a5c1f242698f264fb4b89425584aa09a2560c22525990f963c9963d068a0f942f74a9d8d12129a54cc08f01952a5645582209523085cae44a8f878647220d7c1af0e2d257e4af8b3895032f8426c8bea905f3c6c80083371fc109ae135954285f31924417400194b23dec7af8a811f263a4417c8000939b1e0454842f3939a3afc76182f31d8929465288a951dde0bdc7e74a51952a0bd41798ed881d316f40748a8f1b5637fc6f48a511c412a567e38ee905f2400a549c045008600fc74b444388863842548c45122d92976a53929f14b9283e0228a0e827304e475a813b1d852a3e35a8bbb09ae2ee2534ca6919de328a518ca3101b203547244a8b806200cc0178e34950f2ac41598aa4950b11344154a83ab1e515c599424580fe09bc68e8dcb1bb609146d04a819f3e1aec7cc4a7f89ae136461d442d88be133a1a3c42d068d291652281fd040a3f5a53bc32d066e3f92539c32d066e3d8a537c64b261d07d610081f51ec529b62df91e094d318146554a6783163cc2525cf790d763ed2523c041148d258e0208a4a9157258c4558e79031e3bda52cca591d9529961958efc944f28745134a6386e21c5a530c1fb04023d5a50ec0d9143929762e0871694b33b0435d8ed0883f3db435d8f8687cb0f9420f4a5185e62eb42fd8bae949701140218f14948f010c01f8e70948b3f2c0ff90129477010451d497992f23d6a521c04b041201e24e6c9cd05ea0bdc7ac4a4185ea0bdc7884a3d807e39da51dc03f1cdd04461028110827304fc09c8f009343011c4d04a398f021f7a51bd0c906890a7e85e829f079d28ce1078215063528c672080d71ee9033e74080cf1c8128b651680d701a638aa516ce49019e3a2a515c5e1171528a602380db00f1289e76b8b4b1d3d288e56883bd15d928861078215064108861108ad8905720ac27a495f85662df205fc0bf01dd233e4ba82b312bd17de35685f680cb019446744d589aa315242fc20110be0aea4c3c6b51706261c5c24a1d81a23a2a50bc42d207128564d690930645284e1208b32941f00fc73a45c584821712506c0d101aa38aa505c7850fbd28260a081391e1528162e086450e264cec190434f9662) (ReplayFast.packedGroup 6 0x6bc35a9325035e1ad4a82474190b22812387c7130e1d16e61dd85b8881b19a4206429d811a0a720aac64d02a917362de85cc8d271c1c349446788ce1d0231dc37f0c7503d601880f4800f0364003469d8f2a2372327c0f7118d18be3cb862e8c8f283c902450f9ee2143c740436987860da20d7c785035e191c327875700a6157c5ef8dd88c8f1ad4323855d0eae06bc2af8bdf287627f427a806f0d3a1f6c3c98bd31b320c5234ec79100a61eac34e85c10b76002499d8a828c8f06bc35a855d0c8e039ca048bf917e5191e0d7855f17be15743234c038b3217fa600ca8f17ed283e2978a0597a205ba4c8d1d5076912663a3912c835f157c5ef81af11c50efe0b789a48103020402a83bf185506be0d78489833a36620d7c6b50aba06bc4fe84992812122407389910fb61e4c35788e693231ad42ae81af281227f424c848901ce1e4426088e79a5a283a0d7c55f17be157435a899117fa239c32285bb0e26568c43b8321105613ac0378597035e2812473cbfd13221ad45e9855f17be1d5c2ae8c010752239c0b7859709d530065fe86b513221f6c2cc91d502dd239e0b887ab075258cc0b7850308c6239caa284a897e716743ed4991833a1ad40278bfd132213ac6cc859702de1ad41bc8bd321b126465fe86b517a6013c3ab8bf327da14bc86c8bd124b90da64c8836897fb06744d24bfb808a00fc7564bf982a24ed41d6876491ef011447b46598f22014a323c77d02a24ed408d8319004e551443b81850c8e19642544bf3ab4621da5efc7812a4d1d9e64c8767262502e67478ecf1e1a393405c88f897b31ad43ee4bd78eb61d5c3ee4bd38f4e1df43ef4bd18f2e4d1a5e7ce4704823d6a5d6c32d06563c5a5d0c2831cb1283e507909894c329847aa81fd1ed90a7614e90c6971f4fa45e4895310fe117c83b4b5d9e5a3cfc35d8f38883f107c7c042c3858a0b0c03c4b59847e090c71f4a7f86fe0f4a26aca7f09a92d5eabc8afc88ef11dc7264b278cc619a45994837906e0762506c3b30762099c1904157941a055c18f4a0d863e49e419140cf941a033a54ec39707362cea54ac9c30cbd2a16175802a94a30f8c28641ad835a079a51bc463260d283e34482590cbd1d3e22f957e86db1d3c392836c8c6b18d46b84a0ba89234a2290c5212a2622fa26ac4d5188528067488f3f03123c3a4fccbad1f2126ee10892a69283047407f8b588f37131c500476d95b62bac1f88ade8d3b0544b1b8409257e009c3de830b0239110e130960688233cb474081891dfd09f67848e8b03123ce213bcad709b22b82074c27d04ee03a47fd4309ad2e0eca12ac309254d000600081510f3627e205dc7391281000612a82d70efa000442e86b512de0b6c9058411141628e43b680bb0f821f242cd86af0f2605bc89595ab0b1e552c221844d09ea2bf425b837b03a61a74b384443ab5644ac6ec93ed02da4e8c3fa89bb099e079c221499f9e1a063c74749599f323c240c58f3887f33dc40c58f2c81771f2412a859b0d5e12b400087930d6a0674208885d0b1e25bc50582db13f2130c1fc844d09ea3de47ce80bb093242649648958817704e47c280bb1c6e481c4cf8f3c93f30954000885d0d6a25bc16d84111472166c2c788e3833a07a2427d18b286905f67b78e4102fa3b023cdc44d0ac510463e682d6800b04ec0024255882249fc12a841105ae1f343be87850f8a1f0400086b510ba4c7c4b7954b299e128c3cd95a311c61ce413483b30d0220da3cdc3b510ba552c9058afc84ab0b5c3e680010f02217435a896f05b64c7c905825488230b5c3e6877d0f021ad442e931f0f8a1f043e480010f26104442781510f360614481c11b29da27a2427c85d0d6a25bc16d884f01920314011802104624c6c153834503d5213e42e920b0eda1e4c481858f0aee4c2c4279099093e021c4accd2d2d2e0ecc6da484f9356213cb4a83b29207217490586b512de0b6c3c985a120d2457c28490ab263622ac1a2926b150e3de2208c85d00020b5c3e686b512de0b6c3c0841091ef0104793487d8c8a195425048778c8a195425448378a420c7a378cb271f2514864ac831a86cf0dd41d941558cae0d9a074c2871fb9000600082d6816f1e4caf4400182aa03a405280b70f261e043c2896f241600049da953d030a1c4c18e825d10b500060aa80e90eda25bc05b80010f921abc3be87810f26117c9f580a50f9a1dd43c286b50b36163c29084c310ee27e441b86f090ef1e4c12990fb219a53e415746f1a41617ba290c45f16ba568ca5785208bdf3e4476781791e79000605b87c90d6a055407487850eea1df44b7876d0f8a21dc9d980a5263e482c3e687810f2636d437883452c7a28dc48185ef280a09ac5e488ab17762c9c0004877814a490441b865729f223dc15790fa906f1a243c9826927da52844e246f1a7d2029490586b51b6a4c7c4b78793106e508486790ab1156094c35a93570de120de35a879303d2094c87d82af10fa08240f5940517422f4438b4221917e0c7a074c2d70f92055442e80e924161e040a8879b0d0617a43e682210b3652a45c789531155088642e80e902a21f240aa920b0bd21ad4a54822127d222aa2f7c25304ca17ba3b6c06300be158a074c6b510ba21dc4b787cd0f0a1e040aa80b70f26482c2ca93fd12a602a404480e90b7a1aa41a28d2d04d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f4463643f18b3200521b0c0150fa206bc1c78c2515ce32cc645816509f643c200ac3610fa600541f885470932319c3ab85030e7231c45d289110b59126600a8c7315b630646ac8c70802b0d843e9801480cf2f3c7b84015802a0fc41c78c9d19362b8439280671886165c3388c550f3a243c1d2d04126622faa033c01515c2326c64e83f10a060d843ab838f0a8e118c1d28c1f0e7246dc5d583b516ea56e408983cb0d4232548a489231242225c3f2806723f60fb42e98c92874b0f0c829401589320fc428183610eae0e3c2a383a50a32165c00a86470e721e545da8595033a014c30640158b564d844878919002a1fa460b9075182916ae6148c5f1896134c2d480151171146624c836107e20e942818757071e118c37485190e7246dc1da95b90d4216ac9b0890f20824d948bd8b788b570fc43ab85030e721e54029819d08c60d848db8bb516fe044c1e58ec70efa16aa28cc38f0a8e1464323d2d926c114661c78c2918be0ecc84796db16fd0e961c7854715d64d8448c87e9074a2b5c2cb904b15b10e969b0890f2082151c33d83a522f613444158ae489330fc41b0838f19761c9428c8c4d0b2e126228cc75707e2140c17e8739176e0d84576879508c619ec374819d00a60ed48db8c610452044c5c08ecf016a14d4a678e671d6a3ae49f492330192062c25282731d8e236439885aa8933318433884d30f3a245c444866d101e518a1f8c36107e212643e98c65071e31c44c68c4f123a1ba46358849187912661b087d306c20fc424c838f15be323c9b0890f20824dac5f4449986c20fc41c785190fd6191c3d0891d0dd232b424c8c4a8c8f47d4459892726622fd228ccaeb0eda191c37487a087e331cc1c787d31922151c65d83f10e4a144428c866b101f0fb4407476d8eda2b5a3d0cc5f0fd62b6217ec3610a8e0bf21f8ccbb192231841f886e918991e7e3d0895d0f3d2636632864718e12446488932289331a5424c4849a21e45ea415c6a10c261b82374c7810d5319ecb70465986a201e228cc4fb241a47d217ecc2b146a1d5c1c783b1076632ec4a18ca723f6243c84182fd0f2a140c4868bf72b6241cc5c042fd921e458448a889718e632ec392858f192213ec17e8e230a32313463083ed07ed191e89b91390f3d183e820906686c31d5c0d787db0f5a19643078361033a31b430686e88c1f06bc1c78547196a17fe6128c97132e2b9a1b6c1af06da32d22b4c38f18da30945738c470786057c12f951b166e044c1d68bb08a6731b46458ae708922ec21b6cc6d184a322c5f883bd06d914be3088682894f06bc65a4449822626321f0cac515ea212458543a5a45a4d821b6c4fb12e50abe3358b3284ab008477241af8d6a06bc12a82af0c1e00242b442af84aa06bc15787ad291e3662157c6b504aa16ec0d785bd0aba485c157807f07da4ce42ff836d088616547148e1f1a4a38548d5436d80fe0fb432a864518061282157c1af0d6a1134a5d859d28761ad40d7844d2976095407684d100fe0fb432686550cae16ec32285bd0562051434785ff0012302c1698b2714861eb4360882b11ca211ca52887f2082007c15783b7221a45248df874b06cb18d4565425584aa167435a87dd04aa2b242cb81af291e0db43c887570e5e014c1b284430a5e28144d24365959209541b68a83035e1ad4342962f0a62098443f874f05a5095656482550b3214cc1b68791035e1ad4029948f06ca110c1d2856907560efa1d2c36d0f9a09521b2c6b5035e0db412a8ac90b321e445418685074a2c4ca0a84a709462f4c3e687c907c215a41b2834b0d52448a12acac9150606bc35a948f04aa098c130825b1472129c2518bd30fba1e041f084492a8909560d78a8306da1e4456486b50ad215743d587810e5e436412a91070c8e523c51c4255841e0952564c7ad06d9298e14c83d4947313547d646478c8e52945898023069658123fbd2130521051e0a38c9c8c8f2c24253436d86da1ad45f945ab809e298c1d8436d8d6a283c0d7948f0d6a151c2c78bd30fb61f7c51c87930eb615742af80530a5e14d429887c90f8a4364502834505ba0db432380470fee43dc161830886db163c158838f06da26943308b12874b1ac42d58b4e86db2c0c1d2836d09ae2bec587436d95e20db457b42098d6208bc10482ae86db2bbc564836d15e52c0e346869115e50e966028b03180a2bdc58683a5161d15a631190cb230615a2584c4612ca52bee584851115f52a0ea1d86b5035e1134a5d940f08be301c3428c0b15061e44076852f0a6613042cb8a0500a6239c3d689a4851f0a3c14c865e9817188c83b9390980f1ad40d7844d17e652ea602c6652a2a2742541c72f0ad106be54181ae980716642c747af8f5e533a4cdc41d133527de1a0948d13ed23e60d8802a825323e409480f91d712fe67448f0703123cda5efc7ad0b292a0e3d68c030b1d283e2cc87da90ef01fc1f6940910ee13aa4fec6812c5d238e08193a4918f32644298c668c53140c83441af8c5206bc35a87dd0b7a16ec310859d264a3762314c629035e1ad42cc87dc8c53238c4638451035e1ad4a93964b00e6017c35486288e8332644298afa8d531aa43c9875b00a6432c0ce86b517a61f7c3d589fd134a56acab5874093fb34b4b0688e72146122c2ed48e3835e2f62463c8c711c523768ef88aa918f) (ReplayFast.packedGroup 6 0x83c39447eb88c611a4275478f8ef61dcc38b476d81ce4ff2304c0710c111ca65f88c37162910c621890328223050c088467382763c2a336c9a70f75145685894a4855f1a9c34e41c383860c720e3c673055d06b610581ac837f324c63383f3188502066cc80808353145404281be810302040d481c718ee321464e8c670e924bf42fa87d30d0a325c621868f2259071e0d48081038e207c3948c6725fa17d434291b315fa2e6c33647299de21cbc463466d98ee310c5988ae117d602740928e3a838f06a404094b9118e1f4c63b8c1f193a325c6498c6709f21d240e381472219071e39485b50f1e248c47982e317d506a62d181a9103e02040e38c631f62153c63f85f50d0e1a148d98b2d23ee30fa0e3c0810352207c0b394b9038e126432586870d0a46cc57e94a9101a046c39080750052220c39c853301ee421c8b741c78fa6071a299cf0d1f52149c7d845138d1e23ba04ac09518c6153c63f447ba79e0e5c58d425f8a9e2d9a120c2411eb106a604081a9093252e412f8c7d18362b7463c8c830d1e0f0c6318d0b124a473c44488db08f512662fa87dc88f71a1c3428b2d187e0fcc26c946b110e090423d425f835202043ee85f50d0e1a147d88549183230f456d8c7316560f0c12f427784ee2b9a107c499184906a604087d30352071e04a8fb083531f4c63f929b18c502562a6854918dd02063ed85a3010202540d48533103e059c5708c7717d604d4b4241a98b4619b404a40bf838e00e204ac0810a26327460f8ae107860f4c80e40819f221fac04085a30ae60b9440f8795110616142d386a50e72203c3ec81a90eee1d843aa876d22aa03348498095017e1b54aaf820f11ea133ca5090f5267502fe35286e10d52192c8d990df07ae09ec05f82a91ef23ed47d6882711ee001a04ac0951e19203e3f585a30b4e1a94040880f0fb119661a98658901f15cc441881f2b021ce42c286df0db21b4c3bb88f5013e1db485280e916320e8c5bf45738ae62cec1ce8bb48fd702043d0cf910f3b2a7459083a318511db6b3e831c8dd30a9411b44e989d2139c03c469780ea4fca0d4c7830d861b3c30a831d0cbe06a464340818b460204336d1570b4d07fe0ff896c8c8f089c01540818b461e542d384692b620f547d88f9d01022b6c2a48adc8bff152494645ab8f2a45a22d4c1c507dd15a69c8926c8a67326c1d18b308a331b248664513983e0e6c64d42c38d920b0a146cb1715aa2b3c1468b048a2319f48a744ab956a2ab41468aae8953195c32285bd0b8207bc8498deb02a90bfe17f8cb0894f30940b18c8a850f3e7474782871ed1106ea6e841a88a32b1c2898ad088370c94b22909287e332e460e8be901e632321f0c3e105020a1471643e1974238ba1dfca031dc20a0c73543618d0252721a5c67b0cba08d453784a909d2426217fd2bb18d90bf6070841a85973314161c6d30cbd09460c6818f1df5016e228844d0dc100b60a896d2803b2f8c1a18ba2802b157400a801d005a016c2cc85970f5a1f4c43b801a805b007400a81af071e151c02d82510fa600b42cc85ff0289016e00e80150abe15743c087850f9a067403f80351b3a361421b82050a6a14c42d2800b2a06355c6c984ad0276016a128c7ad003b005403f85bb0b7a0e3c128801d058629f452d8a7914f61c9433583f30f3a28fc48791752082293c288869714ea16644a28145211a2702161c2cb003a09442ae801529d2193432a86570e26191437e855f0eae163c2ca87810f0a067417e82ff0a6a165c161933906c21b7c167949712060c82161c5950c9a1914370849709d233d4438801f018a18d4570401d8aba00542de85bf003a06742cb842105861e0402585bd103a287a161c015003a0d2c128855d0abe00b43c082c28697005400e819d06960124023857b06db18d449e434b8b2a0054128801d0b3205142ae94e90c9a195432b87130c8a16f437e855f0eae0e3c2a387810f0a0bf417f8597071a0edc1a585a909a21b844f4933906c20b3ca4b876506410d2e45d88b90fca41048bd905922b2337217ec3b307620f84370849709d209cc0e580788597122400a42c38c9a19141f086e128763662128ca0f003b00542c78488802b0b0c3e982c3059600542af87570aba0bf4281873906c201742cc801d0b2e006c27686cd20d20dec45b401d8aba157c00a82c30eae0b2c17e85030e720d8400b80a7003a16541da84630f2e094412d95b9292200e41a584aa86c30b3c1da42fd85861f442c782cb058600542af855d0b4a1a948ea83b504c60b3c86184b900350b0e16580150eae0b0c39783ab05a60bf428185c717a20dc42cb87ad11a10bf61f882ca8587283c1658797002a157c3ab855d035e0e3c2a382fd04c20e9c029858f291e1f6c4d292032d16167416190f706c23a3c0c785351e190bf64c882cb85961f341658793002a1d5c029948f076609842cc858f077d0b2e1b687d306da00542af855d071e0bf41d982c7094d0b2616482cb00f1129e12d82cf007228bc4ec897522fe28621f0c3b3059f0b34167807886db06bc3ab801507c21cbca47836d0b8e32d416e8c2515ce15a494983c30b123e7224cc3bd17e10f860d78c6d071e06bc6598725094e30947758bf086c30f8457f4015802a1f4400a859906c20fc60d791d5071e14ca1b0c0150f9a00540d783f106c2)) (q (ReplayFast.packedGroup 6 0x29a64d58d4f0bdd0d1e1a38b4b14d12d4e5a98f6e9687011401f800316862f147364a17887610e450b4673905619cc7c14c8d80da496263fc20103f63f0a554c0fd12692a9e0d7800093cf279c7c74aa38d461a942d24aa195462aa455080f3154d270e4e1910903b131ee2c78d9898f309b44f8895f146e5832593c2372841276e20e89da80272e5c009442d8d4a1c0c382853f284e10b492a428185022c9a62ec0750c4d1ff63fe8cb8980b30147be44f189e252fa62cc3c716dd20be11492c886570cac4178f1f065e3fa24dfc13b137d312e37f870d0e0e1c44b354c3b8f22002461bc0e5186d0cae417832d06563c4a61cc9f71f3930de006960c932319f44c882708bdb17b4a114c3380be2162608c6790f223042611c48b2c3d29de53b8bad1e39304e947966103dd3046364855981ce1562607c6c9104d301e64c950b17552e865c18ba095372a6c7214c05ac3a3b0a456c8ad1ef90efe24d867b00e201bc02e90ef2842095c3ae83bf2c592a6e0bd8f2e91f3012429e85430a820cec47c871684af095c54d862692e31c542a243bf8706215a1b0d19d00620efc4b8428185020d824c5d00113163fd2141cfe91fea0a0c7524bfb854a1fb443f4ba39ee639047b88f6d1eee3bfc7968f61005e0cac0fb882b025529a65348b53180a4672534cf6f14d23b125bec7972d8d29a6018919c94b30a148e1495f84b209b432f48d792be32c2086c50705da0432402cb6121122df23fec73f22ed085e13088d7042e177a3f1c85319d504a609480411e1904a67678fb11e1a00c43f18805025100de7d68bfb1d1e0a147d48ecf1f6200dc01887fc94131a1c34291b2937f0cb45e042f79d1e3da47868f85000a3de2009cf0d05ee3e1476780131f391bc604290cb21310bd6378841f05ea2962222ca0914d204f475a4437937e2e8c81d843720590f0622285ed0781301601880351d912d4e5a98f2c95972b2c7c64bc7978e3eac21a8fa0978f10e42198fa2937f10e45e3413f937e04fa5e9c03100663b522ebc5d7090231ca5e7cc1718ba38045f14b5d96ba29640bc86f0827f3e0c09f8ecc978f10cc21d9030978b06e47494bbfa14a43ac8814ba3886a10f48174b6796ce3fda5d0c435204127d630889f4973b010401f8e72970f2eac1c98c1e82833b140a08f8e970710e42199022962b299478049d593aa2c52456c8ad1d850d6e030805f06b52d9e8028f211d4e00147f5498b9d4a3c7c0028fe886c30a1474a41ab931606ac1b04b5382f23b025a8cb5316292d3ea6d8121276a534cb354b3b80122cea5a6c21303a12d1e10590ec95973ce40bc8eca94f32b2c7c94115822a326252dca5b14f12d0e022803f1d45007600e8c5c85ff0e4c17f8c1f1832309c60e9483182d2cee114868716022c1c32f4b27a9463a72006c0e5001a50821aac06f06a92a56a2c82130d022a5258bc3b1076a4b94624871305da271258acfad0f5a3e32587c05d19a5280e16b80809173280c04e8b428d6f0eac35b460f89ae16bc45d88b9226a183a4cacd4913292c3626b89b08dcb135c3724b0ba2f648a462c447ba79e11ec5ce4b09a5d2322a582c3c717d118665c18b9d07362ed21ffc7310c320ffa581cba518de0d0c5f24aff85662dba57dc0ad231e02ba57bcaf7213201b40904af7803e047a57ad51715f92bce4d283751f391ade83b94a10fe913fe5d48be90686323210fc669043e058c27f8459013a1ada578c397165d092e1598b70843b19a4159821d04951bce1cb86f28d734e4435c46ab8f9a231a1fec6ab2bfd02fe05f85d307fa00aa27fc4ff25952bbe3aa873128a92b560579099104e508424e867b01121282199c22f0665121e24382c2959f19dcb858a9b0d862a52565cf3f02f23b4205dc79701750d3e1a78c96959326943d689aa956b0eac9d94a9d87563bc24d1cf331346391a541c3b107660b9c0e2832082ef3b0c72181771e5d29f6a7d890c800b034400240bda1da02f24cfc99f1fe929e626a8c9694eb1e54324865108c65832534ca091d99296e26a93be9487292c10a95c893b303dca56498f93b23b1a222c445170e263a4f4c07f07da27a251cc89d0b0d0bde7c28ecf05ee3d7250cca69194232a465849e5968227941374a1384220742501c9111405283e03a806d09e5085e10b8786940f2bac56e8adf15ae47745614a03997a153c664425184a23aac79281891e9d09461288e7d031639da4ffcd71031a34a24fec9fd0a9e15245e349fd977e15345e249d99cce063475c49cbac264762403cf3b1f36062c78544ab89562aea1afc80704de0c4c1af49c190d2427a4d3c6fd0e0a1e1a4cfd1a51f9a284c730499793fe152450346d79f363cec0c68e8c8d9b12ec36b86cd2abd264689f8324931b10144fe92be92eb192432886e092db063479e469d854a52cc025869c81db4e44359807301da0b6c9c894051115257609e81411d6d2516266955e8b9703b436e85ca923b192c32986e0922315342a48cbe92070524a1548f7acca03fca4a48f58dbe1f6a479c4cd01be1b543cd4127865a049a46cc9cb09b22d1c2a48b4c910f552c57e487790ee0e8c1cd8b2490ef2d441cb8c349093267c7ce482b827a20aa413c0e7104e5622120c2411c8920ae0a18f00904f4b2486641e183c2227c87a481daaa24262407c06d2c191ca634296a8841f) (q (ReplayFast.packedGroup 6 0x56b44ad8bd314b103b600983af08f632f40ce8d8b135627e407687df0f4a24ac3ee40ed80260ebc0ce8cbd13564ed4828847b01da1f3c08a85a30b4a312c4ed8121023e536c039802503d60f4c1958037158d045607687cf197a004c1d7819d13f21e9435a89ab276a279c828847b23ca362c2bc90650242047ca6d966b00ea01cc0368137004e007c0788401159e076408a897f034e2d445d08e451e063df4b568f5901ae22e4020891103fa165c29f89bf235a03142a541a780ea1a5cab2859713ae12ca08acc990e8204544298c2d19d20e445a240ed80260ebc0ce8cbd13f2163c00983af033a32f44d593b513ce414423d95ad0fb21664059c4b3006f3e245338f028027067400981a70166414401b8013197a067417c87910d0e13145c785ed0fba1f243e287c1115634b4090811f2cd601d403680270e6a1e94054840501da3e448b982ff158503b605990510bda1f743e482f90d0e13143e287c10f2234b4090806d015259ac3d2873500e601d465e819d171e22ac50784bd097243340769425252a433c07484aa8bdb131417c86870f2202cc01b87cf1546168c2d28d2d0242047c03a806d004e03fc054956308be509427086f7279a42b2298c4151efd131617c8791016600dc0098cbd033a27e43d2858d024259ac03687c10fba168c2d28aa30a7e117c27084cf0d0e1e4443989c0882b0cbc7b243478042005c00f822b0a490be601b80130c320b062c78cc484ef058c56f40b3802606740d38013197a06742f789ab01661e443438b8f0f4a0b043e787c90f8a1f044fe8c371a5a2b2c5a9827709361234a10826b2d9a0be41a38415115650a447c441586ae0ab21a3c19d068e22ac36b942b0fc6593435d8a78868f06742598bb91f1d0be60598687002632f40ce85ef13561e445c787a505821f3c3e487c50f8209dc24d848d04d65b3461b89fd159608e493a82d7263a469c298936f14c204e417c8b5d068d09de0ce8cbd135617bc4fe8acb2c1a01b452d859d285622ac13b42c18166004c65e819d0bde26ac5c786870f2200dc3ee85a30b4a2a8c61b8d2d2a6655f42c6849b091a266ca12826b29ae0f54b6684150a82389445582ac8167004c65e819d0bde163c01bc013033a069c01b811f003e0094090806d00e6536c9da90510f2a004c65e819d058229d4054942720ca18643ef95ad0fb21a8c4558599169212cc0598b66858300dc08f80ff003e048403694db276a41443ca8013197a06744fc89e70af20b0483287a52cd61f043ee95b101860f5445589f70966165c85686971efe482400e42c1997a004c0ce89f90af200dc9da89e720a21e543ef95ad0fb256c42cd8599158a06be45584b2806f004c0ce8037034f0024027c6191b1100de0098cbd033a17bc2bc8cab0f2a08e4a138037009e16643ec87dd0d0e41943d286b52b620f540d78acb0582194c35086cb0d8609c45a98a2714f210ec10181a70a86150423e85c7027e44145498360834f2d4c53c82030d6a08e422288ab098a02a403781a7148e24e48ce44c596a629e410186b5047200844c88a4706c10b060ce8cbd002632ac02785990fb21f7483281af15961e542f785792b620f5435a8037284e08e45a4826b24aa2d4c513806f00da548409f8a610582210c41182ad11561b5c2a08ca308722d0c1b042ad833a0bcc56141afa7723042027ccbd0026067465585ef006e1e54a13804f0b361f240d790650f9e089e27581e194b62b2a0d7c19d0c323a147c78f8909660634798404f997a004c0ce8cab0bde00dc3ca94270af208e43ec87dd0b4e1a1c83286b52b621a942d583d5187609acb06822727722d4c513957d2a42133c53085ed027e07845e3836105e6261201bc79505ae432c2cc87d920ca1e946654013833a013c1d880090f5a1e9c009966b0f82335c2624013806e1fac1d887a70f5a1a1c004804f197a06744d2826104ce308c3e487c50f9e167415681af002611f47c289671605004e0ce835714c2004a0d7c19d197a26941d88b8f24ea469c0d78f85115626d2611cb8f033a131666987dc806f1fac1d887a70012013c2d1892b006d0ab64af8d2d184500de02783b100121a1c3e2819d197a1eb44d282590ab209847bc895f171e099c3e087c90fd61e9c2d08c79098a01b4a9082ad285604fc53088ab006e3e7266bc7eb0b4a0ec43d686870012013c0ce84df044a33223f5c3b10f4e1eb4004804f197a067466b87dd0b321f043e2859b2cd626943f58c791f5a029452d4cd787621eb43d38009009e32f40ce87cf19ae59ac090870700da161c4398cd299af0ec43e787ad197a06744d2826104b22e3c1e991a11871334e1e991a3187127f624b89fc999743644cc80a8997b32f41d7847b244633160ce8f90997b05bc911819d197a33143ee859905ae3e447d88095170d33160b7819d0b0a488c0b88cc500121f3cad88cc987aa30e2662c19d197a488c30c8f90997b0ec40048687197a1e9c3ee8cbf8f821f141344cbd82e205bc2c283b1001256c43e783d52446067461c4cb18d96292a655c9ab0af62bf24fec0e719521304b0646e9aaca1ba4161495b92b6406c4fe81149953125c2754ca78cca253a3f1ccb119ca1f8a562c0cb231e03224dac9b515891fae3ca87eb12be209a215c42b086a3862651d47b02592f167528f1f03123d2240ec81d2b11) (ReplayFast.packedGroup 6 0xd6c3ec819d0bde2bec1cac7c927650d6e076801d000e1e5ca1383b504c20e54ad687d90f8a2c5c024804b06b610121cac01d076a09b41308007045203b43cb94270fbe56b43ec87c52342312497285592c1a0bb4609806d2a4204b4202412b8b4a03c631485a681db00740038797025603b420780f10f4a0cae3e093ec81e3001c00e812b01da1f74207857b2aea28243cb8aa3186e1b843e787a50b4a168c9f6842d077e1632076c01d025628240ce800701da03c4a5c87dd0f661c04a7b87c52d720e1419591b32a9629bc30494af1f6a0d1450c40f18f2e0eac8d986850fba1e9c3e287c101e103b609580ed0cf2545c3d987012972067400e8007072a5ae4a50954b0de2075ca908fb105e62ecc2408ba4872b0e5409587cf0cf200740038797070230441fc87d709390e5609580ed0cf21ecc38086f9003a001c3cb91b30eda4ff496e90d101ca1f5c1ca40ed82561f3c00e800702560eacaa5806d2a4201bc3cb837b2366558caf88847284e0dd48d08679033a0fe42d2848b02ce173409681ed01d904aea6787df0256067400395ad0fb21a8c20a85731f21105633e90c325ba042402a432b8f2e57c43b68229219904ae3ef801d076a04ac052826d108e001c1bc837b010a1e5cab1841506561f6435187c10dc22df4adc8c7900aa118490195ab10b21efc081872b0a8a227c30b8420882b001c3cb812b06f60074423942706ea46841da819d28020cac3ec86a32b7256ac6098849082703a45584405833a03b2095c7df003a4ff403695210eda0ed41368847000e0dd41bd819d010a1e5ca1391a10fb21a8c0958b7d0b0a56ac60980ec87f345cc25085850b490e5633e957d0e3600942e793ec865714643b6412b82064e0c2cc816c803b0074095819d0e26001c32b838b071a53d4ad6412b803a04ac195819d06ae0a847c2926905ed0e465438ae686870d0c1968a64868710547824333abf63dba195c01d000e1e5c1959051033a0ccc4558343070e272c380870919190d0e195800702561e5c3ef87dd0f821e9cb354333825653da195c12b003a06744d5926913490766580826f160e44040ea41778cbe137c54c412b803a001c3cb812b0d4606743e787c90f824b94624870105da0d5c19582a11f0a05dc17b81d924b20ed402f90c3138a2f0a195c01d000e04ac3e487cf25ca1c043e0819d0d461e5c195905124b222ac03689cb10e60e541da432b800e007409587cf033a1a8c4d589a5076a076486182ff8af2163a17cc5790b2104ae00e80070f2e04ac0ce89ab27761c04384966a85ef2a6c7be412b803a06743ec87ad159204ac1ab8f850542414400e8b968257067400e87d9159241443d386790f5a001c3cb837106e60b3462593b5215a1c5c1ab87d707ae1cf47c28cb9180e04ac150cac315d20d0c563412b85f204ac0178e4c82573de410083b70f76249c3f482ff14620bdc7868fb1240a3cf47d482a102560cbc7b442ff89a216ba17ccf5324090bde09d81431e150b362d191670b4d0ab6780818b1e5d095e1fc8efe83b31ec48a9401d800e067400e87130cae36640ec87dd24d21f241c241d9833a00746cc857b00fe0fb40ec87cf0b4a21e42c641d9833a007408ad4cf1b3100760038797003a15ec08a87a50f5207643ee87c10f8a5aea0ecc257022a00743d481d90af60674003879715461f3cab5816d05da03f41ab9261131222b465c8acd13020d0c40283cb158d095e08a801d0f521e940ec857b2b56480c0ce815b000e1e5c1db83810f921f742d28aa30a4a197c07e93ed08aa1cf41ab88ad19721bec27f41d9803a1eb408a41a7aac616320a0c32d158d0456a67801d833a007457a40b98f2e0ccc36a865e803b001c3cb801d01721f743e087ab0f4e1f14078d3ed00aa2df205cc01d0fbd01560498808803b01543e780550cf2001c1ba837b033a1e5c00e92032b562a8c2d285a316fa12b426f87f50a46040c07e88490171007600380550cf216145be86a50b4e027c0b480cb06f60de40ce879705861e9c856801c81db212417b401d86ae3a3c7d68fa91f0a12bc00e4055800e0dd41bc837b033a1e5c1da867d0fb21a8c5be956b0b0a480cad5816d108a03c408180fd15e601542d092190a461efc07680fb059a104c12d82c70db63eb45168fb508760d5c7868a8b02723e145228bc103ce2eb2076d5ab0cfa06747bc82730b9e55f4ac08e8f1092468c1428ab080ab0ed433e80070f2e1f64351956b16fa16140b6810306ea0dec0ce96c30b3a137c4248a06802712e41614007833a004c23d83af1b12004c1d7847b197a0674076887f022a1e4402a81a70d0a2bdc2f78e851a42126c246803f15961e943ee87c90f8a3e24696800d21322d4c03790cb050a270c0a08bd30bb6001c3048a78834f015408a879101da004c1d78cbd033a2bec2f787dd0f521f14b204055822a1e4400980ed10fe0ebc65e819d0cf2015455188272c8234b484c94a515ee01c403786e10bde1e943e7849b2842095c2d1899b0b49015633c8791075e11ec0ce906515ee02bc056964100e201bca9090cb0046008435186a708023e3c0e883d52d9a175c15680551f1104563ef801301da21fc1d7847b197a067435a8af70bde3a143ec8a690b1e165401f87930b321a8c5658579116e126c00682d716964b2448e8b8316a60504a908a9518fe)))) (q (q (ReplayFast.packedGroup 6 0x1f241788b9b055e1f3c14f42af90fe26945cd83b306124e3c325847507b904a6032810710fe0a3400380f70fb21f743d687ab02522b22128c025023504a602385a30b4e0b34234808d05f20abc9f04107851a019400380f7020e04a417283a90886436485695ad0fb23124b4b87c10b3208d442b858f0916018c030805d00be51f44d24129820e0a34032800707661eb43d582510f8a1f04094871505ce0ba418589a5104e5904696909900e2017403688fd0bce5c5c5b2412980ca0ecc12887cf0f920a3400381070f821f143d587ad01ee436485687bf0a7a22ac14f8827162634b47bc909900da0c547d68129061e124a14fc7ad01ee0bc456483110781094603283b30f561eb4083828d000e1f741288c0f06960a7a094cfad1f0a0804094429f81ee006c2d28aa3053e34b48568419117d0d2e28183f8853f169455187192c81094603283b3051a2b245cd823787a622ac2284107851a01940038237075256b43ec87c10e7206ac16b873907525a5c11a864b05ca1f649c78c490fbe1a8c07b829f181e1454b20882f0dc20d2c038805d00da17f418a88fd113e17447d68f79020e0f9c1288492853f03dc17889a506222e6c14f8314892704a40fd8f5c82531114299812887f341a4b7a423780ca0ecc3d6828d000e03dc17883f90f821f243e7823706222e6c1e0c3150c460f7211bc06507660fe43e787c90f821f143d587ad051a001c07b89a5104e59046968b1321323eb451b8f7900ba01b4250865f285622ac7ce84b30b42124c26788bf0e2e14340128237054a0f047da86bb15cd12ce34e814087f301941d987ab0f5a0a3400382f10fba168c2d384690d4a14b42c396410a162b241888b9b0236017c15783d5053f589c1ee428d800e12cc146804701160a7c1d487d9097a1664ad58858853f12cc14680650766488c0b787ab0b0a166414f836784463e72146c00701ee0d9c1d487ab197e1f743d683d31f3a27dc35397130206212414691c715a10d9e2598065000e0ecc1b387df0fb212f4a6784430d46042c02a884916fa1b547ce8f7922060fe2259c2d7095612f43d684b3118d12f6032800701ee0ecc3ec87c117a112ce04a8fb08957160c9c3448b8a8a30cc18a448982c2057c60e448195d2120456d446186862b1a221c5430a7a1ce2216cbe309a62f82209c7fd179e0fc42788cb8880b0a147ce43dd9ef23e147ce8f0d07ba3cf21fbc4c309d50d6e25d84c32aa50bfe3a7859e859b27c416642e385c62da45f842f98cba196c1ad858685c72fc455c8ad284d3258c5d18959100e10e44158269055b0ab47bf426986861d8a032c19d000e0eb43ec87930fbe1a8c032826904b20be44af426980ca001c1d687d90fbe1a8c33e879304d20bfc32f426980ca001c1d687d90fbe1a8c33e80f7074e1f0413495ad0b1e08943c983a701ee15dc2cc859b0e2e2764560830b1156268c0a0cac70b722b42032c007075a1f643ef86a30cfa03dc1d387c104d21e4cad6806504c209644af814107ee2e6ca1388ab05562b1c56f8ad115d60b8c2dc87a287ef001c1d687d90fbe1a8c33e80f7074e1f04134806504c23de43c982590ab2257cabe95ad284e0aac1fb847d11563e74a1383f995620a1474743f7a84e283454182e9251e104c4558049025a179c4074141916e160453e4065800e0eb43ec87df0d4619f407b83a70f8209a43c995ad134a0c4418c806504e60b1c7c289a5173611d44558f9d02823c32032c007075a1f643c980f70f821f7c351867d074e09a44d2830b0e2e13dcad6838f043619741fb8b9b172e2b7c5688aeb158e058c03243f79066017c18a42f9a8420be21cac49709821a5a1adc707062906ae2bb858e81db03f43c986a30cfa5c4a00ec795216d001e003801d01da16f432285bb0e26195c32681ab07160e141ad95792a9657c4038806f0c4e1b84a7b435b81da195c389800703560e1400495ac835703b432b8713003a001c0d580090f5a0a841c687c903561eb4076801d00120a848af807f07da19343ee85a507ee110c0579589275e20b2150c07f07da46ccaf8887c835703b438980070fb21f2497294cf091203b600e80070f2e509c076835b07f206ac0ce8357072a2bdc2f78c0505421f143e487a90f4a0e1c9558389115634b4176849b11f24c820d5c3f906b603b400e8007080a2bdc0ce87dd0bde19e43d293bb06ae30146038cb9054210b4832849b091a06ac27f8b03013e0bcc0b089dd247a120487f442d8f2e4aac3eb9640883743042d24405800e03b41fc941f06b600743cb93b304521a1ca1387dd07ae1f5c1668c1110d20b1c928882d08364fda1fcc3f906b6001c0ce83ab01da00743cb94270f4e1eac3d687c50f821f24696909900da54847c288dd05410fe6003835b01da00741d587970f4e1eac3d687dd181e006c1fc812b0e32558c1bb819f215a168a1fcc797015a59041fc82351546140c16643f9ac825bd4551435b803a0fe457b801d07f215cc1ad80ed000e1f641ab819d0f2e509c6028e8505423cc40c687c91f110fe63ec835b01da0e5400343bf8d861b3c696435b803a0ed43ec835b000e0efc24687c522210efe00e83b50fb20d6c00387970b2215e43e2895e86b703b400e80070f2e0d6c0ce85ef0fb20efc3ef95ad0f8a1f0433d92e5276634b43808c8d21310efe003801d01da) (q (ReplayFast.packedGroup 6 0x17bca138049092e123424d833b29ae148401585a5039e5c2c0438ca501d908de032802d034e06bc00380f708fa2e6c6028b5304020c7c174812d00da01cc03a89fb149a04fc18d85ef284e1ad492a80a9015e1a9c350839521d6008c11c81cf07b2189c5138a93080610dc1b041af820624d20d3c06b173626aa035d22317362bf2016c065000e00b403581a7035e088617287c9070d06be0358793005a509c0d380650f9e1f244558bbb035e166416041af85ae06bc7c741a7800e019408a879301ee1f043e493ed0e72160c1714115810a1e4c07b832b02d5041e3c887d881db1b0c1df8b26807700ec7bd81111ed900ee0fc91c3037a044401d40e98032017c08d406b80d6019400380ed277a03a2076c7910f2a163c6cd40e980d600b4a1382368167039c24b925480d700b40358797284e001c17280f7016655d42bd85a30b4a1634856848d29ad02ce032800701ee0a32035c02d010a019400380f702e2488c0b7816b2c66509c554801905d201ac11082111406226450a83d3016609745ab40b397f603a2016c06501661f3c3518793005a03b44fc858f0b2a15e42cc867b2abe0b5c4f387c9035d02ce03280ed000e4ef400380ed00ca1f643c8802d13f226ac059858d0db61b7c07b85a30b4a23cc43c845f29ae42b421f83df13d502ce016806501da27e436a87d90f221b2c2bc80b31356557c45581150e12014c08341159156019400380f72ade041e24089e6816701943ec89f90f221b541e8828f0af2163422f8106805b01940768007005a0b941c387c9005a03b403293bd000d00b603280ed13f202cc01687cf0b1d00b607980b301da01944fc89ab0b1a32e41f8810710f200b44f3848102c22a3c79940f38f920f4a059c0f300ca03b42cc87c90f9e0b5c4f381150f3a02ca08ac0f300ca03b43ca89f90aee001c4d587c113c903ce03280ed0f2a26ac3ec867907a603cc438811b13ce01b43b380950b2e120445580c50192023435382a3054d03ce1e9800701ee03b403287d90cf227e42c485790f2a0ccc4d58027004a006400f82e9022e4384ab789e7034e0c4c1af93d927aa24a42258cd50dd2100448e882d0b9a1a943538421018604544fb88ab01e6482455941a78ece019400382f7063a32e404a875d0b2e424c2408bcf06862a3c34d842d26e503b607681a70f9e533a0d3c00700ca069c076857b078203f417143c1834e03b4032857b000e03dc0b882e32446168c2d282e90e76437cae190ad27b21bdc270858c81db019400380f7051a1f3c57e80fd034e03b417185830f821ce43d042e382de4fd486f40ed8d46105407641a7834e03f417181710af62a8c38d86790cf6164a171c065000e03dc3e4828da2de1f620d3c17100ca001c07b8afd1956488c55195b50e760e04193828d05c64cbc33b871b27da1f2c0d385a485c705c4163867d0e364fb43e583d6851b0844911838102e2019400380f72e0e074c33b871b0cbe4fb43e593d927aa0f5c439890b0552147c4164241805e38fa08ac03704822a82079c3e1048625e459940e981d221245568aaf157e03cc55d4065833a019408a87df0f5a16ec2de8621143238a208ac06529ea0a340328713000e045499c82e3014e007c93b8b9b06410b8e032811526720a340038b9b1b3201243898cf5078228841908593029213a208ac28d00ca195c6cc81150e660b8c007834bab5a0c22007c00f014616443ec859929510b8e1468065022a001c6cc864d0e26191463d8d4f0dc220fc3ec90ef0b3201d4099429d93fe363208ac28d00ca04545cd8cf4822b0454032428d851a1f7c3d682e2851b0a743e78007051a0c4414e80650cae0d2c10a8d9901f60f04130884701ca0ecc16883cd06110f0603f83ed0caa1914252859319e90d2e14680650c9a16ec32285bd06964f74370434b80ca56b432b8713069604541c6434b80ca0a34003830f0cae19141d982731a9e3662146c29d00ca195c38980070f9e56b41a5933906420f041d3838d0b66055414643c180ca0d2c14e87cf01f601fc1f686550c8a0ecc13084a50acd0d2e0328007053a1f3cad6807f07da193432a86570e2616ec32285c106961b8415f82f9074e0e3464383211a4612942c98d9885f3195c32682a70766366417c835b97920d0632b864d054e488c1a042f980fe0fb432a8645094a164c17c434b853a1f3cad680650cae1c4c00382e30696533c1c6434b8766488c15787ed05f22f241a0c635028237846b28db91b9a001469942f98cae1914139831919e90b8e6cc8064855f16f42e084a903de130c454429f80fe0fb432a864518190a7603294f50fb10a36b1385e884d3361409d8d5682ef0d046c6412997e216f42e081ef05c635f2083c7fd19720fc45e784131a0a058c60c4065833a019408387912351041e0328007051a041c023887f025205dc3e087c904d22b243e78b9b053d09a607b83b306120b9442b417782520194083887f051a001c3ec87ad07521eac564831106160c6400387dd10fe1f6456483d301ee42b486c82f1173609a42d29553025655342e3835b0cba19442379213089605dc8bc95d900e2560c370426990fe3e1426184c709be251414e8a3106862b1c4d782688253041c0238065000e04a43e087c9055e1eb41d98739113a163a157c00702521f041468065020e21fc4d2830b0622) (ReplayFast.packedGroup 6 0x564c10c810f299e0c22087c0032b5a014432b8645021e530c139421980fe0fb438287110e1616ec37e831914ba01cc4a0410f8006195c3898645071a0ec418c82732a66003c04182af0681036e028800329fa043c00186572b5a036c184410f80fe0fb432a8645021e530c25240db80060864668864d0cae1c4c322827301b6003c1c682bf054e0d6a10cc2191a75051600187de80a3067411b80030e26014418f800680a3000c11b871300a2002411f814506460d5a028c23f046e533c32b87130716000c32686450fbe1b84028827504cf1e746c4423f800608fc12ed15b260643ba11fc0030b7608dc38985c1047e00246438323000d08fe11b94cf1b6908de0018064842f1bf4108c21527c507ee11f82431a3105de389807302ed07d66bf958f28ce2cca0e7c07f0b76347c6d285c51c0906e6031805d09d906a64678a24834f360c06a8d1682ab1f44a26414580fe0fb432285c104224cea094cd9501b2360a072c42b00fd034e0d393ab03f6368a068c1cf1b2d026e022803f1a69002e03f8433086a3872001c19d0006026c06881a9001601446cc40d18006026c0a8800b089a00542b140a581a234a204dc00b014a54ac04d8db4814b36643d680a5299e33d2052c05100173664001800b002a034c93f8cdb02a204842ae80e500fe0fb438986450b821e1418e957b00de4cec00480a50b29002e001878501a6195ca54800b276a051466d85b31716169c00087c90fa2437c0aa8128828b002c03f83ed0caa19142528bdf1b31002e001878501a652a413485bd0b7e2334a81800b02a201fc1f680e5199a00d432a87130b7617040a2927f023625bc42e801f0eca2cfc11c80092c36163c0dc831d27a2360c312885b233906e600494a90c9a195c32280a70dc21f6c00087c90b3653e4aec8128835349fc66d418794b63eb2069c00300fe0fb43898785030e034c00a8db5063e06e443e81a9054106e638287130dfa15ec91194cf240621945c78b8b1041061e03f83ed0caa1914a958d9919ea129408740d3800601fc1f6865501a602140c380d30af6168c3e694ce81a71c446da80d300121eb43e683f90b45034e6da80030f0a03940dc85a717162f2443f80d30fb5061e42e8b3e828b4ed400140e58f02000a027c7130b76170400487ad12d5000e0ce80030e26013c06d80e5134e05146cc81870b2627a49ce846b298205de1098176830f1c4c2dd85c100121f4c64394c102ef0c7408c414581ca269c001804f028a4e74a6085e8828b000c02780db00fe0fb432a8645094a3664087c7ad0b2503960019535009d036e07494c2809f036c0278d9919b61eb44d3858f0b2a27a43b7939d00f626da027cd9901b6269c00187130b76170402780090f5a321c18e8af680af01fc01a81f524c9013e06d89a700ae195c389838b0bf216ec6b8804f063a06d4072815f185240a461040e59776362202bc0db134e015c24b848280af025c07280db134e1bf438280030cae1c4c5cd858f00ae1f443e48217071a0afc17c4057934e1c1438887db0c3a187c53585450b4e26f402b8117145103961c7870501b6269c001810f0e22195c38985bd0b7e41441d8838d076e1f2469881450c3a039449088c122f619b42a2842109960d92072c811030d036e00186570c8a053ca928d9901b6336c18887ad076a49b413940db8006193432b87130b7a170406d80090f5a1f343e9887f07162bdc0a283512956177c15483d702ed036e00195250cae1914ac980db092e34842c882710dbe513447a40db8cae1c4c00187832b260e2c03f83ed0c9a195432285bd0b822e6ca6d85950b1e0d44a5580e501b6525c052863505521e740a083cf1bf103960a7811b003e2e6ca92807f07da195c2de85bf0eca472c81f845301ca16642cd842681cb195c389838b0fb60f4c1638bc913ee18d45dd8df88007067400140d38c9a1914a8f407b8b361f6a001cd9900060144a958d0719e901466a780091a41000e38287130b76170437e80030af6533c2c687d300121eb44f4954b00de01b49a581d321421e1a001c7050dfa33d46da87ad0b1e165400185990b2e4fa402889a700f61b6c10b407b934e36d467a864d0cae0afc15486570e26351450640519b2a34a4069803f00fe10cc6da8cf5006a193432b86450f061f6c37080a701ca098410a801f00f60b44184827b052649dc41884450c6a2f52001cdb519ea16f42df8051134e531c00181b98cae1c4c3e4838d1419000e09f807f1b2a10cc6da8cf50b4e26f45e4887f0a6e09ec11c82671b060364530807f006a0aec9328843008a000c4118de71b5206e46a840519b6a1e0c67a807f07da1c1432686570e2616f42e085bf0dfa01443e8859b0f92085c21393e9071a0c246c68d830556114c1d880a52be60a7432c8b891261014632686570c8a169c3ed86e100a2098418441cf828636120d3d3ab1b91010e02180411ab9045635988a2820f018c02e84f481db28243d9406b80ca001c01680ed00d6041c221915480d7001c03280ed005a01ac083c0f70f9e1e4c5cd847d0bde0c7c3848c0313b101ae08a806a81db00b4032800701ee03b43cb8b9b08fa1cea076c10700ca00b40d3800701ee2e6c23e831b063e0ba4096806d01da02bc12e823681db019400380f7005a11f45cd831f05d204b403989fb05ce1ee418d81a7035e))) (q (ReplayFast.packedGroup 6 0x318462789dd18a517360b189730c5a1bb437a88b32b2218fc31b8dd486df0ef43a5862d1166564431f863710de0dba2e3c065204d1716b4392048b830f5c3eb82a88b7f0054465458b944614561e483bb185502962c59204801b145400680a48b7b49dcb3e45bb8af611ac3a985b98eae168a15dc7bd0e621764a58967d057626ea2d9c2a3026916ae2a9872112c912d625a888d235d16a60e680388b3f1d5c1ee40cb87ae0e22047d2cd011e032a29fc2e70a7d00162cf85a902f63d1477c8e7b000a3d0a2d4ce5b1c7238bc0028e588b3f39740bd8f468acf1b2c11f422b8456191a2b1d2bf0f79156633e824a8a9f0f2456d454b98b22f9229fc1c5063914de3ab88590625023e047823e8a6744acad595d2803b08048de834c8007000c00e44438006110a1a3c003068d02ce00180b28027000c009452d8006504a292c0030ab10b3600182cc805b000c01644878006121a290c003196102e600180b880d7000c035451980062df2006c003001914560018c368a23000c4af450d8006240a05dc003017513fe0018ad489e3000c36644ef800623ca274c0031485137e00189d8845b000c11644c58006329225ec0030f1d12ce00185a88953000c5a4449d8006209a161c0030585124e00185aa891b000c288448b80065252241c00311ed11f60019712851f000c14742cb80060b2a23ac00311cd11ae0018a0488a7000c5e8444d8006292a225c0030f3510fe0019640816f000c05b426b800609aa21ac003138904c600181308867000c4ab442d800624ea0c2c00303090936001824c8857000c23e4427800611d21aec00306b9105600184ee8827000c24e43f98006137a1f8c0030c010fbe00191b6849f000c12742fd80060bf21f3c0030f7d0f86001869280a7000c02943df800649521eec0030b8d0f0600183ee877f000c38f43a1800614921cac00322850db6001966a86cb000c5de409f8006027a1b0c0032ad50d7e00196d086b7000cb654359800650921a5c00311e10d0600188b68677000cad8432b8006455a18dc0032b710c5e0018316862b000cab1431380061ce2182c00323a90be60018d2c8523000c14842d1800642a2160c00321550afe00193ec857b000c18a42bb80060c12157c0031c250aae001908a8547000ca1442a18006509a14fc00328090a7600190cc8527000c31d428d8006427a13bc003104909ce00190e084d3000c827426780064442132c0032159097600190d88497000c861424580061c6a11fc0030cbd08de0018716843f0f145fb42198e96578a10bc3bb1aed01fe4a9807e84231a9c0dd41ff960a2dca0fdc8a913ed07d601882bc83df12240e7c27715a1069e33b86e0832f2a941d18aea80ff01fc455417780061e5c39c925882e743dc0a2c00301be1fda094c68d0bc5043e5b783c517c902f6057960700de02f2005c00b1f9903ee00182e5292a1cea072c6bb02f9036e57f8b2a81a7092c59640bd92a602b405782a5004202f2068caeb07422b0a052c2652c0d026e1e48b6080ff04cca84813480b70e5c10f40578a9e3442028d4390ddd013e36e86b8808719f4387403b8b121ca2007c66706b1002e01981fe80132d5c2f74003833a36640018b0f0015000e00780090016017400b90990016000c0328cdb006b15ec901400f8006002c02f805d008e012403080630cae1c4c11b95ad070a0db42bd81728017002c0018006801700ec005800f22e200d4389922f063d00ee00180070016003c8b880350e260c74a398009001616ec2e08713006a003c8b880430639003e007800b000600d4389800700760c74a39800901f5010e9e8829e807700ec01a800b00061c4c37e95250421003e0078009001651cc01a8003000e1c4c10b831c801f000c003803b006a002c38985bb0b821bf40078cdb27a2084418e403b806a002c00187130b761704003952b27a20c8a01ac7ad0016051436f87ad001600d414f80030cae211c1a540358016098414f400b833a002c028804f0f5a002400185bb0b82026c6a68b551a4203940d380430d6a015c068805b21a6075c0cb82f101a2069c03f803519b6365c2d9803a808700243d680030c9a195c38985bb0b7a17043ee94f7070a010ca9281d321a657bc03994031432130c2ce80d327060d0204dc04f0c8a193437080030b7616f450c8d9c809f000c2dd85bd0136014400587ad000616f42dd80a501b6013c0bb8c5d02310296028800b0f5a029466d40db8006053ca2340a58012000c2dd85bd15ee013c0a78e2500e21d92005c051001648bc05280030c9a191437087de81a716f42e081ef16be37da052c00b0006097204dd30322b6189a02dc6570c8a09d403f803507da16ec12280d3039e07ec599919d008a386a005c05100061934322800b05ae34242c7859900b61f52005c6450c9a002c00180db021e1f7c3708b5501ca1ad4068805101363484a678cda813701fc01a8239168254cc0418d8301361894052919c821f002c06d805100af5494021400fa986003a021c6570c8a09c403f83ed0b7607d2007c9e90b25002e00194fd0016036c02886570e2656b41c2810f01a2099c06d80032b5a53f409480510c9a195c3228239168209c4007821329f20a9c0218d8300ae2f24505410f8e26195c1c286452a4a09c413340db8c8a1934028814501b61b8400186572b5a) (q (ReplayFast.packedGroup 6 0x5842a7851303be183c63184f70b9e1d5c11b835905da13cc1eb840f131106260ce818917d22b7c5d483c902261824763418983122b0c10c8b94831313ec39681130312264c5634189abc6058439e874b0e8e3ae415f8bef0312169220dc3ab04522f6439796e70d0e1e445fb8bb715da31cc64893510e5a13ec3c688af2702106c657460987ae0d64410429d84b20a72046c08d2a2505e679981791d8d181e15f89348bef012c83b42b191b62224333847f0d82025c15893588bcf194c3e390de8bc70f340d445b7a6ce1bd41e1918488f3116426c8478839b186c0e695848a6f1f34003453181ee18220a5c439087a40d2098c14b026113ce1eb8ab48973011c14f443584e6498a00bc0170c8d104e00b863a8387005c0e1422b802e08aa1ecc0170a6d02fe00b80be8743005c35b404f802e013a1b1c01714710ce600b95488663005c32c4081802e0202164c01705910b3e00b82ce8653005c21a42d9802e1ffa126c0170499010e00b80428183005c06042d5802e0d8a14cc01712190a4e00b832884fb005c1d04277802e23aa133c0171191078e00b864e8373005c45f41a9802e22720cfc0170ed5066e00b889a8333005c4414189802e21b20b5c01710d5045600b8864820f005c42c40e9802e0a4a054c01710ad01e600b884480c7005c41d4061802e067a02fc0171065017600b8276809b005c40f404b802e1fd2024c0170fcd011e00b85e68057005c0154035802e01e2016c19d0fa201aa00dc01b14e614c200dcb151e09006607b84330b1d005e49e802d00be017400c8017008e01240308063033602a400d81e3006a13cc26084b9020e166c133816d05aa06a420840358152006c02f805d0336006400b80470092012c84c804d1156480c2c18035033204743e08312809b1f2400d404b80361f24054822900361e5c02f805d0336006400b8047009222acb0c8055006a04740cc8b3f29f61f14209401b8152017c02e819b005a0184031804d240615ec00d85e309e6130418d82db01d2012c4678f788097012c023874c81d30174031802d009a480c2bd801b09e6165c0ad8a9714e241744e4404d805a289402f805d0336011c02488ab07ae00b4023805f00ba066c02487dd0fb61cbc0b5841101d209f435d8a010f02006c69880a9009a012c08a93bb0cee169a0b5c05f00ba066c0238049115602a43cb802d0032018416d82d9153a586c14c811d001a2b22074c0a9005a017403184f3098212e408382670d0a0fc446740a98b6e017c02e819b008e012400c801702d622ac01687c91a6203a405481b881d3006400b816b00be01740cd8047009222ac0c480e90661062602f805d03360622198c02d29ed03a602f805d0336011c0248019002e05ac45587c9005a16dc69880e90373046c4d540e980be01740cd80470092006400b816b11561f242db802d00c2018ca3e849f01d210445318c3b0fb503a600c801702d6012402f805d0336011c45587c905620f64024805f00ba066c00c801702d6011c2db802d00c6502c13e806128fa22ac3e48d310cae013402585f70e9e49442d388212ae20ce42c489cd01d206e434085e114f106e652a89df1ab2294a0ccc019002e26940b580470092269457e8375109100b6587802c832b014c18f402d8032005c198816d009200b419885850af61e543038199032a1a74026851d0dba1ad400d89490cda13443a386950b4e1ae42a38338832b06640268049005a147419885850c0e056c00c801714f628fc3a3816b15c245d41f78a4f032a25ea0ccc4730f2a0cc42bd85850c0e066434e804d009200b428e86dd0032005c0b581b912920cac3a3869525be24ba34ec3310dba006400b8047009221240b5801b07020b0a303c6dd14690cc6024802d0dc217740cc86dd00be0174023804900c2018c303895113a6195c0c4897d0bc21a743538a0112d218545448723066227bc11786db2421181e37483b70dc2066436e804700921d1c34a8607221624843f29323276e1bb432b818907ae178434e8a010c2a2cca376c9471266250c49746e9808e01245c946e1809200b4026851d143d1b7602f805d0092066c3e8802c8313012c023804903110666517805d00be066402487d300591a8e351823e8d9b0eac1c5466b8cd64e6235cd07d0f6d062677e8e7f03123caa34ec225058e1a9c9084693851e0f5a348c7492dbd078e1e681e313060d7a340ca8d09ae29ea33bc04d00921c244b8466d929645d449f465f8d025aa22fbc7550bed195e026804700922fe232ac671293e50b2326c69128dd191e0848a8502d519163d487ab15f918ee07b88bf046d070e01088bf0cb2070a20ec41d255918de1cd92392869176e94f84bc896b1a6c05a84b484f309e42ed463591622494588856c840b080410286be86d3057c1b4436f86de2b1a244c4891e66145628a8c008c4f0f4c7c44625833a01aa034c2f900d1023604683f88c43296c4ac461d81765bba0dcc1b9003515d660f85751939185e1d493bc8c130ea4ada86872c32586c90182928a730b0429c930a860b03dc18288ca8c03166400045fd8afa05b2296c44f00da242c2968a0f13c6130411f45ed8872505a2f1c05d00c613d400d45db8872050c3f745bb8f5e16ea2ecc30b046d175e0a7891a85fb130c17e41ff83fe32422e8c10310010d1e33e83468b9f) (ReplayFast.packedGroup 6 0x3e47ce81f71f6204f409d81f11f0a0cb4093880b10c60d343b0806483e3082c5c6413b83e204ec5c68f8483ef04740a28bfd1b36014c3ba8064827707f41008f5d0c563de208ecbfd01ba27e2080c1011fd9035e5fe80dd01ad040653b8f25065e402206bcbfd020227e41888f8506323d740fe82f117362e5c78680d7027504065fe9051028a04040a78f85068641445cb8ac682032ff408e8bfd01fe04040a28d9b20a207dc245835683ef2e5c2308f84828b03745fe413b97fa03747ce41258e0e0af206bc0f9065a04ec1a48126813b0bc40034099808e5a4a027c04f05aa172c1ac94bc80cf0ba418e4059833a361a017c19d1e662b84190819d13462e6c0f38037005e564c7bf402f95c20b640ce832113462e6c4558e471f3a035c02c88c70ec2079c01b830b005e3c14020812502be04ec04c8f5b03fa0ff43f888a7111e02747b88067028a09ec93241459e0a2b8445580c90186132c00f8f9710e214ac403409d95c222ac0a2895903ee43dc21384ad09961bdc13184dd071a027459241f792020a541ed40d781aa035c7b88f99028b13c41fb9559098612540a240999e0a04ec723802f1156268c18c93b5100e07dc20780d501323dc4315825b06862c7a207c05900821fcc29185270242047c7cb8075004e21820fbc20103ee3dc43158f6486172b844d182d90e021c24185836c87fb3c142488f5a83cf05ec723412595c2067419089a3118e0b6403681250e120aaa092c19d0642268c5cd88c700da436c0378beb024a0e3411781e6824b2b840af899d0b3e3c140928c3083cf268c624838703ce2e341a18f7e87b70d0c5ee432195c2057c0ce8ae105b20a841fe88ab1f3a05e41ed943928ee04cc09a8f8900fe01b400f90a3146e127c23a83210ca60e344bb8b9e87fb2e6c84e88aa85b31e5c3ca82d887b72b84145836b033a0f6c57088ab0a6a1b5c7ce81791f12263c3d68c670b2a145c24d8f9487b706744d1828b06d62b821bec37d07920f145c8437d96c60f2c604436b993a0f245f542d9933a35ea15cc313000d0a2e14588c70fa2325a145c28b0b32321433296fd0e86319a149c2bf05dd0a2e3558c9a85130c4c1e9427f8a0610ac2a242258eee0c5a10dc6af072908161d686870a62179c18d829283bf0b1c112875e83b71cbc2c68a9c825304a40e8c7d30c4904a60728c6c821f039463687d3000d0396072853701ca003c34383ab0d6a1264078858c81cb003c1d586b518ca14c43ee96192c361cdc1db815b0d3206d40728c730cc6077c34888ff09ee1b9c46283130b921d5c3aa85fb19c503961028cf0801f003c07295fd01b61ad4169819d15b6043cb5f40e58a6e003e072800f000d03960948c69033a319400780e516562e9456d839d02c217aa072cc6718e603944598927228245ec2d185a5083a2ffa072cc6518e61a3c0ad81db11b602c461e800f2a2e19fc39785710c620ae42fc906d0baa56ac0ce8a1303a2562c037954b0436123c3d680e513a9086e39785f50b7e168a0edc8b1124a447c2b740b18d1e116423c8634801f31945ec827f18e60ea463382e5001e056c28980b1076e570c2a540b18f22077c27b87bd0eae318a007c68f07520b9407b82d9070e0e2c1db821b0ca619741178d0b01b62494007883d11b630f406d868f16562dbc631866905160a2420688510d8202c40ed85f9189e1344b0093c7099d09fe0948c68840b0b941d480f70a2633843ab8313022a13dc1db81de8253319c0948c650b861ad45958c7306d6473c46d87cd18de37c4102840d2bfa09fa1b5c7cd15b624142e186b518de37c438e918718c6333c26b845b11d904a66338c6502520df459585fb18d6319434786630b6a2b6c1fe8925111220f446d836b187a136422c83db28d608f423f43fda2822f921b5c6850eaa17e43478791111a236c1fe82b30d762dbc11786ad25520dac11f840b0962313a1fec6850d1e1e443268c4f08be0dac1fe83f10436076c5b783cb05110df633182b911d2239443d904111c2342cb8d873d076e0df21fac79107520b941e0437d840a09dc63142b98d1e512c35f9479187a1a145958c4f0566117c1f88b6e8477117c1f842059656200c5d241298d1e31bc4268605124a236ca258c3d0d0a11cc33185b50d1e1e2c39f884d0e3a181465b85e5124a248443a854d0aae15541f691cf11a6236c89a82050b921af431982b909a2136c1fa81290476115422e84a513e621fc5248a571336297a11dc6410ada08ec280896113e50da61be80a8834f18540d342e185c230a41b487cf18490da61b482e118521f34613436986d213642078c1d11f63062207c6b508e6166c275859900020da426c8c1b033a15347d5436985c21aac61a42e1983e103c1b482e10b3a4c5448c87e920ea305a170c2e11835103e1708c1b0b32309426c840f15a10b8660f82e106d2309426c8c1920de4a22207cc1d08b223b21b4c7d1184d0b8660f931512321fa495c41cf82c253aa0c4cd03188903c60788bf717b206240788aed07a6067439782e10b1612fa078c1890f220da45688ac715861d2c1de83930be22534558815b039e0d642c480f086d306241e98bd9033a1cbc54784bf05c30f4c0ce838f2dce05bc244421985c20da20c4c41b0d1e0eac5ec872f2dce56d454e8229101a067434387910312319c6328adb17ca))))) (q (q (q (ReplayFast.packedGroup 6 0x15c5758c45122e236c572868d28d6204c5c285f9111202c433887890caa115c83c965d07da08f43418aa481632b8456d805715d61c9401d8ad7090202c494e8ad8816302c4068859d15b90346058803b15ae015c5758ae9262a243c8b0922b0b362b7a058c03b15ae015c5758ae915b62bb4204873f17322b74958805b95b2165c56f405795c2067401d8ad715b6034402d8aed02c60454573805709b22ba405887570a06165c1898289158e13ac2c58f9882c7016c576819d00762b5c56d8add12122b9c08ac7d300d5016e06881150b32016a08ac03b15ae2b6c56f858d1d761f3c6638ad115ce1bcc552405b81a200ec56b8add022a2b7c2c68ebb0f9e331c5688ae700b62a9208acadb15ba15240ce803b15ae166c56c825f09a62b9c27580011f55034600387cd000e1cbc56d8ac3022606743c88aed0162045456e875706da034208ac0071586044c39689b30fa62b9a058c03b15ae2b6c56f87d315ce02c48798ae281a300ec56b859715b2097c26984eb1dea15ec3d68aca80772b6c570803b022a118c0b18aed01a21a142c4874515861cb408980070e5e1f4c57389b30bea2b74aed859e81a32b840b18aed15d62b6c392811508c600ec3cb80d115b2165c56e84f90a920a5c3a484e107fa103c87c88a107da14a443c840b0542535a068cae102c62bb4575811500762b6c25685a70a06065c18d81a126c230bc068873715c5068634d8aeb121e41048bd87b715ca1cf4350831315ce034433284d7129d065e0b18aed0d362bac5528197048e15820b1c11515c22b6c2cd8ad902c62bac2cc8add135206820b1c03b022a1a142c487cd0e8a001a08ac03b15b604540b1821d07322b6c01d811502c6087456f91f5116624641248aeb188a1f44573424995b600ec08a81630f9a087656f85a515da13ec10e8aeb048e4ac210ecaed043a091e3a58ac6843b1a1411d87d315ce2ac45768d4911c220d44728921226a15bc2b6815b0c7e18c42798aa5150e10342fc9371170a59ec0da824702f609220b1c11515b62b7c27d8ae115d212040b18aed0e7e26520b1cae915c2058c0d0c02d15cd058ea418398822b2b6c56f8ae100762b742a4816315ce068457482d70dca2b642d1821b0fbe53dc3e0868504760b4c5438ffd0f5a045415c41a18b462b8456f8add0f9a49c45754163805a168a01dcadb15a200ec57381630fa20f920b1c03b15b6058c575872515da2b445dd8eeb158d058e57387d308a100ee5708adb0d6a058c576868f05aa2b743a4851b2e362bac49289230d0a20e444b88a1210a102c1908adf08c6162424c838f034226c456184d1198e00ec5528097171e08745588b0d2afe2b62190cadd15da15ac0f788ee85ab058c5768ad115b60dbc561872d05aa0d6456f42d582c61ad416a832115d50b56568816315da1ad43428589093218a41c7815b05aa2b1a1b7caed15a203dc1b78adf158e11442c58d0f0b3e248482a87e5188a2bac34296e70b125b641d692ec86df2bb41b78ad086b31b1c563416395b6058c1ac859915be2bac622890f22c213ec90a83998b3a2b621accadb15a21f341f2416395a22b8456e80010a920d6420d819d02c62b7c2c48399198e2eba0b1c54915a215ac0b1816f1e75106e1ac8ae115ba15240008ad1154a0e5c1cc81ef02de3d443d68f4a873316243e685c686b32b8456e854900020d641cc819d07663e3a1accaeb13522b64332879315a20d645588637158d097e12f87cf15d9097e56c8ae115b6097c3e98ae8881f245449192b488132bb457592c115c10ff644988972082245495a429795da2bac14b8ae687c71f24aa9882087c3158c20441d9a942076219bcff51e320cdc7ed43db82a6246a1dec2130f2e0c4c2ed436587b202021abc59501010d3685a926301fe0e1a09dc9e102750a163c986a280fb035414287f900f90d2680e8f23031e3aa21a1c04114790cbe0d48312834b069449090550c5a22cc2db43218f321f6a185cf9b1e0a149c7cb42fd851e0b4a0a3c147005d0bee36a828e851b0324352828c84ff1e5413f408d8d1202320e1c02903850b660698c7c81f71e5c07d42d5877a25320bcc1791f110b2e5798afc852b05c423e42878d920b2a06fc4cd01bd049637f812484df57f429b406986c201a212dc797167502ee1f080ba81cf039c40e424d80c23eca0a5c42f0295082633e836483fb09bc4cf41f7879a082206fc0df0895051628884708287011c126413b909204041438aac824f19ec25041058ba20412080ca770201047696484fe822b1bfc38a8707022a0e1c2be9386820b0e1c176880081f304b40998507020a0f9a06bc0d7054206746cd40dd8372104c259810681af2ff406e8f3d17fa05144fc9593028a366c4fc8bfd01f2019408e81270a4605144fc806501ae03e47c281f71f62050c5fe8d9b17363c340208fad04b63ea42a282fb1896140c0928319104201d47ae84ad027607f47d2941d10ce17b4726425b899614ec410858710e60a6403682d0824f05144fc806501ae03e40fb8fb117fa366c5cd8f0d023a0aac03a806d10e6049c29389b91f51049e09381f10b0e4afc09d87c9025507c63e485a282770f8c4c641279f5a128c23b8c3e823b0bf403a82aa81f305144fc80d70e0e01943e587570b4e168c263858681af2ff45cd811d01ae2ff40a28b971e1a) (ReplayFast.packedGroup 6 0x1d5c15f816d27460214087825b15f9043e0b7837508d614f442440f18f221a14af584c106c1003e06d818105e200ec3e982810f5a03c46488cb5036a08e41ce800e81e30a0406d85a500761f4c10c85650b1a1ea43d682f10076058414080f1001e0e7423d810f047627741e58b18801f05840ce8f310892003c0b7421985e20a0406d85a30eae1eb40c0819d0fa61cbc3c88c8b043203c4632836d165e044c1ce8ec484331f4c645868f0076310426c92af26e506d601d8c91196a2cf448f80f11899036e06d81b504321624140803b033a0f4c911807f0a2a058a10cc1b501b60bc40ce828104321dd404083af0b4e0f4c0ce846920ee30e210cc7d30e5e1e442d38b4f08d206740df85ef075e41dc66441bfaa9a06743c88255057e00ac49a809115fa1eac1a58cc8836b0bc439787d301b61d5c0da8597033a06fc31481db94b613ac7d641bf85e21cbc06d87570b3e1e4412a8292836b06743c887ad06da488c0da40db85e206040ce87d30e5e0a043c880db0eae04ac3d6836d0af606d62c48597044d04ae397859f0a061d5c0ce803b0f22165c1b6812b076e071404d828311a1036e01d819d0fa61cbc3c881b5037e076c10c85a708d20a541b185ef076e1eac1f882fd1ef20b6406d92e319f5036e06d8c6c852b0674255828388a603b457e4219833a1c1c3ba80810f5602042d3846907e2161c1eb851922aa133442441db8e5e1e445a795170e0e20a20dfc7ad037e215496b880c837f16243d487ad033a15e42d38cab07e20f5c95541b5953a08a4343857b0b4e0d2c279418185e21f4c1408c9d192e1e2c347821903020e7459880f1036a319c396811303b631dc3a484f90f6e248c44b89c707da06fc29782831929076e64e803b17d60f2414b41b585021f4c64b82f103020e7459880f103b608620c0c2810fa6325c10c803b036a32140b08129022606049a741b585021f4c64b8219193a0bc401d836b18ce044c14b8c77052a342c3a484f9036a248a14bc19d0fa61cbc3c887570b3e165c1b6812b0b1213ac52d8eca8257140c0ce8597153a0b2cb7a812b06f25b9a14ac281193a32548bd892318ee1e2c39684f905074e045f541b5836a0b7c5f541b5909632743c588c3036a27b4649959b220d086664e82f100762e1c10c8c1e85030bc429b427d88b6135c476803a831f3c04741818f1efd099610d8c52821f043c5d283931831097e1d495b50b55096e2dc8b4e81332a7433f85530a65012e3ab872f01761e4415f802b010a012c3e98b4f057a0c5c1e08c0b0f0e121412d85ab0e421634296809884a3058492794ea8493074c1288836848f0a04141423d8d62440a10fc7c10579087618d95ab0651081e06b8e8e83cf10e4ac341dd81ee17620e5c0f7060608da0e3c2bf0bfa0c4a0e2c3cb043d026e04d8b8083870a541c081bd86c215fc11f41a18eea06563c28194832f53ac3b888ae82c73ccc0f384be82af26ac24b8aca81ab0354121885e800b00144c5415188de00aa034c6b300d105362758faa822b1b0c367823e81d7168c2bd819d0101014e02980eb00d504463cb84bb01c2027c14640eb85ca03ac9179095063d039e424803a81a31e5c13e82350055014e02980f701a20d4c3e880e70db2232a073c05301a20d4c39d814d0fa6039c270835681cf03441a9873b022e0b9418e805301ce071436483290d2d039e039879701ce1b44362861503a65284122941e81cf053403987970da61a5c0408487091e08cc99d40d18fa61d8402982e501ee0bc408a807701620d442d4861f01a21cec18e88cb23d6072c3e886c902ae08d411781630d521094ab68a9302a2039c91780cf0bd20e1c1db80cd032e279c19982f7022206f20cbcb7716322e045bf8b790cde4f120a8c11506a2014c07b861f11960b9406891eb0162058c3548157045e1f4418e81cb0b521f4c0a88c5f18a2318462988df18ad05460a88c75190632040e3913a82a305440cb8b8119761a7c6484197961624843f281a1032e2ddc9678b7e83432fb49678bf4832f0f1c0ee8cad193e071c391939882c704541a880530c3e1f4417287d327761cec07b88cb245e164c04041578c3e014c1a887d101ee232c39d807700de070c3e982e50f2e0e2c161819d01fa011c0248156822b0b9407b8797022a1d5c054816b0b3e067c36f816306460994ac08aa30a3a424c15487d107ad058e3ab87970555055e2c88080822b0b9407b879702ae00d4271811482af0b9407b879709ca04562d081990229054658c8b1d167a2ca40ee8b34822b08dc3a985a680a70b94029831f0f0a0b940ab805382a2014c98440d18416081c18e40538eea1e5c02940b1842a1b8a02bc4d70b5d00ee02d80b10fa20344572805715d600ec56b8adb15da48fc94440d180b602c4570805715d600ec56b8adb0a3a52142e98ae307e6034432a8ad881a302c402d803b0a3a52142e98ae30c262b8456d805715d62b5c9b885ff15b9016e570805715d600ec56b8adb15ce311448b8889022a152456e80d115c64bbc2f9805a81a303440588adb15c204542a48add0eae151c02b8aeb15ce31144879161007618449b887db15b21e4c1a291f5290a105c56f919f0575034656d8ae1022a152456e805715ce03445f98ad8822b2b6c02b8aeb15c22b9c62289190fd200ec2d88ad681a32b8401d8ad715b6)) (q (ReplayFast.packedGroup 6 0x194c07680e907121eb408f819d03a200447bc8f9d19f601fc1c8411f800a1acc2d240ed81d200440e880050f220b4cb0394a50d0a1194034835f0b4903a60ce8011000a11ec1d7816f03de3cc2072c0112bcd023600281ee8023023400880050b4502363e6808c8147159c13a408d833a231c0088095000e004416b8005011a08142d1408d800a05bc0f78f3a8023028c3808687000a1e44076816f021208a454e81bd0f8a028c380800501da05bc0848687153a1e4411481bd0e121c54229912b002e021413a86cb0fba0044875809306fe056c046819d0b4a0e842648c0b0ad218741df801b131215145f880e903fe151c91e80e481db028c04687010e1204ac08f80ed029a06740abc3d3044605e20a6c00504520bb4175838909e617dc410412b8f220db208fc0ed0f5a0eac046819d01461c24380879106da2b245c78261023e0f4c0fd8f9c81db023429b40a3811a028c00340dd82ae17ba051c7cd0146141c06e80bd8f2202f206ec08d000d02f63978757046d028e05180bd033a0f4c111800503de3cca05ec2290d99028e34380050f2205bc0b6809307564b7404286930fc1023634380050f2203dc66383ad03a2023406e87dd0eae02f411b858d085a141c28280a3020e011c0cd84152a261a4c17140dd811a0eb466380f70d0e00143c882050eb60f9c0b780bd0a0e141405181070b1a10b40cd9513008e1052046ccc70e120ba417382e5011a04ac2ce87cd000a05bc38a81d1033a1a1c3c887c50b1a023c0239513037203741f5849b07f603b49c88b6481bb02343e282e705d2331c17280dd025600140b786870f221674047819d13f622ac01d412b800a1e4435884b90b190376046859d000a2082046c00505ca05bc38483ad198e1e4408f812b01ba02342c6412b8f221c5438481d10fba0014172816f05ce0ba40ce8cc708ce17dc2c6849b01da4e441558ac881470eb466380050f221c1c2838505017a00ac051858c823f00142d240ed875a1e444f28ac8817b00a401080dc800b0014076811f025605340da8a5b09d6058c05e819d037d058e0ce8163000a047c0da84eb14b6053409580ed037f3e642d385030eae0a220b1c11f000a06d452d8163001e03b45d8935b1a1506d63e9812a82c704ac3e9800501da00ec08f814d193a315434d8c4308ae003c5d58a5b192e058c5988687075a456425a892505622dd20b1c0050076047c0a68c9d18aa310c33a83a5110905363e6812b918e067408f800502560b5c04a806b14b60532095c59900ed047e09580f72dce047c032412b800e047e08f85890f9a067407683d31f39047e2c48685000a1d1400387cd0256169a076c11f04461f3403280ec823f03b403287cd01da1eb407683b703521cbc00285a70eae114c2cf82ed0752047c0ce83ab20d25bd456440ed800a03b40b187cd0b4e088c30b875703c5058e07680f72dce00140ce81630af61ecc33c81da82c703b41db9327044603b407b96e7033a0edc035859900a2001427581478c4200ea076c007000a03b483287d309d606740f0872f076e1e441b688550ea6088a08bc9f90bde3bc457d40ed8af6001c0ce872f01da545c655409b838a026a074c3b715c20df4ae1807f017b003c5db407f8792003c5ca400581d21eb4002859b00ef0674033c06b0fb9001605e8b9b033a166c00787910e5e1f4c00295170242047c5a794db00e6009407f8755277607ac1e9801b17290016074857b01d2165c0ce859b0b1211a4002907709e60f544fb803b00fe058a002c0bd0f22089400287d308d203a405e80670236302c2c4888b066a2e6c0da8597033a166c31c83d3028e00ec01b8959100e57ec5ac88d8800b03a43d487d308d202f4033811b181616240368073066a2e6c0ce859b00ee074c8698617004208b41e989f7018622ac0024077817a0c3407487a90f2201dc2bb84bc80ef07240da8aef01d202f42c483350fa6019c08d888b033a11a46058a3100e62e6c339872f0ec2166c007933b0c2e55a4a4283d303f2258c01d80cd055a256413c880680cf03a40ce81b5017a2e6c3398589066a1f4c39787610b36003c3c88027004a142c174827300ce045c9de875507a6424c3d484bd00ee07349228447290a10040ba807108520b6c0fc81be80ef1d54074819d017a2e6c3398589066a1f4c3b0800f080e4cbc12481f900ee01bc84384f502ea10dc0dfca310076033487382ac836b02f43c88184821f4ee429240bd81d206742cd858908d2043c83b80bd07a61ea41f840bd817a32aa0c0c57b1155043e2cd83d701d21624007810f13ee0604955961913022eda0c0c19d1955043e074819d0af605e2074c59b0076165c007819d021e331c0748181036a003c2cb803b021e06740748cc7037e086479e820702be06349718c1a8433318c595863d183106fe615815f1e7906d600785970076043c0ce80e9198e03dc3c8815b030206d46418c730a923ec416b8775030a06fa0daccc7036a306c5968397114a2f9a0daccc720ba2f6c1e1863d25c62caa0c0cc77183e327431e8b30821f2eac5db8ba7000e1f4c5d8971b124e1fa49cb8ba481d325543c883a905ca068404040db982e2db41dc8be2813b03dcb0c80e92c35003e04e82f105021f4c01d80db001e043c0ce872f0f22168c3ab8c6506da1832087c19d0e5e1e440b08f3d0b46) (q (ReplayFast.packedGroup 6 0x1a9c30c8d1b0fa21e543bb878305de122c1f085090152174c015823f29921b541e991a10106088c0fe400b800a027c30c8d1b00e21f4435a87950eee1dfc3c287830ec20f444fb9019203e406c21c80ad1fea0364101802905de122c1ee85090a1a3c7c020813d01620d04abe81a70806284c005901481631ad435286a1168e467c7f490170bc2286c3054029a03e406468d83550052008405880b70d4a1a84063930508423a947f48247202e12bc51540b78682069c0558403291607f2058c021203e3fd4101901901b2406c21c8d1b06aa1ad411c867d2afa124c13881c10d42031c1ed85d7212652d45ce84451dda091c0fa40ad800a1f441e8861913ee346c0318f88813f00140388783123a346c03186190fa21e5404f83d113ee3e2204fc65d0c960a3c1118f8880e3001436986c900e2027c30c824b0ae5027e3c280ad0fa251fc04087950da61b24038823f013e02c42bb848a81630f4c11181b101620bba04fc005015a1f44a3f877f0eee1e5428686d30d9201c411f86df067e092c04f82350466044450983d7035a00e499e82470056142424582dd070600dc5558ab7153e1d4455e40ad86aa1b4c3ca86c900e208fc3e887770efe167c0d8947f015a20bc11182ef07a602c607f810902f102b6a3f81b100ea0da41c1834d135501d617780ff021226aa038c07108d2118c1aa84ec80e31dfc3bb87d10f0a110413f80050f0a01c403a87db09ce00140d18356814f0014a674087800a029c1308087061102a61f4850b02a10286002879c8133001464d4097aab212eca9683f7012e08c43ca82c2812f556426184bb2a5a0fdc2d282310da60a1204ac53502610236940931680ff2e6c9024069800a0ed2025c5c51091009e06b920480230014638400f991e00160258027001e0044002858d04bd012e0078027075203dc00287910d0a012c2f3807f00d20d8486f87c3016d01a60138233001e0ea4008807f0e42023402587cd118e01a404a801103a2009c025826f05a601a43e682d7033a3dda046c07f02b6003c07b802700961f3413780690d0a001409481d100220b64584819711ad01fe007802707520884025c00f004e1a143a283a905ca074400887910fba0684046848b097a0c7404c807f045e08d405080972132126c02540a1804e01fc11a800f075207443ee808d01f600144964099801e009c17283a90f2207443ee81a100d203aca0f408d804e01fc119802700fe08d4117800f07521c1c1fa879105ca10b407b81d10fba068434287450022023404b9099093601b499d82bd0f061cea04bc01103a20b4c0348005004e003c1d48129033a0ccc4f382d90a920d3a046c069000a4e1a03fc00f004e0b941d4879103a21f740d0806901d60e2a034c00f004e1a143a283a901ee0b940e8879100d20c4c13b816b0216070c03f85e70fb901fe007802705ca03dc1d4806902d6004400286850e8a56d43908791062602a41fa842d00fe123c99d89f521361cec296812480ff003c01382e501ee0ea4034816b0022001434287452b6a1c841ff8791032a09dc0e8831300f20bf40e3808501160fd40ce84a501de180c19888ca80d307445eb4027833a00140b78026809701bc99d4027809601a4013807700fe07440088623001e03dc3c8821e804f012c03487cd004e074400889f909321a14b034027809601a403f87cd03a20394008862305a6003c00287910b1a0aac112811b0e1251143ab8027016257b484395df05fd01fe00781d1002226ac51985de8097012c03f87ad1ef101fe0258011066621fc5a98b9b082200ea025c04b002207440028c25094e2cdc1cb807f1e9a023403287cd041d02360e88005191617347a787c9196901fe0e88005184a129c00881d1166e0e5cb6a404b811a012c0088005012e01fc57885ea80ff00ec008807f00223cf43d68f31072e2cac27d890726ce2ce43e68b3c812f00ec04b8005183e307448f8f3d182a126c60c8f35269e48f445a851702fd01fe59883970d5615d2025c04b00d300140f787ad1e79012e00281ef1c7a3cc403487cd0ec2090c01d804b13560044002800f05e21e442d187570556089409b82f701aa2c8459e83cb034901a600281ef1c7a3cc4121803b03a2004400281ef29ee3ccc59083bb1639012e008800515e22c8a007c0070f9a1cbc007807f033a0744002879104b62b22007c537000a56ac03f819d03a200443c880070b4a168c3978757057e05b404c800f067e545c0508afd06c201a426082d302fa0e448b2856505e62d3417a400f81320014003872f0f22168c3ab82bf27464fd42d2912b2b5605bc0ce81d1002202b408c90b50096003c03986231eda29fc5e69164815b026400280070e5e1e442d18757057e05b42d2807f033a074400880a115fa22b41b080690f0613041698af913aa05f435d85650721026600280070e5e1e442d18757057e05b42d2816f033a005422987ad189603c404c81290536259a050c07f033a191203fc1d1000a01fc8958085002e05b408585370fba02f42d1407f80220284056868500fe03b403681d10a6e1f743978791093a03a443f8005077e16942d1823b08be133c57b83d708320434489802a814301fc07681d10a6e1f74397819d0f220be405087ab0f52045a076c0110f2202bc84c868505f101fe3e2800500fe0f5c359882080ff) (ReplayFast.packedGroup 6 0x22cc48c8bca8227054463e80a90e4a044c07b82e502962cdc9cd93331916243c219904126f5052e0a68b7b01521c94b0c8737076e0f346508bf10cd632d2089c19d1762044c2b2814a829b02a40a98c8b02ae316c8fa87690d3e22cc6508b3712321cdc0a6415782a6322c054906112424d9465a92ef188e086c9cd8b3682a7054463e85990081054664b85490b5a22f4450931717e105369918bb082973b3ca8b9051004d011e02383ee8187007c06141499156488c42440df81be05ca067ca312b02033a0a0c73101ea18540204117822e02fa08fc62324de03e42df8a911155045e1898068811b0b8460a402f8066090200cc019016e067406b80271d1e25b47ce844303e1006600c8c67011a1c9407b82e5022e067408f83130e7a1f041b585a7005e11a41eb83f10cc24d0c64e408d813200660a0801901ee0b9408b819d2c360e3c046811f80ca1e5c38381a90aee16041b9802728ee0b043c387c9023d023618987c1167a31cc6418bf7011a49320a0c01901ee0b9408b819d0f2e02ac3e082370b6615dc013401981ee0b9408b81410031045e2cf80648033045c00c801082830b94b0d80f702824edc487904126d645ec0a48be725822f920a4c0f711322fba0a0cb2b11aa4b0459c859f165904f62b5816502de4d7a09bc84f067904c689a87e50f3d01160228a11132e40da026ca17009a052c81d412b9e5a3dc40c68e8082531dfc21540d381a6031c584944f29d5018e031925b0719047e08a80408233088c31340f580161e1a03fc0d700fe2692031c22f259901865cd88488063028401b400d816e002e3bb877f0f2a002c0ce803100c203d42bd85772c36122c0e5830702321f243e2859b13564fa400688ab26ae018a08cd61b02ad03d600581190b0603d40ce83530eee1e5415589a4823303d400583530eee1e54155819d03962bf207ac77700160464018879501ea0c4c245858705d224d207ac1190f2a1c54281850b0a1208ac07a86430f8a0b3402040f58a2209ac1e040618f2a10aa018c795006215dc24187770016072c189857b033a0d4c3c1807b00c203d4020811f098a08c448e8413294a524c164411f87a227dc0bc40f58f06002c1a9819d006215ec3ca85770eee072c241807b0626028403082f10efe1e143e283bf1d8a3cc44d580dd14f23e3c24d887f001a3ebc7c58f6f14762d2c101851701e9018626880dc80730f4c1f783d680631e143bf87770016067409487d102561ad43ca87830ec2047c189832f0a0614242c18581033210ac030830f088a0b0c01c83d707c61f5c1f782fb080e224421b89a510fe09a4abf82a9144e42bc2ee8fb51ef20d0c018412b8f2a0c4413982af0a06020208fc77f0eee002c0ce83530f2a0aac08f4129833a002c1a987950eee1dfc02082ab0f920cbc08fc0bf002d046e025803a8233160414c4019a5c602b2002c0050031029600280a4822f0014959410d800a06aa07dc0050c3103c6002887681df00142b940ed800a2832075c005061103a600292e481cb001425b40d5800a5a5a063c0052441031600287de817f00141d940bd800a2fd205cc00516fd02de002858e8163001461440af800a317a056c005190102ae0028cba81530014659409f800a2ed203dc0050b29008e002868a804300142c8400b80161ddc3bf809f0042160c22940218efe1e54215809f0076002c3c1802101521f442cc87c90f8a06a403a848b0af20d5468d837700f6425445584230192008c153886104160d144d640a980421dfc3bb809f001602a41b883dd0b4d02a600280210efe1e54215809f0076002c03a85790fb60d5484a88ab01920cec1da4021800a027c005859b00421f6a04fc0050762002a041c005076101ee226926e80eb01846248363071a11b4237802b85da00aa010c32b0769002e005877f0eee1e5421a802100e3067400bc5ef0c0e2bf2005ccc1000a002c0108619002e05242bd87c9006e00ea00bc577000a008430c800b0efe1ddc3ca843509160d545368999265249b43ca83bf002e1f242118037054a018e0a081788017002c020c0050fb50096002807a804300140058355004a1e5401d802129424cf401592770a12122c02087db212a166c062818080834cf4a50802b08da142493b83550f2a161c4e79095195600a615088488043002c0028020804b0014a4c80218f921f6a005c0710fa21e543bb877f0f060d540058029123a25d40128041057e0214980954b27fa008405f83d729425322020c91d06aa0e243eb8040809b10ec21e8430808324741a0957d015d00c6101860a80530d543658215017216142bc804c804b0d5401290b5212a32aa012c0050fa2002c0388783123a0e244ba824d0b2a13141eb400b8f2a1ddc005877f0f0601c43c287d1013e142c245876104e60a8c014802506aa425403a402986aa1e5401486cb06820f7a014c005003e009430c83550d6a25d4a9b802107a227dc80c901f20363c7c776843901b2080c4ae804100624f942e194c9207d00863ca84c5067602aa005c09f06aa01c43c1800b0d4e1314014802100c606ec055406383e600a400586a7013e1e5404186d500c6161411f4083902e13143538071034e0794153948b041626b404140639a360d5419c80631355020e00287d10eee1dfc3c283dd03664ca40a983568053001404f800b098a)))) (q (q (ReplayFast.packedGroup 6 0x42eb83805a8213047402d410589de016a07cc91d00b5039e262805a81bf0b0c02d40d38926016a063c48d00b50316143805a81870b3c02d40438086016a060c7d700b502e61f7805a816b0f7c02d40af8fda016a054c20900b5027e133805a812f0cec02d4087ab6e016a03fc31500b501f6abe805a80c31ad406240418d6a010202ec7d100b5016636d805a80af1b5402d40518d9e016a027c6c900b5012e353805a808b1a9402d403d8cfa016a011c67b00b50046163805a800b008c02c80050022013c02d402380b200f40028797079a1ac4022838f00460b142268d7910e600ec0ce804b00a2040c02a4051879a0114011803d000a01640ce803b1af2098403f4023807a188c1e6800521c6008c028803a804700f4062800500b60f340228aa70d6201643e0879700ae0174324806109d2008a030c005007a0f34022838f0c46438c02b8715271e13f4099811a80bb1e5c37f87c10e2a4e3c15f85a100aa0fc202bc3cd00ae0112015c2eb0055008e06f8a912d1a008a02cc03d000a1f043cb805b00b20f3402e85e3008a0314005860104c6008c39887bd15de07dc54880f480b3016401e80050022016c2cd898727f6503c9ff84fd1f5900f601e80050022016c02c8061079a013a030c061000a00f402c80210b3a00ec0ce8b9728720322030c005007a0164010809f01ae052a02cc19d000a1f042cd84eb0f92166419780e92872051a01ec7c90079013e027803a807b0314002803b008a004402d803d0f821e5c22982bf03524e8c02c403d833a001427e803d0b3601f201ec0050ef600ec0ce84fd00b6004401e80598296013e5ba8b73123e2daa01ec05b012e07a2002c7c10f2e01841e686b1045e016402280c5010e00140a5803d27460a8415f810b01ee1cc408b8325110100160308087033a016c1e68045154e0e3c06280590f82013c054811700d2188c0859431000a4e0c9d1800d023502a60308087033a0f3402280c500b21ac43cb821b053e490c489832900f2040c2dd80e6810f08bc35883cd271e035434480c0809f01843cb804f018a1dec1e68045010e016435887c108a60afc057832900d2001405440af879a244a054c10b014e2944251406181520044057806100b62dbc0c4859916e102be00880b9013e1abc1ca801100762dcc04f801116324edc4879161039e1d62054c01116e9027e0088b7500222dcc02d801104fa2db2030c011017101663e083cd06b6178c08b804480a31674022838f00a213f4921804b088601a2028c2d3018a0114b39811f0e024e3a002c715000a141c29e819d2746039a022c0512c32004402d80450d5e1ac45b680b916ea22545ad4045813e014402292dd05da016401d819d274605b427e8061010a2bf204fc05100b2166c0ce87c5008a03142bd807d82aa061a028c0512b8603bc03e40998692553c7c8407d80b20674039c0a71f2101460088b1901720e8c02d8011163219a45b082d300b2056ca5087c1018a1f14039832f05ca067c644805101a60cda039c0b916c22c64a508b5b05be1c9c82d8917122a24648e7884b0fd201cc0eb8b77036e24dc2a88fcd06022de41968a412b4a040c4fd40738e621e5c3e082bf16ea050c9ae8b6a80b300eca50801100b6585499393b307120e1c062864b0ca61c041768b7516322d6c5b080b90f12416c1cf8917121e222403986690e4e0164b47814307da2dbc5b594630152156a039d3b316324c9c5ad80b9073e52840eb8b77036e3d047e6818b1eb204147884045a9424b741768328802309ec00882d3008a586c2b493ff27f64e44062805b0f9200ecb0d93b301d201cc55389a12cf901ce07488ab05da04b2022c7c9002209ec9ff82d3008a031411482632aee1e5c3e2851900060154ad5835d0206042c2dd813a808b004413d9391018a1e5c3e082d32c320b449ff8229070a0bb43e280550952087427e8afc802306743e4804501861e5c0628129002201f404c93b3238201cc471814c8133016c1598b2f04f6031c1a7803b17361cec0778161163603e444a859d165101f699e859902690046062805b00761f1413d838f0022166c2cc81a9025e015c18d815509aa01f462a8ca7015d01f605a8e8a80af1f0408b4011871e016c01d8123056a0acc13d8011069e031c59789d10262243c45d916100ae2ca42ce81cf165900461c7803b2c3200441458bab0132321463b87270cca0942008d619007601f404f800f0892004203ec9d112321fa403e85af26ba135c1328c4080fb274448c8815121e206401d891f02c2060c0c8807d032503e602d80c70cca034a022c03b008a03e2080c57b109103e645580a7109103362028e8e808b016c06180c5056e09ec3cb9559008a256406482e5019a4ecc0778036819b032417682e518921f14034832909aa2a042cd83c51af23e72064c387003203a2022d5590f8a1d8492d927d0b36132c2ce806f27460004084810b01fa0d7422284bd26c6107c02681ed019a029c022810121d1030e01d80c30f92067412b80a71ef1030e3e4803b033a09ec061812b22aa166405b8f788187030c2ce806301921c0403680f8818704cc09a806d0185054ead581d482a31dcc1de414dac320762043c847010d052e1e6823c824b1c34092411383ba279202dc05b18d902a627c948080b7016c0548113184a054c6458165269e) (q (ReplayFast.packedGroup 6 0x14000806b000e00943cb80e901fe0484931806d2cfa21cc4e583770229003e38080f701920092003c77d006500165cd803b033a009a000c06100a600040ce80410f92035c01d4001833a003c02980011736001c0868004800f1e4c0324005800e003c01281dd0ea60102000c0530076003c05b87950af2002c0208083000a1d4c55387c5000216642cd8025017e137c288844d01ee22ac0ac89590f0e0384560803480b701b41df405380a61ed4020405380820014029859902dd014e02980ab00a600ec002815b001e0e3c05880bd015a0eec40d92f680a7014c020800f000a19941c7816f0002253a029cc9d000a2fac5708c1f18ee085c63340338eea21c405b879504e5006e0a790db00361d5c3bc8080803704940bb400f801e00cc02087930449003e020819d00661e4c0028753004a03dc13980530f0e00ec5cd800f00b62f6c5b080bd0cca04da007c03b000a003c5ed80bd02be0e6c7c892231e61003e3588005004a1e4c02f80a10a7e12e4041801b29ba023401d83bb073604f418580ad0b32003a02fcf7d1e060cb40418f8880b70f3c106801a80a71e4c0c2404f80f6005e2f7801701b901360398037816e17ba019c041006e02dc2bd859b0066067408f89aa806f010400287930ea6009407b8070806700042bd819d159500660348019017d005e000819d00ce005c2bd819d08c600043ca8033004a4ed401d803700d203bc4d5887f012a275a01bc04104521a2405c8123002a032a019c00109a2067400b80410aee1e5407b857b0f021dd40c28313006600ec29c822311560a844d1403388c61e541e880e7026603e200bc19d006601ac01d857b08c611cc0008795001600dc026804f04463e6c7bf8053017e04747b88201002e268c12c814d01d9005e06c803b17360c6400b405384463ccc01d817902322e6c0bd88ab0542391a027c03b00324ef2026c025017203a438087092cfa0db408a8377013605e201bc03308c6000401c40338002010200bc0331eb500062cc804d0b3600b40028795006e1bfc38385830aee016c00087c9002d0006268804d006e15dc28486ff0e0e00b40008053118e03d4027805b18ce118c002909d00be339c0788cde80bf134402680370aee142437f8707005a000402988c701ea013c84e871500b6001424283230049016e01685770b06118c00287c5017e1a2402f4053806e15dc016804d0b36135c029819d0f923e740168005017e0d6c06d4053805a00dc2bb85830e0e1bfc2cd80050f2a1f240ce8017802e27e4a548098806f00b4000804d000a1e54268802501ee00fc3a980f5046e0ba401b92232c6624d4027c4a30cbe532a01bc03f033a1e540168005004a1d4c26f803b009a166c2318037017e1a241ad87c50106023c0a44037833a00ec00287c5010600dc0a480a127d22b04a4d8689049e09d2026c59b09aa00b2019c0331e6605744558f050542079c72387fb198501260d4853d0b4500fe03b80610059007604f91b28023017403540038006001e00280408007001c3cb803d00ba00741bc8003225656ac008803f020603442d2403f80a6168a008c77d0295000e00e800700ba08a40698003002a169a001c01d002206741ba803b020200f4114803f009e000a01fc57b000e00740ce800b0f2e2e6c09f822901a600441ba837900ba08e42d3853d0a82161425e804d023a289c7bc8e8f019a3ed401f820303ea3b3a00ec06f003a040c0b68585000e1e5c00e8103009208a408a812b0b7a03041c240498f2e025200ec06f000e067402e803b0ec208a43cb823900b61dd43c2877d057e02ec39d813902da034c054806324b615742af83dd01860bac1bf80870092143c5df818f01be287400d801c80df00f41148797012602140514063845200f4091405b800e017401e82290246001c02e82290f2e016c03f85a50eae1e5c0b3816908c6140c06f857b0a8a18bc093405b800e1d5c02e803d0452582c02d800b0a06078c0a08151015259f4420405bab6a014e003875704521e5c2d28129018e041c9c9401186ea0de41d3803d000e08a43cb81110542016c3288011026a55dc92d806f025e04c406981528023004409680af025e0c92003c053000d016e1148797018e025c031405384521e5cb0d83a721be018401e805301f6042c04392c7013a0a840aa812b00fa01e407982890a3e016a0aac229074e030486f40fb80c20044079c229074e437c01683d6813300ec9f48aa91155020e3e48040804b06740aa816f010603cc0b080fb004a055c04c416182c2020c07d8118813305bc2bd803b195606bc04c416180ba001a0abd51702a900d622780352ae6084c440415581060552032c06500761c0c386879513e2169400a8545099634aa06bc0d71d1e25b47ce4155833a03ec01d80f3006e41444d581791e62362c0c682a11d09053608a967c821f17bc4d2829d04da043a0a5c25d0b45016e375805a800b1ad40024047808e016a093c12700b500e601c805a828f084402d40258d6a0092051c0a300b5014e029805a822b045402d40d181a2016a0a1c28500b504ee2e0805a8223044402d4135851a016a099c2fb00b504c63af805a805b00b402d412f834e016a096c1df00b504ae2ac805a82530d1c02d40b38166016a009c01300b5048e166805a823f1ad4654411d8a42016a035c06b00b5) (ReplayFast.packedGroup 4 0x4035805d001a00f400380250076048c3cb87570032005400983d7071a003c02185a500ea03d42bc8114802700943cb8001001a00f4035805d000e048c01d80050096007c2d28021002608ec1fc89a5028e02d4052877b00b5007e3cb800d0002025c02580050a0611bc23685790056043c25e814680330094000806b00ba00340038005006e02a40654017822a03d2006c00d000a00640038001004e4ea401180e30112050c00f880110fe00ec00b932d014200e41118bc4804f00142f7804f016d005e0028017003306744d5401780020094003838b05da507c1c487c90196011c07780c10f2e00ec43f93a9021251d44eb4007800a192c32d8653033a001c00c89ab087e005c01b4019800e003600c803a800f067432e86530cb600040958097000e0964016800507a227dc4d1400780021974329812b004a067401f865b000a17bc4d58253028a02cc3c1807c800b0014000803b033a01ac02e8007001a0f4c06083d70f2e08bc010857900160454095967d00324eea010c0010b4a01fc010400d800206740358b9b001a00ec455800100ba1c0c3ab87730b4e0114261810500fa03e407580d5006100360028001033a01ac013800d0076003c5cd88ab000e017408683130f0e088c02c8d8f054207740898030804f06745cd803b1156))) (q (ReplayFast.packedGroup 3 0x46cc0678f9d10923ebc86b81c5099619cc0008f7902ea00bc8e14013814e0012006c0050002006c00687010e120e0c05d81150f0d0036a508005070a003404881a106c9002603b800502e200041ba837f0182002407e80a7048a006c028800d03420c14040400980020304002838106ea0edc03b800302e2029c00982cb001203bc15080c502760c9c09790d2802700141ba83b70002029c026801d0595003e0028171007600a457e400daa2e0012003c00100d6001401d85a32b56110c1ec808b109100160ce800d001e586c07b800100d6017401e8007000a0f4c111812302f23e743ab8015016e15e46c78016801f) (q (ReplayFast.packedGroup 2 0x54072812321260b2c32182a7013500660048013001a005c007838f0235005e009800d0012001400191c122aa01242a1806d022e221a00ac00502e20004abb80570521003601d807700122e6c00280fd000605c40008055002600341bd80691a960c6406f811501ee001c2df832f0246169c3ba802300ae) (ReplayFast.packedGroup 1 0x674000801100060014911836707a6000e002800302e200ec0008077001200340098017001e0dec03480f7000e0cbc00c83790b0a002c2cf87550542)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36955 : (runProg 6 (evenMask 217) (s36955,get4 s36955 0) p36955).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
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
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [15] [48, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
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
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36955 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3413,Z7688,(R u1 Z4 1)⟩,⟨(R u4 Z987 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1760 u106 106),(R (R Z5472 u91 91) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2670,Z6549,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1134,Z4674,Z1134,Z1134⟩,⟨(R Z1949 u46 46),(R (R Z5623 u32 32) u96 96),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R Z6934 u16 16),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3860,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,(R (R Z5018 u79 79) u106 106),Z1313,Z1313⟩,⟨(R u57 Z2100 57),Z5808,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2934 121),(R Z7191 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u46 46),(R (R Z4261 u32 32) u96 96),(R (R (R u14 Z675 14) u16 16) u46 46),(R (R (R u14 Z675 14) u16 16) u46 46)⟩,⟨Z1487,(R (R Z5246 u32 32) u96 96),Z1487,Z1487⟩,⟨(R u111 Z2332 111),(R Z6298 u16 16),(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨(R u128 Z3095 128),(R Z7438 u16 16),(R u128 Z3095 128),(R u128 Z3095 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,Z7742,(R u65 Z29 65)⟩,⟨(R u53 Z1038 53),(R (R Z4453 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1814,(R (R Z5515 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2713,Z6666,Z2713,Z2713⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨Z1172,(R (R Z4906 u79 79) u91 91),Z1172,Z1172⟩,⟨Z1971,(R (R Z5639 u32 32) u96 96),Z1971,Z1971⟩,⟨(R u117 Z2833 117),(R Z6978 u46 46),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3882,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1338,(R (R Z5102 u32 32) u96 96),Z1338,Z1338⟩,⟨(R Z2162 u46 46),Z5998,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2950 57),Z7252,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z4300,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u14 Z1519 14),(R (R Z5340 u32 32) u96 96),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),Z6354,(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7462 u16 16),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3546,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1088,Z4496,Z1088,Z1088⟩,⟨(R u68 Z1851 68),(R (R Z5590 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2736 53),(R Z6781 u16 16),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z323,Z3762,Z323,Z323⟩,⟨(R Z1208 u32 32),(R (R Z4937 u79 79) u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u111 Z2011 111),(R Z5671 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2883 u64 64),(R Z7070 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4080 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1396,Z5129,Z1396,Z1396⟩,⟨(R u111 Z2233 111),(R Z6110 u16 16),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 Z3001 57),Z7310,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z891,(R (R Z4344 u91 91) u112 112),Z891,Z891⟩,⟨Z1568,(R (R Z5375 u106 106) u112 112),Z1568,Z1568⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6426,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨(R u128 (R u111 Z3243 111) 128),Z7510,(R u128 (R u111 Z3243 111) 128),(R u128 (R u111 Z3243 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3585,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1116,(R Z4572 u106 106),Z1116,Z1116⟩,⟨(R u117 Z1903 117),(R (R Z5607 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2753,Z6839,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z367 68),Z3806,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u57 Z1242 57),(R (R (R (R Z4984 u32 32) u79 79) u96 96) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2059,(R Z5755 u106 106),Z2059,Z2059⟩,⟨Z2908,Z7098,Z2908,Z2908⟩⟩,⟨⟨(R u14 Z603 14),(R Z4151 u106 106),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨Z1447,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1447,Z1447⟩,⟨(R (R Z2289 u106 106) u112 112),Z6190,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3052,(R Z7411 u16 16),Z3052,Z3052⟩⟩,⟨⟨Z940,(R Z4382 u106 106),Z940,Z940⟩,⟨(R u65 Z1692 65),(R (R (R Z5431 u32 32) u91 91) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2623,Z6498,Z2623,Z2623⟩,⟨Z3319,Z7578,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R Z7701 u46 46),(R u1 Z14 1)⟩,⟨(R u68 Z1002 68),(R (R Z4437 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z1764 u106 106),(R (R Z5493 u91 91) u112 112),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2689,Z6581,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z208 65),Z3675,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1151,Z4692,Z1151,Z1151⟩,⟨Z1954,(R (R Z5627 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u117 Z2789 117),(R Z6939 u16 16),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3864,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1319,(R (R Z5029 u79 79) u112 112),Z1319,Z1319⟩,⟨(R u121 Z2126 121),(R Z5844 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2938 121),(R Z7196 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z716,Z4266,Z716,Z716⟩,⟨Z1497,(R Z5261 u112 112),Z1497,Z1497⟩,⟨Z2382,(R Z6310 u16 16),Z2382,Z2382⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7444 u16 16),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R Z7787 u46 46),(R u65 Z33 65)⟩,⟨(R u117 Z1058 117),(R (R Z4458 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1818,(R (R Z5519 u32 32) u96 96),Z1818,Z1818⟩,⟨Z2717,(R Z6694 u46 46),Z2717,Z2717⟩⟩,⟨⟨(R Z276 u78 78),Z3730,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R Z4920 u79 79),Z1178,Z1178⟩,⟨Z1975,(R (R Z5643 u32 32) u96 96),Z1975,Z1975⟩,⟨(R u117 Z2843 117),(R Z6997 u46 46),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z515,Z3886,Z515,Z515⟩,⟨Z1344,(R (R Z5116 u32 32) u96 96),Z1344,Z1344⟩,⟨(R Z2210 u47 47),(R Z6042 u16 16),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2954 57),(R Z7279 u46 46),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4309,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1533,(R (R Z5344 u32 32) u96 96),Z1533,Z1533⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6374,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u128 Z3198 128),(R (R Z7470 u16 16) u46 46),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3564,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1099,(R Z4515 u106 106),Z1099,Z1099⟩,⟨(R u68 Z1859 68),(R (R Z5595 u32 32) u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2740 117),(R Z6787 u16 16),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z332 u79 79),Z3778,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1215,(R (R Z4955 u79 79) u91 91),Z1215,Z1215⟩,⟨(R u111 Z2020 111),Z5677,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u128 Z2893 128),(R Z7074 u16 16),(R u128 Z2893 128),(R u128 Z2893 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4104 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1415 u32 32),(R Z5154 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2243,Z6125,Z2243,Z2243⟩,⟨(R u57 Z3011 57),Z7353,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z899,(R Z4356 u91 91),Z899,Z899⟩,⟨Z1572,Z5391,Z1572,Z1572⟩,⟨Z2582,Z6450,Z2582,Z2582⟩,⟨(R u128 (R u111 Z3247 111) 128),Z7517,(R u128 (R u111 Z3247 111) 128),(R u128 (R u111 Z3247 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3593,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1120,(R Z4584 u106 106),Z1120,Z1120⟩,⟨(R u117 Z1911 117),(R (R (R Z5611 u32 32) u96 96) u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2757 53),Z6888,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3828,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1271 121),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,(R (R Z5768 u106 106) u112 112),Z2072,Z2072⟩,⟨(R u57 Z2918 57),Z7122,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z645,Z4188,Z645,Z645⟩,⟨Z1470,Z5231,Z1470,Z1470⟩,⟨(R (R Z2294 u106 106) u112 112),Z6206,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3073 u64 64),(R (R Z7419 u16 16) u46 46),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z966,Z4406,Z966,Z966⟩,⟨(R u65 Z1703 65),(R (R (R Z5435 u32 32) u91 91) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2645,Z6510,Z2645,Z2645⟩,⟨Z3337,Z7588,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3452,(R Z7723 u46 46),(R u65 Z21 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1788,(R Z5501 u91 91),Z1788,Z1788⟩,⟨Z2694,Z6606,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z218 65),Z3694,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1158,Z4704,Z1158,Z1158⟩,⟨Z1962,(R (R Z5631 u32 32) u96 96),Z1962,Z1962⟩,⟨(R u53 Z2809 53),(R Z6944 u16 16),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z447 14),Z3874,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1326,(R Z5045 u79 79),Z1326,Z1326⟩,⟨Z2140,(R Z5895 u16 16),Z2140,Z2140⟩,⟨(R u121 Z2942 121),Z7205,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R (R Z727 u16 16) u47 47),(R Z4274 u106 106),(R (R Z727 u16 16) u47 47),(R (R Z727 u16 16) u47 47)⟩,⟨Z1505,(R Z5297 u112 112),Z1505,Z1505⟩,⟨(R (R Z2398 u78 78) u112 112),(R Z6318 u16 16),(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7449 u16 16) u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3505,Z7810,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),(R (R Z4465 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u4 Z1828 4),(R Z5552 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z6727 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,Z3738,Z281,Z281⟩,⟨Z1182,(R (R (R Z4924 u32 32) u79 79) u96 96),Z1182,Z1182⟩,⟨(R Z1998 u47 47),(R (R Z5647 u32 32) u96 96),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2847 117),(R Z7027 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4056 u79 79),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1352,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1352,Z1352⟩,⟨(R u111 Z2220 111),Z6062,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z2974 121),(R Z7297 u16 16),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5348 u32 32) u96 96),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6394,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3204,(R (R Z7479 u16 16) u46 46),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3570,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1104,Z4532,Z1104,Z1104⟩,⟨(R u68 Z1864 68),(R (R Z5599 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),Z6794,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3787,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1229 u96 96),(R (R (R Z4966 u32 32) u79 79) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2030,(R Z5716 u106 106),Z2030,Z2030⟩,⟨Z2897,(R Z7080 u16 16),Z2897,Z2897⟩⟩,⟨⟨(R u68 Z587 68),(R Z4118 u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1435,(R Z5176 u112 112),Z1435,Z1435⟩,⟨Z2256,Z6142,Z2256,Z2256⟩,⟨(R u57 Z3015 57),(R Z7388 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z911,(R Z4366 u91 91),Z911,Z911⟩,⟨(R (R Z1601 u91 91) u96 96),Z5407,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2602,Z6466,Z2602,Z2602⟩,⟨(R u128 Z3295 128),Z7526,(R u128 Z3295 128),(R u128 Z3295 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3599,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1124,Z4608,Z1124,Z1124⟩,⟨Z1919,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1919,Z1919⟩,⟨(R u53 Z2761 53),Z6904,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z387,Z3835,Z387,Z387⟩,⟨Z1288,(R Z5004 u79 79),Z1288,Z1288⟩,⟨(R Z2080 u112 112),(R Z5778 u106 106),(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨(R u57 Z2926 57),(R Z7133 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R Z4201 u32 32) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1474,(R (R Z5238 u32 32) u96 96),Z1474,Z1474⟩,⟨(R (R Z2319 u46 46) u47 47),(R Z6234 u16 16),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R Z3078 u64 64),(R Z7425 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4421 u32 32) u96 96),Z970,Z970⟩,⟨Z1726,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1726,Z1726⟩,⟨Z2660,(R Z6517 u46 46),Z2660,Z2660⟩,⟨Z3353,Z7635,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3460,Z7735,(R u65 Z25 65)⟩,⟨(R u68 Z1016 68),(R (R Z4448 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1802,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1802,Z1802⟩,⟨Z2706,Z6634,Z2706,Z2706⟩⟩,⟨⟨(R u14 Z242 14),Z3712,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨Z1164,Z4722,Z1164,Z1164⟩,⟨Z1966,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1966,Z1966⟩,⟨(R u53 Z2819 53),Z6965,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z487 u78 78),Z3878,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1331,(R (R Z5060 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2157 u46 46),Z5974,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z2946,Z7228,Z2946,Z2946⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4290,(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1509,(R Z5321 u91 91),Z1509,Z1509⟩,⟨(R u111 Z2439 111),(R (R Z6334 u16 16) u46 46),(R u111 Z2439 111),(R u111 Z2439 111)⟩,⟨Z3158,(R Z7455 u16 16),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3531,Z7825,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z4474 u106 106),Z1076,Z1076⟩,⟨(R u4 Z1836 4),Z5585,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),Z6755,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z303,Z3758,Z303,Z303⟩,⟨Z1198,(R Z4933 u79 79),Z1198,Z1198⟩,⟨(R u111 Z2005 111),(R (R Z5651 u32 32) u96 96),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2871,(R Z7053 u16 16),Z2871,Z2871⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1363,(R (R Z5124 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2225,Z6078,Z2225,Z2225⟩,⟨(R u121 Z2981 121),(R Z7301 u16 16),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z885,(R (R Z4330 u91 91) u106 106),Z885,Z885⟩,⟨Z1564,Z5352,Z1564,Z1564⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6414,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨(R Z3233 u64 64),Z7501,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3577,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1110,(R Z4556 u106 106),Z1110,Z1110⟩,⟨(R u53 Z1879 53),(R (R Z5603 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),Z6809,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3799,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1233 u96 96),(R (R (R Z4980 u32 32) u79 79) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2044,Z5740,Z2044,Z2044⟩,⟨(R u128 Z2902 128),Z7089,(R u128 Z2902 128),(R u128 Z2902 128)⟩⟩,⟨⟨Z595,Z4134,Z595,Z595⟩,⟨(R (R Z1443 u91 91) u96 96),(R Z5193 u91 91),(R (R Z1443 u91 91) u96 96),(R (R Z1443 u91 91) u96 96)⟩,⟨Z2264,(R Z6176 u16 16),Z2264,Z2264⟩,⟨(R u121 Z3036 121),(R Z7401 u16 16),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z916,(R (R Z4372 u32 32) u96 96),Z916,Z916⟩,⟨(R (R Z1605 u79 79) u91 91),Z5416,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2610,(R Z6478 u46 46),Z2610,Z2610⟩,⟨(R u128 (R (R Z3313 u96 96) u112 112) 128),Z7567,(R u128 (R (R Z3313 u96 96) u112 112) 128),(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3639,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1128,(R Z4652 u112 112),Z1128,Z1128⟩,⟨(R Z1945 u46 46),(R (R Z5619 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2781 117),(R Z6917 u16 16),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3841,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,(R (R Z5012 u79 79) u106 106),Z1305,Z1305⟩,⟨(R u57 Z2086 57),(R Z5787 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2930 121),Z7179,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4214 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨Z1479,(R (R Z5242 u32 32) u96 96),Z1479,Z1479⟩,⟨(R u111 Z2323 111),Z6254,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3088,(R (R Z7430 u16 16) u46 46),Z3088,Z3088⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z4428 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1738,(R Z5462 u91 91),Z1738,Z1738⟩,⟨Z2666,Z6534,Z2666,Z2666⟩,⟨Z3373,Z7655,Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3417,Z7691,(R u1 Z10 1)⟩,⟨(R u4 Z989 4),(R (R Z4433 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1761,(R Z5476 u91 91),Z1761,Z1761⟩,⟨Z2671,Z6550,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1135,Z4682,Z1135,Z1135⟩,⟨(R Z1950 u46 46),(R (R Z5624 u32 32) u96 96),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2786 117),(R Z6935 u16 16),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3861,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1315,(R (R Z5019 u79 79) u106 106),Z1315,Z1315⟩,⟨(R u121 Z2121 121),Z5811,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2935 121),(R Z7192 u16 16),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u46 46),(R (R Z4262 u32 32) u96 96),(R (R (R u14 Z676 14) u16 16) u46 46),(R (R (R u14 Z676 14) u16 16) u46 46)⟩,⟨Z1490,Z5247,Z1490,Z1490⟩,⟨(R u111 Z2334 111),(R Z6302 u16 16),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨(R u128 Z3096 128),(R Z7439 u16 16),(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,Z7743,(R u65 Z30 65)⟩,⟨Z1044,(R (R Z4454 u32 32) u96 96),Z1044,Z1044⟩,⟨Z1815,(R (R Z5516 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2714,(R Z6673 u46 46),Z2714,Z2714⟩⟩,⟨⟨Z264,Z3722,Z264,Z264⟩,⟨Z1174,(R Z4907 u79 79),Z1174,Z1174⟩,⟨Z1972,(R (R Z5640 u32 32) u96 96),Z1972,Z1972⟩,⟨(R u117 Z2834 117),Z6985,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z493,Z3883,Z493,Z493⟩,⟨Z1339,Z5107,Z1339,Z1339⟩,⟨Z2189,Z6010,Z2189,Z2189⟩,⟨(R u57 Z2951 57),(R Z7253 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4302,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u14 Z1520 14),(R (R Z5341 u32 32) u96 96),(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u112 112),Z6358,(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112)⟩,⟨(R Z3183 u46 46),(R Z7463 u16 16),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3547,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1090,Z4500,Z1090,Z1090⟩,⟨(R u68 Z1853 68),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2737 117),(R Z6782 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z328 u79 79),Z3763,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1209,(R (R (R Z4939 u32 32) u79 79) u96 96),Z1209,Z1209⟩,⟨(R u111 Z2012 111),Z5674,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u128 Z2890 128),(R Z7071 u16 16),(R u128 Z2890 128),(R u128 Z2890 128)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4084 u79 79) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1398,(R Z5148 u106 106),Z1398,Z1398⟩,⟨(R u111 Z2234 111),Z6114,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 Z3002 57),Z7323,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z892,(R Z4346 u91 91),Z892,Z892⟩,⟨Z1569,(R Z5376 u106 106),Z1569,Z1569⟩,⟨Z2560,Z6430,Z2560,Z2560⟩,⟨(R u128 Z3244 128),Z7512,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3586,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1117,(R Z4574 u106 106),Z1117,Z1117⟩,⟨(R u117 Z1905 117),(R (R (R Z5608 u32 32) u96 96) u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2754 53),(R Z6859 u46 46),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3823,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z4985 u32 32) u79 79) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2062,(R Z5756 u106 106),Z2062,Z2062⟩,⟨(R u57 Z2914 57),Z7118,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z609 14),Z4166,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1450,(R (R Z5215 u91 91) u112 112),Z1450,Z1450⟩,⟨(R (R Z2290 u106 106) u112 112),Z6194,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3062,(R Z7412 u16 16),Z3062,Z3062⟩⟩,⟨⟨Z941,Z4386,Z941,Z941⟩,⟨(R u65 Z1694 65),(R (R (R Z5432 u32 32) u91 91) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6501,Z2634,Z2634⟩,⟨Z3327,Z7580,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3428,(R Z7708 u46 46),(R u1 Z15 1)⟩,⟨(R u68 Z1004 68),(R (R Z4438 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1765,(R Z5494 u91 91),Z1765,Z1765⟩,⟨Z2691,(R Z6586 u46 46),Z2691,Z2691⟩⟩,⟨⟨(R u65 Z212 65),Z3677,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1153,Z4694,Z1153,Z1153⟩,⟨Z1957,(R (R Z5628 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2805,(R Z6940 u16 16),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z431 65),Z3866,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1320,(R Z5032 u79 79),Z1320,Z1320⟩,⟨(R u121 Z2128 121),(R Z5847 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2939 121),(R Z7197 u16 16),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z717,Z4268,Z717,Z717⟩,⟨Z1498,Z5263,Z1498,Z1498⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6312 u16 16),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7445 u16 16),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,Z7801,(R u65 Z34 65)⟩,⟨(R u117 Z1059 117),(R (R Z4461 u32 32) u96 96),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),(R (R Z5520 u32 32) u96 96),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2718,(R Z6716 u16 16),Z2718,Z2718⟩⟩,⟨⟨Z277,Z3733,Z277,Z277⟩,⟨Z1179,(R Z4921 u79 79),Z1179,Z1179⟩,⟨Z1976,(R (R Z5644 u32 32) u96 96),Z1976,Z1976⟩,⟨(R u117 Z2844 117),(R Z7005 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z517,(R Z3915 u91 91),Z517,Z517⟩,⟨Z1346,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1346,Z1346⟩,⟨(R Z2212 u47 47),(R Z6044 u16 16),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z2955 57),(R Z7294 u16 16),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4314 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1535,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1535,Z1535⟩,⟨(R (R (R Z2476 u16 16) u46 46) u47 47),Z6378,(R (R (R Z2476 u16 16) u46 46) u47 47),(R (R (R Z2476 u16 16) u46 46) u47 47)⟩,⟨(R u128 Z3199 128),(R Z7474 u16 16),(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1100,(R Z4516 u106 106),Z1100,Z1100⟩,⟨(R u68 Z1860 68),(R (R Z5596 u32 32) u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2741 117),(R Z6788 u16 16),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z333 u79 79),Z3780,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1218,(R (R Z4961 u79 79) u91 91),Z1218,Z1218⟩,⟨(R u111 Z2021 111),Z5679,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u128 Z2894 128),(R Z7076 u16 16),(R u128 Z2894 128),(R u128 Z2894 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4108 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1418,Z5159,Z1418,Z1418⟩,⟨Z2245,Z6126,Z2245,Z2245⟩,⟨(R u57 Z3012 57),Z7357,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z901,(R Z4358 u91 91),Z901,Z901⟩,⟨Z1573,(R Z5399 u112 112),Z1573,Z1573⟩,⟨Z2583,Z6454,Z2583,Z2583⟩,⟨(R u111 Z3256 111),(R Z7518 u46 46),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3594,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1121,(R Z4586 u106 106),Z1121,Z1121⟩,⟨(R u117 Z1913 117),(R (R (R Z5612 u32 32) u96 96) u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2758 53),Z6892,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3829,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2077 u112 112),(R (R Z5770 u106 106) u112 112),(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨(R u57 Z2920 57),(R Z7124 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4192,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1471,(R (R Z5235 u32 32) u96 96),Z1471,Z1471⟩,⟨Z2295,Z6210,Z2295,Z2295⟩,⟨(R Z3074 u64 64),(R Z7421 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R Z967 u91 91),Z4410,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1706,(R (R (R (R Z5436 u32 32) u91 91) u96 96) u112 112),Z1706,Z1706⟩,⟨Z2648,Z6513,Z2648,Z2648⟩,⟨Z3341,Z7592,Z3341,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3454,(R Z7728 u46 46),(R u65 Z22 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1789,(R Z5506 u91 91),Z1789,Z1789⟩,⟨Z2697,Z6610,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z219 65),Z3707,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1160,Z4708,Z1160,Z1160⟩,⟨Z1963,(R (R (R Z5632 u32 32) u96 96) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2810 53),Z6952,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z459 14),Z3875,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1328,(R Z5049 u79 79),Z1328,Z1328⟩,⟨Z2145,Z5915,Z2145,Z2145⟩,⟨(R u121 Z2943 121),Z7217,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4276 u106 106),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R u14 Z1506 14),(R Z5313 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z6322 u16 16),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7451 u16 16),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3517,Z7818,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z4466 u32 32) u96 96),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),(R Z5559 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),(R Z6733 u16 16),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z291,Z3739,Z291,Z291⟩,⟨Z1186,(R Z4926 u79 79),Z1186,Z1186⟩,⟨Z2000,(R (R Z5648 u32 32) u96 96),Z2000,Z2000⟩,⟨(R u117 Z2848 117),(R Z7032 u46 46),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4060 u79 79),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1353,(R (R Z5121 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u111 Z2221 111),Z6066,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z2976 121),(R Z7298 u16 16),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z859,(R Z4322 u91 91),Z859,Z859⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5349 u32 32) u96 96),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2507,Z6402,Z2507,Z2507⟩,⟨Z3209,(R Z7481 u16 16),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3572,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1105,Z4548,Z1105,Z1105⟩,⟨Z1865,(R (R Z5600 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u117 Z2745 117),Z6795,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3789,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1230 u96 96),(R Z4975 u79 79),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2032,Z5719,Z2032,Z2032⟩,⟨(R u128 Z2899 128),Z7083,(R u128 Z2899 128),(R u128 Z2899 128)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4120 u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1436,Z5179,Z1436,Z1436⟩,⟨Z2258,Z6146,Z2258,Z2258⟩,⟨(R u121 Z3026 121),(R Z7398 u16 16),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z913,(R Z4368 u91 91),Z913,Z913⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),Z5409,(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨Z2607,Z6470,Z2607,Z2607⟩,⟨(R u128 Z3301 128),Z7540,(R u128 Z3301 128),(R u128 Z3301 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3613,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1125,Z4616,Z1125,Z1125⟩,⟨Z1924,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1924,Z1924⟩,⟨(R u53 Z2762 53),Z6907,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3837,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,(R Z5007 u79 79),Z1299,Z1299⟩,⟨(R Z2081 u112 112),(R Z5780 u106 106),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨(R u57 Z2927 57),(R Z7148 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4202 u32 32) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1475,(R (R Z5239 u32 32) u96 96),Z1475,Z1475⟩,⟨(R Z2320 u46 46),(R Z6236 u16 16),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u128 Z3083 128),(R Z7427 u16 16),(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4422 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1729,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1729,Z1729⟩,⟨Z2661,(R Z6518 u46 46),Z2661,Z2661⟩,⟨Z3355,Z7641,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3462,Z7736,(R u65 Z26 65)⟩,⟨Z1023,(R (R Z4449 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1803,(R (R Z5512 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2707,Z6646,Z2707,Z2707⟩⟩,⟨⟨(R u14 Z243 14),Z3713,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1165,Z4726,Z1165,Z1165⟩,⟨Z1968,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1968,Z1968⟩,⟨(R u53 Z2820 53),(R Z6967 u46 46),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3879,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1335,(R (R Z5075 u32 32) u96 96),Z1335,Z1335⟩,⟨(R Z2158 u46 46),Z5978,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u57 Z2947 57),Z7238,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),Z4294,(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u14 Z1510 14),(R Z5324 u91 91),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨(R u111 Z2441 111),(R (R Z6336 u16 16) u46 46),(R u111 Z2441 111),(R u111 Z2441 111)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7456 u16 16),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3534,Z7835,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1077,(R Z4476 u106 106),Z1077,Z1077⟩,⟨(R u4 Z1837 4),(R (R Z5587 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),(R Z6760 u46 46),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z306,Z3759,Z306,Z306⟩,⟨(R Z1203 u32 32),(R Z4934 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2007,(R (R Z5652 u32 32) u96 96),Z2007,Z2007⟩,⟨Z2878,Z7057,Z2878,Z2878⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1364,(R (R Z5125 u32 32) u96 96),Z1364,Z1364⟩,⟨(R u111 Z2226 111),Z6082,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R Z2998 u106 106),(R Z7302 u16 16),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z887,(R (R Z4332 u91 91) u106 106),Z887,Z887⟩,⟨Z1565,(R Z5356 u112 112),Z1565,Z1565⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6418,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7502,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3581,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1113,(R (R Z4564 u106 106) u112 112),Z1113,Z1113⟩,⟨(R u53 Z1885 53),(R (R Z5604 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2750 117),Z6820,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3800,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1234 u96 96),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2050,Z5744,Z2050,Z2050⟩,⟨(R u128 Z2903 128),Z7090,(R u128 Z2903 128),(R u128 Z2903 128)⟩⟩,⟨⟨Z599,(R (R Z4137 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1444 u91 91),(R (R Z5195 u32 32) u96 96),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2267,Z6178,Z2267,Z2267⟩,⟨(R u121 Z3037 121),(R Z7402 u16 16),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z917,Z4374,Z917,Z917⟩,⟨(R u1 Z1663 1),(R (R (R Z5418 u32 32) u91 91) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2611,Z6486,Z2611,Z2611⟩,⟨(R u128 (R (R Z3314 u96 96) u112 112) 128),Z7568,(R u128 (R (R Z3314 u96 96) u112 112) 128),(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨Z175,Z3641,Z175,Z175⟩,⟨Z1129,(R Z4656 u112 112),Z1129,Z1129⟩,⟨(R Z1946 u46 46),(R (R Z5620 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2782 117),Z6923,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3854,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1310,(R (R (R Z5014 u79 79) u106 106) u112 112),Z1310,Z1310⟩,⟨(R u57 Z2089 57),(R Z5788 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2931 121),(R Z7184 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u14 Z660 14),(R Z4228 u112 112),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1481,(R (R Z5243 u32 32) u96 96),Z1481,Z1481⟩,⟨(R u111 Z2325 111),Z6260,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨(R u128 Z3089 128),(R Z7432 u16 16),(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1739,(R (R (R Z5466 u91 91) u106 106) u112 112),Z1739,Z1739⟩,⟨Z2667,Z6538,Z2667,Z2667⟩,⟨Z3375,(R Z7656 u46 46),Z3375,Z3375⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3422,Z7692,(R u1 Z12 1)⟩,⟨(R u4 Z990 4),(R (R Z4434 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1762 u106 106),(R Z5478 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2677,Z6562,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z206 65),Z3671,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1137,Z4686,Z1137,Z1137⟩,⟨Z1951,(R (R (R Z5625 u32 32) u96 96) u112 112),Z1951,Z1951⟩,⟨(R u117 Z2787 117),(R Z6936 u16 16),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3862,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1316,(R (R Z5020 u79 79) u106 106),Z1316,Z1316⟩,⟨(R u121 Z2123 121),Z5832,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R Z7193 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),(R (R Z4263 u32 32) u96 96),(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨Z1495,(R Z5251 u112 112),Z1495,Z1495⟩,⟨(R u111 Z2336 111),(R Z6306 u16 16),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨(R u128 Z3097 128),(R (R Z7440 u16 16) u46 46),(R u128 Z3097 128),(R u128 Z3097 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z7744 u46 46),(R u65 Z31 65)⟩,⟨(R u117 Z1053 117),(R (R Z4456 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1816,(R (R Z5517 u32 32) u96 96),Z1816,Z1816⟩,⟨Z2715,(R Z6674 u46 46),Z2715,Z2715⟩⟩,⟨⟨Z270,Z3725,Z270,Z270⟩,⟨Z1176,(R (R (R Z4908 u32 32) u79 79) u96 96),Z1176,Z1176⟩,⟨Z1973,(R (R Z5641 u32 32) u96 96),Z1973,Z1973⟩,⟨(R u117 Z2835 117),Z6992,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z512,Z3884,Z512,Z512⟩,⟨Z1340,(R Z5108 u112 112),Z1340,Z1340⟩,⟨Z2193,(R Z6014 u46 46),Z2193,Z2193⟩,⟨(R u57 Z2952 57),(R Z7261 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4306,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1522 u32 32),(R (R (R Z5342 u32 32) u96 96) u106 106),(R Z1522 u32 32),(R Z1522 u32 32)⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),Z6362,(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩,⟨(R u128 Z3196 128),(R (R Z7464 u16 16) u46 46),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3550,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1093,Z4502,Z1093,Z1093⟩,⟨(R u68 Z1854 68),(R (R Z5592 u32 32) u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2738 117),(R Z6783 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3775,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R Z4948 u79 79),Z1211,Z1211⟩,⟨(R u111 Z2014 111),Z5675,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨Z2891,(R Z7072 u16 16),Z2891,Z2891⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4096 u79 79) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1403,(R (R Z5150 u106 106) u112 112),Z1403,Z1403⟩,⟨Z2239,Z6118,Z2239,Z2239⟩,⟨(R u57 Z3003 57),Z7334,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z895,(R Z4350 u91 91),Z895,Z895⟩,⟨Z1570,(R Z5379 u106 106),Z1570,Z1570⟩,⟨Z2576,(R Z6434 u46 46),Z2576,Z2576⟩,⟨(R u128 (R u111 Z3245 111) 128),Z7514,(R u128 (R u111 Z3245 111) 128),(R u128 (R u111 Z3245 111) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3589,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1118,(R Z4578 u106 106),Z1118,Z1118⟩,⟨(R u117 Z1907 117),(R (R (R Z5609 u32 32) u96 96) u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2755 53),(R Z6870 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3826,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4986 u32 32) u79 79) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2066,(R Z5757 u106 106),Z2066,Z2066⟩,⟨(R u57 Z2916 57),Z7119,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z615,Z4174,Z615,Z615⟩,⟨Z1455,(R Z5219 u91 91),Z1455,Z1455⟩,⟨(R (R Z2291 u106 106) u112 112),Z6198,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3067,(R Z7414 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z956,Z4390,Z956,Z956⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5433 u32 32) u91 91) u96 96) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6502,Z2635,Z2635⟩,⟨Z3331,(R Z7584 u46 46),Z3331,Z3331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3430,(R Z7714 u46 46),(R u1 Z18 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1782,(R Z5498 u91 91),Z1782,Z1782⟩,⟨Z2692,Z6594,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z213 65),Z3684,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1156,Z4696,Z1156,Z1156⟩,⟨Z1959,(R (R Z5629 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u53 Z2807 53),(R Z6941 u16 16),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z436,Z3868,Z436,Z436⟩,⟨Z1322,(R Z5034 u79 79),Z1322,Z1322⟩,⟨(R Z2131 u106 106),Z5861,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2940 121),(R (R Z7198 u16 16) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z719,Z4270,Z719,Z719⟩,⟨Z1499,(R Z5276 u106 106),Z1499,Z1499⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),(R Z6314 u16 16),(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7447 u16 16),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨Z35,Z3501,Z7803,Z35⟩,⟨(R u117 Z1062 117),(R (R Z4462 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1825 4),(R (R Z5544 u106 106) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),Z6718,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3735,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1180,(R (R Z4922 u79 79) u91 91),Z1180,Z1180⟩,⟨Z1977,(R (R Z5645 u32 32) u96 96),Z1977,Z1977⟩,⟨(R u117 Z2845 117),(R Z7018 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z3922 u32 32) u96 96),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1347,(R (R Z5118 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2213,Z6050,Z2213,Z2213⟩,⟨(R u57 Z2956 57),(R Z7295 u16 16),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4316 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1544,(R (R Z5346 u32 32) u96 96),Z1544,Z1544⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),Z6382,(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2477 u16 16) u46 46) u47 47) u64 64)⟩,⟨(R u128 Z3200 128),(R (R Z7475 u16 16) u46 46),(R u128 Z3200 128),(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1101,Z4520,Z1101,Z1101⟩,⟨(R u68 Z1862 68),(R (R Z5597 u32 32) u96 96),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2742 117),(R (R Z6789 u16 16) u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z334,Z3782,Z334,Z334⟩,⟨Z1221,(R (R Z4963 u79 79) u91 91),Z1221,Z1221⟩,⟨(R u111 Z2023 111),Z5699,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2895,(R Z7077 u16 16),Z2895,Z2895⟩⟩,⟨⟨(R u68 Z583 68),(R Z4112 u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1419 u32 32),Z5161,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2248,Z6130,Z2248,Z2248⟩,⟨(R u57 Z3013 57),(R Z7358 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z905,(R Z4362 u91 91),Z905,Z905⟩,⟨Z1594,Z5403,Z1594,Z1594⟩,⟨Z2585,Z6458,Z2585,Z2585⟩,⟨(R u128 Z3291 128),Z7522,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3595,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1122,(R Z4588 u106 106),Z1122,Z1122⟩,⟨(R u117 Z1914 117),(R (R (R Z5613 u32 32) u96 96) u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2759 53),Z6894,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3830,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2078 u112 112),(R (R Z5773 u106 106) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2921 57),Z7128,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R Z4194 u91 91),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1472,(R (R Z5236 u32 32) u96 96),Z1472,Z1472⟩,⟨(R (R Z2316 u46 46) u47 47),Z6214,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R Z3075 u64 64),(R Z7423 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R Z968 u91 91),Z4414,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1712,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1712,Z1712⟩,⟨Z2649,Z6514,Z2649,Z2649⟩,⟨Z3351,(R Z7601 u46 46),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3456,Z7733,(R u65 Z23 65)⟩,⟨(R u68 Z1013 68),(R (R Z4445 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1796,(R (R Z5509 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2703,(R Z6614 u46 46),Z2703,Z2703⟩⟩,⟨⟨Z225,Z3708,Z225,Z225⟩,⟨Z1161,Z4714,Z1161,Z1161⟩,⟨Z1964,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1964,Z1964⟩,⟨(R u53 Z2817 53),Z6961,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z464,Z3876,Z464,Z464⟩,⟨Z1329,(R Z5053 u79 79),Z1329,Z1329⟩,⟨Z2150,Z5958,Z2150,Z2150⟩,⟨(R u121 Z2944 121),Z7220,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4278,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨Z1507,(R (R (R Z5314 u32 32) u91 91) u96 96),Z1507,Z1507⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),(R Z6326 u16 16),(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7453 u16 16),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3527,Z7821,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4468 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R Z5570 u112 112),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z6734,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z301,Z3741,Z301,Z301⟩,⟨Z1189,(R (R Z4927 u79 79) u106 106),Z1189,Z1189⟩,⟨(R Z2001 u47 47),(R (R Z5649 u32 32) u96 96),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2859,(R Z7038 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z4064 u79 79) u91 91),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1355,(R (R Z5122 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u111 Z2222 111),Z6074,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u121 Z2977 121),(R Z7299 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z864,(R Z4326 u91 91),Z864,Z864⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5350 u32 32) u96 96),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6406,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3211,(R (R Z7484 u16 16) u46 46),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3574,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1107,Z4552,Z1107,Z1107⟩,⟨Z1871,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2747 117),Z6798,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3794,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1231,(R Z4978 u79 79),Z1231,Z1231⟩,⟨Z2033,Z5720,Z2033,Z2033⟩,⟨(R u128 Z2900 128),Z7085,(R u128 Z2900 128),(R u128 Z2900 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4128,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1441 u91 91) u96 96),Z5183,(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2259,Z6162,Z2259,Z2259⟩,⟨(R u121 Z3027 121),(R Z7399 u16 16),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z914,(R (R Z4369 u32 32) u96 96),Z914,Z914⟩,⟨(R (R Z1603 u79 79) u96 96),Z5411,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2608,Z6473,Z2608,Z2608⟩,⟨(R u128 (R Z3311 u112 112) 128),(R Z7553 u46 46),(R u128 (R Z3311 u112 112) 128),(R u128 (R Z3311 u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3620,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1126,(R Z4624 u112 112),Z1126,Z1126⟩,⟨Z1931,(R (R Z5617 u32 32) u96 96),Z1931,Z1931⟩,⟨(R u53 Z2763 53),Z6910,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3839,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,(R Z5008 u79 79),Z1300,Z1300⟩,⟨(R Z2082 u112 112),(R Z5782 u106 106),(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2928 57),(R Z7159 u46 46),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4204 u32 32) u96 96),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1476,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1476,Z1476⟩,⟨(R Z2321 u47 47),Z6246,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u128 Z3084 128),(R Z7428 u16 16),(R u128 Z3084 128),(R u128 Z3084 128)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4425 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1734,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1734,Z1734⟩,⟨Z2663,(R Z6519 u46 46),Z2663,Z2663⟩,⟨Z3357,Z7643,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3465,(R Z7737 u46 46),(R u65 Z27 65)⟩,⟨(R u53 Z1027 53),(R (R Z4450 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1808,(R (R Z5513 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2709,Z6654,Z2709,Z2709⟩⟩,⟨⟨(R u14 Z248 14),Z3716,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1167,Z4728,Z1167,Z1167⟩,⟨Z1969,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1969,Z1969⟩,⟨(R u53 Z2821 53),Z6972,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z490 u106 106),Z3880,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1336,(R (R (R Z5089 u32 32) u91 91) u96 96),Z1336,Z1336⟩,⟨(R Z2159 u46 46),Z5982,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2948 57),(R Z7244 u46 46),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),Z4296,(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u14 Z1517 14),(R (R Z5327 u32 32) u96 96),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u111 Z2444 111),(R Z6342 u16 16),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R Z3180 u64 64),(R (R Z7457 u16 16) u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3540,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1079,Z4480,Z1079,Z1079⟩,⟨(R u4 Z1838 4),(R (R (R Z5588 u32 32) u96 96) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),(R Z6764 u16 16),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z310,Z3760,Z310,Z310⟩,⟨Z1205,(R Z4935 u79 79),Z1205,Z1205⟩,⟨(R u111 Z2008 111),(R Z5663 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2880 u64 64),Z7062,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1367,(R (R Z5126 u32 32) u96 96),Z1367,Z1367⟩,⟨(R u111 Z2228 111),(R Z6086 u46 46),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z2999,(R (R Z7303 u16 16) u46 46),Z2999,Z2999⟩⟩,⟨⟨Z888,(R Z4334 u91 91),Z888,Z888⟩,⟨Z1566,(R Z5366 u112 112),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6422,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7503,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3582,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1114,(R Z4566 u106 106),Z1114,Z1114⟩,⟨(R u53 Z1888 53),(R (R Z5605 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2751 117),Z6830,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3801,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1235,(R (R (R Z4982 u32 32) u79 79) u96 96),Z1235,Z1235⟩,⟨Z2052,Z5745,Z2052,Z2052⟩,⟨Z2904,(R Z7091 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u14 Z601 14),(R (R Z4138 u32 32) u96 96),(R u14 Z601 14),(R u14 Z601 14)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5205,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨Z2276,Z6182,Z2276,Z2276⟩,⟨(R u121 Z3039 121),(R (R Z7407 u16 16) u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z935,Z4378,Z935,Z935⟩,⟨(R u1 Z1666 1),(R (R Z5424 u91 91) u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,Z6494,Z2613,Z2613⟩,⟨(R u128 (R (R Z3315 u96 96) u112 112) 128),(R Z7574 u46 46),(R u128 (R (R Z3315 u96 96) u112 112) 128),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3642,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1130,(R Z4668 u112 112),Z1130,Z1130⟩,⟨Z1947,(R (R Z5621 u32 32) u96 96),Z1947,Z1947⟩,⟨(R u117 Z2783 117),(R Z6928 u46 46),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3858,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,(R (R Z5015 u79 79) u106 106),Z1311,Z1311⟩,⟨(R u57 Z2091 57),Z5802,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2932 121),(R Z7189 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u14 Z669 14),Z4252,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨Z1484,(R (R Z5244 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2328,Z6286,Z2328,Z2328⟩,⟨(R u128 Z3090 128),(R Z7434 u16 16),(R u128 Z3090 128),(R u128 Z3090 128)⟩⟩,⟨⟨(R u4 Z984 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1744,(R (R Z5467 u91 91) u106 106),Z1744,Z1744⟩,⟨Z2668,Z6542,Z2668,Z2668⟩,⟨Z3382,(R Z7678 u46 46),Z3382,Z3382⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3425,(R Z7693 u46 46),(R u1 Z13 1)⟩,⟨(R u68 Z999 68),(R (R Z4435 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1763 u106 106),(R Z5479 u91 91),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2680,Z6577,Z2680,Z2680⟩⟩,⟨⟨(R u65 Z207 65),Z3674,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1146,Z4690,Z1146,Z1146⟩,⟨Z1952,(R (R Z5626 u32 32) u96 96),Z1952,Z1952⟩,⟨(R u117 Z2788 117),(R Z6937 u16 16),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3863,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1317,(R Z5026 u79 79),Z1317,Z1317⟩,⟨(R u121 Z2125 121),Z5836,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),(R Z7195 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u46 46),(R (R Z4264 u32 32) u96 96),(R (R (R u14 Z678 14) u16 16) u46 46),(R (R (R u14 Z678 14) u16 16) u46 46)⟩,⟨Z1496,Z5255,Z1496,Z1496⟩,⟨Z2346,(R Z6309 u16 16),Z2346,Z2346⟩,⟨Z3102,(R Z7442 u16 16),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7759 u46 46),(R u65 Z32 65)⟩,⟨(R u117 Z1056 117),(R (R Z4457 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1817,(R (R Z5518 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2716,Z6682,Z2716,Z2716⟩⟩,⟨⟨(R Z275 u78 78),Z3729,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R Z4918 u79 79),Z1177,Z1177⟩,⟨Z1974,(R (R Z5642 u32 32) u96 96),Z1974,Z1974⟩,⟨(R u117 Z2836 117),Z6996,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z514,Z3885,Z514,Z514⟩,⟨Z1342,(R (R Z5115 u32 32) u96 96),Z1342,Z1342⟩,⟨Z2198,Z6022,Z2198,Z2198⟩,⟨(R u57 Z2953 57),(R Z7274 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4308,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1531,(R (R Z5343 u32 32) u96 96),Z1531,Z1531⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),Z6370,(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,⟨(R u128 Z3197 128),(R Z7468 u16 16),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3563,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1098,Z4506,Z1098,Z1098⟩,⟨(R u68 Z1857 68),(R (R Z5594 u32 32) u96 96),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2739 117),(R Z6784 u16 16),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z330,Z3776,Z330,Z330⟩,⟨Z1212,(R (R (R (R Z4953 u32 32) u79 79) u91 91) u96 96),Z1212,Z1212⟩,⟨(R u111 Z2018 111),Z5676,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2892,(R Z7073 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u68 Z577 68),(R Z4100 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1410,(R Z5153 u106 106),Z1410,Z1410⟩,⟨Z2242,Z6122,Z2242,Z2242⟩,⟨(R u57 Z3010 57),Z7344,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z897,(R Z4354 u91 91),Z897,Z897⟩,⟨Z1571,Z5387,Z1571,Z1571⟩,⟨Z2581,Z6442,Z2581,Z2581⟩,⟨(R u128 Z3246 128),Z7516,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3591,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1119,(R Z4582 u106 106),Z1119,Z1119⟩,⟨(R u117 Z1909 117),(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2756 53),(R Z6886 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3827,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4987 u32 32) u79 79) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2068,(R Z5758 u106 106),Z2068,Z2068⟩,⟨(R u57 Z2917 57),Z7120,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z644,Z4175,Z644,Z644⟩,⟨Z1469,(R (R Z5222 u32 32) u96 96),Z1469,Z1469⟩,⟨(R Z2293 u112 112),Z6202,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3072,(R Z7417 u16 16),Z3072,Z3072⟩⟩,⟨⟨(R Z964 u91 91),Z4398,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1700 65),(R (R (R Z5434 u32 32) u91 91) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2639,Z6506,Z2639,Z2639⟩,⟨Z3333,Z7586,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3451,(R Z7719 u46 46),(R u65 Z20 65)⟩,⟨(R u68 Z1008 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1787,(R Z5500 u91 91),Z1787,Z1787⟩,⟨Z2693,Z6602,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z214 65),Z3691,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1157,Z4702,Z1157,Z1157⟩,⟨Z1961,(R (R Z5630 u32 32) u96 96),Z1961,Z1961⟩,⟨(R u53 Z2808 53),(R (R Z6942 u16 16) u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z440,Z3873,Z440,Z440⟩,⟨Z1325,(R (R Z5040 u79 79) u112 112),Z1325,Z1325⟩,⟨Z2138,Z5864,Z2138,Z2138⟩,⟨(R u121 Z2941 121),(R Z7200 u16 16),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z722,Z4272,Z722,Z722⟩,⟨Z1500,(R Z5294 u112 112),Z1500,Z1500⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z6316 u16 16),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7448 u16 16),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3503,Z7806,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z4464 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1827 4),(R Z5548 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z6722,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),Z3737,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1181,(R Z4923 u79 79),Z1181,Z1181⟩,⟨Z1984,(R (R Z5646 u32 32) u96 96),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R Z7023 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4052 u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1349,(R (R Z5119 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u111 Z2216 111),Z6054,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z2973 121),(R Z7296 u16 16),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4317 u32 32) u91 91) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5347 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R Z6386 u46 46),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3203,(R Z7477 u16 16),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3569,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1103,(R Z4528 u112 112),Z1103,Z1103⟩,⟨(R u68 Z1863 68),(R (R (R Z5598 u32 32) u96 96) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),(R Z6791 u16 16),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3784,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1224,(R (R Z4965 u79 79) u91 91),Z1224,Z1224⟩,⟨Z2026,(R Z5714 u106 106),Z2026,Z2026⟩,⟨(R u128 Z2896 128),(R (R Z7078 u16 16) u46 46),(R u128 Z2896 128),(R u128 Z2896 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4116 u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1420 u32 32),Z5162,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2254,Z6138,Z2254,Z2254⟩,⟨(R u57 Z3014 57),(R Z7366 u46 46),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z908,(R Z4364 u91 91),Z908,Z908⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),Z5405,(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨Z2601,Z6462,Z2601,Z2601⟩,⟨(R u128 Z3292 128),Z7525,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3596,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1123,(R Z4596 u112 112),Z1123,Z1123⟩,⟨(R u117 Z1917 117),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2760 53),(R Z6902 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z384,Z3833,Z384,Z384⟩,⟨(R Z1282 u91 91),(R (R Z5002 u79 79) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2079,(R Z5776 u106 106),Z2079,Z2079⟩,⟨(R u57 Z2922 57),Z7131,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z4198,(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1473,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1473,Z1473⟩,⟨(R (R Z2318 u46 46) u47 47),Z6226,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3076,(R Z7424 u16 16),Z3076,Z3076⟩⟩,⟨⟨(R Z969 u91 91),Z4420,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1720,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1720,Z1720⟩,⟨Z2658,Z6515,Z2658,Z2658⟩,⟨Z3352,(R Z7619 u46 46),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3458,Z7734,(R u65 Z24 65)⟩,⟨(R u68 Z1015 68),(R (R Z4446 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1799,(R (R Z5510 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2704,Z6622,Z2704,Z2704⟩⟩,⟨⟨Z228,Z3710,Z228,Z228⟩,⟨Z1163,Z4720,Z1163,Z1163⟩,⟨Z1965,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2818 53),Z6964,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z469,Z3877,Z469,Z469⟩,⟨Z1330,(R Z5055 u79 79),Z1330,Z1330⟩,⟨Z2151,(R Z5970 u16 16),Z2151,Z2151⟩,⟨(R u121 Z2945 121),(R Z7223 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),Z4282,(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R u14 Z1508 14),(R (R Z5317 u91 91) u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u111 Z2438 111),(R Z6330 u16 16),(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7454 u16 16),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3530,(R Z7823 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1070,Z4472,Z1070,Z1070⟩,⟨(R u4 Z1834 4),Z5583,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),(R Z6749 u16 16),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z302,Z3756,Z302,Z302⟩,⟨Z1192,(R Z4931 u79 79),Z1192,Z1192⟩,⟨(R Z2003 u47 47),(R (R Z5650 u32 32) u96 96),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2869,Z7044,Z2869,Z2869⟩⟩,⟨⟨Z546,(R Z4068 u79 79),Z546,Z546⟩,⟨Z1358,(R (R Z5123 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2224,Z6077,Z2224,Z2224⟩,⟨(R u121 Z2979 121),(R Z7300 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z882,(R Z4328 u91 91),Z882,Z882⟩,⟨Z1553,(R (R Z5351 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6410,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7490,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3575,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1108,(R Z4555 u106 106),Z1108,Z1108⟩,⟨(R u53 Z1874 53),(R (R Z5602 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2748 117),Z6806,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3795,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1232 u96 96),(R (R (R Z4979 u32 32) u79 79) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2038,Z5722,Z2038,Z2038⟩,⟨Z2901,Z7087,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z592 68),(R Z4130 u91 91),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1442 u91 91) u96 96),Z5191,(R (R Z1442 u91 91) u96 96),(R (R Z1442 u91 91) u96 96)⟩,⟨Z2261,(R Z6174 u16 16),Z2261,Z2261⟩,⟨(R u121 Z3028 121),(R Z7400 u16 16),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z915,(R (R Z4370 u32 32) u96 96),Z915,Z915⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),Z5412,(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨Z2609,Z6474,Z2609,Z2609⟩,⟨(R u128 (R Z3312 u96 96) 128),(R Z7562 u46 46),(R u128 (R Z3312 u96 96) 128),(R u128 (R Z3312 u96 96) 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3633,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1127,Z4638,Z1127,Z1127⟩,⟨Z1937,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1937,Z1937⟩,⟨(R u117 Z2780 117),(R Z6913 u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3840,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1302,(R Z5010 u79 79),Z1302,Z1302⟩,⟨Z2083,(R Z5783 u106 106),Z2083,Z2083⟩,⟨(R u57 Z2929 57),(R Z7173 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4206,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1478,(R (R Z5241 u32 32) u96 96),Z1478,Z1478⟩,⟨(R u111 Z2322 111),Z6249,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨(R u128 Z3085 128),(R Z7429 u16 16),(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z4426 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1735,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1735,Z1735⟩,⟨Z2665,Z6526,Z2665,Z2665⟩,⟨Z3359,Z7647,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3488,Z7739,(R u65 Z28 65)⟩,⟨(R u53 Z1032 53),(R (R Z4452 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1813,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1813,Z1813⟩,⟨Z2710,(R Z6658 u46 46),Z2710,Z2710⟩⟩,⟨⟨Z251,Z3718,Z251,Z251⟩,⟨Z1169,(R Z4904 u79 79),Z1169,Z1169⟩,⟨Z1970,(R (R Z5638 u32 32) u96 96),Z1970,Z1970⟩,⟨(R u53 Z2822 53),Z6976,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3881,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1337,(R (R Z5095 u91 91) u112 112),Z1337,Z1337⟩,⟨(R Z2161 u46 46),Z5990,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2949 57),Z7248,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),Z4298,(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨Z1518,(R Z5333 u112 112),Z1518,Z1518⟩,⟨(R (R u111 Z2448 111) u112 112),Z6350,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7459 u16 16),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3545,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1087,(R Z4488 u112 112),Z1087,Z1087⟩,⟨(R u68 Z1848 68),(R (R Z5589 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2735 53),(R Z6779 u16 16),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z317,Z3761,Z317,Z317⟩,⟨(R Z1207 u32 32),(R Z4936 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2010,(R Z5669 u106 106),Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R Z7068 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4076 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1394,(R Z5128 u106 106),Z1394,Z1394⟩,⟨(R u111 Z2232 111),Z6102,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 Z3000 57),(R Z7305 u16 16),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z890,(R Z4338 u91 91),Z890,Z890⟩,⟨Z1567,(R Z5373 u106 106),Z1567,Z1567⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6425,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨(R Z3237 u47 47),Z7504,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3583,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1115,(R Z4571 u106 106),Z1115,Z1115⟩,⟨(R u117 Z1900 117),(R (R Z5606 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2752 117),Z6831,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3803,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4983 u32 32) u79 79) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,Z5748,Z2053,Z2053⟩,⟨(R u128 Z2905 128),Z7096,(R u128 Z2905 128),(R u128 Z2905 128)⟩⟩,⟨⟨(R u14 Z602 14),(R (R Z4140 u32 32) u96 96),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1446 u96 96),(R Z5208 u91 91),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2278,Z6186,Z2278,Z2278⟩,⟨(R Z3050 u91 91),(R Z7409 u16 16),(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨Z938,Z4380,Z938,Z938⟩,⟨(R u65 Z1689 65),(R Z5429 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2622,Z6497,Z2622,Z2622⟩,⟨(R u128 (R (R Z3316 u96 96) u112 112) 128),Z7576,(R u128 (R (R Z3316 u96 96) u112 112) 128),(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3644,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1132,(R Z4672 u112 112),Z1132,Z1132⟩,⟨(R Z1948 u46 46),(R (R Z5622 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2784 117),(R Z6933 u16 16),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3859,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1312,(R (R Z5017 u79 79) u106 106),Z1312,Z1312⟩,⟨(R u57 Z2095 57),Z5804,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2933 121),(R Z7190 u16 16),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R (R u14 Z674 14) u16 16) u46 46),(R Z4254 u91 91),(R (R (R u14 Z674 14) u16 16) u46 46),(R (R (R u14 Z674 14) u16 16) u46 46)⟩,⟨Z1485,(R (R Z5245 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2330,(R Z6294 u16 16),Z2330,Z2330⟩,⟨(R u128 Z3091 128),(R Z7435 u16 16),(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1750,(R (R Z5468 u91 91) u106 106),Z1750,Z1750⟩,⟨Z2669,Z6546,Z2669,Z2669⟩,⟨Z3385,(R Z7683 u46 46),Z3385,Z3385⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36955 ok36955)
