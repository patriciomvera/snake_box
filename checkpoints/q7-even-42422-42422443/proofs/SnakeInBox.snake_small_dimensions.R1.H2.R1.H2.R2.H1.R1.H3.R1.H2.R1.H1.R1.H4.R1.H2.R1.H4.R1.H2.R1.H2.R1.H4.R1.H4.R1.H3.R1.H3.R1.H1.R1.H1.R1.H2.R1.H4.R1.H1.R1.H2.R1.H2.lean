import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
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
private def s30634 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424633) (lf 90117) (lf 90117)) (node (lf 7046766629) (lf 1117019159478976540) (lf 7046766629) (lf 7046766629)) (node (lf 114912724033677) (lf 1022435872199081998) (lf 114912724033677) (lf 114912724033677)) (node (lf 17114718439) (lf 972874282441244692) (lf 17114718439) (lf 17114718439))) (node (node (lf 1646745) (lf 11677319175) (lf 1646745) (lf 1646745)) (node (lf 34637904994347) (lf 1008901980485795886) (lf 34637904994347) (lf 34637904994347)) (node (lf 1761367) (lf 140752723410980) (lf 1761367) (lf 1761367)) (node (lf 136905775456473) (lf 1153018271965249562) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 11879587985) (lf 927853682350473292) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 927843785336537146) (lf 1515577) (lf 1515577)) (node (lf 17248821465) (lf 7674485122781442850828) (lf 17248821465) (lf 17248821465)) (node (lf 3244301) (lf 1153035864822644772) (lf 3244301) (lf 3244301))) (node (node (lf 10805797007) (lf 11677319196) (lf 10805797007) (lf 10805797007)) (node (lf 13758931139) (lf 9371954907919625748556) (lf 13758931139) (lf 13758931139)) (node (lf 108807751456828358694338600) (lf 7305586271203111387150) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293509) (lf 8560262135479863541828) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (node (lf 3959791659) (lf 112161729380396) (lf 3959791659) (lf 3959791659)) (node (lf 114912858300559) (lf 124809065988116) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 140751447654420) (lf 958515) (lf 958515))) (node (node (lf 13624369291) (lf 123154228576310) (lf 13624369291) (lf 13624369291)) (node (lf 131404458745999) (lf 13690830902) (lf 131404458745999) (lf 131404458745999)) (node (lf 9076770979996205891734) (lf 1022431476434206768) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072827) (lf 6493992592248802672672) (lf 2072827) (lf 2072827))) (node (node (lf 10182728842672787832836) (lf 113258758275150) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178115550791936065562) (lf 117661569302606) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1876195) (lf 6789077436038792790028) (lf 1876195) (lf 1876195)) (node (lf 3277079) (lf 1153040263003439142) (lf 3277079) (lf 3277079))) (node (node (lf 1564823) (lf 7516635164) (lf 1564823) (lf 1564823)) (node (lf 8486466154191170060422) (lf 117655261102166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1153018271159943182) (lf 909387) (lf 909387)) (lf 3244369))) (node (node (node (lf 1351813) (lf 117656670355484) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 1035922479812231212) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 140754333909014) (lf 62127843434569) (lf 62127843434569)) (node (lf 1728691) (lf 7674593214670058078230) (lf 1728691) (lf 1728691))) (node (node (lf 43433863553039) (lf 1135009369605242938) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318524526761) (lf 117653784674358) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711885001) (lf 140752723607612) (lf 16711885001) (lf 16711885001)) (node (lf 1720444884832141374) (lf 7010609512704666730528) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 2214797333) (lf 138547525812314) (lf 2214797333) (lf 2214797333)) (node (lf 68723570745373) (lf 139652339056726) (lf 68723570745373) (lf 68723570745373)) (node (lf 1062975421309026468) (lf 8560009903114404757516) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3309861) (lf 7010609525898806263864) (lf 3309861) (lf 3309861))) (node (node (lf 12013854883) (lf 917532) (lf 12013854883) (lf 12013854883)) (node (lf 14564270279) (lf 9298276032309361573990) (lf 14564270279) (lf 14564270279)) (node (lf 2056395) (lf 828744798566531092) (lf 2056395) (lf 2056395)) (lf 3318163))) (node (node (node (lf 598033) (lf 11543814188) (lf 598033) (lf 598033)) (node (lf 97318390243469) (lf 123156980039726) (lf 97318390243469) (lf 97318390243469)) (node (lf 1008921229322190992) (lf 1022418281220735008) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17114800375) (lf 6493974574551758274586) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214731791) (lf 15301910628) (lf 2214731791) (lf 2214731791)) (node (lf 12416606373) (lf 113262180548666) (lf 12416606373) (lf 12416606373)) (node (lf 17114521807) (lf 140752723689542) (lf 17114521807) (lf 17114521807)) (node (lf 141304291885280) (lf 1153030366995988512) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 12550627475) (lf 126451354222597) (lf 12550627475) (lf 12550627475)) (node (lf 139650796044462) (lf 136354743648356) (lf 139650796044462) (lf 139650796044462)) (node (lf 9076870067985174806694) (lf 8560136003903971360780) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211577) (lf 7969930291925018607676) (lf 3211577) (lf 3211577))) (node (node (lf 88859811120682653817520134) (lf 117655261069340) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 927853687049044106) (lf 1022435872064864268) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15906676941) (lf 855771894291628052) (lf 15906676941) (lf 15906676941)) (lf 3359083)))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 11342766245) (lf 139646433361948) (lf 11342766245) (lf 11342766245)) (node (lf 15906480325) (lf 124804636262420) (lf 15906480325) (lf 15906480325)) (node (lf 17114718383) (lf 972878680487821332) (lf 17114718383) (lf 17114718383))) (node (node (lf 1006739467) (lf 963865986829303854) (lf 1006739467) (lf 1006739467)) (node (lf 34637904994319) (lf 8486511175887282241582) (lf 34637904994319) (lf 34637904994319)) (node (lf 12618104419557713788998) (lf 1022420480646676518) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 141303956185273) (lf 7674692296060883664922) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1204243) (lf 1026932871938015237) (lf 1204243) (lf 1204243)) (node (lf 11511308765289750265880) (lf 102262098313274) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 15101272273) (lf 738667307118788620) (lf 15101272273) (lf 15101272273)) (node (lf 3244303) (lf 8560081975002093977638) (lf 3244303) (lf 3244303))) (node (node (lf 12819112087) (lf 95663551791132) (lf 12819112087) (lf 12819112087)) (node (lf 8412634141899923931268) (lf 963883575995449422) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835915977) (lf 6936669404126758780942) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227975) (lf 1153049061244076102) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 126452897726469) (lf 1204363) (lf 1204363)) (node (lf 11745468587) (lf 123156845821996) (lf 11745468587) (lf 11745468587)) (node (lf 16040730831) (lf 1022401787874983958) (lf 16040730831) (lf 16040730831)) (node (lf 811091) (lf 7010456384819777716246) (lf 811091) (lf 811091))) (node (node (lf 80999653353768227677749252) (lf 9060614198) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651726) (lf 15033172022) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53332287348761) (lf 1022420481854636088) (lf 53332287348761) (lf 53332287348761)) (node (lf 1711436586065756268) (lf 7010510433512864399392) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1237015) (lf 1008923973201428566) (lf 1237015) (lf 1237015)) (node (lf 103916399648923) (lf 126457662455886) (lf 103916399648923) (lf 103916399648923)) (node (lf 1876069) (lf 5903651734897633214476) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 8560118009296671146032) (lf 3277083) (lf 3277083))) (node (node (lf 53328528777241) (lf 927843783054671900) (lf 53328528777241) (lf 53328528777241)) (node (lf 4899528773) (lf 8486529217773582450784) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 8560136005003482988558) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3178841))) (node (node (node (lf 188423) (lf 123151744991239) (lf 188423) (lf 188423)) (node (lf 33538124849165) (lf 1026916379263418414) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 1022418280818081818) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389566565) (lf 7674674279463350894614) (lf 8389566565) (lf 8389566565))) (node (node (lf 9961593105863934074886) (lf 13825064965) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 797232803100295312) (lf 7516930102) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1558312547387064346) (lf 1022431477373730878) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 17249067247) (lf 7674701306558673305632) (lf 17249067247) (lf 17249067247))) (node (node (lf 5972959257) (lf 1035951066443415559) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021037) (lf 917594) (lf 139100906021037) (lf 139100906021037)) (node (lf 108203214782563847118798886) (lf 7969741114352389636108) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 7969849224932702535736) (lf 3260711) (lf 3260711))) (node (node (lf 88255274378863047984037892) (lf 927853678659469340) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012101) (lf 1022399588180606988) (lf 15638012101) (lf 15638012101)) (node (lf 1941613) (lf 140747554865172) (lf 1941613) (lf 1941613)) (lf 3490145))) (node (node (node (lf 1187975) (lf 963864887183458348) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 136351119769646) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 1022425977802244128) (lf 6107619411) (lf 6107619411)) (node (lf 17114783959) (lf 8560009910810986151962) (lf 17114783959) (lf 17114783959))) (node (node (lf 3288473613) (lf 1089648) (lf 3288473613) (lf 3288473613)) (node (lf 12617973938) (lf 126456320278586) (lf 12617973938) (lf 12617973938)) (node (lf 139653010866382) (lf 140752723771472) (lf 139653010866382) (lf 139653010866382)) (node (lf 3260675) (lf 8560262115688654241824) (lf 3260675) (lf 3260675))) (node (node (lf 18143888236557) (lf 138547391594608) (lf 18143888236557) (lf 18143888236557)) (node (lf 13356277955) (lf 138553901154406) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498665) (lf 1153025967607234572) (lf 57731273498665) (lf 57731273498665)) (node (lf 3359035) (lf 1153049060572987452) (lf 3359035) (lf 3359035))) (node (node (lf 783718705347707014) (lf 139646433181724) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12249124497688531386436) (lf 124804099375118) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 140748226035732) (lf 15906480301) (lf 15906480301)) (lf 3285391)))) (node (node (node (node (lf 286731) (lf 3473789) (lf 286731) (lf 286731)) (node (lf 11879653541) (lf 783720900679024684) (lf 11879653541) (lf 11879653541)) (node (lf 8707800064226900869260) (lf 124806381305876) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454063665) (lf 936852081955274772) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9597722763) (lf 95666572230702) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 9298194936729743179822) (lf 97318524510351) (lf 97318524510351)) (node (lf 14564384967) (lf 1022431475763118118) (lf 14564384967) (lf 14564384967)) (node (lf 1153058410315186360) (lf 7674701303260138422298) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 3422740499) (lf 1135019265209892940) (lf 3422740499) (lf 3422740499)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 15101206689) (lf 846753699786293260) (lf 15101206689) (lf 15101206689)) (node (lf 3195157) (lf 1153022670817132582) (lf 3195157) (lf 3195157))) (node (node (lf 1564833) (lf 102258474139676) (lf 1564833) (lf 1564833)) (node (lf 98531217785703672605851654) (lf 9150548944137946316878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425576) (lf 6493974567954688507918) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3391821) (lf 1153049062452035672) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597587) (lf 102263507337244) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 136350985551916) (lf 11745452195) (lf 11745452195)) (node (lf 13893197967) (lf 1022413882503069718) (lf 13893197967) (lf 13893197967)) (node (lf 2023651) (lf 6789122477532624715798) (lf 2023651) (lf 2023651))) (node (node (lf 112709673787531) (lf 12483338298) (lf 112709673787531) (lf 112709673787531)) (node (lf 62125695688749) (lf 16643981366) (lf 62125695688749) (lf 62125695688749)) (node (lf 12691900403601495359512) (lf 1022431476971077688) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 14020088513050675347516) (lf 7010555469509138186272) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 84023517546404981246148614) (lf 1135024762768031830) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9224227824150620029082) (lf 139651802185806) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 107598382910851810972958756) (lf 7010456379322219577356) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3178785) (lf 7674701315354766327856) (lf 3178785) (lf 3178785))) (node (node (lf 10625756950164750401552) (lf 1135009369000722460) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 9150621013826612281444) (lf 5436416069) (lf 5436416069)) (node (lf 1941707) (lf 1153025967741452302) (lf 1941707) (lf 1941707)) (lf 3293529))) (node (node (node (lf 1237127) (lf 126452897726492) (lf 1237127) (lf 1237127)) (node (lf 90673421238059478307602444) (lf 102266258800686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 101553901283135817486237712) (lf 1022431474957811738) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 7674701301061115166742) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 14362386518) (lf 11745239183) (lf 11745239183)) (node (lf 1466419) (lf 1144037459110920246) (lf 1466419) (lf 1466419)) (node (lf 2072801) (lf 1022431477776384068) (lf 2072801) (lf 2072801)) (node (lf 17114718399) (lf 7305793446681575456800) (lf 17114718399) (lf 17114718399))) (node (node (lf 14563877015) (lf 1135030260326170720) (lf 14563877015) (lf 14563877015)) (node (lf 34638576148527) (lf 125359358771296) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805324288199) (lf 7674638245168773726220) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457327) (lf 1153040264211398712) (lf 3457327) (lf 3457327))) (node (node (lf 11611218085) (lf 112157702848540) (lf 11611218085) (lf 11611218085)) (node (lf 5302231115) (lf 1022408384273760268) (lf 5302231115) (lf 5302231115)) (node (lf 7584194605) (lf 846761396367736852) (lf 7584194605) (lf 7584194605)) (lf 3424613))) (node (node (node (lf 1187973) (lf 94566926385196) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 8265060175009817395246) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728659) (lf 140752723378208) (lf 1728659) (lf 1728659)) (node (lf 66528306077785) (lf 7010510430214329516058) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5436219409) (lf 16644087928) (lf 5436219409) (lf 5436219409)) (node (lf 31339772796967) (lf 139650460008506) (lf 31339772796967) (lf 31339772796967)) (node (lf 193520556769312) (lf 140752723837016) (lf 193520556769312) (lf 193520556769312)) (node (lf 3383707) (lf 7674593222366639472676) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025421) (lf 1144052852877934716) (lf 33537051025421) (lf 33537051025421)) (node (lf 14161633475) (lf 17046683760) (lf 14161633475) (lf 14161633475)) (node (lf 66527500754985) (lf 1153049057351761932) (lf 66527500754985) (lf 66527500754985)) (node (lf 3522875) (lf 1153035866567475262) (lf 3522875) (lf 3522875))) (node (node (lf 1035923583015338118) (lf 1117015860944044060) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124497688531337228) (lf 1022407284896333838) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584211023) (lf 792724797103849492) (lf 7584211023) (lf 7584211023)) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 15637815465) (lf 1135001672419295276) (lf 15637815465) (lf 15637815465)) (node (lf 12322920481182758551566) (lf 124807723646996) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 13577312605488510795824) (lf 140750239547412) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403045515) (lf 1105974) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155279) (lf 1008908577555300406) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134423) (lf 1022418282294476848) (lf 14430134423) (lf 14430134423)) (node (lf 1024123) (lf 1153029267081691162) (lf 1024123) (lf 1024123))) (node (node (lf 12013756563) (lf 1008919575154917454) (lf 12013756563) (lf 12013756563)) (node (lf 34638710399003) (lf 123158993305676) (lf 34638710399003) (lf 34638710399003)) (node (lf 141302345441441) (lf 936825693675880460) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326229) (lf 7969849215037097885734) (lf 3326229) (lf 3326229))) (node (node (lf 1269903) (lf 6040240156) (lf 1269903) (lf 1269903)) (node (lf 127008023044291) (lf 9371954909019137376334) (lf 127008023044291) (lf 127008023044291)) (node (lf 1117020815994978472) (lf 1153011674090078222) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3359055))) (node (node (node (lf 172037) (lf 229383) (lf 172037) (lf 172037)) (node (lf 12550758539) (lf 963864885774172204) (lf 12550758539) (lf 12550758539)) (node (lf 8781587041621250719886) (lf 1022431474689376278) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2056403) (lf 1153009475603660822) (lf 2056403) (lf 2056403))) (node (node (lf 918813498284261508) (lf 1026922978548154426) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11215841098488869093392) (lf 113257214492726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711885015) (lf 1022424880169648188) (lf 16711885015) (lf 16711885015)) (node (lf 1153060609606910140) (lf 7010591498306157215776) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1677910037) (lf 8926396506) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 126458199326806) (lf 1548349) (lf 1548349)) (node (lf 128108474179749) (lf 6493974566855176880140) (lf 128108474179749) (lf 128108474179749)) (node (lf 3178789) (lf 1153030368069730352) (lf 3178789) (lf 3178789))) (node (node (lf 11208532131) (lf 737308) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 1144039658134306916) (lf 7047094345) (lf 7047094345)) (node (lf 1958091) (lf 1153040261392826382) (lf 1958091) (lf 1958091)) (lf 3440987))) (node (node (node (lf 204807) (lf 138547391594524) (lf 204807) (lf 204807)) (node (lf 103915460059301) (lf 112161863598126) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912858316945) (lf 140754333941786) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523800631) (lf 1153030366324899862) (lf 8523800631) (lf 8523800631))) (node (node (lf 13892968591) (lf 15033171973) (lf 13892968591) (lf 13892968591)) (node (lf 1466515) (lf 1135043453861691446) (lf 1466515) (lf 1466515)) (node (lf 15101255887) (lf 140754334285892) (lf 15101255887) (lf 15101255887)) (node (lf 141304224751841) (lf 1153029267484344352) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 972878685320454294) (lf 1117018059967332357) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 12819325103) (lf 138553498501216) (lf 12819325103) (lf 12819325103)) (node (lf 135805189808295) (lf 7969822179145682452492) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309873) (lf 1153025970828460092) (lf 3309873) (lf 3309873))) (node (node (lf 1368103) (lf 113257214492700) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1022421578413490188) (lf 13758980291) (lf 13758980291)) (node (lf 8389501005) (lf 140747823333396) (lf 8389501005) (lf 8389501005)) (lf 3408231))) (node (node (node (lf 1253521) (lf 95666571755566) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 8486430111093989425198) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352197) (lf 1022418281489170468) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466033208) (lf 7010555466210603302938) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 14026940559) (lf 17046683653) (lf 14026940559) (lf 14026940559)) (node (lf 31339772698647) (lf 7896134307331279798330) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843409) (lf 5903597691702104670220) (lf 1843409) (lf 1843409)) (node (lf 3260681) (lf 1153018272636338212) (lf 3260681) (lf 3260681))) (node (node (lf 33537050976269) (lf 927836086473162780) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953832472922519257092) (lf 8412643151291691417676) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738633) (lf 855761998686879758) (lf 66527500738633) (lf 66527500738633)) (node (lf 3547567) (lf 1153030369411907652) (lf 3547567) (lf 3547567))) (node (node (lf 3825541159) (lf 1117018059967332380) (lf 3825541159) (lf 3825541159)) (node (lf 112713566560397) (lf 1022421578547707918) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 828759092217905172) (lf 7449927727) (lf 7449927727)) (lf 3506547))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 3825606697) (lf 1135033558256893980) (lf 3825606697) (lf 3825606697)) (node (lf 15906513101) (lf 1044959917650018318) (lf 15906513101) (lf 15906513101)) (node (lf 16040911055) (lf 140749299908628) (lf 16040911055) (lf 16040911055))) (node (node (lf 1646761) (lf 11678048302) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 1035923578652672046) (lf 26941189349391) (lf 26941189349391)) (node (lf 48934106587207) (lf 140754334023716) (lf 48934106587207) (lf 48934106587207)) (node (lf 136905775456441) (lf 7010591495007622332442) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14027071633) (lf 963882479369502796) (lf 14027071633) (lf 14027071633)) (node (lf 66524279136297) (lf 963872580879171642) (lf 66524279136297) (lf 66524279136297)) (node (lf 15101272225) (lf 1152999579327774732) (lf 15101272225) (lf 15101272225)) (node (lf 3260685) (lf 1153049058962374692) (lf 3260685) (lf 3260685))) (node (node (lf 12819112091) (lf 918829986595848220) (lf 12819112091) (lf 12819112091)) (node (lf 13758963909) (lf 8486529206778466173004) (lf 13758963909) (lf 13758963909)) (node (lf 136904835916005) (lf 1153003977508569102) (lf 136904835916005) (lf 136904835916005)) (node (lf 3342661) (lf 1153049061109858372) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (node (lf 3154468899) (lf 113261241024556) (lf 3154468899) (lf 3154468899)) (node (lf 14027448519) (lf 127558583386132) (lf 14027448519) (lf 14027448519)) (node (lf 974947) (lf 140751984590868) (lf 974947) (lf 974947))) (node (node (lf 7453250302387237781643) (lf 123154362794038) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7010555477762724118670) (lf 13825065014) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1777753) (lf 1044959919931719728) (lf 1777753) (lf 1777753)) (node (lf 2089211) (lf 1153011675298037792) (lf 2089211) (lf 2089211))) (node (node (lf 1243006692703223812) (lf 1117005966212005966) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124557991190806554) (lf 13825163342) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1892579) (lf 7010438364923710062604) (lf 1892579) (lf 1892579)) (node (lf 3293463) (lf 1153049059096592422) (lf 3293463) (lf 3293463))) (node (node (lf 1564815) (lf 136347495350300) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093574) (lf 123152819290202) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 909355) (lf 1153022669206519822) (lf 909355) (lf 909355)) (lf 3342673))) (node (node (node (lf 1613957) (lf 117656804573212) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 1135001672419770412) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 1022405086678351898) (lf 62128917192783) (lf 62128917192783)) (node (lf 1126035161941164210) (lf 1153012774138593302) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 9961448974183116652550) (lf 1135009369739460666) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318524526737) (lf 1008923970718318646) (lf 97318524526737) (lf 97318524526737)) (node (lf 16711884953) (lf 140754334220348) (lf 16711884953) (lf 16711884953)) (node (lf 1720444884832075838) (lf 7674692299359418548256) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 3825410069) (lf 1026943867054456837) (lf 3825410069) (lf 3825410069)) (node (lf 1423205656064000028) (lf 15033172058) (lf 1423205656064000028) (lf 1423205656064000028)) (node (lf 1892455) (lf 1153009474932572172) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 7674692312553558081592) (lf 3162407) (lf 3162407))) (node (node (lf 8338730055520019054755) (lf 16643981340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012103) (lf 9372063008604333998182) (lf 15638012103) (lf 15638012103)) (node (lf 2056363) (lf 855766396733407252) (lf 2056363) (lf 2056363)) (lf 3375457))) (node (node (node (lf 335897) (lf 11543830572) (lf 335897) (lf 335897)) (node (lf 130304007577765) (lf 125356003328046) (lf 130304007577765) (lf 130304007577765)) (node (lf 1008921229322158224) (lf 1022420480244023328) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16712130791) (lf 6936696432321592819738) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473615) (lf 15435874309) (lf 3288473615) (lf 3288473615)) (node (lf 12685041829) (lf 117660227125306) (lf 12685041829) (lf 12685041829)) (node (lf 1761487) (lf 1022435876628267088) (lf 1761487) (lf 1761487)) (node (lf 141304291852512) (lf 7969930276531855818784) (lf 141304291852512) (lf 141304291852512))) (node (node (lf 12550627467) (lf 126452763590758) (lf 12550627467) (lf 12550627467)) (node (lf 1597507) (lf 139653278580836) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 1153024868095590412) (lf 1908841) (lf 1908841)) (node (lf 3227961) (lf 8560226102284798001212) (lf 3227961) (lf 3227961))) (node (node (lf 88859811120685952419553286) (lf 123151745499164) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1679437) (lf 1044959917515800588) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 936836688792256532) (lf 15906676909) (lf 15906676909)) (lf 3391851)))) (node (node (node (node (lf 286727) (lf 3391869) (lf 286727) (lf 286727)) (node (lf 11879653543) (lf 1135043453861691420) (lf 11879653543) (lf 11879653543)) (node (lf 13758931085) (lf 124804904730644) (lf 13758931085) (lf 13758931085)) (node (lf 16040714415) (lf 1044936275599491092) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812045835) (lf 1008901982968873006) (lf 1812045835) (lf 1812045835)) (node (lf 34637770711055) (lf 1008901981559586862) (lf 34637770711055) (lf 34637770711055)) (node (lf 12618104419557713788950) (lf 1022421580158320678) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 141303956054201) (lf 7969840201240773361690) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1543675923) (lf 1026932874152804428) (lf 1543675923) (lf 1543675923)) (node (lf 11511308765289750265880) (lf 1008908578629353530) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 17248821465) (lf 747674506507747340) (lf 17248821465) (lf 17248821465)) (node (lf 3260687) (lf 1153018272770555942) (lf 3260687) (lf 3260687))) (node (node (lf 1319063) (lf 1008901980485435420) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 8412679181188222074958) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 7010456380421731205134) (lf 136904835915945) (lf 136904835915945)) (node (lf 3260743) (lf 8560262142076933308496) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 95666437472284) (lf 1335435) (lf 1335435)) (node (lf 11611234467) (lf 125355869110316) (lf 11611234467) (lf 11611234467)) (node (lf 14027448463) (lf 1022405086409916438) (lf 14027448463) (lf 14027448463)) (node (lf 811059) (lf 1153006177068728342) (lf 811059) (lf 811059))) (node (node (lf 81000833945388945089052676) (lf 136348368306230) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 15301640246) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 66526963769417) (lf 1022421581366280248) (lf 66526963769417) (lf 66526963769417)) (node (lf 14020088513050675347516) (lf 7674593220167616217120) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 47832447000599) (lf 1026938371710943318) (lf 47832447000599) (lf 47832447000599)) (node (lf 103916399583387) (lf 13825343566) (lf 103916399583387) (lf 103916399583387)) (node (lf 57731139018789) (lf 6493947545257412608012) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391773) (lf 1153022671488221232) (lf 3391773) (lf 3391773))) (node (node (lf 1297054836503805968) (lf 102260621656092) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 5436416071) (lf 1026943867859796064) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 1153024868229808142) (lf 1958125) (lf 1958125)) (lf 3211609))) (node (node (node (lf 319495) (lf 125351036682245) (lf 319495) (lf 319495)) (node (lf 90671650296583557193433100) (lf 95665028251694) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 62128917192777) (lf 1022420479841370138) (lf 62128917192777) (lf 62128917192777)) (node (lf 2023543) (lf 1153022669743390742) (lf 2023543) (lf 2023543))) (node (node (lf 9961593105863866925062) (lf 13825515598) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 97318457409680) (lf 136347495645238) (lf 97318457409680) (lf 97318457409680)) (node (lf 1558312547386998810) (lf 1044959920871243838) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17249067199) (lf 7969849211738563002400) (lf 17249067199) (lf 17249067199))) (node (node (lf 5973155865) (lf 123152819290117) (lf 5973155865) (lf 5973155865)) (node (lf 16980091053) (lf 16643981402) (lf 16980091053) (lf 16980091053)) (node (lf 108203214782563297027211302) (lf 6789194529629104635916) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3309863) (lf 1153025970560024632) (lf 3309863) (lf 3309863))) (node (node (lf 10773348921001831055364) (lf 963882476215304220) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14564335817) (lf 1022401787203895308) (lf 14564335817) (lf 14564335817)) (node (lf 7584194661) (lf 720660604922314772) (lf 7584194661) (lf 7584194661)) (lf 3514795))) (node (node (node (lf 1253511) (lf 94566926204972) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 138550143057966) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 1022431475360464928) (lf 6107586579) (lf 6107586579)) (node (lf 16577781975) (lf 1153009475872096282) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 917511) (lf 5435957261) (lf 5435957261)) (node (lf 12349489316) (lf 12483166266) (lf 12349489316) (lf 12349489316)) (node (lf 1843297) (lf 140751448006736) (lf 1843297) (lf 1843297)) (node (lf 3326211) (lf 1153040262600785952) (lf 3326211) (lf 3326211))) (node (node (lf 33537319477275) (lf 138547525812336) (lf 33537319477275) (lf 33537319477275)) (node (lf 13624713411) (lf 139653412798566) (lf 13624713411) (lf 13624713411)) (node (lf 66528037642343) (lf 1153029266142167052) (lf 66528037642343) (lf 66528037642343)) (node (lf 3391803) (lf 1153030369009254462) (lf 3391803) (lf 3391803))) (node (node (lf 8486285992611741450374) (lf 1026943867054456860) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12248998395249496195084) (lf 1022399588314824718) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 792723697592205332) (lf 1957999) (lf 1957999)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3506557) (lf 548875) (lf 548875)) (node (lf 12416524453) (lf 837764092583657516) (lf 12416524453) (lf 12416524453)) (node (lf 1695823) (lf 124806918242324) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 1044938474622779412) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10403029131) (lf 1116988374025961518) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 9372062977818008420398) (lf 105015240155303) (lf 105015240155303)) (node (lf 16577667287) (lf 1022435873809694758) (lf 16577667287) (lf 16577667287)) (node (lf 1153058410315055288) (lf 7969849208440028119066) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 10403111059) (lf 963883578881130574) (lf 10403111059) (lf 10403111059)) (node (lf 136351858360472) (lf 9372080998813587701818) (lf 136351858360472) (lf 136351858360472)) (node (lf 17248821409) (lf 855760899175251980) (lf 17248821409) (lf 17248821409)) (node (lf 3227925) (lf 7010609516003201613862) (lf 3227925) (lf 3227925))) (node (node (lf 10403111055) (lf 442396) (lf 10403111055) (lf 10403111055)) (node (lf 98531217821732469624815622) (lf 1144027563506221134) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1049465172316979368) (lf 7674566188674247294990) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3457357))) (node (node (node (lf 1597603) (lf 102263641554972) (lf 1597603) (lf 1597603)) (node (lf 12550791339) (lf 138550008840236) (lf 12550791339) (lf 12550791339)) (node (lf 16040714439) (lf 1022418280549646358) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 7010483406417541988374) (lf 2023635) (lf 2023635))) (node (node (lf 112711552835723) (lf 12483354682) (lf 112711552835723) (lf 112711552835723)) (node (lf 62125695688745) (lf 16912449590) (lf 62125695688745) (lf 62125695688745)) (node (lf 12691900407449987383320) (lf 1022435875017654328) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 17249050861) (lf 7674638256163890004000) (lf 17249050861) (lf 17249050861))) (node (node (lf 10256777044238889312262) (lf 1135024762902249558) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 9224227824150619963546) (lf 14362034262) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 107598678076771388835266596) (lf 7674539165976971395084) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3211553) (lf 7969849220534656024624) (lf 3211553) (lf 3211553))) (node (node (lf 123156108083344) (lf 13690830876) (lf 123156108083344) (lf 123156108083344)) (node (lf 5973286981) (lf 9298194966416557129828) (lf 5973286981) (lf 5973286981)) (node (lf 1941675) (lf 1153029266276384782) (lf 1941675) (lf 1941675)) (lf 3342681))) (node (node (node (lf 1368199) (lf 8926396444) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 8264979110216524578862) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298454544) (lf 1022435873004388378) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 7969849206241004863510) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 737285) (lf 11745222795) (lf 11745222795)) (node (lf 3959873587) (lf 1035953265466703926) (lf 3959873587) (lf 3959873587)) (node (lf 16980385997) (lf 1022435875822960708) (lf 16980385997) (lf 16980385997)) (node (lf 9445881521099734106302) (lf 7674728328156437577760) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416458905) (lf 1035953267547095140) (lf 12416458905) (lf 12416458905)) (node (lf 69823216705591) (lf 126458870415456) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805324288167) (lf 7969786150348663422988) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211569) (lf 1153049060304551992) (lf 3211569) (lf 3211569))) (node (node (lf 15369314469) (lf 1008919572671741980) (lf 15369314469) (lf 15369314469)) (node (lf 6107537483) (lf 1022413881831981068) (lf 6107537483) (lf 6107537483)) (node (lf 8389501029) (lf 855768595756695572) (lf 8389501029) (lf 8389501029)) (lf 3457381))) (node (node (node (lf 1253509) (lf 94565516541959) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 927837186790375470) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14430134467) (lf 140754333990944) (lf 14430134467) (lf 14430134467)) (node (lf 66527500640313) (lf 1153012774407028762) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 16643981319) (lf 9731956877) (lf 9731956877)) (node (lf 31339772796951) (lf 7600977394952135344186) (lf 31339772796951) (lf 31339772796951)) (node (lf 193520556703776) (lf 140754334449752) (lf 193520556703776) (lf 193520556703776)) (node (lf 3178761) (lf 8560036937906308562980) (lf 3178761) (lf 3178761))) (node (node (lf 18143888187405) (lf 94561624227868) (lf 18143888187405) (lf 18143888187405)) (node (lf 8338874188302428700867) (lf 138555109113976) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642341) (lf 738668406630416398) (lf 66528037642341) (lf 66528037642341)) (node (lf 3244349) (lf 1153040264614051902) (lf 3244349) (lf 3244349))) (node (node (lf 1384489) (lf 1135030259721961500) (lf 1384489) (lf 1384489)) (node (lf 14027432139) (lf 1022408384407977998) (lf 14027432139) (lf 14027432139)) (node (lf 7584210991) (lf 828753594659684372) (lf 7584210991) (lf 7584210991)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408255) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15637881001) (lf 102266124582956) (lf 15637881001) (lf 15637881001)) (node (lf 12322920480632667160590) (lf 138001863180308) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 140750642249748) (lf 974965) (lf 974965))) (node (node (lf 11476787339) (lf 112159112134710) (lf 11476787339) (lf 11476787339)) (node (lf 131404458762415) (lf 102262098051126) (lf 131404458762415) (lf 131404458762415)) (node (lf 16577650887) (lf 1022420481317765168) (lf 16577650887) (lf 16577650887)) (node (lf 1040507) (lf 1153035864151556122) (lf 1040507) (lf 1040507))) (node (node (lf 14161240211) (lf 1026933971449659397) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665770) (lf 126457528238156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 141302345375905) (lf 1044912086343385100) (lf 141302345375905) (lf 141302345375905)) (node (lf 3162391) (lf 1153025969352065062) (lf 3162391) (lf 3162391))) (node (node (lf 1564827) (lf 123151745204252) (lf 1564827) (lf 1564827)) (node (lf 127008023109831) (lf 1026933972255146062) (lf 127008023109831) (lf 127008023109831)) (node (lf 909421) (lf 7305658328797149446158) (lf 909421) (lf 909421)) (lf 3408207))) (node (node (node (lf 303109) (lf 1105948) (lf 303109) (lf 303109)) (node (lf 6862972516324592599178) (lf 94565516918828) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1712209) (lf 1022435872735952918) (lf 1712209) (lf 1712209)) (node (lf 2056371) (lf 6493992586751244533782) (lf 2056371) (lf 2056371))) (node (node (lf 918828891447050372) (lf 102263507779642) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 91882494582086001678942224) (lf 1117005965339246646) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14564384921) (lf 1022431477239513148) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 7674674284960909033504) (lf 2089087) (lf 2089087))) (node (node (lf 2214797335) (lf 9060614234) (lf 2214797335) (lf 2214797335)) (node (lf 33539064438813) (lf 14362214486) (lf 33539064438813) (lf 33539064438813)) (node (lf 1062977070778040516) (lf 6936696424625011425292) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3195173) (lf 1153035865627951152) (lf 3195173) (lf 3195173))) (node (node (lf 11476967587) (lf 15033171996) (lf 11476967587) (lf 11476967587)) (node (lf 7047159881) (lf 9298276031209849946212) (lf 7047159881) (lf 7047159881)) (node (lf 1958059) (lf 1153049057485979662) (lf 1958059) (lf 1958059)) (lf 3473755))) (node (node (node (lf 598023) (lf 139646432673799) (lf 598023) (lf 598023)) (node (lf 95119232770189) (lf 113261375242286) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322191048) (lf 1022407286104293408) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 7986798679) (lf 1153035863883120662) (lf 7986798679) (lf 7986798679))) (node (node (lf 7600842263877932630150) (lf 15033475168) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550824099) (lf 1144050653250650166) (lf 12550824099) (lf 12550824099)) (node (lf 1843415) (lf 1022431477910601798) (lf 1843415) (lf 1843415)) (node (lf 1157564759124410592) (lf 7674737335355692335136) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 1269787) (lf 1117018060839911524) (lf 1269787) (lf 1269787)) (node (lf 140200551866543) (lf 139653010145376) (lf 140200551866543) (lf 140200551866543)) (node (lf 9076870068535266394310) (lf 1153022669072302092) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 1153029269363392572) (lf 3424567) (lf 3424567))) (node (node (lf 56628540203047) (lf 1135020364117164060) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 8389500973) (lf 792721498568917012) (lf 8389500973) (lf 8389500973)) (lf 3424615))) (node (node (node (lf 1384593) (lf 837765197128482862) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 927837188266770478) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728709) (lf 1022424878559035428) (lf 1728709) (lf 1728709)) (node (lf 113643491687329514818043960) (lf 7231916395095520575514) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10805715085) (lf 17046741118) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 927843783860142138) (lf 34638307581975) (lf 34638307581975)) (node (lf 2105569) (lf 6124958620587021942796) (lf 2105569) (lf 2105569)) (node (lf 3293449) (lf 1153024869706203172) (lf 3293449) (lf 3293449))) (node (node (lf 10478020867438799962124) (lf 94565516541980) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 97926681079912863791333380) (lf 9150512914241415659596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66527500738601) (lf 140747017977870) (lf 66527500738601) (lf 66527500738601)) (node (lf 3195205) (lf 7969930296323065118788) (lf 3195205) (lf 3195205))) (node (node (lf 7046766631) (lf 1135032458745249820) (lf 7046766631) (lf 7046766631)) (node (lf 13758980237) (lf 1022424877082640398) (lf 13758980237) (lf 13758980237)) (node (lf 8523735119) (lf 846773490995822612) (lf 8523735119) (lf 8523735119)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 7046832169) (lf 136347495825436) (lf 7046832169) (lf 7046832169)) (node (lf 14027432077) (lf 140752723230734) (lf 14027432077) (lf 14027432077)) (node (lf 16040911023) (lf 855785088431357972) (lf 16040911023) (lf 16040911023))) (node (node (lf 7379454317793767374980) (lf 918829990421299246) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 95665028546606) (lf 34637904994343) (lf 34637904994343)) (node (lf 65426915254343) (lf 1022413883576811558) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775325369) (lf 1153022670011826202) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14027202705) (lf 112159112249420) (lf 14027202705) (lf 14027202705)) (node (lf 66524279136281) (lf 963872582355566650) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101206689) (lf 693631310173995020) (lf 15101206689) (lf 15101206689)) (node (lf 3162383) (lf 6789194543922755797030) (lf 3162383) (lf 3162383))) (node (node (lf 1319067) (lf 927837185984806940) (lf 1319067) (lf 1319067)) (node (lf 125907840344261) (lf 1035940071998275660) (lf 125907840344261) (lf 125907840344261)) (node (lf 128108608659657) (lf 6125012664882062114830) (lf 128108608659657) (lf 128108608659657)) (node (lf 3162439) (lf 8560226107782356140102) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138823) (lf 9060139013) (lf 1138823) (lf 1138823)) (node (lf 3959808043) (lf 117659287601196) (lf 3959808043) (lf 3959808043)) (node (lf 131405666967751) (lf 17181728788) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 140753058463764) (lf 974931) (lf 974931))) (node (node (lf 1155085) (lf 125353251864630) (lf 1155085) (lf 1155085)) (node (lf 8781505959783715651750) (lf 14362001462) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53332287348809) (lf 140752723509296) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056379) (lf 6494001599448057430048) (lf 2056379) (lf 2056379))) (node (node (lf 1243008891726479364) (lf 1135020364721520718) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105016045559979) (lf 123159127523406) (lf 105016045559979) (lf 105016045559979)) (node (lf 1859779) (lf 7969669056758351577100) (lf 1859779) (lf 1859779)) (node (lf 3326231) (lf 7231952435987167510576) (lf 3326231) (lf 3326231))) (node (node (lf 855771900466610318) (lf 138546787041308) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8486466157489704943750) (lf 125351842578522) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811051) (lf 7010609502809062080526) (lf 811051) (lf 811051)) (lf 3424599))) (node (node (node (lf 1105927) (lf 8926216220) (lf 1105927) (lf 1105927)) (node (lf 26941055082509) (lf 11677384750) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 1022408385213284378) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389599349) (lf 7674638250666331865110) (lf 8389599349) (lf 8389599349))) (node (node (lf 9961593089371192508422) (lf 13690830853) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 797232803100295312) (lf 1035945568885194806) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 9150593986187843141784) (lf 1022424880303865918) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544902529086) (lf 8560136014899087638560) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893717) (lf 1026943869269082208) (lf 5972893717) (lf 5972893717)) (node (lf 12685107373) (lf 15301640282) (lf 12685107373) (lf 12685107373)) (node (lf 57731273252903) (lf 6494001588452941152268) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 1153024871048380472) (lf 3211559) (lf 3211559))) (node (node (lf 1351717) (lf 16912449564) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 1022395190134030348) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 936831191234035732) (lf 1663147) (lf 1663147)) (lf 3408225))) (node (node (node (lf 598057) (lf 918828890909671468) (lf 598057) (lf 598057)) (node (lf 103915728511117) (lf 126455514972206) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229187940496) (lf 1022421579755667488) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130775) (lf 7010483408616565243930) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957263) (lf 15436128358) (lf 5435957263) (lf 5435957263)) (node (lf 12685090981) (lf 12482986042) (lf 12685090981) (lf 12685090981)) (node (lf 2089175) (lf 1044959922079203408) (lf 2089175) (lf 2089175)) (node (lf 141304157634784) (lf 8560226086891635212320) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 102264984453258) (lf 1117019159478976517) (lf 102264984453258) (lf 102264984453258)) (node (lf 4765294659) (lf 15435956326) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7674701295563557027852) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277113) (lf 1153035866433257532) (lf 3277113) (lf 3277113))) (node (node (lf 127005338443943) (lf 7516930076) (lf 127005338443943) (lf 127005338443943)) (node (lf 42336231399437) (lf 140752723214348) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 972865486348091412) (lf 16980484301) (lf 16980484301)) (lf 3457387)))) (node (node (node (node (lf 548871) (lf 3416479) (lf 548871) (lf 548871)) (node (lf 12416524455) (lf 1144052852273938460) (lf 12416524455) (lf 12416524455)) (node (lf 130305886822541) (lf 124805307432980) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144045712428351662) (lf 140749836845076) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1812062219) (lf 1026916381478387758) (lf 1812062219) (lf 1812062219)) (node (lf 91277957943850287122169894) (lf 9371954891426951331886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12618104419007622332438) (lf 1022424878693253158) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 136904835801273) (lf 8560136011600552755226) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1812111379) (lf 112159112429644) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058262794264) (lf 9371954898024021098554) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272225) (lf 792710503452540940) (lf 15101272225) (lf 15101272225)) (node (lf 3326223) (lf 7674674288259443916838) (lf 3326223) (lf 3326223))) (node (node (lf 12819112079) (lf 1035923578652311580) (lf 12819112079) (lf 12819112079)) (node (lf 56630687948871) (lf 8486466157483194499150) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835899593) (lf 1153006176531857422) (lf 136904835899593) (lf 136904835899593)) (node (lf 3342663) (lf 1153040265822011472) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 95666571690012) (lf 1597579) (lf 1597579)) (node (lf 12550774955) (lf 126455380754476) (lf 12550774955) (lf 12550774955)) (node (lf 131405666967695) (lf 1022407285433204758) (lf 131405666967695) (lf 131405666967695)) (node (lf 679987) (lf 6125039690877872898070) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 138547391594550) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959233624260750) (lf 15435874358) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 66526963769369) (lf 1022424879901212728) (lf 66526963769369) (lf 66526963769369)) (node (lf 1711436586065756220) (lf 1153012774809681952) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10256632912558071889926) (lf 117656670568534) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 102816351084699) (lf 136353267253326) (lf 102816351084699) (lf 102816351084699)) (node (lf 107598678076773038304280644) (lf 6789095450437302304780) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3490077) (lf 7010609521500759752752) (lf 3490077) (lf 3490077))) (node (node (lf 10625756950164750401552) (lf 102262098051100) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5973286983) (lf 1035951067114553440) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 7674701296663068655630) (lf 1941731) (lf 1941731)) (lf 3227993))) (node (node (node (lf 581639) (lf 125353251864604) (lf 581639) (lf 581639)) (node (lf 90673421238059478307651596) (lf 1116988373153005614) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62128917192721) (lf 1022424877887946778) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523817079) (lf 7010609507207108591638) (lf 8523817079) (lf 8523817079))) (node (node (lf 9731956875) (lf 13825531982) (lf 9731956875) (lf 9731956875)) (node (lf 97318457376912) (lf 138546787336246) (lf 97318457376912) (lf 97318457376912)) (node (lf 12765696388194831515674) (lf 140754334236734) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17114783983) (lf 8560145022098342395936) (lf 17114783983) (lf 17114783983))) (node (node (lf 10805780631) (lf 123154228707424) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198956) (lf 16912449626) (lf 138551150198956) (lf 138551150198956)) (node (lf 131407277777095) (lf 6936768482219049484300) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457325) (lf 8560172056890246201400) (lf 3457325) (lf 3457325))) (node (node (lf 11611185315) (lf 1008918473160097820) (lf 11611185315) (lf 11611185315)) (node (lf 15638077641) (lf 1022405085738827788) (lf 15638077641) (lf 15638077641)) (node (lf 8389533805) (lf 792718200033984532) (lf 8389533805) (lf 8389533805)) (lf 3375461))) (node (node (node (lf 1384583) (lf 1008900883457245228) (lf 1384583) (lf 1384583)) (node (lf 130304812884133) (lf 139649654702126) (lf 130304812884133) (lf 130304812884133)) (node (lf 1761491) (lf 1022435873407041568) (lf 1761491) (lf 1761491)) (node (lf 1144050661371723990) (lf 6494001596149522546714) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 3288604689) (lf 1106032) (lf 3288604689) (lf 3288604689)) (node (lf 12617924772) (lf 136351925076026) (lf 12617924772) (lf 12617924772)) (node (lf 53332287299617) (lf 140754334384208) (lf 53332287299617) (lf 53332287299617)) (node (lf 3416479) (lf 1153049058693939232) (lf 3416479) (lf 3416479))) (node (node (lf 15944730714125) (lf 139647037456496) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624729795) (lf 16643981424) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243913) (lf 1153030365653811212) (lf 62129454243913) (lf 62129454243913)) (node (lf 3473723) (lf 7969930293024530235454) (lf 3473723) (lf 3473723))) (node (node (lf 1035920284480454790) (lf 1035951066443415580) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124497688531386380) (lf 1022401787338113038) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 882795691481792532) (lf 7584211047) (lf 7584211047)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3539325) (lf 286739) (lf 286739)) (node (lf 15637749925) (lf 11543167020) (lf 15637749925) (lf 15637749925)) (node (lf 44535523106831) (lf 124807186710548) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577312605488510992432) (lf 140750105313300) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 11476770955) (lf 102263507337270) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 9372080992216517935150) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384919) (lf 1044959919260631078) (lf 14564384919) (lf 14564384919)) (node (lf 1121531562716496056) (lf 8560145018799807512602) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 12013723795) (lf 963883579015348302) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 113263388508236) (lf 1531963) (lf 1531963)) (node (lf 141302345441489) (lf 882782497342128140) (lf 141302345441489) (lf 141302345441489)) (node (lf 3277077) (lf 1153024869840420902) (lf 3277077) (lf 3277077))) (node (node (lf 1269911) (lf 113254932594716) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768226848774) (lf 8412724217184495861838) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9150634525732254580904) (lf 1153009475066789902) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3490125))) (node (node (node (lf 7158066364012550996100) (lf 229381) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 139649520484396) (lf 11745452171) (lf 11745452171)) (node (lf 13893165199) (lf 1022424877619511318) (lf 13893165199) (lf 13893165199)) (node (lf 2023603) (lf 7969714098252183502870) (lf 2023603) (lf 2023603))) (node (node (lf 112711552868493) (lf 918836587491065914) (lf 112711552868493) (lf 112711552868493)) (node (lf 62125695672361) (lf 17046683702) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101272279) (lf 1044959920468590648) (lf 15101272279) (lf 15101272279)) (node (lf 17249050813) (lf 7969786161343779700768) (lf 17249050813) (lf 17249050813))) (node (node (lf 963853893275631750) (lf 123154228576346) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224218816401005428890) (lf 123159664394326) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 130307766132933) (lf 8559982881516640485388) (lf 130307766132933) (lf 130307766132933)) (node (lf 3244321) (lf 1153025970023153712) (lf 3244321) (lf 3244321))) (node (node (lf 1335331) (lf 13825064988) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 9371981942711529554020) (lf 7047028805) (lf 7047028805)) (node (lf 1958115) (lf 1153030365788028942) (lf 1958115) (lf 1958115)) (lf 3359067))) (node (node (node (lf 1630343) (lf 136348368306204) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 9150422825756193669166) (lf 103915728511147) (lf 103915728511147)) (node (lf 101553901350691461164236816) (lf 1044959918455324698) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800679) (lf 1153025968278323222) (lf 8523800679) (lf 8523800679))) (node (node (lf 13892706443) (lf 1089626) (lf 13892706443) (lf 13892706443)) (node (lf 1532083) (lf 1135033558256894006) (lf 1532083) (lf 1532083)) (node (lf 2072781) (lf 1044959921273897028) (lf 2072781) (lf 2072781)) (node (lf 141304359002361) (lf 7969876233336327274528) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 14563942553) (lf 1035953267681312868) (lf 14563942553) (lf 14563942553)) (node (lf 69823216705583) (lf 15033303136) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108608413863) (lf 1153018271025725452) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244337) (lf 7674701321951836094524) (lf 3244337) (lf 3244337))) (node (node (lf 15369347237) (lf 1026933971449659420) (lf 15369347237) (lf 15369347237)) (node (lf 6107553867) (lf 1022418279878557708) (lf 6107553867) (lf 6107553867)) (node (lf 7315693645) (lf 936833390257324052) (lf 7315693645) (lf 7315693645)) (lf 3506533))) (node (node (node (lf 1384581) (lf 1116987274514333740) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 8265069182209072152622) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430134419) (lf 1022408385884373028) (lf 14430134419) (lf 14430134419)) (node (lf 13872496543863466164312) (lf 6789194537325686030362) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10805715087) (lf 16912449541) (lf 10805715087) (lf 10805715087)) (node (lf 34638441930791) (lf 918836584605384762) (lf 34638441930791) (lf 34638441930791)) (node (lf 1585320401054597152) (lf 140753059471464) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211529) (lf 6789194542823244169252) (lf 3211529) (lf 3211529))) (node (node (lf 33537319477269) (lf 11543085084) (lf 33537319477269) (lf 33537319477269)) (node (lf 1613893) (lf 139654620758136) (lf 1613893) (lf 1613893)) (node (lf 62129454227529) (lf 747675606019375118) (lf 62129454227529) (lf 62129454227529)) (node (lf 3309885) (lf 1153049060707205182) (lf 3309885) (lf 3309885))) (node (node (lf 2751782949) (lf 1035953265466703900) (lf 2751782949) (lf 2751782949)) (node (lf 114912724082829) (lf 1022413881966198798) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 855775192826560532) (lf 8523735143) (lf 8523735143)) (lf 3506545)))) (node (node (node (node (lf 1138821) (lf 3441023) (lf 1138821) (lf 1138821)) (node (lf 1400875) (lf 7600896322462261133356) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 124807857881108) (lf 114912858300615) (lf 114912858300615)) (node (lf 958563) (lf 140750776483860) (lf 958563) (lf 958563))) (node (node (lf 13624270987) (lf 117656670355510) (lf 13624270987) (lf 13624270987)) (node (lf 131403519221903) (lf 1116994970222805046) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430036119) (lf 1022421580829409328) (lf 14430036119) (lf 14430036119)) (node (lf 1007707) (lf 1153040262198132762) (lf 1007707) (lf 1007707))) (node (node (lf 945853788618670227) (lf 1026933973664432206) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 94905178124558541550665754) (lf 13691125836) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 827491) (lf 140746883760140) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 1153030367398641702) (lf 3211543) (lf 3211543))) (node (node (lf 12819030159) (lf 125351036895260) (lf 12819030159) (lf 12819030159)) (node (lf 7896134315035445444742) (lf 1035941171509903438) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 893003) (lf 1153012773601722382) (lf 893003) (lf 893003)) (lf 3440975))) (node (node (node (lf 565253) (lf 112159112134684) (lf 565253) (lf 565253)) (node (lf 1417261) (lf 1008900882047959084) (lf 1417261) (lf 1417261)) (node (lf 53331750412365) (lf 1044959918186889238) (lf 53331750412365) (lf 53331750412365)) (node (lf 1859795) (lf 1153011674626949142) (lf 1859795) (lf 1859795))) (node (node (lf 918828891648401540) (lf 102263641997370) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11216124826914795094032) (lf 1135020364117164086) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 136903762043033) (lf 1022435875286089788) (lf 136903762043033) (lf 136903762043033)) (node (lf 1720444884832141422) (lf 7969822190140798730272) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 3825410071) (lf 136348368306266) (lf 3825410071) (lf 3825410071)) (node (lf 68723570860077) (lf 136353804124246) (lf 68723570860077) (lf 68723570860077)) (node (lf 1062977070778040484) (lf 7010483400919983849484) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3227941) (lf 1153040263674527792) (lf 3227941) (lf 3227941))) (node (node (lf 12013838499) (lf 15301640220) (lf 12013838499) (lf 12013838499)) (node (lf 13490512069) (lf 9372063007504822370404) (lf 13490512069) (lf 13490512069)) (node (lf 1859787) (lf 720658405899026452) (lf 1859787) (lf 1859787)) (lf 3490139))) (node (node (node (lf 204817) (lf 837764097616855084) (lf 204817) (lf 204817)) (node (lf 103915460059277) (lf 117659421818926) (lf 103915460059277) (lf 103915460059277)) (node (lf 8265082710607389065360) (lf 1022408385615937568) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798647) (lf 1153040261929697302) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 15033491552) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 1144052852273938486) (lf 12550824083) (lf 12550824083)) (node (lf 1843407) (lf 1022435875957178438) (lf 1843407) (lf 1843407)) (node (lf 141304291885304) (lf 7969885240535582031904) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 50031738724379) (lf 1144039658604183652) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 126459138850916) (lf 17114325179) (lf 17114325179)) (node (lf 9076870068535266394278) (lf 7010609501709550452748) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473719) (lf 7674737350748855124028) (lf 3473719) (lf 3473719))) (node (node (lf 88858040197222780681601030) (lf 1008923970718318620) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198019) (lf 1022425976460066828) (lf 13893198019) (lf 13893198019)) (node (lf 7315497005) (lf 828750296124751892) (lf 7315497005) (lf 7315497005)) (lf 3457383))) (node (node (node (lf 1646737) (lf 11677319173) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 9298086850338686091310) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1777861) (lf 1022431475628900388) (lf 1777861) (lf 1777861)) (node (lf 141303956299993) (lf 7305703371390492999706) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 11879456909) (lf 17046683655) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855654) (lf 8265069188806141919290) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1843361) (lf 6493893502061884063756) (lf 1843361) (lf 1843361)) (node (lf 3326217) (lf 7674701308757696561188) (lf 3326217) (lf 3326217))) (node (node (lf 10478020865789331144716) (lf 1116987273641295900) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11953940559313576148996) (lf 9371873843126332932172) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 66528037642313) (lf 6051207674188580175886) (lf 66528037642313) (lf 66528037642313)) (node (lf 3227973) (lf 8560226106682844512324) (lf 3227973) (lf 3227973))) (node (node (lf 3288670245) (lf 1144039658134208540) (lf 3288670245) (lf 3288670245)) (node (lf 14027432133) (lf 1022425976594284558) (lf 14027432133) (lf 14027432133)) (node (lf 8523735087) (lf 855780690384781332) (lf 8523735087) (lf 8523735087)) (lf 3375481))))) (node (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 7046897705) (lf 138546787516444) (lf 7046897705) (lf 7046897705)) (node (lf 130306155323533) (lf 140754333843470) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718415) (lf 936849882931986452) (lf 17114718415) (lf 17114718415))) (node (node (lf 1138699) (lf 963865986695086126) (lf 1138699) (lf 1138699)) (node (lf 26941189316623) (lf 1135002771931217966) (lf 26941189316623) (lf 26941189316623)) (node (lf 48934106488855) (lf 1022418281623388198) (lf 48934106488855) (lf 48934106488855)) (node (lf 141303956185305) (lf 7010609509406131847194) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7674638256168252850316) (lf 1008918475643289676) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1405154423445192728) (lf 1026922976333479994) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 17248821409) (lf 720652908340871180) (lf 17248821409) (lf 17248821409)) (node (lf 3211535) (lf 7674638259462424887334) (lf 3211535) (lf 3211535))) (node (node (lf 10805764239) (lf 963865983540641820) (lf 10805764239) (lf 10805764239)) (node (lf 15369609413) (lf 9150621000632472748108) (lf 15369609413) (lf 15369609413)) (node (lf 128108608659625) (lf 6493947546356924235790) (lf 128108608659625) (lf 128108608659625)) (node (lf 3211591) (lf 1153035867104346182) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204359) (lf 125353386082309) (lf 1204359) (lf 1204359)) (node (lf 3959775243) (lf 11543461932) (lf 3959775243) (lf 3959775243)) (node (lf 114912858267791) (lf 17181925396) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 6789095455934860443670) (lf 974899) (lf 974899))) (node (node (lf 42334217805837) (lf 8926396470) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781442908838841073806) (lf 737334) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 66526963769431) (lf 140754334122032) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072701) (lf 6789149504627947126816) (lf 2072701) (lf 2072701))) (node (node (lf 1243008891927830532) (lf 117656670388310) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 105016045559963) (lf 125358150811726) (lf 105016045559963) (lf 105016045559963)) (node (lf 1859747) (lf 1153003977374351372) (lf 1859747) (lf 1859747)) (node (lf 3162395) (lf 7674674293757002055728) (lf 3162395) (lf 3162395))) (node (node (lf 1318945) (lf 12482723868) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 138546787516506) (lf 1646665) (lf 1646665)) (node (lf 614443) (lf 7674692289463813898254) (lf 614443) (lf 614443)) (lf 3473751))) (node (node (node (lf 122887) (lf 123154228576284) (lf 122887) (lf 122887)) (node (lf 33538393350157) (lf 1008901980485500974) (lf 33538393350157) (lf 33538393350157)) (node (lf 62128917192781) (lf 1022413882771505178) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121131109) (lf 1153018271696814102) (lf 8121131109) (lf 8121131109))) (node (node (lf 81605370723237347941498886) (lf 13691297868) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318457409704) (lf 1117010363385823286) (lf 97318457409704) (lf 97318457409704)) (node (lf 1558312547387064394) (lf 1022425979815510078) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249067255) (lf 1153024869437767712) (lf 17249067255) (lf 17249067255))) (node (node (lf 3825475609) (lf 1026943867054456839) (lf 3825475609) (lf 3825475609)) (node (lf 16980091067) (lf 15435874394) (lf 16980091067) (lf 16980091067)) (node (lf 108203214782563847118798918) (lf 7010510422517748121612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 7674701319752812838968) (lf 3227943) (lf 3227943))) (node (node (lf 10773096719422698307588) (lf 17046683676) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14564270277) (lf 124803965157388) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 972859988789870612) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473761))) (node (node (node (lf 79791760605869320014184452) (lf 927836090164428844) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 11677859886) (lf 130304812916909) (lf 130304812916909)) (node (lf 1728595) (lf 1022424878290599968) (lf 1728595) (lf 1728595)) (node (lf 17114783975) (lf 7674566195271317061658) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 917509) (lf 2214731789) (lf 2214731789)) (node (lf 103366442500260) (lf 123157785346106) (lf 103366442500260) (lf 103366442500260)) (node (lf 2089167) (lf 140751447810128) (lf 2089167) (lf 2089167)) (node (lf 3195139) (lf 1153035864554209312) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 1117019160351539302) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 8560145011103226118156) (lf 66527500755045) (lf 66527500755045)) (node (lf 3309881) (lf 1153040264479834172) (lf 3309881) (lf 3309881))) (node (node (lf 127005338427555) (lf 138546787336220) (lf 127005338427555) (lf 127005338427555)) (node (lf 44535388872717) (lf 140754333827084) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 1044923081459761172) (lf 16980484269) (lf 16980484269)) (lf 3539307)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 15637749927) (lf 95669054717996) (lf 15637749927) (lf 15637749927)) (node (lf 15906480269) (lf 124805710135316) (lf 15906480269) (lf 15906480269)) (node (lf 62129856716849) (lf 855787287454646292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2885902347) (lf 95665028186117) (lf 2885902347) (lf 2885902347)) (node (lf 97318524510375) (lf 1035923579323858990) (lf 97318524510375) (lf 97318524510375)) (node (lf 14564384979) (lf 1022425978204897318) (lf 14564384979) (lf 14564384979)) (node (lf 1153058410315186392) (lf 1153024869035114522) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1812127763) (lf 1117004866700378188) (lf 1812127763) (lf 1812127763)) (node (lf 16711622825) (lf 1135009369001164858) (lf 16711622825) (lf 16711622825)) (node (lf 17248821457) (lf 828739301008375820) (lf 17248821457) (lf 17248821457)) (node (lf 3178773) (lf 8560118003799113007142) (lf 3178773) (lf 3178773))) (node (node (lf 1319055) (lf 95665028186140) (lf 1319055) (lf 1319055)) (node (lf 98530627489893313900199942) (lf 963883577471844430) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1117020816129425608) (lf 6125039686479826386958) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375437) (lf 1153049061915164752) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1335443) (lf 9060139036) (lf 1335443) (lf 1335443)) (node (lf 11611234443) (lf 11543642156) (lf 11611234443) (lf 11611234443)) (node (lf 13893198023) (lf 1022408384944848918) (lf 13893198023) (lf 13893198023)) (node (lf 111830139851395718072385586) (lf 6493974572352735019030) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 81000834017453136398098436) (lf 12482723845) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 917558) (lf 1450033) (lf 1450033)) (node (lf 12691792317210438467608) (lf 1022425979412856888) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1711436586065690684) (lf 6936768493214165762080) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 10256777027746147745798) (lf 1117010364258517078) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227824150620029098) (lf 138552290541646) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 107598678076773038304280612) (lf 6936669403027247153164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522845) (lf 1153024870511509552) (lf 3522845) (lf 3522845))) (node (node (lf 1297089471455625232) (lf 1116994970222805020) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047028807) (lf 9298194964217533874272) (lf 7047028807) (lf 7047028807)) (node (lf 2056429) (lf 7969849201842958352398) (lf 2056429) (lf 2056429)) (lf 3277145))) (node (node (node (lf 1171591) (lf 125351036682247) (lf 1171591) (lf 1171591)) (node (lf 90673421238057828838834188) (lf 1135002771930923054) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 101553310987325458780586000) (lf 1022425977399590938) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 1153024868766679062) (lf 8121147495) (lf 8121147495))) (node (node (lf 96216999387275) (lf 14362001413) (lf 96216999387275) (lf 96216999387275)) (node (lf 97318323159184) (lf 1135030259721961526) (lf 97318323159184) (lf 97318323159184)) (node (lf 1843405) (lf 1022425980218163268) (lf 1843405) (lf 1843405)) (node (lf 17114783935) (lf 1153025968949411872) (lf 17114783935) (lf 17114783935))) (node (node (lf 12416393367) (lf 123152819290119) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 17046683738) (lf 1564735) (lf 1564735)) (node (lf 131407277777063) (lf 7010555458514021908492) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522861) (lf 1153035866164822072) (lf 3522861) (lf 3522861))) (node (node (lf 15369281699) (lf 1026932871938015260) (lf 15369281699) (lf 15369281699)) (node (lf 15638143177) (lf 1022407284762116108) (lf 15638143177) (lf 15638143177)) (node (lf 7584194637) (lf 828746997589819412) (lf 7584194637) (lf 7584194637)) (lf 3391845))) (node (node (node (lf 1646727) (lf 1026915281966759980) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 7600977388355065577518) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728707) (lf 1044959918857977888) (lf 1728707) (lf 1728707)) (node (lf 2039929) (lf 6789149501329412243482) (lf 2039929) (lf 2039929))) (node (node (lf 5436088337) (lf 16643981317) (lf 5436088337) (lf 5436088337)) (node (lf 12617973924) (lf 138550948364346) (lf 12617973924) (lf 12617973924)) (node (lf 193520556769360) (lf 1044959922616074328) (lf 193520556769360) (lf 193520556769360)) (node (lf 3514795) (lf 6494001601647080685604) (lf 3514795) (lf 3514795))) (node (node (lf 33537051025429) (lf 1135043454465704056) (lf 33537051025429) (lf 33537051025429)) (node (lf 14161600707) (lf 16912449648) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 1153035863212032012) (lf 62129454243881) (lf 62129454243881)) (node (lf 3506491) (lf 8560226103384309628990) (lf 3506491) (lf 3506491))) (node (node (lf 1035923583082487942) (lf 123152819290140) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 12249124496039062568972) (lf 1022405085873045518) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523751535) (lf 140748494503956) (lf 8523751535) (lf 8523751535)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 12416589993) (lf 94565516623916) (lf 12416589993) (lf 12416589993)) (node (lf 12322920481182758551622) (lf 124807320944660) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 111225344864161882050265136) (lf 936853181466918932) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 13624254603) (lf 1089590) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221927) (lf 12482723894) (lf 131403519221927) (lf 131403519221927)) (node (lf 119311441649815) (lf 140752723427366) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058409375531192) (lf 1153025968546758682) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 14161207443) (lf 113258623877198) (lf 14161207443) (lf 14161207443)) (node (lf 34638710399019) (lf 117661435084876) (lf 34638710399019) (lf 34638710399019)) (node (lf 123709622460577) (lf 891789696731086860) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293461) (lf 7674701309857208188966) (lf 3293461) (lf 3293461))) (node (node (lf 12819062927) (lf 117653515976732) (lf 12819062927) (lf 12819062927)) (node (lf 127007486173379) (lf 1008919573745631310) (lf 127007486173379) (lf 127007486173379)) (node (lf 1117020816129196200) (lf 6789140487533087719438) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3539277))) (node (node (node (lf 106501) (lf 1089564) (lf 106501) (lf 106501)) (node (lf 12550758563) (lf 9298086849239174463532) (lf 12550758563) (lf 12550758563)) (node (lf 16040714383) (lf 1022425977131155478) (lf 16040714383) (lf 16040714383)) (node (lf 2056419) (lf 8560009908611962896406) (lf 2056419) (lf 2056419))) (node (node (lf 774698310208405636) (lf 927843786745823290) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 62125695672337) (lf 963883575726948406) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564384969) (lf 140752723574840) (lf 14564384969) (lf 14564384969)) (node (lf 16980484285) (lf 1153018272367902752) (lf 16980484285) (lf 16980484285))) (node (node (lf 1253401) (lf 125353251864666) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 125358687682646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307766132901) (lf 1153006176397639692) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277089) (lf 1153029268558086192) (lf 3277089) (lf 3277089))) (node (node (lf 2617548835) (lf 14362001436) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1135032458745348196) (lf 5973352521) (lf 5973352521)) (node (lf 2056431) (lf 1153035863346249742) (lf 2056431) (lf 2056431)) (lf 3391835))) (node (node (node (lf 139271) (lf 136347495137287) (lf 139271) (lf 139271)) (node (lf 97318390292621) (lf 9297996778346138517550) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858317001) (lf 140752723329050) (lf 114912858317001) (lf 114912858317001)) (node (lf 8523800663) (lf 1153029266813255702) (lf 8523800663) (lf 8523800663))) (node (node (lf 113811198697611) (lf 737287) (lf 113811198697611) (lf 113811198697611)) (node (lf 1466531) (lf 138546787516470) (lf 1466531) (lf 1466531)) (node (lf 16913268940) (lf 140752723673156) (lf 16913268940) (lf 16913268940)) (node (lf 141304359002337) (lf 8560172043696106668064) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14564139161) (lf 125353251962980) (lf 14564139161) (lf 14564139161)) (node (lf 69823216672815) (lf 136354475212896) (lf 69823216672815) (lf 69823216672815)) (node (lf 131407143297191) (lf 7010591487311040937996) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260721) (lf 7969849227131725791292) (lf 3260721) (lf 3260721))) (node (node (lf 8412490009117514285188) (lf 1035941170838618140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13893214411) (lf 1022420478901846028) (lf 13893214411) (lf 13893214411)) (node (lf 7315693613) (lf 1044919782924828692) (lf 7315693613) (lf 7315693613)) (lf 3359079))) (node (node (node (lf 1646725) (lf 1135001673023848492) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 8412643134799017001006) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1777875) (lf 1022413883442593828) (lf 1777875) (lf 1777875)) (node (lf 13872496543863466164280) (lf 6936768489915630878746) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 11879456911) (lf 16912523388) (lf 11879456911) (lf 11879456911)) (node (lf 34638441930775) (lf 8265060181606887161914) (lf 34638441930775) (lf 34638441930775)) (node (lf 1843417) (lf 140754334580840) (lf 1843417) (lf 1843417)) (node (lf 3227913) (lf 7010555471708161441828) (lf 3227913) (lf 3227913))) (node (node (lf 33537319477261) (lf 918828887084204060) (lf 33537319477261) (lf 33537319477261)) (node (lf 55530505150531) (lf 139654889193596) (lf 55530505150531) (lf 55530505150531)) (node (lf 62129454227497) (lf 792711602964168718) (lf 62129454227497) (lf 62129454227497)) (node (lf 3350935) (lf 8560181070686570725444) (lf 3350935) (lf 3350935))) (node (node (lf 3288670247) (lf 125351842578460) (lf 3288670247) (lf 3288670247)) (node (lf 13758980293) (lf 1022418280012775438) (lf 13758980293) (lf 13758980293)) (node (lf 7449927759) (lf 140748628738068) (lf 7449927759) (lf 7449927759)) (lf 3424627)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (node (lf 3154485291) (lf 837764096207568940) (lf 3154485291) (lf 3154485291)) (node (lf 14027448523) (lf 124808529051668) (lf 14027448523) (lf 14027448523)) (node (lf 958547) (lf 1044949469739221012) (lf 958547) (lf 958547))) (node (node (lf 11476885643) (lf 8926216246) (lf 11476885643) (lf 11476885643)) (node (lf 131403384938639) (lf 1135009369000722486) (lf 131403384938639) (lf 131403384938639)) (node (lf 16577650839) (lf 1022424879364341808) (lf 16577650839) (lf 16577650839)) (node (lf 1007675) (lf 1153049058291286042) (lf 1007675) (lf 1007675))) (node (node (lf 10182728842672787832836) (lf 113258624057422) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178124558541550600218) (lf 139651667968076) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843875) (lf 6124994649384040972300) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 1153035864956862502) (lf 3227927) (lf 3227927))) (node (node (lf 1237135) (lf 126450682740764) (lf 1237135) (lf 1237135)) (node (lf 8486430125394151096454) (lf 9371981930616901648462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 892971) (lf 7674638246268285353998) (lf 892971) (lf 892971)) (lf 3457359))) (node (node (node (lf 1155205) (lf 113258623778844) (lf 1155205) (lf 1155205)) (node (lf 33538393350187) (lf 1026915280557473836) (lf 33538393350187) (lf 33538393350187)) (node (lf 62127843434573) (lf 140752723296278) (lf 62127843434573) (lf 62127843434573)) (node (lf 1859763) (lf 7305658333195195957270) (lf 1859763) (lf 1859763))) (node (node (lf 1171471) (lf 1116994971095728186) (lf 1171471) (lf 1171471)) (node (lf 11216124826914660876304) (lf 1144027563506122806) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 16711950553) (lf 1044959920737026108) (lf 16711950553) (lf 16711950553)) (node (lf 14093884496544902529086) (lf 1153022670414479392) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893719) (lf 138547391594586) (lf 5972893719) (lf 5972893719)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 1044961022799544484) (lf 7674566187574735667212) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3260709) (lf 1153049059767681072) (lf 3260709) (lf 3260709))) (node (node (lf 11476983971) (lf 15435874332) (lf 11476983971) (lf 11476983971)) (node (lf 14027399367) (lf 1144040757645934694) (lf 14027399367) (lf 14027399367)) (node (lf 1859755) (lf 747680004065902612) (lf 1859755) (lf 1859755)) (lf 3539291))) (node (node (node (lf 335889) (lf 11543085061) (lf 335889) (lf 335889)) (node (lf 103915728511141) (lf 11677679662) (lf 103915728511141) (lf 103915728511141)) (node (lf 941365585509941392) (lf 1022413883174158368) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986667575) (lf 1153049058022850582) (lf 7986667575) (lf 7986667575))) (node (node (lf 1140973581) (lf 15301640197) (lf 1140973581) (lf 1140973581)) (node (lf 12685090995) (lf 112162668904506) (lf 12685090995) (lf 12685090995)) (node (lf 2089185) (lf 1044959921408114758) (lf 2089185) (lf 2089185)) (node (lf 1157564759124410592) (lf 8560181050895361425440) (lf 1157564759124410592) (lf 1157564759124410592))) (node (node (lf 10404224881745549475850) (lf 1144039658738401380) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17114325167) (lf 15301738596) (lf 17114325167) (lf 17114325167)) (node (lf 9076843046387410583718) (lf 7674692288364302270476) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178809) (lf 1153030368875036732) (lf 3178809) (lf 3178809))) (node (node (lf 88859811084653856798556166) (lf 1035945568885194780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197963) (lf 1022431474018287628) (lf 13893197963) (lf 13893197963)) (node (lf 16980484325) (lf 846764694902669332) (lf 16980484325) (lf 16980484325)) (lf 3342697))) (node (node (node (lf 1384601) (lf 11678031918) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 9298122879135705120814) (lf 1433647) (lf 1433647)) (node (lf 14497235140) (lf 1044959919126413348) (lf 14497235140) (lf 14497235140)) (node (lf 141303956299961) (lf 7674638252865355120666) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 14026940557) (lf 17046757502) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730988573316399126) (lf 8412643141396086767674) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 15101272273) (lf 7010402336126691033100) (lf 15101272273) (lf 15101272273)) (node (lf 3195149) (lf 1153029267752779812) (lf 3195149) (lf 3195149))) (node (node (lf 10478020867438799912972) (lf 1135001672419213340) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11953940561512800755716) (lf 8412724216084984234060) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 66528037642281) (lf 6124994650483552600078) (lf 66528037642281) (lf 66528037642281)) (node (lf 3260741) (lf 1153035866970128452) (lf 3260741) (lf 3260741))) (node (node (lf 3825541157) (lf 126451354222620) (lf 3825541157) (lf 3825541157)) (node (lf 130306155323589) (lf 1022431474152505358) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 936845484885409812) (lf 7449731119) (lf 7449731119)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p30634 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8941a8831a8ea31d443b650d383ea3252860d0c100cd1ed63da88190f8613ba3edc7db10061e723e9c7f30fa5434625f847e8def1fec37b8066a19f114c84dd09b00cd428e03390a3038d433632485d30a3a0bac17481c5067214bc35587d18fa2200c4074293852607aa865d0b321621a4a864c7a90e37201438d50c78fba1eea858c1532161245620a84871229431603386f70ff61d5415e50b9a1721c7a861c2fb050a2912444c287090e2222388c8070e21430637f86f4a17f1cd40d850bd821604ba855c2bd06161d8c3aa4add953e42ac56e475b90061d6a3fbc8030fee18ba3d6c7fb0f5942ee3988705900a1c1285cc7fb0e6942be8578aeea16f0d4456e50b58cb6122480c85468dff201c37f50b382aa42c60808084a15f0d4c55950ad86a642ae1aa8a4ea1531bfc403871ca14f1a8c27450a580ce0724851c73b0de9428625986f980ce1be43d7509ba1361bda84fc3b7029213b42598455213b1eb484dc7fb0f414266352834c92bf013c156473d8ff61cf24aec95d12be02123dec0f901091b160ab8084863f195c23484c90f7a1f2c3b78821063e168c362509783fa071a82cc6a30c12416284ac7710ef21efa849c6a30cce180436950918d3e0d4c8325015a02a1b4a3d2c8030f49423e08280849f831a7c0ae8fc0a0271de43b8475d8eba1f763f987dc902f1a7c1a990128d7f205c3b486278d361afc313831aa11b3eec404508b88d2131a844c10508ca421e04182cea10b20343e2479990321e6280dc51f2035420e1248d4ea10319542fa86bca0ff0e342a3506b8f9241aa83ec3c901091c9e4028726a0f71cdc83cc6f900cd1d8e3fd8762a0ef08542cb47678f821d9a83ac469091541ce37886bca02b18d419747e58bde1af23dbc7e50b511bb6376880a8de31a7440b881b0de21bb440487b7202a167435750718466171a837c69d0f9241ac3da86bd0de2186c40486a8a0db20643da506b8d3a132c26485a120791b0e34d86c2a0d31f1427950678bf61b0a832c6590d811f2634c881710361bc437688090f6e4192377c6ef0f913ffe0338fff0619419626584c90b3a187c35450638bde196435e505b8bb6416c35e42cb88de11c401a42c7859601ec16350618bfa1a6c32c83570d7d417e1ef83dd0069152e28f854aa0bb148c301839b0cd6158282dd01f0d5d41661ad86d2a0af083c104853ca0ab148c29381ea8fc31bc43f085a8a0a716a440488190fc1414637787bca09f1764826c69b20921aa4825c8090de21ed440b8faca0930f542fd869b0c36187c35e8461098d411e40687b6a08b0f6c1ec803488c311843db437181420dc408d8034a0870d242f38274a08315942a4503fa03a207281ec6250d7940ee2928527006940e632b86bc8f271fcc3c950378c2a40d6405880d0fd940ce7cb87eaa06317a47f3502f87a61a6c40d86ed0f6e205c37888090d52187c263502d8bde40ae34d86bea05314842ef853ca04f3b3c70c81731ad140960e081f0a047036411983590551408611982a8a03f401c40b501d90061f6a3f1c7e30b51406e1c6854aa0331f743f987a6a02f03f416650158d3a131c30f86aca0270b4c18d50118b3e169c30c82830831403e11282d306451af634d86bca01b131c1f6900b8f6a20643c750098f6a401e40c88088ea31fcc3a8500583d218140f6500380a607a43028fc4a0030c2c0338fff8eca1be63f486f89ffb0da41cf454f80a6153c14b81ea9ff704040d940b7807e099405b4ff98e22201c3994ff781ce06aa7f9c2d5065d3b8e24784930c853b767f98edd07563b8a774cff51dd20ee47714ff587760edc7724ff3875a0edc76d4ff18aaa0f0c7ee45578a46155c2e34fef8372075a7f6c05506da0f5c1ce4fe98a4214941c44ed78416082413a4ed39fd23b5c1d88ee49da33b441d583a91da53b4676d83b11da13fae7f58edf07523b5a7f5c3af076a3b42217c42f06da0e727f4c3b9076a3b4a7cac42f1f293f9e352822d0b8d3f960ab83cf1fc13f8e30183d70b8d3f760298fdc9d4308141008ea09fc3014c10680849fbf080c1834001802200040ff81c69fbb07b401983a09fb70efc21184629fb301541e180849faf3bb43088ee69fab09941674fd38a461a8c33386429fa309ac7e34fcf9f8e02e47e6c5e904e93f2e34483130102165a7e4c3cd0d12165a7e3c03f016d1cee403873a9f8b082402981b903d9001e00980070002019c1c786f30f0b20143c246b18de220243584fc38d321da43b786f10dde20243de84c90996187c2ce86b09f830c8431684cc9f7f1a842ef86b89f7b0f340424fbb90321da27dcc69b05a619641918fa70d7d3ede7d584ee88c31bb440d445b88b601f42304fb5887a0f441f64fb3887a13ca3b5c69b0ed61dbc37686ef10361ef435e85a109953e862ee8fa09f630b54176453b8a4214ea7d7c71f0ff61c227d6c69b0bf60f5435e8625098d3eae7cb87c29f5307547d1c521070e15027cec69b1f461bc44048f9d0ed61bb440d86c10d86186c2cd86aa9f3b0c743108f9c9f4f206c7d2c80d0ed53e8e34d8769102e0c7431386c09f43029c1274f9f887a13ba7cec31f0b3e1aaa7cdc69b0f6a1edc37886ed1012206c354859b0d791f8e40687e29f330b4c1904f979032205a7cac36d07493e4e1e8838d082d164603c807f059d163e2c780830b21) (ReplayFast.packedGroup 6 0x3ec208517f841a07ba403c6090466201a8bec07d071145ee0a98312a2f301e4232517785aa0ba2136c26d0b8d45d60ea91738bc615028b8c60b0b8d45be116832ea1370b543214451a13611428b6d05110421b028b5c64d0c8a455a8b4c81b0dda1aa28b3c5d322cb19243545163845a3fca8b0c23722bf08e4165515d812a3f1a8adc1cd04e9451e3319146a2b3160c88551579f36131c2ce85a10d52407c35e51558f8a1f0c3768f970d52166c35e51539f2e131c2d086bca2a3158c347514f8ac60e2c2ad51478b06451a8a6d0510991451e2ad855f0b56181482b914703d1452e80f86aaa29318142ad5147837214f28a2c3690739450e32485d30f7641443e988130a5e1aac0e2833905dd4506300866707820f3c2ad513f8c02199c2b0855b041e1662067c235019e0aa289ecee71dc210546ca513b8f0e1bf41bd5139841e07a289bc1c103d144d626a838908fd44ce82384c6a2630de4897c77700cd1ff640686750f161ff2896ceeb1dc2121c71c43858bc20e1429d512b84660ab2317d0510c5d44a62ef853aa24f1a441e78692a24b1bb43ff51238436164a890c6470ace19da88fc6790f061ee288ec2a9055608c40f6511b89121e943dc51198e961bd288bc233065d44560ea82e6a22739542438f72a2231b9c383510f8e361baa886c5d90d51442e2f083870a75442680486ac8ff710f43fd51078c8a44162ec9097219b402435450bd8f3e1eea85ac5e50d7142c624884c4a13f1bbc277509788d2422e1e984c6a0ff08642c9506587aa131a82dc3d3099540be37a874b057d405607a8084a023129c33a500f844a0c8a806c2190b2d1e763ce87a509113f561b483a09f9f1a648664fcb8bfe40427e0c69d20193ee628f90b49f331a6482d4f9387a63f0218fc69f063d34ee01f8fce903303bc84f480d8cb641fa403c6a3202920162e6902e9007085c7e5480186a63ee23fdc5f71f251da60ba87688ff3012485e429380a60a4a3f9c21721611fc634d8d3a8fd31a7484547e78076425a3efc351201d1f5e34d90648f9f03f47ea452d8a3a14b22a3c51f0a8d072601d81c8839700ec0e541c78076071a1bdc03d06f50de601e837886fb00f41be40ad806e02b2054c037015102ae01b80aa815f00dc0574131809204c2097c049025d04ce0248132825b012409641238072048a061c0470185031e02380c6818b011c06240cb808e032a064c0470191077e02581de83c3012c0f041dd80960772093c039024d0dfe01e837e83c7012c0f1412580720492090c03902411f2e34f8f98872301341c84393809a0e4a1c7c04d071d0e5602683948d831a6c36045498a3e1522395c80d0e551e4640687908f8320343e7478b90321f5a374c7e90dd11dfe3f4877e8e931fa43a4473f8fd21cfa381c7e90e051d5e3f487568e171fa438547898fd21e2a3bec7fb0ef91d1e3fd87468e3f1fec38f47138ff61c4a3bcc7fb0f111d3e3bc874e8e5f1de439747958f961e52396c7cb0e591ede3f987b68f671fcc3f84783900620023bbc7770f051e8e3bb87de8f1b1ddc3d9477b8eee1e8a3bac7770f191d663e087748e971f043ac47438f821d2a3a0c7c10e811b9e40386e68dfb201c3bd46fb900a1d0a317c7f90c5d16a63f385a880cf1bf403346f58df6019a379c6f500cd1bae379806680371bac00d46e98dd2006a373c6e700351dc63b88779104640aa820c5ed0a3e4102833c69b20cd0c6e34f831a86471a7c191431d8d3e0c72190c69f06411aa634c86a88d5f1a6435744cb8d3a132a263c69d098d132634e84c8899b1a74266452f8a3a14ba298c51d0a6114ce28e8532883b015420e502580a640922a7c20b0a9d400e1049002a00b014c80240b781fa02da82bc52120ad3ff602a8ffca08708b482150238c16408a881c5fb20713fce3528ff29f2b01547ca442f80aa10ba7f7c2091fdd3fc61078ff09f93086c7e441e980a607a20f5c05303d507b602981ec83e3014c0f843a180aa0e821d2c05507490e7e02a839e873b01541ce43a380aa0e8a369c6a30da507be02981ee83af01040eb43378d4a0cda05dc03f017502e601f80b88387149c0e143738a4a0dca06dc04f01b515862918560826b014409a40bd807e02f229ec5210a7914fe290853e8abf148c2af455d8a4615722adc5230ab50e260218388865f1a9419743318d4a0cc2199c6a506650cd635283348a8314842a046b98d421ae282ac05320a93fa60218fe8a20302742e3411f80ce047c38886f4a1ff2dbc53582b114650dbe1d0852506de190a87ec643023a43da87dc5bf047208dc321847388e611d401a50f99d8e3d942768f66a1ef16fc2de80a32075107620e836d073d43d6318868ea1e70f4421e8418a1e336c41438f1aa1df3a040b48d54a1db38340b38e84a1d7199425c8692a1d311b423f50e782aa06ca872c47b0c851ac634c86b0a10b147c2fc865d21c913d627a880ba10a202a872c1db0a911afe34c86bea003050c80050e38c92174c355c6990d5543866978dd0a1bf198482c474d8fe61d3286ec16d1885436e0208fb08d5b1a6435650d99bd205b46a14e6f9cde37cc0b38ea6a1af09542e350079bd2350c0b68e6a9a7711a426446bf8d56401c35f479f8fe61e7a697c7691a7605b4731476982ce05cc69746b18d621da25eccc1717b205cc63250d58d3e)) (q (ReplayFast.packedGroup 6 0x4bae23484c89fd313547f452e98a8a18444ff52e78a46149424883a0905b0a1c15d482b905620b40424cf199e233a42768c70a5cb0ff41e28388a5c7066c36952e180e201cc0d94a058a42148c500c9f9140a159450052df89ce13941e5924108c54b761e280ff0802119296dcfa50639253e290852300de01b42c9494993da15944f749478a42148c4a389490aca253a88cd11905714b660ab8085042e4b6291fc0ff247d4b661098276a5af024c81d52d58a42148c040807f0b254b4e03d81b2a5a30f5426551a7902220243d98fbb234e184a967c3cd259b041423152cb8bde19348154059809201646c146f98df212ba907c5ab0b660aa2905c7890f5d3f762f1853a80b705449074059809a36d424e804b1b3a01346da80592416053c0a88fdd1b4636e42aa86731b75016600480592416016c6bd87ab25931c44091520ba596012c6ce804d1b6a301c60292c880b7016402d814d02a236546dc920b09654b2e0268db507820ef4040847f08da11c409a52c9826a00c408a8559074123ce33988f29fbb020403f8fdca58f08340f652c58aaa1564347520b809a36d427584ed1b6e0efc905849d006204d403c8fdaa58703f47e352c1841608642af51f388d247ca95fc2db046e0cba95ec5612272156a95dc541042a14ea537c447088629ba93dc64724f54ae607e810508214ade33f8642a303040c8c052b58202439a959c65920554ac60cd8334a55f148c33592a8a55b102c23f52ab868e1ae2954c46d0c85455e32b846922ad4a9e8a586bca54b11a4951480d8a3e2032951c6a920124192950c651094e1aa4892d1250ce94a7e01781e8a14b080485247fd8be2147c2b587fc8f171e2c404529d90221ecc30950bf8dee42fa94dc5730ce93f8e2918fe2a5331ffc297529781d20ae405486ff0ea54a5681585a306354a4e3c187ee8fab19ac2ad47958f2a1f52948c5830d294a3e832928da0a2204c357528b8bde173c2238612a4bb158c1578614a4a3086c189515f8c8249748af83349f5317a47d451658b9a4594928528987020dca928d251250e0cfc52852878b9a1aba928c5cd24a24a1619c86aea4a3173435786a90682186c50785cd0bde08b47f9834f2056207c3d992510ac618541578a63250707542f18274a4a349440ea8a62a4a3494453152818f821fb293fc5730a5e1ffc33b527d88da131293dc5730a591ffe3e087fea4f309f413c81cd045e00d293bc33f0d5d49d63198694a4e717343545033a0661af28c8c5e3232149c68198612a26f162c89b8560a4df1a04321526d85160772935c0e10355045e09a8115822e0454321526987ae182c91752678eea1c32932d24f0dd5498e0858122a4c316ac2dc8410a327164c8c98598a4bf103c1fd85c6a4bb0b6c11b8334a4b7048418392598ece1c5a92bc7410f01495614f922ea4a715140ef52518bc614f2927c71b025914d601b80eb0dd50ffe29a83ff0711493607380370092042c3798711249705cc0905249821a059c09047258eea1c923a5c36506f10aee37a874b05754296025803b036e42940ef86fb0e721bac2ba81c8a48f165c922c07f0989490e0828464a48301e4262523f880a119291ec0ff08c546ee03f91baa47704b400a81dca473054c0d95237842e0b3291ac3c3074548ce0aa922d246301f40d9522f8bd246823bbc7770e3148b60aa84c4a14b00ec2b68565214948ae041807b08c548a63468596a44f0404166807f0365489607d90e6a3f317348fc5223875e1bda910c0830599101e1fa84070b8d487e0ff803b009204f483c521d898a198c321447988f2190a90dc11901260ca40b252198e261c2290bc1190c8548560858120a42711dc3214209841207a2908c121001e02a2907c49702694836086816d0241482e211849d0739482604980b8a40f1d0438b41e185f206dc0f052058112031405592038dfe1c1a900c121239204ba063c089018d47fe08a8134a3fb12441ce46278d3e47f43db876d103e189a8fec6230c5647ee8158fa79f4e0c6a8fcd0370d51471e82f91c6a3ef084c0eb507d808641f260dc039007a306a8fac0d906c147ce32884a7091147c6165847ea3df038c0708eb2a3db023406251eb81de03946c851e9876e33928f3ccdd1926151467751e5a31203228f1c08101060c4a8f0c07b00f20c4a8efc08106253f561de8fd4a3bb1e0c40e51db836e071a8ecc26103ad0dbe02a836ea3af0a6407b82c4a3ab00b47e351d3963a10f459551d18682473e2ed86aea39b407c3575015a02a0aa28e5c0fb01794726388871ca38f180c2e351c5868e0b5435c85b30669470e1009078a3830d6c11990590c6a0cda8dfc6450d5946f63818714a37701e416651b984660cda8dbc3d307dd46ce83c91b2a36b17f4545480786b6201a8d9c7af096146c62f383490d7146be31285a1098d46b62f386b88737180c335839b0ab546ae1e78598a353193c3fb51a78b3e0c828d2c22904f1468e11482a8a34308a42e3519f8ba6176c51f519d84060c328cdc3290c854666354901f0d81465e0488034a32b176c35451938cc61582547c5fd151d0c7e0ae831e9f373e6c835519183aa14f23aed03f21090bf63ae82fca31f0b54198518d8f921b02199c2390665462e3b98713024141ee83d81aaa3131bdc38451878c8a44328c2c5c504f1460e169831ca303) (ReplayFast.packedGroup 6 0x13540148ee90bce0d2c35c87590c6216fc29085230a4a1a9c05c807d00f603f4994859304ea1dcc34a434389aa0afc31e863f0a42149408e8343241201f489a4343857e042477485e706961ae43ac86d90a42149411e86a712c24bb499483c5068532f62438c3c868726ec6259311068632f28c5cc4b263a4c4409087150e064cc45ef84ed17c1311e5a8856516a50afe26a82be929731544a58c228ee7084c293852303da4c5c11e8772857f3ba42f3834b0d721d6436c85bf231618fc29085250d4e4d0499483c707920f14037807d01060e9c81d82ed0b7e462c2da85230a4e07b415f92d7013209e499f82cc857f149c29181ed0b7a16fc15f933d04f10afe98b8c4b047a09840488ca32626311c60f9311057d311e01c8127188e4c840868c508ee709843b95343813240ea4a5ccbf02ea050411e810d12954d062f3834b0d721d6431e93270d1611fa4a4c94913d54c7662984ed18a14b5e98e92d6a67f066c156533d814603dc06982cca657013c03482ad05994c96573931586a62aa2623c14102421c549909079182b03845ff47738c7e0ba418086890d163054651877318230e9c9928c888ee7312c5d68773262a3114623804b01da4a623b9cc11181e03b40258772a62b04341a14ee98bce0d2c35c85bf0c7e4c5477482e8a62b0d2c31f82ed262a319c1a585e70d721d649959326a6771844635532b8d164ce298ad31504c2317c29085230a4a4ca41e483c5077a31bc6358c691f8a184462e854516c94c561a58c630bce1ae43ac86d90a42148c292823d179a4cac344868b181a31bc6368fc502f20eec62e933918ce4ca41e283bd18d64c54634854513da111c4ff53398c7a0dd423f53378286048299ac1392667042c096531f85ea0c1a869c5210a462d845af8ca98ad62d7264dc7b30f75322698f8cd50762339263acc7521a631fa625c149028230823b9c6f70ee530565d685230a4e32fc64d8ca91896305465c820501da084c0a0810d076a048438a9079009607b4644518b808200fc13d4343a3160d0a998c0e7265f022c0545231810248c2996c0f101c62ffa995c34b264d4ca626a83888eb30d2c3ac93278c7e0ba2992c50f247d32f665d84ed19791d663ac91df8a46148410d91df0b294c8e20280b898eb08040fd8c74a63f0ee41da8cd0a14706dc8515317a62e05d40b58c0aa62f30540b38c4a9297462c4a547738ee60d0a3acc5e7069616fc35c8ee90eb14c566318c6f179a30346358c5d18da00dc0bc80eb015e012c0fd814521814a6694c86f2a607039c0778bde93e34c0c4f852fd8dee1bcc38092118e22484294cc711024d3ba60a985130366040407d82788eb30d2c3ac882d8c7e0bb23acc5e706961ae431e81c50eb2143c4168bd7a5ba48fc1e5847e975b00e401e8c18905b0c04290852310591d660e2830106961484291875904c220b64168961140a270c4de89bf1382191c2e5864f253244824b0c96117ae05cc60a496182ea3ba2416cc6318de30345e6817914091d66109882d0696148c293823d263e07b429186a70eb231bc6358c6918ba317c2a2861116c91d666518523262e4c540258759183a308c6088545075628143088961175a06a497e4759809603bc01c81410eb228141dc8175193618448174759828200e40778cdf12960eac3ac86f4a64303bc0a080390e2a1c5c83c87590772252a98fc5e7069613ec35c531d804a01a405c531ba0f24b6638a8122905b179c1a586b925b220b298cc21706254bee67284ed19dd4b6602a85bf0a46149428783bf074248fc13d82790082084c08292d925f6021298acc89192a4c5460753138096011c5f951e38122036a416c5230a4a20b48f1839e905b179c1a585bf0a46149c41689479dae07b2416c4130bce0d2c35c882d263213ec4a34ee982ee2f1a4a3c2af06021484291894726264c5c7748c23197e05d44f889ed13d627bc32785ed2242172c94986149dd3085c31f85210a4e281498d8c1502ee3ba45e3531b877203bc01c814102e605d40b38bd71912312c07e81fb24121bdc1f187a1089d4c6698992e726314c4e10b863f0a42149c6318c6f181a28140bc8bcd1dd34764176482d8826179c1a586b9047a1a9c27d843525ce328c7749313263231b46378c0d18d6317c62e8bef028a00e40788611009620b298cd311262e13b465e931519dd3ba6774931707720edc6775313928e328c98c931318da30346358c5f18ba2fbc0a2803901e218444165313a6264c5a98ccc6f26263392651d319194607dc64a5319840a07ec642531381de0afc01c81410dee1dcc3d084531296281430881751935252e9898cbe928f012c4a38c94857f03bc6108c2318220afc0a489470c221d544a586f6a5cf0f0497342bf81de308c6088611057d4c5e65d8ce5183e4c560ba8a04a62705d41a15311984213b460f530f98ce059c626530d98d6059c6284c09983a121c604530b940a33d2984c27f05754c1e2b28b6ca19304bc86484ae96cf15945b353058ad615cc4fa4a05a5ea2812981c5210a4627b42b389ea97572eac5d4857317592eae2b3856b17554bd629192f50ad626fa980c13b025d4bfe0268049186d4bf6076902ea5f7053c97cc6310c7a148c29284a125ef108c1cf52f58a42148c4ff856713ed4bce36586e2a5e3169c26652ef842a09da976c63d08fd))) (q (q (ReplayFast.packedGroup 6 0x1a7c3dc87bf0fee404c2d28322a80b08aca0254418462079c0e1543f808200fc139543d8c561eda126c0a70bba0932a1dc5dd0f6d50e611682d5068a0cd28b1c34522c52f061ea84cc881b15cc5e043f987f210342e351b986b646e293fc5cb24fd50de0ba81771a3550d61e984cca8674d4c05c54318eb2024c13d542f84320b32a16c0fd017950ae2f98614a853160c331855ca847508c757542786b2501aa12ce6102e234e2a11cd4d02d239daa10c055073200d2a0fc20d03d5507607f93a8a81f3fbc15282ad0422503aa0dc219059d2ed62b58bb4a83301f4843541784f24dbc1515415820a0b3aa09d2bb0b2e14ea82bd05703d55046156940f81ee0b3a7c9c23306b20cda2d4c3d30b521edc80987bb1f2544ce81c84692266206aa06c0930175502e3f087eaa2b708ac8ad525d8c0a0a9492e855ca813158c30a540784663fcaa02c1cd0385500e1e1839ca8031a6c2fe822506aa1edc3b687bb064618b426653ff805608ac3ac514ba29640aa17ec65d03b60bf42b2908480130504004521d8a4648728e3c523238d45a62e691689f7b05047de535f87524d7a995c06d265544d60269134a4b7050c92d51378c6a44da3fec65b0ff943ee35290fa9f830f4c7e053f78cb24fda9edc3bb27b54a9e32692a6a69702349a5524d82764932935c14724d5491e1e79246a7eb0b4c9fa53f38c024fca959c5ef25654f5e1dd93d6a7fb050c093531f82864c7a9cdc0e527354c4e0749312a69b03949a65345876a4d129acc3bd26b14c8609f9320a4970504925520581be48123a5c3ad0e954fee09f9262a4a707ec9295229843648a2890c64f22414fa607e93e887ff0f341ff4425878610929d3c3db274d4d461e49350a717083c9c551db83ea476a93dc5cb24f54cc60b49330901b17dc40640c781be031a8ecc21123b147be07291eea3d703c48f5519f8b9a467a3fcc1390ff10a4e10582928fbf1a7c3ef47cf842e1f3a9a0c0912681026e07b809a80b3011c02c51e381e6478a8a2c3bd228910761df841ca00706e48014ffd877a3ff27f7c0411fdd4fe630580d905594fde1a98771102d4fd6110835306354fce33392bca2d345a495953c185b24f029f8c15d09954fbe1a586b8a7db132c9f5c461205547ee2cd859f23f51b1610b86c4a7d3084413082cea7cf08642cc525781fe02f20e4c3b50a5602e47e383e3047a0dfc92b81c8a7cb0efc21183a2a417482c257455f8cd6157a9f1c049027e1bda9f0c53b03ad07260fd852b036e07229efc0f701b6026c880429f846a0a7c88053dd8c1610e29edc20727b3052c37b53d7829619cc25953d5801a0de29e9c0fd27514f4608181b2a79f03fc2029208a79b44fc2c753cb8b5616ec13a53c98206439a4a5c21912954f1e050809f0b8d4f169aa8642a78702841f044258a9a10941cf53c185ae00d28fec36923f908260dc8208a77f10ac9dec0f908b9426e352909aa77718241af86d2a7730b5c16c905ea76f0f441f453b5a06a18629d9c6330d254ec61df839e9f5f47b40878faea483003c09642ab80fa4902151c2ab0b760a8a9d7c81b1f4a460a9d6d03b06d2190c16d8034a75720443e98532a753024c7e352a78c8a4a9a9d3c0b3242f08bc0514801844a20027dcc38d0ace3ee28c5c10b2315485609c92148237046c90b53a581124e927d1c5e11f454b4e03f92d2a74b037c05553a384b6171a9d0c3b520f14e7e01e83b120f14e761e08084a73702349a6536582d200dc077813b26c94e661df8427073946268c491eca64703fc99153978cfa045213ec3cf272109ce13985b304f94e560269348a3e300a4013801f005e47c29c9c72507253ebe7d7812ca7230554216538f85b20ba29c6c54303d94e2e2aa81eca713055c189538782da022a9c2c3c307414e0e20580b8a70303ec05c537f82424df67fc81aaa6f703ec7e3408b811602aa9bcc21b01094dde09e8207025a0c2c999c7670e45462e09c918b26654dd604480df01894dce1e0839ca6e31ccc0d8536f812203cc05c536d842a3f62911c04d24454dae00f802701094da600e802501094d9e1708642a4231bfc9085259a4b2049a93ec07900fa49f29b2c04920f54d8e1b58388a3fb0f2c21191fca6c3003c055535f809a0d94898535d8b2208a48dd535b843616529acc3691faa0e749abc6030ab949260a09248a6ab046c0b25353812a025c2e34009807206c439987350e221bdc0048120a6a314e41c4534f8516030a9a6c41501894d2e14380c2a69300e408f5347807205141db811ea68b0d942a28390a68303cc7e3442d807e03ec0424421884210b42e3451587961454232533f87520d941c783790dfa1e1a99ec35f03d10a46148829d0b8d4c86243812ea63f04340905313848a02b2128c1f9263d092e125859f04a1470e01d813f00920eec8e152ed87460e9403e802d01b5072e0fa81b703954b5e23684b908fd462e8e48120a26b1e2483c8005071d026e04d829101b53ef60d68ff902413ba61de84352289252e0828fbc929300f41d990788ee7023406147698ed234140b58d108eb309d413d80fd01710afe2f3834b0eb21ae431f82bf06871a2c17442bf89aa0afc0848ee90bce0d2c35c87590db218f42df863f0a42148c11e86a70686044c98b877304f20ba4344894b1292462c92183c508fd1dce15f83430226) (ReplayFast.packedGroup 6 0x8e419a465383b62daa317c69d212e11a4317444982fe2ddc82d8af1068e3ec40bf8b7709a22d6c82d8af1068e135458f82d50c8e1a9432981c522ee0c043e88b6b255e2d0484b84a7223d0fbe26886e284971ba4394815e82ff271c32286a720b62bc4352866f16e21b742e6817f049628d411685e90d520fbc4088b310fba3f8c5b5856b293a524c9348a6c87df2dc42e686450d5220443d98b71049628d40bf85cd29f252aca7e424b8682092a182c23322e1092e5b885cd0c8a1aac407878310221ecc3ee87d302fe0f8c82d8af10d4a194c125867509460b541828b6324f6133c5ad94ab25422d0499f92af16d617b42a34305a9fa0e1c1258b710b9a191495090e91681092e2b1910b240105fe5b885cd0c8a2c7c88688110f261d343d9817f16b6111c1828a350682029c1f683f10496169c1ba856324023e840e2853e860b0c1458f417f82fe2c7a125d4530c2505fe2758b710c8a4434408874d0f26173447e88f929ee2d3c1828a350682029c1f783ed06ea1124222817f0ac64804308853f038a092a0bfc645221a204c396880f0f06194c33a867702fe0c0c88286f8860b1914886880f0f0620443e9905b15e2194ca7c867706020b541a282e7222a0714a698b6282ff194c182867b029205140bf54f5896a43a2998c46920c9469e8b1819b2871416e18e89c720b62ddc19f864511fa23e4169865329ea28d45b885cd0d56204440788090f661e0c7dd90d526621f2c2d194f9234e185433b8675076e03c41828303223153f62678b5aa9eb0cfc2ed86ab10123eeca7a54f98ac64644900505b863a271ca7c8a350676088426a8b4f163e05743e5876f20a2416aa7dc15d25a153e6268866f0dc64fbaa7bc3d3169d53d6110833b0f964cc60ae8b4ea183430499854f39ff2049aa78c10b2691524e2909492a697038c9a5526b82d649aaa77c5212135468635091a0a75b146495a5229879e48a2932c04b24c9448602a93ac8fa3159c3e89120a9db159c5dc54eb8b561ae2a37c66728dd16963dc87bf0fee404c2d28320a9d305cc90254e78bbe51a2a72c075008201cc18982eea9c701e422e54e18b964a4e2b9929b252652aaa6ec7c509dd52ce84690d4a95717c42218612a93f110c591544786ea158c89450d585a64352900cb630ae62dc28ccc10b2401205e112831a8fff17c422194468fa31ffca69431d863a42423b5c7d10d510c7640b831d0ca60d4c40d8fa5208e13543b58975136626e484b949f136e138c4da476b86a60b4ca55876b144d0c7618e88170bce134433786bb0dc61ae282dc15d20b5205ea6e881729660cfc4ba94dd102e0cfc40d86ed06a6194c8cc9167137946663228fa9233226caa6fc22b03d153764e28b4d05a6194c1a9876aa9b70da41c452f19f4a411c97854d98e264852a6bc4430c3153562f78612a87717eca1d50c9827e4322299c3750a6546662ec9198a9670cf440b53ff839a4ffa9f6c1d505dd1dae0ae876b27d94a6e323929a96f3110c2238b78a9631a84a58549f8bf652cca3e949f103d51f6a3e94b2a7db0c8c2d185a727d9527e314949ea9a7191c2ea852ea7df179c9f7431d86720d4c40b831d2122206c7d291832997532c4e254d18c16468aa67c4a709dd53361dd86f6a99705745a64823a026208c3b7905108d240ac2d084cca993171415348178ca6191440b54c18ad6203218ec33906a6194c16994c1069625d4513815d0639530619c94c127e9531e51d815d12f50c763b5831ca98b1c6c09754c38c521332a21d443099950d60ae9434a983404c4119090a97f168c81554bd87362d92a5dc221297552ce2fd902a902f0b4c1a991fb0d56205ca5954bb8bde4fdaa5cc66b0c0a1572a5bc25304c6171aa5ac755057120062fe8800a96747ec8a548179012168c7dd8816a963182c8d047d58c0a1f52940c573250152bea108560972f17bc2fd8b96a95b014402781a4a9570cec9fa54a984424fda8a7c3d10c26453c20b40d180f6034488e525d84624972a53c77106455296151820f2239528e0a78134a2d317bc8b452f1a5e20c8aa50c3471fe616cc955549f8d3e0884a1dc3d1287552760ed864ea93719343f254998fe2118481c54978bde40e2a4ad3c702c950f619d82210ba250f2a49c5230b1e33d2a48c1671c45523e1588614a91b1184264548b8b8a0aa2a44c0bf0559521e2dd8278a89b17ec35e451f8a3e51325d4c573175152162e587b6a90719a4321548185c6190aa3fc04105d927ce07d92388a97076c2a549eb93e6459c4f5547d88c24192a3dd095099951e604480df015941c6351860920e1488603e9220a8ef0f5c20854758d960692a24d3c7289134a60bc8d28a8e7478491c547186b6445aa37c6010ab546862f382bf23413d8635a8f608f8f1ecc3e3546d8bbe1502a35c3170f6d51a602180410a81519e0348034a8cb147c2fb83d50f6d46a628f91a8a8c74d4c05d543da87a0c8292ec1e724b9518616a8336a8bf1784208545d85aa3e4aa2dc6630ab5516631a8694a8af014c02a85608e93171413b41dd83ba1d24390545587a60fb2327c5ed0ad6193c2a454538b420fb2a28c56b0c9e19da9dbc43f276d513e28f85f70f6d51362fb87e0a897024c0b2544982360592a23c5cb0ae6184a940d27b2502184a98cc5912631501616b9404a88b1804333855ca887)) (q (ReplayFast.packedGroup 6 0x32148934bb58cf618c465a8bb90d222ed2893c2bf0c6216d42df85210a46149ca88858f224e41fcaa9955aa3cf067408e50f5aa96506a645c1550a1a3fea642c5230a4e311610781ec985319ec9934bbf8bda18524a7cc4518520be462446538a46149c13f81f1129e0d843298c8a929f09fc5df894f28720b1a5dfc8ff11f62dd24a7c27f0a46194c291852704fe07c4645894f064e50e4291827f0a4e07c45de8c84929f16fc31f85270a4a0cd40b1816111fe23ec01a467b929e19ec5df91e7097e43d28f3d4ed19e92efe27d867a977b2ef45b8467b8cf656145df85210a4a0ef49944bbf8cf633844a78523177e56241e283c716d6561c8f384ed16b5562633d8fe92b092efeac2867b1fd2561415f867b19c2253c291807d01060f1416792392afe4cec5df5587ab06336aabfd57f18d1561633d847d129e1b8467a90f529db2ed4290852316da53b45df51e9a3d20eec1dc8ce2a3d347a467752e58a421494972558399ca1514648558182a63feaabfcc5d0a8a31baabec38309ad325e64b8cf4a757174c32493ab22cd55e61da83bb19a555de0ab868b062533862918527258d325e64b854519c133065ba8f928dbb00a4991467b8a4e148433d821303ae0afc17285231f8a01044a785bf0c7e1b743708cf51982325c8ef833516d61514670805516e91b7636e950597862dc236ec5270a4219ec10981d7057e253c31e8cf521a21b7263fc217282919ee5b88bc3138e253c63f95050c7e55dc65f9579057e1354abd833b04922bc433d8be2aaf70afc51a5579929e5414abb8cbf138e16fc31f85ad0dc2477c19a8513099e31bca18940d02ee2f8aabbc63d0d6a1b7486886e0aaeb33d466b852b190154164a7852119ea335c640852b16c52dd60b08163207505fe0bf8b748ca7194c53651df95e254145bb4cf18c7a43424a7c94f2a96086c96a907d23be18f48688cf08ca7194c55a557395e20d4455a4cf196b655bc8ef868d0c7a11fc8ef86890a421a3467883cd0a4a0ff41c4556f8a42148cab79122aae3040c91c556f80fa48e2ab6c0fd2ad74da47e350dda1ba55a60b981691815559e29085272a7d1dae4e393ad18de1dac35a8cbe8b2b1484291821b0b29559695683888b2b0f242ca5563979a317c1228c5aa8cf149c292807128cd55860eb82e504f1557e10781eaa1bb4374606555d80ea01c4162555b993231e41228bd4880310041c455598a46149424b83a0aaaf133c1c45555879e464a3b5c175184514b63b5852c973f17b42f88b9eaaa74d041535551990232941228be4aa9f083c82a554d8c6218f431f86370312060c87e554b8a42148caa4c07d00f6164a5dac52317692f0e290852316c615945b54bbd94da0ac451a4bb5976a15cc2b28bc2976b14842918bb51779551e3088ca4aa8b18c434886952a87140437055418a42149c12f953f8422075a99dcc6f2676317aa9ed2ad26dd2ee62908bb90a462efc318953ca183319c5ed8c4d01ce0504860524b801e492a9a1c113268554f63488b6d0ace33d280ac5b50b7e405482a553b8d2654e61e78592aa6f0f2c2314fa7879a3e9aa9ac0e7028205cc0d5553387a60f5458a47bd87961ef2a98c5cd209954be52f82b1144d443e1da910eaa5b178c2c1853caa571ad4760552989721a3aa93c7fb0fb620328b5c46922d5537621e94dd208e1bb4845861f221954966b78e9b02da3882900c5fb2401548e300866728ad4db6559835114d52486020936c923f248448f8034aa431ad4372539d80aa4e72855c2032155547e836906aa9130764a44428d8bf20a32a5fc5db06821aaa978c1731ab9208e234882325e20c8c40d94be978311a45e0551d877e0e82a8dc6210d55406e32d901aa90b1474a42551981ee0b32829c51d0ba6414c87146b190121aba1f8c6b106410fae1f8859d07d53e9e29185210b291afe35f95190c423e9aa8cd02b0c361afaa8bc33d27e954561a992b2a52b196494a5513867a176c110876f10260574355862106411d462b0855d06da500a146c35121aa076c3a8828caa2308540eb550f85b608dc19b550da0b20b1a80dc5f7203545b60498034a0eb45b4265500f8c5a18941aa8771201d1e2e02082ea8e4b3fbc2b0878b0ab90bce244907507220bcc392812c9f7317dc7dc4fcd845a0d147e6550b8ae6159c5b2400b83fa0ae43aa873d0dee002c0e355098096428a81ad0352955541e31684c8a11b423487150118ca24042a82c33f138d540e79b852b1df105fe0bf8ab4a5370d541ab8a96a2a741b48a9446188c2513250cc33b14314776326949b23ba4a6aa80c5fd2a01295611087ca949b29341a98a5495631964558546ba8d61eeaa80c3550d8553fe2f786c2a9fb159440652978aee4a5aa7cc5d3254553de0a0937e8f170f0c10a85988c9f1734327878b0d514fae9f587f0a4f70f5493d4bbb8ad615945dd549d87820e82a29c6650d2943362ec86250c364334845537982020b3a955c4151cb54a861e69378a4f717ec899523b88861734277880b0d51480632686bca2e311f4930511f8c3e1aa288ac02b005e0592882c0d90871428e0fa90a29f431c7c3a3923a8fa30224061472d84ca4f4a394c3c70086013c07b86c48dd30514086931a889303f416743ef89c62cc20bfcb4f08922d8c337817f16ee416c57885df07de4aaa33dc0bb281a) (ReplayFast.packedGroup 6 0x2f6c2888019195a050c0cc8bfb030633145dc8c288a23037c4014187830e03842884187803232b40a1818703550af6290852303e6081c66a83cd0b25061e00c8cad024b1ccc38893fc80330af464f8cc118ce03b465c8141024a061c00c93cf17b61c1c9084cc1830e040c66042bd830e041415e8cb918ce33060a981b30a36335a65cc125030e05cc9e78bda857b049431f85210a4e0af45ed91d919571cb417642bd824a0af407380df18ce200e0c08bfa857b049400c86ff057a02a4044851183322fea15ec187047a31fa092c019189a0af45ed816d021a1c4409242bd989a043400c8711057a319c987814102410af60c380ff0a2248e20c3c0190e7600e431e863f0a4e149466882bd19c232340258787030e327c0fb880318ce050465c8cc519560a1c5fd804f1982332c01f809123ce00d2665ccc1100633846468187193e07dc02582bd00722f6c38390c09983061c64f8ce1191a00e402580190e761e1c0fb880318ce050466882bd197233146558287032e2fea655ccd119560af48624cb983ee012c14290c519574c1c66b48039006054c28381b29007061c64f8ce1191a006439d87870dfe03ec07a8bdb17f61c1c04480a902da061462647078a42149c11e824523ee31ea0c3c18718ce04040a982c589fa06ca0c3c18717f60b145ed808900321cec6708c8d0f0e012c15e8cd10dfe00e40a08cc102e631ec9d281f50dee1cd438480c5087a06b2162c18717f6085c00c873b19c232343c3804b057a00e42da85bf0a42149c8ec80fd18f607d438382650e5a0b14626827f055a02344018c6702821bdc38480c29007054c0d991cb06b2134c1a647078a4e14848ec882c830f006439d8ce1191a1e1c388804f0e0e061c6338141100600fc048903b021202dc65c81750241200e01c8ce1191a006439d87870e0e31ec0fa82bd0096061c63381410dee1cd45ed81731fed1c1e027821700321bfc29085270082075c8ec82e5047a2f6c65c817924224cbc09c8c4d268630d20c3c21700321cec6708c8d0f0e0af463d81f50e0e475c66280390302061c6268c35021a04e417d92648e0f1c1c646478799a2148429380f101ca03ac64f8bfb17b64764665870798f608f48ed42bd874e200a00ccce10072323402582bd186a04e4aa28cab0de6006466880eb0f0e2f6a00cc01904fe323415e8c350272551401c804b19561bcc06e810b0e0e3e9c5ed80e9246e327a383c71d07960efc97b8cd28033323415e8c350272551401c804b19561bcc3838bdb0f0e006466847878c7e148429380f101ca327c5fd91d9016e0bb200cc70717b60af46558c35191a1d143c38fa707960efc1e68cd3199e335424392530a8a00641c94fa7857a30d438e810b0c6218fc31b85231f4e334c97c836f25ef4c846674fa789fe48fa655c5230a4a0e9c4018cab1f4e33541d792f7199d3e9e10d868d1f4d32ae1d386310c7e18dc2918cd3075a4be465548038a42148c4018cd08e0f1c1c9ad8fc917f54d6e9ad81a319894d6e64682bd186a1c7417d93349f93037c3e84803876e3224669868d26b50af615e81a119890af664682bd04fe2ee41428bfb193e03dc91b42bd991a1d4c4018c9f03ee3f2466880f119ae0af4983c5210a461844a828cd49f93335c6468803193e07dc02580390a463f2466a930728361bcc07680e32ab1506e0a08c670a3655c2401c34f191a012c01c86310b6a16fc29182172ace194c369880328363354abb81fb19a6051437980dd059a067c156556799ae085c1a78c8d00961d1401c85231006506c66a957703f6334c0a286f301ba556c6688c7f059a559c8b18ccf0a8a078c1a98ae8aacf16fc2918525077e4fe41cf555b81de0394aaccc67030e2feaaa2c1fb2a8a3352283c50719ad554e02581fb0de55516290852319ae5416344858e98532fec61487d124320482a76c301224e2ed2a0dc5210a460e9c983907f19a94c1e1d39579075e4b0eaac8ccea24f18fcaa082e8823f042c08f50f584ca0b1a820c26b2681332e04892c2816f024405b4cc1aa82559c65c823d02ee02a2655c36f199d3276156895f055130a66148c3502163062614c195189a043460c4bc386a629425dcc5230a4e09fc14581f119192dae07080ed17e91e2e2b393068ed716d42df867b809e014c1564653956a194c1a7867b0b7e18fc3c5876b06a22bc447f8b75066d1dae536876b0ca60d3c2da85bf0a462ee47e28b6b05492efe27d86e0977319ec5dac63f05d51dae33d86310c7e148429382bf17721dac35a8653069e16fc31f832f15e11dae3298ab506a20afc1a7867b0b6a16fc31f852114da503c35a82e68ca72ad4329876b16d730a42908b6316ee174c157833921c620443d98b710a462dac5e18bbe92bf148c293820b03d9253e5da80530b6a16fc1ac895f1769194e329876b0b6a16fc4a782a7190a32740bf494f8ca654140d1894e993b19ecaa24bb58c7e33024a7c5b50b7e0a946428cca8ca7194c536476b98520afc1a3876b06c22ef41638c9c8ed705fc5da8c29068e0afc19c867b0c6214842918b6b16c628d44e38af116e219742b2822105a60c6c3b687dd2082076417c894f21ea1a443b58694929f19ec2da85bf054a0a9c9a08197033a06345e4894f02d230aa5dcc17f0d2254441754bb598520d1c33d8cab06c255ec35a867b176a)))) (q (q (q (ReplayFast.packedGroup 6 0x149404c9343006a30ac084926505f6065c63242bb98d61dac5e680eb181a31bc1dc82bd18b6080401d804f008618c42df85210b5a148c2938c5f2676558c13b8a3f10e629043c58833268630ac09c82bb04fe11f434a830f214607ac62e4833979a43744bd482f8c7a18fc655811c857b31bc15e8c6125ca18c423e8c6d0d2a19cc893933b16d90af663792e518d61484293821303ae0b94606847d18da051415e876b88164dba15ec03918c608f41dc85bf0b5a2f3413c80eb02f24844aa982bd18b9100605f840118e111462908527047a5444ab14401831e3012149c3bd2aad02fe00c8451052602fc20046378b964a0205fc019017e010c318863d0c7e18dc0c5818510562e343b5806b21f920ae318863d0c7e18dc03480fb21f91dae2df863f0a46104c7fe818503220cdc23e863d0c62062c25080bf008618dc5c690fd00de01b442888330ed6210c415882f071a0d4466349d5881648c41c4456982724662200c52308263ff4634841518990a4e22880190526100463485210a4a0ef41c485231faa1274615840b07c62f349d2870129b23032200c01925ca02fc00c80430c6218f431f86370a4610042b480551faa4b9c24e8b9b14ed15a605f85b50b7a148421c89d50b7a16d405f84390032100400c83c90ac63fa46144401971a02fc53d8c1d0072337c2de85b50872100407280470a4214945c88389078e33740a283b90a42148c4eb89d50aca15a491884eb219d2e465ee803908020ee42de85b5017e10e407280470a42148c1f193a508fa275c4ea870119ba15a40a286f694f7010c318863d0c7e18dc29085230a4a01541de8fd507124b9c24e92ad14ef061487e44018c7a1484291852519b60ef47ea838925ce12741f18c39183e4ab490a8bdf0e2a1c0c9d2429388a200645c88c4d08024b9467283af0b7a0e2c2da80bf087216fc2918293199229dc4af958719220ab41458a7894ef332467280bf0b6a16fc290852319420aa41448a7714f2159453d4293983e16f42da80bf0872148c2938c890526561c4eb4c8999ca011c05f8ca1265a081464281891871321609c94f08803148429283c907120f8c2008701274a3222200c5210a4a0f241c483e3240a32142008c8c99134b946444c8d8e2614841e4852322462f549fe8bc69913148429283c9071232162058bde98f71484291907e98cf0eb49ec4c4da5ca31aa614c52d13b52e4622885bd071616d405f843b087226d2228c01908a22e446218c29080231ac07280470a42149423e840b18da2e6c60683891fea0514637803902de01f463180bd047a09ac1328c5f1d424cec8174c29a1ba2f325c8c451172230a261accf52a8e33a2614c019017e16f42df80a3008618c431e863f0c6e13f40c5811d21fa519c60cc06b03652e76021863d0c7e148c02a8fd521ee127408e4b9180322e3620585210a4a0e2404080fb058910062908525078a10025c5c517279114b6324852c922b14842928093081645f49c1425180a2044c128445180324b940c2801908fa02fc00c85b50b7a148c228843909c63f52228cc6b18da245400c86310c7a14842918ffd18d21054228825102261284615848717162e345cd8c6f2afe159c5c88ce10d292e6e31e85210a4a0f24ab244518a4600647fe8c6918da30342908525179a05e46318c1907120f8c5e68c6b076e30340a280e50072114460680390a42148c83f8593041e085462e8c5b2ac65422228c08918d610541db80e5008e31bc228933b2a82316c10085350e0a4d32228c5210a462e6c5ce856908a130661c18c7117f713ec5dcc6b509ad24566358c6d017e16d42de805100aa2ee46158439122a31a25edd20301512ee6318863d00a20154250487985f621e25d5c04f232d200e1e584c48033006460c452d8ba614b23c3c5210a462eaa38bc31905f62642283c6b50dc1067626a91ca830f148c292951c803306740c38507261e200c5ed8c67279e1c5c64f80ed003232b40a18195186a042c3c381228a0f141c38b8c9f032233144018bdb01f616d42df85230a4e06cc03f814d03da30d464682a52185200e0ce818702da05cc6268c67030600640ce81870e2e05b4626817318ce200c6468c9f195a16d42df8cc5054a0a144c7c2f51489200e2da85bf0a46149c0c18181055207c238bc01929da32b20cec019195a080c0ff8c9f224e31ea0c3c18719a200646568143033a30d408581210e2a1e1c39f87168f0f042c0248cd1003232b40a180390a46149438787150e3641e41d38c890756333c1d0848102620be46428c8c833b006431f819d05d509462938525007e45b20cec18719a2556c01c819d003232b40a1878717f6011c37986ff04a21c5402885b50b7e148429385250082449c64f81210212003c0868035189a024c5ed80a9047a54447f78cd5191a0a9c3088287131d1e1e1288715003232b498f8193189909460c38cd10e7e094438bc0f101ca1e1c64f8bfb191a1c1e10582bd852a4152128c039030e33440ce8019195a050c83c804b191a006431f85231f8a0baa0cec3a7076e0eac9618cd2830f006465681430c7e148c0c38c4d021a0bac09091270e1e327c382819d17f63f149a58c8c833b061c626810d003232b40a181210e2e1d9c31f82eb057a148c92d8fc5191a094417c8cc5033a30d2288c40524ad061e0c38c67279e) (ReplayFast.packedGroup 6 0x1484292808700721bcc37f8711029a0e2403e8729263a049c9048bde824f05cc093414d80324b9405f84ed07c6102c5ef8173249602aa043c0bf000a0064972931080cf1bcc37f808a800b002400c92e523d20a4c0228189017e052400283e300ce021c15e86f70df21cd40a68bc718120654ab481ac829b01140a482bd21421be4394814d25ea05cc5ee8487032a2f220a6c66f179655a4502408780324b948f4800905261494290800507c6019c0a6838900fa01140c480bf02920c042da85bd122a4dbc05c8439010e114c01c87290dee313c5f687092699114e0a48521183a302c5f4841527361c2438687ad0dee1dec25784b30076246c22984850ce249fa0a6c045017e052400c92e50ed6307c01c86f880cf006497280bf05764dbc981400580324b9405f839500324b948f4800903120a4c0028045017e05240a68455057a019c37986ff011630749728c1f181610540cc8be880cf011405f8149057a019c3bd878d0f46160222ac01925ca102c60f8c1d082a4dbc5f4414d80324b948f4800903120a4c0028045017e052401c80670dee1dec3c687a30e6a15ec2c0840b0df242843b5866f08aa15ac0a64581817e052400c92e50a462f7c5ee8455082a18445e28be517a613ec07b8217059e1c1c16684af0f0e08f415f8bd104fe0e34852858127562eba2bdc0bf036305cc0d8408b82d2022a15ec039006e2f1a022cce10801001605f814900324b940218521057a15ec3b5844f0f421dec38987ad096601140028c1d007249240338c4f008e4bfc9a18bfc800b1de491180050722159c4a184cf12111dae05f814900324b9466d804d090e30e40ca8c51183e1ca60b388428af7006497280bf072b037415d930301224e0a15ec149095e1ea43c282bd01de03b415d8cdb19420e543839582857b12bc3d78729226a336a149c01925ca02fc29085230a4a3ff41de8fd508260e2424083e30816133c15e930305250af600c85210a4a0ef41c4840b25ca02fc276931110522f7a149c149095e1ca43c68bdf183e00dc0b9884900cd062605f814900324b9429085230a4a339497d80ef03123ff41de8fd508260e2424083e30e51062605f814900324b9497d818917c620ac67280ef23d2337c0268037217d062666f804d017e00649728ce501de4bec0a491e9184600e40c4400980324b948f480bf0a42149415e8293001215ec6778ce517c64bec077840b18460e2401c83bd19be01340c4c6f90de606243888251249231522bdc0190526002405f82bd25ca47a429085250af632cc6588bd5182613b4077840b00720e241de8caf009a1be437984870e2230cc9248251189115ee00c92e50af60a4c00486310d2a02fc15e91e90ed6006497280bf1066338c6108be101de245441386f3263a1c44924483380324b9405f81a70ce620cc276931117be102c48a936f261a4c7415d8843821a4d22419c01925ca02fc4138b5701de0aec267936f17bd15ee31886950a42148c01c8c210ce615ea3b5c019052600243188695008e23cc5f0876b1801209e05f80190de6019c388878d27ae30845f09249122a314a149c5bf0a4216b4291852703e60a4c1028207040207ec64c8c79190e075caa08946852707cc2918527196a07e40f68c948013209c05f80e700324b948f4829310560024611482b817e05cc6114293817e0a4c4158173182520ae00c92e50526209c05f80e7006e18c434a82bd23d220cc657804d217d0a4e41380bf0c621a5415e801925ca47a44158c21017e039c01b80190a4214943398b57052642840268c1c9057209c05f80e7006e18c434a82bd00324b948f48173106620ac3398857217d20ae4158cdc9067148429283bd0712133c4f84827817e0af400c92e523d2148c97d9311104e32cc103882b19ba3f5424e924d187520ae10380bf02e6039c01b804d2531209e05f801925ca4bec988817301ce00dc15e91e909da32c410388271052336c02686f30e2248540ca8c38905302fc00c85231faa12749268c38904f02fc0b9801925ca039c0528523263a209c66d8ffd086a2e72413c10d272915ee4b2878b12b115c610d907c808b0114290857b0ace15c441380668af70114290852312aa20a42bd80668e530edc227909d095d165629085230b2514b607680e717a51006026804b191d0af60a4814719650aee0778c14831333bc65e8cde829b14842918b85170e15cc5c140bf8576063c00c80bf08020aec15e814d0a26148429289d5017e0aec5f48bc502da06145f6414d8a264b9423e8be9008618f42908525246229ec1c48bfd255a06245fc852d029a054c5f58bf705ee462a296cbff1806148c0d9807b00d2040480a8bf525d22fca228c10f21910af600c80bf08020aec15e847d079231ec5fa845117ee14842928563008616d42df8b9b265206245fc82a92a9e2fcc14282f5149e14b452441898a2606240c1954d1056306215ec18f0577100405f801917de0aec1e48c7b08a24b9415e44518d12165215ec019017e2fbc29082bb0792148c2c98c6118d630340a1820f042a317462d82bd08fa31b215ec04b18be03c4606803909460edc5cd845121450aee9728c6f18d60ee4606876b179a03ac15d82bd02860514630872918d90af615e8c5b0e0e31740258c6f040200ec02186f30e2220cc9068c4290671c1c62e804f0a4e)) (q (ReplayFast.packedGroup 6 0xd9c236804107c224a449a82f3220e3e8c48343e1853223dc1b384670086191402081110a7e15042b185c90d524a8c81a893886cf0e54039804300ee0f8423f42f3925224d448c894508d253e2088c4e50222247449584a72476255a088c6990a3a459c407880910261e943c1906d0dde113c4898917094e1944234901123e61fa424584f10cf21fdc2bc856706ce04ec08882f2889f174c46892a511a90f8627284c48533539c1ca8299126a24f448b893709ca249c253865129c224e214cd4e7072a1824351807300e2007c00e8023008601dc272835f098a0e7423f84d508ce1904319863d03660f849dd91a10d6a1acc89f91170b8e059410e844f08a620fc45b886702ba0cec14c44538d3a0f5483285f10f7641b4a4287c3128a256c4958b79299d113e00f801d0042008c4a68b6d123e24b44ab8963094e3ee21cac04325ae19849dd84e709be1b54020804311a2235446588db11d223dc23485cd26624a8c3dd86490f662384a5585630a7d0e4e2e485d30b9a51a44ab42bd88d24a3a15dc4690b9a4a3a14cc03f21c10a4e320847e84a31324265846907a6240a105c5e904ed07761a390da839334446ef81691ba106b60a38e08832f174c2ed886e8313022406f8bdb0fa1061e029804f0b8a16e415640c1877a536a05fc287057102de30883b92189021e80291a303d1017685c81aa80af095c8ae401b80ba015c043801b1856037496a81b280bb006c02e80dd000a14842938c3d016e30e407280f117d630c4048870723b230bc0e48c2c816f015c043801b1856017420291cb057e135a02bc087003630ac2898c3e8037006c06e800506ea18f423f81550a1a06ca00dc05d010e18f431f80bf003631ac0728bef023a02da00dc087017e310c087801b0dba017200dc087188601742908527016e2fbc071808d18be47640c48c5b12be0a4c002808718d20d94637805700be00f462e957f036e006c37387750e8a4d1406081de817f021c05f8c6b279e017205fc05d010e148429380e501e22fbc62f80b723b220ba05bc03f0a4e14945d5405d80ba018699c800480bb02dc075805d19d203ac0438c6b01d24eb4650405d81ba017487383cb00ba02dc06f808701ba2fbc215846280bb02dc02e84ff01d6021c635851919d1017605b80eb010e18c431e805d094213640d6818680bb02dc04380bf032e018402e8505185501862828c6c80bb13ac07480df010e017403080050a0a2fbc62f8c6903121c1c1b284872afe482c1c94197816e03ac043818789fa31aa05fc0b701be03ac2918525030e0e9421a8bfe816f021c5e680b7031e2f1205bc087179a037407280e317be2f4c28281b30c7e054c1284087810e039c0cb8bc900c24c0c0708bc5017e1c1c5e8818917c607745ee8545016e00141b2804f01ba18fc5e3820b090e2f841e586c504a3449c175420ba7261fe205bc0050a42148c02080b712a5065e04380e701c2067c5e240b78a562f3a043c0bf01de021c15d87071922065c105819f016d082e293852123b231f48ed823d27a502de0778087187202fc15d8707192202dc65d85bf0c7e314419a816b03461c5c664419781de021c05f82bb0e0e3244027803f012240ec08480b700ba03742df863f0e721cfc38a82511872082c6648299032e036c273833523e9094612893170242307a105c05d05f6493a043c0bf12be0384043820b05262ff400280bf0312300c293852123b22fc42958bf30a8a0af4293852123b218fc3e782ec857b300460186310a42148c34a8bf70ce62ec2105c0e1010e0a4c5fe8005017e062460185270a4247645f8852b007e037429183cb04162fac4af8bf30a8a25543628bf705f22b4a105c3cb000a0384043829317fa0d9405f81891806149c29091d917e214ac01f806101ba01440a8808504162fcc15e878106f90af63a081ca8527108c0d641dd884e06b20d8c65905a6208a0d6c5230a4a4ec20c4c3cd18f505361b2838e824f077409640bf81da03bc5b5852d1942021e0489322803307cc10282070402049c64c4005803211f4002406381ce011692491bd011500261d59078800b006400283c90a42148c8918019000a0f2431f8595042a0baa002c009000a011467781fb19c2324a022c0050012021c002804503f6002400c92e5017e053464884ed00c505366708008824f16fc29085ad0a4e558463b406380c6017c0f985210a4e33846078bd118ea075c11e817302990116002806300be07cc004801925ca02fc290852725f6308c02281d705ca08f465f8175024e2f8c0a6d21126e1049e0048005010f0114290852723b23384651404599c231d2002c005184202fc6258009024e011400c92e519c603bc8f4872918a6021c48a8be0810f001405f801925ca312c6108ce301de049c01c8cef19ba488c39a80870361049e04380bf00324b940028ce301de47a429085230a4a3ff41de84130712133c1f1840b189630842278be1057a05cc3d088490ded021e002801925ca47a405f8523010e2f840938fd5093a30ec9269310824f0024043800517c2006497291e9008a02fc00c92e519c603bc6259311249a1ca461d81952639021e05f801925ca001467180ef001247a429085250816312c988838900fa0ef4022872924124c72002c01925ca02fc1ca80bf000a13b4004801925ca47a414980450292) (ReplayFast.packedGroup 6 0x92477c448589e2121436a94e489e312140008021004601dc278852d29ce01d403b85928a5b23a4242834b0a5a0d1c19c828d800221fc43082b10519159e0b981671a5514b6000802100ea07a4a2244f18c02199c95e84e706cf13941ce428d800221fc47288b1112e089414642f385e60d9a242c01f11f511560ed901a889f0b7c321421d8d3a16a20eecdfd1a9e05cc758401f872612141c9801f11d200040388075059a17f435d803f0082087443082b103ba22c444b83612952420c77b421d8726007c000807100ea0b342fe803f0082179ca1f904304ee0ce4458821d27ee225a1f2c16d1d010a06020804328d214fc2e49408803f23dc140801f10123e5c47484f10fc90a0600f88091f2e23a4a4b9061113a007c4048f9711d2010c96b949b1155007e00f88e90b9a17bc02091670d5e0ce4140881f0f660f947d1884d21b649dc45c43e5800201040218885121614fc8ba8563291e2192140c8e924e6186c3f2401f803e23a42e686a70d7601c401f8041008601dc1f18465089e111c2b386db1e0235bc1408811230e1154357895b049245d443a428180e201dc00f88e907c6119401f844f088e1a9c35d85670db635bc0218f7f07ca01047808ce70bde14b42e6869b00021ecc3db86130c32158c295853f12b6223414092ca8acf113c47485ef0a5a525c000804325ae159a296c4470b9a00040208043103e206c3d986ed0c26186422a86af0ac60abc19c853f287e2234158886e889f007c47485cd0086113c5ab92d7108e14b440d86ed22ce1abc4a2834122ea21b2296c01f0af624a2227c01f0002222c474864524e620247cb90611141007e00f84cf118d007e2bc88e90b9a17bc22782b924e6192449b801f108a21ac1a086ae889f113c021910d0d5e191419c892f0a5a51fa2bdd49711d115e64048f9711d217bc22785792072249a2bcc8091f2e23a42f780010572159e4439061113914b632090d089e30004021864d0cae224c96b8886890b0d5c44b4453867a1afa1c9c00110fd09463f28243a03e49ca088c041008617842a0401f8082010c8b94001803e00041c982428003000402192d702220104452889d1f460942121c01f11d2090c22988e084870444021800125ae01c403a823d059e23dc24295150486408c45844858ba2044440d8fa50dda545c458928521b5114e08885ef0002010c96b80411f4615042f1886910ca0ae443543e18092321200fc453003e0004088804325ae133c2689167127e24c448883d3226617bc4b4401f88a6007c088804300024b5c44e9167115a1354128c89b113e0f4c89985ef114d007e46d8073003e010c00092d7026a0f8440d8821208e1bbc8b384850002135402192d711aa094441e909710810946021800125ae09440ad803f02ba14b423f84a309e205a40b387690d6a3472296c4670c82422c7c988b4890b24fc021800125ae24c4823807308d24cc42648859124a056c0ae88c106b2408c06c8ffb03490f86088865907c11156324910c88a70444229865910123e5c1f044538002010c96b88091f2e044444e9497114d0f863f288e88727539c47042439196440c46840018002113c46a83e10726090c468910711ed113e02194f487c3134400043938486000408884d1127a25bc8278923072613644974393857217bc5b642b987a644ca121c0010486133c48742438002044415c84cf1216539c4888393120a45ac12142b98002133c08884d1120a24448b585d30487240c82684d9120100061218001118d090e46a824311e2044415c83e1094647744a643e18222010c1e9847f08da24a489985ef12990e567cf8fab24010bce2b388e48573044412188f111d217542f78573088e49c4a4d42998c4a1f92121c2990002044435d869b00e200fc020804300ee0ae45ab895b121e539c2a086db0b92178c5b68465048621d215cc1110082010c15c894529ce15044a885e3129a1914179886c8573044414c80010d7601c4020804300ee2384a7385410db617242f1846505722444432890d0c8a0bce8ca88091f2e526a15cc69b007e010402182b905e625a4121c5ef088e35bc7808f7f19ce184c1f2824328150bce32680430c8a461c40788090f0641b433a9011094611fc233846d2116249a15cc87710e2461c2f7844725390a6602080430ac614fc470400182221aec26a86df09aa23dc088800100823e8c14c88d502220ae42e9904d11950ae6088891d209a17344ab42998532158c0208fa3057245ac179892b12ae0e6c1b3c56b12a50bce2b185730ace52f449642b9927215cc49b42998ac613540208fa312b625bc32482990f16259c1cd892f22ae24f214cc4d512de01047d1895b1246174c826893c800301d403b80411f461664088803f1ae23894000895b16da172c2f784d512de24f442a816d20dd0006020807500ee3e8c2cc8e25007e35c426a8111000225a44ab86450ba61aa449c8853101205b4a8f400180823c0c01f8d7109aa0004712803f1ae221640b681731d3e06147764001822217bc32683e304fe191493991f9101e091407481fd05721e0c3aa87530cee1cf437f80010159044647d84e709be0e54020829911ee0d9c2368111125e248c49e933120a2204c8b3895b1f46135a088c29911ee19141b3846d00820bcc48c8913122e441c4808fa302210bce14c88f70c8a))) (q (q (ReplayFast.packedGroup 6 0x460fb8fa10e12030c0078011024d123617d848c8faf084417347c7877e109c9de432385a605741914489904253fc3e3438b87161a3c25184888f8f1f5c5574797879a11923cac5531f891e3e27787c70c251d3e158942a8e5f0b2c1b9425b806e00ec01e80391a12102c6f6424f8b9a4734a4b417d82fa238c47788e70e5e23d4350824f119e236412d86b50cca00f4002846d089e43aa12dc25b1f7e1ae446f85e50f1e231212dc6d511f2420440f879304b61d3a397c24f119e236401d803d11a6239c2e693ab11be1cbc462910b0ac6223435788110f6652ac27188c88e5f173401b8875088e1e4c40892730c3e3f02127c8d9049e237c39788c511ce1e3e438879504b51cbe01d803d09aa4eac47a424f91b2093c47a88e70e5e1d3e26a88c48e5f096c3c7906d212e234a12dc037007a21ba127c8d3049e096c46288752016425a12dc6a30cb600f400285e1111a442c7d183870ac6239c2f685cd0d5e0af440888c90fba1ecc1eb86070a8e184c2e3838b087610e4208809101e6096c7e3424f88d2196c47c85f52266454c2ce8809111a1aba0bec88b11a600dc01d8039106a21dc46f888d099e23142ec88750f2e1cbc3a7817d02b6057445782d528723e4c42f887d043e093a43ac5d910e9223641a8339067e0d04457885f03aa3ea411685e3286250e2445c4d111e9221e01b803b007a3bfc9f48d6a90e3172c43848858cc24eea43fc80d207e440a43dd4c927b921de01d803d275521d601b803d236d21ce1438d7290e300ec01e85650a6121be22383ea90db18b4190486b8bc608b41a2943903aa3ea4a1843f9806606ec1fc838890d304f417b87a326663f7a0afc10f02bd219e17c918a8f7b07bc0f8808300660e7a3cec65b071a17dc1ea84690f3a105a000c0010f792196000894e90c300045ba485d80024e7242cc001295d215e000942090ab00049dc485380024f02426c00122412126000894a908f000493c484580024582421c00122bd210600091c688e70004239483f800243ea41ec00121f920de00090f686e300041b848338002432a3f9c0010fe520c6000905e905f000482242cb80020b2a415c001207520a60008fe0904f00047f2482380023f6201ac0010069021600080848f0317f43c04817827a1dba3fdca1d146e0cfc4bc47e9949a0d5c1aa8a9c8fb71a8ca4147d183de45fc10786968f5f44242644515855614520f5c6090c0207aa3d6c0010796423a3d1c13d025900260268008817f038c05f47a1809a319a3c4c69920a51e1e01d95088f03195c9f5428d887e0a32182c6a506091d462dc87508dcf17f4807464f8c8a193a086c10d0dcd05361d4814c80b70f7c02d401f8782007a386c46d0e191dee34f943c8ef308a4a0b47758d3650ea3b7c03d26bd1dae029932a8eab173c9db475380020f3c10c90b2801303bc004474587ce022a39ec66525511c5e33594568e1b015402884b90cca128237cd097217a1fea36fc0ed050a1b7ca5a46e782de4cda36fc28503ee3e8236ec34d06520baa1c7c0012541019e01b8066824b050c0b981251fed004e3858789018a004c1c746c582860c1a1bec36507520df235fc3b1007a03bc0a386f28d5300dc06f86ea8d4f039c0778d6e8cf3495c05c826926a519de35282d5255d19c61c691f28ba701f403d85968b5319442f8838d0ad616562a387db082d16060008591129515e606c860b06b244aa29fc67f023513c61e592428117039c045439387620ee47bb430b807200dc68342fd8b961944253929285e717c43d9879f087e453a146c3d10be2105a099c1f905f20c2c999813285031994a944249888e425c83687c3299d065e70a81731ac50446016803102c9035e1d9837880ef17a411780b304ed01d60ba933680e70b641764071827e04ba02dc23501ae028a021c447087e2bf2020c76f2026414440a84cd0b3a1aba01fc001010a1b1410c869080470004082894b0d8a1a42010c0e5082a032200fc49700b600c41d0401d85ee4cd2000c021003e000400e88e911f621fc44b82d306a200fc18082fd11ca139c011403f803a000443f88970492008402082ef0672423486a401d803a22c2010c01d000201c401f80210082010c03a807310f622e4088853f22ea07a444a88b510ba0b2445d82b100ee22fc2c1883115d2029c0ed8d4480ef0074000807310f6010c45c917510ba010445d82b10be614fc2b182490c8a47e2039c04300e645d4470407390c2065c124833d051a092419e83930002008403a81e90af21fb403988a706a2435480988150d561914278895a80e7007c039807100ea01dc2f982b10c2a0a042b1895d12b65114179457984923e9437690d50d561914455428d803a010402188e10a7e160c14688e886cf137c37241978492010402185c90a82065a011c0010042008c03b836727e513c602080430a7e158c12486210c8a205c5b6876d0b061f74453908512c5007600f88fb00823ec41a28001003a21fc2788860803b01d4000802103d201047d883452aba01c401f801d00ee139c1ae80db09be4b8423188db10fe232c4748837088615e46a881731d6515ee6c8828b1d4915e66bb8df1051637f2296cdbb1eea0a2c79144f1856223a2242c5c50821092647b848509e2000403880750d72179c164887f10c223a4158848509e200fc0208f2f1aaa) (ReplayFast.packedGroup 6 0x43940c8909322460b7c7df45479b42105479c45338daa1984349847d0daa198434986910d42064484986d30b5616d435c90e72a92150423b94808a6335ec20a8e1c8a5f230446289b28a3f38346bd8dd91b9237dc09e88da87cb0f946aa448b85ca1502222c4a70f6a4cc21f5c9b7212e26e20e9c4e5136d04ae4e089930a3e20743d2881f088a12d431d86350c7e19049b381c512320b5c29981d3117e54447f781d70db21a540f989750f661f743e985ef0d3e18d411085d1137a521409583d5137104ae4dd8835094619642f789b526ae26fc2b2854729aa4a2c2978531267e113430f935f0256122a0e9c5330a3e111440d8fa5103e12d4171891905ae074c7df86d909aa177c3d9879312ea17bc2e893f513760fac4d945339232111418e89c287d7111c94586190ac6091c1f593e08a3f111448c9515132512d622282fd0a66268425a881b29fd12d629989a103aa26742e593ef05fa0714222851f0db2266c31d86350c7e19049b387c1096a186c32a86570a5e267c4cb856307361a544ca84a30886232a25ac7c103aa14cc4ce89a1088a0bf4816881f0f6612d2299c919038a11140ea851f0bca27dc848881b0a6613544e845338baa411c3e089e5212e422c4f0861f0a664b5a2f2c44512320754a8a881f0fa61ecc4de84b589aa26cc2e584450bde4fbc17e81c50a3e1b64337863b0c6a18fc32093670bca278c1e9913313ba12d496b869506ea158c29845e58c6a4a2c22385630d2a128c465451f89a24fbc35d86e2888b264c31d86350c7e19049b382e3088a147c4e386d51f7e22fa28fc44527de1b544e34445938618ec31a863f0c824d9c17181c512320b5c49b85ab0b9217942ef85e70e4a54447f781d7010601ec10880bd126a1344232844513a225dc4e785731ed23cfc1238d70888b1a7c1688445141227944fb897b13fe0f4c28e864704421e2c31794d313c21f34270851f13b111160f993051e463da47128f3f1ea635c47c7804b0286091c0758445120524de17186b9126b246482d86d709aa246482d84e512550fae1ba83ea92630e0401a491f8bb6087c34c83d50bfe247c3db87bb1022419430f9194923f18a430e92a2923b53ac36942fd85aa269c48e84e709ca0bf44e2869f136a27044db89b90be2173423483d5254a4a3c498933085fb18d448e892727760bf436a89c285fb247426f84e5123e139c33789b5138226ec4db892b05fa442c4de49318c3a51aa496c7ef2955249e4c983511301247e2b1891d069e190431a8927123e11fc49684e5125f424c26f9246925b190448f847f0c6a24742b189270a161b9427284d512572704494c9c3137626dc4dc82491365247e31a891d0ac6249c49484e70a7213948a2891e925318d448e856309ce249c4da89c31382139426f89b9136e26ec17e8249137a3e8c4d949279326139c1a889b51302270426f84e5277626ec4dc89b70daa0f5423489c50b9a52ac64d84c6924b26544cd89a1132e26644cf84430f39248e4c4898b130626144c386f91319247e1e493cc923b264c1a989c6923704d40d2491985aa269a48bc46922364cc2453c33d0442176ca8d831a90cb229c900430590ca0c121f4c5cf0f661e4c1f494470c2524564179030871f054c081838e88a7088422949139f763e5c169835325291e261ea85f10f11244630291a0921f088419e93f68ebb1d74830490d88da12dc23f4001809e0002228c3b708a1052e0a2814902963772485c5b70b8210e2484c5bd0b6a10e21c8c4152736499c1c849078132027c1544905802a048a481c03925f924061e68462852b0a549ef454f8372153c02983c90a723fbca5b882f26c508ee0178029047523ee305910491ab182c46a47f182ba0c8484a87f091ef07040f648f59b263aac1438eb291e718cc340847e91e34ecc23f48ef8cb2195432b8ac491d3069406c84e891cb13b474d48e389da3882470c0f70109237e07480ed01c634fc0c78d0091b70be47d7477b9d7e3d442768f4e8e9b0f5c3018438849b1eec3df87930e9a404c1f6824d0c1e1dea46cc053041e021246ac0d9223923462f785fd1421233e40f94fe91171e4c82386ef1115232e7db94fe914b17cc2f885ed14f122864508d3d1d8205e46f048a1914a05d445048c7951610fc53a48c5888e10f44ec48c193de273421f89d2917f18d416b95110d2118be32f862e8087010c57b844315e522ee7408e9b0c223a7a45cc0d9241d22b619d88ac8cf716cc2d5867a916f22dc5868ad106a22a3245bc8b714a60d5c54c48b786aa0d4c52348b582ba5262458c15d0f5d22be9b4936b02c922b611085dd043921b67d2904702ba4fc426485a710d922ae2ce861f098d229e41086ef1f6522969788e0e91170f4c2e784471116132a33ac2d703ad1946279880b0d5d17e69d795148907194480e87832352151c241867486630b740b083308a9717e42a548a19bc205dc68947e38ba21a7410f85f3056218643f6904729861f8a44fc661212654ec348489d810245e244dc21504360baa44bc5d9251a425a44ad153101112d625c84b516ad224e2fa85ef151d223611494de911713cc0b4945490ef138452d48758be2110c3c74871a5362f0c522486f8b6216e41fd93532701217e58e82b114b11ebe8a684888d83186c31287ae824f122436086c320a246ba05bc205016d)) (q (ReplayFast.packedGroup 6 0xaac1f183f316c2468c337868b06e60d145e5800520aa328c2008837032a1c043b78cdf195e0ed44a74837906e04245e28af7132e2e7c60b4af79fd6318457b8c0c978b43745e28bcc9797190c12c807710a52f2636486c70d9611f423b86a3179217a420885c50b7a0f6c1ec864317961dac4294bcb88ee16f42e285e9290209da5e4c6b5178f142c26b4bc5aad22f1c0b38bca8bc7178ca094bc384322382484d2e712112eee14282891b1d2ece6ff816f1cfd2ec61a88b74975f1c8400e4bab828e3ffa5cacd3f02e2399a5bfd445073a00cc0f44925918229ec4924b7996f22e545bc843f16fd2ea62d685bf04f12e7e4c089a706a2264a5cece1102ce3a225cdceaf0c223b0a2d8c5b123092e462d59486971b3b146f381791a81281615f86e486db45041b647018e022812462c6a32891230646088c508862722500d305140109b61e083a284b309641364b87a37648842624b8581264d521b6c6a3288a51bc1b68556930f261c5184b838bde2e7a3c4c221067a1e225bdc83108712dd6550844715512b3e567844315792dae466844311b909be13793a296bb2ab45538aa50f3a2a8a3a4c5b10e912d1652d82b114452cde6af8f631e863d747088da7006e037c1d790008f6b1ed45ab4b2796ba2cdc593879d16891cbe397803491eb3aac77288f51db615145324b67a0023aea5b0c68713192c563438a9c961b29bc70f428394de3b920c4c2410506062257ec2451ff2492257bc143269110365dd840d176529fe53e8a7f15221e74543472982821ca2569c04d0096011c6cd4ad1842250441634ac584be0b1a54ec3cf20ed2a3601c803d006e3452510c249144127564ea8a8c8adb15b41c98f8507523df24b2c04d12c91456280851509c2116a502ca051b7a04f46ee4a99879e16649e6807f0ae929be5378ca916c12a2e91594148b2316445454a8f83e607bc3e949d581da2752546c9d501e203a469f4a8b8556421c2624a6994ba29641248a688afb110c2238b148aeb0f04858439387560e4a2b6c5750afa15b45d84a7b94f23d1c72882f91e2d29e653c8e4905ea390253cc2f705f63c3253bc2f705f63a9a538c4e723c520ae08e882a8633163c4cd80431d8a39a418c8ecc94df15cc5b340c7818e3c92531ce2f0c2238da524c0491491294e2cb858f042a51b2526c0491499273607689cc949f182488e49d1949e378a4b4c2f51c591df629589cc8e0305044e8452b81e225a2057c3b50a561df405740c78c223d32054c089006e1bdc0638701056202a2527cddb0c22379a354cdf90c22382a1b6c36d0739031e3548705018d2936026804b1c7d292602580471afd291e21d8ed307720eac9ac8ede8efb1df43804a41832a128251fc03510a60472140c14f06260a0409a4a37879203048c9477d8efa0dfa50ec5b3046208a49f041fb840207ec7784a1180724a620d6c14b035928269f080729337266c4cec99d16ad28160a18141027238c2381cca7194a190a086cf2f1e763cac79b8e031aaa3a0408680eb07ce1c54381938690cf219c6ff457782ae083441484c1062515be2bf85770ade2ec2470c04f11c11d167408d550e8a3cda4f8c0530109279627386e086130be418448679e4e39144338f0693c7278c7c783af1f0d278e1dc83ab1f112776108821705dd275e187869493ab275407380ef1aa1275669c80eb1d65263e4c78d9101be34e2298c53113aa03ac0728cf893ab34fc06f8d928a63039c07780e11a01147e298851e93a738ac72d8d83273639624e8c147027637024e7c04f01e602124e6d1ef23d6367a4cec56b1751266e3da857316f1265e0a094f30355263e07380e119f9262e6f88df91bfa262c4c7498d879e13124c5cdf1051635da4c4c89b1fa6165a42fc85f1441261e1588a689107220c1588862930b04f46e44983840625e24acc14112b125e60a19259061925de11a9101054d25be21f8b249297381c4a58dc4918f29bc4638a7092d3038c6c9496792ce288421f8a2292cf0ac442f843f14b509160a081aa815f09140574965808e36024b1c0e301d233e24afc10b0261257634586e492b728ac1588a6292b3051409c8e3492af04ec0a48dc692ab389449c8e5e92a71a8c9cb813492a328a41588a60929f00f418687610eca1bf49ea9078929b01b40eb494b9baa21a470b4947850a0a246ba494581fe11924a1c15102691afe38886be927f1a5426184b9026921a6087886886f321c4536400d828249243948715001a1dfc1bc493d8282059c9be9248927313142408568926f0f0424b893582a21312481c5c10b5e1a8426b88db88fa460245fc5ad0b7a104221ec4152736499c0a640ab81d61bac37b87050e024dd421e80aa8fa71f4c45f820503ee3c3a45fc7d31e0a07ec79447d383f2081c1018f088f9b3c440fb8f2a818706ac85d80c28f8304e417b801d060f4ccc1834333866600d23b4c1c902ee1da23dacb6d088e110c5bd47258cd6128236cc16f02e2341a0e4cd2f0391004614380108c8f05a40b38d1c826704f4099462f99fa35dc0b68d868c3700e4072816d1cf639b473e83e703f24d7a2eacd4b1bf205b473a45339c4e37040b68d20891713f429981530daa198435085d50bca16ac2da86010d72122c0d995490d1e113e23b844e8bcb064436945d586ea001429986d50cc21a8423e868f0792) (q (ReplayFast.packedGroup 6 0x1a8c59b954b164e06441ae86d1058e0d3408380bb005a00ac9a99373267a177c8c94b278986198435186d30b762c9c4a14b37927e2ca625f80c709ce116c33093bb0d461a4416f82c708ee30d43214b2789162c56a30834c94ff3b443be8b671bc5298e70181671d012826460811e92a73f5c75b494f8cc2130c35186d3034a25362da81169287045c0d2493f818e12fc498d3ef09ad0a0633086910d461b4c0d285b5022a0a0247ac47708fa22fc3214861869a1452280c8610a0234340bb8dfa90c33abc69c81791bb5031e27380c68ffb04f4220450182e605d46a644858b66121225ac2a9241e1212129c3db0145031e28080c7096a094c36582ab1f8e00a49d4934121ce250c0d2479d8a0254823b5cfc511ee0baa36cc5670d5218443b544b58a0212d406386d8896b14045fd86c90d8e031c9198af704a61a8c372847708fa1acc3ce852129de150425a8643039204aa3ced5770a290c6618c8b8c8ed7253c3ce8dd68acf1dac2b381691a191f8e8a28387227d1e760b98d348f1327144e189b5136e1ff44df46a98d521e2468c81691ba91e260b381731a651aa67338d3f02da378a33ecb270aca2ba45168b2916d21e245a345158cea0ba2196cb9b1d8905f621d811f937e26e44da879d136d031e34385150daa19f434582530d461b2c364811f02fa031c9d4809300f601a4196847d081e05940178a08865b024c95f82cb10c2497c1968642818f094c343868b0cfa1b5428a86cb0d92047c0be84bf030a0654885866f05de0ba433a8fef033207cc4ee922b288a0a8c524826d018e253453d8b37050623d2063c68704a61454885868b0cfa1b5436586c9023e05f41778fef288a09b4174867513ba12fc0c2922b13aa06640ca8a4903e61c041f1866f08fa031a23cc82f12621cba1fcc9bb088626d20bec4bf030a06540ad910b07c6130433786a309460ce41a686dd06560ca47f7940f288a2b441368479275201ec06e81d70a4e0fe43f18a4d0fa61c04063c39302fa41e43b28715061a031c3549131002e048a23cd10b0dba3fbca22834d06520ce425f815b094611e421d87e3964e24fc5a68b2f14fe28cc1ea87e2927f438c7e78813213e311a23cc47708fa22fc84d411f8d961b5433e868b0d0e094c351847914c6047c9a0947505d20b6449f411f94c6047c35182530d0e1a2c33e86d50d9611e428a910b097e07244a6c2e9129a48ac33a4333a57e0cc4199411f8d961b5433e868b0d0e094c531811f268251d4351847909864c9c3518116823f1b2c28a8a630d46094c343868b0cfa1b5423c910b0392047c17489dd0ce9047e343851522161a2c260825305de0ba47f7863f023e51141d1411f8d0e51bc21d85152216130c33e868b097e19bc12989d505de19d44a98fef03e61c04526811e94c712fc28a86a304a61a1c345867d0daa1b2c23c910b21ce03d40c5807b00d203ec23b883d0ceb19d41774327864e0d32523c5bf193928164ba82b1130125e61588974929b19bc17e8e171ede3d1c103897888f30d3423c85bf28c111e61a682d52a1e518484d847905d616cc422853b129920ae31f863d1055274642982e8906f0ba4177863f04dd1ff632287fc88830be4008411f82fa110452389d114c6012408f4441906e112c2208b2492cb01244b2499d85ae0baa4aecd5102e637fa494d14116fe51ba0f5c1b903d520de0be907a8a17099c86b42538a1620dc36c850b106e2814129850b106e0aac05c8097045e1a8c36485c70bce1b9241bc8370daa130c33e868b09821a1c129847d0a161a8c36586c9125206540c280930e02135c1f185e907f602d44ae863f000a4b9c5d68c1125fe006c8b7816526d607cc3b79079198e30746578baf186d25767f39448925320dc34593270a16094c28a80b521ce0fec36486a3245e29c433e868b0d0e1a8ca3a9397127d20de345825304d6097435186c9176a497c5fd44b58d665122129c4b5106e094c285892a906f142c36c42538a1612d412986d989aa1b92129c83704a6450428584b5245a072433385230d961b64262860109ae1acc462935d1fe51da66f181791a7d1b6641b850b04a6450425a922d0c02199c29185b10dca1acc26a8fe7118a24a40e4c76903921b646948dca906f142c25a95208ed7159c6e645579a5a05cc6e744f182ce05a468a8d171a1e3434101876e896b11dc1298fd30d0e5114a3786d52a46450423e850b0d46135c2f48fed0aae10441178853072e48ac4464319a86e35840b98e12850705d40bb8d1884a7142c1298687248d094e14186c90d9620dc28586a3063213544ae82ef05d2449ca5b8253039a0b643b5882e863311f47ee8283275a1b2436386cb106e11dc28586a309e2458c28a86e5170e0afc35982292342061c32188c504f6215425a81c90ed21b6418c8e668a2b142c36a84d685071b24363883708fa11dc28586a3175216c41398643162a3f744ce82ab0dca439c35984d51fce231428a812b03921da4a1286d9050618447344af7810649124cec6c7106e2ea4139847d0b621b2436584c30daa458c0e88953178e17a420888c517160004a3a44f5800a307460981470edd1036206899d0b9a13d4357494f82ce05a468d48378d6a142c41b84c10dc920de27386c90d8e1b2c23e84770a161a8c1368bc92456118c22d92cd00d201e406e810301f2) (ReplayFast.packedGroup 6 0x96603b828115ee096431a938905d10786063807715ee4b7c4bc82810556139c22786a3061a1b3c368819106be07848a087e312522a647d185e1041215843a8839d082209bc8ea41e18946491c0f0430d850201dc96f8af709ce031c2519093248e0c34304911d031e0782186c0c721260c321fcc5e904f10a0603b8af7089e031c26a82810c6a0fe45c391c10a8915de0b98d368a8b0d3412f938905d514ce6b88e251dda018c74f43f9889e01dc140866709ce09b436786cd0c6618d45bf8af705560fe488e819f01a6047423c8231054a3f142bb82ea87f30a0433386cf061b01dc57b81ef018e491c96f88bb089e442c273826d05560f8c873895313c60c3453886d902d2018c5008e24861b491c4a988bb15ee069405f8ad302a20c4c23e87d312450a0603b92df16fe2bdc27380c7089e135435193bb04b2068c1ae8b87069a25e49d38fa9153224a413681ef280a0b2c23c82d90c85096603b9233089e01dc0639093248e139c13686d327764b7c57b83e3170e278c4a988bb04b204dc0a88157034a29c40f786a70db229343e9806684b316d435184c5078e4984538894283eb397c72386111cb5049678585451e7104362f4822b04ed02fe4e6877c80ef01dc09285e5018e19849dd84c30982139c22784a3017e1b440fa942f0d1a130423184c3018e096417782e9042a19d4042956b070e220c08642598986130446c868d1f520bbc4908215232507d623186610d2220a4a22923703c102fe06386610946424ca56803f010a02fc346821505dd02fe23181e080ef1304273812508c6179406386612776130c22784d50d4601dc36881a103460d741a681f50d1a236412c942f017d0966135825d05d618fc92f40bfa80a1a347d493a7098219841f186a313aa23d431f82d9017e09b42c9806d08f107d626a834d0cc21a8c348830f05be0b3447a897901b7097492f40778cc24eec26184c109aa1a8ca5686d3007e02142dd85b503ea085458a807701b6250a0fac6610da616ec26184c1295a021401f93bb09aa1a44109894f162a01dc06d417da74e11e2092c17d0bca049422784e70d1a01ec12c80b503ea456428a41f5816201a413695491f460ba40e781f484b31a342b184d50946072408f9159137a27144db89b9136a450c998417d8d46113c33080c70d2217940928bc700d201ec9dd84c309ce24a48bf826d02fa1eb407e82c711ea4e9ca0281f585b211e20bec07b0cc2031c9dd8929094605f407f81e1973e047e1fc811e82fb128c0e4817d020d04962618661018e113c35182812a96045c3518661018e113c140954b0d1a2f1c06e806900f64eec26184c109ce13541f181a50da20d741a685e9016a3ea42c981250f5a095447a85c71fda44da092c0bf111a082413b40bf8a8608f4330866f0d461d4412c80bf024a07dc0fc81f51de90496186820303fe3bba05fc701024a078418680bf0e6e1c549318ddd1a1e373c0b481aa817f1d5c39f91db1dea02fc6cb430d9cde3a9c4cb8df283c30c343af87610df61bfc38892630a660be40f081e310e637aa299cd7528f2342a092c701024a37047188e270a662bf2092c30d0ec21d9439d8757024a476c71d80bf1af904967168dbf024a347a140cbc70986198427386a3050206844a686d2978f01ec26186610002068c079883da2e21b4a140c6610d2201a403d93bb09aa1a8c140835d05be24a40f7834d280a4e9c05a82cb107917960638661089e179487388db8b7216ac46d4baf9e763c7c7a78e5b1b6e038c09e8010975b0bec17c8f4a9413395472182f51c9525be4b78b188b1703f480b806d007d113e2c5844f018e137c5048591235a135a504c4df0b160aac8738b9b089e031c26b8fbf15322e7c495458b818e139c5d6868d097e113c35184a308ee135c7df848b0d72179c2d6926f1412162c33a4a09aa92282405e81c8975b130c26084bf0cc2031c3518691175a424ca22820d08ee487416b933c975b031c33084bf089e2eb49dd84d7235a0b1a5d6c0c7097e113c25184d70916139c22d8a09173f254c45d816b02ce385236ccd551ae218446b7444f8db2113c27b8b9f069616425bfc06f00d6131236cc0c7089e13dc57b8b9b12f22e7c35b86d909ee11f423b86a31532491c2a0866729011b665bf8b9f089e13dc5cd82ab0db20d2c05e46d9818e254c36c892a96ff113c27b9232961b2dfc701492392461ca45864b9f89ee135a5cdc3cb09fe2e3644e84c496ff38943088e2096cf0994a164b6191365552594d5031e7d2c9e32182df0d2125e629185212a7230d249fc0f7007d186e1a694ef21360b54291861a92470e4c39488679c061844712462f9dce38840b38e9a8c3730d444d85928bab22ec4a981671c4114be3948e02889f139c26184c1097e198449f844f017a2ca434688d9164e06440d181a108fa14bca9185678b160212297c70108b6031c9dd852f0d52219a297c26d058e14bc4b385670c5e175469c861b1bb5219e9dd82c708b6248c4bc8866964f113c26184c1127e2ca4346866109ce12fc06390930da616d446c80bd08b64eec35184a3058e439c4a1819f124a1aa44b3882b8ace3ada227c661018e1a8c0348b270346067c06686d3212620ac2d5844f2a9211dc23e8b37a9021502227c6610d221a8c2274b2780f624fc25f80c709ce116c33093bb0982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38746b680ad1b6a0504054437b9ae23894a748dba861735ac0b98e1a815b38740b98d6c802f0c2c0248d431bd23bb475b8ed902721fe410280e9221d00567018d5502e624a2007c0ed02760f8c91f800f1ae238940b989e2801f03b409d8049247e0ff454683e3040a0f845238d1d1c360ed437a86f30dd61d0c37f86fd0e3604bc0078015002e02b4989837b047a0ac46f785651fde077c6fb4a47827601243fc81730e424e846b543e181da04ec91f83e307fa0f844f18d1c87c30814076813b0ff20f8438d83b50e623fdc6b549e38356273639887330e361bfc9b0812e933704ec087805d025d265e3fc90a9270d07060e090049183230417e8f70931f163c8d5922b041e41720d6c1410359240e286890293171a74a3248df81e2237a050c0a102c91d3e2e8874e92f31734a5546c583fe1b124b7c13924c5259e2da8a4692bf04e44af452b81da14aa4abc14112ad21be2e0886e80470f2c011400b8076002a374c0390dd116562fb859480cf039c03340b781e202da426c6a5109921663358858887f2e6421f8b8092cb0214429889a92c73b8499f8ed891b3104c1cd8a0111b235c24aec38110a525565008954929f138c22d40639d6e355470180631d012536081846292870dcc429492f892a0692495cf351c8e0bdc79549299c8e15a470147bd8aaa1ef2492c0f92a6d248e352919a92431394371400380064c0246cd2051b75231e1438d46902f3afc75b8e391dc23b641018816913f182ca4593dc8fd31fa444f8b1106a22b6a44fc7e9152522361358fd100f6075a2c3c0c10b0e3f52152c5ab0b660a9208fc107023d21ce16182c10109219e177812b05d115f62be896e90c3084428a43df87be485a41ec053038211e23f1d0330c31172e2e585d114551f4e01581bf1a751eb61e794130b1d145e08185172a6d1e3e1e7900c8f13298c75b475f869a09ac175475781ca03c46d0407780ee2eba3a8c50d24491bee1e58b8c81d703a40758f3a832f065c7634647a00e15de32385771bb119f669381731b9116460538a22861b0c344c7458b82ee05d468e45578a12116a29cc1410276372225fc3b5075e3de21b6c43f13690c662ab816902ce343a130c95d1d65047e9778084818f0cec19f8a3280ef396c78f82f91e9d010e03b8043018e047c0cd892e823f01dc08f80930086031c25184f726460aac0c2938308ee48249d483fb081e135427383190e5a095c1308077023e010c5bf809306da09b41b9885305d90c6661a8953063212fc273819b21261e2225fcb0d02ea1d5c3af86111e5d0c66351921b0bca1b3432142db81824d8c21c411f80ee066408f41bd9ae23bb40b98e24823f06f402184df25be031c03b84e70336061484984d5248e442c08f8af705b64e2457b886085b7031c03b8195008606f4273818509be4b7c0cd9093248e442c8b886d308fa09b42b68635023e18c44b28af70a621a8c2f49495005e07b49c4870105d20bac12f82da823f491c155826d16fe2bdc251816102c611e495f8345059e254c18c811e85b71f4c4a9831914222c320dec4df00ee066c063807700862e6c0de818509ae424c92384e702224f0c23e9129097e0b6c18c892a897f2e1c30491a10b210c6636c817316190b6e776899b1dcd06f627b80c700ee066ca5084d6808712fc02183cb247e0b6c3468563037a010c1e5843b0cc201dc06386a30946139c0cd81852776116c23192cf2456424c44f84d52a9622947d184772902047c28090ff12a217343c742db8086031c3308691037a01dc1e5843b0d46128c273819b030a116c23190930da61354885806927ca16d408d81eb05ae0b7c23c8163023e19f418c41eb8b6a484a0dec1bd0d1a010c03b80c709ce066c22d922b1f52227a0dec0c700860f2c03b86610d22139c0cd845b259a1b4c2f48b910b760b9413b4043818e01dc3a8819b0cc21b4c2da86a303d601dc02184e7033619840639093037a1a8c36985b5023609b42dc80930c8211f47e3816506e601a416d41bd89861984063807703361b4c2da84e7212609b43a8868d032a4eec02183cf0d46128c2c581bd03d711dc93741bd8cc21a8c36985b5023616e4849809324364f2c10a81eb037a227c37d853916d61cba021c66100ee031c0cd86d322e2010a37dca7b16b90ca60b98d5480233adc6ca86fb1c72004475642db82c60b6c01a40438cc21d4403b80c70336424c9dd83cf08fa010c83f9175058d010e06380770ea219840cd86d30b561a8c2da847724de0ca423e84c309ce424c13681992776061434683cf0cde0654251810711b2041c546811b12ca135c0b2892526d24fbc0f9804314f629fc50a8a4505622572021c04312ce353c758817313150ca619486b909ad010e0218bb1118d1df64608ce88ebf3d940ba8e208eaf3da40ba8e248ea301dc0cd8751018e024c33086d30b6a1a8c08d816508ee426a3a8c75100ee031c0cd866110791d4603b8661018e066c36985b50b561a8c23b86430d22135c16f86b88e7f3b9c39bcd6f02e6388203bc4f700ed1bee75f8e3905f23ab2353d093149d19d60b381751d1d17962f4825d0b8d175609c81431c9515161eb93dc824b049479f444f92a622ec2ea816710cd0c360768962850317a423e841084b305e469941e182da05bc6b1407780ee078412c835f170d09be6eb81791a69) (ReplayFast.packedGroup 6 0x2db237acb6f27562d7a354c08100f2118a341c8e51cd5094e11a82528cfb04143cb461b8d06190a2f1c2f70f4506c60ae81b08b8352dc4304211842252dca9f8fef059206ec9fc45af81fe16bc92b42198432208c2a282c88b5f45742034577935a281c19e897a8adf17342e8897e8adb23bc35e45659ab2349417c8d48854f079c153455f8cae1964561455b88d21eba2abc5ef293115061a9899286f70c441bd40c78a82031c50d834115dd15064d38975067a271229ec08129c508ae11580348a732d645148341137514ce85781b1156514c628f8b568a532a5485b8b128a3f2aa482d8ae68a17047c930944889e32bac0ae8b48896f02cc23c431d82fe2b94553831d1695125e24b84b6897708140fe81f71de512de25b8285051233ea25bc8c719fd125e220816d091f123c14282891b09123e6c582871ce111064a38df5050e35e221fcd7b050e37da21bc6e52a191036575905b155d0f9636a90de87370d64163439186a62aba1bfc6af11561ab21bdc30f01090de61a98aa28653412482586ac80c73e5c7d6400f95d60d545334007800e003c291954109721e3c272800506ea1b8ca49957521a5003e271800e807f19f471c400f89ca003c1a584a30972003c26a80070d4212dc24786b708fa0de4894832916ce1ad46458491007e0b1c3ea806286531ed419491dd16f10876112821c8327064c70643798f1e4f9c3358b3685831814a2440f7a64a2d6a031cf8f1ade3b9c71081731401005e027893e801f001c03184b7097211b425d86e5001e013c5e1839b092610dc218801710e6426c1a6409b8d961b8200bc0f7009e46ec5629221058e2f0c13380170a15018e2488493000e12e437284bb096e1394007804f01ee026c0d181991786238458a821105824b04133837a801f124c00392b5007e003c1bc892f09ae11b48b8909b069a099c14085c12891003e0038063001e135a031c26521ea0d641a6400f833612442498495000e4ad425c86e5007e45c429883e300b211b425c84b7090211f4007853900c6221c08f84850c86094c17182d705b220f47d1885927ce15b4299856f0dd50dee00b860d27bd0ca6194843f08862df21bcc72d244a24ba0a6c5cd206e4a1a01fc0070796138c96640198b9a4ed4943401799ee00fc29e8a6e800f05340038017186a0f2c91f80051716125467a8be518e200641da8c3f249a309200bc00708fa16b429184b90f59001e23e846d0972005c0aa8007036601ec48185d3235619ac321837909ae1adc171854086f3240ca408fa28653111c21f4319a1e20a141448d9c83eb1c7c3fc412f9e56391c70187c11e69044e1d5839081d338646b4816d1d2d02761f28e02808b3a446b2816d1c2d005e25c879d002e12e4003809d08fa044c074866b008903a600384b9002e027423e811308da0f3c91f848101d1044e904940d00f609c41358541235503a6491847d01260f8c90d8165278a1c0c0848113183631046768c7319b203b4980804902760ec438e87210dfa41e41bf81f30a5246aa04ec017000e12e423e809d079e294c914858f153a178c36e409d800e12e4272846d002e19ac491809d09ae1a8435b864328921814301855706c203a4460409d88fa135404e834d22ea263a08fc5af0b82104200bc4b90f3a005a04ec47d097611b41e784d5090a498402287170cd6186c14085e9023e170404e83d910a623d2022c58f0bc21eb200bc007079e12e400b923f08da11f402284d709261a8435b864305c615042cc80a980f64fbc05e404588fa12ec23683cf09aa103c3d6866b0c3609ac7d1859900da124402240638a721c1438d89d3025e1fe40878dd8808b11f41e784d507f6186c1b980b50166259200bc007079e12e424a84bb002e39ac6f48e3921b224e200bc4950972001c00b821b2711005e23e84bb079e12442718045129e07d44ea8016808b14e423e83e300c601140768319015a13c4101876f1d31005e3808481008a06ac00b87310e3602a41f38e571272386a0fac57d0d51018e1f1806283d721c4ab9837883830eac83d419382e6356a074c0e90afa3b9a074c57d0e6d02be1948e02808b1c0424080451d6e350c074800e808b01147238d551d02039c4cd404581da011405781aa808b03b46e48e2b008a349a057c7310e361fe409789cd021e3412054cd1d0ff2349a00bc9d51cb63b9c4cd8e9a802b147c0b38e2b1d0a36342208e72801f37a46a18e6b132e38e2003c1f5171607d44a7847d097611b40a684b903ea0f2c91f833909020f8c88584d5000e118c91580dd002a19ac0548017001e349c72f8e471cae310433e80af290238f2007c3cb247e003a054c66b126e156c2af85b7038207aa00ac1f50972053425d847d2216120424a83cb247e15dc00b400787c60f2c91f843b09461204209839b01520c3446c837b081a001c24b801481530f8c1e5923f084e02a42b281930aef255400ac67d001f003c00a45658a6615dc5004017802e38e21bdc37b1dd907d624a8481029a2c340fa84bf821604e43fc92c90e390f860b688ba829b12e43ce40138ff2004c39040a992a624942098962800f02a40038d551e723cdc0a68da0815335c47c48f83029a36ea003ca8d097e081405480070282347470d8d7b029b053404492670189001e02c86f7000e1bac3848785018a05346d940a980b2)) (q (ReplayFast.packedGroup 6 0x50c0a38de4948f0ec41dc8f8094770824801902094030ecc1dd8f7c93c70d840f588a08a77160c29d42c18a460b024b4cec11d0e059c70745678b12159a411cb9d1d85096612c893e8ed325a471842599766252c0b782588507208c141876893ab398c2768e8a93a705bc22049cd9b4a39343fe8f12927f3a24708816d1abd208e7088823127d26b60b78dda9337266c5ca816b02ee34ca4cdcd5f1d1205a449f47d383721f4a106c20d200911462768450932f07ac430498f931e05ac0ba8dd4931f399c0b78de2909b12e423686651482058c426482382e6357a3c7c78f1045258e95f911492ab0efc231405781fa015c92f49539c1a3a140b68d5a928f251c747494f9bf635340b68e76928f078470a40db8d461b440cd80db0c8d24fe35a8ec2925b2b3c56b491b80d23062489d08116c9018e22184f30f8a1f0c823806291cb22749e848d9a03a167449648c7a12a53ea456c4d508b5229e453862f23965492453c185281a1cfa44acf611f19222e221844490ff158c4bc484996e62bbc82d8ab2900b3a74a488eea8ff754bc5a4421d8be608723f8ca85174e28ec2fe8f988de350348e586f08f97207c40d888b10411f2640290cd0fc90e162c683848b5316a429947b9a84a05ac0bb8d2a8bef17bc53345a38cae168a299c533043e137c2fb478186820af22fbc78116ee1e0459f85f70f021ee23dac64524e51e062fb828d0f021f24146446188c24b422fbcb4d0f6a2d3a20dc5f7071a1e7c3ee841b2912406a3dac28d1646469c3da91d1144d1f265988b4126624144409916716c621ac8e88a348f031e043e48a2316420d043e547c987aa0ca42fd8341226628923c0d16328720d3c1ac815b0f021f24833478196421e0452d47cba39e11a432b88948f7349ec59747b590123e5c8818b328de302ec05e9341005201e448d424d8c0a0aa2053c5d10442057449f83d3014e0932358c3d3115a0cec15c46ab8676289a2fac2b114b916a6268821e881b10345b6428d843e134414645a38c9a1964563457d844a0d5431342b98c3a0ae2153c231054d157e8dd88488a7342b4294453389ba087a266c63308fd0a3610f84dd051912361bd8692829f053c08b4483913654e218fc353154d0ae631486230c56157a146c21f09be120c1468b77051a2dc4578833f0b9a14e419f8b9308d205749438041101241b426685a70f962afa146c28d16de14cc1468aef1706195c2d1428d8cae14cc18f8ae9051a2c245808a9b08d20e34998947d0f761ee43ee87a5091a406a146c5f52072207c40d879f0fba411c15c838d266221fc14694fd0ac62bd48858b06857340e440d86ed15f60ae4378916715e60d043fd8fa915fd0c7e299833f0afa2d241c8831e8afb0cfc5c1857d0f6a440a2bec8b5164514ce299848396822cfc2418ba1160a2e3c19f8328890717342418b03209a2be2241c33f0afa0ca45608659090515f619f8ab717120d4c32c815d0af914ce2998b7723be2dc459885cd0a730af45a745338a722bbca6585331699168e35e881b208e2cbc4a38b4c8a7314e457585ef2072206c8238ae126622b9229cc5390b462db48b58b488b470cfc2e685ef116a4a9c5a5457d8b9a17bc816914b1036188496d4539867e14e41a98aa722ae18842d14539867e14e459191031f3a206c7d286ed114e438c94394c7174a0754a9645398cae05748c6448386a60b4c19f83e5922647ec35842f390361bb48b2421f937606c60d884e705e6087c29c8b5709aa2d0c5aa8b25166a2d4ca99857d0b510bce0d8853916862cd4333860116aa2c9426a93310d562c6210fc1b10a720bcc1ae86d507ca139c8d8909316861a745aa8b2516a62984514848307aa174410f944f0f750bce17984e703610bce59a8ae7036214e41798b430fe22d5c5aa815d08d22d4c59283d5118d1fc636a866127761fc2463c4cd218e5302179cb350362139c0d885390cce18045aa8ae716862c940ae846907aa13343dd82f309aa2c623f8cae716862c945548a6102ba11a41ea947b0fbd1aae17987ba89072cd49988b2487e305741f8859d09950bc6a2882f1090514e65aa8b590d5606c41ae87f122c614e23f8c5cd0362139c3f846ab918e2d621f8c6ab101241b40ae84cb0992169c31683f0918f06c446384e716aa17343f8cb3516860af459245a58c6a1a4a2afc5a5099906c64dd8b5b03622d52182c3d7060906c60d885ef09aa23920d8cb3516aa06c429c86570bde2d0c8398b58836306c48b1886b069e0d6446c855f2056206c3768b5122ce2d62179c5cf05e516561c68594836306c457345a382ba1fc42d194988b4b1a7c2d2494782ba2f0249fc469286906c65ad80f7166a2aa40d88b4284871914121949a9273198c948442b885606923fbc645224a46fa32fc65f05a61fda49bd31718c524a670a8ec702ce3a3a492c95116a9005635a81c88023005400848e596862cd415c8b1891b317bc8da48c796b20cfc5734815a026205494348c1869a0b5c0e682ea917f02bc75b48ab8cc607b239bc6410e6d1ff607187fc819f401406748878c6a1a42430ce871c1e05b46ae48599e6a39546d88f4b0ffa3c6a411c57d16a91ed62e691cc87c32c341f086d88f5b242427447a392ae25646f2479783f2080c785478f8afa474a3c2c00506ea22fa39bc845066d1c5e5378b5f2a16) (ReplayFast.packedGroup 6 0x1cfc0de81c526321dec17b8b75155d07161518559113d06f623e8af705564e2416782eb05461e549f04159a04e422444e86fb117e0a8c2a981e5037a0c4c10281930f8229fc711410d89c6118207fd1c912dd02b60ca819900160d3426b82d5065602b49d4941d0816497c207807d00f603745b581b109d20aac30184330b2e504c33a815901b72d747c740ad80160d3416a84d7015a3b8c87492af070e0462056c4d700160d34195819b09d202b4163830527f217847f793190db902b627484d7069a06640cd815b067222fc81190ff177a168c05682e51f46467c357880920da3e5c83587e50fe102b687f834d06721b7451d87fb063217dc83940a194120bdc52640778ede02b2007c00b22ba01e4034807d0b7616cc2e193530b8a131493e857512863b8a005c34b0dca0d141a580a1001e002c4f9891b2462064427284e721260e8c3af88c105b22c22005c0a104e2099412e800f0d4603fc1a5826b068a08f427284d70816036c92f8fa921261b34304858f14e202fc57d862f034a2bcc08a94a30b1e1d7c812800a801f028412e827104ca0d141a5800f01f627cc969886f0316063c0c881b30ebe230431d80870b8e0a8c08680770eae05f60f58858821b1014214853c801f04341a580a104ca135c20583fb0166101454c800f21d21254771849105ae0b6416f883d0e5e013c008400f8696043454c84d7014213a413284051f520974138834524d23f8c2c7844f06c2223c0078b70821b0d2c050826b04ca0d1404984d7279e05940cd81992436044420580b5170a02fc013825b0ebe11fc0ab8575021a3b8c5498007184e329c6398c07199a33b44b28829097605041c98a56821b055c57b831280171c5c7768e251e0614b479f8141001502861a2834b0142043412f81c5030a246c9189581031e064427284e711820bac84984d705b20e8c0be410d81420d2c0e28185123648c40c5818f03221394273909309ae0e8c9d3894d021a073417182cb023a11e20e2c0a10696191c26b819b1f52424c08cc58f0e2e06f2050c34b038a097c0508185244e322c48d9581031e0bac32084d704a6257423f40a1838a0954133834b068a2d4c5b184d703360654813852902320b7c2ea85b901420f5c1fb944923e2124c27445d59f522d8c2e3841107064f9c0de815909d24abc38b41598c061c5a08ccb5304ce097c1a282eb0c6a190408c87cd12ae05948b88383004a056439a4529820a0fcc1fe85c7085213a4a9b90e8838b2804588834b031e01640c8818b25a648c448d823d013a03a426b93a71f521664294952511be0f8408681c505ca254c10185d50dea239c1d8902e821b17a43a4810d08220b2c1c08a3e8a5348c429494d112992c461a58a0116212de621a872e940306141a28199033628025b5cee321d12d8e6138be702e631ca3e6c63b02325252294c1a706960d1419c843b0a511e5e3cb87cc96bb13b47c847b98f72508a5a9c6e30c8d2cde38b8cf492c325845e68c6302f2303227ac4f50ede31a2204c641081211fa57ec1031fb52ae655c8eb88d071a0c74e4ab985f23aa2494cf1b175a395207fc40501fd19d68968afc888324a433a8ab91bd103fe07f8441085250ca447cecf1c32059c74b4441880a116a078c0f1111e40bc01c84408ce70f845b686731ae23a7c0b68e24965b10a44a64b138aa21d32588c6db0c8d263e588898f02d605d46e64b119d5e37ec0b38e76961312dc26b4b07800e010a581c2cb157d1f4e3e9808696032e442d8843895ff359c0b88e94911f223c86243338666058c01a46df85f61b7a531ca631d692bf676e8de91b2a38e489e80131dc128068138a0103d521360b0884d25ad2bee08d944a95f34ab43234af59d0638140b78f40935b18141cf4985935a05fa2eac5d513092bce1dc83b11f050c2e1858ed895bf00e401e8e1a949b0bec788431d82fe293418e89ad289a206c41090470dde14c4a7d8fb315bb135456f4adb89aa50b2567c4d52819118618e817f149a26b42304ac9a5620cba0c9c1931d7d2b1e15181ea958b43b475f4ac3a79e2b0233ac67502de39aa560c1970b17162c6a181791bd12ae60b58dd8923f2ae448f8ac8957f0e1c23f4ab7818211fa21ec43d1e7528069078a009563393c6d58f450ffa3c5254dc4ed29223a7254ccc2718b2059c6394a9589da33ca549d57d12192a367298daf1e923c643fe8f328e030c6479a8f0b0516368221ecf391b423cdc21e8e80802302fc3808789002218ba07ec0fd151909be137816f02e2346a546c05728652a162aa955e94ff0bdc3399376939b08e439747e99b8237cc17d8e048a7307ac29c4529916e14a427945399e82273479642879e263cb41438da48a531f0c29c87e91f2e19142944a57808e29fa4abc7851246142a27ac00509ea1dbc0b98bdc8f47255c3d145398f8a1f0c3768f970d5a14a656e85390a52418452b4a7f85124312537c78f127d298e70081731aa5291e4c38b6c88eb11d416e811c940308a40a58276935b1934558473590e607aa001c0490e621cd438d80030ded109e07c84268f4725643d1813f1b7906b60d68a011f160ed47bd498f935a3982411c98f104525561db83b11da906b61db8a468297468c80182a2828706b40a58142896b498425a4427884e2552527ce9102e23592526cae1165a416c55141439d7a))) (q (q (ReplayFast.packedGroup 6 0x36a185c01b04b7018400283750c7e148c29292d7293a096c1744305800a0dd4290957513ed097e030825f0d1609de00d932684bf0c1403086310d22097c1e585ad003616fc284894504ed0c1600d80610c7e1a34174427784f2036e03b80da84bf018425c85230a4a0184a4e825f0c62096c348425f80c21a3413b401b84be1ad4030801b0a1212e421d83390946003c29083050ca6010c4f789f7140e13bc40590e2860b14841828523210227d44f689df140613bc32b864922a90c1640d88210dda1bbc27789ea84bf18c413886910ac6003c31f85210a4e097ca8889bd057e3f3c4e2425f84e22ed200dc0610972003c00d80431381006e318827100361a4435a954300c1006e03086310b6a1a1c12f801b25c601841e78687060a079425c86310986005c3d6425f8a42148c12f401b801e09c40308687060a148c29284b9293a006c0028c7119d232046128c57196e07fc35f931e860b09c4030868704ef003c33786310c7a18fc3818c25130632da06dc5bf0b5a09dc00283750a42036a138c5230a4a018425c949d0d1a1a2c172800f000a0dd42908ce1192e55d44fa425b80c21a34345800f0a4630d44ff8ce1192d006e00d87070801071644188ec82330d742744077800a0dd42d6852704264f8200dc04d008e2ff2007c061001e2e2c0e2800f00c2079431f85210a4e046434593ad05ce006c5d48076838b071400781f1971601820e2c01b03ca00141ba85bd0b5a10445dc811980c218c431f85210a46046424186908233003c03081e5256a12e42918525293a149c34692c7186a09c200dc00f00c20794912400f801e258412d93cf0389003e1828bc50c6216d40cc819b17b2003c35a86d30ca60d1c4b38870801f0c145e2819b00c2065400d825b0332148c29281e509725274002863f09ae04641f1868b0d0e003c4b382eb224e2a3c27a41198a46066c03081e5097218c42da86d30a4e06644b381f109d21494a4e800506ea148426b845909860c2c34882e5061e046416691a701b50c2e2da863f0a422d82182c5230a4a01840f284b9293a096c29393230a22009401482bf16110aae0218b6484b7018425c806103ca18c42da82ab178a096c0cd81990da61eb2155c1e500c218c42da863f0a42149c15580930332066c48484e90da61a2c174888d05d50aae0f2806125ce18fc2908527038a0aac34582eb04d622349a081d7005201fc09a94750a0d0aae0e2825d0c62148c29386910f9e4b1c2278271992e2d9212dc00506ea16f42d6825b12c1097e10a953884bb018431f85210a46120a12dc41117710956002837519e1079627b8060838b24dc98b8c4302de30320dec4eb09b60a320c9c60b10f505fe037806908c9046622c8457115d035621880d516f10436211845c81b755d4aa88a2a80ef4b4c0eb400b801600fc29085230b1e1ad459b403f8a42148c37287172925003e0078c61027a30aa007c13b028e30ca005c00f01b6138c27286e3001606440c5891b030a00fc918894d00ed00fe26a834d162a00fca8784750472126c23c40db801e002c0c8818501b60464007923109ce2534969917b00164de4919819103160614a9090930b2e043206dc00f001606440c280db023303ec8e5915d09aa2c5206dc00f03224b4c005937922f61b8c91981850316063c91880e902fe036c08685990b2e13a408c834710e20a8c44f81e72715046658a84d7070e121206dc1912462246c0c2894d11ca2bf420f83fd09aa47c406d410d821a04620bec209133a07a208cce9d1cba3dcc7a888691e7904363398952801f002c00786a1213100fe1a68b1505aa20fa007c03f0d6a003a01fc6e5001d004690c896e801f002c00793410231003e01f800b00220684007892f021a1394271834d0c8e144429888050c5e13b418e400f802200fc005800f09aa191c05d80bd005201e409a400f8342014401f800b069a2c540be88450c8e2be423e800e82fb002c0d0803f0de2191a008c11902fa004400584d508da0d3484d8493255905f6008803f034a002c0be8119002200fc0d2800b067213541a6832506b20e6c3c4925f21fe2ef42f585a320e654bc3f8417d86ba13541a64011807e0694005801109ca0d740be834c802300fc0d2800b0326138c26b83470c8e1adc05d8b67017a495ca31802d005601f403d91e1200a0d844d680108327135c0bec1b1007e002c32386b701762d9c05e925728c600b405f807d0556229c54d867508660e720acd3fb0eee1d2a08cc03f0c8d043624f84992135036e1a68b152a1e2732056cf7109da3dca01fc00b015a139401f940d0816103c90d819527520aac03e941d26821cb405f940d09aa11fc193863321260dbc0d885d3282619d438b80da807f02b4005803f09aa139c22d80778f1e229a01fc0ad00160c9c26b90930332065427381b1204e00fc03b873f02120bdc0c982e51f460462084caa308862aba03bc3e321262a2c354922b07fa4f9418686a710060c4c18581ef0f46205c3cb8076815b002c0cd8199032a02b41a386b7222a0424396940d27525074205921b15f601ec06e810d0cd647840f682a302f9043603d807d001613a408693e123c20baa086cb1314a50426056815b02120d1c086410989d206c40ca803f015a1adc1a381990336002c26a9027222a07ac30587cd28925254336810902b2) (ReplayFast.packedGroup 6 0x6c3c780db2b020bbc9f480f181ee293a06dd18f01b603ec91c82ef1766052c0f582591295036e5c88a4f234622da022c095032206148c781bd11ca246c96992310316063c022801b02fa1e3c08080db02a610b41398b9107be2c040ea81cd05b60b2c23f85750d1624c206dd4d1231e036c2168273041207ac2ca40dba9a208f48c7813702aa0bbc174863b10aa08240f58a49151a168c57a8595076e080c41b80f10c06184422380db163d040648d810082fb2394918817d256a56047fd922726ba0bbc17481d527d218ec31a864104220a5c2d685248423293c1568a790c0a2aac83f8aad0d2a1e2c137417da5a6463c0be821101f62ecc3e9894b158e09660b78e908423463c1398a4f039a021c563417d92364b4c918918f02a610b45c88a4f234607aa00dc095032206148c781bd11ca246c96992310316063c10882590036054c2168a6e803705f4114801b241e09348ad81ec84b32394ac082ef27d229ba108c095032206148c781bd1236062c0c782590203560491381010c160bbc17481d50c762154108425992364b4c918918f29a205f40a9842d132d05f629c82d705cd01160c8818b030a463c0de92d326f201148e588e502fa0962123c8f708e905f60c8818f031606148c781bd012a4b4c9bc8247008a2b1c96993792396239448d817c848f01140c88185231e06f496993792396239448d818b031e218452785950f1e05f62cc817c808b06440c2918f037a4b4c9bc91cb012a23940c5818f0712091c02281eb0f1e483c49f80c70a7e1a2c344867f092613a2022c78f0089124e350846d07ee12848148ab6848f06440c58389030a463c0de923901ba4b4c9bc91cb012a239448d818f09c6124c2cc81eb048e21822ccc2a3113e23540f3805b072e00d442984710239091e344868b15fe293c1dc85af1a6239e47148e930b3200dc1238611040a012409f93088b5f05bc0b88d128b3334c473c8247177a1fec30888d1293228e2249d18f128e031c29f920f03d635a40b88e96871306440c2918f037a51ca04ac191030a463c0de818b031e139c04a84d709164b4c9bc91cb11ca51cc12c43138c820ba204ad23109260c4c07d9225017248e4016809507110c4e24988e512364b4c2d88273242e0734165831304b31e3c12c43138d46054c189866107ed124e3519231256a5604913860905de0ba40ea84930c8216b21c4d28307120a4c17445958b2a16640b88e791c52362c3fe8e708b5b4d8c23f453983d214e22d1cdfd02de39e22cccd4f1a4633fc3fe8d468b2b355c0b88e828b1f17c43f0422b845e08aa2bdcbbb0af50c264e3830913710e361c68916863f0c7c57242e7839a0b9a2bec66508e610822b5c31322ed154e2e785dd145d153e1588a50854b1344152453f86721ae229ecac3088114ce32d8594800b00143e64057800a015a07ec00501f9053e002814e8a630014593452d800a186a108c005042114a600285ae8a1700142854527800a4ada292c0050b81148e00289228a430014a194519800a179208bc005022d144e00294488a1b00144624509800a245227ec005290113d60028976852b001414a44bb800a153a24fc0052929126e002853e892b001433c4493800a52da241c0050fb511d6002873c88c300149e34457800a41c2229c00524d10a7e002829e886300149ef4421800a426a203c00526a51006002842085230014148411b800a046a1fbc00526cd0e7e00292a8822b001408a439b800a49521c9c005245d0dd6002925e86df00149374333800a101a193c00521c90c9600285c6863b0014321430d8cca1232185c33f15d90c264e0953113690c161a989a4854b133c15242f190d628ba152c4df04d2137426d89c5138e26e415289cb24f6272215fc15d0d610a9e4068a82854b26e482789b484ef4afc19942718c8a49cc40787830d3217b42b582f10c9d09a627584db0a6507c605e942d00f607c212fc2052231097619f8aea84b7001416a92b722ed09562fa8a24841f083c3b541f1a6de02ec05e82a30056033a0f2c5ef0bf62762082c2692859036e5508a590eba2c6a053c33b014d030e2fe857c815707dc36f40778a0a2cb2007c13d001d018630282a6807f011c055402381c2030a00dc2a50ef1005e2ed8452801f07e418440058036003c15f80050a42148c2c7882d0c7e005a00dc1e5000a00fa007c1e500c20974002800b001e00143ce401780ee0ba2007d30b000b001427e800f12360012007c00500362e2c00d8017000a18c4286800f00464eb43a986908047005c12d400f800a5604346868b186a16b4002800f0b7e1484293922525a609e40eb83048037006c00b93268037006c00285130d12005c2df85ad2472560407d827900ee005c416401b84aa18c4347956f0009005e00281f100c20014318801704e21a4428c92250f0a14645dc401780c214842919539000a1434969400584ee036c2908527003618fc17691d90a464b1c2d680610d16085c3468157001e00141ba86310b7a005c95c80230821005e06d85270a464b1c10b80610d1a055c345800f0c62005c082802380462174185401780c21a342918527258e036c0ab86310d16079412f80170a4a24241cf800f0a46325c3be89fe8617148c64b885084bf130403040db803618fc174801b0b7e16b412f830b080a09e4030868b0d1a)) (q (ReplayFast.packedGroup 6 0x12040c58e47030a3a040878191031e36840248003054a014c00f803f006606d403081bf03720aa446a8ef9074a00ec79c84871e7a055428b8037010a3cec46d878e807f007c13f80530316391c0c78da1000600fc0258f3d272235547e487090e2625bc701404b8316391c001813f0322063c00f827f1b42061474081ed010e093411a937b1aaa3f243848713241a380a01fc01f04fe00340c58e47030a3a040c78da10322012400183a7007e3cf42438f39077e0f0c1de8f3b1e7e3cdc3ab803d0ee61c249ed93e31e5608041068ef9143a0aa201fc18f000606147408da107960f1c1e08f3b1e6e3ce41b2938d0225007e00181e9030a0644a87801e806f02341e583c71e763cdc9cd83652221007e0c88f35000607bc84981ea801b0614740818f1b4202340c58e47021e064479a801f1e7a01c4390870b001a3cec3ab939b269e1dcc0628f391e1609fc20987bd030a3a040c58e47021e007c79e80710e421c2c0c78da1001a3cec3ab81911e6a02349a78f0b0ee609fc79f91c304123be2006c1851d02007c0068f3c803f062c723818503223cd40c78da10006055401b803f0206007a01fc185031e00dc74081910316391c0018f3b007e01542489391085e35540258f3707ce2c5c140848509aa518458a80c71e5d012e24885950e1207d4701403f831e3cec3ab818b1c8e368479c81410756004c701403787960f1c1e0843c803f27c40428f0b05460a2c43c400d8316391c08780710e3a1c440ad82a5246202742924003801a000c740801f060207cc0ca812e801b000c0cd8e808007012c01f8003080a00dc6d080e1007e000c79d83e303e6102c79b83b1001a380a01bc03f000600dc1529341084e0fec026843523c5013679d80d9003e0a94653839307360a847858f3505ea0424554403f80060f8c0ad801f1aaa166475b882b028e022c37f87331fed000e01b801f00f6020c152804d00b236842cc810d1d6e03840a3815b03e601ec0418f3b00fe00fc001841323da1c2437b80391c0500fe75b8d55105600fa001ceb7017a02e4016839d0902000c24e8e46800703840a3810f2602000c390926b243e3cbc1358ef880ff0ee41d883b71e7e3cdc79e84910b0d013603f807b054a01340d98eb6809b00dc15287c71e764dbc6aa81f3033e391c1ef9364806f00dc025c5991d6d00de0578f39009a007c0f9814701523554877803701ce012c0e08f3a8097020c03d81f3003e3ce402580af1d0202a46aa90ef01d6368415293be81d7039c01b8147024a03ac79d4125875600fa075c04d054a117420991ed0e121bdc3d083a91e7a11f479b40a980960a9426b804b015102be0ca804b00f6482405781851d6d02be723801f0602066c4958e03015e462a033c19f1b41012e79c804d003e07cc0928d55006e019c75b818b1c8e04f40258f3b01d60eac83c86eb030a1c843828e812736043c6d085e3031a3cd2025c01f00ce3adc0c58e47027a04946aa83e31e720ff479b804b01be063c6d04067824a35541f18f39003e07cc0a380e700ce3cec1fe876f1e6d019e79c804d0756019c29a8e810e0a072c9ba83b5833236820e5c1990a8d04961f18f39003e10142058f3b1e6e072c0928eb683973ce400f818b1c8e04f4025818f0ead05060c78546824b051c077804b83e61dba00fcf2b0b323adc1da8f3b01de086c00f812500f6020c03f88291e16012c0f98141241214bc74041419e56084c10d801f1e7e0504205950282833cac10d801f024a084c77c803b00f6020c03f88291e16012c2cc8eb7076a3cec07781f302821bcc39d81ca876b007c04182a5247a3cac109821b003e0ed45948f37024a3cfc03d808300fe20a478582a5082611941f184931e720d9489d9344892701ec1528fda876b0a9496e41259e7e0a941dc83b51e764b7479b401f9e56166475b82131df200ec03d808300fe20a4785804b04363cfc6aa801f024a06840cd81a31c8e3a046d0849307720eec1da83af1e763cf479b91fd1e71124e07381f300f6020c15286eb26ca019c3828f3b07c64dd4209845c824b3adc09d81a11c8d007e2cc8eb71aaa084c77c803b00f6020c03f88291e1606dc10d81f31e6a007c6d08125033e391a092c599024a3ada0efc1991d01049609d8d5501ce380c05784930355007e0738f0b00963cfc044828b269e1c243a3926d03be0bec2a181251c8e007c79e81492999166615292d2813b0a9491f809c8b2b3ba48a28da10eae104c8f645398236512a292d2151c051286211914489271ccc38892148907065472343df876e0eac1d88f3d1e723cdc21a8491228905060a08e028713042c90f92d885cf238c71142db82ba22c424486250c5a41449f885a70b42529a14bc3530cb2122482893f10b4e16843b8832284df05749754259988a4b1c34a42118c121b4a0becfc503724014a2d4105821e0bec096403f8112011c0738037007e42fa07ecd9d05f2360a02bc0fd00ae04120a5c46d090504de272821e8203138c26d8101026e136c5a14137972e4c544dd86c31036411ca7d8b248203136c2728b5a81ef3efc8d68a2a81e30cfc7e182212a260c84828950681b754ac7674095830650e2022c6d527dd006e0c88185231e06f44728095008a087c271801b239629bc8c7878f01e1006e0c88185231e06f4022821f09c60254472818b031e) (ReplayFast.packedGroup 6 0x43404d802700aa013c27486e1068e2b242dd80518b8a10e2012c10f021a014437086b500d201b4167810d123600947e3809b004e0154029804f015e04a40e240af907601ac034806d00de22bc3dc4051824a043c086806b00d2013c028806d00de246c370834b115e0694057812d27d20412096c10d0136009c02a8053009e04a60c984e8824b043c086806b00d201b4037891b06c2044e45794ac821f0434035806903661b1c365883b013604340d8802700d601a40298025009e0144036806f28ea22bc062842122c63f1c16481c508ee298c0ee826109da15ec75288791c5d043641d810d04d206f40cd84fb2941043641d8269037a042627d91c48137136c386809a820b20ec0e485070c8d026e27286e31076002c48d809b107601ac034806d00de22bc220409b80d601b42b54027804e042404d802700d201bc26c84d308bd026e41d809b004e0424275828d0a1e5282013c10d107601ac034806d00de118c08284e7004e25b445e896b067e22bc49d810f02ba1b042cd9072804f01a40378463020a139c01389710bde230c41d84e3126622d44a04027820a22cc41d833f020a1734013802502ca043e034806f08c6026c21d883b295a138c0d3865103610416034806f08c6139c034809b00a6013c03686e122c60b3c15180010632220c448409b8336026c282891b013713e4012883b2646041404d8646821b09a441d4105820a20ec0de810989aa05fa078c15d01e104161ae8359234e10ec47f88ed1132218c44186590ba203aa07ec3fb0a3103ce0358069058903ae2f787e281af390c78e84871e41032e7db86bc818b0d6c06240bd85f649049a740b989ce2332004c8ed017a02e446e844300aa3e1c027800900d201b4272835f00860b3400088891f1903160c3867b08ad02f6027800900aa01449558e588173013c004805500a63c7420a8f1e815f179c350806900da02b41b082cd208502b6114827504f60a6c02b40ab8d124942054c5f129ad027632e854a8123198436a86928117198436a868e810f0b1c5de80008107270c1858b7280ff1fec0338a6880eb26cc4e189b7049226e2033c98704aa0ac451087fa80c3214c18e405f867e52cc93b405d84420cf440a831a80b7291c00e404d8bc2504a01fc26d246a1a3a01dc7bb103e0a642634037815a3b3a00fc40700b500761638000801f12e4021400da1fe0002004c83b1af600246d5806b00de01b4034800d2ad605d40b78d951b1a060c8b188ae801301ac037806d00d20034ab5823d0012368c0298d9d00a2360c17282651af6366400081b7001e485490387e6801f014c6ce800d0012368c1728d99036e01446c18d7b0272042c035806f00da01a4ab58265000208f401280b9001e36544f984eb1f9a1f9c146873909025312007c0531b3a00340288d831af604e4035806f00da01a4ab58265000208f405581671b62066c6c6400d9a0635ec41d817302da0032004cd7b00a2360c004805301fa257c09e8d9d03f20c1a006cd95030a3632004c0511b0601546da84871b7212040298d9d00d601bc00680090eca003c33784f70989002602a8db51b6e0eac029805101fa20946c184871b7236740fc813d00b2002483c8d950a06228c22688a8801b014c0288d8300aa36d42438db90902367403584ff100619bc00787610e2225bc6bd40038a9a10cc91a4001803e36840ef801f1b42007479d800d1d6e00ec6aa80e700061bfc0008f3d006e391c09d82a5021e05a404583e30f8e3ce402e9320803b00ec00186ff00023cf401b8e47003e36840068eb7003a3a043a284510902121c7748f388077000479e800d1d6e00fc79d84ed007500fe00f8da1007e12040008f3d006e391c2438f391dd23cdc00186fd054a1f1c9cc804b87c60d8c06b403b854a00ec01fc01f1b424dbc0008f3d001a3adc01b8e47003a3a0422884051e75007600f83b48007007c6d0800301221ccc0008f3d001a3adc01b8e4702764c8c79d80ef09da06ba001c733001a3adc00f8da11aaa039c00181991055000e0068eb7006e391c09d81aa8003003475b80371c8e04ec00f8da10332007439980011aaa20ac7fb4001803e36840068eb700023cec0d180371c8e0664740810f0276007438e812d1256055c79a81051e160f7c0778049000603cc4e7885d104e0f1c79f8f37007a1bcc1008ef902fa4e2200ec711003e36840068eb703323a049248e028003003475b80371c8e007c6d080030002055c7018f2b021600fc79a892b003a1c8c38e871b0ece1c4439886c500ea54d477c8f2f2082355201fc01f0346368201bc067003f007c7408e03032a391c0858037001a3adc07094f68077120410f4037803e3a04241800d1d6e0a9465380371e5600ec79e8e0302ea3cbc005868d0d0a11dc298403b803e3a040068eb7117e4f3c79d813b054a13b41db81b1090212bc3d4871b0ff2380a01bc01f1d0200dc70180ff266900de1808129033624aa00fc15b001a3adc0708e030f12007c38887330489007e701800d24923ada006c18b1c8e064479a801f1e160bec00687090e3e4cd4701400d8316391c0c781851d02064479a800d003e3c2c01b8f3d1b420a2c04682a50ee6032c06e8757082654dc79d403785f636841458481027e121c0828f390e461c843a1870b0ee6017c3ab81e31e76150c9f2401f801a)))) (q (q (q (ReplayFast.packedGroup 6 0x3a3a0dac0392635062607780e51d8e063c6d541179d1e045c70a417183122e2c0b84189a79214f20b8ce151d8e03b40898e4f021604e49bf416f83d23c520b3cf691fe23c520a1c4a11eb503b607380ed1ac5045e91f81e08227062c0ca8e8f1d8e044c49e8e1480fb3d140ff807d1df5044e070819f1b5503b666180ef01da03847b28f2f1b564dbc9a085e907ea095c200829123c503de02a945e80fb3d1466181f90406081c78a8f2f00fa3da205fc167022619f422992ce80fb4e3c25d404d84c614dca88403ba2160e1c01d863908fe18ec35284d524520d34174403b89aa17841c392bb22163e8c1eb803b010201e40e785970282130c55f816d06260134303832504720d32026c03b010201e488585e1070e4aec2cb8141098623c426a84cf0dc100ee1c385e122164aec0829477268213542678fa307ae073c07b82e505c2013403e83a7079e0f0c486858d22ba4ea410c93dd087200ec19a860715a61b6c10f9239000202fc22090f9130215dc18c843f056606844ac8a10809b0e1c2f0910b25760414a3b804f016205b4346804c820b0f3422c804e81ef3e8c0e784d50bc20e1c95d84cf22160f5ca3b934101ee04348c08105078616348ae821909ce2afc9ee803b0db60c4c0c8800100160c644c040f7870e1784a3b93411f46073c26a92bb099e442c1eb80f700fa0e9c1e783c30b1a457410c8143157e4f7421c803b017e0c4c3038ad300161b6c4c080010f2e284421f40f7870e1784a3b93411f46073c26a92bb2216013cab680b102da014c02692d70d0e1a047e2811709fa10840638ab1000103ae1b4842507fe4e2c2aa81bf083a0c92053c17102d634f204dc16f02d605d46e94067811e05742a983d3014e0cec5078067177a50041aa826c80cf023c053833b145e283c18a80c706720f8c04d80f70daa1b5c49284e500cd029e04780eb057e06242f985ef014e17c4536887704a9062604780eb057e299c2fe85ff177a139c59540eb87a6057415c8553145e0874507409b844a17cc1e9815d0d3e52143b687df1429023e50289c0811304fc11485e907f209d405a81d1009d00f6a8086e7291900ee82b929f0135008e15281b50076008c26889bb07c6139403a40238076270c1528189007608041b689b5137603ac4da89bb0ffe1fac7cb920110b6173c1e8836d0fda1e441f687f50dde1e6482385f10c6e0ddc01e85730a3a21d420c84f3095a02244f4906509960924235808f004503ae1e885f10b9e27f4425884f0c9a48041ca8865103e03ac25584ad01da1e4c3cf87b30eaa105c945837d0afe44ba0c4c1890076270a0c4c6b506da0f8c152845b03c60f8c22d836d1376339c67589b5138e48040c4881e83c726ec19c8b07112a129c0e9418987a217c42e787930f3e1ecc3db83ed21e60624054403b8076030e15289ba807707d44da83d10be20db401d89bd0186271c1f4828c818713ac36a86b9160e022c2b18583137e549c0e9403b89d607d44da83d10be20db42e7803b0daa1ae4583808b0ac626e434e80c30f761e4c3cf87b307da43cc30b81892909030e27283ea807707d44da83d10be20db44e381e3134e00ec1108225044e030c11f8317119d00ee34d9485007626e2061c9c707a2173c4d380c30442089c146823f87a2173c3c987b307da4a2c94b80a883c71a6c28e83d10be2173c14687930f6652140f183ed01520d24120897483c708fc4ba83d10be21e7c3d981e31f96260211fc5cf0532264c32c906301d6207c12087931f6907d64da836d0b9e0f8c2f385df12ea26f428e8277138e0a9422d82990d661adc7b2823f03ea264a14cc775051b207c831899284fb15044d342778daa179c13b81c1140a000213bc1c1058d09b6314861d0c4618aca2141938662064a132c347284d092e1c081ae84931a741ea858e84471b84043421388e20b7418e410984260ba205cc34701721a848c791c502120d74111424580ea2702115c4e7138d088e12d86e2841b1eec40f903d0991072e0e5803a8413111c07542018dc63efa079c0b301e505be732816f1bc107d632c80ea80d301a4a5841ef993602a20f1c7b30f26173c1f68619014a0abc8d2408f811e0894111824a83bf4fbc27d86e283970f4c22383e8838b1fec00e41c18daa22120dec3b707763e120dbc055072506d61f184d680c305248d94009801201820d7c009045506ae004857c8327002413b418d80120c320c3c0090919035600480d482ff00241c7417d80122dea0b6c009160505a6004856682cf00242af415580121cda0a3c009096d0506004837a827f0024439413d8012274209dc0090e5d04be0048478825b00242844129801215c2092c0092721044e0048580821f0024429410d801210b2082c00904f903ce0048846818b002442240b98012210a057c00920f9026e0048840810b0024239406f80120dc2036c009106501ae00487f280d300244184055801220ba029c009059500d60048034809f00240424027804e29dc55c40278ed238ca012ce5d1c7213b472d400981e6013c0358025021a009c00480b8809f013c03580af06c1013e0358025021a026c013806900aa014c027806d06be13a40c9854512620b3a035c0af00d601a4036806f022502be8d3806d00d202bc1648025038a0002057c10d0136014c062857909d1009601282d5021e) (ReplayFast.packedGroup 6 0x10419041e181d60002084c2d70211055e0ab868d1319072e16f831c838f019426b41bf8ff62ef42ad80ea82d70f4c2f781ca81b73d5c765816b1d25029e73280a701b506f60e48405104506e6744940d1abd06d619d886c835b123c736828b1b0d007e305801e832f0d9c849418994da53fc533417986ba3fca0b8c51b020648e4174416f83ae0bb2084c1cd05d901ce08480728277171411c82370275059e10b87d682bf0d34009415984fa271a071cb5701c6056409b851e82b32d0c05c815b026e2d6c1a3898515521354a138b1914c20f4c1ab907481c72d5c5ac8645026e2d6c3268b4301c6056c7cd40e396ae04dc28f8b5901c6517453040e396b61914554906110361bb44dd94bf22ce28a44358b5080c317341ea85f112f2110c05493310832105c27784f3040a038c1d7806082a71ec43d587410e2224140e34143846a13d414f82a882732c3436c81790025049e2478e78811b06b4060808c8047008c4d941238db6004a032c9b90272019418a89190246133c26a814b024e1b94047880723720ce40ad8143101241b497589b6828746fc8e7897c824f019418a8919024619842108467018a049c13f808f02860ce4365832e8287019409186610842119c4ba85db251e04c627389b4824f2604a3891b90672056c2649051102604c2032c065099e26ec26a8127141a050c4db81531416139c4ed888b140d054e03284d5024e28340a189b7136225fc11084e713b64cc43dd8a0707aa1a742b785f1290a262c4fd91591405050e26a812700ca13945064127824e139409cc065138d049e09384d5136e11a409c880920da41944da4139818e04c68e7928712f5049e115806580ca048c35d812702260c22093c123132626e44de86590c92459c8ab825110123e5c35e81e509c62782032c12300ca268c12189a080cb048c032897d048625ea032c12300ca2604830881f10361ecc3769167232a19144fc910b0ac61d3c5b640659372019409185db024e270c32c81230c8a3e6c0ad945c824f26bc4d5916b209a26dc27189a8824713544e2406589aa01944f3897f024604c4093881b1f4a4fd44d2413189aa0194182412389aa0c540634065862a135403280c7022f0d4c169865907c9019608b831509aa26644ca80650242138c4db41218cae11a48a988090d5e166c2ce9132822f135408b8999062a019419441178bf6243c4ba4113a2b200ea085c6610d1d0036163800c81ff1584a01855c81df025c029408f858e023c000407195d60e445b8406580ca01c2076c69f0cbd03ae12a8b3a81cb1a9412d40df86a617e204dc09b12d100e601c8576803f118400f40bd854a135a050c3d9251102361d681bc80fb1a941094077867e0fc2027c4c10986013a038c991134a0cf44b9406580ca0cfc50c406594260d0454f404d814224a2025c7e9009637d417c8dc280970bdc17a8dbe807300e419f833b148500e650f8341161d0086087839e8027004c01080ed1d8d008600980dd1986063c6d580e501be038c7b28d631e5e1414010923100ed0086294849504ae0cca009c1131c9e38540858139024600447b381131c9e012c2438f5f0902004c7b283b71c2a04e401c804919861c5483c80211e8a0e240fc8203040e3bec78a8f2f1ed206e42aa8a85000601347ca828f064900860898e4f0092385401c813900223d9c0098f65076e1c5483c804b090e3d7c240802121f213acac08001040a07dc0b3404b80223d9c0898e4f1c2a042c025870f0e3601c2025c1131c9e25bc70a40138226393c70a810b0272004c763853d26fd004e01084eb00262bf47af40138026008427580111ece044c7278e15021604e402483ad090e06d4032810300fa3d6c22d83e302b1004e025811300223d9c72784231ebe121c2098dab1c2a004c0088f67075a108c7af407d878a01f2025c0210022012c7af80bd011901f60f9807d02a6013a05ec0111ece044c7278487031e019670a81131c9e14f42b4404b804238540898e4f00ca15a4032843509d600447b381131c9e3854085813909023ba47ad81210e2a1dfc04680f9077e4e64025845c80cb0044032808d831e43e2032c53d033214141df81168043019401084810b51019601080111ece044c7278e15021643240088f670226393c70a810b02720edc1d983bb075a3d947ad8f691ebe14f40bf8f4500ca03fc09840658226393c66182f901d63c52010c0210226393c2b48e14804300447b381131c9e38540858139009212042438f5f02421c5401093471292050c7b240218226393c70a810b0272048438c878d00223d9c03284b300423b1c8c5866f03e60c0c8bd8f448043044c7278e1502163ef2008c4f7004206140b88f651d8e03bc0108011033211f46d58f5b0226393c70a81390092066c7ac896312de1c3c38a87050e364e7c05e81f302dd00860b88f651c2a3a3c0108ec701de24f2010ce8f02e23d9470a80210ea20782010ce8f0226393c70a810b027204848c5870f0e0a1c9c0c781911b563d64046802106a2057a010c0e50ee50046010827f02e23d9470a81131c9e065c7478189031e36ac0088772832f0614010c27f02e23d940898e4f1c2a042c09c8cc31d8e03bc49e8e8f037e36ac9bf81970126066ca03896f02ca0444387811b027a1c140ab8685004215d47af41bf9c2a3b1c077893d0332)) (q (ReplayFast.packedGroup 6 0xb419681a901921844221844b231236a2064c6b5104600b2034c02d00421fec0ae80478a9e286a01ec12b002a00b40109341014a144406480c30d6a00f40238069026203bc272833b00862754744413184fe1ad401682a50dc604cc16d82970aae0d3c0988aa4826714ac0168021146a23e447e81328263199435082a3125e069434a89d709321274293914911ed01a635a803d0186008450d85d101aa2bc42f7820d00d21e4c308945515b9011e01e80c30ac6011c0348af101ab070427384e515da2b844458ae280d3008450d85d10bde155c1068ae30f6652ac06a404784fe00b401080690a5600b415282b506763a246c4844313aa011c34381310dc6139c464403d818614ac0168021007a283c528887d110204ce15a833b026100f606180210562286c077803d146903260168021002a4d04288852b02560a946c68e9b117604cc492844301922d14158828909ce286c16d8a3482673a6c3078d8d0a5600b401082a504fe03245148ae7026e0cec5ad94a91551032674d8e6b005a1a0c0d4844301921c243b18441005a0a94005866f0d1a4674562412b802a00b40109341054a1fec51388d711a62d0c57286ab04fe0ad415b851102621ad47358d8d02563a6a098ce631d123624095c1a90886112c8f240df81be2d3a04dc021146a295455a406780421fec033885e802b005404d4101843a00b2034c0ef00d228d2077c021144e28bc36a84e71462288c44584e51449005600a802c81bf52ec55340db8f962b7206ac4e315c1030e0168021054a04dc5148ae716aa2d0c5ad833b02ba037c55440ad80422b6a053c2a509d101d635080748137191c01640758cca43ac23681ca80d30a5c50a402d805a00844ba402d80d200b44db84e5138d01a64e08201018626e44c99063103e1e4c32c85ef0ba21a6c1e9816b088e0824a2a89bd04825212032c2c703c100b626a8065138e26e401689b307a644cc2fe898104ca0562032c069054a26ec24080210daa2704032807480d30a944dc802d069e26ec0349093137e196c04d89c3094e0e34098409b869e52844d381c1124d01a6016834f2942056202bc41b0f4e19c2022c021283100b64dc89c109aa008c4d9909720a212241154021805a066c8b1804500ae0084016806915c6056c52e8b4110022a92034c04500ae00b40ad80690136297c5a78801154d026e5728069805a056c2348057008a07ac3d78ab5005a056c23487af25d641444108057008a06243df9013005a056c02287df15e1015e114802d008a00842f382a5069613a40cd94b127f20f7476b8193005a44541148045026600842f382a50d4213a40cd860b27f222ac289402d89aa00b4080802d0266179c350834b27de08648ad805704f209cc117812b00a6081202bc2a525a648c4099810d062207d2016c02d008a00842f382a50d420d2c9f7943900ae00541b080ad039a13a40d0806929620b64077811c80af4fbca1c834b02a6011401082a509d2087c02b81a511d210ac0f580db014e13549b74057808a008415284e928724fbc1a586a1033e005404d81eb0c16015ca68402da87204cc9f7834b054a011401085e70d4213549ff81f50cfe053c016847108f60354274402d8d4204cc9f781f5004219fc0a78311061e0d2c2f384d527fe50e402282a5040a0fdc16c802d09d204fc0d2402d8d4204cc1a593ef040a054c2f3953d04f600b4114922111c10356022806906c203540d241538266054c9f7868b03e9054e26a8045026600842f382a527de0d2c9ff83432872190416c84c3026a00549b78bd710460694113813f80d20d82022c04502670a9409989bb09aa0084122413389aa06ac9b78133027e179c1a593ff27de0084350815303be069436386c9080e1484029807923fe0c720d5c13327de00540a9d1a727de179c0ef86c70d92143209fc2a525e64fba099c4d502030d2c00d409786ba45ba046c6a10cca0c72016d3ef069609cc00a812a8057135400d402180424fbc152892080431a84332802b02020234016802106d64b5a016c5c50cca0d2c2f386a1005a025c1ed827b08da12e423a83f728a64d441494101a872058c0d540d382022b9a015c03300560082046c4e30119030623686650526030400d8a411045023611b866527de1b541a584810bce0a9435084d508b64ffc23684b908ea034c0f58361011a4fb4a29913905de074414981330c1a28da046cf6d0cde08f4344830f07ee46447b781e91c2e3bf404681fb028a054c25840d38d420a9426a8475097211b41a585e727fe4fbc22d8665046e1b5411491a11222096411c868906220fdc14994310eb209d40568ffd01a63fec09f8ad310460e9c0ac8f6f1d92385c6d68e9103f60384394423989720d2c9f6945304720f2496b4239a0fe164c0e893ca826719bc24082a528a6219c89c85890266253491e88a082673d5470b8f471e2e05d40998ec90316394211bc4d5044f0a943c7421d854a002a10cc34b054a5604433421785be1692109c6d50cc22472053c99b09da029a103c6350d0a0ba2102c52705d101ce16c85df0d6e01cc0b7420395c2296c1a88aa2835b0c7c5a74127835a049a0fcc44303f1080626a89b283ff01fc00041f987aa14ca0fbd4b90faa079c42b41f58696219a0f2c65b0719078e27d86e482bf031c0af40418d5a1abc30f86210b3e) (ReplayFast.packedGroup 6 0x4075812122ae0d043248a23022628aa00dc0150dc2088c16381c524f6078200ac0150172066c00d8015068e0a94a508ff30dc60314072401b802a0d1c00d85b3018a1ae43638420803700541a38178802b00540c8801b005a0a9400a92d300424de401584e5030a007c03884f11cf1007e01b801b005a0a9400a92d300424de401584e50186138c0c2801f007a2cc45a7844302ba39fa01ec037003600b4152801525a600849bc802b09ca030c271801f008a3cc416d949e806f005401584e50186138c0d38aeb15c22b940318af0803700ac15280d3002a00ac15284e50036063c969802126f21a8401b82a3007a091a01bc037002a00ac01684e50036138c0108bbd0ff60b6c2448a5120a20144046846720ca2b82028c01500560a9401684e5003619940c7818525a648c416b81e900a212e40c380fb092d014601682a525a600849bc81270d6a274c143403d8056005415284e5003619940c7803d25a600849bc86a10546079c1268235010a00241cc84b90e4900de01e801500560a94272801b0cca063c969802126f21a840f582a3006e01440f3824d046a0214046800905b20e640fb86870e490146152801525a600849bc818f054600ac272801b0d42091a01bc02d054a0054969802126f2063c01584e5003607ac15181d9035a483c33284e324621a8425c81870d7214fc87582170d1e072c172856308ce00dca2080d10bd60144578815d09921efc809809a80a3011457486550a92407440e87e5122501160d68015034e0de4031807080370a9400d403d8316005201bc085019e07a2015c0150042067400a802d0322061401b80e90d6a00aa01bc015054a00dc0c8848b09d2063c00f92d300424de435081eb0c160a8c44f88b90552050c46a82310ab20e5c0298008806f00b41528015001600aa00dc6e3054a00b400590b50035007e01682a5002a48c4472894d09ce007c371800b2169007e1528015246225342718015054a00b40819239004248c44a684e7171610ec9699379034e087c00f8037154e13cc3e286ef09120d3c0f588d51272145419c886d152d00de00f8659054a0054918894d09ce087c21d81a709e61f0c3778f9709121f94038401f854a0054918894d09ce087c21d81a715e22d3c016802109e61f140da8a34802b007c27380ad054a00f400a801f09ce1b540cd84e52126084c01b84a3160e2cec5958b4903ca2d9201bc015005a00f40cd801f03821b5433086d30b561a8408d8165013200841638539020e024404583110252142c39f801f09ce089a00fc01500422b3c033803d002a044488a86a1006e01a405380d90c1601440cd8075008a01cc03d8029013e007c0be93f90d664b141d0407b80ea01cc00a80d9007a044488a86a102ca04f408d866300fd01d6305803d002a044435089071172059409e849b0d7101ce01089dd2829014600a84770d4200b4088803d006e081c0048069003e1acc560403780ce00f400a911500420a9435086b7006e11dc0398051079601d4056860b0a26001434082eb09aa11f4232807b27c102b615288ac80eb1a8434281ca80a3019c01b801502221adc01e847700e601d4a4e86b50d42014405686850a6102b635a888705d63f1405388fb033617149fc4051802a00f43508681023601440b24073802a056c0168021058e07ac1b081bf03b9014615286a1003e13a201bc6b50d6e019c061803d002a044488a8021054a085c0398199033613a401b81eb00ea182c03f869705d6083ca52938500a22b4203fc60b061e4b1c46a82ad008a17141d088fa80e700540cd807280eb00f400a86a10cc60b02039c03d0d6a1adc033801500420a9435080750cc601cc24f819909d2107c192823b00fe1a5c05f94a480ff00841878c7f223901ce03382a500e501d635b8015054a1a842898073885213a2033c03d00ce1ad403a406789aa138c03386a1005a005401e86650a720a94113845b08ea03041418fbe80d3278c0164067897200f601682a5001600840348073007a0b1c30480150d421acc03f403d805a0054033850109aa00f203fc6c70a2500f6039801500d2139c152813702b61a8403f803d16da139405682a508b60084016878f0ff6217c07581b9088a164203fc06909ca0a9400a802100d204dc03986a100fe02b630480ad02ca1b1c08d4073802a008403482a5026e445435c90b51f7e16ac272807302ca004c01e819b0da618d40b7816703fe02b61af890680d30054033802d054a1b8c56040678222008404993a923c204f200ac01500ce00b401081c913ba1122033c015005a1ad40568646802b005400086b5005a00544c7403d805a0084575833b145d005600a803d005a2bac01084f12682144403484d500cd01a6295802d00420a94517833b11ce23ac5aa8b4904fe01a47358e9b0d06004c0d4800b016e19bc0e084b91d3e2dc40ab829721563a12034c27f054a239c4758b55005a1ad47448e6313aa06a405b8e8d0d0e0f3c371947509ca24d201ec02d002a0a9401e80690192057457380d515e217bc06f834f01b61b0a06fc02109aa07c2064c021002a00b4288803d00d24d045138ae50d56032400981010382037a064c021054a289c2e882b5005a1aac5a188d311ae03242b180ef0382139c2728b4b16462ccc253887481df00b401086ab01be289a064c6b50a56))) (q (q (ReplayFast.packedGroup 6 0x44c91a807d070e04ec16a832f099e0462018c6a500e2442c2f0808d0b0a00c42a88fed0a9a10840628324806302340388b6d1f46073c7d4910b0ac60e1c2f08045015a035c018802923e204f4267815681af01142f08fa3070e442c2b180711f52073c5b6808d015a0b5409d812f02c60cd2056c6a50672033c056805502760c943008605010e07148b58064815b01f48f8864b09461fda046c07105aa3e8c0e78fa9221608541c38597153a00ec1e683c323e203dc09d812f0126133c08c833680e33e8c8858215070e01c435282d50cee11d404640a78d92031a038c38725ae01c47d1910b042a0e1c046c90d0b2d01c60388fa31f52133c23683870bc219ac29d84fd0072139409140719f5200e42678fa9002a1a8c038800b024501c61c392d6807f015c82c40338066139433086d30c0e2c8401f8043167500fe01984e5167600cc2728661054a2cd403485cd1666012c3f6887f0d1d00ce019866109ca1b4c3038043094600fc59581e5169100fe84984e5055600ce01986610d2600fc27286d30b7616ac10890930d461f440a7808d00e2000414280d680e31a3c349821b2442405c163907f22ea075423d81cb04f500ce01f84e50cc21b4c303821121264bb41d283a3246a00cc34b941f24421c0201fc4e50cc21b4c303821121260a940ac8043007e2a2453a810b101a1f648239331150100fe01f8661042213940ac804321261a3c2b18a65088614cc46c880c807f1984108807109ca056402186d30c0e424c351803f0d26080c0a7808da2263daa038c4e502b2010c33086d30c0e17ac2dd8211014e110c0388a730b9a042c04687ed0c2a198436986070422458c5a2408d811a01c2053c4e502b2010c33086d30c0e17ac2dd82112126029c2e680ad14e6042c30987ed011b023419c8ff28217158c08540ada2a217344bc87ef0fda407402582a6814f029c03880ad07aa454429941598cc20844533414d83920202087c11309d103fe449856c81e72cec5958b5516ca2d2437c8b1c81df231c19140ed8b4a0f3c44340678842030a025d0470dda447c8324041a0120102013c0cf0cde1b2436582a500ae056c35185b30b9203b4320832f067202f40c2801507c6100c2f0840f11ea00f41cf846f24ea03642b1940f1fde139c0d8819501fe03bc0138a1500ce247c5254027809629ec013817310321592077c2c700f622941308a63029a13b401380ee81db015c21040db818a1082040c081136d02662f4915b01e600d2040c081138e02444d389b908d22704a4b87c9103a26cc04c8fa9137a147432480ed1325026604089b9138e024401681208103139c4da84e7012227042e680231372026415e8649005a3ea44de4079810201e425e818c81131a4c1888229030e0b0c05a8089017f0b9410540b78282039204dc66302d21a4204cc5cd254a074a04bc0cf0025023682386ed06fd01fe16c82d7021e0da4097407b84aa03443fd928d25d5015e15280218cd2087c06d866700ae008403d899f09ce26640f2899480f7015c0108153142a198400580db0cce139c0468341017e02dc0f2807e8043015c0a98a1501b6198425389a300f60d04010880920da2b2c253933109ce2aea046c6c70025022e067805a80af1b3c02b91630d8e198431a805b28e2002c00a40578d8e1b3c02b80db0cce19848b180150016004c1a08a2d04e228ba02bc4e70d9e1b3406d86670cc2057404b800b0656057c04d808d0132022c1ea8056812f1b1c31a809702b1057e005809b011a0264045898108aa4064338415d8d8e1b3c31a91b9066e08b400e4159a8e200720a9c35d22c5036e33480db09be2cd206dc0db0cd2198459e866716722a940a98a5d02862cea0a9c4eb0cc219a431a9471001626da0a1c1db0c9d036e334806880cb033c032409585b20472031c09522c50076068801c807b1a24345867f09f604ac0cd80db0d9200dc27286a30332056c187910b043e050c0a9833903960b9416f80c30656119c0b180530386076401e85cb00c64a1c40888090fba1ecc83684c916662c8c80d80a9168e0abc12687fa80c7018c264802a80c700f42e587bb0fba1ecc0348073015217c480d80d124ba021201ec159233e018c2eb803c82b301145a48b3b057a2caa0a9c14312c6075c7d882ed0812144a0a1d1630bd2144a09fc443040504ce01b847108de17a40d7832482634ab401b4015802a071a095c015177d048e00a8122825300540cb4127802a088a041c0150105041e00a82688203005442440ef802a24b2075c015118100e600a803881d3005421b40e5802a1d7a06fc015162902f600a80bc81b700544f240d9802a1b7206ac01523bd034e00a936c81a3005487f40cf802a078a064c0150db5031e00a86e0818700541a640c1802a28ca05fc01515a902e600a8ab2816f005456640ad802a2a1a053c0151521027e00a8a6a813700545054099802a279a048c0151389023600a8a02811700544ed4085802a2da203fc015157901ee00a8ad880eb00545774073802a2cba038c01514f901a600a8b3e80cf005456b4063802a2eda028c01516ed011600a8b6e807b00545214037802a135a016c015018d00ae00a8b4c8043473c9438a16803f00540af401ba872517400d800d802a1b84006401b802a1a9416a84752872135ca2e81c700361b8411182c7038a) (ReplayFast.packedGroup 6 0x6440c7818b09ce253401993a700621b240298055026200e2013c047001e00dc01383fd0526013c174843b007a05c40de4027806e011c00a86a300ae0ba41768311061e0174013803d0d9202ac27381372216075c0dd8375281e218409f893e80bb013c0234057808e003c01b8641157e015c1779459042a145202bc047006e003c149807f07061904098830f0282013c01e84e7127e072409b80cd26f2110c1298b45129d013e00b8032809727cc072404588822b045c2813080331084a2e80190cc6489c3e887008047085c18e4021802200840408023008a0d648d3808e808b0244010808122c600844db8081002a271c011808f280e0ce409089b8804313942718020804704ac00a80cf09f626e433780230102269c4dd809102960b4417e805d12ea3ea44de916710222024409879f0f6641b437784e70089008e0958015010213840114047818e004a020c043018d00fe01c8055039a1d2201cc41104960c9201ac5b1242d009e36580c6802f009c00b803f00720d8401a812b05aa006435282c7069e021c00082b1142a4acc40d86ed008211d43da808a808313ac2d4808e806b0b1c1a780c7024e00044a8804100320ac450a86592566207440d87a50dda011c512916922ce1ed430f862112b6016c01a8a2d0cc6160c1c59146808f0b54352867708ea28b40a1808a80830b1c023800080730d64013803906b2005c27584db0b52269a01fc017007e0d6403a403f804e0034275803f0b52024201fc4db0019005e01383150072005c0138051007e08842e88017062a0d3c2f7802b09ba01cc1ea802d0c4d00fe0608017804e005a01cc0c7003d005e01c85ef069e005c50a8315005a045a01cc315003e031c08389c6806b4acc40e875b103e1f7432c875d03b6027430882ff090e232a013c0150d96007a00cc0191302027c8b18a0f0682004400a8a6d0bde291452f865920e5006600a8011069e00644c0809f05e6062200cca6d002b02f400a82a5006a00441ad8019160e00fc0678057004e054c033803d24e900d6119835b28c1009e00a86a5007e158c1ad8019067208cc30480570022056c291811b08ce06641568035025a01bc0134035854a079c27384e5026e00d4015807300d207e404240358b9a4a1c40888090f6641b42648b4329562c8a00ac4e7002a260401a8039054a298201cc01514be00442e68015110221f452d85f107aa110c025879b0f8a1fb420b841909de13cc054897909ca0eb4070814904be1e0452e4035802a027a013c02708ad006602b80390841005601a80630022006413f80d10b9a005427d8925006a069c1588a2709ce288c221804b20d100d600a86cb006a010400c4045906a20e403089b480830044158827f09ce13940ca918f0672458c00880d1144e289415d8a22806b006401a92bf2a1e0ce40ad827f09ca458c01dc01101a2173403d4035806a066402b80db28c100d600a947502c2058c01a805708de108200ec3f3006d006600e801509f60044273835d026e139402b842100320ce401cc0c51fe500662e685f30d5e0064404844320da2c8c59092eb02b6055200ec01509f604dc1ae84e700ae0044210916308ce01cc01580c120ca17440f74015802a0d740194015854a139413f815309ce00440458065002a007400085cd0c8a2d1495281c4806311c404a40218612024200ac02101d1004600a801109ca00c400880390cee27045b2804500760d048d38a2e80772db402291bf10123e5c8408b7080731034018c01116e211b43328421169201144e0825d0652138c59540119692011410f803109ce00e41ae88eb11ce2cec59593310f764144836879310261f0c8b38b5f00222c743c780f30bb2225ca6e8fb509e618040948339094a12a4073817720f650a4a1392bf03e607a201cc081008a09745a48b3b15d613c4020826e80632dc45a480451676455c090864916be270412e834105e1005608389c0802300c47d48039099e0054038910b0ac601140088113007500460188fa90072133c00a80712216158c0228011007700ec5d18b0b01e228f201dc04516da19148df880f10121e0c8369011174201dc582401180e2442c8ac9235002201c426790a6802300c403e801100763e8c8858215070e023423f80a107ee13f402780b1027902361c28fa900623e8c0e7805301620504061831280773e8c0e783870bc2142c07b811f05b211c408a811c8023133c7d4807d006201c488585e1079a101401d894d014e004405185130119028e351810e8023029c88583cd099e00ec23180f900e210141f980311f5200e403e8fa30b6e028c23b868709fa0042051c5bb1f46073c0b680a309d202b60cd86c90065029e88583cd099e00ec4a686a900e210147d480311f46073c10a85e10b2e200c55f816d0c72029c30084e8814f1184046c0c3029900ee202910b079a10ec2678fa9002a01f40188071070e3e8c2f081130076180c046847f245a055c05382e309fa26240648b62814f0ba400281bc811b3ea401d8603221610ec267801500fa00c42f086390a26030c189817f037901f60188fa9070e442c01c864b0ac6011426684a30d021fdc5b64031a2160e1c01888f300624564038910b1f52044c91a86a51f46073c1c385e100fa108402a813b064a023417284cf08ee029c9d9408d80624564038910b1f52)) (q (ReplayFast.packedGroup 5 0x140d1819f00661b2400380f912021a540e5801d0265001e3518037006217a40038a71086200fa003c5e9045206dc1c98375280a073414a8748800b001c10f80270d76031c2f7802b0946130c2608005087600dc27484590282026c47780ca800b00dc01584c108fa11dc00380270d76003c0cd84e907ae00b421980350cc6108403385e90502001405a80b6806b009c35d800709d210cc2f7800f067215b4a4e881b02221bb41958421068a4a1c342810f001a503c06c402d804e1aec00384e907ae031c0cc805915be128c10f85ef02b6003c19c866f12160dcc3a684390a8a23bc07f91710196206c052872d0126486c226844b0e560004004836f02f618443428a8f17563d4a015c007043e009c35d80c702b6003c19c802b0c66198c2668fd5005a04c40c2873f032a066422680350ce900b61fe80368057009c35d80c7001e085c003868f0d2600dc44d831100560414274402b800e009c35d80c70d26065400782e5042e1a3c44d8037043e056c19c802d064e00d40158183030248c44f9806d090a000410584b5007500ae0ad83391bd200ac71c4035834e0b9c012802b897e155c127802a805b33b454a818518e5001e01386bb018e003c332800700f243ac347821705ca0c3c01b884d08da43a423a801f255a445452083c907fa02bc2e18c2719e6320c5f3823d0112082c9c58ced01ba05140b992271d5a0edc3c34027804e13940078027018e01442e680070cca0ce43478563250e20443d98b5b29560fba013c02d00a200b400a800f0186139c0138075017201cc04f80d3044a03bc015402d805a003c01a834f002a030c2e683390d5e20247dd906d02b6139c01380391546460c57040398b9a4b445728aa700be297a01ac661001e00cc00a80c30d9214342f48036805b173400783390d5e2024836815b16824bac5a740278c121984351822906be066428982670551006e00a802c801f00d400781c9006e102c96b8027003600b4084804f0082110200dc0150035003e01a8027001e005416a8047006e102c01c8421040e11fa01cc0c51591003e01e8027005a00d401c8539001e011e063858a807b009c01a80390c6a18cc1038205008900e635180c718e605d46134035830a009c01a8017231e00b201ac03725a648c4084803905d20c4491c9581021a040c07a83f9006a170c02982050a5a04e201cc10925a648c401b82d900aa00e40928b8b050100e6084803705b2015431d85e9009e0a4c1fe807f070200e49d38099053a5462013c047004e003e00a81090cc200dc00785e9007a013c0e480ad0a19013e01b81310166014a01ec0370bd2003c3519231030a) (q (ReplayFast.packedGroup 4 0x1ba200bc003000e031c23b93b2801311b4001c0030012199418e85c30842001c0078037002e031c9188067009643ac03580be802f000c0048665063a001c00280c7153100260038009002e031c0028646802f00240018007000a031c00b92b521ce2e2c1f0890306dd005e0078007018e0024001800500320b9418895810366005c08183e10a5a00dc2e1820a8033000c17586970d26226c331801703aa48c42c94017802e001400780c3031e0062004c003000a003c00e80fb13e6002200ec003000e0014098801d05d6031c3428a99063900760038005001e09ac8208017034a054409a802f0052223408780ba80130bac135801722ba037a001c00f05be001c06390eb0c7618d4011869105aa030c16b82d9000a0024323803701fa000c0a34009801e0b7c00380c701da0b5406182e30c6a4b4c912806d17161d241408036800f003c00a8b07000e0024025864102610026003923109ce253400a800f01862c1c0028009006e063c9d340098cc21a8c004846f004e00da004c0c30cc21a8c00480370bd2007423d8410803b030c2f485b908e2014c01f958101d5001e00e84e5000e005400780c3160e19843518005006e4e9c07e802700a603ac0a794750c8d009e18e807f08fd007636486d10065001e00a800f0186139c58386610d46) (ReplayFast.packedGroup 3 0x8400882a50002002c0028191000600540008007019e020c00940078002025c00184e7001202e40038003000a0004067947325a604240c5812903da0132004c003002a0cfc570800101c61ed440986ef000a069c22184f2800f006c00140058002002c0678003002a1394021804480070004067800b000a007ca138002800b000400580cf0026469c06a808304860402001c0150dc6469c00681270486016a000c009043e000c3198639000e001400780c7006e005c172814f000248e40c884e908f6055400f83d70bd24602000c647081610143e7844f0c5e0004346844d1536255434180251d463bac6f4804903fa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30634 : (runProg 6 (evenMask 217) (s30634,get4 s30634 0) p30634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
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
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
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
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h79 h90 h91 h96 h106 h109 h110 h111 h120 h122
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30634 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3860,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z986 4),(R Z4895 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1963,Z6082,Z1963,Z1963⟩,⟨(R u117 Z2843 117),(R Z7113 u74 74),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z172 68),(R (R Z4203 u32 32) u96 96),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1131,(R Z5285 u109 109),Z1131,Z1131⟩,⟨Z2189,(R Z6398 u64 64),Z2189,Z2189⟩,⟨Z3086,(R Z7342 u64 64),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z377 68),Z4470,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1394,(R Z5538 u120 120),Z1394,Z1394⟩,⟨(R u111 Z2486 111),Z6725,(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3375,(R Z7556 u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z733 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u106 Z1743 106),Z5692,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2690,Z6910,Z2690,Z2690⟩,⟨Z3639,Z7810,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1032 53),(R (R Z5115 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2007,(R Z6150 u74 74),Z2007,Z2007⟩,⟨(R u57 Z2918 57),(R (R Z7162 u64 64) u74 74),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4342 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1175,(R (R (R Z5431 u32 32) u91 91) u96 96),Z1175,Z1175⟩,⟨Z2239,Z6470,Z2239,Z2239⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7399,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4540 u120 120),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1472,(R (R Z5599 u32 32) u96 96),Z1472,Z1472⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6753,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3427,(R Z7626 u64 64),Z3427,Z3427⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1815,(R (R Z5792 u109 109) u120 120),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z6981 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4014 u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,(R Z5183 u120 120),Z1079,Z1079⟩,⟨Z2036,(R Z6232 u64 64),Z2036,Z2036⟩,⟨(R u121 Z2944 121),Z7221,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z291,Z4414,Z291,Z291⟩,⟨Z1209,(R (R Z5473 u91 91) u109 109),Z1209,Z1209⟩,⟨(R u106 Z2282 106),(R Z6566 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7444,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4644 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1520,(R (R Z5624 u32 32) u96 96),Z1520,Z1520⟩,⟨(R Z2611 u122 122),Z6791,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3495,Z7688,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z4834 u32 32) u78 78) u96 96) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1853 68),Z5866,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2749 117),(R Z7042 u74 74),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4138 u32 32) u96 96),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1114,(R (R Z5240 u32 32) u96 96),Z1114,Z1114⟩,⟨(R Z2080 u120 120),Z6306,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z3026 121),Z7295,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4446 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u90 Z1316 90),(R (R Z5510 u32 32) u96 96),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u111 Z2444 111),(R Z6650 u64 64),(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7473 u64 64),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4693 u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R (R Z1601 u91 91) u96 96),(R (R Z5640 u32 32) u96 96),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2665,Z6846,Z2665,Z2665⟩,⟨Z3582,Z7754,Z3582,Z3582⟩⟩,⟨⟨Z941,(R (R Z4872 u78 78) u120 120),Z941,Z941⟩,⟨(R Z1919 u109 109),Z6010,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2785 117),(R Z7073 u74 74),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u68 Z999 68),(R (R Z4900 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u110 Z1967 110),(R Z6102 u74 74),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨(R u117 Z2847 117),(R Z7123 u74 74),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4220,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1137,Z5293,Z1137,Z1137⟩,⟨(R Z2210 u47 47),Z6410,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3096,Z7356,Z3096,Z3096⟩⟩,⟨⟨Z387,Z4489,Z387,Z387⟩,⟨(R Z1418 u26 26),(R (R Z5562 u109 109) u120 120),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u110 Z2491 110),(R Z6734 u74 74),(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3385,Z7576,Z3385,Z3385⟩⟩,⟨⟨(R u79 Z737 79),(R (R Z4776 u78 78) u109 109),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1761,(R Z5717 u109 109),Z1761,Z1761⟩,⟨Z2700,Z6922,Z2700,Z2700⟩,⟨Z3645,(R Z7832 u64 64),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3954,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1053 117),(R (R Z5120 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u111 Z2011 111),Z6170,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u57 Z2926 57),Z7179,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z249,(R (R Z4356 u91 91) u120 120),Z249,Z249⟩,⟨Z1179,(R (R (R Z5436 u32 32) u91 91) u96 96),Z1179,Z1179⟩,⟨Z2249,Z6494,Z2249,Z2249⟩,⟨(R (R Z3179 u46 46) u64 64),Z7414,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z493,Z4594,Z493,Z493⟩,⟨Z1479,(R (R Z5603 u32 32) u96 96),Z1479,Z1479⟩,⟨Z2560,Z6764,Z2560,Z2560⟩,⟨Z3446,Z7641,Z3446,Z3446⟩⟩,⟨⟨Z771,(R Z4815 u78 78),Z771,Z771⟩,⟨(R u4 Z1822 4),Z5838,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),Z6999,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3725⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4023 u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1093,(R Z5216 u91 91),Z1093,Z1093⟩,⟨Z2046,Z6250,Z2046,Z2046⟩,⟨(R u57 Z2951 57),Z7242,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z306 u15 15),(R (R Z4425 u32 32) u96 96),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1231 u120 120),(R (R (R Z5484 u91 91) u109 109) u120 120),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨(R (R Z2318 u46 46) u47 47),Z6578,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u111 Z3245 111),Z7455,(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨(R u4 Z564 4),Z4655,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1535,(R (R (R (R Z5628 u32 32) u96 96) u109 109) u120 120),Z1535,Z1535⟩,⟨Z2635,Z6813,Z2635,Z2635⟩,⟨Z3503,Z7700,Z3503,Z3503⟩⟩,⟨⟨Z887,(R Z4838 u78 78),Z887,Z887⟩,⟨(R u68 Z1860 68),Z5962,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2753,(R (R Z7052 u64 64) u74 74),Z2753,Z2753⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4154,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,(R (R Z5244 u32 32) u96 96),Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z6322,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3037 121),Z7305,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4454 u32 32) u96 96) u120 120),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R Z5516 u32 32) u96 96),(R (R u90 (R Z1337 u74 74) 90) u122 122),(R (R u90 (R Z1337 u74 74) 90) u122 122)⟩,⟨(R u111 (R Z2448 u109 109) 111),(R Z6670 u64 64),(R u111 (R Z2448 u109 109) 111),(R u111 (R Z2448 u109 109) 111)⟩,⟨Z3323,Z7481,Z3323,Z3323⟩⟩,⟨⟨Z654,(R Z4714 u120 120),Z654,Z654⟩,⟨(R u65 Z1689 65),(R (R Z5645 u32 32) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2670,(R Z6855 u64 64),Z2670,Z2670⟩,⟨Z3589,(R Z7768 u64 64),Z3589,Z3589⟩⟩,⟨⟨(R Z964 u91 91),(R (R Z4882 u78 78) u109 109),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1945 u46 46),(R Z6030 u74 74),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),(R (R Z7081 u64 64) u74 74),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3877,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1008 68),(R Z5069 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1973,(R Z6122 u74 74),Z1973,Z1973⟩,⟨Z2878,(R Z7131 u74 74),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z202 65),(R Z4240 u120 120),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,Z5305,Z1158,Z1158⟩,⟨(R u111 Z2220 111),Z6426,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R Z3100 u122 122),Z7364,(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u1 Z401 1),Z4506,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u90 Z1436 90),Z5585,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u110 Z2495 110),(R Z6738 u74 74),(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3413,(R Z7587 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R (R Z4799 u78 78) u91 91),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1788,Z5722,Z1788,Z1788⟩,⟨(R Z2714 u120 120),Z6934,(R Z2714 u120 120),(R Z2714 u120 120)⟩,⟨Z3672,(R Z7848 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3994 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1062 117),(R (R Z5124 u32 32) u96 96),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u111 Z2018 111),Z6186,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2936 121),Z7191,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z258,(R (R Z4370 u32 32) u96 96),Z258,Z258⟩,⟨Z1186,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1186,Z1186⟩,⟨(R Z2266 u42 42),Z6510,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R Z3183 u46 46),Z7425,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z517,Z4614,Z517,Z517⟩,⟨Z1496,(R (R Z5607 u32 32) u96 96),Z1496,Z1496⟩,⟨Z2583,Z6770,Z2583,Z2583⟩,⟨Z3469,Z7654,Z3469,Z3469⟩⟩,⟨⟨(R Z784 u32 32),(R Z4824 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1831 4),Z5854,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2740 117),(R Z7008 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3730⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4032 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1102,(R (R Z5222 u32 32) u96 96),Z1102,Z1102⟩,⟨Z2053,Z6270,Z2053,Z2053⟩,⟨(R u57 Z3002 57),Z7259,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4434 u32 32) u96 96),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1235,(R Z5493 u91 91),Z1235,Z1235⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6606,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨(R u111 Z3257 111),Z7461,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u68 Z581 68),Z4666,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1564,(R (R Z5632 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2647,Z6823,Z2647,Z2647⟩,⟨Z3540,(R Z7726 u64 64),Z3540,Z3540⟩⟩,⟨⟨(R u90 Z901 90),(R (R Z4845 u78 78) u120 120),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u53 Z1874 53),Z5978,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2757 53),(R Z7058 u74 74),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4174 u120 120),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,Z5251,Z1122,Z1122⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6346 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3066,Z7323,Z3066,Z3066⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4458 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1343,(R (R Z5520 u32 32) u96 96),Z1343,Z1343⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6686 u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3341,Z7495,Z3341,Z3341⟩⟩,⟨⟨Z660,Z4732,Z660,Z660⟩,⟨(R u65 Z1703 65),(R (R (R Z5649 u32 32) u96 96) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2675,(R Z6883 u64 64),Z2675,Z2675⟩,⟨Z3596,(R Z7786 u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z969 u91 91),(R Z4886 u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1950 u46 46),Z6046,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2809 53),(R Z7095 u74 74),(R u53 Z2809 53),(R u53 Z2809 53)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u68 Z1015 68),(R Z5100 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2001 u47 47),(R Z6138 u74 74),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R Z2883 u64 64),(R (R Z7144 u64 64) u74 74),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4320 u32 32) u91 91) u96 96),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1163,(R Z5424 u91 91),Z1163,Z1163⟩,⟨(R u111 Z2228 111),Z6450,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7376 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4526,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1450,(R (R Z5591 u32 32) u96 96),Z1450,Z1450⟩,⟨Z2499,(R Z6742 u74 74),Z2499,Z2499⟩,⟨Z3420,Z7600,Z3420,Z3420⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1805,Z5737,Z1805,Z1805⟩,⟨(R Z2718 u120 120),(R Z6958 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5161 u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2026,Z6210,Z2026,Z2026⟩,⟨(R u121 Z2940 121),(R Z7201 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z276 u78 78),Z4398,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1203 u32 32),(R (R Z5460 u91 91) u120 120),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2271 106),Z6538,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3206 u122 122),Z7435,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4634 u109 109) u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,(R (R Z5620 u32 32) u96 96),Z1500,Z1500⟩,⟨Z2602,Z6781,Z2602,Z2602⟩,⟨Z3488,(R Z7672 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),(R Z5859 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2744 117),(R Z7030 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4042 u78 78),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1107,(R (R Z5235 u32 32) u96 96),Z1107,Z1107⟩,⟨Z2060,(R Z6292 u64 64),Z2060,Z2060⟩,⟨(R u57 Z3012 57),(R Z7277 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u79 Z327 79),(R (R Z4441 u32 32) u96 96),(R u79 Z327 79),(R u79 Z327 79)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5506 u91 91),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u111 Z2432 111),(R Z6628 u64 64),(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3302,(R Z7467 u64 64),Z3302,Z3302⟩⟩,⟨⟨(R Z595 u74 74),Z4681,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨(R u79 Z1593 79),(R (R Z5636 u32 32) u96 96),(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨Z2659,Z6834,Z2659,Z2659⟩,⟨Z3550,(R Z7740 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z917,(R (R Z4855 u78 78) u120 120),Z917,Z917⟩,⟨(R u117 Z1903 117),Z5994,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2761 53),(R (R Z7067 u64 64) u74 74),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4196 u91 91),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,Z5263,Z1126,Z1126⟩,⟨(R u106 Z2164 106),Z6358,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3075 u64 64),Z7334,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4465 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1349,Z5533,Z1349,Z1349⟩,⟨(R u111 (R u110 Z2482 110) 111),Z6716,(R u111 (R u110 Z2482 110) 111),(R u111 (R u110 Z2482 110) 111)⟩,⟨Z3355,(R Z7511 u64 64),Z3355,Z3355⟩⟩,⟨⟨Z669,(R Z4757 u78 78),Z669,Z669⟩,⟨(R Z1734 u42 42),Z5657,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2680,(R Z6892 u74 74),Z2680,Z2680⟩,⟨Z3620,(R Z7802 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R u4 Z978 4),(R Z4891 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1957,Z6066,Z1957,Z1957⟩,⟨(R u53 Z2819 53),(R Z7107 u74 74),(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z987 4),(R Z4896 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u110 Z1964 110),Z6094,(R u110 Z1964 110),(R u110 Z1964 110)⟩,⟨(R u117 Z2844 117),(R (R Z7117 u64 64) u74 74),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4204 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R Z5287 u109 109),Z1132,Z1132⟩,⟨Z2191,(R Z6400 u64 64),Z2191,Z2191⟩,⟨Z3087,Z7344,Z3087,Z3087⟩⟩,⟨⟨(R u68 Z378 68),Z4478,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1403,(R Z5551 u109 109),Z1403,Z1403⟩,⟨(R u111 Z2487 111),(R Z6730 u64 64),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3376,(R Z7566 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z734 79),(R Z4772 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u106 Z1749 106),Z5693,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2694,(R Z6916 u64 64),Z2694,Z2694⟩,⟨Z3641,(R Z7817 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u53 Z1036 53),(R (R Z5116 u32 32) u96 96),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u111 Z2008 111),(R Z6162 u74 74),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u57 Z2920 57),(R (R Z7166 u64 64) u74 74),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z225,(R Z4344 u91 91),Z225,Z225⟩,⟨Z1176,(R (R (R Z5432 u32 32) u91 91) u96 96),Z1176,Z1176⟩,⟨Z2242,Z6486,Z2242,Z2242⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7410 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),Z4542,(R (R Z464 u26 26) u42 42),(R (R Z464 u26 26) u42 42)⟩,⟨Z1473,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1473,Z1473⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6755,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3428,(R Z7632 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R Z4810 u78 78) u91 91),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1816,(R (R Z5819 u109 109) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2729 53),(R Z6991 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4016 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,(R Z5188 u120 120),Z1082,Z1082⟩,⟨Z2038,Z6234,Z2038,Z2038⟩,⟨(R (R u121 Z2945 121) u122 122),(R Z7226 u64 64),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z302 u15 15),Z4416,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1211,(R Z5474 u91 91),Z1211,Z1211⟩,⟨(R u106 Z2284 106),(R Z6568 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7447,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4649,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1526 u26 26) u32 32),(R (R (R Z5625 u32 32) u96 96) u109 109),(R (R Z1526 u26 26) u32 32),(R (R Z1526 u26 26) u32 32)⟩,⟨Z2613,(R Z6792 u64 64),Z2613,Z2613⟩,⟨Z3498,Z7691,Z3498,Z3498⟩⟩,⟨⟨Z859,(R (R (R Z4835 u32 32) u78 78) u96 96),Z859,Z859⟩,⟨(R u68 Z1854 68),Z5867,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2750 117),(R Z7044 u74 74),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4140 u32 32) u96 96),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1115,(R (R Z5241 u32 32) u96 96),Z1115,Z1115⟩,⟨(R Z2081 u120 120),Z6310,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u121 Z3027 121),Z7297,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4449 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u90 Z1319 90),(R (R Z5512 u32 32) u96 96),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6654,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,⟨(R (R Z3315 u96 96) u120 120),Z7474,(R (R Z3315 u96 96) u120 120),(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4694 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1659,(R (R Z5642 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2666,(R Z6847 u64 64),Z2666,Z2666⟩,⟨Z3583,Z7757,Z3583,Z3583⟩⟩,⟨⟨Z942,(R (R Z4876 u78 78) u109 109),Z942,Z942⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨(R u117 Z2786 117),(R Z7076 u74 74),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3874,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1002 68),(R Z4901 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u110 Z1968 110),(R Z6106 u74 74),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u117 Z2848 117),(R Z7126 u74 74),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u1 Z180 1),Z4226,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1146,(R Z5294 u120 120),Z1146,Z1146⟩,⟨(R Z2212 u47 47),Z6414,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3097,Z7357,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z389 1),Z4490,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1419 u32 32),(R Z5568 u120 120),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u110 Z2492 110),(R Z6735 u74 74),(R u110 Z2492 110),(R u110 Z2492 110)⟩,⟨Z3386,(R Z7577 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4777 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1765,Z5719,Z1765,Z1765⟩,⟨Z2701,Z6923,Z2701,Z2701⟩,⟨Z3647,Z7835,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3982 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1056 117),(R (R Z5121 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u111 Z2012 111),Z6174,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u57 Z2927 57),(R Z7187 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z250,(R Z4358 u91 91),Z250,Z250⟩,⟨Z1180,(R (R (R Z5437 u32 32) u91 91) u96 96),Z1180,Z1180⟩,⟨Z2259,Z6498,Z2259,Z2259⟩,⟨(R Z3180 u64 64),Z7417,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z503,Z4598,Z503,Z503⟩,⟨Z1481,(R (R (R Z5604 u32 32) u96 96) u120 120),Z1481,Z1481⟩,⟨Z2576,Z6767,Z2576,Z2576⟩,⟨Z3452,(R Z7642 u64 64),Z3452,Z3452⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R Z4818 u78 78) u109 109),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1825 4),(R Z5839 u120 120),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7000 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4025 u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1097,(R (R Z5218 u91 91) u120 120),Z1097,Z1097⟩,⟨Z2047,Z6254,Z2047,Z2047⟩,⟨Z2999,(R Z7247 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z307 u15 15),(R (R Z4426 u32 32) u96 96),(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5485 u91 91) u109 109),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6594,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u111 Z3247 111),Z7456,(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4657 u120 120),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u90 Z1544 90),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2639,Z6818,Z2639,Z2639⟩,⟨Z3505,(R Z7704 u64 64),Z3505,Z3505⟩⟩,⟨⟨(R Z888 u26 26),(R Z4840 u78 78),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u68 Z1862 68),Z5966,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2754 53),(R Z7053 u74 74),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4158 u109 109),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,(R (R Z5245 u32 32) u96 96),Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z6326,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3039 121),(R Z7306 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4455 u32 32) u96 96) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R (R Z5517 u32 32) u96 96) u120 120),(R (R u90 (R Z1338 u74 74) 90) u122 122),(R (R u90 (R Z1338 u74 74) 90) u122 122)⟩,⟨Z2454,(R Z6671 u64 64),Z2454,Z2454⟩,⟨Z3327,(R Z7482 u64 64),Z3327,Z3327⟩⟩,⟨⟨Z655,(R Z4716 u120 120),Z655,Z655⟩,⟨(R u65 Z1692 65),(R (R Z5646 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2671,(R Z6862 u64 64),Z2671,Z2671⟩,⟨Z3591,(R Z7781 u64 64),Z3591,Z3591⟩⟩,⟨⟨Z966,(R Z4883 u78 78),Z966,Z966⟩,⟨(R Z1946 u46 46),Z6034,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,(R Z7083 u74 74),Z2806,Z2806⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3878,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1010 68),(R Z5088 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1977,(R Z6126 u74 74),Z1977,Z1977⟩,⟨(R Z2880 u64 64),(R Z7135 u74 74),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z4242,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z5311,Z1160,Z1160⟩,⟨(R u111 Z2221 111),Z6430,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R Z3101 u122 122),Z7365,(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u65 Z424 65),Z4518,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1445 u91 91) u96 96),Z5586,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,⟨(R u110 Z2496 110),(R Z6739 u74 74),(R u110 Z2496 110),(R u110 Z2496 110)⟩,⟨Z3415,Z7588,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R (R Z4800 u32 32) u78 78) u91 91) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1789,(R Z5731 u109 109),Z1789,Z1789⟩,⟨(R Z2715 u120 120),Z6940,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3996 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1064 117),(R (R Z5125 u32 32) u96 96),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u111 Z2020 111),Z6190,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u121 Z2937 121),Z7193,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z264,(R (R Z4372 u32 32) u96 96),Z264,Z264⟩,⟨Z1189,(R (R (R Z5441 u32 32) u91 91) u96 96),Z1189,Z1189⟩,⟨(R Z2268 u42 42),Z6514,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u110 Z3198 110),Z7428,(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R Z518 u15 15),Z4616,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1497,(R (R (R Z5617 u32 32) u96 96) u109 109),Z1497,Z1497⟩,⟨Z2585,Z6773,Z2585,Z2585⟩,⟨Z3470,Z7655,Z3470,Z3470⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4826 u32 32) u78 78) u96 96),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u4 Z1833 4),Z5855,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2741 117),(R Z7015 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3732⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4034 u78 78) u120 120),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1103,Z5228,Z1103,Z1103⟩,⟨Z2055,Z6274,Z2055,Z2055⟩,⟨(R u57 Z3003 57),Z7260,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u79 Z321 79),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u79 Z321 79),(R u79 Z321 79)⟩,⟨(R u57 Z1248 57),(R Z5494 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u110 Z2388 110),Z6610,(R u110 Z2388 110),(R u110 Z2388 110)⟩,⟨Z3259,Z7462,Z3259,Z3259⟩⟩,⟨⟨(R u68 Z589 68),Z4674,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1566,(R (R Z5633 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2648,Z6824,Z2648,Z2648⟩,⟨Z3546,(R Z7732 u64 64),Z3546,Z3546⟩⟩,⟨⟨(R u90 Z905 90),(R Z4852 u78 78),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u53 Z1879 53),Z5982,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2758 53),(R Z7059 u74 74),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4175 u120 120),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R Z5260 u109 109),Z1123,Z1123⟩,⟨(R u121 Z2123 121),(R Z6348 u64 64),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3072,(R Z7331 u64 64),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4459 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1344,Z5521,Z1344,Z1344⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6688 u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3351,Z7499,Z3351,Z3351⟩⟩,⟨⟨Z663,(R (R Z4753 u78 78) u91 91),Z663,Z663⟩,⟨Z1706,(R (R Z5650 u32 32) u96 96),Z1706,Z1706⟩,⟨Z2677,(R Z6887 u74 74),Z2677,Z2677⟩,⟨Z3601,(R Z7790 u64 64),Z3601,Z3601⟩⟩,⟨⟨Z970,(R Z4887 u78 78),Z970,Z970⟩,⟨(R u110 Z1952 110),Z6050,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u53 Z2810 53),(R Z7096 u74 74),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3882,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z1016 68),(R (R Z5102 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z2003 u47 47),(R Z6140 u74 74),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2914 57),(R (R Z7151 u64 64) u74 74),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4322 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1164,(R (R Z5427 u91 91) u120 120),Z1164,Z1164⟩,⟨(R u111 Z2232 111),Z6454,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7387 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4529,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1469,(R (R Z5593 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2500,(R Z6746 u74 74),Z2500,Z2500⟩,⟨Z3422,(R Z7604 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R (R Z4806 u78 78) u91 91),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1808,(R Z5739 u120 120),Z1808,Z1808⟩,⟨(R u53 Z2721 53),Z6964,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1070,(R (R Z5168 u109 109) u120 120),Z1070,Z1070⟩,⟨Z2030,Z6214,Z2030,Z2030⟩,⟨(R u121 Z2941 121),Z7203,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4406 u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1205,(R Z5461 u91 91),Z1205,Z1205⟩,⟨(R u106 Z2272 106),Z6546,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3211,Z7438,Z3211,Z3211⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4636 u109 109) u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1508,(R (R (R Z5621 u32 32) u96 96) u120 120),Z1508,Z1508⟩,⟨(R Z2607 u122 122),Z6783,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3489,(R Z7677 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4831 u32 32) u78 78) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1838 4),Z5860,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2745 117),(R Z7036 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4047 u78 78),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1108,(R (R Z5236 u32 32) u96 96),Z1108,Z1108⟩,⟨(R Z2077 u120 120),Z6294,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3013 57),(R Z7282 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z330,(R (R Z4442 u32 32) u96 96),Z330,Z330⟩,⟨(R u121 Z1279 121),(R Z5507 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6630,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,⟨(R Z3311 u120 120),Z7468,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩,⟨⟨Z599,Z4682,Z599,Z599⟩,⟨Z1594,(R (R Z5637 u32 32) u96 96),Z1594,Z1594⟩,⟨Z2660,(R Z6838 u64 64),Z2660,Z2660⟩,⟨Z3575,(R Z7747 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z935,(R Z4857 u78 78),Z935,Z935⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2762 53),(R Z7070 u74 74),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4198,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R Z5264 u120 120),Z1127,Z1127⟩,⟨(R u110 (R u106 Z2167 106) 110),Z6370,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3076,Z7335,Z3076,Z3076⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4466 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1358,(R Z5534 u109 109),Z1358,Z1358⟩,⟨(R u111 (R u110 Z2483 110) 111),Z6718,(R u111 (R u110 Z2483 110) 111),(R u111 (R u110 Z2483 110) 111)⟩,⟨Z3357,(R Z7530 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R Z676 u46 46),(R (R Z4764 u78 78) u120 120),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1735,Z5660,Z1735,Z1735⟩,⟨Z2681,(R (R Z6900 u64 64) u74 74),Z2681,Z2681⟩,⟨Z3633,Z7803,Z3633,Z3633⟩⟩,⟨⟨(R u4 Z980 4),(R Z4892 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u110 Z1959 110),Z6070,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u53 Z2820 53),(R Z7108 u74 74),(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z989 4),(R (R Z4898 u78 78) u120 120),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u110 Z1965 110),(R Z6098 u64 64),(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u117 Z2845 117),(R Z7119 u74 74),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z174 68),Z4206,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R (R Z5288 u109 109) u120 120),Z1134,Z1134⟩,⟨Z2197,Z6402,Z2197,Z2197⟩,⟨Z3088,(R Z7352 u64 64),Z3088,Z3088⟩⟩,⟨⟨(R u68 Z379 68),(R Z4482 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1404,(R Z5555 u120 120),Z1404,Z1404⟩,⟨(R u111 Z2489 111),(R Z6732 u74 74),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3382,Z7567,Z3382,Z3382⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R Z4773 u78 78),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1750,(R Z5698 u120 120),Z1750,Z1750⟩,⟨Z2695,Z6919,Z2695,Z2695⟩,⟨Z3642,Z7821,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3914 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u53 Z1038 53),(R (R Z5118 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2009,(R (R Z6166 u64 64) u74 74),Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R (R Z7172 u64 64) u74 74),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z228,(R Z4346 u91 91),Z228,Z228⟩,⟨Z1177,(R (R (R Z5434 u32 32) u91 91) u96 96),Z1177,Z1177⟩,⟨Z2247,(R Z6490 u64 64),Z2247,Z2247⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7411,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R Z465 u26 26) u42 42),Z4546,(R (R Z465 u26 26) u42 42),(R (R Z465 u26 26) u42 42)⟩,⟨Z1475,(R (R Z5601 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6759,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3430,Z7635,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4811 u78 78) u91 91),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,(R (R Z5824 u109 109) u120 120),Z1817,Z1817⟩,⟨(R u53 Z2732 53),Z6992,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3719⟩⟩,⟨⟨⟨Z88,(R (R Z4018 u78 78) u109 109),Z88,Z88⟩,⟨Z1088,(R (R (R Z5209 u32 32) u91 91) u96 96),Z1088,Z1088⟩,⟨Z2042,Z6242,Z2042,Z2042⟩,⟨(R u57 Z2947 57),Z7232,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z303 u15 15),(R (R Z4421 u32 32) u96 96),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1229 u96 96),(R Z5476 u91 91),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2293,Z6570,Z2293,Z2293⟩,⟨(R Z3237 u47 47),Z7451,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u4 Z561 4),Z4650,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u90 Z1531 90),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2623,Z6806,Z2623,Z2623⟩,⟨Z3500,(R Z7696 u64 64),Z3500,Z3500⟩⟩,⟨⟨Z864,(R (R (R Z4836 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨(R u68 Z1857 68),Z5954,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R Z7047 u74 74),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4142,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1116,(R (R Z5242 u32 32) u96 96),Z1116,Z1116⟩,⟨(R Z2082 u120 120),Z6314,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3028 121),Z7298,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4450 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u90 Z1325 90),(R (R (R Z5513 u32 32) u96 96) u109 109),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6666,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,⟨(R (R Z3316 u96 96) u120 120),Z7477,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4697,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u1 Z1663 1),(R (R (R Z5643 u32 32) u96 96) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6850,Z2667,Z2667⟩,⟨Z3585,(R Z7758 u64 64),Z3585,Z3585⟩⟩,⟨⟨Z950,(R (R (R Z4879 u78 78) u109 109) u120 120),Z950,Z950⟩,⟨Z1931,(R Z6026 u64 64),Z1931,Z1931⟩,⟨(R u117 Z2787 117),(R Z7077 u74 74),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3875,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u68 Z1004 68),(R Z4903 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1969,(R Z6110 u74 74),Z1969,Z1969⟩,⟨(R Z2857 u120 120),(R (R Z7127 u64 64) u74 74),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R u1 Z186 1),Z4230,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1151,Z5297,Z1151,Z1151⟩,⟨(R Z2215 u47 47),Z6418,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3098,Z7360,Z3098,Z3098⟩⟩,⟨⟨(R u1 Z392 1),(R Z4498 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1420 u26 26) u32 32),Z5571,(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨(R u110 Z2493 110),(R Z6736 u74 74),(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3390,Z7582,Z3390,Z3390⟩⟩,⟨⟨(R u79 Z739 79),(R Z4779 u78 78),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1782,Z5720,Z1782,Z1782⟩,⟨Z2706,(R Z6931 u64 64),Z2706,Z2706⟩,⟨Z3651,(R Z7836 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3984 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1058 117),(R (R Z5122 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2013,Z6178,Z2013,Z2013⟩,⟨(R u57 Z2928 57),Z7189,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z251,(R Z4362 u91 91),Z251,Z251⟩,⟨Z1181,(R (R (R Z5438 u32 32) u91 91) u96 96),Z1181,Z1181⟩,⟨Z2261,Z6502,Z2261,Z2261⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7422 u64 64),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4606 u120 120),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1490,(R (R Z5605 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2581,Z6768,Z2581,Z2581⟩,⟨Z3456,Z7643,Z3456,Z3456⟩⟩,⟨⟨(R Z780 u15 15),(R (R Z4822 u78 78) u120 120),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1827 4),(R Z5843 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),Z7003,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4026 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1100,(R Z5219 u91 91),Z1100,Z1100⟩,⟨Z2050,Z6262,Z2050,Z2050⟩,⟨(R u57 Z3000 57),Z7248,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u79 Z309 79),(R (R Z4428 u32 32) u96 96),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R (R Z1233 u96 96) u120 120),(R (R Z5486 u91 91) u109 109),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨(R Z2320 u46 46),(R Z6600 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u111 Z3254 111),Z7459,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4658 u120 120),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R (R Z5630 u32 32) u96 96) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2645,Z6819,Z2645,Z2645⟩,⟨Z3531,Z7710,Z3531,Z3531⟩⟩,⟨⟨(R u90 Z895 90),(R Z4842 u78 78),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u68 Z1863 68),Z5970,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2755 53),(R Z7056 u74 74),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4162,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1120,(R (R Z5246 u32 32) u96 96),Z1120,Z1120⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6330,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R Z3050 u91 91),Z7320,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4456 u32 32) u96 96) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R Z5518 u32 32) u96 96),(R (R u90 (R Z1339 u74 74) 90) u122 122),(R (R u90 (R Z1339 u74 74) 90) u122 122)⟩,⟨Z2472,(R Z6672 u64 64),Z2472,Z2472⟩,⟨Z3331,(R Z7488 u64 64),Z3331,Z3331⟩⟩,⟨⟨Z657,(R Z4720 u120 120),Z657,Z657⟩,⟨(R u65 Z1698 65),(R (R (R Z5647 u32 32) u96 96) u120 120),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2672,(R Z6868 u64 64),Z2672,Z2672⟩,⟨Z3594,Z7782,Z3594,Z3594⟩⟩,⟨⟨(R Z967 u91 91),(R Z4884 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z1948 u46 46),Z6038,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),(R Z7087 u74 74),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3879,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5089 u32 32) u91 91) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1984,(R Z6130 u74 74),Z1984,Z1984⟩,⟨(R Z2881 u64 64),(R (R Z7136 u64 64) u74 74),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4314 u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,Z5312,Z1161,Z1161⟩,⟨(R u111 Z2222 111),Z6442,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R Z3102 u122 122),Z7368,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z4520,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1447,(R (R Z5587 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2497,(R Z6740 u74 74),Z2497,Z2497⟩,⟨Z3417,(R Z7596 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R (R Z4802 u78 78) u91 91),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1790,Z5732,Z1790,Z1790⟩,⟨Z2716,(R Z6945 u64 64),Z2716,Z2716⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 Z1065 117),(R (R Z5126 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u111 Z2021 111),Z6202,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2938 121),Z7197,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z270,Z4374,Z270,Z270⟩,⟨Z1195,(R (R (R Z5442 u32 32) u91 91) u96 96),Z1195,Z1195⟩,⟨(R u106 Z2269 106),Z6526,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u110 Z3200 110),Z7429,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4622 u109 109),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1498,(R (R Z5618 u32 32) u96 96),Z1498,Z1498⟩,⟨Z2598,Z6777,Z2598,Z2598⟩,⟨Z3471,(R Z7659 u64 64),Z3471,Z3471⟩⟩,⟨⟨Z811,(R (R (R Z4827 u32 32) u78 78) u96 96),Z811,Z811⟩,⟨(R u4 Z1834 4),Z5856,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2742 117),(R Z7021 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4038 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1104,Z5232,Z1104,Z1104⟩,⟨Z2056,Z6286,Z2056,Z2056⟩,⟨(R u57 Z3010 57),(R Z7264 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u79 Z322 79),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R Z5501 u91 91),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u110 (R u106 Z2391 106) 110),Z6622,(R u110 (R u106 Z2391 106) 110),(R u110 (R u106 Z2391 106) 110)⟩,⟨Z3291,Z7463,Z3291,Z3291⟩⟩,⟨⟨(R u68 Z590 68),Z4676,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1568,(R (R (R Z5634 u32 32) u96 96) u120 120),Z1568,Z1568⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩,⟨Z3547,Z7735,Z3547,Z3547⟩⟩,⟨⟨(R u90 Z908 90),(R Z4853 u78 78),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u53 Z1885 53),Z5986,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2759 53),(R Z7062 u74 74),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4178,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,Z5261,Z1124,Z1124⟩,⟨(R u121 Z2125 121),Z6350,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3073 u64 64),Z7332,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4461 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1346,(R Z5524 u109 109),Z1346,Z1346⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6710 u64 64),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3352,Z7501,Z3352,Z3352⟩⟩,⟨⟨Z664,(R (R (R Z4755 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨Z1712,(R (R Z5651 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2678,(R Z6888 u74 74),Z2678,Z2678⟩,⟨Z3603,(R Z7796 u64 64),Z3603,Z3603⟩⟩,⟨⟨(R u4 Z973 4),(R Z4889 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1954,Z6054,Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z7098 u74 74),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3883,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1023,Z5104,Z1023,Z1023⟩,⟨Z2004,(R Z6142 u74 74),Z2004,Z2004⟩,⟨(R u57 Z2916 57),(R (R Z7157 u64 64) u74 74),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4334 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1165,(R Z5428 u91 91),Z1165,Z1165⟩,⟨(R u111 Z2233 111),Z6458,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7391 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4530,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1470,(R (R (R Z5594 u32 32) u96 96) u120 120),Z1470,Z1470⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6747 u64 64) u74 74),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,(R Z7617 u64 64),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4807 u78 78) u91 91),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1813,(R Z5743 u120 120),Z1813,Z1813⟩,⟨(R u53 Z2724 53),(R Z6970 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3683⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4002 u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1076,(R Z5174 u120 120),Z1076,Z1076⟩,⟨Z2032,Z6226,Z2032,Z2032⟩,⟨(R u121 Z2942 121),(R Z7214 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4408 u120 120),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1207 u32 32),(R Z5462 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2278,Z6550,Z2278,Z2278⟩,⟨(R (R Z3232 u47 47) u64 64),Z7439,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4638 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1509,(R (R Z5622 u32 32) u96 96),Z1509,Z1509⟩,⟨(R Z2608 u122 122),Z6784,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3491,(R Z7681 u64 64),Z3491,Z3491⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4832 u32 32) u78 78) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1848 68),Z5861,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2747 117),(R Z7038 u74 74),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4134,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1110,(R (R Z5238 u32 32) u96 96),Z1110,Z1110⟩,⟨Z2078,Z6298,Z2078,Z2078⟩,⟨(R u57 Z3014 57),(R Z7286 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z334,(R (R Z4444 u32 32) u96 96),Z334,Z334⟩,⟨(R u121 Z1280 121),(R Z5508 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6634,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,⟨(R (R Z3312 u96 96) u120 120),Z7469,(R (R Z3312 u96 96) u120 120),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨Z609,Z4690,Z609,Z609⟩,⟨(R u79 Z1595 79),(R (R Z5638 u32 32) u96 96),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2661,Z6839,Z2661,Z2661⟩,⟨Z3577,Z7748,Z3577,Z3577⟩⟩,⟨⟨Z938,(R Z4869 u78 78),Z938,Z938⟩,⟨(R u117 Z1909 117),Z6002,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2763 53),(R Z7071 u74 74),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4201 u32 32) u96 96),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,Z5266,Z1128,Z1128⟩,⟨(R u110 (R u106 Z2173 106) 110),Z6378,(R u110 (R u106 Z2173 106) 110),(R u110 (R u106 Z2173 106) 110)⟩,⟨Z3084,Z7336,Z3084,Z3084⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4467 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1363,Z5535,Z1363,Z1363⟩,⟨(R u111 (R u110 Z2484 110) 111),Z6719,(R u111 (R u110 Z2484 110) 111),(R u111 (R u110 Z2484 110) 111)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨(R Z677 u46 46),(R Z4765 u78 78),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R Z1736 u42 42),Z5662,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2683,Z6903,Z2683,Z2683⟩,⟨Z3635,Z7806,Z3635,Z3635⟩⟩,⟨⟨(R u4 Z982 4),(R Z4893 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u110 Z1961 110),Z6074,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u53 Z2821 53),(R Z7109 u74 74),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z990 4),(R (R Z4899 u78 78) u120 120),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1966,(R Z6100 u64 64),Z1966,Z1966⟩,⟨(R u117 Z2846 117),(R Z7122 u74 74),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z175,Z4218,Z175,Z175⟩,⟨Z1135,(R Z5290 u109 109),Z1135,Z1135⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨Z3095,Z7353,Z3095,Z3095⟩⟩,⟨⟨Z384,Z4486,Z384,Z384⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5560 u109 109),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨(R u111 Z2490 111),(R Z6733 u74 74),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3384,Z7572,Z3384,Z3384⟩⟩,⟨⟨(R u79 Z736 79),(R Z4775 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u106 Z1755 106),Z5699,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2696,Z6920,Z2696,Z2696⟩,⟨Z3644,(R Z7822 u64 64),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3950,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u53 Z1043 53),(R (R (R Z5119 u32 32) u96 96) u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2010,(R (R Z6168 u64 64) u74 74),Z2010,Z2010⟩,⟨(R u57 Z2922 57),Z7177,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z248,(R (R Z4354 u91 91) u120 120),Z248,Z248⟩,⟨Z1178,(R (R (R (R Z5435 u32 32) u91 91) u96 96) u109 109),Z1178,Z1178⟩,⟨Z2248,(R Z6492 u64 64),Z2248,Z2248⟩,⟨Z3158,Z7412,Z3158,Z3158⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4590 u109 109),(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1476,(R (R Z5602 u32 32) u96 96),Z1476,Z1476⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6763 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3441,Z7637,Z3441,Z3441⟩⟩,⟨⟨Z758,(R (R (R Z4813 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1818,(R (R Z5833 u109 109) u120 120),Z1818,Z1818⟩,⟨(R u53 Z2735 53),Z6995,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4022 u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1090,(R Z5215 u91 91),Z1090,Z1090⟩,⟨Z2044,Z6246,Z2044,Z2044⟩,⟨(R u57 Z2948 57),(R Z7237 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z304,(R (R Z4422 u32 32) u96 96),Z304,Z304⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z5478 u91 91),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z2316 u46 46) u47 47),Z6574,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u111 Z3243 111),(R Z7452 u64 64),(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨(R u4 Z563 4),Z4651,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u90 Z1533 90),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2634,Z6809,Z2634,Z2634⟩,⟨Z3501,Z7699,Z3501,Z3501⟩⟩,⟨⟨(R Z885 u26 26),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u68 Z1859 68),(R Z5958 u74 74),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R Z7048 u74 74),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3761⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4146,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1117,(R (R (R Z5243 u32 32) u96 96) u120 120),Z1117,Z1117⟩,⟨Z2083,Z6318,Z2083,Z2083⟩,⟨(R u121 Z3036 121),Z7301,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4453 u32 32) u96 96) u120 120),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u90 Z1336 90) u122 122),(R (R Z5514 u32 32) u96 96),(R (R u90 Z1336 90) u122 122),(R (R u90 Z1336 90) u122 122)⟩,⟨(R u111 (R u79 Z2447 79) 111),(R Z6669 u64 64),(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,⟨Z3319,(R Z7478 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z653,Z4698,Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R Z5644 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,Z6854,Z2668,Z2668⟩,⟨Z3586,(R Z7762 u64 64),Z3586,Z3586⟩⟩,⟨⟨Z956,(R (R Z4881 u78 78) u109 109),Z956,Z956⟩,⟨Z1937,(R Z6028 u64 64),Z1937,Z1937⟩,⟨(R u117 Z2788 117),(R Z7080 u74 74),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1006 68),(R (R Z5060 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u110 Z1970 110),(R Z6118 u74 74),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨Z2869,(R Z7128 u74 74),Z2869,Z2869⟩⟩,⟨⟨(R u1 Z192 1),(R Z4237 u120 120),(R u1 Z192 1),(R u1 Z192 1)⟩,⟨Z1156,(R Z5303 u120 120),Z1156,Z1156⟩,⟨(R u111 Z2216 111),Z6422,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R Z3099 u122 122),(R Z7361 u64 64),(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨(R u1 Z398 1),Z4502,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 Z1435 90),(R Z5582 u120 120),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u110 Z2494 110),(R Z6737 u74 74),(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨Z3412,Z7586,Z3412,Z3412⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R (R Z4780 u78 78) u120 120),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1787,(R Z5721 u120 120),Z1787,Z1787⟩,⟨(R Z2713 u120 120),Z6933,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3671,(R Z7842 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3992 u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1059 117),(R (R (R Z5123 u32 32) u96 96) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u111 Z2014 111),Z6182,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2929 57),Z7190,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z254,(R (R Z4369 u32 32) u96 96),Z254,Z254⟩,⟨Z1182,(R (R (R (R Z5439 u32 32) u91 91) u96 96) u120 120),Z1182,Z1182⟩,⟨(R Z2264 u42 42),Z6506,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7424,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),Z4610,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1495,(R (R Z5606 u32 32) u96 96),Z1495,Z1495⟩,⟨Z2582,Z6769,Z2582,Z2582⟩,⟨Z3458,(R Z7651 u64 64),Z3458,Z3458⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4823 u78 78),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1828 4),Z5845,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2739 117),Z7004,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4027 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1101,(R Z5220 u91 91),Z1101,Z1101⟩,⟨Z2052,Z6266,Z2052,Z2052⟩,⟨(R u57 Z3001 57),(R Z7256 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z310,(R (R Z4433 u32 32) u96 96),Z310,Z310⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5492 u91 91),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R u110 (R u106 Z2385 106) 110),Z6602,(R u110 (R u106 Z2385 106) 110),(R u110 (R u106 Z2385 106) 110)⟩,⟨(R u111 Z3256 111),(R Z7460 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4659 u120 120),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1553,(R (R (R Z5631 u32 32) u96 96) u109 109),Z1553,Z1553⟩,⟨Z2646,Z6820,Z2646,Z2646⟩,⟨Z3534,(R Z7722 u64 64),Z3534,Z3534⟩⟩,⟨⟨(R u90 Z899 90),(R Z4843 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u68 Z1864 68),Z5974,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2756 53),(R Z7057 u74 74),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4166,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,Z5247,Z1121,Z1121⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6342,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3052,Z7321,Z3052,Z3052⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4457 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R Z5519 u32 32) u96 96),(R (R u90 (R Z1340 u74 74) 90) u122 122),(R (R u90 (R Z1340 u74 74) 90) u122 122)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6682,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3337,Z7489,Z3337,Z3337⟩⟩,⟨⟨Z658,Z4722,Z658,Z658⟩,⟨(R u65 Z1700 65),(R (R (R Z5648 u32 32) u96 96) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,(R Z6873 u64 64),Z2673,Z2673⟩,⟨Z3595,Z7785,Z3595,Z3595⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4885 u78 78) u120 120),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R Z1949 u46 46),Z6042,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2808 53),(R (R Z7094 u64 64) u74 74),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u68 Z1013 68),(R (R Z5098 u91 91) u120 120),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1998 u47 47),(R Z6134 u74 74),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2882,(R Z7139 u74 74),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4318 u32 32) u91 91) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1162,(R (R (R Z5418 u32 32) u91 91) u96 96),Z1162,Z1162⟩,⟨Z2224,(R Z6446 u64 64),Z2224,Z2224⟩,⟨(R Z3104 u122 122),(R Z7369 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4522 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1449,(R (R Z5589 u32 32) u96 96),Z1449,Z1449⟩,⟨Z2498,(R Z6741 u74 74),Z2498,Z2498⟩,⟨Z3418,Z7599,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4804 u78 78) u91 91),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1803,(R Z5734 u120 120),Z1803,Z1803⟩,⟨(R Z2717 u120 120),Z6948,(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3679⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1067 117),Z5146,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u111 Z2023 111),Z6206,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2939 121),Z7200,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z275 u78 78),Z4378,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1198,(R Z5455 u91 91),Z1198,Z1198⟩,⟨(R u106 Z2270 106),(R Z6530 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u110 Z3204 110),(R Z7433 u64 64),(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨Z546,(R Z4626 u109 109),Z546,Z546⟩,⟨Z1499,(R (R Z5619 u32 32) u96 96),Z1499,Z1499⟩,⟨Z2599,(R Z6778 u64 64),Z2599,Z2599⟩,⟨Z3472,(R Z7666 u64 64),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4829 u32 32) u78 78) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),(R Z5858 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2743 117),(R Z7026 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4039 u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1105,Z5233,Z1105,Z1105⟩,⟨Z2057,(R Z6290 u64 64),Z2057,Z2057⟩,⟨(R u57 Z3011 57),(R Z7271 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z323,(R (R (R Z4439 u32 32) u96 96) u109 109),Z323,Z323⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5504 u91 91) u120 120),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u110 (R (R Z2398 u78 78) u109 109) 110),(R Z6626 u64 64),(R u110 (R (R Z2398 u78 78) u109 109) 110),(R u110 (R (R Z2398 u78 78) u109 109) 110)⟩,⟨Z3293,Z7466,Z3293,Z3293⟩⟩,⟨⟨(R u68 Z592 68),(R Z4678 u120 120),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1571,(R (R Z5635 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2658,Z6830,Z2658,Z2658⟩,⟨Z3548,Z7736,Z3548,Z3548⟩⟩,⟨⟨Z913,(R Z4854 u78 78),Z913,Z913⟩,⟨(R u117 Z1900 117),Z5990,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2760 53),(R Z7066 u74 74),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4182,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,Z5262,Z1125,Z1125⟩,⟨(R u110 (R u106 Z2163 106) 110),Z6354,(R u110 (R u106 Z2163 106) 110),(R u110 (R u106 Z2163 106) 110)⟩,⟨(R Z3074 u64 64),Z7333,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4462 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1347,Z5525,Z1347,Z1347⟩,⟨(R u111 (R u110 Z2481 110) 111),(R Z6712 u64 64),(R u111 (R u110 Z2481 110) 111),(R u111 (R u110 Z2481 110) 111)⟩,⟨Z3353,Z7503,Z3353,Z3353⟩⟩,⟨⟨Z666,(R Z4756 u78 78),Z666,Z666⟩,⟨Z1718,(R (R Z5652 u32 32) u96 96),Z1718,Z1718⟩,⟨Z2679,(R Z6889 u74 74),Z2679,Z2679⟩,⟨Z3613,Z7801,Z3613,Z3613⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z4890 u78 78) u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u110 Z1955 110),Z6058,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u53 Z2818 53),(R (R Z7106 u64 64) u74 74),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1027 53),(R Z5111 u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u111 Z2005 111),(R Z6146 u74 74),(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u57 Z2917 57),(R Z7161 u74 74),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4338 u91 91) u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1174,(R Z5429 u91 91),Z1174,Z1174⟩,⟨(R u111 Z2234 111),Z6462,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7397 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4538 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1471,(R (R Z5597 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6751,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z7622 u64 64),Z3425,Z3425⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R (R Z4808 u78 78) u91 91),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1814,Z5746,Z1814,Z1814⟩,⟨(R u53 Z2725 53),Z6976,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4006 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1078,(R Z5179 u120 120),Z1078,Z1078⟩,⟨Z2033,(R Z6230 u64 64),Z2033,Z2033⟩,⟨(R u121 Z2943 121),Z7220,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z281,Z4410,Z281,Z281⟩,⟨(R Z1208 u32 32),(R Z5463 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u106 Z2280 106),Z6562,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R Z3233 u64 64),(R Z7443 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4642 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1510,(R (R Z5623 u32 32) u96 96),Z1510,Z1510⟩,⟨(R Z2610 u122 122),Z6787,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3493,(R Z7687 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4833 u32 32) u78 78) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1851 68),(R Z5865 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2748 117),(R Z7040 u74 74),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4137 u32 32) u96 96),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1113,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1113,Z1113⟩,⟨(R Z2079 u120 120),Z6302,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3015 57),(R Z7292 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4445 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u90 Z1315 90),(R (R Z5509 u32 32) u96 96),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6646,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,⟨(R Z3313 u96 96),Z7472,(R Z3313 u96 96),(R Z3313 u96 96)⟩⟩,⟨⟨(R Z620 u15 15),Z4692,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u79 Z1599 79),(R (R (R Z5639 u32 32) u96 96) u120 120),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2663,Z6842,Z2663,Z2663⟩,⟨Z3581,(R Z7753 u64 64),Z3581,Z3581⟩⟩,⟨⟨Z940,(R Z4871 u78 78),Z940,Z940⟩,⟨(R u117 Z1913 117),Z6006,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2784 117),(R Z7072 u74 74),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3800⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4202 u32 32) u96 96),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,Z5283,Z1129,Z1129⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),Z6394,(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,⟨Z3085,Z7337,Z3085,Z3085⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4468 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1367,Z5536,Z1367,Z1367⟩,⟨(R u111 Z2485 111),Z6722,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3373,(R Z7545 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z678 u46 46),(R Z4766 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R Z1738 u42 42),Z5687,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2684,Z6904,Z2684,Z2684⟩,⟨Z3637,(R Z7807 u64 64),Z3637,Z3637⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z4894 u78 78) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1962,Z6078,Z1962,Z1962⟩,⟨(R u53 Z2822 53),(R Z7112 u74 74),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30634 ok30634)
