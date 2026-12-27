import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s30155 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3293511) (lf 1153022671488221232) (lf 286725)) (node (lf 1400875) (lf 1026919677798285342) (lf 1400875) (lf 1400875)) (node (lf 14027399365) (lf 1144046255204073526) (lf 14027399365) (lf 14027399365)) (node (lf 893003) (lf 1022438075651555408) (lf 893003) (lf 893003))) (node (node (lf 1006739467) (lf 3424627) (lf 8117504250012521594950) (lf 1006739467)) (node (lf 8781505959783715651750) (lf 7527082324569524437036) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893197967) (lf 8855473095452583051340) (lf 13893197967) (lf 13893197967)) (node (lf 141303419363561) (lf 936836692953399310) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12013707411) (lf 1008901983103090734) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 810743598491795502) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116066455) (lf 9372026976508780085344) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643491687329514818043960) (lf 1153035863748902932) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10551816850382935736334) (lf 113258624122958) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 12819316910) (lf 1008905279020630068) (lf 12819316910) (lf 12819316910)) (node (lf 17248821465) (lf 15235252384) (lf 17248821465) (lf 17248821465)) (node (lf 3277079) (lf 140749300826160) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597575) (lf 3342673) (lf 8117540266714912718896) (lf 1597575)) (node (lf 24741897609229) (lf 1008908577555300382) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663115) (lf 1035930175722389562) (lf 1663115) (lf 1663115)) (node (lf 1859755) (lf 6493947545257412608012) (lf 1859755) (lf 1859755))) (node (node (lf 5167751181) (lf 3408255) (lf 5167751181) (lf 5167751181)) (node (lf 132503030849709) (lf 7527109346167288709164) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556937) (lf 8486511193479468286030) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445818463007429755056) (lf 8117504219226196017166) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 98966046916740) (lf 98961684070405) (lf 98966046916740) (lf 98966046916740)) (node (lf 101716906541208) (lf 8855355985369596788782) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687688) (lf 1022413881831981068) (lf 123159866687688) (lf 123159866687688)) (node (lf 2089087) (lf 1044923084547358742) (lf 2089087) (lf 2089087))) (node (node (lf 8338730055520019054755) (lf 1080981567373705302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 8855464075059188760628) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 1022435873675477028) (lf 1892579) (lf 1892579)) (node (lf 3309861) (lf 972881983854805054) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1105927) (lf 3277145) (lf 1153030368606601272) (lf 1105927)) (node (lf 130304812916909) (lf 1144027563506122782) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849541) (lf 8855473085556978401338) (lf 121509793849541) (lf 121509793849541)) (node (lf 15906676909) (lf 846773496364531724) (lf 15906676909) (lf 15906676909))) (node (node (lf 81604190059559036492267526) (lf 9060384798) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12148170915) (lf 8412643133699505373228) (lf 12148170915) (lf 12148170915)) (node (lf 51133264076883) (lf 1035951066443415636) (lf 51133264076883) (lf 51133264076883)) (node (lf 1859763) (lf 990879888884596756) (lf 1859763) (lf 1859763))) (node (node (lf 5972893719) (lf 113258623778870) (lf 5972893719) (lf 5972893719)) (node (lf 855787295844221098) (lf 927840484519755828) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 53332555767885) (lf 1044959917650018318) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249067233) (lf 855771900465889306) (lf 17249067233) (lf 17249067233))) (node (node (lf 56628003266595) (lf 1144039658738401380) (lf 56628003266595) (lf 56628003266595)) (node (lf 1026932878649892996) (lf 963882476215304246) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041039229092) (lf 1022431476434206768) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3309873) (lf 1044953871544025176) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3424615) (lf 990910677894529112) (lf 79791760605869320014184452)) (node (lf 91277957943850287122169870) (lf 125352379449374) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 112158239785036) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114734831) (lf 8117540246923703418892) (lf 17114734831) (lf 17114734831))) (node (node (lf 9731956877) (lf 918828890909671468) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447573) (lf 9371954890327439704108) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788998) (lf 1008923972329013334) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8121147479) (lf 7969822183543728963604) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550627475) (lf 1008908580172857402) (lf 12550627475) (lf 12550627475)) (node (lf 4228309023) (lf 9371783757939645825076) (lf 4228309023) (lf 4228309023)) (node (lf 2089167) (lf 1022413882503069718) (lf 2089167) (lf 2089167)) (node (lf 3326217) (lf 1153042461221421082) (lf 3326217) (lf 3326217))) (node (node (lf 3288670245) (lf 94566053412894) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 1026938369496236086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076843046387410583718) (lf 1044959920468590648) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3522875) (lf 8560145024297365651492) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548875) (lf 3440973) (lf 936852088397889584) (lf 548875)) (node (lf 3959775267) (lf 102258474139678) (lf 3959775267) (lf 3959775267)) (node (lf 15638077641) (lf 7896125300132025040954) (lf 15638077641) (lf 15638077641)) (node (lf 909355) (lf 1044959922616074328) (lf 909355) (lf 909355))) (node (node (lf 10403029131) (lf 3375481) (lf 8117540284307098763344) (lf 10403029131)) (node (lf 8781505959233624260750) (lf 8855247897879028072492) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712209) (lf 9372026965513663807564) (lf 1712209) (lf 1712209)) (node (lf 141303419347177) (lf 140748226936846) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14161207443) (lf 1080959577006932014) (lf 14161207443) (lf 14161207443)) (node (lf 3825655861) (lf 1008901980485500974) (lf 3825655861) (lf 3825655861)) (node (lf 66526426882133) (lf 1144039658134372452) (lf 66526426882133) (lf 66526426882133)) (node (lf 17248985309) (lf 720660612841160726) (lf 17248985309) (lf 17248985309))) (node (node (lf 10551816850382935736334) (lf 123154228576340) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 17047216302) (lf 98964100251700) (lf 17047216302) (lf 17047216302)) (node (lf 17248821409) (lf 124808529707088) (lf 17248821409) (lf 17248821409)) (node (lf 3391773) (lf 972878685319921720) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1335443) (lf 3473749) (lf 855787295641944120) (lf 1335443)) (node (lf 11068532859376786292748) (lf 102262634922014) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132727140421) (lf 8265105217603160948794) (lf 51132727140421) (lf 51132727140421)) (node (lf 7584194661) (lf 103364831576076) (lf 7584194661) (lf 7584194661))) (node (node (lf 774698310208405636) (lf 3539327) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1080961229026328744) (lf 8486340038001930223660) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 8265082710607389065360) (lf 1026933972792016974) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 974899) (lf 720658413683654676) (lf 974899) (lf 974899))) (node (node (lf 47830836371475) (lf 1008905281503756340) (lf 47830836371475) (lf 47830836371475)) (node (lf 11585104751532957909034) (lf 95665565368366) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008925627905540248) (lf 1022425976460066828) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832075838) (lf 140750106050582) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 88253503491431971867082756) (lf 1035951068658057312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1613893) (lf 1035926878395613236) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 124807187578918) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260711) (lf 936856485370658884) (lf 3260711) (lf 3260711)))) (node (node (node (lf 581639) (lf 3375457) (lf 8560280143281303289912) (lf 581639)) (node (lf 6936768500368374268044) (lf 131948912214046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 9372026955618059157562) (lf 130306155323589) (lf 130306155323589)) (node (lf 1957999) (lf 7010591487311040937996) (lf 1957999) (lf 1957999))) (node (node (lf 783705509597364358) (lf 131950321729566) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 837768498751226002) (lf 1026915279752036396) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 51133264076869) (lf 1035953265466703956) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131109) (lf 6789140490831622602772) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893333) (lf 117656670355510) (lf 10268893333) (lf 10268893333)) (node (lf 855786745484361882) (lf 1026919677798301748) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 1022407285298987028) (lf 15101305037) (lf 15101305037)) (node (lf 3195139) (lf 990879889287249946) (lf 3195139) (lf 3195139))) (node (node (lf 88859811120682653817520134) (lf 131950456012912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834057990211) (lf 112158239719478) (lf 47834057990211) (lf 47834057990211)) (node (lf 108203214782563847118798918) (lf 103366441852984) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 140753058922600) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1646727) (lf 3309929) (lf 7674728344649111994430) (lf 1646727)) (node (lf 97318524510351) (lf 131949449314334) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551622) (lf 8486466156383682871372) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16040911055) (lf 720657313769357326) (lf 16040911055) (lf 16040911055))) (node (node (lf 10805715085) (lf 1026915282100977708) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 9371972904725949218860) (lf 134702322458773) (lf 134702322458773)) (node (lf 14564384967) (lf 9371972927815693402198) (lf 14564384967) (lf 14564384967)) (node (lf 8523800631) (lf 855787293226024980) (lf 8523800631) (lf 8523800631))) (node (node (lf 6241345557) (lf 102263507845178) (lf 6241345557) (lf 6241345557)) (node (lf 8523341855) (lf 8265060178308352278580) (lf 8523341855) (lf 8523341855)) (node (lf 53332555800657) (lf 1022431474689376278) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244303) (lf 140748495519780) (lf 3244303) (lf 3244303))) (node (node (lf 7046832169) (lf 837765192095219742) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 1026943867054456886) (lf 5973286983) (lf 5973286983)) (node (lf 66527500755045) (lf 124807321976894) (lf 66527500755045) (lf 66527500755045)) (node (lf 3440961) (lf 1153022670817132582) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 140750106263600) (lf 77978150488493595035746308)) (node (lf 11745452195) (lf 125351036895262) (lf 11745452195) (lf 11745452195)) (node (lf 13893214411) (lf 8855355991966666555450) (lf 13893214411) (lf 13893214411)) (node (lf 1958125) (lf 720654015100207116) (lf 1958125) (lf 1958125))) (node (node (lf 11476787339) (lf 3473785) (lf 8560280160873489334360) (lf 11476787339)) (node (lf 62125695688749) (lf 918828887084285996) (lf 62125695688749) (lf 62125695688749)) (node (lf 62128917192781) (lf 1080977167783460942) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419314353) (lf 7674638246268285353998) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1220629) (lf 1144009971924451374) (lf 1220629) (lf 1220629)) (node (lf 66524279136297) (lf 837765193840148526) (lf 66524279136297) (lf 66524279136297)) (node (lf 53332287332377) (lf 1144046255204139120) (lf 53332287332377) (lf 53332287332377)) (node (lf 17248788669) (lf 792721505414152214) (lf 17248788669) (lf 17248788669))) (node (node (lf 15033704592) (lf 131950321729620) (lf 15033704592) (lf 15033704592)) (node (lf 175926021652528) (lf 8855401024664405458996) (lf 175926021652528) (lf 175926021652528)) (node (lf 141302345474209) (lf 17181728928) (lf 141302345474209) (lf 141302345474209)) (node (lf 3408159) (lf 107764757299268) (lf 3408159) (lf 3408159)))) (node (node (node (lf 106501) (lf 3408215) (lf 140750106329144) (lf 106501)) (node (lf 103915728511147) (lf 963882476215304222) (lf 103915728511147) (lf 103915728511147)) (node (lf 100344827939109294114947140) (lf 8486511182484352008250) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315693613) (lf 936836692819181580) (lf 7315693613) (lf 7315693613))) (node (node (lf 918828891648401540) (lf 95666571690014) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1080961228892078224) (lf 7600977387255553949740) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 8855446076609772716176) (lf 1144027563506466894) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2023669) (lf 792721505279934484) (lf 2023669) (lf 2023669))) (node (node (lf 84023517546404981246148614) (lf 98964099989509) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124557991190806554) (lf 9371954891426951331886) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1810587) (lf 1044959917515800588) (lf 1810587) (lf 1810587)) (node (lf 17249067247) (lf 1153025968278323222) (lf 17249067247) (lf 17249067247))) (node (node (lf 125906229502117) (lf 1144037459110920199) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681115941660810297348) (lf 1144013269855305780) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 107598678076771388835266596) (lf 1022435873809694758) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3391789) (lf 936857584882286662) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1630343) (lf 3514795) (lf 972881985733853246) (lf 1630343)) (node (lf 8707709974640019669132) (lf 1080981565829988382) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 8265069198701746569292) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584210991) (lf 855787292689154060) (lf 7584210991) (lf 7584210991))) (node (node (lf 927837190347636870) (lf 139647037456414) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 11363716797751741530132) (lf 8265105209906579554348) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762974726248130400632900) (lf 1080990361923141716) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852564533) (lf 6494001592850987663380) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780629) (lf 131950321729590) (lf 10805780629) (lf 10805780629)) (node (lf 12685058221) (lf 1144013269854765108) (lf 12685058221) (lf 12685058221)) (node (lf 1843415) (lf 1022425976996937748) (lf 1843415) (lf 1843415)) (node (lf 3514795) (lf 846773497304055834) (lf 3514795) (lf 3514795))) (node (node (lf 1035920284480454790) (lf 810742494416699422) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 98531217785703672605851654) (lf 113257751363638) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777063) (lf 1022421581366280248) (lf 131407277777063) (lf 131407277777063)) (node (lf 3424567) (lf 7231916400593078714404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3285391) (lf 1153049060707205182) (lf 1646725)) (node (lf 105015240155279) (lf 6862972516317008347180) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027448523) (lf 8486511192379956658252) (lf 14027448523) (lf 14027448523)) (node (lf 16040714415) (lf 6493929531958414721038) (lf 16040714415) (lf 16040714415))) (node (node (lf 14027071633) (lf 94566926450732) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 1080958476622889004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311441649815) (lf 8486529217773582450784) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114783975) (lf 990895282047385620) (lf 17114783975) (lf 17114783975))) (node (node (lf 156136825372692) (lf 112159246417996) (lf 156136825372692) (lf 156136825372692)) (node (lf 34638576082975) (lf 918833288083767348) (lf 34638576082975) (lf 34638576082975)) (node (lf 193520556802128) (lf 124805308432410) (lf 193520556802128) (lf 193520556802128)) (node (lf 3195157) (lf 972868789715271718) (lf 3195157) (lf 3195157))) (node (node (lf 12416524455) (lf 95665565057054) (lf 12416524455) (lf 12416524455)) (node (lf 7047028805) (lf 1035953265466703926) (lf 7047028805) (lf 7047028805)) (node (lf 108807751488355205353373736) (lf 1022425980218163268) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178821) (lf 1153035864956862502) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 7969876242132420296752) (lf 1597573)) (node (lf 12550758539) (lf 139646432886814) (lf 12550758539) (lf 12550758539)) (node (lf 13893198019) (lf 8486430117691059191866) (lf 13893198019) (lf 13893198019)) (node (lf 1958115) (lf 1153002877862707212) (lf 1958115) (lf 1958115))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 1035922479140749356) (lf 7583703085) (lf 7583703085)) (node (lf 132505178595533) (lf 8486466157483194499150) (lf 132505178595533) (lf 132505178595533)) (node (lf 9445818464107210014896) (lf 140750105985038) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 99516071190675) (lf 837768495663366196) (lf 99516071190675) (lf 99516071190675)) (node (lf 8120639513) (lf 837765196256067630) (lf 8120639513) (lf 8120639513)) (node (lf 103971162662587912732344344) (lf 1022401787203895308) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 140753864851644) (lf 891800697216483350) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 11208532131) (lf 139646903238740) (lf 11208532131) (lf 11208532131)) (node (lf 21475295280) (lf 8486511179185817124916) (lf 21475295280) (lf 21475295280)) (node (lf 9445746396616225063072) (lf 124807187562532) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3178789) (lf 17181409440) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155205) (lf 3539287) (lf 1153025970560024632) (lf 1155205)) (node (lf 103915728511141) (lf 1144026463994478622) (lf 103915728511141) (lf 103915728511141)) (node (lf 100344827939107644646129676) (lf 8486529196882861523002) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177933) (lf 140748226920460) (lf 16175177933) (lf 16175177933))) (node (node (lf 43433863553039) (lf 102263507337246) (lf 43433863553039) (lf 43433863553039)) (node (lf 3959873587) (lf 8412634126500250615852) (lf 3959873587) (lf 3959873587)) (node (lf 14430134467) (lf 1080981565829988436) (lf 14430134467) (lf 14430134467)) (node (lf 2023651) (lf 882793497827508244) (lf 2023651) (lf 2023651))) (node (node (lf 117657878806662) (lf 1144013270325116980) (lf 117657878806662) (lf 117657878806662)) (node (lf 103916399648923) (lf 9372026949020989390894) (lf 103916399648923) (lf 103916399648923)) (node (lf 1663131) (lf 1022413881966198798) (lf 1663131) (lf 1663131)) (node (lf 17114783935) (lf 1153049058022850582) (lf 17114783935) (lf 17114783935))) (node (node (lf 8412526040113556504708) (lf 1080989263955099748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 918844288368394372) (lf 1080966172666970166) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 134705812644005) (lf 124807187660848) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522861) (lf 972891879459455056) (lf 3522861) (lf 3522861)))) (node (node (node (lf 598033) (lf 3457381) (lf 990899682778251332) (lf 598033)) (node (lf 26941189316623) (lf 123153356161054) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 1008918473160163404) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735119) (lf 1153025967607234572) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957263) (lf 94561624227845) (lf 5435957263) (lf 5435957263)) (node (lf 101716973740181) (lf 9371909854331165917228) (lf 101716973740181) (lf 101716973740181)) (node (lf 1761367) (lf 1144046255204073556) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 1153018271562596372) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 139647037456438) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 8412553066105004310580) (lf 4228341807) (lf 4228341807)) (node (lf 17114603735) (lf 1044959918052671508) (lf 17114603735) (lf 17114603735)) (node (lf 3211529) (lf 1153025968546758682) (lf 3211529) (lf 3211529))) (node (node (lf 2751782949) (lf 94563637493790) (lf 2751782949) (lf 2751782949)) (node (lf 7896134315035445444742) (lf 131948912214070) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805189808295) (lf 1022435875017654328) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391803) (lf 7231952429390097743908) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1384601) (lf 3457393) (lf 8117540277710028996676) (lf 1384601)) (node (lf 105015105904783) (lf 8855220876281263800364) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 8486529206778466173004) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992432) (lf 792721504877281294) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812111379) (lf 837765197128482862) (lf 1812111379) (lf 1812111379)) (node (lf 34638441930791) (lf 6862999539014284247086) (lf 34638441930791) (lf 34638441930791)) (node (lf 118211661586583) (lf 8855473106447699329120) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 7969849205141493235732) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 17044242358287) (lf 112159112495180) (lf 17044242358287) (lf 17044242358287)) (node (lf 69823216672815) (lf 8855364995867386429492) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305041) (lf 124805576917028) (lf 15101305041) (lf 15101305041)) (node (lf 3326229) (lf 855780696961564720) (lf 3326229) (lf 3326229))) (node (node (lf 15637749925) (lf 918833285130780702) (lf 15637749925) (lf 15637749925)) (node (lf 13490512069) (lf 1080990361923141686) (lf 13490512069) (lf 13490512069)) (node (lf 8855486620552901755048) (lf 140752723673156) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342661) (lf 7010591507102250238000) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 548869) (lf 3342663) (lf 855787295105073200) (lf 548869)) (node (lf 3154485291) (lf 1080962874132037662) (lf 3154485291) (lf 3154485291)) (node (lf 14564270277) (lf 139646433427510) (lf 14564270277) (lf 14564270277)) (node (lf 892971) (lf 1044959922079203408) (lf 892971) (lf 892971))) (node (node (lf 1812045835) (lf 3506547) (lf 1153035867104346182) (lf 1812045835)) (node (lf 8781442908838841073806) (lf 810742496564248620) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893165199) (lf 1035940072535146572) (lf 13893165199) (lf 13893165199)) (node (lf 141303419363537) (lf 972865489972428814) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 1026916381478387758) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855638) (lf 9371756733043346669614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076770979996205891734) (lf 1144037459111116896) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 13872496542763149099064) (lf 1153040261795479572) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1288063580369010710) (lf 113258758340686) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 139650796044462) (lf 1026919677798547508) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101272225) (lf 124807321747518) (lf 15101272225) (lf 15101272225)) (node (lf 3293463) (lf 103366442352696) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1204363) (lf 3375445) (lf 1153040263674527792) (lf 1204363)) (node (lf 26941055082509) (lf 1026922976333217822) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1080966172667183162) (lf 1679437) (lf 1679437)) (node (lf 1663147) (lf 747685508469276684) (lf 1663147) (lf 1663147))) (node (node (lf 81000834017446539126980612) (lf 3441023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 132503030833321) (lf 837764094328520748) (lf 132503030833321) (lf 132503030833321)) (node (lf 132506252353741) (lf 8855446074954330406990) (lf 132506252353741) (lf 132506252353741)) (node (lf 958515) (lf 1153035863346249742) (lf 958515) (lf 958515))) (node (node (lf 98966248267908) (lf 98964972666932) (lf 98966248267908) (lf 98966248267908)) (node (lf 12416516248) (lf 9371864819434403758126) (lf 12416516248) (lf 12416516248)) (node (lf 1008925627905540248) (lf 1022418279878557708) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1720444884832141422) (lf 140748227002390) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1351717) (lf 117656670634070) (lf 1351717) (lf 1351717)) (node (lf 13624729795) (lf 1026919679140855860) (lf 13624729795) (lf 13624729795)) (node (lf 1859779) (lf 1022438072698765348) (lf 1859779) (lf 1859779)) (node (lf 3162407) (lf 990896382364319806) (lf 3162407) (lf 3162407)))) (node (node (node (lf 122887) (lf 3293529) (lf 1153035866164822072) (lf 122887)) (node (lf 130304007577741) (lf 117653516222494) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1035930176930496570) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941709) (lf 7231916387398939181068) (lf 1941709) (lf 1941709))) (node (node (lf 81605370651179753903570950) (lf 117656804573214) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 12148170899) (lf 927836089292013612) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369477) (lf 1080987063388209236) (lf 48933972369477) (lf 48933972369477)) (node (lf 1728691) (lf 1044923084413141012) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 113258757996598) (lf 3825410069) (lf 3825410069)) (node (lf 855787295844221082) (lf 98961684086836) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321749) (lf 140752723230734) (lf 6510321749) (lf 6510321749)) (node (lf 17248952545) (lf 882793498230161434) (lf 17248952545) (lf 17248952545))) (node (node (lf 56628540203047) (lf 1080990363332509798) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1008918473160097846) (lf 1630279) (lf 1630279)) (node (lf 9003074083391570215076) (lf 1022435874480783408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375413) (lf 140751985180760) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1187975) (lf 3457383) (lf 140751985410136) (lf 1187975)) (node (lf 91277957943849737030778894) (lf 1144039658134208542) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854109071898083468) (lf 1144026463994544204) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16175194319) (lf 1153040261258608652) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715087) (lf 94566926155820) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 8486529189186280128556) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 9371954913417183887446) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8121147447) (lf 8117396136133673811988) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 8523341879) (lf 7600977391653600460852) (lf 8523341879) (lf 8523341879)) (node (lf 17114521807) (lf 1022418280549646358) (lf 17114521807) (lf 17114521807)) (node (lf 3195149) (lf 828752502127525924) (lf 3195149) (lf 3195149))) (node (node (lf 3825541157) (lf 1144008871808172062) (lf 3825541157) (lf 3825541157)) (node (lf 1646665) (lf 1080981565829988406) (lf 1646665) (lf 1646665)) (node (lf 9076870067985174806694) (lf 140749837197368) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3350935) (lf 846773498109362214) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 286739) (lf 3457357) (lf 972880885416919088) (lf 286739)) (node (lf 11745468587) (lf 112155286749214) (lf 11745468587) (lf 11745468587)) (node (lf 15638143177) (lf 8265060181606887161914) (lf 15638143177) (lf 15638143177)) (node (lf 811051) (lf 140752723837016) (lf 811051) (lf 811051))) (node (node (lf 11476770955) (lf 3408249) (lf 8560262142076933308496) (lf 11476770955)) (node (lf 1450033) (lf 810742498980167724) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1144026463994839116) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419347153) (lf 1153011674090078222) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12013756563) (lf 1080959577141149742) (lf 12013756563) (lf 12013756563)) (node (lf 31339772813353) (lf 1080959575597170734) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769431) (lf 1080990362460094566) (lf 66526963769431) (lf 66526963769431)) (node (lf 17248985277) (lf 7969687076654419230742) (lf 17248985277) (lf 17248985277))) (node (node (lf 10805772432) (lf 123154362794068) (lf 10805772432) (lf 10805772432)) (node (lf 139650796044462) (lf 1144013269855010868) (lf 139650796044462) (lf 139650796044462)) (node (lf 123709890961569) (lf 124809066578008) (lf 123709890961569) (lf 123709890961569)) (node (lf 3473693) (lf 990893083829436472) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1597587) (lf 3490133) (lf 882808893406216248) (lf 1597587)) (node (lf 11068532857727317475340) (lf 1144016568389681182) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 44535388872717) (lf 8486466146488078221370) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 855771899526365196) (lf 7584194637) (lf 7584194637))) (node (node (lf 918813498284261508) (lf 139647037456389) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8855234388183685070992) (lf 8855274919476792344620) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 8855378520966094717072) (lf 1035941172046774350) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811059) (lf 7969669061156398088212) (lf 811059) (lf 811059))) (node (node (lf 47832447049751) (lf 1008905281637974068) (lf 47832447049751) (lf 47832447049751)) (node (lf 11585104751532957909018) (lf 8265105211006091182126) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123159866572952) (lf 1022431474018287628) (lf 123159866572952) (lf 123159866572952)) (node (lf 14093884496544902529086) (lf 7674701301061115166742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88255274414891845003001860) (lf 123154228772960) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 55531042086981) (lf 9371981916323250487348) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930162274341) (lf 1022421580158320678) (lf 59930162274341) (lf 59930162274341)) (node (lf 3309863) (lf 972885282389688388) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1171591) (lf 3408225) (lf 1153042463234687032) (lf 1171591)) (node (lf 8707709976289488486564) (lf 8053751838) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1144016568390189114) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584211047) (lf 7231952416195958210572) (lf 7584211047) (lf 7584211047))) (node (node (lf 927820697673220230) (lf 131950455947294) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1482805) (lf 1080958476085788716) (lf 1482805) (lf 1482805)) (node (lf 51133264076821) (lf 1080989262411497556) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 7010501419716539875348) (lf 8121131093) (lf 8121131093))) (node (node (lf 10805780631) (lf 123154228576310) (lf 10805780631) (lf 10805780631)) (node (lf 103916399665325) (lf 1035926877187260468) (lf 103916399665325) (lf 103916399665325)) (node (lf 1843421) (lf 1022413882368851988) (lf 1843421) (lf 1843421)) (node (lf 3326211) (lf 1044923084815794202) (lf 3326211) (lf 3326211))) (node (node (lf 88859811120685952419553286) (lf 1144046255808168048) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 56630687883331) (lf 1144026463994478646) (lf 56630687883331) (lf 56630687883331)) (node (lf 108203214782563847118798886) (lf 124807187726392) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3522869) (lf 7969741127546529169444) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1187973) (lf 3359083) (lf 7969930293024530235454) (lf 1187973)) (node (lf 105015240155303) (lf 1144046255204073502) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551566) (lf 8855401037858544992332) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040911023) (lf 6493920524759159963662) (lf 16040911023) (lf 16040911023))) (node (node (lf 11879456909) (lf 1035922481221517356) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 8855473077860397006892) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16577667287) (lf 1080981566367072342) (lf 16577667287) (lf 16577667287)) (node (lf 7986798679) (lf 882808890990297108) (lf 7986798679) (lf 7986798679))) (node (node (lf 6241345549) (lf 102263642062906) (lf 6241345549) (lf 6241345549)) (node (lf 34638576148527) (lf 8412634130898297126964) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401323098192) (lf 1022435872735952918) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3260687) (lf 828753601639153702) (lf 3260687) (lf 3260687))) (node (node (lf 7046897705) (lf 95663149137950) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 1080987063388209206) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 118759873077336) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473729) (lf 140750106181670) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 7969849220534656024624) (lf 1138821)) (node (lf 12550791339) (lf 126450682740766) (lf 12550791339) (lf 12550791339)) (node (lf 13758980291) (lf 918836586618650682) (lf 13758980291) (lf 13758980291)) (node (lf 1941731) (lf 720657313635139596) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3506553) (lf 1153042465382170712) (lf 13624270987)) (node (lf 3288719377) (lf 94563637575724) (lf 3288719377) (lf 3288719377)) (node (lf 101553310987325458780586000) (lf 113257751412814) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 132506789224625) (lf 1153018271159943182) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5704458261) (lf 98959670804485) (lf 5704458261) (lf 5704458261)) (node (lf 8120639541) (lf 7896044228741662457902) (lf 8120639541) (lf 8120639541)) (node (lf 66526426865737) (lf 1022395190134030348) (lf 66526426865737) (lf 66526426865737)) (node (lf 16443482301) (lf 103364831658006) (lf 16443482301) (lf 16443482301))) (node (node (lf 123156108083344) (lf 131950455947348) (lf 123156108083344) (lf 123156108083344)) (node (lf 21475344440) (lf 963869284357554228) (lf 21475344440) (lf 21475344440)) (node (lf 141302345441489) (lf 1022408385884373028) (lf 141302345441489) (lf 141302345441489)) (node (lf 3440927) (lf 114361827065936) (lf 3440927) (lf 3440927)))) (node (node (node (lf 172037) (lf 3424599) (lf 7969849224932702535736) (lf 172037)) (node (lf 97318390292621) (lf 1008918473160097822) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 8855446063959214129210) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7315497005) (lf 972865489838211084) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 98965106622494) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 918828887621337132) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1008923970718318676) (lf 1728595) (lf 1728595)) (node (lf 2007267) (lf 828750302298963988) (lf 2007267) (lf 2007267))) (node (node (lf 83573018345606) (lf 98964972961844) (lf 83573018345606) (lf 83573018345606)) (node (lf 105016045559987) (lf 9371972905825460846638) (lf 105016045559987) (lf 105016045559987)) (node (lf 14832787611) (lf 140752723214348) (lf 14832787611) (lf 14832787611)) (node (lf 141304358887615) (lf 8117504223624242528278) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 6641602578041397330052) (lf 1144037459715145824) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115943860034904068) (lf 918836583665713206) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130307766132933) (lf 1044959919260631078) (lf 130307766132933) (lf 130307766132933)) (node (lf 3440941) (lf 990900780410830918) (lf 3440941) (lf 3440941)))) (node (node (node (lf 139271) (lf 3375461) (lf 140750240579646) (lf 139271)) (node (lf 8707709976289488437388) (lf 117655797940254) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793800333) (lf 927853681478058060) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523735143) (lf 990895281510514700) (lf 8523735143) (lf 8523735143))) (node (node (lf 1187857) (lf 783720902088310828) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 8412679162496524402732) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974726248130400632852) (lf 126451891093588) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 6789194534027151147028) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393365) (lf 131950455947318) (lf 12416393365) (lf 12416393365)) (node (lf 103916332548268) (lf 7527109350565335220276) (lf 103916332548268) (lf 103916332548268)) (node (lf 1843407) (lf 1022431474555158548) (lf 1843407) (lf 1843407)) (node (lf 3547567) (lf 1153018271965249562) (lf 3547567) (lf 3547567))) (node (node (lf 1035923583082487942) (lf 94561624227870) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 98531217821732469624815622) (lf 123151745450038) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 135805324288199) (lf 1022424879901212728) (lf 135805324288199) (lf 135805324288199)) (node (lf 3473719) (lf 8117360116132747804708) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253521) (lf 3375473) (lf 7969930296323065118788) (lf 1253521)) (node (lf 131404458762415) (lf 7527055302971760164908) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300559) (lf 8855446073854818779212) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 1153003977508569102) (lf 1974385) (lf 1974385))) (node (node (lf 14027202705) (lf 1144008872278605868) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 9372026947921477763116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804250415255) (lf 8855464099248444571744) (lf 135804250415255) (lf 135804250415255)) (node (lf 17114783959) (lf 1044938477575929876) (lf 17114783959) (lf 17114783959))) (node (node (lf 156136825372684) (lf 963882479503720524) (lf 156136825372684) (lf 156136825372684)) (node (lf 69823216705583) (lf 9371864822732938641460) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556769360) (lf 1022413882771505178) (lf 193520556769360) (lf 193520556769360)) (node (lf 3227925) (lf 990883188224786470) (lf 3227925) (lf 3227925))) (node (node (lf 15637749927) (lf 1144009971319816222) (lf 15637749927) (lf 15637749927)) (node (lf 5973352521) (lf 1080989262411497526) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 1022435875822960708) (lf 132506789404901) (lf 132506789404901)) (node (lf 3195205) (lf 1153040263003439142) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1153029268558086192) (lf 1138823)) (node (lf 6862972516324592599178) (lf 918836583665713182) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695947) (lf 8855364999165921312826) (lf 1695947) (lf 1695947)) (node (lf 1958091) (lf 720658413146783756) (lf 1958091) (lf 1958091))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 7583703081) (lf 1080958476085542956) (lf 7583703081) (lf 7583703081)) (node (lf 132505178595529) (lf 8855401038958056620110) (lf 132505178595529) (lf 132505178595529)) (node (lf 8892402629997261095088) (lf 1153025967741452302) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 810731505810817156) (lf 918833288956182580) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 94300641405253634983526424) (lf 9371783754641110941742) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048106303450790821912) (lf 124805308317708) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 140753864720572) (lf 936836693490270230) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 11476967587) (lf 1008923973201428566) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 8855446060660679245876) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 1022424878559035428) (lf 827491) (lf 827491)) (node (lf 3195173) (lf 882809991307231294) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1220741) (lf 3178841) (lf 7969876246530466807864) (lf 1220741)) (node (lf 97318390243469) (lf 1008919572671741982) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939109294114897932) (lf 8855464078357723643962) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175177901) (lf 6789140486433576091660) (lf 16175177901) (lf 16175177901))) (node (node (lf 25840603750411) (lf 102263641554974) (lf 25840603750411) (lf 25840603750411)) (node (lf 3959840803) (lf 8855355984270085161004) (lf 3959840803) (lf 3959840803)) (node (lf 14430134419) (lf 117655797940308) (lf 14430134419) (lf 14430134419)) (node (lf 2023635) (lf 891800697082265620) (lf 2023635) (lf 2023635))) (node (node (lf 1253401) (lf 102263507337270) (lf 1253401) (lf 1253401)) (node (lf 103916399583387) (lf 1144009971320422446) (lf 103916399583387) (lf 103916399583387)) (node (lf 14161633435) (lf 1022418280012775438) (lf 14161633435) (lf 14161633435)) (node (lf 17114718399) (lf 792721505682587674) (lf 17114718399) (lf 17114718399))) (node (node (lf 8412526040113757855876) (lf 125353252028516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8412634141899923931268) (lf 102262634922038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108474179749) (lf 1022421580829409328) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408175) (lf 990906277968969808) (lf 3408175) (lf 3408175)))) (node (node (node (lf 335897) (lf 3506533) (lf 140750643232836) (lf 335897)) (node (lf 34637904994319) (lf 1144037459110920222) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1026932871938080844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735087) (lf 8117450174931155845132) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288473613) (lf 94566925910060) (lf 3288473613) (lf 3288473613)) (node (lf 103915996995733) (lf 8412724198492798189612) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106587159) (lf 139646433427540) (lf 48934106587159) (lf 48934106587159)) (node (lf 2023543) (lf 846777894947979284) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 918836587491065914) (lf 14564139161) (lf 14564139161)) (node (lf 4228341791) (lf 8486340042399976734772) (lf 4228341791) (lf 4228341791)) (node (lf 17114603727) (lf 140752723279892) (lf 17114603727) (lf 17114603727)) (node (lf 3227913) (lf 8117504225823265783834) (lf 3227913) (lf 3227913))) (node (node (lf 3288670247) (lf 1008900880973791262) (lf 3288670247) (lf 3288670247)) (node (lf 8486430125394151096454) (lf 8053751862) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266394310) (lf 972878682836893752) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440955) (lf 8117396144929766834212) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1646745) (lf 3482023) (lf 8560262135479863541828) (lf 1646745)) (node (lf 105015105872015) (lf 783720901215895596) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730831) (lf 8855464088253328293964) (lf 16040730831) (lf 16040730831)) (node (lf 111225344864161882050265136) (lf 103364831592462) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1812127763) (lf 927837189676056622) (lf 1812127763) (lf 1812127763)) (node (lf 34638441930775) (lf 7527082325669036064814) (lf 34638441930775) (lf 34638441930775)) (node (lf 16577650887) (lf 1035951067651424352) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164312) (lf 8560145015501272629268) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 34636696870935) (lf 1144026464598868044) (lf 34636696870935) (lf 34636696870935)) (node (lf 69823216672799) (lf 927840487338524724) (lf 69823216672799) (lf 69823216672799)) (node (lf 17248821469) (lf 124805711134758) (lf 17248821469) (lf 17248821469)) (node (lf 3162391) (lf 936845490254381104) (lf 3162391) (lf 3162391))) (node (node (lf 12416589993) (lf 98961684070430) (lf 12416589993) (lf 12416589993)) (node (lf 14027399367) (lf 126451891093558) (lf 14027399367) (lf 14027399367)) (node (lf 1049465172316979368) (lf 1022431477910601798) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3162439) (lf 7231952435987167510576) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 155659) (lf 3375437) (lf 882808892869345328) (lf 155659)) (node (lf 3959791659) (lf 98964099989534) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 7600977394952135344186) (lf 15638012101) (lf 15638012101)) (node (lf 909411) (lf 140752723771472) (lf 909411) (lf 909411))) (node (node (lf 1812062219) (lf 3539315) (lf 1153040265150922822) (lf 1812062219)) (node (lf 8781505959783715651726) (lf 8264952087519248678956) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040714383) (lf 9371981929517390020684) (lf 16040714383) (lf 16040714383)) (node (lf 141303419363505) (lf 990879888481943566) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 1035923580733145134) (lf 10403111059) (lf 10403111059)) (node (lf 93696104730988573316399126) (lf 837765192095285294) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 9371981942711529554020) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 1153042460818767892) (lf 1040507) (lf 1040507))) (node (node (lf 1288063580369010702) (lf 1144027564110495822) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 17047216314) (lf 1035926877187506228) (lf 17047216314) (lf 17047216314)) (node (lf 17248821457) (lf 124807724400708) (lf 17248821457) (lf 17248821457)) (node (lf 3326231) (lf 855785095008075832) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1335435) (lf 3391829) (lf 1153042462697816112) (lf 1335435)) (node (lf 11068262641749675245580) (lf 1035930175722176542) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388921869) (lf 102262635135034) (lf 44535388921869) (lf 44535388921869)) (node (lf 1071986468854513834) (lf 792721504743063564) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 112711552835723) (lf 3473791) (lf 112711552835723) (lf 112711552835723)) (node (lf 132503030833297) (lf 8264979109117012951084) (lf 132503030833297) (lf 132503030833297)) (node (lf 123709085556881) (lf 1008919574282502222) (lf 123709085556881) (lf 123709085556881)) (node (lf 974947) (lf 1153040261392826382) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 98961684070407) (lf 1237015) (lf 1237015)) (node (lf 101716906541208) (lf 1008901980485746734) (lf 101716906541208) (lf 101716906541208)) (node (lf 123159866687640) (lf 1022421578413490188) (lf 123159866687640) (lf 123159866687640)) (node (lf 14093884496544902529086) (lf 846773497035620374) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 55528894308389) (lf 1144031962157006934) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161633475) (lf 9371972909123995729972) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 1044959919126413348) (lf 1859747) (lf 1859747)) (node (lf 3211559) (lf 1044939577892864062) (lf 3211559) (lf 3211559)))) (node (node (node (lf 188423) (lf 3342681) (lf 8117540271112959230008) (lf 188423)) (node (lf 103915460010125) (lf 123151745450014) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 9371981919621785370682) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941677) (lf 1153018271025725452) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723237347941498886) (lf 123154362794014) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550824099) (lf 963864884029325356) (lf 12550824099) (lf 12550824099)) (node (lf 48933972369429) (lf 123153356161108) (lf 48933972369429) (lf 48933972369429)) (node (lf 1108019663920054450) (lf 140748226986004) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 5972893717) (lf 8926167094) (lf 5972893717) (lf 5972893717)) (node (lf 855787295844155546) (lf 963869282075590708) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510321741) (lf 1022399588717477908) (lf 6510321741) (lf 6510321741)) (node (lf 141304291786976) (lf 936836693758705690) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 88858040197222780681601030) (lf 126452763656294) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 47834058006599) (lf 1026932871938015286) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1044959919931719728) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 1044956070567280732) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1253511) (lf 3506535) (lf 140752253845596) (lf 1253511)) (node (lf 97318524510375) (lf 1080990361923141662) (lf 97318524510375) (lf 97318524510375)) (node (lf 1695823) (lf 8265105227498765598796) (lf 1695823) (lf 1695823)) (node (lf 16175194287) (lf 1153042460281896972) (lf 16175194287) (lf 16175194287))) (node (node (lf 11879456911) (lf 1008900883591462956) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 8855464070661142249516) (lf 134702591025317) (lf 134702591025317)) (node (lf 12618104419557713690646) (lf 8486529212276024311894) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 8523800679) (lf 8560117993903508357140) (lf 8523800679) (lf 8523800679))) (node (node (lf 102264984453258) (lf 1080966174076698682) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228243487) (lf 918833285667848244) (lf 4228243487) (lf 4228243487)) (node (lf 139653010866382) (lf 124807187447830) (lf 139653010866382) (lf 139653010866382)) (node (lf 3244301) (lf 103365100175396) (lf 3244301) (lf 3244301))) (node (node (lf 7046766629) (lf 810743593928343582) (lf 7046766629) (lf 7046766629)) (node (lf 4899528773) (lf 117655797940278) (lf 4899528773) (lf 4899528773)) (node (lf 1908841) (lf 140752723574840) (lf 1908841) (lf 1908841)) (node (lf 3375425) (lf 1153018272770555942) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548883) (lf 3490125) (lf 990895283926433840) (lf 548883)) (node (lf 12550774955) (lf 5637586974) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 8412634134196832010298) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 1044959922884509788) (lf 614443) (lf 614443))) (node (node (lf 13624254603) (lf 3424633) (lf 1153040265822011472) (lf 13624254603)) (node (lf 26941189365801) (lf 9371756731943835041836) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434573) (lf 963883575726997582) (lf 62127843434573) (lf 62127843434573)) (node (lf 141303419347121) (lf 1153012773601722382) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161240211) (lf 95666438078510) (lf 14161240211) (lf 14161240211)) (node (lf 66524279136309) (lf 1144009971319881774) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332287332425) (lf 9372026979807314968678) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248919773) (lf 1153006177068728342) (lf 17248919773) (lf 17248919773))) (node (node (lf 123156108083344) (lf 125353251864660) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228325425) (lf 8265105214304626065460) (lf 4228325425) (lf 4228325425)) (node (lf 141302345474257) (lf 124809335013468) (lf 141302345474257) (lf 141302345474257)) (node (lf 3490077) (lf 140749837697080) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597603) (lf 3539285) (lf 972880885953790008) (lf 1597603)) (node (lf 11068532859376786243596) (lf 927853678659469342) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132727140365) (lf 9371909862027747311674) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584194605) (lf 882793497290637324) (lf 7584194605) (lf 7584194605))) (node (node (lf 7527046280383705464964) (lf 94567060045854) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1080961229026328720) (lf 837764096744439852) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906966672) (lf 1080977168320561230) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 679987) (lf 720660612706942996) (lf 679987) (lf 679987))) (node (node (lf 84022336846697872777953286) (lf 1026919680013271092) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 8855446057362144362542) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1810643) (lf 1022435872064864268) (lf 1810643) (lf 1810643)) (node (lf 17249067255) (lf 7969849206241004863510) (lf 17249067255) (lf 17249067255))) (node (node (lf 125905424130211) (lf 123154362990688) (lf 125905424130211) (lf 125905424130211)) (node (lf 97926090784102505085681668) (lf 1080962874669400116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 107598678076773038304280644) (lf 1022424878693253158) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326247) (lf 990899680899203140) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1237127) (lf 3440993) (lf 1153049060304551992) (lf 1237127)) (node (lf 8707655931444491223180) (lf 139646433132574) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121510062301325) (lf 927853679062138956) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523751535) (lf 8117396131735627300876) (lf 8523751535) (lf 8523751535))) (node (node (lf 7600842263877932630150) (lf 9060679710) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339638464533) (lf 94566053740588) (lf 31339638464533) (lf 31339638464533)) (node (lf 48933972254741) (lf 125352379449428) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 8117306064141126238228) (lf 8121131061) (lf 8121131061))) (node (node (lf 12416393367) (lf 123154362794038) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 1080962874132054068) (lf 12685107381) (lf 12685107381)) (node (lf 1810637) (lf 1022418280415428628) (lf 1810637) (lf 1810637)) (node (lf 3416479) (lf 140748227035162) (lf 3416479) (lf 3416479))) (node (node (lf 783718705347707014) (lf 139646903238776) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 56630687948871) (lf 1008919572671742006) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563297027211302) (lf 103366442049592) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3359031) (lf 846773497975144484) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1253509) (lf 3391851) (lf 8117540274411494113342) (lf 1253509)) (node (lf 97318524477583) (lf 139646433427486) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920480632667160590) (lf 963882478497087564) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 17114718415) (lf 1153002877996924942) (lf 17114718415) (lf 17114718415))) (node (node (lf 14026940557) (lf 1080958477495304236) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1035922480349102124) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384919) (lf 9372026971011221946454) (lf 14564384919) (lf 14564384919)) (node (lf 7986798647) (lf 936852086518841364) (lf 7986798647) (lf 7986798647))) (node (node (lf 6241296397) (lf 1144016568860000314) (lf 6241296397) (lf 6241296397)) (node (lf 34638576148511) (lf 8486421107193269551156) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401323098192) (lf 1044959918186889238) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326223) (lf 855775199403425830) (lf 3326223) (lf 3326223))) (node (node (lf 11342766245) (lf 1008901980485435422) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 123153356161078) (lf 5436416069) (lf 5436416069)) (node (lf 66528037642343) (lf 127558584074344) (lf 66528037642343) (lf 66528037642343)) (node (lf 3522881) (lf 1153025969352065062) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 8117423173124600873008) (lf 1204357)) (node (lf 11745452171) (lf 131948911968286) (lf 11745452171) (lf 11745452171)) (node (lf 1679563) (lf 9371864826031473524794) (lf 1679563) (lf 1679563)) (node (lf 1941707) (lf 6789068428839538032652) (lf 1941707) (lf 1941707))) (node (node (lf 11476885643) (lf 3539321) (lf 1153049062452035672) (lf 11476885643)) (node (lf 7583703087) (lf 1008900880973873196) (lf 7583703087) (lf 7583703087)) (node (lf 101553901283135817486237712) (lf 1144027563506171982) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 141303419117745) (lf 7010591488410552565774) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5704687637) (lf 98964972421172) (lf 5704687637) (lf 5704687637)) (node (lf 66524279119913) (lf 8264979110216524578862) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526426865689) (lf 1022398488668962828) (lf 66526426865689) (lf 66526426865689)) (node (lf 15906611389) (lf 855771900197453846) (lf 15906611389) (lf 15906611389))) (node (node (lf 123156108083344) (lf 8926462036) (lf 123156108083344) (lf 123156108083344)) (node (lf 21475344432) (lf 9371909858729212428340) (lf 21475344432) (lf 21475344432)) (node (lf 141302345441441) (lf 1022413883442593828) (lf 141302345441441) (lf 141302345441441)) (node (lf 3490079) (lf 118759873577048) (lf 3490079) (lf 3490079)))) (node (node (node (lf 303109) (lf 3473751) (lf 8117423177522647384120) (lf 303109)) (node (lf 95119232770189) (lf 1080976068271767582) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827885064449117683724) (lf 1008908579166224442) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16175177957) (lf 990879888347725836) (lf 16175177957) (lf 16175177957))) (node (node (lf 25840603766799) (lf 3624124421) (lf 25840603766799) (lf 25840603766799)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 5839167571) (lf 1026938369496236116) (lf 5839167571) (lf 5839167571)) (node (lf 2007251) (lf 103364831641620) (lf 2007251) (lf 2007251))) (node (node (lf 963853893275631750) (lf 98964099989511) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559979) (lf 9371981913024715604014) (lf 105016045559979) (lf 105016045559979)) (node (lf 14832722075) (lf 1022399588314824718) (lf 14832722075) (lf 14832722075)) (node (lf 17249067199) (lf 1153035863883120662) (lf 17249067199) (lf 17249067199))) (node (node (lf 8412490009117514285188) (lf 1035953267547095140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125907840311491) (lf 102260219002934) (lf 125907840311491) (lf 125907840311491)) (node (lf 130307766132901) (lf 140752723427366) (lf 130307766132901) (lf 130307766132901)) (node (lf 3457325) (lf 1044943975939375174) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3391845) (lf 936856487249707076) (lf 204817)) (node (lf 1433647) (lf 1144031961552699422) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9371873843126332932172) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449927759) (lf 140750105968652) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140973581) (lf 783720902222528556) (lf 1140973581) (lf 1140973581)) (node (lf 11363716797751741415444) (lf 8855401020266358947884) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 102762974708232082422267924) (lf 1144040757645852756) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007269) (lf 846773496901402644) (lf 2007269) (lf 2007269))) (node (node (lf 14563877013) (lf 8926462006) (lf 14563877013) (lf 14563877013)) (node (lf 1564735) (lf 837768492375031860) (lf 1564735) (lf 1564735)) (node (lf 2089185) (lf 1022435872601735188) (lf 2089185) (lf 2089185)) (node (lf 3383707) (lf 7010591495007622332442) (lf 3383707) (lf 3383707))) (node (node (lf 1035923583015338118) (lf 837764092583575582) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 98531217821735768226848774) (lf 125351037141046) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288167) (lf 1022431476971077688) (lf 135805324288167) (lf 135805324288167)) (node (lf 3309881) (lf 1153018272636338212) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384593) (lf 3408241) (lf 8560226106682844512324) (lf 1384593)) (node (lf 131403519221903) (lf 8264925065921484406828) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448519) (lf 1008918474770874444) (lf 14027448519) (lf 14027448519)) (node (lf 62129454063665) (lf 720660612304289806) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1204243) (lf 810743599364210734) (lf 1204243) (lf 1204243)) (node (lf 9002857885867424645268) (lf 1144008871808794668) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14430134471) (lf 1026943868396666976) (lf 14430134471) (lf 14430134471)) (node (lf 16577781975) (lf 140750106034196) (lf 16577781975) (lf 16577781975))) (node (node (lf 1279072873453092876) (lf 1026932874152804428) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 69823216705567) (lf 927840484922605620) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401323098192) (lf 1022418280818081818) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3277077) (lf 828759099197292592) (lf 3277077) (lf 3277077))) (node (node (lf 11879653541) (lf 98959670804510) (lf 11879653541) (lf 11879653541)) (node (lf 7047094345) (lf 125352379449398) (lf 7047094345) (lf 7047094345)) (node (lf 1080992019110461640) (lf 1022438074846249028) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227973) (lf 1153049059096592422) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 1153030368069730352) (lf 1204359)) (node (lf 1417261) (lf 102260219002910) (lf 1417261) (lf 1417261)) (node (lf 13893197963) (lf 9371873833230728282170) (lf 13893197963) (lf 13893197963)) (node (lf 1958059) (lf 7969669056758351577100) (lf 1958059) (lf 1958059))) (node (node (lf 3020038157) (lf 3359103) (lf 3020038157) (lf 3020038157)) (node (lf 7583703057) (lf 94566053494828) (lf 7583703057) (lf 7583703057)) (node (lf 123709085573265) (lf 963883578008715342) (lf 123709085573265) (lf 123709085573265)) (node (lf 9445818464107209818288) (lf 1153029266276384782) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 83572884127876) (lf 927840488210939956) (lf 83572884127876) (lf 83572884127876)) (node (lf 12416614568) (lf 918829987132964910) (lf 12416614568) (lf 12416614568)) (node (lf 103972048137830297584074776) (lf 1022407284762116108) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 140753327849660) (lf 972865490509299734) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 11476983971) (lf 1008923973335646294) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1008905280631341108) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 1022425978070679588) (lf 843875) (lf 843875)) (node (lf 3227941) (lf 891817190561988670) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1351813) (lf 3211609) (lf 8117450199120411656248) (lf 1351813)) (node (lf 130304007577765) (lf 1080977167783411742) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 1026922977675739194) (lf 121510062301387) (lf 121510062301387)) (node (lf 1941733) (lf 7231862344203410636812) (lf 1941733) (lf 1941733))) (node (node (lf 43432789794827) (lf 112159246352414) (lf 43432789794827) (lf 43432789794827)) (node (lf 3959840787) (lf 918828890037256236) (lf 3959840787) (lf 3959840787)) (node (lf 1728707) (lf 1144031961552699476) (lf 1728707) (lf 1728707)) (node (lf 2023603) (lf 936836693356052500) (lf 2023603) (lf 2023603))) (node (node (lf 1677910037) (lf 102263641554998) (lf 1677910037) (lf 1677910037)) (node (lf 105015911276699) (lf 837768490630168628) (lf 105015911276699) (lf 105015911276699)) (node (lf 120960373571738) (lf 1022421578547707918) (lf 120960373571738) (lf 120960373571738)) (node (lf 1153061708850118846) (lf 828750302701617178) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1368103) (lf 1144039658604183652) (lf 1368103) (lf 1368103)) (node (lf 1026930679425286276) (lf 1144016568389681206) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134705543946405) (lf 1022424879364341808) (lf 134705543946405) (lf 134705543946405)) (node (lf 3457327) (lf 140751448309840) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598041) (lf 3539301) (lf 140750777450566) (lf 598041)) (node (lf 34637770711055) (lf 1035953265466703902) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 1035940071327039564) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449731119) (lf 1153029266142167052) (lf 7449731119) (lf 7449731119))) (node (node (lf 5435957261) (lf 94561624227847) (lf 5435957261) (lf 5435957261)) (node (lf 99517816152213) (lf 8855446056262632734764) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 8412724221582542372950) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523817079) (lf 7010591491709087449108) (lf 8523817079) (lf 8523817079))) (node (node (lf 1269787) (lf 102263507550266) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 8855274923874838855732) (lf 8523341883) (lf 8523341883)) (node (lf 1761487) (lf 124805308399638) (lf 1761487) (lf 1761487)) (node (lf 3260681) (lf 1153035864151556122) (lf 3260681) (lf 3260681))) (node (node (lf 3825541159) (lf 1026915279751708702) (lf 3825541159) (lf 3825541159)) (node (lf 8486466154191170060422) (lf 139646433132598) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394278) (lf 990893079735795768) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473723) (lf 1153022670682914852) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1646761) (lf 3359091) (lf 1153040265016705092) (lf 1646761)) (node (lf 131404458745999) (lf 9371729710346070769708) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 1026932873280389196) (lf 14027448463) (lf 14027448463)) (node (lf 13577312605488510795824) (lf 855771899660582926) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 95666437783598) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 810743596075876398) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 9371981940512506298464) (lf 14430036119) (lf 14430036119)) (node (lf 13872496543863466164280) (lf 1153025968144105492) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 34636696870927) (lf 113258758045774) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216607263) (lf 9371873829932193398836) (lf 69823216607263) (lf 69823216607263)) (node (lf 15101304993) (lf 124806382223408) (lf 15101304993) (lf 15101304993)) (node (lf 3211543) (lf 972874287273410608) (lf 3211543) (lf 3211543))) (node (node (lf 15637815465) (lf 963869282075574302) (lf 15637815465) (lf 15637815465)) (node (lf 14564270279) (lf 1144040757645852726) (lf 14564270279) (lf 14564270279)) (node (lf 1080992019110232232) (lf 1022435875957178438) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3211591) (lf 8117396151526836600880) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 286731) (lf 3391821) (lf 891816092124102704) (lf 286731)) (node (lf 3959808043) (lf 1144013269854748702) (lf 3959808043) (lf 3959808043)) (node (lf 14564335817) (lf 918836584202731578) (lf 14564335817) (lf 14564335817)) (node (lf 909387) (lf 1022438076188426328) (lf 909387) (lf 909387))) (node (node (lf 9597722763) (lf 3252619) (lf 1153049061244076102) (lf 9597722763)) (node (lf 8781505959783715618958) (lf 8412526040109193527340) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781587041621250719886) (lf 1080976068808933452) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 132507191877809) (lf 1044923084010487822) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 1035923580867362862) (lf 12013723795) (lf 12013723795)) (node (lf 1515577) (lf 95663149203502) (lf 1515577) (lf 1515577)) (node (lf 53332287348821) (lf 9372026978707803340900) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 1153049057888632852) (lf 1007675) (lf 1007675))) (node (node (lf 1288063580368977934) (lf 117656670355540) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 139650796044462) (lf 1080962874132299828) (lf 139650796044462) (lf 139650796044462)) (node (lf 15101206689) (lf 124807858618438) (lf 15101206689) (lf 15101206689)) (node (lf 3375389) (lf 882806692772347960) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1597579) (lf 3424597) (lf 1153049059767681072) (lf 1597579)) (node (lf 11068532859376786292772) (lf 1080966172666970142) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 1144016568389894202) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 828750301762093068) (lf 1941613) (lf 1941613))) (node (node (lf 112711552868493) (lf 3506559) (lf 112711552868493) (lf 112711552868493)) (node (lf 797232803100295312) (lf 8412553061706957799468) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 8855446076609906966728) (lf 9371954909019137376334) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 974931) (lf 1153049057485979662) (lf 974931) (lf 974931))) (node (node (lf 47830836387863) (lf 98965106884660) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 1080959575597416494) (lf 1531963) (lf 1531963)) (node (lf 119311374549144) (lf 1022424876948422668) (lf 119311374549144) (lf 119311374549144)) (node (lf 1720444884832141374) (lf 1153018271696814102) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 55528894341157) (lf 1026943869403299936) (lf 55528894341157) (lf 55528894341157)) (node (lf 8338874188302428700867) (lf 8855473082258443518004) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 140752723410980) (lf 1876069) (lf 1876069)) (node (lf 3227943) (lf 140750240350270) (lf 3227943) (lf 3227943)))) (node (node (node (lf 319495) (lf 3318163) (lf 1153040264211398712) (lf 319495)) (node (lf 130304812884109) (lf 125351037141022) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 1080966173204283450) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 846777894411108364) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590043142) (lf 126452897726494) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12550824083) (lf 1008900880974118956) (lf 12550824083) (lf 12550824083)) (node (lf 46734814781461) (lf 1144037459110920276) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 6493992585651732906004) (lf 2007157) (lf 2007157))) (node (node (lf 5973155865) (lf 9060384822) (lf 5973155865) (lf 5973155865)) (node (lf 846779546229620890) (lf 1008905279020384308) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241820749) (lf 124805308383252) (lf 6241820749) (lf 6241820749)) (node (lf 3162371) (lf 972865490777735194) (lf 3162371) (lf 3162371))) (node (node (lf 88859811084653856798556166) (lf 1144040758250029158) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 56630687899719) (lf 1080976068271767606) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 140752723509296) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 140752253616220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3539303) (lf 140753059151976) (lf 1384583)) (node (lf 105015240155307) (lf 126451891093534) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535523106831) (lf 8412679180088710447180) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718439) (lf 1153049057351761932) (lf 17114718439) (lf 17114718439))) (node (node (lf 14026940559) (lf 1026915281966759980) (lf 14026940559) (lf 14026940559)) (node (lf 103915996881045) (lf 1026915281094344748) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564384979) (lf 1026938370838528086) (lf 14564384979) (lf 14564384979)) (node (lf 8523800663) (lf 1153022669609173012) (lf 8523800663) (lf 8523800663))) (node (node (lf 1812111373) (lf 1080966174210916410) (lf 1812111373) (lf 1812111373)) (node (lf 8523341871) (lf 7896125296833490157620) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 1022421579084578838) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 990882088713158692) (lf 3162383) (lf 3162383))) (node (node (lf 3825606697) (lf 95661135872030) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 1144031961552699446) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243941) (lf 140749837393976) (lf 62129454243941) (lf 62129454243941)) (node (lf 3408193) (lf 7010591501604692099110) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 548899) (lf 3359055) (lf 1044938479454978096) (lf 548899)) (node (lf 11611234443) (lf 123151745204254) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 8486421110491804434490) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 140753059471464) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10403045515) (lf 3449251) (lf 1153042464845299792) (lf 10403045515)) (node (lf 3288719405) (lf 837764092583657516) (lf 3288719405) (lf 3288719405)) (node (lf 62128917192783) (lf 1008919572671791182) (lf 62128917192783) (lf 62128917192783)) (node (lf 141303419314385) (lf 846773496498749454) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 7748434236364146507923) (lf 1144009971790233646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 7600896323561772761134) (lf 8120639543) (lf 8120639543)) (node (lf 66526963769429) (lf 1144040757646000230) (lf 66526963769429) (lf 66526963769429)) (node (lf 17248919741) (lf 747685509140365334) (lf 17248919741) (lf 17248919741))) (node (node (lf 15033704600) (lf 125351037140999) (lf 15033704600) (lf 15033704600)) (node (lf 175926021652528) (lf 8412679166894570913844) (lf 175926021652528) (lf 175926021652528)) (node (lf 123709890896033) (lf 127558583844968) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522845) (lf 104466222415934) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 990895284463304760) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 112155823800350) (lf 97318390292645) (lf 97318390292645)) (node (lf 51132458639373) (lf 8412724206189379584058) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 891800696545394700) (lf 7315693645) (lf 7315693645))) (node (node (lf 918828891447050372) (lf 95666437472286) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1080961229026295952) (lf 9371783753541599313964) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 8855446076609906933904) (lf 9372026966613175435342) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 111830139851395718072385586) (lf 738678309751390228) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517438318590189256710) (lf 1080962875541815348) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11585104749883086422042) (lf 1008901982096457774) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1810635) (lf 1022438071088152588) (lf 1810635) (lf 1810635)) (node (lf 141304358953151) (lf 8117423158830949711894) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 99517413499043) (lf 1144037459110920197) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926681079912863791333380) (lf 9372026952319524274228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304280612) (lf 1022431475763118118) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3375405) (lf 140750643003460) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1368199) (lf 3490145) (lf 882809993186279486) (lf 1368199)) (node (lf 8707709976289488486540) (lf 1008923970718318622) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306155323533) (lf 7896134317226884448332) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211023) (lf 1153022669072302092) (lf 7584211023) (lf 7584211023))) (node (node (lf 927837190414786694) (lf 139646903238686) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 11363716797751741530148) (lf 1144008871808499756) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 51132995510293) (lf 1144039658134208596) (lf 51132995510293) (lf 51132995510293)) (node (lf 7852564565) (lf 1153011674492731412) (lf 7852564565) (lf 7852564565))) (node (node (lf 14563877015) (lf 125353251864630) (lf 14563877015) (lf 14563877015)) (node (lf 12685107373) (lf 98964100005940) (lf 12685107373) (lf 12685107373)) (node (lf 15101305037) (lf 1022424877485293588) (lf 15101305037) (lf 15101305037)) (node (lf 3449251) (lf 6789194537325686030362) (lf 3449251) (lf 3449251))) (node (node (lf 8486285992611741450374) (lf 139647037456504) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 1080977167783411766) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777095) (lf 855785090914435128) (lf 131407277777095) (lf 131407277777095)) (node (lf 3408183) (lf 7010555471708161441828) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3457387) (lf 1153042463637340222) (lf 1384581)) (node (lf 131403519221927) (lf 783720896786710572) (lf 131403519221927) (lf 131403519221927)) (node (lf 114912858300615) (lf 9371909871923351961676) (lf 114912858300615) (lf 114912858300615)) (node (lf 17114718383) (lf 720658413281001486) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879587985) (lf 1080958477629521964) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 9371981911925203976236) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804250415303) (lf 1144031961552978006) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986667575) (lf 972880883537870868) (lf 7986667575) (lf 7986667575))) (node (node (lf 156132396138508) (lf 927853682484691020) (lf 156132396138508) (lf 156132396138508)) (node (lf 69823216705591) (lf 8855355988668131672116) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556802136) (lf 140752723296278) (lf 193520556802136) (lf 193520556802136)) (node (lf 3178773) (lf 936839992696242214) (lf 3178773) (lf 3178773))) (node (node (lf 11879653543) (lf 1080959575597105182) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 1144037459110920246) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 1044959920871243838) (lf 66528037642341) (lf 66528037642341)) (node (lf 3547567) (lf 8117504232420335550502) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1153025970023153712) (lf 1335429)) (node (lf 12550758563) (lf 8053506078) (lf 12550758563) (lf 12550758563)) (node (lf 13758980235) (lf 8265069188806141919290) (lf 13758980235) (lf 13758980235)) (node (lf 1941675) (lf 7231790286609372577804) (lf 1941675) (lf 1941675))) (node (node (lf 13624369291) (lf 3187075) (lf 1153049062720471132) (lf 13624369291)) (node (lf 3288702993) (lf 1026915279751790636) (lf 3288702993) (lf 3288702993)) (node (lf 101553901350691461164236816) (lf 8412679181188222074958) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107210014928) (lf 1153022669206519822) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 83418980840614172431630340) (lf 98959670804487) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 66524279119897) (lf 8855274920576303972398) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769417) (lf 1022399588180606988) (lf 66526963769417) (lf 66526963769417)) (node (lf 140753864851676) (lf 882793497961725974) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 2617548835) (lf 8053751815) (lf 2617548835) (lf 2617548835)) (node (lf 175926021652528) (lf 8412724202890844700724) (lf 175926021652528) (lf 175926021652528)) (node (lf 141302345375905) (lf 1022418281489170468) (lf 141302345375905) (lf 141302345375905)) (node (lf 3522847) (lf 120958896832604) (lf 3522847) (lf 3522847)))) (node (node (node (lf 565253) (lf 3490135) (lf 8560145035292481929272) (lf 565253)) (node (lf 103915460059277) (lf 112158239719454) (lf 103915460059277) (lf 103915460059277)) (node (lf 100344827939109294114947084) (lf 9371954898024021098554) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974509) (lf 1044923083876270092) (lf 1974509) (lf 1974509))) (node (node (lf 43432789811215) (lf 9060139038) (lf 43432789811215) (lf 43432789811215)) (node (lf 3959857203) (lf 8265060173910305767468) (lf 3959857203) (lf 3959857203)) (node (lf 1761491) (lf 1035945568885194836) (lf 1761491) (lf 1761491)) (node (lf 2007219) (lf 855771900063236116) (lf 2007219) (lf 2007219))) (node (node (lf 117657945956486) (lf 98965107179572) (lf 117657945956486) (lf 117657945956486)) (node (lf 105016045559963) (lf 1080959576134516782) (lf 105016045559963) (lf 105016045559963)) (node (lf 1728667) (lf 124805308334094) (lf 1728667) (lf 1728667)) (node (lf 17114783983) (lf 1153040261929697302) (lf 17114783983) (lf 17114783983))) (node (node (lf 8412526037914533249156) (lf 1035953267681312868) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 1008908577555300406) (lf 125907840344261) (lf 125907840344261)) (node (lf 134705812644037) (lf 1022418282294476848) (lf 134705812644037) (lf 134705812644037)) (node (lf 3506477) (lf 140750777221190) (lf 3506477) (lf 3506477)))) (node (node (node (lf 335889) (lf 3424613) (lf 972885284268736580) (lf 335889)) (node (lf 34637904994343) (lf 1080987063388209182) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629901) (lf 963882476215369804) (lf 130306960629901) (lf 130306960629901)) (node (lf 7449927727) (lf 7231979437793722482700) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473615) (lf 810742499852582956) (lf 3288473615) (lf 3288473615)) (node (lf 101716973740197) (lf 963864886311043116) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726248130400518164) (lf 131949449314388) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007221) (lf 7010555462912068419604) (lf 2007221) (lf 2007221))) (node (node (lf 12416458905) (lf 139646903238710) (lf 12416458905) (lf 12416458905)) (node (lf 4228341815) (lf 8264979113515059462196) (lf 4228341815) (lf 4228341815)) (node (lf 15101255887) (lf 1022438071625023508) (lf 15101255887) (lf 15101255887)) (node (lf 3178761) (lf 140750106083354) (lf 3178761) (lf 3178761))) (node (node (lf 1384489) (lf 918828887084204062) (lf 1384489) (lf 1384489)) (node (lf 127008023109831) (lf 126450682986550) (lf 127008023109831) (lf 127008023109831)) (node (lf 128108608413863) (lf 972878681226281016) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359035) (lf 846777896021721124) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646737) (lf 3441009) (lf 1153035866970128452) (lf 1646737)) (node (lf 105015105904807) (lf 8412499018511429255212) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 9371954907919625748556) (lf 131405666967751) (lf 131405666967751)) (node (lf 13577312605488510992464) (lf 1153006176531857422) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1543675923) (lf 95666437537838) (lf 1543675923) (lf 1543675923)) (node (lf 31339772796967) (lf 810743594062610478) (lf 31339772796967) (lf 31339772796967)) (node (lf 14430134423) (lf 9371972933313251541088) (lf 14430134423) (lf 14430134423)) (node (lf 139654554501334) (lf 7674701299961603538964) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 156136825323532) (lf 1035940073541779532) (lf 156136825323532) (lf 156136825323532)) (node (lf 34638307647519) (lf 8265069185507607035956) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305049) (lf 1044959918455324698) (lf 15101305049) (lf 15101305049)) (node (lf 3293461) (lf 103365905481776) (lf 3293461) (lf 3293461))) (node (node (lf 12416524453) (lf 837768490630152222) (lf 12416524453) (lf 12416524453)) (node (lf 7047159881) (lf 1144039658134208566) (lf 7047159881) (lf 7047159881)) (node (lf 1080992019110461608) (lf 1044959921273897028) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260741) (lf 846777896827027504) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 1153035865627951152) (lf 1335431)) (node (lf 26941055131685) (lf 963872580610506782) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663171) (lf 1008908577555513402) (lf 1663171) (lf 1663171)) (node (lf 1859787) (lf 720660612170072076) (lf 1859787) (lf 1859787))) (node (node (lf 5167521805) (lf 3383707) (lf 5167521805) (lf 5167521805)) (node (lf 91882494582086001678942224) (lf 1144008871808253996) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 132505178595473) (lf 9371909873022863589454) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464106941382832) (lf 1153030365788028942) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 810731505810817156) (lf 927840488345157684) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416614552) (lf 7896125293534955274286) (lf 12416614552) (lf 12416614552)) (node (lf 103972048137830297449857048) (lf 1022408384273760268) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 134156258083004) (lf 990879889018814486) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 12013887651) (lf 1035945571099918422) (lf 12013887651) (lf 12013887651)) (node (lf 13356277955) (lf 9371954894725486215220) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 1022431475628900388) (lf 1876195) (lf 1876195)) (node (lf 3260709) (lf 936853186835775550) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1613957) (lf 3227993) (lf 1153029269094957112) (lf 1613957)) (node (lf 103915728511117) (lf 113257751363614) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 9371972912422530613306) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906676941) (lf 6789194529629104635916) (lf 15906676941) (lf 15906676941))) (node (node (lf 43433863667727) (lf 113258757996574) (lf 43433863667727) (lf 43433863667727)) (node (lf 12550840499) (lf 9371864818334892130348) (lf 12550840499) (lf 12550840499)) (node (lf 1728659) (lf 1026943867054456916) (lf 1728659) (lf 1728659)) (node (lf 1859795) (lf 972865490375082004) (lf 1859795) (lf 1859795))) (node (node (lf 3825410071) (lf 112159112134710) (lf 3825410071) (lf 3825410071)) (node (lf 105015911211163) (lf 918833285130797108) (lf 105015911211163) (lf 105015911211163)) (node (lf 1810525) (lf 1022431474152505358) (lf 1810525) (lf 1810525)) (node (lf 17249067249) (lf 103364831690778) (lf 17249067249) (lf 17249067249))) (node (node (lf 56628003282983) (lf 1144039658134208519) (lf 56628003282983) (lf 56628003282983)) (node (lf 1026932878448541828) (lf 112155823800374) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9003074085041039229124) (lf 1022425978875985968) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522863) (lf 990910676015480920) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598057) (lf 3359079) (lf 140751448539216) (lf 598057)) (node (lf 91277957943850287122169894) (lf 1080989262411497502) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 1080976068271833164) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16175194343) (lf 1153035863212032012) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 837764097616855084) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447589) (lf 1008900882584829996) (lf 103916265447589) (lf 103916265447589)) (node (lf 65426915254295) (lf 8855446079352376918102) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147495) (lf 7231952420594004721684) (lf 8121147495) (lf 8121147495))) (node (node (lf 3959676955) (lf 963872583764852794) (lf 3959676955) (lf 3959676955)) (node (lf 4228309039) (lf 837768494790950964) (lf 4228309039) (lf 4228309039)) (node (lf 2089175) (lf 1022407285433204758) (lf 2089175) (lf 2089175)) (node (lf 3293449) (lf 1153040262198132762) (lf 3293449) (lf 3293449))) (node (node (lf 7046766631) (lf 1080958476085461022) (lf 7046766631) (lf 7046766631)) (node (lf 8486466157489772093574) (lf 1008923970718318646) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8781695141208057757862) (lf 1022438074040942648) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3506491) (lf 140750106165284) (lf 3506491) (lf 3506491)))) (node (node (node (lf 7379454317793767374980) (lf 3391859) (lf 1153042464039993412) (lf 7379454317793767374980)) (node (lf 7010555477762724118670) (lf 810742494550982700) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 13893198023) (lf 9371972922318135263308) (lf 13893198023) (lf 13893198023)) (node (lf 13577312604388730732592) (lf 882793497424855054) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 10403094675) (lf 1008901982968873006) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 8264952088618760306734) (lf 34638307581975) (lf 34638307581975)) (node (lf 16577650839) (lf 1080987063925211232) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543863466033208) (lf 1153029266679037972) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 34636696838159) (lf 963883579015348302) (lf 34636696838159) (lf 34636696838159)) (node (lf 140200551866543) (lf 963869282075836468) (lf 140200551866543) (lf 140200551866543)) (node (lf 15101272273) (lf 124806919094328) (lf 15101272273) (lf 15101272273)) (node (lf 3227927) (lf 990888685782925360) (lf 3227927) (lf 3227927))) (node (node (lf 15637881001) (lf 1008905279020367902) (lf 15637881001) (lf 15637881001)) (node (lf 15638012103) (lf 131949449314358) (lf 15638012103) (lf 15638012103)) (node (lf 1080992018976014504) (lf 1022435876628267088) (lf 1080992018976014504) (lf 1080992018976014504)) (node (lf 3260743) (lf 8560118009296671146032) (lf 3260743) (lf 3260743)))))))
set_option maxRecDepth 524288 in
private def p30155 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c50283690e9a2eb4332821e8e9b1c143268299213e149210fca0506d20d3c54581891602084c38286371e5e1d0c2a9854b16f61c5c32c91910d661b5444e88a10c4a2e245d187550e9a103420a859b0c621f94436860f16e20e5410f874e9e5f18dc5028369173a063c0c48b0104261c147978805169e1d5444e918a9e5f0d3c5458f2f066e43c431286bf1b221c4429e50f1883610545bd8b7121bb151431980a121b93cbe7d38d830e2218948da8fa28f7f07ec19241899e5e22743aa87e503121efc1a790d915153cbe3df87298cb6465a0c4c7bf0cb61c148dd8f2f21e21ca40c450f18aa62e742a18b88831328140ae90f103122e4a797c7bf0cb61c1479787298f2a1d4445387289e5f1efc50291bb02ba43c429882550e420e245c98a05126e2d3c8c4812b1e5d06265bd8189169d43c62ae90f116f546ee499893722ea14fc2a5854d173a2e245b887bf0cb61c14394889d0eaa21242b8856f0916141c5bd855d172545d60c88347214a0b148ba51b98c6e1d128dbc75d00c146d620a8b710a822e220c8c623042e08640c8481190da226c40847d5908e1f528d9c7550f5d46c631c8696a35f1af41a051ad8c9a1c8a8d5c86f0c1d46a631d91a7883610728d2c12b017e061a8d1c4bd005d463e1068645231e0d028d0c2fd169d467e246867ca33b084c312519b8d7a0d228ccc7e50729465e3828728a32b08640b18346909701dc03d818c900f201c3a6884b0ae1464e8c58b4ea3231964394518f8d6e1c7a8c6c6632241462e3748726909f1d444275189820a04e28c3c64d22a71ba43914525a2a61ca2290c50709c50ab6290807b0a490aa615680750551461632d87050dd20de4392441d8cc6189220cc41d083200ba8c1c7050dca194c39251818e7e1cf28bfc37f0e7945f60f981ed0b8145ee2d085a5039d45e63aa886b0c1d45d6163842122e945de04b816122eb107c0175173882e104c01751718a6a0d1a1d2c6c5012e0e94086802ea2df0d3c322824aa2db0b1c017516b853219e2430c861114545a62d185a5005d459e3738722901721ec405514fa29e1c8a8b2c54f0c861c728b1c62d091a103c0508436a2c342ac439515f8c8e44828aec64d22b71c1439251598b3e1b5431e85c0a2af084c14251558b3e190489047bf86f22d3a3a9c7530f7d454e1b18b4e90c3223c430429184060a4412f45cd879a17328a8c86310f620d28a7c6e9169d453615c83288313057450280bf02560622198c20705720cc28a5c4b509c1451e30c8611228d45265d887238e0a1c8a8a3c6d50b811ef643d87bca28b073433581d0a287013c0e6866b21ed1d76438875ca2830e7c1ed426f809e174413781ce85eb00f40f68199036d0bae17586b705e944fe0778194815300e411f80a8a27b040c08086c4a2770afc1a051398b12161c34e513789ce13ac3624fb187d20fcc7d851358076054c03f510d8bae0ffc8865133833206d40d991318db20bba897c199036944b617782eb0db207e42fd512b80a20e8c20883d8a25318fc31c85f8a24f361c1f38d8888ff11fc1d183d8a24b09dc19f819d0435427684e912307be0f7423a839f08b1448e1fc83fb08b1427623f909ca2430834312511f8cd244762088624a21b013c886411b81fe046a88dc3810cde0e1288cc165067e445e29c8624a22b03fc0a9811aa22743ec05591118416191c887c4150c4944360e8802d07b913d627d84f50d89442e0ab818aa2131a3c258510780a20ffc03f51059f9219d47de5103848a43ea880c0ff05c6046a87fd0fb0156191c12550fd81d2062a87dc03901511e6e44c879aa1eb013c87a50f783da43da87cc157032543de027819903a143d60e8801700fd1fee44b87fa8fb31f6444d8790a1e70dc4878c0bf030943be0d3874ea1db18f436a8718a1d71c14374837b0e5543a6440888f0fb5439e07e8120895b1c141ba84ad21911d3e2a383ab0d9e02842cd85b110ae1d3c872c7b3101208ac3068438a1c701cc29150e1883e0f6a86fc89f0fad12b685d8724894f129c03b84aca1bb122c20784369a17342c53250db891615c286cc28f072908ae319822aa1af1c141b9865b040e1ca485d832ca1ab0c241c950d3857e0bca2b5c5070ad516fe2cf85bea1a3185c38f50cf882a14f2866c643082a1c7c865c6b50a794326382837502be431e102832ca13f22a41ca87ed8ea61fb2685d09f1a1543168558848a18704ac0c150bd8a620d1a85dc8a12173226c3ec422b814208aa851c2b70651427e84f86cb19a1427e68690b9213e31048618d0d0dba1c14393889d0eaa1e1c85d8ba7057e1b5c85e86170c8619141a38c8121462baa85ec89d0eaa2124861871f0a7e42f285dcd0d0dba1c14393889d0eaa222485d86ff061a2fe2861c567069a1d140c78ba70626430618e8f8ca17f0c4c1c9509f9a1a1b7438283750e4e22843a687d902be427c19550bd8ade42ee2878cd0a1730dec5fc50b7880a17f285ac767112e206218fc8a1113621b218ec31f00f20c72859c6cd21630c4c37f50af851e196c1b383910e4a42b63f290ab913e2272854c751114d429e0508e28a14b14f43618346a14705742a290a1814205ca84fc2b917f1064629e84bd097e00ba0c7c18f00e6064284ec3a307c1426e20783cd08d142660398079056117de103820514f517d62fa807d0bed) (ReplayFast.packedGroup 6 0x221c3d3477f910e1dfa3b9c8870ee51f2e3f787ca8f731fbc3dc47978fde1e5a3c7c7ef0f1d20de428883690572144415480d90a220323cac8510f291e36428878c90f321ec8d5486990f621e242bc88f11191f1e44787c6904f223c41347f9911e215a3f1c7e30ff121163f1884490431f8c41048038fc6200a423c84710d11f0642387c08f57211c3d547a1908e1e823a4c8990e911fce44c87f28e8f225c3a347a3912e1e8a357c8850d5d1d8644186ae8ebf21f435740618ec201823acc75f00c11d5e3ac80608e971d5c03040118e9600423a4c74900211f863f087ef1152456a8c8c70523210ca6383832886571c1c195432f8e0e0cba2d7c59b0b5d16c62cd85b0a1df18cc877446f80a211ba907c04b241d127e31d849e8eab012c3aa51cf8b42473a8fec63923f94526105914884df07bc137514383da450a8a2c04f228902a607580a8a2fb167c8be514180a245028b7c20d22dd46260269188a2cf19648b3447f80a211fa897c1ed225d449604a9124a22b00ec88a510d83e6443208dc03b023548560449102839b013c0e641cf809e073a0e8c04f03a1075602781d487bb01441ee43e180a20f821edc05107b50f6602883d887bf01441ef41d3809e074a0dac03d036943362a690cc815f00e405740ab807202aa0d0c5a503410e9e2d183a6824300ec090411d80760472066c04b0199034602580d08bc716842f150e78076439a09ac04d026904e60268138826f013409b40cf8096033a064c04b0191032e02580ca815b00e405640b1807202c208fc03b023d04ce0268132a42700ec09145c18b3e17022f0c5a10bc1177e2d085de8bbb16842ee45db8b42176a0d9c03d036506ee01e81ba836f00f40db41b9807a06e21ddc03f07750ee601f83b8877f00fc1df43bd807e0ef21e0c03f0781170e2cf85c288e7012c23951db8c76476a8bdc04f22f548461be920aa1c3106c24347478e8e0042854c5830a45205606480910977024c31244b9897212ec01745799fc63fdc17e8f2488e311c42bc84a88e571c1432c846b0e5642a440a447381ce11cc907446f88de4382907c0930195483631881a7044d482e32b86e50e5548262d28621036e0932903c40f091611aa24fc2a5093d481674d82591fd9480e0ac8194a4033af473484671d753ade7158eb702da3e8a78bcf9d1cfa119c7cf4e7f9cfe3c5c0bc8f42a3ff3d2478f81791d0947f633184990d39127e331849f0d3947961b7914d0fc21fbc8f251fba156214a8d9c59d0cae1bb40e185ca8faf46cc3eb47b590f61ed28fccfdf1dea0b3481851f79a8e346c8fac1671ae147ce2c18192a3e342b41c951ef840e44e2851c207214547b61188624a3d73b1471c81671e99204e43d8812a3d338a40b38f3ea3c3069c8f047b3834e1eca8f3c2b7059d47964549182a3c745b48ec51e18c62166c36882b5061216bc42cc2cf10b221ec3e451dfa39a0e3a8eec2052271476e01c803d0542082c12647b38da2166c318828f040616bc1138857111e1eca8ecc2b506120c028ebc61d0d3943a687486ae9b33069c6cc51d583b236ca8e9c6610e79474601c803d0d32187412651cf8cbe17728e6d0df0fc915ae2a0856aa39721ec42c51c98ca617223adc8870eb601824e0c9c100c1471e41d877b912e1dea43fc89b10fe1aba4bfc46709ba25fa3b8c8990ee1471607b812e8fa3223c3e851c38da2220644788810d5d1f1644d87c48ecf225c3b351518dd613848a885c8a383206c3b1c8990ec546fe0ac80ef00fd46f6078807ea3770ea426847cfa1721f3a8d7c51f0ebb01843ae8840938327043ad483f907e2706443881c8f3b221c3ce49bd937a270403f517fa15a0e428a7c15b00fd4526150886f8cca0a12435c0f1032601ec25748338cde45fa408c6f10cce1cf2403d1af0e79183e4478832863f0c7c4038b5e863f190c3228b7115160c7c303840f16f615745c985611762281437384ac863f18dc5d6863d1746190c5b8831f16f6123432786270b36191454582050e0e183c435889f10e619dc2f38ba90bca21bc43d88a50c26184440883c30bb61b6c3789148863f191454582050c7a2e8c2cd8637175a1c1c313856117621934307831f229d2046327848d0c1e204423451b590a220528c9c7ef0fc145b63e9886390f6218a8a6c70706de45325a7c2b9169d1c9638287250d520ca289cc70706ae4532878c0f3096201f415850bd8d821892797c7190d6e0d02580d1690c4922760c78d90900f06245d8856116f615545ce86430c6e191444e8b71175a2a2c2a2880722c52276247848b175a18e45b8475186fe19bc31285390842107c3a88348901f227c40745cd8b3a1732436c6e50ca61c8a3aac0e501951d46162916c8e9b187c35f853c8a4b0f342e4421f831e3e620c4ca0506d221b45d681890c8a1d3454541898e0a21b45d6864d0a4a22743aa88491e5e229c3a8879506d2087c0c48b0104261c8438e871f0e8a1adc1a3815d03062d3c095855117253cbe29f854b0a9a2e745b884910ae121b610f8189160218dc332886d15163cbc0c48b01042614bc89086c121793cbe0c48b010cca18dc109871f0d661adc3128539068d21b61b487052326062458086650c6e0da410f8213113a1d543f28805072a0a2c4368b9d031e3604878862490db18dc3a191391f31087e0c48b01069e)) (q (ReplayFast.packedGroup 6 0xa3c1c8524d82ae0c8a925c07309612f8e0af832a97b30afc1774bcf829604ca5e3c7710ead28560d886410b851386039852a87bf2f6450a84e107be16042bd85890aa22f8c2aa8c010aa62f3c8b388a317fe142436586e710ae1bfc1898b4d0dae3efc1b48547178e3e84321838524930d3438f44e189c21d141ef44e189c22fac2af8be317fe142c36b8b4d063a0ab41899247831e3e22922c6710c4913865f584e10a862f625fcc8570fb513865ec84e118022fac50a836924862f8c0c78bf8a4871b9c28392418e4e43142b74bf9980228541b484b70aba2f3c8c888a7109e15c42458bc7082a1534321853d1f461c7c19b838489c32fac1ef85610e5a1cc42af8bcf17fe2f8c285856f109a183c42b8bd90dc21b2c25a86fb09c217941e183cd0bb62fe28d2c20d068142c615f86c4a15f0d1c5dcc213071127064e08494961702440684849841a44ea411c08b21f5207e36e8822901f1e340b9457586d246421efc5750aa60f7c2ba881f0d6219a45f586d517fe2f645f9850f0ac2300436e855d17c60ab42a1880f234a424a40fc5750aa6207a414d0bb0e4d208e1b48726903f2fac2ba8a1517b215742b08be318021b9c25a8507055a485c5e38541212614c48578f5f109a212430790ab09c605ec393480f875618bc36784b509a220a441191cb103e16b427085e50786176a2bacbcf2482300432c85750d8e1b5c5ff8b4d17b21b7439188a310ae203c5f5855117c61424858480f8cb21b7439188a310ae143c8584575979e490460086590e0a28545ff86dd0e46229445487ed0aea485c2a59223178e1c6c38b8bf3081e189c322859b10f22a6c1b4820517720d3485f8b4c9013176c2f086110cd645f492181cc8aeb2f3c9208c010cb22ffc1ef8a1517d6159437a9217178e122c2ba880917e515d636e8723114e213c31e871717b214fc287857490132f64317848b081e150436783ab0862202440287f9101e16b490384690bca02fc1e18b0b0cd6176a921c1990b8149065ff855517d6157c5f1850b055a48f60c78fc2a4730e7c1ec522b909e15ba912c62f0a0e1b3c25a854107561344218880b1051486e2a7921ea10b07cc0e64f39875a1f8c03043df9e72154c79c83df00f648ac09b8be317f22f3c32a8555180221b445288a310c6215c9124f3987be01ec915813717c62fe45f590850ac23004329886d114a228c453886310ae213c90d8f38a12b18f436a8716a10b2fac9158be307be2fe45e783cd17fe142c1568951247a421491c9094a4571544915523f8d9216b2417c82f111148f603e807b00ee441c2059084876f18fc1db85bea4770c1c176523987f2489e31e9226a46f023c064522982b614aa1efc3df060e2fe49148bff0dbe1554600886d1146215c91a922317e548d636485e90df948ce1428287042207428a8c2130681421e89e811e9fe718bc8a84fb783620bb21efd2290aa648a47f9807917f22f3c5ff85fd0aa22f8c1ef83cd2082421c37c8fb6a45348ac919856118022fac5fc922917fd48ce5f18beb17fe142c5fc8bcf07be0f341569084a4630eac83f4fb79f6e0564842522f826248b63bd874aa4572fe45ff855f17d63004914cbd910da229c42788a310ae1b7c28786cb0df617a45f9863d0daa1c5c29f856ea44f1b542df4ff39fe62fe42ce85510aaa154c5f18c01179e0f7c329886d079a229482088630a4a2ffc37c85272109489679c92238daa18f4910c54b0e2d3ce65ff8bf917e617d436485e91e71487e3218716a43b023c3aa5219811e032a7f9cbeb17f23fcc90c8be317fe14a428590950ac2300443688a7109e486e36a863d215e1c5a84acbff17f22fcc2fa85e9212948662ae8ff2a4231344415885a9fe72fe49088c010dca21b4451885717fe2fac5fc8bd90a56143c36586fb0bca17a45f986d50c7a16fc2e0914121ee3fca90bc6430a9a1c5a908cbcf17d62fe42af8be307be0f345ff85290a164212443c48b110d482e07380cea413190c38c51c981e206328e2c1f5037546ae0fe85f8a34b15345e3518b8d96143c37d5151875616b279cc6eb0b921bec26e8f38a26707f42fe511381ca033a880c0b50e8d3fce7f985c7210943fe1cf83dc8e8f1d1c3a550c78a121bea857c53f17b2428e283856ea13b0d848d2475184261d4240ac04b1029426e2cf9208913f16748a8489b807a44ca44cc0392225225e01c90fe911f1c1485745258dd61492446c05121391d3e319874e910f195484d44718e0a484221ec43d08e12216382920a91071c1c851487d808a471243dc59d239121c638390c685231944148433186d60cc242fc7052315048e01c812290ab054c880432d8e0e0cb22d6c59b0b5917262ce85c8835700d40d541a9806a06a21d7c037075d0eb601b83ac876300dc1d840a38062028a098c045026104be022812e825b011409641178066045a060c0430181031602180c48187010c06140c78086031a0e3c047038d072602381c8838b011c0e243b3806e0eca0e5c04703950f4602483d087a701241e943cf80920f3a1eac04907a91c9e38287268b9716742e547b191361ec23c4c89b0f11209644d882490a3226c42a475f913e1d7a417c89f10bd207e44f882e8f9b227c3e647f790e21fda3d4c8710f511e7e438879e8ed721c43b547ff90e2207a3fac8710ffd1fbe44387f48f4f) (ReplayFast.packedGroup 6 0x4ca608481070d891db604380e121f602ac96a80c9082219c4983400d801a001423380c3079e200c3b653278cd60a0298dd31b0e954c96266846381ee045a22dc4630c2a116a222c457088a1892991c2c5042e0d1a3bbc7d50eed4c860a8811ca63f171c0e3531d829a07c419047ad8b8e071c1ea88030f5944761de83b90c7e447298dc7a3038a095406445b3806203743a544498b6611241dd44ef8ba613bc1ee53198ec61fcc05183b3043a169c0dd53178db2170a894c3ff0bae44a488e83daa62b200c3c25313899a0e741d6531182220b3426682f117051f062c8818e853f1d643e0829ea61f0d9c1ac835f17794c3607684aea54f01e4953530b825a002c0e253098c22186c22f4ac5a612143c2858ac4a6132b342838ad6a60f191c93d530582b214a2981d0df26031f941c952ff87d61d6a97ec3990cf221a43f552fb8c2a188c12552f98c8a1b5c38f52f7887e113c31252f583c600d4022813f236d4bce0a280f709ba04c2978c41508bd033623c80cca5df042c36242e983f200a489e82e925db16e40db52eb83da0732974c0ff02394b9e2eb85fca5cb1c447d352e38b760ef2970c08901554b7e17e819703914b761cf83b8a5b7020406252d989d20f6296bc5b707794b5604380e101951c9685590df0e494b4e3f387e5217242ac39252d18e0e1a9443cc8790fba229439246a58d4a1aac967d15b21760ca2966c1f5036d106620c8806a59707dc0da52c9856a0c24167482589a2209444552c790ae1bf2962c6cf0da21b245c452c38dce1c9a960c75f11114afe3548328a57b035c7bd52bb82a60b8419252b9810a030a95bc0d91cf140661f983ed203137f66fe8db10b8e3822957c0e504e22052423c7590be3211c2f852ab80f601f4191529d9a0617a467b50ef80ea43ba945c14d06454a0e03980c8a1ff43cc5d886d319b543ce36586cd171521ee372918310c221ea877c073064542f603d8322a15f0fe487f509d8dca460c91a8ca390ae228a5dcc19703512de611d81b4905b1c2436a87d9877a11620c3c371040e43cc3ec832c82ef14bc29881870a7e05dc2bd870d0e2215344168d011986063c3c7836917363e3c08a8eb502420b1c857482d905a063c3c7928b114e22a442787ed0ae22de42b28bb907be0e241bd8f8e9773084c33890bd068d2de62ae83df06f62ee424590d516f12ee686a8b6e905b33640c7878f175e045475a8121058e15b23c7c2bf0adb0d1c5dc834282ef14bc29881870a7e152c2a6856d031e328c3c78d01198631cc5cd8cdf022a0da437390ef0e2a0d3c84e8add0b3e02840bb87872156456c9418649233a2cb23c7c54b030e328c2b2853f0a6215340c7856d0a5e3e6438a834f0f1e0da46c88fa7066a189433883888f1f33646448baf19da2bcc36981150a0e12d405084d302ee1e3c41650eb841a324494b4ca38a9614fc0c385310a9a063c2b6852f0aba43ac6618c7317360454877834f15ba02840bb83df0f0e42ac65150ef8ada2e6c661811521da3ad484e8121041a2c82875c54b0a9a15b487784a7031e3e6438a92ab253a36441ef92af06f6084c312864921d622a43f690d4a55f0f7c1c4837b1f4d4aae62f8b6f022a3d3476290e70242484c791802300e605e40658e88a53b4a745bc526b82aa484a903c20d068943be253818f1a02322494e8caea13b330c6398b9b19e643bc56e4c918d6e0d1a593c0bf1c212c861638346907303a40584817829604da403c6690c491f363e687c28f2f196c8ad41878a961534298852f0ac2157c0c783df06c2061c3888735068a49647a0821904263c54068879382f239f20c3c3df06c2063c29f856d030e19bc1bf8213100e360c38a8624830f129c0c38cdf19864aac5cd92b70f25061e957812b0dde061c648926b16f115b636b834d057e1c6430b8346830f1bbc0958361030e317c5939207213a1e5c40b41878a0e148441c860f0f2e21340c3856d017e122c59052afa55e3ef295bc7c7256b1b4c959c309056a4ac608a82d0a5270d8494952af99364ab62458c6aa4d7141c25a85210da604549354ca39a02499c651519b86fe084c8cd8832a557328c84e8b2c89c712d427152a9856e0caa953c073055d4a961098348a53f46dc94f52a38dba1c9a949c12b0dde4a4a950c3091f09201e1bf8806a53f210428d529d89163ef294dd2991972143c67552998a16141c66b52978c8a0d3c38c51c1a382028a94ac10502694a4e1849291856a0c0a130c3650406098260dcc1b09163042947c6450e314a36039811ca5174a1c1ef5289834616ba1ebc6690dea0f5c2ed528786f6217a942c2b511014a0e1be87268e530df439452818dae1c6293fc20b049d49f61058284a4f7082c31245b1875616c293cc1b105e549de5b7848b16f149d618786fea4e73e9c19b8f4ca4e310643124fb78db23eda937c6f50d8949b636c85bea4d7134c4128830a4d3021c01752678cb243aa271c12b0a12138a932c1490265498e0d885c0a2db1bb40e191b322da0c02930c2bf0685497e10c8344a4bb17942ee525b90ae1bfa130c0bf0cba098292cc1392312041c1a1525780fa01e42955207817e19749034521896a148292ac623049d494e15c832a86ef0ddc1b68b16a4a31f2c35751218bca1702403c66f0426201a580c16302c20cfc58043a58e661cbc1d29120a49f))) (q (q (ReplayFast.packedGroup 6 0x4e2c901819500f601e40a881b70bf6380c3888e0a9c07187c2cf85a3077a116470191271be636846ff8d551c0e10a42d484cf18b5449e37c8ddf0ad23752701ce0d1c0615a47044e0b9c1e382c37c8de496db36449c882a306a21914388859f0b4208746c493a521ae449c6c3804916da17d434891e30bf635f46bc807903ae07fc0f980df006a14a46bf8d7b09da065c6ae813f0eb20c4c3d081a896db4e942cf85a31b1e0c746bf83bd1b12363430f84591b0a10a41898b6ca7671cd43a24b6d8b3e16845b685e916d54e966c48d8d0c3e167c2d2807b00fa102c2018325036e363c22c8d851afe35e42d4842906262daa9c8cd910e2224d66c689351b15478e2cf85a503f206da8e6cdf9099a382a152c2a50d3946862cf85a30779426e035807501da03cc84d50d78b42168c27483dc9b6b1bb41af91b30386478a61ec07500f206546c84777888e10041dd42a385461c441a8859f0b4216943228d91272a4ebc9c58de5032a01e40a58151036e35bc6ad8da703a20b348d08db4854747341a783510d66191438b8c3d0e7e4ecc86b8673054636342a193a500f201d403780671afe1d3408d8d4702da346c122939101124e5c0f991690eee35ec08293b585fa35729c8c6191b1e4e4434d53a5854601d430c861f0d7e18840ff81f71b1e1a6c126853d27230224055844b2721435e2cf85a5036e4ecc2d085a321ae0c9403d85fb1b1e0ef49c8c59f1b1a35e49da8d84a1af4ecc9d249358ad23622498c61f0d7e14f401d93908eef18842d0821d12622ea45af8bb1126a1b94329835d22b635e46bf88a1114e22a40f190b90f121e543f683950e9a0a2c0ae824d21ae0cac502809b057a06140c1816f0eee035c09e829ea74b4e949db8b88a74b167c2d281b70c3e1afc9cb93a502414ede2a18d8ca767167c2d085a50b464e549d7938b032a01ec03c81510bf606dc1de93b727624ecc9dc8bdaa76f4edc5c453b3a7624ecc1848d96a76f167c5d185431bea368c2d48e0c987b1acc3228717239a0d3c1a8859f0b4216942d185f5187a4e549d7938b032a01ec03c8151036e0ef49db93bb17522e8c5d685e70a8638329ddc5a10b3e17d49d893b9a766150c6d153b78b42167c2fa8cd7199a2e2466985e727614ece2cf93b31aae353c9dac5430b5233329d9c59f022a0b346e98ccca76336946ac82cd1bc14ebe035806d032930f63a2859f275e4ecc9da85e7187a1cd49d88a60a76b311c39a93b114d14ece2d08c430e6a299c9d8c35b1b054ebe2d0859f0bea363a9d6c15324254eae03087e307654ea61ae93a786d228729d2c0ff0a794e8e45090b906554e862cf85a3273f100c1de4dd39b2e16a46e95395a72a055c0358194a73b4aa40b482d0a63b187c35f859f0b4230bc5cb8cf1263a460a9cdc0ed09514e660fb81b6a72f35fc6bc82cd1a8d4e569c590f8a7270d8c5db539181fe02248b4538f8b3e168403d80790bf14e2e03a80ef01d2426a8e6c34f06a21acc3228b9d186a473467f938b0e2e4e340c785311ae14e360af8a58a717168467d861f0d7e1c4439f8d030dca0d74329915b263b228485c92a924c7057429e51cd8b42167c33985f519f633d42f3818f1b1d3a9636a871e9d3f0d5c8ee8e9da39a0e52745c64d0dba456a736c6d924c513e602284f91ce51d763ae8518932f0fa41ce84cd07a6146c3fa8840931f19042df45d9873e0ef227cc0491d3e13f427c45bd8fee210227cc0471d1a012474f910d1d4e176475284f900f601f41fc81351d3a03f473684cd132e1be41918e9689f3176475280491d3e011c746910d1d4e04e427c802b01fa39b42de86d9077a3a742668997131e1be42d48e9705ca3a2a2dec4f9008e3a3498e8e970df2265c49a84cd059a3a7474585bd077917660248e9f029e0ff429344f99d12052c0238e8d00923a7c6a184f90bb21406994813289f3011c74680491d3e350c5e7802b0052041c0e884f900fa0f7227cc4f90a021b129c4c1f103a14e1e0cc81b2a70b03ac87d5383858a085c1a050858bc642142ed53818b8607e42df537f8c8e094299bc6c9266d4df6074845ea18b143c36e90c50add4dee0719236a6f303bc901525b86c6217c187925b11454dde0ab8324a6eb07dc0dd46a18c6e0d34940469f8d42184434f53738c72128c34b45258b3a14929b8c02903994dbe0a68136a6db17bc37d536b8c864da62a6871ea6cf02241a2511f8b42447a9b2c8a310ae1bea9b1c73f0e314cee3188313034e4cea9b0d15b0c120ca29afc7c710ae220416884c50dfd4d7614c8226a3cf0c4c8f3516b8c5a45aa9adcca322b5494696482b524a1216e21c880d10b54d660fc81baa6af10141e05355856a1d7a9a9c74324354d46326835d25a14d3e1e69167114a204c234534d861e0d5c8ef91dca69708141945349a32622a495153478c9a4d1636e8722a65b193436e85ef265a456a9a1c41f07754d061bd90c2a477229445191cb10ae16bc37e81a324754cc699888a4a67f0da484f915a90eb0afc86982ed02a60472428c85110e94b1e96388a2a67b17bc99dc5af26734cd437e53378bde16b299ac85111154a268e59288a66742ac8ad533190d219e2862d0c50e454cbe25b86c4a4c71904931532da2c219da685cd0b19f11dde02e805f06361ddc08b512b859a06a2403c3dd07b244ac403532b826a) (ReplayFast.packedGroup 6 0xe741e783d3075a171424585fb08124022a18c405077950be1ff83dca827056c20594130a5150b624180ca931f06cc4c781b6a857059c72080e92853114c055542582b6102c2934495892a50947fb51bd803a005420091bca84f108c9f6c0e90155125624a889b82963dda24ac1eb201e075c01481dd1fc607442eb90070056078c7e68db90baa4ca49f692e3200a0e7416585c501fa3b5402f805b01ea125480584cd022e1dbc3fd83d309b204da24ac02b03c63f340f5900f1b72075c01481dd1fc607442ea932925c640142dc830701fa041c44d821d0bae401c2058f77003a005403f85ff2382038c07886731c823a3c8048467092950960a681d70645508e0658e8ea843108c21580ab1c810426084802926520b5c976541f83a23f8aa0ec4cd07724012a0dc39f07f20ee2a0cc3e7079d505e0ff807ea82b1f543c140818102035406154138b024042a08c76d1d1d503e04380e10155233e46888cf00fd50362ca9010a81703fc9f152ff80924bfaa04c015003a01faa03c013003601faa02d13d02390b5e17282d70d894b66203847525b1500e024839d1e714426204858d22115006045808d0c494e1e2dd83baa5c7101497141ed83da4e1a9ffc46701854ff60bc825901814fee0bc92b8a7f30e742e383d08147020421580a2854b18ec15253f781c243ea8e0c03901d201fa24ac3ed01b210ac04091c109294fd61f2839d079e0eb43f987fc91070d6444153f386ba081439252f98dd20d8c184917f22b509d61a892f884d309a413a8624a6270f8c03b87f12626108c05553f189ba04ba973c223014508b603c807b25cd0896112860304594fbe2be818ca7db16e417a53eb8f5607229f4c02d036d4f9e27b810902694f96240920ea7c7055408e53e189060f62871c07721c54f7e2b2841b0a7906ae0ec819703554f762419218a7b700dc1f791b6a7b3021406053d78496094407580aaa7ab023c8b4539797de0d5c61b47c1a72e1f0417753d3a1561c9a9e8c6751b114f3e9de8d5c999317b466453a5827a03dc0964c838bce320a8ead3a523aa36929e6c6910be94f2e070808701914f2601e803904a14b362cf85a525994f1e0aa852aa78b047417753c38b3e168c9ca53bd829203f408e47c1a77a054489f824e8527191435982930e321f0438f53c182a206523e0c7c11b014efe17e8b42a77b16440a880e9032942f62d0859f03fe42f42fd53bb889a02aa9d2c1e503be364a6cdc037006a366a9cccca323054e5e0ab8591032a03bc074824ea72b114c1df4cb5996a32ea9c5c7190af61c7a996c01b00c602aa94ec2e32639478e0a9912b83f60c8a86bc3fd21ad377e0ad83fd0a5535466a884dd1a89353603a8073064933ce03d807d064933c6314932c85270a4c1a8831c8547165c2c7871685270a4c359864524420a8c2c48292987b05449094ba9999a179c6694ba798c231742f48c5a973304bc8e3851885470a8c6bf4b6d8f323532151cb6d05460a4c1a8859f0b4236446a387110e8636340b68d1b048a08fc9cb8d7d17322ea45d185e717592e662cf85a10df2362c2c98d890cea2e842f48ba696db0d446c887110f321d3243dc0d5236d1e6607f81208547363c149859f0b4236443a185f485270d4430f859f0b4219141518b6d19e233cc6ef8d8f052617ec2058409080a362c6c48d851b221c446c684590852132462c429386a201e4909864506a20a8c5b68cf119e6377c6c791e31af207cc6bd8197008e07f46be8d7f03c600d42d0859f0bea2e6410e8d47272e050c89587990f360c3c1c68c3d0f461a3c39f81c51b122e7c149887b07ce1d5a6efc59f0b4216949d7938b032a01ec03c8151036e17ec9d88de119f30c3c5a34cf399e22db415183510b3e16942d186450bca33cc6bf93af2716480c0ca8e0b1bb201ec03c81510e2206dc6a68ddf077a132c6e98cbe99e7167c2d08b990bd20c4c5cb4b9986262e62678cb6d05460d3c1a886190b3e16843228307272a4c746bc93991b1e33cc6188cf117321b242f785a919f2361494e8697273b10048d0529d856e1684388873f1b1a33f41ae83930fd21f9c3e390b9273933ce3228351272a0a8c9cc8d8f16da0d3c2cf85e919e63644617871125394e662cf85a103fe17ec03d8324a63b167c2d2939899e717a42f68cf2a53b1cfc94e835d2639380e86f87c2996f008c0554b6d8b3e16845b68cb7080e4e9470153b98b5236129dbc7f70f01426e0ad83249c07426c70191278e223642701c3510b3e16945b68cb7080e14ac03c81b702b649ac2d183bd2136363c2cf8d851a8e35e46c693970b52380a65bd09b16da0a8c1a8859f0b4a32dc03d807d0812100419281b71c16484c38891271b1e1be46bf4cb7a1360a8c65b850f1b154e962fa868f187a17ea65bd09b06a22db41518cb7276e4e946c786f9063a35fa9d2cb6d0b3e16849d253b7a136362a9d2c5f50d1e30f265bcd8b0a1616842cf85fb1b1e1be46bf8cb5064a05349c84cb58b3e168465b85e91969426e322835116da426c151859f0b4216942d193952406065403d8079029605440db85fb1c161c441de9391224e142c2878cb716fe32d42f493b0a24f449c70453918d721afc2d085a30a0611d41ed51278b3e37cc6d08dd91aaa381c2d482cd1c07133c5c14b6d85460d442cf85a10b4a19145b69395275e)) (q (ReplayFast.packedGroup 6 0x52c0ab8578801f02d47e68ed5001e044c08a8f77021239040b3816d1ea24034082810d02163c9417481a92016094e2c581590a5506a617480450066016c014802b1b721334a0e9005088e0ef480485a70b6e03741f986c50eae1e6c0d594448213008c00e80e90156042480584cd09964014229900c8213102ca27400f9eee3b54084849d1e4a02d47e684b91c8205b4806800f281206a424a900a835303c480480d3027a0114019805b01ea0fcc8db8775022e027616582cd26ee3fda007ced5016a042424e8f25097239040b6900d027a01147e6803300b603d4014815902ae402c7fb82eb059a045c3ba879f013a06a45dc800f1fc6094ca1e900684a70fa49db409d80b6027405091b727b60fcc8029009088e163c5b4851716e10926124861704a512e609e8fcd00b603d4011801d0052470407490fb02ae225c10e8ff704160b3408b87750f3e2ee4a1c449d803a04147a881671eee39040a591c0821301dc1f183ff0812102c20290072012402c802814505d2042479242e98816402c202900507fe401c1ce840920120f8c03b802309ba0ba43fd941905af11942339422821300cc02d80231b7204147a881671c821db40558e8f084612e205aced50066016c011801d1b7202d479281051ea20b5c7bb814b021212740b381691c8240348e080e90eda02ac226942b07fe3a3c2119009200a401c25cc0d9280512760a5802b25c6401426684cf2016403420584958b1614aa084cdb9028a050c8058ff7021213cca094315a85a3a3a16bc0b51e4a00ac1f19313200e1fdc80283ef07da402c804814f09e250241ec849d0a4502d60158315200e1fdc80280b507de0fb480592d9201103360ac80f1281102d618a90070fee40141ff8ed5027a0114019805b003a00a401580b509de033403980d30eb61d9416b8f77238203c40718e4120123a3c051821d036606d4161913085af008c00e8015005236e4a0984b905ae0c82066c0152892441a05ac315200e1fdc80283ff1daa00a480584cd016a169c2dc81b3092a3fdc3d185b50b4e13341ff813d008a00cc02d80f5004600ac6dc912d07661fc43f987e30ef620f43ab8779264a033411a80ab100e1364098830d0a350336720824f01ba03541059009019a3a3a896c023084602ac720842f08564034804910920211e8e266813d008a00cc02d801d01a601843f187a3076512562d383ff027a0114019805b003a50cc03087e3076612543d1cf7700e647040788e410856402224ac015092916e605a85b91daa0c5480387f7200a04f4022803300b6005416582c3264a0bbc3ba9425236d02d618a90070fee40141ff8ed5027a0114092803300b603d401481b705960b0c992876f0eea1dec3d191b701a650cc89682ef0b8a175c35a8fe30af2043c09681cb016a50daa19c015284b034c24ad441220d0c5676a802b26260c548058495132f137409e80450066016c07a802300520e7426693b7264a0b2c0db85a707621fc43f987fb0ef6265c3ab53b789ba011402d80f500461dbc3ba87fb0ef646dc4cbc3cf27e2034c23280b728450c5698983151daa04f4022803300b600a46dc840b0fee40141ce93b70e9650943fd81b70586265c89685c507a61364a2554258b4e0e7409e8045024a00cc02d80290e9601843fd87e3075e108ca12943303a20c8c2bc5433881617141e984d90a4d5096205812500e6056c7fb857905f607440e690030b8a17cc13d83d11d1e119423384ab20114c4e1f287f720090c5676a813d008a00cc02d83152016102c3fb9005073a50949db80610fc64c4c2d383b1099e40342bb82aca62700a498981b6a76f007400a93b6a84b102c022805b01ea007400a84d902621e048db93b781a6512403f531385863b5418a900b0fee40141ce840b027a03d40148db9036a265c89685c50bfe18ec32f92f309b20ab42bf85810d394bce098931507a5265e161840b0046007400a8029284a0b942fd84b924dd1fde01592e2862b00a40158315092b4b8c8024315a5e61df43b8813d062a4c942d382cb036d0ba609e804500b6008c2048405201240142d993131c81016e01481d700be1254792943b1fee078c0f58fcd201e016c1ff840b080a401c805900505d23b543fb82cb061606dc2d3831485d350ec7fb81eb201e078c7e681dd1fc6075c0148db905d1016ea1d8ff703d6403c0f18fcd03ba3f8c0eb80291b72016c174d44305d1016ea1d8ff703ba3f8c0eb802900b6074218ac4cd073a4bcc9db83b080b700aca1d8ff703c63f340f5900f25c6401476a81dd1fc61254792805b0b8a175c803943320161fdc26e8315132d50cea26943b1fee07ac80781e31f9a00a40eb81b70b6a06cc0ee8fe3003a50cc1278f77289f05648e0544d805650ec7fb81e31f9a07ac80792e3200a3b540ee8fe3092a3c9402f805b01ea0b2c16182ef225a1ad42e285d7021e401c1ce87f72016512c26c83d30ffa1dc408b84cf0a624032a25c527289305647bb54338052082c0e645d18ba2073c33285fc8fef0e7402f805b28664c9426685a70eea1fdc1d854478b8a0742a22cfe3288717540e8543389ba017c02d9325099a1dbc3ba87790ff61fdc42294330a3151060ab8f76a87f008c87d45bd8b7a1462a1ec5d703a150ee0eb924d1eed50e60e68fe2a86f4f74747543582b60c8aa19c05f03ae) (ReplayFast.packedGroup 6 0x21c9fb514f82a24ba227cc04309f117661fc85d8942b1b6450a514d87f248e2237c3fb08dd450e0cc9142a2830fe48a0512f807a44ba3f0c36f0fc24532898c5f30e8944b614a90088f3f0b0c3cf511d861e1bf285ac6cd23cd42a639f90eca0130d648ef8882a00f0a8493f500386a24a027f1d41b0bb511b61878bd284c7098c306846c9ea307ec8a74f2583ea08ec1584ea583ea06ca2dbc5690b6d01761dc805d07793a3e1f980df0e95390607680b09b73190c38f499789ba03ec098489f808a05043ad489b836649b40da48978cc60aba062c0090189210e0f985d50bf52066073847d2431205633884868ffb18ec34d47f781d602923f8c0e5246d1f0685a84928f5b09e431247a38c22187412545cfa26e0ab204bc097012a189223bc5cf08ee0f6a3cfc2c1005d1e6e0cc92ea8eaf11f407384a88be3198c20885bd8c7218922dcc2b71106380c16845b787da132421485b58b7a0eb2134c2690a2f039440a44f3881e10c2278c3fb07b50a1e0a8818a84ff0a1c30e827e89df18f475244e9a2761b5c86844b98a7a12dc2b243e387c6116222bc457030912760719218892b4a1c9a084578f2a229a081c151023a4ba4081853c8883009c01584bd02ca14f2107c0e9014b022487d4099814a083c04c43e38c8e43ec22d4315834e3f32172c3cd0bd2227a16bd1b71082147213bd239073e4472089c6350b81043637c82cd1725042606580c908ca09543d640cd8636505409640b58b063e6204ec10d25dd017631f85c080073ddc001805b80f201d40c5400fa5ee02aa001cf77001e040c080801d005636e40a8805d2012000ca0491c11c82016c1fa83ed07e60f9c80790052016401c96b84ef0d89016e07f8f5101fa3c940718e8f02f2020c01880d3008a016c04e900727fe05ac3b4900d0eb60504805858b278d027607f8f5101fa3c940bc8031008a016c07a802b0212402c0a0874b0ece1dec95c812f08ca13641ec4003800601dc9e0800e8007000ca06900a80070f8c03b805d2012003c0a880fd1e4a011407f8f5100b6008c01581410006401c1ff83f9201e401401b809d016a136417291b7108203340c685670afa147c264900c819b1be413b40b5806e03f47928141008a016c07a812f0f0212548db409d82f20c52001c00f01fa3c940a083e300ee017480480ff1ea203d4011802909ba044c8028405201e027400180cd0ff61dec9f881791d1e02d4065846507a9033607e8f2502820f8c066409d801e01748048113200a101480780fd1e4a13740a083e300ee0544022805b0046027441d85b31c8250a4806856908ae1472089c0fd1e4a13741f1807700460e7408987fb05ae0f3a089c03701fa3c940a080cd808a016c24a874a80bb003c0a880fd1e4a011402d801d002a033407891bd201601fc802814107c610241fd8037201e401c26e839d013a1fc43a5805d099240342c7818c813b00a43fd84e880bb008c1d684230156027c720400f80463b5404e81051ea23ddc089900b001e133480284cb28564032007cf77088202740828f51001e403c089900b07ee017476a803300b603d401180291b7212740b3816900ee390480693ed0eda50a42118e8f200a010c8db87570eea1fcc25c811688af1be41918ff68883034c04e801d002a110444d807e8883110403d845689d302d41e9445781a63ddc228c587031911066dc845720110ff61fd847907b10b9617283fb2012037406c8e411d1e0ba624192d484ef49347fb40b58b8a171ca0f409d9e4a0114007900f0226402c1fb805d1daa00cc02d802905d2401c26e8f77013a401405a80d301d2038c07892ff0e96390474790090ed21fec23392db07aa09542e39438813b044c805800f201e0fdc02e8ed500660e744cb93b71f9a027499240b5801e403c089900b07ee017476a805b004600ac05a9009237a10040ab8ff70df209dc720816d201a163c223941d09620eec28d86730b4e17c44214277889602aa05ac023031601ec05a8e4128520ff480640b5801e403c089900b02ae3fdc37c807b008a0fdc02e8ed50066016c07a8029005636e406e816d0b6646dc806877b108204c428d80b505f650748a281cd2006110422882770c490ba6792802305d201dc1fd83f920124014a1084950226402c76a84cd008a003c80783f700ba00cc02d8029236e1d5c3ba87f3264a12e61d982cb0b4e16a40db8fcc892b36e422bc0dd01b2504472042e99eee0ba426c8f2507fa0ebc80643fd808a003c807811320160fdc02e8ed50066016c07a8023003a00a46dc84cb02da39043b691c101d23a3c0ab90fb01563fdc37c851b107621043bd91b70262036405a9009228a073421f930685d33c94022800f201e044c80583f700ba3b54019805b004600ac1ec846505d21d6c40e847520123ddc1d7900d02da15a4720942709250ebe2be818e85d300ac172c3d908ea4f8480480d91d1d044e0898f76835303b49dd41138b06063a084c3fd02b213a4854405d9daa04f479281051ea201740b38e40819b101c066405d9daa04f4792810702863fdc0a2900b1eee015402e813b001e403c011801d005203a48e083fd0806101c803900520120e7416b942702121ff43fd87f310320ebc1d684930b4e16a426785671f9a403480881b7036a4fb422b82e5046a1f02084c39d27f20f44a238fe2816b)))) (q (q (q (ReplayFast.packedGroup 6 0x40bc76d84cb0b0240b2779c34f041a19141a386b727153b56a0080aa8f7f4f5c04482508b5b18a42f7927f10a219e21d0c3a10c490b5607580b0835b0e241a441a18c22186c22c41238a9606b40d085ad02460b5484c87bf057e1b5c0b08875023a07d419182ee8f7f2f9c84c87bf28463e0a2d6c1a1035a048c16a82a904260d1c35b871f0c2a4292091c54b02460b542d647c5861e4ff41c887ed112916b677986d7259636e438f802d0052189c1df8875034616b43e28d070e9e32223e2c2991daa4014806811d0992055480545ad95d22bcc57a8abf0d9e17bc1d585ad239622443e24ef38f323bcc76a8299175e0c745f38ffd822a3b6a76ad00d1daa132c2c0900a9de72ba45798a8d15ea17bc08a83131de64f8476d41238a960b5409182bf0dae3b2e868834685ab1c3c388834d05aa3b2c19b909924261efc5f38ff9a06a3b742658f850b2a40ca765c2a917ce426490982130f7e1d342a88ffd206a3d540b48edc8f8b2ba45798af527fa2a7a16ac123066e1e6416a87c5175e341c6888115034e0c4c76593751db91f1614c901285ab2ba45798a8d15ea17bc08a83131df64f8476e4123a1fe3fe40918baf1a0e344408a81a706261f1416a5133a2663dfa7fcd0ff151a2bd41898ff88a77194433c41a1834214eaa15d41d28560ee2a1cc3a1077106861a681a0a0273de42c8914f20254f162068624904301844108492834306b40d0538580ee405603d818aa027405476b8f790996165480951339d6205a479d4f4f8dc2142437f4b398bca068c2e041a1a1fe1c4431e859f063a2f9c59c821303420cdc2a88ffd02462ebc7a78c009ffb2f9c18e90ff051609cc1c886250fd21054210860f270a3ff47fc80a10a8e39327fecc8b14722f2c2718c6e82472f9c18e90ff1ff20a640918ffc9ff32a3454f8f4f856a38fe08a82d10f8b0e4c3e287e682473d3c0b581691c7e3dd40918ed283430c745f38b3904261c4431e86d503412ce61c482a91ff2174659c85d115e52f9e37b8bb10612300a0d6c741226606b41aa93c5063a50ec2c08be6839f07c40e7543381da0292a11d099234703bc0c5517d83fa0ac259cc299051e2ce28a3cf89071a3df2899c5810e820d34a1d831d17cf1bdc2c4855117ce14247c450458bda341281ed0451dc6133481e4be794aa0d845f34f25849e503c13f46f786260c3c5a845d5849e503c93e45d1852a29f20d6c1ad0a77152c27741ad8e8218f436a83550e220d341a79437042606860d086bd0692154c0b181ad288250f403b807d0baa0ac40659232835b19ac2a886f68343084c1a7834d0c7a1b542cf81a100ee01f4a1582b1004a0b141a486c50a761894338866b019609fc8a19423228d0686109834f069a18f436a859f2882186c338866b28860d2436284bd2866174489981a1035a45f413f8f25056203cc984517da37a48640739308a26718f436a914322fa50e22e8c66b042618f436a859f283a1744899803f04fe012c8d154438d860ce429e51a386921b1404e8163234551062cf862508361054210841f287a0ee40f685c2a87b0a043aa82888bab07b42ea85c0a2671b5431e942b22663a948a3543b98060d8453654398bfa451aa1bd43706ca0d84586543793e60d7c50c5433877250b69c085fd0b7d17460f685d1228d50aea0e807d080a06cc2e054278dbe192c2f685cb105e1bf2a12c62d0451508e85b85c2a8430c8c178541f85120394158541d8b864e040d94cbb8dba1b9c65d5419811202ba6dcc54f1b7119fe2f7862923961ed4434927f045210ac33f52898bde1b2431493311d160a2c452928904954b2e15f92caa78b1b5c9c182bf10920d0c965d3c501fe434c96582eea78b0afc43a81b500f207dc9e247d38c761a7212fc30104be1ef43e953a7a74e0d741ab8bdca74f4e9c6135415842644eaa09c295266105269b7813702920bbaa08c6e92156437c8ad86092271503620a86391601502663080a11599500e36e86e917b54ffe145869ea7fb17bc88ec6e32239457e20a915ea7f300f4037803b00da0c8c17553f78c76083412553f18bde4b1e9638e8aa7c333cc0ff85fea66319343148e8b0bde4cc29edc1a7263e380c85a535d8c524d743eb931ea78f193414c92f8a7770a3c101920ca76f0c241af9028a36717a48d9535d834e08149ae5387841618ec312536787fe0f629a7c6d10bde4c4a8c6c63b0836463222bc65b017e115c8ad534b8cb60a5484f9196a68302bc04593669e5f19141068f2ea677328c74553378bce46ca992c2b717c54c7e15b934a999317bc6645313861a1b8c37e512983e644a220cc5a1083116d61f785b484ef0fe413b530787ca500a066c13f0199496e36e925aa5ff1b4499d482d8c8620b23f0c6e90fc14bbe04293fc801b036400646a58cb24d3a302c6050d49138e37784e2932f05044cb52e781b64b9a976c3f127f117460f985d0a5d705049f840a381b2028a96dc589031d110620f8440a5af050499252bd83be4c7a91ac6df24693c960758f2488931024224447787fe11da274c34d09d1105e0fc92ec8133105c04c52b7880a4e1a940c1f328792ee60ec8bb8a4ff18a499b45258caa1492875c34f21d549b606a92da96f307d45bc523981b24af28f3c0df256d21f609e887ca30319848c043318e0e0cc2091c1510245215601d8854a37b) (ReplayFast.packedGroup 6 0x4a165ab9285176d474e2848ad08463198431c873f082a157c15682312986153490b871d0d621acc35a91d3221e14f419a8799031e2d5c61481150a123afaa61c73f297d5306095818f1e3a4dbc7c44231882a1cfc31c8661064e153490b871d212a52fc35986b506a6443c29e8231046e516c34c943108c152fe36b921699bb2e3466e93db15a152f68068e032649061e0af8186a977057c7a654b98a123f0aa57c5311b192cae5ef8ad1295e2caaa5bc6cb149e142493a8a0ea96b0cec31246ab8d5621faa59c5f30d3551d61ad832c897b12f425f94750c49514e31c849928a552c61d48824a95f0c3c92748258d96209493a54ad8932104422e50a583461b5489046ad869e0834852831d0d591f9e14c829514e91ab676d8799068d134e1028299072a1fac3f487e70f6a209c85c942510e20ca40b386ad09a520ae1878357105649d28ddc34d23752fe65fc925ca9570d3c8d24bf997f249d2a54d27517f24772a53d4a724e91aa618986a8a94f4d5444454a586fe45429aac6e326a94b0638382b90dc64b0493a527b8c8a0a4c93d453b852a14eaa51d04f20a2100c1e054a1941e51944ed4651852a1942a4fc3132259527688e82d11e9e305c2f28c3107ae30a2328c6510cf9505601f803d0b8548461b08396a3770dfca0a4cf98d960eac9088e608e070c4c67c46a78d96209c42b87030dfe179435391bb0b7d49d63719274a93730cc5db945d185d48a66799228a93310840574f919c523e4c2158f90a92f168ca185495a8fe1342a49c5e91909493e1af924ea92319941c4548fa37a121aa46d401015d522ea0d85bea9130c3c88e83910bca0a2c34d417382be05caa2cc45f28b21182a43c15f24b91aae30586ab065152162bd85891f2d510e1098349068a0b1416394430c36108420f943d009e00baa41c3851f4552060b38e34a8ff17941d485bea8fb1bec261927ea8f7013c02885e2a8f307143d4c7a90f0151de14a8394a7c3192c9f0546786c20e4aa26c30f1e9d43fe37182b51dc1172e32585ed0dbe172a771c29528991ede1c68fa28def30e47368b5a85a317b436f86fc82471d0c2aa86f70246312c3db90ff176204547718bb1056e2f9c60182d11c0649723dbc5550dee34443db854f0246312c13a8af528ce300a771c15f14d91ede2a586f70aaa1edc5d881151916151c5f3831d1dc630f47c5513da27a04823dbc54b0dee155464585470246312c13a8af5040a0a64a2587b7101a458c2a98cb0a8eb0854108802e89e7123427950e98e0e0ae48ee86ef21d151ce1ac8207065951c62668fbea8d347745fc911c8def152c37b500d8626403292ec35724a5494688e882b912a1fb41c9476189a220ac3b046f78246155437b925128e249743a18c0128d229aa6eec6cb0f8e215c77082d10dfe132c6ee54718246155437b92510e8609d45798c01061e47743ed88571e9e1544676525d8e862eba928c7431891450e01683b528392176365885c9e9f1b2c7a7503d8c9e40f289cc671218f106c312500d856e4ac2730c3ab24fd1ee62f787b890ef42242158e6090bb1b8486347b98c5a16bc42e87f90f7221dc11388598c1219e2354c62d034e17bc80285af0d522162729d00d05aa394a81ec48d0ced3fde32785ef0c520eac246927f10a3214433b46f78aaa048c37b8ff7177a2a7c81e91431ff33fe4438503d82be28627fcc2991d393fde371830f0dee15543658ff70e0e0ae4a32855115b212d428486ff111642e481e887e9fef155409186f7155e0a64371830f0d96154461685090dfe22543f683989c8f0d8451547c5a13244aa3decff705aa391a37bc55502461ef480986f7063a1f1489c8711070a3fe48a1c35b143144e65a8831d216b045476d8c3d1f051f16809831d0aaa1bdc3de812306ae1f1438883851ff33fe461e8f848f8b1ef4809831d0aaa1bdc09191430416152c1ab86450d9613bc85a81a304960a2c3e2839122722e9285ac6e30e0e1b2c8028ba5216a494481787cb0982225437f514386ae0c7437b838320513c960d89457004e4f5a2eac20b1e4a17548a1824a8f7b048c2aa8bbd061e28ac1b0854b04ea513c5b042918ca21ef4434829122d606f492e546f840e0a548ef8328a8db199c37885dca8d71e6476d546986260d6c9afc39322731b8c15b83130e0e1fa43f38ee1217240f630591389dc31b2c9af4edf9dc23b7c81e546785323a7a1d0c59f0c8228541d09456a8cb0a649a6546385320e52a30d30324a5517e01e80390491517636583ab27fa4cd493f5317837a1772212c4250cf9170698b94550b81516e013802b02c9516625083bca8af28547369455880a0ee2a29c41108bd49e636c92788b5b0eac2d641238e86048aa28c361289f0ad471f510f8c72443a942c6e32509473e37a91cea4a33724928544d86ca0e52a25c0a10c6608a2a24c07900e60a9a8bbc7bf035e45dc580544783f60a9a091c555024551160b68f969dc340f426584cf207538fe3698e3e9dbf3b7c2648ee0a883054c974543b841a0afc1a5834690930d2c424519f8c9e467aa13c1c3284d4f862f68678a717442c03a924ca6eb0dfc99ec21306894a961898ff688ab110c22a86249de70dfc95241239de6048a868c5891d6942961638121063a3b6a779cef32027152c13a50058c524cf2779cef30a961e641a78be7063a)) (q (ReplayFast.packedGroup 6 0x26c6156818f046226c24d7cab7135e2b424edc6370e7e1c5a4d8cc0b185226be28485471f7d223e18986dd111d1ef6a639393186d181e01f803b1dbd13166ed8dd7298508ae303822b098a1b5c5fc82bf0a6215b2303c703063a18160c78f82898b13142af82ad152a2b4418785092982276a262c55f055a08c4262831d0e060a5c816873f0a12319466f80a105321ef2262c22b0abe08c415f9195015e063c85384c3855a08c45e18c6514660c3c28494c0852f0c743819030845708ac14b8aa50e422edc1b1830f0462302c05083852052394487780b0852f08ac1ae8297152a0c3c9a4429784561c847708297055a130c5fc86d729722e32261c22b06ba1c8414b82ad0a7e130c1c2905089871b2c118835d0c0a131431982050dba14245ef82b928221f8405086af100a181c2618438898b2f0c63284b521d10a5e102822b1dc20d7411886cb135e18cc28a82970aba2dda14bc22b06ba1c842628745052d131611587210dae1b2c11889af0dba18dc1c284b706ba37a44d886f516da1b1426282b3058614149f186af2946131c77449b186ba081431985150aba2f348f28ca0898b41446f486c505661abc26184c5209e3ba4a0d93bd0a0526be1028bc30fc251a4329865918a11f6e01e803b05e5145632c840f25a10a5e1c29052845708c43658a75136231dc4d78c3715c22fbc9cb8633040a3be4371830f057251948ee9469269a2e7c68087dd0fb617940f4828b051e0a5c36b863710161ed43e8885716622fe418092750cca14fc28a85130d361d6424480a104561e8421d83ab035529d653a8add176e0d845104add86b60d5c5074a7584621b2c53a8c0b154a2edc1878add293630cc27782990a7e0e443f587e91016215c8b1949c95bb1cfc5cb903105960c7253ad03519ba2cb453a8a9515ba0c3c15c946e965b337481a82a9165a519414c855f17be0ab4284900a965b2fac6ee8b2c98e72adc5e1946518e533763308cdca06b19bc66e855f055a3fe428490630e6a41427fccff919bd40361ef8a571fc70c3ca304cdd8d9608c47f190a9172e157c16582ad297233727f1cab717865194a34934d18e6179414586370e7e1a6277cc6cb263e1f6c3e3900c972f198439f8b969bbb0a3c9a644d7860e0eac36587f9104e16c47f981a30df20bac08884d698e30d9c3cb4c5198e217941eb8c509b9f0c74381904a84c30a3c1304b6d8cbe2db25fcc71b23721c7a5cbd0ed0c6e2bfc38c905b0dae0eac5cb4b6d8be63f8c2df485b8c5e0eac31b8665054249ec105840d25f6093c0d1809b10b616c257fd3570782100434b4a5b87520eac50a8c2e8fcf1f9c56e828f1659252e7829093099a41fa3e4c0e921f108c63e486dd0e0a296c2a684150c863be4381831d04622db41a794d12546228c45487ed07222bfc6ee82b5152a252c14c8bea95ff2a1457f829917352bfe494892b17f22bfa4a5c94b129a2a544478b0917f319948ce84bd160237425b6c54d082a190c38e8dcb0e8a4674a68838920511f2652d854d082a190c77c8703063a08c43658b9f17de045495987c90f6a2fe41a78ae116da485c84a86b30d6a33dc29e91e127760cec2f78b310c4a19946804b6d8462296c77c831d0e062e7c08a8bf9069e2b843658bef25661f2c44a87c70fd2153420a86430e8a3d3c9278ce3166212dc8ce8b6d0a792fe6a3590cc94b7153477c8703063a296c38286dd29a60d8c5fc8b57056a37746e6c8a310bd2fe652d94d306c61b745fc8ef90e060c7411886cb05725044357888924ea13041c294d497f3153477c8703063a08c43658bf90e0a1b74a69836324b61c9c45183851b9e40d4260888105724a125fcc54d219a057477c8703063a08c43658bef186e40bc6e6935509822fe2a6ad0390e2240d29aac23117de3be45cf8703063a1b2c6e493550f864acaa69cef9168e3b845db536989b2142415690469df34da477c54d186c60da450754cba33a0e229b4c6430dae0d349b44ef98d96296c77c8bb7061e5344a658c28a9a30d8c2ae8c17144247c493354cf8cb2456a77cca5b299a3be292ed0bb24b95336187835d269350449804ef994b60d7420a86dd0462252c4a686430a9a52fc13a8745152a0814a6682ad17be142477c934906593be60ae8ef90706199425e54cd8aba283c5e686590959532e284925a8d5f1c143574a5b846230dc5f7830f14b541b625a906c94b7296ca30c35702be5182a54c1691d7d41b6a5486ab8e0e42e435544bd8e9a12f429e4ef9a0da05a47d081031df1523e24c948f28a553262f7927f09921bea9c9d4c727252bfe542888f15fd3b3676787111d9927b61b489ec9dc30d7436e870506260adc3028ee10c171f6c30546af8c0a1abc44091930c17228c9b046058c1618124f6c36713d9531e1ae835b14b54676332919ca8a3418c82d84cd1de94e1e3329386a48f07bc15342318462157c1568703063a51442849246a98b19bc8ce54c396ae529c5db5451971a2f7ca288a4ea9731c1c381831d0d9612d428486e11e9e375c44592c110fe0adc5a354a991163d3a118c2310abe0ab42a686430dae1c7c1a68c29176e142418794c114415286a5c8c28846308c4a5f4ff997be519456842318462153413a87350abe0ab40c794a106b6057c7d085091ff22b42118c2310d9615342af827519be2b7428494a917d5) (ReplayFast.packedGroup 6 0x12a27fbc4a308be116c984841328624dca7cdc4a30d393c96244845e9df3151c5b94ee98dae487a674c07b19d139b636b921a86d70dac4f74e518c7a5052726c4c91dfd33b603984a889c301dc2704ce980e612aa417c82f231520ae31e86d50a1e1b2c41388571055327e1d48c298bca489a415d495231512ce41585551056533409184b306ae0c3c19386370a961c5c36b831d1851222e103832889c718ac8cf44b390561554a6681231cda0d5c18786cb0dc60ae4726854b212a138c85c86ab24a612cc0ae8551219e33a46768c9f1fee31ba271c6cb1062222c2a88e5109c539b62a9882b8456143c365882a9ca34ff46764e4d8d9641b2317d3350c5d380e31b87430e3937ae365850f24e9377633184869bb7193433b4dd78b4219ac88844c38a82130a6e7c65f296537363319270973305045cc44358cee51fc21a471b8dae1c6a67cc6cd2625338e0de823d15a9337e24885450ae13376364936c994312445b14c738cb24312317c6c90c5e16ba628c64520051d1e1158cc2878b0f143a34303861e0c0a61bc20b0cca0a841404bc7978e045a617c5ed0a4930a61c290389743425438b863717412266a00889897df143c1154beb864e0d4a5efc20b0505203e40787de979b503c141423d8dea19ac2ee422f845e08f43124bc3884202aa5dbc65f0bbd1d862cd83ab0ec12da61bd8b68876b18fc8b983b5005d138e53184e319d10ed61da8458973f190c2a6871c97370c349484b8d841a0a9a4ffc41113fd2dde338927a968f16845a348098dea20222f9c65f0dea17cc2ed4b6d8d965322083c10702712da6271860f1b9921d633386f1262d0bce15f82f301fe21d2584c6350be62c225abc52b0a0520262df941b10112d1e25b926e8e331c647454b318d624602596c2050fc12c26a4585de95c300a40b24add8c6e1b545b64a95a65204e2542c4090951296e20d9386949f02249f649ff8cc61264a4789ed8bb21162197c2b7040a069c1978e0305a5220605083ab0c62472c40587b51fe610eca2585e509124ffa26ac509096a1b2c4138857110213524cdc3730cb6081c9674881a8fe217242dc37510524322412c09702c91e8e0af83752746456a38cc5ef0b361b7438286cb114a228c8e5885728fa2202356c0b3051117562f4885c898b187412743a18c6a16fa14bd0ab21be4d82118c6b30b3e44bc176422b87421c0c262823104560d3c2ea8745052d17563228293069e175418e8389031e3e144f694368bab4634106919d0cca0a8421093f7049e4b5444c828301da43dc17a869d22621ff2269cadd16d11316115823107421c0c2af82ad098a2d1c5c68509298227fa262c1150d5908c626982311852142425a83a116ae0c4c15686cb063a1312269c231055a0e8438194b917be0e845c6835726bd08c62698bb707420c745ab82311816157c61b83630e322c541c185d5276d1c6611582930c8a134c5db855f186e0d8c371820b2272305c32c915b11461f1c26983a116ae2edc36592b28bab0e84381831d0a8e5352269c55f152a0e8438184d31dc24d7c5f744d387421c0c5cf9349168d0e8611586d70c8a0a4c13a83510e320e84424943b0a6614d4858872f29961d121d0c22b04ea14fc11884d30742302c5db8c29096a142452d882487430e8454a84d3055a08ac1a885d5061e1e8c9a48ce28bab1b5c11583510c8a1c641d0874509a60ab413a853f04621b2c5e18bdf0a1241441c1820b10b63c945f443a189a61b5c11583510c8a1c6413a853f04621cfc1d08c0b176e30a4a4d84b50a1252c450a43a18dae08ac1a886450e321cfc26982750a7e08c42ea835706b22f0c5ef8beb161212d4284866f041633e41d08be88f471b2c54245d589a6063c5278fe3055a08ac1a8899b17bd134e5708bb70abe30dc1b1830f0dc608ac1188c0b0dae0d4432287190e8a1b2c0c783850baa2c547c2865b21de456c59688a5115230bc8e587ed075618bc2d883971f36068c14587a309a52b86115855f15c1175615085d4965b39b4a2b81b10d22009c055824895c32a541a8818f070a3e3a54ac35d272d2a1625a85091bd64b024cdc5091f291d460af947289af418c83386f92061134e9ab83c108021a6a261c62f09ad08ae26987030ea208ac54a8a8513362b82115cb2d098608ac596c4d30e060c74595c18f1f1908ae25b875109a61c0c18e822b04621c4459580a10a8e2b447264b2b98ee2f0c5b4899b86c6513a3a8c22b09a60d4c18e87030abe130c11893691bca378c6f38bdf18ca266c4ce8b8d21fe151c3f48dcf16561c543a844c389a60c74381822b0e22063c26185471f152b765cd848d16ed2b460579419011a14f253ace4105aa1a72269c22b069a1b5c26949b185324fcc3d7944a8de71bcc36244d384562b444d8871109a526c6261818f14ea26c45078357149d26c6156823113623f0c05091d2949f1b2c50794b7149e1b8c15c888b096a1aaa4d8d4bb135f506471c44d395a2130c0c789b10a8e2cb42618547135e1b2c4ed8add1ff2403428484d295a3063c1158ad10e424e4c1c292e50e420e149c9818f04622cc42a38fa295a3063c1158ad10e22157c3de8b97870a3e9a598cc0b17863f8c5194ad1831e08c456885470abe2cb63de948295a3302c63b89db18e526be156818f046226ba552d3f30f5d29d6156818f2941))) (q (q (ReplayFast.packedGroup 6 0xd3c0d7473382421e6459043a58db61b9456e8cfa86970d8486a41af835e2e746628115074a1adc35e86c1227a0d2a1d2c1af173a331408a820d068e1e641a5c1af173a2fb418e83091db506be4d689ab0dae0afca1d884906962ea41d28c750c8e0a4c62881af05e516c61a5943b057e49e4a208fb6874b26ac4d6943b02c605848b48ba919fe18ac211884906aa0d2c36b820d18a2191413a87db0f7e14cc3248733034606c466290b11a0633d436d85b0835f06bc1d28744a36302240174ba9869618ec8d991b1135a26ac5d451b38cc2340c32f8cfb0dca198c6528665165e21241aa943b02ba115c52c51b1909250ec4d689ab28191f6e1a587daa35b0dd48ad4cef97de340c2838ceea33f1b5c037803d007601b4a104bc7a25e178c5e385dc8fb71b5c15f87db17511946248862b0ca1465e38890569ddf3bbc2679056a14704ac78e482f8a86428a172c65505c9197637185e9105e46ca131c65d017e098a8cac66123613cde39a8f36a00f17a42924ba9975250ea2a4c63b200d12962a484152286118425280a4a2ef18e42519143882a152422c5049861e41225d4cba910914396072826d248d42d62598bc0a093028472550418fda519a2d6c3ab0dba19342f7927f0b5a214c8e590ab1122456c1c686fc99bb1b7499d8cdca05f0d8c9cc911c9e9f307ca668bd299a30d9c4f54ccba156310237dc6fb268d311607f816498871b749a38ca319b931061b1885e844318341104c3986ea0cb2618d1970e4e182495f4c2b8bf61a7a268c4b509a11ca6452872889a3141c26848798e0a196420788788b6316c4999885298430dbc5f64a678bce299a60cd187142d303e332910e978f0ffc0fc85fe97530cfc8bb4b6d861e519a5add4310d3d2aa62a490ce944b21c41478e9c8df7229445191cb10ae1bea415c37b17751bde6658cd70bd233422b5ccc917510886110843889ab310c61084d50c6e20ac61887430ad6311451283692546228c42b8aa90e2e1b5c5ad83131e9e1bda554c82b0a9630c237dc6dd16d9135626a8c408def154461544d589aa15ac622882b1862308462186dd268e228c2a88c2b096a14245e344d5905630c42b58c45184228942a38c0f0c8615446218c2b0d961b742849347114a228c8e588570df62db42f28c390daa135408a86f7155120ae6218c210a8615ac62286dd1842143c512856f86d249022b5cc210abe30ac25a85551862141c2b5873f1882310c370882b181e15042b78bc7109920ae2aa8c310abe0ab46158c210a0e15340c785431f7d15ae2af8c2b184215546188507055a15ac607854d0a86424a2b5c55f185630842aa8c310ac2306462186e1096a15042b5840f09162134912882b18712aa67a88aa89f5f0c4c1b491f125453d463268299267d3be620494169d4b0c4c36686fc9bcf151c918456b891615aa6f1c6e7235930a61b3934a978f1b2c413885709a2337437d83a9185230e25dbd0ab18e12e8631b869a84cb07bc0ce826503991e9e3bf87a726152e5611f87f6967308e40f6489781ca145c44b80ce9613100c01f804b01ca3d42546d0231db2133480d48959f5e3f0c2668ec491271b343e3885725922ce467c480986c2281a3e5c151023503e60a280f9178d1d7e3ba81168e9f02bc058941905aa20e40118073023e44ca353c0eb056116fe1298b8a8983389c0b68eb284ef0d847c24253861e1b2c26082530bca447444a87ed176d094e260825320da2d8418e830f04ee413438881230f96412213bc34f151a0c3c3af88930e9e18f436a8277175e17b45d585bf17421f2c6f145bf8b7e0ea45b98ef91012379c5ca85090d4d09de3a786d50c7a16fc1d481ed151a0c3c339827717562c246f18b732836379c42b8deb0456048c7f485c72081379e050863321c9378e36a863d061e2e84115850f0d4e1fa45dbd467140d2e86091921a96131b542d3853f0a862e8457fc123045509de2cf81ed0cbe473c5db8b0904ee453410b84991d4a373a3a7c1ed151a2e942f785e90e9e2ebc5d58b730c6e16840dd81b900fa473c5db802d042e201a449cfdd0e22048c7ed87cb8a8608aa3afc30f034645645d285ef0bd216a45d78bab0c6e197c3af822b0a1e37ac2a188928ebf048c81f937315fd1306365831d061e0ad495882b50d960c3c37187c30f96225493a8deb0456048c6f38de30ebe13042a5904a84a742d48a1831d061e108c77c902f04a608ac091903084a7159c287902d1f06480c03b8252a16b0c7485a51638822126422c5143863a450c85a8b7322c608ac2878deb112748ac44951638246459285ac30f2169450e365853f0a8613bc11581230e3a459431b8645157e2dcc63f86a9191144c637a913ca22302bca0c8219068d43fe0118073023d09461068293069e18dc8b793d704a21a14a0050c5842649125e6c5e522b1093e332820b05422f3412750a590d21f72836c4b3299a0c3ca308a4c9f3718e47cd42318d8208c22d8c6cf0b6118fe31f9142a0a70d9ca0943e781ae4bba006c3e70019373e31a8dcea0a31b9ca67504f8c7252b27f9c6cf1fe53cbe1a78f2ea06b16549bc500d808e4c6a805c3072621400e364923a8213077c08449f380ea17fa317c5e90c5e48d2380c5e91a0d0f163e38857059e429438040bd86da27ca05bc40f091a193c2358469016e02f41e24ff9880e) (ReplayFast.packedGroup 6 0x2622357c28f0532242232acbb7111118ce5f786fe8c0b19649a246018c020194034852a8c03154403280690a4d152633386f128f514ee7d984671f7514568cb907c88af1ba41b191d888770df422b43d7815602c431d9400858b04cc5ab41758662321c0ba8c47058a159c1eb815d14d2063c21d8d110e8a0da49398b9e887710ec1628567031e157c6758515055a4a647df4515858a150c66b443b82ea10ec62343d7858a05d4623856719ae150c1eb855f14d2063c67582ad253205dc7df43d78662321c16285670e8a1812198c277084605d462382c50a8a0cc441c91bd015e02c4210807314d205dca0c91ff27ce14f2198c2c504ee2bc40508545058a05d4623856714d2063c0bb8e3484ef05d46238331109209da1d2c6450e3d09de5ff8bad063a0c24162856714d2063c13b433182ea311c162856727660e92152c0a1101e21c20baccd706da34441eb82c50a860db468881751142229c85c884f14d20a94643836d1a220b140af90c921b62bc4656841b17fe2ddc19842a586da34442a68a6906ea05d445090b921924c9415244f38d9e15043b0436d94d2057c534855f19d62ffc0c1c12b06da060c3c890b924a510ee0bb8a688873416477884cd20c10f4644187d727750cc61988b36858b0b140b940c580c21d6c4018769018a0f421ebc36f17fd0e9666b8bff18a20d3c1068bad063a1ccc1848ffc86571b4c95842d38c8a0d3c1068c910e3d0b162a585551a2229a416985551a2215446758553195a414453488a121720b1462383a5175a414445487ed06550e9636b8275069a0afc578871b1b7244442c490a7190d0b160af82c486570e4c1848bfe85a70dec5ff42c590e24aa4152caf104ea2eb2127c0c9246e497a0bac85f17fd05ce32a81728007000c61a8c2102e705cc0ba92170a9a093c5ce827515be1fc452c424f8876340c0018c3514b24c9485d8b2682eb05cc2a6843b1a06000c61a86b50dae433c5ce815d056e0cac8c988a9175105ce0018c3509e62e7415b81730652464c454843b1752340a0b9ccc502e6000c61a8207165e093c10083d719fe18dc150860d0c0613cc5ce82b718ea1b4c08a8175049a068c16987c321be15e452c41758a8e19941498637058a203404d824502ea226421c8489054a0ea41d5870b0b8633d2127c17307ae33fc150866524f6000c61a84f3173a0adc31b843b1a06093c97d8cc503460bd43698115074a0b4c3e3860a89e705cc1eb8cff18ea0b144068003186a09d41a8853f198a3edc27986030c1a081c21c8b2f01361522279c51509e6329228ac003186a10ec68186590f3513ce0018c3507ae33fc0b982930876340c20d9387165e196c3cd417398ea000c61a82c50f1a33142a38adf014205cc52c43d78876340c3268c75000630d41eb8adf040a26c21ebc43b0ce61d146818003186a31d431582c5101a0a4c3228c51173a331415b85470da604542198ce107ae2cbc1059139194a129c279848d20be0ea41d58f01211e1c4c67a9213227a489c9c0807b0dea17f21ebc003186a10ec339874518a22e7415b8cc51a061b4c2198ce10c56081c4cd853b0a2a1b942f28ca507ae33ea2e6c3fb07b910ee2af8ce117da000c61a82c50f2a29640af90c2886f1bac2e64433896a1b9c3574175858a20344d6809b0072108c2a3843307520eac67a859f02ea10ec36a863d21da170c3008245086e02c4057840f00ee0094011808b194a373420c942c82eb0b14406809b0a8e10cc1d58cf509de0b14406809b0a8e10cc1d58cf507521e342118601086e10343198641142a09145ce85c3022a1ad493181748c67000c61a8e4128324e347ad46018c4e18cc56f86d5048a170a21dc6d50c7a489c38885c30c0242940d8843a8c0303b4884443b973a0454852910f015601cc9098eec886710ec3008432a21f009c011945702422e7408a8eeca14b20e47208f928a77220c852853aa15316842cf85fa9f6f0ea41d58a1519e91fc60018c350fe2464c86f88a90fca2c9c681873f19fe0d6ca314b27800630d41ba8ba88fe3000c61a835b02be21c23cdc7e117d9181690b84150a9a432a2bcc35b26490b165f687df000630d4a438a5883f307e40da4217858a085c1a44563a80202a20d7d4492425000e2b18b270fe24dd47db8605060e2fb41848b9d0dae0bb43cd8bd9035e2b7c597828f2646000c15481f5215206d2001c00324ca15e2302c7f10ac606bc56f8b2726ea2cbc147818f0c0a43bca238f768c0b1fc430250d5863a3e0a7dbc7f1031e2fb415f8b9d063a0c247c147f197da0d345ce8309063a2c9c0c78a590caa06bc56f8d7f1f0a0dfc19a8b2f051e3dd415486610c6e145c3f84b27964e3edc1a68b9c9f6f340c0d78adf17da4f1c67f82cb063a0c24593818f0caa18dc7c28d7f07120cd4332919d221e108463a80af0142389a593cbed0ac615b415f8b9d063a0c2430247f1a21e06bc3129499035e2b7c312910f083631d465280a1164d158e5f681af15be29643f889ab135a05840b191690ac6340c1c486e90a723d4467f86372339158e0d7818f0fe20cdc0b0837f0ac51fc632a8bed031e3e3c1a68b9d063a4a822b1cadf165e0a3c5f68a591eee51243f881331cf63c4c05f812b194a158c6704ba990be2fb2590c2231a3519565f6836114b1173632a85cc95bb1c3c8908678835f)) (q (ReplayFast.packedGroup 6 0x17942d08bfd0b3e2fdc1478b0d18061b7c97f8b51069a0a8a2fcc6910bf1222e11481ad0b3e2fdc1ee86c10b4a1acc1498a9f03f20bb444542298b4206b45fe859f17ee08a44dfc5e9180508a60d6859f17ee37bc1498a9f1bda08a46d28899834e26fc5a842298526167c2d2823903720d341148382911736645a847018b4216940f781d08cf715ec6c8464b81c60a1a2e4cd711aba05e469b42298c4218642d090f71115089e01d85a50b46023c07f802e835b08a4534822711320d3414981ad0c32187c2cf85a10bea1c041878def167634246258af51a1e05d431891dd0dda192c14c87dd1b8a218c43482710b9219ec6a083c308ce12242438cb0845329a41138899069a0a4c0d686190b3e184c2d085a504521c443a1830f167634246258af502e63a7c14582a30d3629f40e890f700ea01e40ca8d8d1b1e2c84662854508962eda53ec6190c42222a151c28b0c3218844de888a845329a41138899069a0a4c1878c4b15ea08148ee87dd0f6a29f4151859f1a1218c430f861305161a4c0fe82292896101404d845d191529f62cf8d090c32184c34c869704724e7466b4a69844e22641ee8dd1137f0d341c248998526167c5348aef11322ba436889bf0bca494457a42a38c32184c3598d910d3a0a8c0c749bf85260f745d68de09133167c14983dd0b4a06e45348d97035a2bbc53e8dd1044e144444c8adf160209c44df8d3a96030f7414986190c3e1afc3098c210d321a6c0768711014a14f256fc59f0b4a0a4c0dc83dd0c3218844de8adf166e308256fc3dd192126fe1ee859f070a298c19b8d7502f235fc4df8d629133167c14983dd0b4a06e46cb8899053236dc2fc83dd15be378253ecb33034e29f2577c5bf176117e62fc917c94d30c241878bb0937b16842d281f303a1089e6f483dd1b960e1418483dd044e1b0431083471b9626f430c861f0c2624e458042278d82372c2d086b3044d26f6026804f1379222e1c2828090e337446d582fd1acd0bde6bf93b51af5089e17682ef21ee4ef44de41ad8b42169412a81d5035a0e0c6d581c307ba37441848bab10e2081c2cf8d0505fa359c17b86c10d66222c3ee87b505262bbc1478631044e068c9de82f08a230c240d38d96835b16842d2825503aa14440d6825507ba0e246e882fd1b06359c4dfc14b234506b612a89bf035a0e246c18dbb26f6096469e41ad84aa188436081ac937f16842d2825503aa14424decd6505fa36a2438c4d503862c6a423c59f0b461acc90d83be8b2f165c6c343dd87ba4aac8d0470195be167c2d081750e0234323bbc59f0b461dda2cbcd7b0b8e363a2c9c07b234114461c48daa87bb33fc1ee82df26390f7667f8cfb14d242f44de83dd02b6164c67a43dd937a167c1ee89bf19aa42f48ea8d9b19fe165c5348673199e048c67b8871175214446aa84cf0e22381a288c4cd0a1e144442380d321f2351a5d4c8711a9e37cc2878145108e034c87c8d8490e30fc41fb8df287bb33fc1ee92bb137a16842cb8cd517fe33fc1ee92bb1752349c2e3943510e10f762cb8cd517fe33fc2d083dd1a4e171c5fe831d1a1e0d3483684d487bb186430990bd14d207ec34d869900fa33fc2d085a3195a2ea41ee82e121ce4e4266ac5a10b4a4e225d4d0bd14d226f465685970b422ea4438ccd51a22048c6f98cfd0a1e21c25d4c9bd0b2e17a4438ccff0b2e29a43a18711175221c40b94cad8b26377a4deccff0b2e29a485e86190b3e184c34b8699255607ec0798239249a32b40ad8b9d137932b665685969a4f37c42d48d9c9a2316a4683cda1099a3522681cd271a5a133468a4cff99fe43bc87c8d8099ff29a43a18cff0b2e29a485e86190c261a648958153195b32b45d4c59f0b422ea46674cff94d242f430c861319fe164c2bf86968b27056c30c86130b2644ac34d4cff82b633d6191807d0a55165e67a8a69217a01d40fd8d8f0b2e43e267ad0bd249a363a675cc2717ba41b466d4a698b4a167c53481f715e30a4c0da4a6999d62b7c6758a69217a37dc67a85a119aa192c2cf8ccf0c520c1c1498af125f933d685e8cf519f6356426787111c1933ee17093ac99eb42f46f64ceb94d233ac3a248718a8621c2675ca6919c3048c66c4cd79c1e37e42d48da6998b2e746c74a69a17a167c7078df91b4e16a45348d06965f2cbc6e148999a0e22645d7480da80e43ea0ffc1ff101907f60fe90a8975b167c2d08bad15d12ede2cf85a1176e31fa50ac59f0b4a2852656d1cd1ab5329668d8d7d044635e2590cb211af132463488de4990f47d46a34c75881642a2623c06f00d60a9a61ac07700ea42a2610cdb71b2e088c69145978c32184c34c85970d352ffe6c985a91b592fb689f8d90976f524c6454bad95ea17a45774ba999aa17a466d4b9da77235e25abc48322812cde8de8282965f352c2668dbc964f369c6e382231a6517e62cf85a100ee01d42fc4adf8b422b7a578c299159d2b7e53485ef0bce343a534c59f0b4241146844a598cea371a11cc59f0b4a08e450ac1f5036926c6071818a935b363c9e88d7c9133069c57948719b4616a46fa485f820a4f52407c4e1080e12ba3f8c7f102e5203620490a88fe308ac66347d79e9a05ac71c479b8f363b123ddcf691c72088c7c047b18456000a3cdc16d1c711e463d887ba82e31e240b8478d822a069c76747618456) (q (ReplayFast.packedGroup 6 0x33c06f82711a4104363498047073a345c68d805507520434689883f1a56037c69089591a3e21043b285670afa160c6978d031a5a10a426e85b49083345468b804707521b04359815702b20f746918d031a3a0bc416693be8ecb1d9468d483f9a361e762c3818e821b1a4c68b8d1b01a6036406b8d2b1a42161c3ce8195028634c468a86c10d6601ec0ab815927220f7469182f11a5a043468e479d81b234ac06b8d211a36161c26e93791a591a4e68b8d1b0d26137469685831a3605443b2c0d303251a4e023839d0d2634ac68d815100aa034c02387651a5e16dc8f98d2c8ecb05449f746939a36034c228c15108a117ae23a83f88b2711e41fc4511808e0ea469385c717fd10260d4853c87f316842d184f0828710243494109873a0f3a07ed479025903962cf85a114d103861f98493107e1462043ccc10bd232fa041c22b1701011e2888593008e021c04185891601021e2c88aee8107167c2d180771361011e2f585110b3e168c69b9431273a363c5908d7903ca00d4025803f0b4216946c483f501c24e846c580471afa26b459980df01061e7444f8d5d01fa45a40438ca5271235ec53e8bb88107037c1138d710eca207404180e51b19020e2cf85a3272a0efc68d842301064b9a072d3a11b1615a424b8423085a503c68d404781c24e846c58d891b1e012c01f85a10b4a168c4ac8d7b008e037468d8087005e03f46ae80e51afe1be417e8bfb16ae165a072c0e10096168c2d2803f1b12011c06e8d1b010e00bc07e8d5d2742362c5908d7912b235ec0cb80e51b1e0fd40fd913507f2361c26e8108808f2c846bc89591af6065c07280e12742362c6c78d8907ea079401a804b007e16942d180471a36021c01780fd1aba050480682fd23c635fa023cd7b008e363c6c483f51af2079401a81430eb21eac4208d7f1af6363c0f2859f0bb24ef42cb92df1ab921066c783f51af207946bd8047006a050c3ac87ab0136065c31081fb226a0fe46c392bd108e095495d937f054d050e9d08d8b02824f3a070cd8f1b120fd46a380e11a360374420885f028605146bf8b091b15217e5908d7912b235ec0cb8d8f03ca00d401f91f512b235ec072804b011e217c6ae900d05fe222c6c1484181c2363c59086190c42167c30985a1135a1a6c652824d15ca08a457540e19a8e012c01f80e1010e210409e8b3b1ab9210602585a30b4a00fc043802f01c2351c6c4884101be35f40878b3b90be35c40b494291b19043e35f86c1021e2cde5ca8d809083503c6c78b211af2079401a8d8907ea2cdc8db88410eb620742118453274236346a383f50b3e16846c585690996125c664851e966f167c02485d91b0d2cce6bf8d8f0df22cca590cd8f164235fc9ce93a11b161be459982391b012cce30c8613135a1a6c0ba4b21a63a0b7c6c045938bd636442c9851093632c841dd45939a86164c4d84b218c3e184c078937c9603164c0c646938b3e168434991aa908f167c2d183be8eef03a414345eb8a22187c35f8847164217ac9e1853c8bd735c402180b30c32187c2cf85a31a3600c4643816b01aa4e846c68d811b161ddc5808cfb1f6236242438d87077e50c46bf84670846363c0a386f90bd52c864238b2094b3383c52c8e04964f01940ca4b21875e1d32580c59f0bb12bd62c48e04937f013408289be908f14449ce884692ff351c6c6816d1a35211e288884712fd2bbe42591a0908f46844258589108d25fe28893a10166144430c861f0b3e25fc2ec848692ff36246c5897f0a221ae435f859f0b4245046c3846715de26fc08285031aba137464b8c9915ea363c2f48c9c95eb167ca4b4aef95de351c68d816d295d17ae2cf85a1195632a42f385eb13812bbe28880ff15e925fe6c48d8b0166186430f804d00a22bbc6ae848712fe361a57ad1a100f60472577c6b90d7e0134028850295bf012c9344a7d8596439a534c68f0be9298e2268e40942b05448e442278096089a2e6c5a10b4617324dfc5a50b4600e48d8495983de09b48bd44ed89da14a244cc2830701222e1389236901303a488545f982ae468a288cdf925b636121eec6c10d6608e417792cc8547021c054423186c62c12114c5e90bce05d20fec04b009e0a220dcc36106ae28aa0d6c29303fa06b4114823103720d3472341b983fa06b440485a50526167c0dc81ad03fa0f741b082a30a22278a151c59f14c508c60fe81ad06aa0f7431086c10b3e16941a08c3f155e0d7c58d8231037214445b042318c32188436086b304620bb450a8280845306b41ab81fd84520a4c15185f90d6608a41498a15153e06b41aa86190c421c040fe8b0d0512167c5fb83dd0d82369c6c881a716a246f41788d3302a2028489f921b17950a8e15182290526285454f81ad06aa1864310870103fa2c3414489590b3e2fdc1ee86c10d6636940d38e0f1bda2d4438882f11c1a46f41138d3102d635da151c5a117fa167c4df8bf6845316845fe859f17ee06b41ee8229137e37841c68dc4845306b41aa86190c4226f41408b0d03fb06b41b28a18835b0a4c2cf85a50c260a8c3598717045207e40d681fd1b222a7c30c85a10bea1a74593844d10711b7e078828683fb0a8c11486df03fa01ec5f646df8c260a8c35992208547222c11481ad0b3e2fdc2d28293153e07e42fc82a31b7622646ca42a384520a4c0d68a9f1116) (ReplayFast.packedGroup 6 0x1b41918039007a00fc0388541122a0c3c81f8fd91c961d0c11187b10a562fbc28a82528a8300f401f81a70b1a3f62190c0b9028601b401c803d007e01bca018995131a251436494cd12ba17ac4918321061a0d8c9f8899123b6238c0d38e3b1fb23f5c7ee842f0e223f6a129c541007600fc129894b0d2a40823a4c92d0bde24ba167c2b5059d1a4e022922e8bd70afc8cf45dba99a236a2e6c5ed136916d631a85c28b2b166c8e145939d7e38cc0b38f468b231634499830912a9163618783131229148e7a087931e2913ce2918f7c88bb00ec01f845c89073b04a408f4888bb3eb4a388ec088a3150c76042278142390a0e3cf0502ce39920a1c1c7044e050a204c3131dbd094e01c803f0811089e0e38253044d10262a0887720f1094e00a801302c9089e0e38227081215544c4806d00e214ac129855f130d094e4a289950a16094a204c40908a215540b94451881201b4038822b0ab2149c22e84b308a111760368015026a00ec01c893b12be22e4284812b1d5638740b38f0a88a300ec01c89490a123d7c78181671cc51026036806b007600fc03885670a561022129c06d00de094a204c1931129094e191830f208d089e0e3822704a625a44aa8123135610244d5866f08a215744d14451817226ec367859b05721c1c25a86ef0a0e13cc874897911e2104493d440993021cfc036806b00e2159c29584af0e7e05d424783570e6a00ec01f906920d6133477b42538e7e071c113825312ca12cc4a84253838e089c57f81c700da01c42b3852b044e094c2f782f785ee12cc1fcc0b912c50bde05c894e84a7143c2b3806d00d601bc03880b90bfe064c7e042278e6a25744a2899500da00ec01c806f061e0d5c1918e491dba059c7aa41c7838e19bc1bf821304a60d148cd82f7044e0a1217bc06b00de1cfc1a782b084a7084c0e3837f05ee1cb412983e1869e027a1eecbef1f110bde337806d00d601bc038881121ea089c14442a38d2a0ac2129c66f00d6005c03780710e7e02e415885ff050a0a049ee85db03a1089e03580130ac2032a0e3c999021f255c4e6810f04a5050e4ab8999139a12cc4b6410f939a255c8cf906d057e25b2086c59b22f21ebc90640b98daa394204fc20b0c8a4f22042c04f0096188c30d828880b300c4021887a80af451493e81cc80ab0da41ad8b1a80a749ac36b9404802308cc411400b8022002c0c78d5c801700446ae800b008e0ea430f86130b0e35a406c8d35281e11642c88d6e8023004402a858700a50156008800b00aa0a4c41c4055808e0ea4309914300a7063c008c00b00b204346b880fb0016187c35f809f1ae2002c2cf85a500aa34dc06b80851afa2de40a18d790e0217ac0238d87073a363c0298057006e35ec2cb819700221d2440187a525da02e40e3410d8016043469b80d7166e35f2086c10d10323622086c00b01b2037c69b8d7d00aa089c087409f8046102202ccd8901b2037c69b8d7d0546360202ac0390b4a168c56f400b821a036c1f083f90b1a14442e6800b1b7e358406d8dc309ba35f406993c101b6035469c80d3008e0ea46a58b2f02ce027c6b993f508ca4862005c58d07f214442e683e1021a035406980470752167c2d0814305ee002c38090f91aba34dc6c58d8f1af6165c6c382ff09ba360c6728271173a48dc94e8c8680170bdc1f0810d01aa034c005895921f234da005c2f70b1a050c1fc85110b9a0f8402a805900ae034c02383dd21f2362c6bd85971b0e0e7426e83d325e6200400593ea87bb0bdc1f080d321f2357217bc58d02860fe428885cd07c2034c38082f707ba11446bf43dd8e02050c28885cd07ba285424144518b42362c6c785970df22fea1eec45107b90bde38082f708ba44fa288c6b90d7e1a4c281445d8e02050c03d815127220f742e684830a22011c360859f0d6635ac6b68d451abe358c22e900a8a2314442c985951b660bf46f045958b3e32d422e812b148d164e023859f1a0e13345f78d591aa216a467345119bb20bf46d84483808e167c2d085111a0e164c6fe84831c11144636086b305e2167c2d08bd517ae2d0c28893b08b27011c2668bef1aa22f922c6c3f907c2043406d80d501ba034c02386c10d6636246b48d3f1b8237fc4ac8daf21f2375417e819302a2354c1ee82f1099a367c1668b4287f3043406e83f91c0a03746c480db206a3702241c5a917e10fe606983e124060fe222ec047075216a45ff8dd305fa357a1fcc40707c2043406d80d501a634dc6be847d095e1a546c843e1821a0f842bf80dd1b12165470243e1821a037435c86bf07c2140c2ab83f915ea36221f0c10d07c211742c685930906161c6ae45938b0e362a2c6c0470752187c30984610b1e16346c844838ace036c06a805500b2011c2cf85a10b0e34dc6be8d87028625641ce84dd0b2e0f4c6348ce50ff60eac41d851888bb0f8408680dd008e0ea430f861308ba36246b48dfb1bfe13742be8dff008e380421784c918ad0f8608680d501ba16842d185cd07c2120c69f410d9a2e043469485b51a36034c02383a90c3e184c86b857d0b0e34b42308d2f1a5610a426480d91a264f7451785931a311a4e1fd93908b6b043469485a10b461a4c2e685b507c11a4e0868d2921ae346c2d085a310960f6c9c885b5890634ac06c8d128b27034c0bd81791a4a344c2c984831a56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27341b98939064a0c4c0ca8f8c86e7000c62888f3021e027c036806b007200f462381950f75089e0e18436834f17bc2f489c2821f000c0d38555021d069e00185551331000e00184c7044e1b741b988a90fda0d9c1e88409034e145486c88ec88130f44113809f00d601bc00182af098e00f48b788ed111e17ac49743d1844e027c035806f00060abc05c84c7007a414c1e883f922de239c44785eb12590f46263822720a60d9c36e837311521fb405c8003293e24b428a946311cd0dce63884c6844f131c113918512a9089e05c89bb013e01ac0378003055e131c01e88a50f6a089c4b4916f11e24eec2f58932844f000c0ba84c711521fb445090b906ce220c499851528c623c20d3c6dd0006131c4b2892f021b0adc4cd4003898e0d9c001810d0dba069a086c4c700060d9c08681a798e222a43f690d8821b1b9431b80b9021a131c1b380030406087432d809f0026005c4dd89c5126618c42d0865f27f20d344b4821b278a4b42086c003043a027c62384c7051e0d9c101865b0e0a00f444782270dca02e431b89bb138a18c41e881a70b42197c08689691f9a3f3c20683350c49089e2638003040f0a3c1b3909f18e1000e26380030c6e4fe4103822728be4f24145820d06e5089e00184c727f218dc04f833111ae23c436486dd188e0c4c63888a310ae42cc91a86fd11d6179432f86990e862fbc47142078006131c9fc820711ae23c415b86dd1335081e001945f27f2081c1138932840f0a2c263800327f21644804400380da01ac03885410b2a0d3c10387430e220654295824d000624a449182778a861172001c06d00d60654263803b056e266c36e800304ee2652126c06f00da0c9401d803f12d22464204895c840f0d3c263824d0516081c1b9c96912321b74189836722fe1e5a103c28b098e081c32d837307bb4b4c1ca424d8c6e02e4263865b007200f412691d1040218742f285ad06e61c944298427125a094c1ee8922884f131c32d8373007600e401e803f056e266c36e89bb0bb63b3c70c8eff1d8a16ac9d792d11f36109c4bc45db822a26522d6c4c712d20fe448c86dd0d920c4c32a86fc8b2b23c426383670a82235c36e83130b1b47c46384541898e196c1a8834d11be081c3f088da898f027c26393f906a2234c04f84c70a8208740098017069a23e410d8595013e18dc32486590ca623ec48285a1218d1506263809f1212193428a88d30b1a0d342a04595965a23da2c6c09f098e145446989090c9a1b5c01d803d21a6150647b8b2d11f1145604f806b00de0d44157945e898f027c28a890911ea00ec26388fd0a82045477a4541813e23f447a806d00de01c43a1890d064a14ac1898bef2059131e04f8515121223d426388d311fa027c05c8903034e00ec01e81150f1a3b343a1854311fd131e04f834f11fa027c263890c8a2b027c47e8673013e23d405c890300d600ec01e803f00de0abc28a88d3034e0a647ea8fd11f9a3b1c38884cf1fa5145604f806b00de19cc157864d007200f4322916f049a23e410087e111ed131e04f88f91dc223d2228c1c308ad0f8615a859487bb3fcc48d43318172239a190c363053245fc8c342f7822a3b9a151c64d0cf109de08a8450828742ac3e1409f813e0bdc04f827702860f8412988e0828702e404f827706420a8c0a1831300de01b4192803b00e2258c46f895d23b625942ff85ef022a3b920a1c143299a3b844a242a38172050c01c803d125a235c48d820b23b6191c12683e1125e0a2c1518918864309dc0a193f9069a0d442ed88de85470d749984277813e09dc17b806f00da0a8c1658325034e00f419083131fad0c8601d8039007a0c4c7ee8ec91c761c440b68fda85470a8c17bc97904a7190c01c803f04a50a8e15193f91246246c32183308547050c151891b069a256ca66893e8547190c15182f706420cc60a186c90dba00e401f89150b1a0d8c9f8892f0cca413c48e865922b6228c45488570fda37aca4484a30f610c8636481430dba01b4035806f00e21b5c1a6832312760c3c1b193f112ca4d4c295819507b90bde491834d12b90a8e10e8143299a08145f589450286467ca668039007e0acc1ae8719065225448c9904f115218144a042778172027c4c689bb12ea09dc49693f9069a0bda13bc0b91376050c4c686cb0e0a01b401d803f00de0b2c189832504ee37248158edb099a131ca53894e84ef0874035803b007200f401f806f022a38547648ee704461c4476982a308b5094e20a854d08c1089ea668914813f0c8405c806d00de0c8c04f89bb129e0bdc18785eb125a0f84473803b0072028408a8e14813f050c01c803d04a6255411388f10416476c13b809f0c8a09341a8864d05164be4499422784a60c841d5806f00da0c8c01e803f044e0cc42c88933034e3f62198c95506420eac367803b007200f401f85eb05d625a48ee82050fba151c05088810e22396a113c21d00d600e401f806f06620ac414c822684a70c841d5806f00da0c8c0a1806b04a6150428a821d05620c3c01c803d007e3f6472582231ff5150636785ad12a11456259945d12ca0f84476425386420eac037806d064600fc03891db04a6236c187903f0e8614ac5f7903a84a70c841d5806f00da0c8c0a18721007200fc12985eb0a2a24ec1ae80a1070a395a28ac039007e4122129c3ab00de) (ReplayFast.packedGroup 6 0x25cc4178970837f010402e80510096049c20d84870cd2267c6f188a510d220544838315004201a43288977032711640c986d50779064e02e80510096049c20d831508be0104094881500ca018c00e801b009a4dac14f834f031a05941c383730a4504a6028804b0836121c3318815062a018c00d88c5118622c446586e71bc622944348651117a117c09486c70d464dac4cd88bb069e43ea094c0510096106c24386631196378c4528815116221a432888bd062a11641d488a3104e23042a184d0824f157402e40bba68e47ec93f404180ba1574028804b00ba0db430d8315008225ec22c86690cc602ec4d289c7139626cc032806700d2273c85b85290bda142c84840bb936602ec2b4805d06da198c4e5867112220194031806700d2064c157829509e502ee1b6805d0cc6272c338891100ca018c0338193055e0a547bd404180ba0db433489c70cc6272c3388911115623444d984910aba26942a28051009e0104025804d1e663fbc8408ea1024e04a40e081bf078e0f2c05d910086db012c02890e100b90c563088615090d017602e898513660c544e5848f079e0db42a2897a86db0c541fc874521290c5602e8063003a006c31b831512f610541fc92f109720f44277431580ba26141b689b280bb01741fc843d062a109c0328063009606344b88543078a3a1221ec315084e0174010806908460eec24583cf08460194031932d087a10bc0c98fa8887b019403181931c6110de35886b50a050f3e02583ce884f017418a802100d20fe41dd896f00ca018c0c6932d0a8a102671a8fbb08563eb21fcc02100d2105432187d887a32e5490a816522de43ea1e7cea1078b01940318051032614ea1b9c37b06ea24f2198cfb308ce3a1202ec33100b90db6245806500c606342a28fba86af0e1478b433180ca018c00e801b05e206340b284b9003a006c0b28385010a0cc41ab88cd1176533445b435780960134291433186ce0da4458405d80ba2334277805d13060d5c4b58331126d0d5e31e86d500c6006c00f802100d20d3c87d941d25e20ee2198c3752322228485c932480bb017445f891f06622fbc4be433192861b3431e86dd250e0c3415a83c51145017618a86051146215c36e805d0bca462c198892680bb13bc31e86d5003e00840338069244e01741dc81b3048a4bc2198d18b19f2251a18ac7b113150c06178827512c212b447242f1869a13ba14fc063003643ea13bc4850902189212ec6d705e105360a68bef02e6141c529414d948a290c2858a4a826f0534099813709fe4ca2129d113090a145a126c473019e032c25784a9012219942de41c980063be2061c76b0fea030c00483ce832f065c0d585e90391069e01880d50e95065623c80ca82ab390405582432801043e03b80750bf9014e0aa80528173215c3e886e3061a33e418085e510e9027e207864f08d101c67d3838d1f1901be1f783ac80db0504097406b8922123460b403fa04a0b54732403d9cd63b4412e8ed680773a9c838825d1fe900e674a82591fcd005e0bf8f10802b123c1e690828027096c14f4003802a01bc00993f900da0c94001803b007a47e200ac0130006043c01f806d00e214ac9fc89331246143c83140038026000c05c809f00da01ac01c803d00de01c439f93f90bfe0abc1928249002a23c419888d311ae23b418982950bde3ffa00ac0b900061cfc00993f9007a027c035806f055e1abc00a89bb062a24ca00ac01300de000c03880b90e7e17fc04f806b055e4fe4357900f00da0c9495287488027043c036806b00e2005c1a88195002a004c388852b007e027c623803b04ee23f44718359051e28940ae9132807f1d844d54015821e01b40358017032a027c1a88c47069a00e447c88df051e3894050825312b5004e00b834d0006027c00983811021004e00980b900de01c42fd4013813e094c087806d00d6005c0ca8351188e0d340018015002601c40b2856109521a7ca5d837280331c5c3228352802f006400180b9013e005c0378071039a00fc378946d0bfe0e048c0403f803201bc0368325000602e403885fb007e18dc39f86610d320a2c2c8824d034e0fe44b48919127613542f48db4834f16440d390091229093603880b900de17ec04f8903121a24142f4904c834f0d5c8ef91ee807f0064037806d064a000c01f824d0b22069a126c96506da25442598990834f01c405c806f0bf609340d3904c849b027c4868969225a24ca0d3c1a70b9900fe04f806f003201b4192810f00e21c44295824d0b22181c47e89951246527c4c8401980de01b41928003021e02e404f801700e20d3c00c873f0e2217fc29581cd28da16441e886070ad6264200cc10f00da01ac0ca809f069e311c0378325017200e401e803f00e200642fd8591209a3dd47b18e271f0e088c2d48330803301bc04f8017039a0d3c623806d064a000c05c806b003201c42d086670de2204484285dd066a17942ff86370d3a189496c843d07a3027c2c8860711fa263449187b311c50dce04f806b00de0abc0368193115e232414a8f8080070f44001810f00da01ac0ca8373013e243c01d803911e6311c1478eb11c4a3ddc0b687111efd0f4600183d112720d449fc43d180060b2c087806d00d606541b9803b007201bc4e6832506263acc7138f8302da1c447c543738006043c036806b00de)) (q (ReplayFast.packedGroup 6 0x286225dc299097520de14c8a8b061e29fa292c5251fc11d863b0817283eb07d4a0f82a8906b00cc01b80311c2d20ce4008a32906319cc269848f1941200e40180df01b638c219ec33d0d8920be6628ca507f11c0e3818172904f209c53085ed14b9209e2f78a668f8705ec79f47258cde48ca291c5230e4a39d40bf8f0885f30be478747b98f86037c3dc4823806a16a41f893aa9033069c3b3926c902f3a4c7a981791e4d020604092b91c4112a62548fa687ab171c1ea42118c2e0844105889a8f5b1eb4756481583ca077c7e547ad9d5205e47344381a2361eb41c048039c4a03747bd47fb9cf2035471247f98ff61fe2400c491091e28b23fdc0dd01b238423fcce3101aa3a023eccf4d1d1205e479147c3a472479c74841fb83ea07ec12e44bb852a29ea141cabd091a2b0a10ac21509760a0a3dcc0d71d01112e22592b68bcf17bc2f38aec8f6f035c06d8e108f6703dc09847af828a04f478e47a785320a5446a47a58b4a184c360889b04b91e7e27e81388f2f18e48b14793806e3ce23c6cfe903b64002256c4f709590f5626e92eb262a0f523b2c0a113c11d860ba8491091e314a3a8ce7b1e7e05e47894749a3d23ad2392c52302fa05ec737400584b2001237ec27916151b9637286fd1cca10a472e46fd885610b483f46e5a0ee397c217908e8cef3a4c233901c86430c3c19045bb891e3caa218cfc702d23b12202c62b10d2202c2188c9f0ced09be1a791648393055c07881c8845f19ac93d419b833606ca0ccc19904de013c20285bb225e08bc28a93428d4b1b5c92445958d4a19d42ca46d9879a21fc418914a8593009416446d19f5210bc71846cf9d023dbc12c8f7a8d5f184c38b46a9967e0ae45a9451f87e6147a164c023059107ce02781f300fd19c6326865b14f119a636786d3174901ae0358c1b186501ae0358c0b091e30120fec6170c2207f21bcc37915ee0df44fa437986f20dec4f24655806e00d40188e3c817b0dbc05e463381661caa292cefb059a40da272c27908e618921fcc3f902ba149456d84e515d215444ee8ad3092a2a5a290c6d7057e0d3476543f98a4a2b6c2908aa707f20d542728ae911d22b242a585530a2e2b041a69191150e18cc45145259592150c1fc835509ca2ba49218ad30aba2b046398ae6836b0b040da43f9952e0fe454382b50612139457483630dd22b2419593d30f850fe629282bf07f114962728ae9154e533457343f9869a0d0c9c183f889cb13942aa8ada89cb149453b89dd06ca159c272873f15ca0aa40c782950e6a3de2292c521154e159c54b89dd06c20dfc8dd8ae7063a0c3c0c78f848a432b9c56484b3152d13962af8a9715a615542b08adb13ba2b0409584e515ca123c573830f0a4221ac791936f1f19148679a88171f7913964ee865514ee2a5c2728ae30de220cc5538fe315cd13965698a9713ba1584560855515b61bbc27285e50a4a219441b852089cb2b4c573856115820f3454b89dd0256155456d86ef0a16139441a860f102621344438ab9232a12242b9465595ce2a5c1878561158209544ee80bf0caa3a5c06780e31f1919564ee8a97063a43bc36b80cf1a8604dc739812b15a6156487c8e888ca349748c345218a422b22324c6d7069a2fe2194c2b7065118ce3e392b5152d18c63a186a08c0f1b2c31945ff8d921fe442b85af0dfa068c18382ec884b1934102829906ba4fcc2e692d110e61092219c6d3056e10ca2f5c07b249517769628ba30da633322edc1fb03ee0922007d401001d1476022899707d248b207ec0e327b903060a0851d238e01b2003c36323e23102002c1db0f4e1da40608005000e03f2290c12b0a41175610982828b9b08143268299154a50922e0c1a306e516f632f86370c4902b6a0080ac874f104c1d345ad815e02c4011928c8b5702240b2435986b251ba2cac52510c2459a2c8c15f065d0ed6396913c8007000c1da44bd800612f22a0c003288514ee001879e8833000c20c4529800646fa0c8c0030321145e00191748a2b000c8b944f38006441a017c003005d01fe001807e89a315540c744c78cc25242256c6bf0d761ad454a44a99d1205fc7914499827e04b2070c14109ba119c07042218c060882243c22b1e9d0c0e3718302813f123404f41b986c606e223cc14b27dd11c632c91ac853f1b2414f419581ce0652084c3e5021111a636b8bd888bb1b5c85842ed8dae0bb2177c6d705dd105e36b8416887b0dc4a3b44278dae400a1fcc6d72595025e04b911887a318e47fb43cf8c7227fa1e5c6c90f71052636b814885e71b5c179432f8da20cba1e3c6e710b50f1636686a886e71b24802436d8db2170218ac7b71efd0c0636e92c6853f1b749f841c18d924ff20dfc3632821064e01b930682530b9c59c412784761fda054c663093218e420a854d0aba514c22c83a9008e1db4a008487215e17646e780a909dd01761a784ee8083012c028805d0082049c20d8487102a198c33481290326242c4d08d0b06fa221445188a11152215c85c87ed037e1d444b3834f21b223ba0dfc4ef132627242ea89b883270174020812700a2012c094841b090e19a43248815032624044d4899d08e2229443186e7037e269c18084ef125604344b0834f1ea223920dfd3371299064e02e80510096106c18a802100d2064c0208127037e21b4453884f19be) (ReplayFast.packedGroup 6 0x235a4bdc38300e1036e72c901701b625ea445c0d7111525ee80b8f311d3640e44458fec92f314f4430c6150c362182287cc8d0a1e32724bbc7af1d7d25d60ee81e71fc908b636b8a9483e70ffc11681f292e70c4c1848a1692e30d6c1b083df09222eca4b7cc930a163232479c96518ae143c636424fa67a093a400c80111e524a649489f08bb7176c12482e3064925b67d08f4702fa3a0a4b5c055107d25a631b871c890b121413443fd84ce0e1a0cac195004e0ff24afc3e912bd259e30b861d0d352596285850718c1258e7a68e8902fa3e9a455cf8f11563e0a4b0c2fb093110e64b08438884f17bc21348b991723e8a4b0ceef0992132c775495d87820efc03e93e881e703cc4ae495f87ee3ed2227c0ed089e3902111c2231c5124ee49d8f7d1d063e2478e888b1ee125760aa8243089d1b3e4ab86cf0ad23a0c12c8f7092b7190c97849579efe255c7bd4959882a106c25349578ad23df24a6c0ed25c1246e03b89f284b7096c48d437b87be0dbc1bd493d9f423e8c2b48f9e86f70dec513493b9efa035c74147b18cca12f2056c0ad0d66184c38f40ad815a2fe40b987f111ee1ec436b8faf170102b60568643128a24ea056c0ad0a2e24f44a689558dae2fe24a6c93b0c8a253249ec0ad0a2e18dc3528799127a506443a49519e3e3ecc26e8fbe8d570adc355493392663e5a056c0ad129d088e1118f64929f1d147cc494da83225263cc8874928f287451183ab143524ee3a2871c815b02b47ca882999de252465e40ad8c6e25145fc86b527be1b5c3cc871d1052251c1b48f971f1e3ad4499893b02da02b471448298d6a4f7c0ae86d710523e524a4c50b0a0e336a4a3ca1f14a6290c77089fc90531b9c2858507029a30945c4836910524aa24a2c0a90ac9250e12d8d00926f24dc7e349419e7e05ac714493f80f633b2056c683015924f68c685649277159452d8386927303fc41249379f8615a47de468ba28e3e820d3c767034d02b634580ed015924ce7ca85691f2524be0738ff892231a0c488492d94da24ae5158a190966293220ec63b083924a64f589e7096627a2493c6150c361a72491c30f000d247e0ba8c4920da30022f9c237273610fc31242f5a5020bd42f990f6923b4bdc34e458d86ce163248dcc89091632ba205c65f0815246618a8f8a922b1a0c0d0440b881630aa217c047085e10a4695424d81ce09323e9c6610fa524463458624921f3dfc06d8e348817102c203869e921b0c3c1898b409213199458149078612001a482c02515c1240e41c8e6486570ad419548f3946a122c51e45e385fa2f12139d39f0341096e12d88f3091e3152135c27304d6178a133c26704e6189243ed09916ee4a9a12dc49111e5095e902825704b63a320bdc87d120605ec0be8e72920739dc0bf8f0c90fb3a6c79881791eb10f960b9822b18b10f4e1ce83e507a5067e0cf802e825f21f409780fb1d59240613c827691ff0cd41c540c390fa030c3c048fd831e232247dc4b7219d23e613e862491ef05cc1158a448a03140429144258c561092420c08f1889069e02181a683b3076496f4463827a118a408c0e91081042e08588108f6704f43d945bd8b4216f247ac6bb00a510d6315843483bf1b5456e40f9806603e20cbc1df032d23ce653848d18ed005e7bc80171cf101561b280548a77500429d48f186a246f2357c6b30d5d23b607884ae901f138440783e2890f05cc24387f091c3405c79382fb2001235670d816d1d512146708816d1cd114ee29d90fa8ceb235446b816d0ce916be42885ae90db21b447048eba5aa4f2ca0791bd0da310445bb42a3a2ba45841514409881223ac368445f9d6a117c7cb444f889e10c205ec9e9017a279a241c48311da387c0b68eac91db05ac0b48e1290ff21fc75e48e98c5218b41fc47d78fae3f1a470cc8318f9210665b9320800b238400240df81b2037c749400591d200123fdcfc510823b0a2f3c5e707f11ede3db87fa838f071c7b0485b9e8a216c75e48eb885a10a471648e99e6a3fc417e90428337066c312481181120ce40b247258a6221d222fc1691e7d116e40887248827116c321909508be104c1de453b8c8e08dc3124431a80243ea038c0711f0106d62188f4c813306d404c853a91cf059c72a4005a03e3fc48218f351d46035c09f800485ff0bfc17e903891cb3a1c7a581791e41238e03382ae91c33a8c7ae81791e6909c61389112911f223c7dd48df9e9a3c8c0bd8fa68ceb391473386751cbd235e46b8ed891b7155415648d79e0e19d478048d5a11e409433a909691a7409476c84cf2035223e4478ebc91a308fc16a48c98f363f1a462cf1b1d0205e47a248bba20a3e0245ccf1f02fe3a1245bcf9f1e3605ec7a2488b827e222a457c6130c3e1162455c38d1eed226e309861f08c106d60da82ea911f05a47a24833900220cc2468a3a91170bf4002488780fa221a024c049008a3c62293c07700e6149a443c0790a4d2186a008860910b09048f648818a5e1892320c641285921fe718816d1f7521ee78f8fa302f63d22423cf7f108e3ac2121c233048618921f1c3e3015521de30a9254898b184426248759c52511475a486d8bde17b463c486b848e08dca00862510c31054055485f813a209242dc1671c61214e1848bd0909b024c068484782da3892420c16d1c6d20fe0dc8a0906ba))) (q (q (ReplayFast.packedGroup 6 0x15406d81cf0e89015602a83530a7214c4a2d818f01b618dc38f8a2d28320294a1980771059073e2af879900aa0d4c298818f0e4a0294a198d4d21c624cc3818f8281b70154056c353043d01563cc85390a62063c0e7872500aa3e643a2855f0ac21cd43988293055a49ec12188ed0e8a1cd40c7930d19e622aa02ac18f039e1c942d58105003a14e429b853128b6096414984ef074a1cfc9c386b106e202b406d83871f1e10e402a8cd114990dc639f838709de0224a2d818f245213849cf92e107c6245407988aa84b3063c7cc81cf852619141fd81cf0e161d14117c72d0e62217a0e7c3fb052614e44828531031e425447e85ab047e09144758247020a08bc2af85610e7619bc33382ad093e24dc47b8371143e0f6c00b81cf04b1127e986841d99e601c21edc5f502e60dc4041822b0e8e3324292422f91fa16ac08285390526091c475823f011214c400c86b1212a0fec322853728b610741178b770aca036c40784371516273c1ed441d831e0e1c25488f712f648a4679893708f64c321fdc2930a7214c40c7938707f61cfc3858387093e042c11b85d9083a159489b8487149325ac49e449f8a720a4c1fd93870e7e0e1c298818f12d63ada1fdc53905264e1c322853128b6063c00c88fd0b56022411f8247020a127c33083fb0aca0e1c21b922900e123f629888fc92f31a14346882492b315344e147258e4a1d22494c14d1f852386865871681db03b4470847b1da923b67c7893306e30dc447b48e1889a129a1b8c1730456287c1b88c1e916b05d494d8746819f034487f80ce90672564123844e8eb711ec47645038e9a46a425c41b3804a06ca18bc69d0d3e095e32f85fa82f73ecc75d816d1c5d036e9cf8502817b1d344bc408193ce28244fa810d1431001627c80f526e20e2c00280bd02f640044709019116a27d450b8975062e020205ec38b02f6095c05e80da825b01cc84340818eb61d2c3b4877b010204b473845d392ce174c6ee465d9066295a01dc17b11ee24a401d882702ea0f7c5248a650cba297a3b2c765146d27564ea89e313a653344f04a8ba2460f6a24fc49f23fa02aa543c6f9253d111610d844494fb05d41ef8a6b299a289a37fc6dd26b61bfa53dc4671d0509667b682591cf9134e18984d28be70cdc1a943ff86a63e621fdc3ff01da0fec53d85f287ff1a7c34e83ff14f7197c1ed4a77a0963b9c0b68e4e94d3419472a816d1de9299e7ab8ef502d24192486c13f12191afe35a86bb0d7e44f252ec61723ad208e14980eb1045287650e893c9047004476a41e583ca208a52dceb902d23d0a2ecc6370bb128b64a489408d07484c0908073287d1766341800f81da003a27fc683089d13f62ec8a2c833f013427b84ff09fa0e9c0cf86c494a709fc61b91bc9477079c51d4a258c3e2182123c237048e189225dc4bb02e92876118930f274e289458683091dbd27ce4f98a1d1711096e035835d04b525064a08f96948715a4719816b1e8d28ce909807900f617f49c79130825f04bc0228f1e825f3b047df8f1f00663a3c3bd812e93fb19143219418921b0bec349438d871a211a429c9fd121a214a4bbce851ee63c7c7c5888b1efd00d601980351d5d1ebe04484e121f50fd63d7897702823aa21f8c3f51466422c1f8907283e707cc2eb810e9477076c7b549a993523ee41f78fa893530fcc1f68faa87eb0fcc1fa4995934e265424689a887eb0fb41fa907a94670fbc1fb9074945b0fbc82a4a2584624c3c58145d987e60fb482b45038bb2140a4a1cbd306c6331a118c35d0461096e12d8942943f05cc1158b248107020c0b9483187e61d721c6c38d0981134e41884d2943b0c3c5a149ff968a0c3c5c948318ace20c493b49fd921a2dea008c0eb002211124f9c30906262f6a4f2cfbb0e223e4a4e4c567094e27247de46ed86120c4c5f245bf976216fc5a8425f8dda097a32bc063164d097e32b825e852f1b7418982b706ba0a5c98049dd91e6028456249cf80ee02aa4e6c5450a86315a4e4c9c9189e124464d49c9891e4ab24e3ce3302da3afa4e2d08109ba3cca4e1c799024212fc867496f8a0e25ba4c8c991181116be31485ae937702bc0588e4111a229d4013802500ee01d434f865f285617ea4dcc28b123226b41c68f4102d638aa4dac0af21fe02c24d9cf3b1efe05ac71249ad9f1626b479e49b19e7a3e2c0b48eb2898313047c549ad82d6389a4d5c31d00e1163663888a90fda0d9c2c6839513560a540ba8313151126362f6830f06be26324ccc6e71331097e0e1835f056a0c2412f49ab86ce43624d4c12318c5269e0918c94934b19ac14249a38c6e1d0c38b499f957a533454846ab8dce0d743559050933b4e8c82846ab8d5622824cdd3510cfa026c2068f2493331b743748be4932b1d0c67049939cb241bc0b68efc8f9f42d462b43058572494c3e7830484630d9c118499198da53345e0498da2da1a8ca13435985720c3c1ac40b9856a02e2167c30f0d9a0b3a01fc299007d262e1a6936a8f8303643e092b8883f108420f8085005d26268c381432569261e30685948d5712d435545f387ae18ec11f853b0be6249a369c98523d516d61098b8c8817102c34e419b8c6a0e842da868103351aae36986aa930b120c38887489307008c05587d693030d3c903497d869e0e920b3ceb31c4e059c79e48d7822a) (ReplayFast.packedGroup 6 0x1f5c3ec871504ee033c29788f8828b01540c786d282371314124887722aa06da076c62504ee2132024c0490e7e063c18e80ed1f1a04464b989f5061e2812076c0ed000a0154024919b0c6e0444067825308fa297413b411181da439c02a818f0fb103b60c780ec81eb001419a8880809301540028049031e1d242b686b70d7a44f2024c055000a03d40c787110c6e2614024821724d60c744d68be70222084c8ce8349058e107a088c055063a26b43818111137225cc4d983790d2a24f2088d0e700aa0014291804b019e064413b404981ea063c02a898521ce044438586370e2200141a7835506660cd408784d90d7e49ac27a86c5063a131c1c486db135a18945f387030e4e2294405913910a623ec024897313a243744fc404986aa1c9c4508789081a051402480311c6a386c0b78a4302f21caa024c9b303ce046c1aa8727114e213c20680491006058c52186331189058e08d8f1f1f7e47fc7a48fb304f6147417e8f728093012424484730d1e15c42b987b711ca257c2a18a86828b1a5495791ff1486231208dc13f028e3c72087d1a70ac9040608086e30dd229b2080ca170dba286207ac055000a063c07a81010fae47ac38a852f233a26040d7410181ea063c4d540f5831e01543eb8715000a0cd429784c70c4903b602a91ea81b711f490540a78e8a364202ac18f014e14c402a40a78a62029a056c2a90fce005c47b40a7831e25240028339066e02b4a5580db014e1c3c041c7310105036e0c787451192046c88a909900e102b60028337015a2cc44ed40ad800a18dc29c94b50cc615948ce816301a20cec19c818f014e244438584f50f3202b2064c8b912ed02b618e801110fe05ec260846710a5029e0c78018810714e4a5a40558f3225fa00cc7991191004e0088eb702fe235445c401190a23a12002c18f000a0d4c6c0800506a601540c780830032029c321868308be3e643a287350e625004008801321f5029e00c8083000a0d4c02a818f136a117c1ff87450e1a1cc4a464019800a020c02a863706a6433405882d5291a35343308665070e0062041c00506a601540c787491282020c7cc8709076a1d12041c0a70e7e01540028353031e250438486730e9249ac7ca853f21ce47a429790cd242604849d6913d00f601e4039813b0056008c07a83b9033606ec0418655015a279427e8e291e263e0c7c88f6501ba2774022896503c6157427d890d1382032c1ab40ad80f624fc3ab855d0ea20532053c0050159020e0b988f7010608ac60f8cbf0b222b1a040cf8f0f863c4a01dc2fd1ed900660c788aa800b00140c78d8100320484011921300e6001402a803b219a02aa01dc01902420404011921300e64eb493590e7000a01540c789411f2a14bc866803b0e1244f43968745270e03241c3852312d605342ae84f5127e3e1478b885280af148c0a64019800a063c6c0800500aa063c22f852f0e4a00ec02b855f0e8a19148668709270e0e1c00c861d0d0a1a041258081002602aa040c027004a22ac67981f70772263a00cc18f00aa0014392803b00ae157c3a290cd08be14bc9c383870031015e02a8005031e1c9422f803b00ae1db40408735031e39ec7ca8f8f029a05f479f408180aa00140c7872508be00ec29787450aca191486693870cc60e1c41180131da9015e15684e1219a1c24164403b800a087a00cc3d70486004e6a688aa800b00143858711052601540c780130e8a1cb43988561227a120c419886b111e029c6a680351361004e002871100321c2c1498055031e1cfc01d90e712b244f490986bb00e614f420d93e5127e004a01dc0050e7e1c4400c8441052601540c78483047e08dc47585d90a06105443080771a9a0e1424383b910de287200cc055031e49ac15684e109ce120c47d8bc30a79004e1c291490a4625ac49e8173144241b4507400581b6020400c801324d6439c389829300aa063c4ac852f227a484c09093ad00f601e4039802b0052008c1dc80ab000a032c07687370e721bc493d888500ae19042fa803a81db484c03981210046032c8738055031e15943ec8a330dea29f491388271f910016011807300f211942b08b7710fa03243db800481b7020400989590bd6484a040c0db00320a4c04086610fa614bc44240818032004c8738713052601540c7913d242604849d686db00f201cc011852f270e0e1c9b880c90a4602044b58fed05fe3cc206dc0190a9a004c06d92130ac224fa06dc019002649ac873829300aa063c9098121275a01ec03c893f0a5e1d5c2ae866316ee22141c393710a46053449d40138032153414986450032004c06d80ed11d6091411f871300aa063c2978247028a199c336873b0abe0ab408788bb02ea22d43a3896d10024232087c10f0bea02ac2e1802728a905160c78fbd028a096c5cb4145831e15745bb82ad070e258c49440ed889a03b201ac4d30ec1004e06d88eb046e091411f867300321c4c149821d031e14bc2a691a9270e091c33083870aca09643dc83711f023e9c27c8fbd1d8a00d47e18f691d120fcc0a281e100250dc614984e1059344dc16480aa84b30e1c0c7841d2735036e02a818f23d500663228055031e006484a86b504b2439c9359213024201ec01583bd01b5096602a81cf831e06d206dc07311c2433c9f2841b127e24dc47b83e523fe39fc21488c480ab)) (q (ReplayFast.packedGroup 6 0x255c87d8073280a223c047809d05be0252054c7110dae26141709405213200d2021c02300921c440128011008602a2047c88f136202740f3808e808712dc02140a980461c440128011000a261417082db277a001436b9137135a1d1406280a90d2a26ca062c3850a46031441f893c818b05840b940a9870a26e2012c005069a009204ec56929523d1a04ac08f03c23d9a047c3f512a204ba021d0cf15a1009601180490e1e1c4400880050dae0094398872d0e6a1cfc02182e1280a01cc84c84310069010e0118049004a1cd43968731055a1c3c3888011000a1b5c24194010ac643ec039932b0a460534877868a804b008c024870f0e22004400287450aca106c33180a90a7a523425f898505c2047403287b1070e512401a4011800a0d340118011004a1db429888410e1e14e42ae83812432487475b90ef0719009601180050dae0d34387822f0e8a1c4400880490a72121c1c28043004a03fca0580f512f224444378a4880870e142438905172a0294a19810b00ea138449e8b4703a2294c4b54025870a3adc4b58665104a0414009883e8023008c02480050dae00443b6808f055a1c441a6870f108224141178745021e086c13c8eb70f7a010c0a683691051004601180050dae0d34387822f0e8a0094002834d00461c3c36b822f0e8a01240088945283100460028023069a1c3c38880490021010e4e38fbe8023004415680050dae08bc3a2890528b615940878539015211943318095104a086c1618105013a09541fa80430ff23774a0d80c50d220ff40fd82650ff60fc40098211029a031c7198815034d03166ee85d3285e259a021c4650022010c34a868f08ea126c3db88470ff605ec1dc81e907d620d440c874b018a1d9c2e380c700264494711402581ea043a011c163000a008c4788025277a47aa012c005004623c41a6802502c61b5c8f587d705b6173c38a8fc30abe14bc0a6838111bd008e00294bf004a157c0b1804902fa02bc058802300e604d43ec80b121c624a20bec00502c61b5c8f582db277a173c3ec892882c30c3c50740f98e7214b422e4025800a52fc002834d02c6012436b802505b64ef42e785ad1f860e1446f89d51c721d940508bef145d00960b08715000a058c02482cb23d646f453180af11a202c4a4684f9004e00943dc8f8100ee01d427083b921de451451d80f882c3058c02481610369058e024816325d201cc052940b000a1b5c298834d297e1c5c84a945b0c6e0efc2f586e5126e0f920bbc8010cb9058e2988049000a52fc29b8ad1119105862d687d6828b11cc23e84b881d703ac1bb83de825b142c3b040298c4600a429e40f99e9a3b1444a89a901f23f0a07ac61d0c2e24e2075c3df06d6289a067c96f0a1d01261a88004806b26e44d940298d765012002c005009200a42d086130b3e1b043108619019e0d1c1a080eb0fee0294a19807700ea17ec34d93b3006903ae1498028819f00d4388802900920a4c064c74d00ab011c1d49419286622ba01ac18f1b2200a602480050eda00a401a8055031e0c74064868308be3e0c08880cf0e621cd4386870906864d041a2852328020b1c229819f24b1033e01a821e8193481c39a90ea80ab00d40148049000a015410f87450c6e43349a084c7291901560028029006a4c8c0249207041a43ac322876d0e8a0e24263810f0bb249ec1508bdf17420bd497d4035809200141a78683006a00140c7834f005201243b680550e161c3c38887310e5a1cd4a0090fb00e635344d885010221015601a818f005201243b6831d039e1c547c680550e7603d201ac005069e00a402480c90d0600d2064c34f0e1e1c443a284ff0082032401c81910be103260578ad1043212dc087403581921c4c90b8049000a0d3c0648a63031e033c7de8715265a234405880af1f0201dc03a8d4d004a008c10c808d1f1a00d486284190ba217f445d817502ee27bc36e858c819f1c4c90b87130e2a26ea064c18f005206d2056c9750f19020e3408689280101560c78963022100e647d8564805314c402489fd031e00143b680290072020c38f871d0d6e4ecc39894a5295604b405287af00e6015449980ac8107063c4a74039831e1db419b8b95069e506405294330c8601dc03a80731a9a00e402a808308b614ac49b80ac80731d140384029805200e44b4873f0c6e1c7c35b84ef031e05740248005019e52ac8a894330f5e0f3c49980c8819f00a401c89690c6e0124002833f0bb2033c2638454805300e44b486370e3e1adc3588049000a50644a692e1234a094407584c7005103260b9822b0fe223dc50f8c8f0dba10ea01cc6370092001419d8b95069e506401c86610e7e247201cc049000a0d3c05280731a9a01d419d941928662e543b6833710de18dc0c780cf09c2110c0b085bd0266074c0648039127a1b3c2a189eb06c22c1a01cc18f0fe21c0c47b8a1f06d200e47ba412da866253410692f6819f14e422c40298c761ff404b8029082e027202ac55f2529012602a80490d8200143108347019e1c443a640cf913a012602a8049031e0c7408889ad1f061c44595403b80760bec17c403b80763c52024c055000a0514873818f019e148c0248343049e1adc35e812c8093051402481630e8a1cb4385913c82c701540a290e7031e237c067c18f00924ecc7cc8005066a063c0a290e700aa) (ReplayFast.packedGroup 6 0xf7a04cc00b0e5e0cf204ac63b1092131c3ed409194da29342848a54811f1eb42668e7e81170c3c0ba4087940e29b41868a18810728dc2468a3e810328a41b78a1680af0e1429140558016091ca4640498dda27fa023c1070291010e2c3875a807315344ad403582821472017c0d901c1002e017818f001500be00580490b121aba005c0470752167c2d085a50016019c02780510086165c6c789b715e22e72005c049008e0ea401a889b1262011c0408d8f005e01241d48035115e101c211805500ae187c30985a10b46351c29584cf0276056c0a780391afe002c3cb81eb03262a2c6c340818092011c1d48081006b015c02a8083005e015c92b8c751b1d00be02383a90092021c44d80570b42167c0178035126a0a4ca19874c810f015c0178055010716842cf80350a861514041402f9b1e012402383a9005e020604088ae805f00bc040c0e51b2100be0248057126a0f9402a842f186a00ba02bc0490d5e161402486af0b0201242d0859f0d66268c2fa829300ae363c0248047075222bc01c80870992020202bc049008e0ea445785a10b3e17d47008e0d00ae021c21585ad1a5d021e2d0859f10da31ec1148c808107167c2d08ba6810310a46ff40578b42167c2fa8049008e381c7068d57099a00e202acd8d009301240c78d810092000a01cc59f0b4215ac01c40498afa19ea01cc59f0b421bda017c293016100a603480630961008e00280030046003436b93bd026e0bbc35e855f0459008e0068003000a1b5c01193bd026e11a2011c003001a008c00286d7277a04dc17582ef058604cc0398029016208ec02440298006001436b800d026e4ef417782c3026601e43cf82c1095a0bac011803908be1db40268453074e02640178f9903620e840458c0f00510126001800d0046001436b8137277a0bbc161813300e60f5c332838b115500e608285aa8047008c9de8748804714c49de8874801b003400286d70006008a01ac1730456021a014c68101061112012c01d00ca0472006c025000600143c7800d0eda009400183850a4620fc7c740258a62000c4aa8004801b001436b8003001a008e31b9362801b000c01280050f1e0032008c173045611b2006c0050022000c01289410dae3e6434686850a5e1894132854d0046121c29f869513ca1a443a482690a460404496800d05660b7416c81131f0600ec5048a11142e282c506883f0986182a006c5230006001436b85cf1f2a0fcc02b84d909ea20fc7ce8f151f4a3c5c73e8f6d001a0f52011c0031f32250434683830a5e099a008c003004a25040028011057e0d0c07c8011004a000c3c780048023000c01289410e92001436b852d0022008c16c86c50e5a3e62011c011000622ac00180228023000c0128749070a004408e8153115500461c28005004a000c7bb8749023200a417185db002100a600188aa804b14c400280030dae276c5fc40238e6a3e62008c08104462752001c18f00061ae430c8005004600440538293069a00d447889bf0e9a1c44531873d277a1b0401281fb0d4d00962cf85a10bea18643108a5902ea009466a8898804b011c1d487a51c1601f403c84ec8023008c00186c1000a004411c93bd03f64a2c12e401180060a4c01186190c260044014871114c61a72008c0030046001414986190d82167c30985a5004a1c44008869903f24ef412e40358046000c01a93bd23ed00d600180230a620094014c9bf0e9900969de897e8047000c012829300461f14002802305c20b7c00180250526167c2d085f500521c4429891f711e2298c2e48a59008e0ea42cf8cd714bd00a6002802305c2000c14980288047000c89380030046168438080050472009414982a90b3e17d402383a90c32187c31086130d5e4ecc14488f108c243c401c40238006449c0028003004a0d34149859f0b4217d430c86210d5e4ecc01a88f100aa0a142e48d8f104e008a01ac003008e0ea400280250b3e16842fa829312fe0b9c41740118c32184c0088698804b009439f8034808701a403390a8804b000c02383a90c3e184c002802500860b846c886950e221164468897e8087000c0128239008e0ea430f86130e0200d434a86910e22116446880398c26187c02383a908b2167c6bf8d5d198a10242f18d7a806b36440014029819225fa012c00500060d3430c8025174206b430c8621070a26f41408028804b00140018d910e220d3414981ad0c3218841c280250a22159423e8034804b18643108025006b0a14014c2311b05009602383a90c3e184c8de847d08c224ba011c3df0b4216940ea80eb10e100460ff869c8007063c02480050046004400191bd004a1cb401a4025804a012400191bd0022008c0028711069a1c3c4c282e105b60b9c0028745070a1b5c01484b90072110499781450c46186c210920f06da03b43aa943d00ee210c34d4029a37a00a2012c0050046009439680110092000c8de80358e6a1cfc05440298902121401a40258092000c8de80110046001436b87450e221c3c4c2804b0aca043c20d809100521ec49414003800a0d3401280110046012400287110e1e010c398872d011e1b0c16082c305b6120c227948d280243ec03b806300e6000c28a89ed0589023e011804900861cfc39a8011000a009439687310e1e1c4436b913709ea1bcc27b852311ee02a422785632802)))) (q (q (q (ReplayFast.packedGroup 6 0x247c0403788fa04ba004c18f00123c9c03d854b204a05a47a98f8100123c9c017c105179d00267c0857d0ace161c00490250b06408c0178ed9006e01e480d901f1ea6154406f80d100c2110c08140df884610b44088e4480f3407c1f981411ea603ec09284c90b6e2e641ce8817203a0ba40304037a03e3d4c01b806182d6391201bc4dd203a3d4c09280e905d23a4c06f8817006e108c214941b203500de26e901d09be13641f9814102a201143e08465229a406c264807909e6409c0f28fd5006e07ac80082e3187900de022814103ca00dc1f9889f00c246bc40e87e30df2125c1b983b280fb009c1d183e280f301f40eb83d907361e4a017c0091ea605a4812400980f215f4812800901ea3b62004c5530afa409403c8e9301c2002480d8587203e159ca0590230eee3914216802f203a15448a6407981c623ac722828700f23b62070d14f1db215f481284cb0b06408a004c3a9229e0024546858b11a500268a78ed9001223ac722807982da15f481240098b0e407c8a78ed9027a04ec07083ed006e01142b380df0926208440e881b03ae1dcc3f7846307660eb416581a500123f5498c80788277119424e857d204a03d60b680799c8a01e487e40e1884610ac5278e4481871b5c07040ad88ea453203dd3bd1db101e603c8587203d01e603d80790ace052c79381592046054476c8157027603a474980df07e602b480e867709ba030c40b857d149e409421180f4815b408c76c80ad09962a34812845325b902b61f980df0066400479384f902723f540be876f0eea1de4056877b236e2114211851f25c20c4440b93a482fb118c1659011220609140d940ad87e640043ba87ff236e125c05681eb0ce607cc813413981ee4bd4166875e81eb132c0174011802223da064c637020102fe02687d881731a54157401182e608ac0084099819204e202aca45002307ec60f81f7164a0044563828f031e026402a834d170101565e98055198e004456381f7164a0a3c10183650612097c1c78cc102e602e43f440999eee008c154401183f6307c1a7820d00aa331c0c780110dae44eca1d8c5104ea14cc04c401183f6307c008834f21a90156522821700aa07ec60f86390a9a1a945c08faf02e501560fd8c1f017e106c10b866301ea316456380a103ee2c941be81fb183e063c147817d0c6e015405383351c55085e66181f718522c9205fcc5903ee2c9432d8c8f017e103c10a8cc3091a11ac4098728842b063c01141f783ee00120eac1d5230d084600194a483ef05cc0fd8c1f057e1b5c109834d23760d1c5fc8bd312860044663815d0a7e291417981a3092a32cc5a3936b03ee330462c88a10c5e1e2465f90a10b622b1a0fdcbd3148a0044a3041f7a322323c2ae92c319650706315903c813b0a6404e8abf0abe0a644eb8a9103822a847f18abc83830a644eb8a9106c20a54539809d157e19bc145837f22ae07041bf89d71522034409586731de615542b082c7156e129c55881390b7507064eb8a9101a204ac1b091891e2a158424e409d85320274550864d15221ba415c87a313ad027614c86731522027445487ed03ee0d3414c8a910ce6027445487ed03ee228c42b8721157a07041fc82f121da07e62a5874483ef2a041a589d682170afc08541d1862620da068c1df18de03440e88c6d0dba1d0c6358a311ea20da455a8e8b11521fb40fb90bf04ea2d9a0e8c0d10a9607ec5b38c51156a034436b81df18de07e462786590e36268c1a68c6b03a2074c60441ff840a0f720fdcc57178231b418681f9189e077c6378a3124ce228c3e3832a83f3154c06841f78a9603420efc55501a102e61b080b883ab410445441d3840a4b4ca3140d181a231b20e8c363178103460688c6f132228c41b4881f11521fb485f8b670c9231946378a310dba14fc479856e81a3074c0ea8a31031e03440e88b1f17820c3c1b094611f4e0dfc60440d183a21c4458f80d106fe30247f18bc083ab319415688f3031e3efa0e9c9cd18c907460e984d103a1074e635829518da28c41b28bc1061e26340e9921118d22d9c05c87e883a7074c1ac8c0883a7263463486670de20c3c1af8295072e1fac3f4829110ae2ad40e085b118cd074663681d10f9e30220e8cc6d17820c3c39f86a12181034663680d11f1e2f04187938b205103461b08bc081272c2c04980d0821f18dc9a991650a9e3e6c36a810f07a1073e5ae906d169906ee1b189d2836f0c4c37f41b18346077a0d7cb2316e631fc9dd8abe810302041ba882b145106b63718b9a8127024c05341a798c241b45df419f933e2a820cdc32308d106668368a9a83272cfc2598b7083234ad43e6929282ff0d6c152417d9c520b547bb417ba416053e13e814e8017002c480400f8016003a006c00b0019008e005802282c7002c12340f3801603ca0b0c00b089d056e005853a82ab002c88b4153801608520a7c00b09c905260058198828b002c22a41378016055209ac00b04ed04ce00590c4825f002c1264119801623d2029c00b00a5044e00583d6821f002c2b1410b80164cba083c00b112d0406005919c81ff002ca6240f9801644e207ac00b231903b6005915e81d7002c22e40e580165002070c00b280903260059328818f002c40340c5801644a2054c00b25ed025e0058096814f002c312409d9576461c548408b8116) (ReplayFast.packedGroup 6 0x144032ca2f00ca301c02b8bbf0206315a032cc5f237618dc35280c90a6a038202bc065180e013402b406580ca317c3188c6118be01940338c63009e31743298213057e2efc18791531146215c91a8c5b0c6a04041a691710c91019e15f85590421019602b805196ca317c0278c5d145e0da45df863718c21b3481791830bd2228c62d86d51125013e62f804f00ca014463140658abe01446318b6500c731845df830d0e7e0c742aa8055055a23cc823405196ca31847d78a2e809f317c630863700a2315c370804f18c6013460386310d4a015429f88f30ade28ba027c04f00a3014402bc55f18c5014637a86d7009a042c603404f8dae1bc42aa805511e60ab45178c57177e026409583611e6e3cb2026c721034d012e36b8351074a07e4947404195265334566403d82be05fa014c31306b64c0c2bc4025869a0bc42bd90ec801b003404a4021801a072200fc00d0979007600691c0803700342944017801a145a00ac00d00fd004e20a80a6801b007c009801d0022019403188c3031a003446d88cd0006142c7ca400d801a0194031801d031a005c00d80410e2214c42a6802501561d22006c06500c600740c680170036003402085310a9a009405591ea801b007400980110a92231c2b088bf0026007c461800d1196005c0288014803b18040148531003a14e400d816500ca018c0c58013002e154c45f800d1196019400e8599004200e445e848d10fe3e4c1a6811e8053004c032806300ce01a40148555119d00a600980290aa622fa014c013003e230c00688cb00a2013c4669347114a228c4318857185e231c460802910ba2aa42f286bb0bc100a600988c1004a007c461800d1196005c031801b015622f42a3848d011e15f442d401f8aa2157c00f800d0e89007e00186571f31005e03280630316007400d802902ca007c00b857f0aa616140874029802e003403180690aa612ac20a86430b0a07da00fc54b002f004c006802900c601a425784110c86005c09988b111960194033801f1852233a00bc00d00ca018c03480290c8612bc208818d003a006c0b28017219a433c23d815b0079007e006806300d2155400f4017803606a404b4013801a018c034801300f6005c00fc561095d005e02b807b010a01940318013031a0034025804d00ce007c15580bf01fe005a05fc0630036007c87d807b00ae0194009818d003a1ce405f8537066e03ac08f8724817f01ec39a80be803f01ec032806300260634025804d023a051439a87d900f61ce439d805700c6006c00f80670a6e0cdc07680eb0156046a0a2c057041a01ec03280630026063400e801b0096013429188490a7214c408f819b07c64cb40a287310951047602b807b010a018c00688e280f7015c032806300260634006804b009a019c034811d0a62010403d84af08f603b4158816703ca1e9c00b83371eed0796027804b0ba9059e009806300d2003408e8531008212bc2ae815d1396268424a8952823b004c0328063031a0034025804d0e8a1f6202bc06500c6004c0c6801d0036012c02681650fb2007400d816500ca018c009818d009601342918013001a4eca009c01d0036012c02681e50aaa015c009857b03ca0194031801d0036059c00985850af60794032801d0a720474010c06500c600840338069265a2034416897c80270794031801b004201a40f980bf0a7214c42a99095021e15fc01283bd07c6004a087d095001a018c01080690b320ef42558643021d07ce2aa81e5003a006c025804d00af059402b40bf83ca02fa08ec11d0337007400d848302ca004e025804d090621d419b801282cf0b4c29090fb023e120a087c26f0949023e028804d138a422201ec52d004a120a006c01d007a006c0b2806300ca062c31b808f001a1d0c0fb8025144a120a04bc0250da5023e2a586570a960036026800c807b00f41a6806500ce00940cd403d80ca018c0338069011e00f4996880d0a9a0d3c8c7403d807a1d0c002403d812e023c032801d023e018c0c5804b009a3cbc0f9803d0a62004a01ec04b009e09fc032801d023e22cc45688c111620454147803c812f023c032801d023e018c0c5801b130243ec369408f800a131c31b8063003a006c01080690e86043c05583b9012e019c0328325003a047c031818b009601340b38483022227cc04785770b2507de2a588e081ff1e9c477828f121502161bf8084817f012c05f4079827e01e2042c08503fa03fa0f9c06300ce16d4153804f0096199414441e580ca018c0c541b38dba4d9474541a5861e0c2405bc18916be28140af80b702e615542a98bb116f60dd42a88b93169e267205bc5670009027e2468ddb09c6027c0f483c9016d06260c481571761060e3ee88a5186105f6002817d063e152c3a181750b1216142a885531f762dec2468b71228600e48a688eb066105f65c4854302e615545d8874302ea19342a38b710aa22e4c37387231146183c4ac831f0b1216042c28553228600e45bd914d11d64804265914b14f63ee20abc5550009054e326862d053208149f985cd10e6266a0a5c4531021051e1b4835b182904ee32f8743021d04be83683de824b0da45de41059f3e1cd47de40938126054c065410382be060a07ac2a9001103861a6878e81bf0fcc2d9407b80c601a4258804080f3077417e869280c30fcc0a387588013)) (q (ReplayFast.packedGroup 6 0x3faa037cf9900aa03a472a8015006e3d5c06980ef0012038c74c80310182418c1f980c308ca119c82e914d20b610ac03b83d907361da43f7806f028a141c00840c3805e3ca40bc80fb27f61da43bf889f25d607a40ed905d20ce44347f540c19f32015403b8015021901561438f98806f453c7cc40159f32453c7ab8f99002a04cc0a28e54802b005482e84fb1f3205440619212802b00bc7948f5701f6005482d811f20c60fbc26c83c3086e00dc2648bef20ca052c03680c10f021fd40848055241228da02acf990916042c82f4037802a416c1ce802f1e5203ec08f906307de050426c8f99029601b45cc81010efa1e043c287f30fea211403783b10212146c21185e908ca122c833905f01e22a1200acf99002a160c7cc8015080605442954015805e3ca4831814109b23e6402281431caa00c400a80370ace161c82f80dd106200ac2fc8009028a07847ab88551fbd00de00a81431caa3e6402a86df20c6417c1f98156802b050c72a8031005e3ca4831814109b23e640a88045229e3d5c07d81490ace14340ab80f10802005408d81d70e961dec0368179006d055e2b3802f1e523e648a78f5701f600c4831814109b20544022905f01ba052c0368781236e075c191802a82973e640178f2902f24f040718e9882933e648a78f570286395400881458afa05ac83241439f32052c8a788fb102104ce7cc80e90aa24f02056c0ad20b5047e2758052823b239c7ab402f823a00bc7cc411d9f324ef477a8f5714ce239c0748478805740c40f18fdf206207740f381eb1fd6404401590668237037406a905f006f00dc74c410f87d20fbc82e839f20b500ae971802b029104362c1930482034bac98a81008217163c50a410189ba0f4a07fc39f08ee112494085d7033a11bc05340ed8d9a0d74189830081d7425461f40bf8246333a059c57b1de10266a2491a2812f108c02840958bde0a6431483cb03460bb418383910fd621a442c867e80cb0d3415f85fe809f1b2c36686c9170500fe050803e809b013c36b8b19009a2c4c37089e90aaa404c2a589a3163629c47a88b16809f013c2aa8b1a809f2c6457c804d1626154c5878605114627a43e8929316090136027804d16222c642a88b150c0a228c42b8deb1609013e2af8b1a809b157458740498ce6012c3398049063a2f9c0268423009e019402885bf187a0bda032c67300920c745f385890099013e2118f8d02460142026c7451655012633980490e8a013a024c04d2026108c0288049131201941b4806317760adc21985510dda38fa032ca171dc22822024c0b700ba1544024405d93ee53344fa4049816e0da474588a31152215c3f68ee307260c3c0248af710ba375c2f68b4a809b19cc03286d7069e0834399842300ba02dc02681151dea43443a2405d8ce6019435b94ab0dae0d5436a834f041a108c322928900a23a2c45188570f8e02540318b49034a513402e8551171d02560888a1106562802047d143273e0ef480a8598810b12d42ce86eb0db101fe32785ae80f702cc4d24069981a3b845b54067970e0a5c611405d8dba4a8c651860680a30134028805c80cb0d3c94b8db90e8901764f9815717ba16fc52694670fd21f1c42b8cdb21e60b3c9a7911d03462f346674051809a003436b898b297e1b5c028874119d5015e0af947506b63a72028c00326d50136339800d0e4201343a294bf0009013e6288004809b1934006804f1cda013405b805104de2b3414c8066809b00342a7804f212a39b402682990dba3d4403d83c5148d0136006804f0a9e4254326805704de017402640578dba0034027854f212a39b42b3805116aa24944908b8300ca0d7403f9331053e33c466e8e8b15fa0a7414d831907e6228441090b90109013e006854f009e014402b86dd00d2019413a8b5506ba3a2c45090b900fe2bf43688b75010b19344fd933f02be15446eb8c3916fe261c5c2407f8dba193414a933f13f501a62a7864302a60c845da406580822a8a02bc64302fa309413a815315990146006854f0c864ea40288c2502a62b3402b8b29021a154465d40579bae334c8c188a121724c945254051a752015a027c54f0c9a190c352805100ca01a436e807b25f2013a03dcb8313f60da4998406980ca1934033ca4b06d24cfc1ca8cbb0fca155c855857519250196028854f0c861a94145829900ba05f456685dd22de068c5ed918702864b2202ec54f0c861a9436e8299051601744ec8a4713f645bc18985c080bb0a6414a83691d1622a43f690bf15062bf45c1820b069e4a22028c54f0c861a9402e805105322a0c56689d900c70da402bce8b215a42fa028c54f0c861a94326805d009a01440c493c717b5014632686dd0642013e99f8a0c809b2b3436e933f13b100365df8a2f001a0134631918711521fb45b68c60809b01343a08a2f009e157c02a88f3009a318400688db0ce62efc1878361276640ca027c55f00aa23cc62b88db177e43bc517936f21f2428a026c55f11b6155402a88f3247900360278c5d177e014458e800d009a313402b855f03bd015e1af81c3044e0f344328867236a1d4c1318a2e809b1584006c051163a318c1b3804f18ba460c45187d1001a2d942288bbe801b014458e8c6306ce013c62e918311521fb40268c0718be43640068ab280a301945b2805718be01440318c6280a3) (ReplayFast.packedGroup 6 0x1c7401d823708462534007861b11c100f62cc8004807700dc322871d069e108c0169095007a516c1df800500760154464403d80aa108c84a803d09050156211802d187a1e64909812100e6260a029c0430aa633a2022c683036900be84a8637005d010e016926b0b3100de21180370142010c02289af0369011601686831c7100de01b8547084600b4022941900a6063c3e589d90aaa2b3c1b480150be6264a029c045005a1e64211804528321e6c01b4045806e108c016909500861f5c72080b10d0602bc4478077004e10a41dd8a5a8087108c84a8839007900fe2c38004806f3f1c01b84230136425401ec18f270a0f0401dc5870dc900de21189031f8d00c603b807501e203bc18b402f9c820b540588a750d3e01dc03a8256805b1b5c38b86370e360d34016802f04ea2aac7748c110142425461d8441077e308c1d585471f5a20e472d402d805e00b436b87170c6e09d401880370aaa2bca01bc031005e00b436b87170c6e3ba42aa8c8919b229ac2a3803c806300bc01686d70e2e18dc774827500622aec2a880d1078e28d2018c02d0aa200bc36b87170c6e1c6c1a68ee904ea425401883f908820efc6f38aca806300bc36b87170c6e425401b8a5f0b360814016835d005e1b5c38b86370c4e00dc43c8030806f0d740af83c7054a151c65c40318aa628f2017c02f0dae1c5c31b8ee904ea1c6c018871b069a110401b802f1dd209d484a83f9077e379c5498aa313b2057c3284037805a1c6c1a68275006e15542a889e3155e2b640818a9e806f00bc36b87170c6e1c6c774827500630a64018803f0012506484c91a325d21e6a017cee9005a00bc01ac55101a100ce1028056805f00cc0178ee904ea027436b87170c6e185c308871b069a0e1401a864d0dce00c499f815d143619445054035982a2afc51c8bcb028e057c8ee812b0dde1f7c1828795037a1ab40c040339dd209d404e86d70e2e18dc07a40318012426446891a30fad00be2aa802d80061c6a015c15f0659002e3a08994800323ac015864b1e9200ac017894119f6000401780031281000601789ad128200ac00586150aa6000401681190a7900b63878598800300bc01682711366079c487802b277a3c7c09f80fb01ce482c065825504f6009c7b982fd0afe3efc0008fb3032a13c426c85c502621ea40e54001806a265c00094788017002c017802d005605ec01887350e72014c2cc4031805a00c40a780da806300bc4d6800b005a00ac9de8fbb00663efc1f98f1f01f609c448786fd071209ec13e8f730126029c03b803100f200dc26c847e806300c471a403781f6254403c4033805e00ca005c02f128200b42ad800b11fe04d2019c5810fad00b601593bd006e00cc015802f00763efc021802d1c69010e0f892ba807700cc01b802b00760b840f8909a807700cc01b802f123207bc13690e50482041a016c02b006600dc016802f135a00ec78f80fb10f63e8c4b0877b027e011406f8fbb01ce010c0f7826d0171010e01789188077078c0f38f67025226ca01bc02b0c962502019c02b0c9600ac019894105c226b41738f6703c63dcc165802d277a21ec78f803b01f612640668783062a1eac3d081d90356065c2e285a7279a3f12019c02b005e439c18e887b022226b2017c64b005500b6015864b0fad00ae241818f0b12071a010cd4d031500567cc801501a6008474c80d901aa035c82f8e552022161c015802d1096010a016c161026e08cc054402b8d0e044c21f80f2804323ac00a8e5501ba1e7482f4015802a159c10f4015805a418c0178f290042137482e803300563e6400a8ef505d203f408e4033805a418c0178f2909ba417426c83f307de0162015c02109b200b40178f991d32418c79484dd20ba015400a8ef5027a00cc022802b206204e47ef803702f23d5c1d78a69149e083c09384230c8e08d4004888d223e079c8a691af20b6135c3c9839b26cd00de00a8ef5005e3ca409e802100aa3a6426c802d1f3200ac81881391fbe418c26e905d00660114008854b0b0e299c53480e9149e083c0938647046a0024446911f03ce222c8a691af1fd601f40d080c509ad00ae00a8809075e29a2010c02d20c600bc79480151dea03dc09e8021005600dc0eb805f0a3220f43b8811705964ddc7cc405f80563e640169063002a3bd426590650afa1f24298811c806f00840169063005e3ca400a8ef5027a00cc0228036805700840169063005e3ca400a8ef5027a00cc022802b006f1d7416b84cb006e2fba015d031005a418c0178f29002a3bd409e802b20b6514428c883b107a1dec3b887b306164b5a010c02d20c600bc79480151dea03dc09e805f07e60fbc1fb83e9021e417c82d906720ba3e64010903100da04c43c1877d0faa1dc403791f908c6144c18d406fa56e112c2238a6880db00bc79482fd01fe3faa02cc0ad20bd015601690630a1205cc0169063002a3bd426580378a964192016c0b5043d00567cc80150dbe417a00ac0151f3200bc79480371eae015406980ef01c603a40048e991caa05e401880c120c605041f980c308ca119c82e914d20b600b43be87810ec61dac02c80a3051a4f62016c015006e3d5c02a80d31f3203bc00480e31d3203a472a80310182418c1f980c308ca01dc233905d07b200b40178f2902f201d407d806d00de4f641f38255039a))) (q (q (ReplayFast.packedGroup 6 0x9401087430af6006c015803914f231c445183670ce213bc1fc86c9036e1f441b386dd0e0a2a6c1f081ad09b6154456a403989de0fe436e8a9b00722a2402085e500be3a92020c061056a0d8c187909d15d61b2436e87050fa2215c1f0830308ae49d426d8ce280732aac54d836309de0fe4187909d15d619ac290807302ba277c24a8ad480571d0c01280210aaa0662010c57b003613bc012802100560d7474583f911d21b74041842705661c64020402b80421554836857b003613bc13a864506ba012c82985ef251203b41058af6804315ec00d84ef0aaa00ac13a8645074a00e40248020807309d418e83a50d8e1adc322864d09de0b4c10694ab06aa4a24745804b114601c43e38505061e09d43cc864509de01243df81a312ba0b3c76f8b8280431b1c0108b5900c6288a010c6dd20a618a42f7804d04164a241b48021128e0c4c02c402b8af6006c277802507f200ac03b8078805715ec00d84ef004a0fe42f788e90dba1b5c6dc80771d164cc445288a3013a472c0328e611545006e012857b0e1e00ac80986a50036248c547401b80561d0c2aa9013004a41b454d835d0aaa41b4015857b0e1e1a9480980250dba193474588a1114e22a485c87950fda237446c803904aa27541c28be302be4cfc35182bb07260cb4145829d05360804301801b153201ec0c2403986ba3a2c45487ed20da51dc537401b9d16229443488630bda172c00d81b2805701d401c802b00ba01b40318a0880db0c4c8c3836323e1017659e805d061e0752015c0750072193438780250dba1554836835d1d16229445088a9102621a485c87ed052e017453f8913122e10f457b802b0aa2082c30182090f4601245a280f907261aa415e8b410632027a01cc743007201b47d78a2680430d7401040758e1e1c2c01287430af625f403e807500ee020e03c83f880fb2a247d789de80f34cc40e8829e80ef0da40dd407580ea01dc53f806313a501de1879187114622a444987ed28ce274203aca8907be277c04588930fd2519a012c743004a0f7c045800680e71bd45e382f280c3228c620405f99962222012c3210af6017c1aa836900e6009402583c500c10096039805f06ce0da4012821313cd01ce02f855500e9018627489f4804b0184448805f06ce0da41aa821d0dba1d0c2aa8075004a04444f389f50d9a3a9416885e5142645640f6807280eb0da441f406180be0d9c1b4862d053219342aa87b510d219e49f085e50bde012c8ac81a3044a018441f40738cd607d49934061a2b21b5431e821d004a07b40508a1313ce282c335823d0bbe0edc31f80c680bf0a6484f8e8a807301b45ae402186d227da00dcddb038a1eac0304009869e002402d938501de508c04c818f00360a1c06494390a9600ec01b4009869e00241a6800480130b542a58018800300240008a370a8e292a000c001146e002632180090af61554536804913c2054c51486a500be02da000c55514da306421180090af61554536864d114a228443490b90072404c3228021016e28a4040888306524aa44f882010c1a057407c8001147e020c0e084e3080a209c1458385134900e643487b50c56108c004857b0aaa29b432689e10eca00e414c8a61044a06c47294021a0260d3c10680b70e66292c08a8020807321a43da803908461554536864d13c21d9414c916b044a512c2d48220807315545368073100900260048039016d01ce8558c188073152c016400980e619cc00a854b069e003c4f08a37053200e4a11800880e715542a58a6d010228a484a8a6126ba27840078049146d01c61b1830f0dfd01be2aa8ce080db15540974069a6b2471434c406798262f24596819e80ab0454197815f146d012e02a804b17e6159c10a405597d228440258bf300ce15545fb404b80962fdc02a855517d10156508856700962fdc3398054809701a450887210ce6012a034cb491422018c5fa4055831e2fa45f98bf500d22f8446d850b00aa2f142b08491094e3ee2034c55f031e2fd45fb8faf1692008c025cbf517ee1b745f9804b1ea20fe202ac00300aa4daa033cbf50a961d0c0168faf1691017e9e38a1680b34ce491f40218166005200ec02123464e140c7805b0316007496d921300be152c078938508264254007891b001a19d402c8b6f062629da02fd2db031603c49c2805b031e468c493869f14ba16f491185fa80b305d446b80b680af152c01140558dae001201dc03b00a9006601680190fad00ee01d894a80ab424c781816d02d2398c1078f5e804f486c35a80390c86425486784a5088200f401383bc808b1d0c0168193001900fe0348c7c8077132c72640278c8601dc25090fb004e00ec072403da8b61054a2c403980721f5c01c802d04de011201dc02d212a09cc01e40398c861c74137802d066e00e45ca80a51a9a01c201cc02d003100de007802d001a270c01b88c9005a003c00680050aaa190c38b86b5219e1c7401c943309460d3c04b817500ce336201cc00f001a190c38b86b5219e022401b802d000a154438e9095007a450c293939f21f60d3ca2d4037805a003c00680050c861c5c35a90cf0e3a425401f803901d22e5490a820f22de1104047400f884600dc322803b001e293c07480ab011a2382007c02d000a00b401b86450e2e003c01e803b0d6a108c2a8852725c202f2007c0370c8a) (ReplayFast.packedGroup 5 0x29ac5158a07010e024452a8a410276199438382b7022a16e40428b34802f0004016801716c22ebc5be81871211005e000811502de1e2c3c3886321be15e40758c4b183a30b4624900702761352009cb731472051c60a94bd1915002e2a58001000e00dc007802d001a2dcc51c8abf18fe002c0a38c1527b60152005c0070a960004007800d18fe00dc2a8854b0002003c006855301a2152c000800f18aa12d42a58001001e28e401680070026002c6428c8b0a120b92009cabf164606bc3c88260801b152c0008643082a009c4708587270a083c209400b842619ac0058a39179606445b9400b8c86004a003d223000315543a180010016247c00580070002048c2bd8555001a2b3c5268c2704ea00a45c5400d8002002c00385551256000400581230aaa0084613400b800e000409187430aaa002c1a7834d19b22e2c0288acf06260f1414c80bf07321fac43487b50c5a0284a2582250c1206c2005c001000e048c2bd855509de006c04b800b202613a415f8355199e003404a8ace8017155400081230036025c2bd84ef000e333c5c5804f0bde0f1400b8acf0c8a08342a987bf134e002c0d1807e80371d0c000806e800f1554000812319b500063a1800702ea00043a1800702ea007c00d8f510dd200ca00fc01f0056006c0038aad069a02dc4838a9c803f006c3a1800702ea193401280410e86001c00d8039097605d401580250e1e080430680f91586007c20a8551014e2b5c335859515d9007e003874302ea00ac00f8025003600e425d870f040203e4306835d0e16193455e82830306202c4348405086a151ca0440398e86001c0ba8025003600e2020c7e1153900e61ae9199037e2a72012c35d0c9a074a00fc35d0e86001c0ba864d004a07fc012801b0e86001c0ba88e906ba00ac387864d0af62a7437487e1037e194415182010bee21cc0ae85e701f219f43358283082a007a012c01b000e1d0c0ba8299097600ac387864d153a15443f08ad70402183407c8ac30b2a2bb433580a7082a0092015c7430036001c0ba802b084636e402886d7016e26240008033953a3d442a889988057006c3a1800702ea15ec01280010aa226647a88a9d155a2b5c00b815d09290096326832700ce109454e86e905721e8c0004021853200ca00dc0070e8615ec13a80b702ea15444cc801b069e0004040915d114222a485c87ed264a0e4c0d28bba80371d0c2bd800704ea02dc0ba8555009252144838bc90a8e2f6a003c7430042006c189800707bd006e3a1857b003609d40108b8714062d345b485511721006e01087430af6006c012855500562aac01c804115120e2427440418dba)) (q (ReplayFast.packedGroup 4 0x492005c0010e8a00b4002400980020852003c005000315542a580091c0618dc0058013001a000401680070aa200bc00780150b32010c443840b0a4e120c153853901920d4a00ac00700261544007854b13461ac400085531c0618dc018802d06a64e1402d83170b6a026433280c90d2e055423f85fb04d61502007c0010a96004c0068587005e0062004c00b001a004c00480010a9600b400a800f00a6484a007c0010a96003c00b8a351f5e05d200bc54b0002003c016809d0e9e232200ac007001a004c000854b005a4e1461e83c1005a00dc00e815900750026000854b005a02dc009800d000e1b74000854b005a003c4fc8a811ea2081c00a8b6f15f60d4c31b802f0cca0024034869d0b0e1eea009c00d0002152c01680070c8a1c741a78553006e004c05b800f0dba00fc4fc8b5316c6057c022847116de02ec62186fb114213340b840138002152c00680370002152c322871d069e154c009800f1826314c355803480273b840078faf14350036000854b006e0034321854b000210544708b9f0aa200b4003826f088200f411f8013009205d41bd80171f5e073a00bca2714a210cc5014013a2ee128c5ad400b8002152c0168007001e00dc334800b0c8a1c5c38e86b5069e154c22080130aa210540248aa928b2057404d8163002e) (q (ReplayFast.packedGroup 3 0x240038001000600343a2818f172d000e000818f001e002436b8007000200442af800b00020ab47d080cf116a123c001810526d6129a007c55f0012002c0008735297e129c0c78011055a27247de812d1f85003600086490a620382003c00f000e1b5c9b58355001600040c78011001a14c4274871f0c6e129c00a8f92801b00040c780070dae4dac1aa800b24c2008c253800d0abe005c156804700d622dc00940178002002c00386d726d6063c01184a70abe0ab41ad8177002500564b88800802700040a68fb88017002c007c0010005002e000800b031e15840008057129d002e0048561001500360dc883f06b6) (ReplayFast.packedGroup 0 0x1000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30155 : (runProg 6 (evenMask 217) (s30155,get4 s30155 0) p30155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [1] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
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
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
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
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h30 h32 h64 h78 h79 h91 h96 h106 h109 h111 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u126 (R u121 (R u117 Z3136 117) 121) 126)
  have good : Claims4 f s30155 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7642 u64 64),(R u1 Z6 1)⟩,⟨Z1023,(R Z4946 u79 79),Z1023,Z1023⟩,⟨(R u68 Z1857 68),(R Z5505 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2724 53),Z6658,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3837,Z7819,(R u1 Z176 1)⟩,⟨Z1177,Z5076,Z1177,Z1177⟩,⟨(R u111 Z2018 111),Z5698,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2890,(R Z6940 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z421 65),Z4228,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1363,(R Z5205 u124 124),Z1363,Z1363⟩,⟨Z2235,Z5849,Z2235,Z2235⟩,⟨Z3076,(R Z7162 u64 64),Z3076,Z3076⟩⟩,⟨⟨(R Z726 u16 16),(R Z4542 u124 124),(R Z726 u16 16),(R Z726 u16 16)⟩,⟨(R (R (R Z1600 u79 79) u91 91) u96 96),(R Z5375 u106 106),(R (R (R Z1600 u79 79) u91 91) u96 96),(R (R (R Z1600 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2486 111),(R (R Z6310 u16 16) u30 30),(R u111 Z2486 111),(R u111 Z2486 111)⟩,⟨Z3427,(R (R Z7433 u16 16) u64 64),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3696,Z7678,(R u65 Z27 65)⟩,⟨Z1082,(R Z4972 u79 79),Z1082,Z1082⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5546 u106 106),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R u117 Z2748 117),Z6767,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u14 Z248 14),Z3882,(R u14 Z248 14),(R u14 Z248 14)⟩,⟨Z1212,Z5103,Z1212,Z1212⟩,⟨Z2067,Z5733,Z2067,Z2067⟩,⟨Z2911,Z7023,Z2911,Z2911⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4273 u106 106),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5254,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2289 u106 106) u124 124),Z5982,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3211,(R Z7200 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z859,Z4608,Z859,Z859⟩,⟨(R u65 Z1692 65),Z5404,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3495,(R Z7456 u16 16),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7717 u64 64),Z88⟩,⟨Z1117,(R Z5011 u79 79),Z1117,Z1117⟩,⟨Z1955,Z5577,Z1955,Z1955⟩,⟨(R u117 Z2786 117),(R Z6819 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z302,(R (R Z4084 u79 79) u106 106),Z302,Z302⟩,⟨(R u121 Z1270 121),Z5142,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2137,(R Z5769 u106 106),Z2137,Z2137⟩,⟨(R u121 Z2943 121),(R Z7078 u16 16),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4326 u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1495 u125 125),(R Z5316 u91 91),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2359,Z6094,Z2359,Z2359⟩,⟨(R u126 Z3293 126),(R Z7298 u16 16),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨Z930,Z4692,Z930,Z930⟩,⟨(R Z1764 u106 106),(R Z5445 u91 91),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2608,Z6470,Z2608,Z2608⟩,⟨Z3550,(R Z7481 u16 16),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3787,(R Z7759 u30 30),(R u4 Z158 4)⟩,⟨Z1153,(R (R Z5044 u79 79) u124 124),Z1153,Z1153⟩,⟨Z1975,(R (R Z5669 u106 106) u124 124),Z1975,Z1975⟩,⟨(R u117 Z2834 117),Z6874,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4142,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1326,Z5177,Z1326,Z1326⟩,⟨(R Z2210 u47 47),(R Z5799 u124 124),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3002 57),Z7123,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u109 Z644 109),Z4396,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 Z1559 32),Z5339,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6186,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨Z3359,(R Z7394 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z4918 u79 79) u124 124),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1817,(R Z5475 u91 91),Z1817,Z1817⟩,⟨Z2663,Z6526,Z2663,Z2663⟩,⟨Z3596,Z7537,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3674,(R Z7646 u30 30),(R u1 Z14 1)⟩,⟨(R u53 Z1041 53),(R (R Z4952 u79 79) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1863 68),Z5523,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2729 53),Z6682,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3858,Z7833,(R u65 Z206 65)⟩,⟨Z1181,Z5084,Z1181,Z1181⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨Z2896,(R (R Z6945 u16 16) u64 64),Z2896,Z2896⟩⟩,⟨⟨(R u65 Z428 65),Z4238,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1395 32),(R Z5215 u91 91),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2245,(R Z5861 u124 124),Z2245,Z2245⟩,⟨(R u126 Z3196 126),(R Z7173 u16 16),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨(R Z731 u47 47),(R Z4562 u106 106),(R Z731 u47 47),(R Z731 u47 47)⟩,⟨(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R Z5379 u106 106) u124 124),(R (R (R Z1604 u79 79) u91 91) u96 96),(R (R (R Z1604 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2490 111),(R Z6326 u16 16),(R u111 Z2490 111),(R u111 Z2490 111)⟩,⟨Z3452,(R Z7439 u16 16),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,(R Z7688 u30 30),(R u65 Z31 65)⟩,⟨(R Z1100 u30 30),(R (R Z4976 u79 79) u124 124),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1935,Z5552,Z1935,Z1935⟩,⟨(R u53 Z2754 53),(R (R Z6783 u16 16) u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3886,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R Z1230 u96 96),Z5110,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2078,(R Z5740 u124 124),Z2078,Z2078⟩,⟨(R u57 Z2922 57),(R Z7038 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z506,Z4286,Z506,Z506⟩,⟨(R Z1469 u30 30),(R (R Z5274 u106 106) u124 124),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2293 u124 124),Z6002,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z7256 u30 30) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨Z885,Z4656,Z885,Z885⟩,⟨Z1712,(R Z5409 u124 124),Z1712,Z1712⟩,⟨Z2576,(R Z6410 u30 30),Z2576,Z2576⟩,⟨Z3503,(R Z7462 u16 16),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,Z7728,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1123,(R (R Z5017 u79 79) u106 106),Z1123,Z1123⟩,⟨Z1962,Z5583,Z1962,Z1962⟩,⟨Z2806,Z6830,Z2806,Z2806⟩⟩,⟨⟨(R Z328 u79 79),(R Z4106 u79 79),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R Z1282 u91 91),(R Z5151 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2147,(R Z5774 u106 106),Z2147,Z2147⟩,⟨(R u57 Z2948 57),Z7084,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4334 u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1499 u125 125),(R Z5321 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u109 Z2376 109),Z6114,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3319,(R Z7303 u16 16),Z3319,Z3319⟩⟩,⟨⟨Z941,(R Z4712 u124 124),Z941,Z941⟩,⟨Z1776,(R (R Z5451 u91 91) u124 124),Z1776,Z1776⟩,⟨Z2634,(R Z6493 u30 30),Z2634,Z2634⟩,⟨Z3568,(R (R Z7488 u16 16) u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,Z7770,(R u68 Z163 68)⟩,⟨Z1158,(R (R Z5051 u79 79) u124 124),Z1158,Z1158⟩,⟨(R Z1998 u47 47),Z5675,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u117 Z2844 117),(R Z6886 u16 16),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z371 68),Z4168,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1334,Z5182,Z1334,Z1334⟩,⟨(R u111 Z2220 111),Z5806,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u57 Z3012 57),(R Z7128 u30 30),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u14 Z659 14),(R Z4410 u124 124),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u32 Z1563 32),Z5356,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2465,Z6210,Z2465,Z2465⟩,⟨Z3385,(R (R Z7410 u16 16) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u4 Z989 4),(R Z4923 u79 79),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),(R Z5488 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2668,(R Z6534 u30 30),Z2668,Z2668⟩,⟨Z3616,(R Z7587 u64 64),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R (R Z7651 u30 30) u64 64),(R u1 Z18 1)⟩,⟨(R u117 Z1062 117),(R (R Z4960 u79 79) u91 91),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1900 117),Z5528,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2737 117),(R Z6716 u16 16),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3862,Z7844,(R u65 Z213 65)⟩,⟨Z1186,(R Z5090 u91 91),Z1186,Z1186⟩,⟨Z2044,(R Z5713 u106 106),Z2044,Z2044⟩,⟨Z2903,Z6976,Z2903,Z2903⟩⟩,⟨⟨Z440,Z4252,Z440,Z440⟩,⟨Z1403,(R Z5225 u106 106),Z1403,Z1403⟩,⟨Z2255,(R Z5870 u124 124),Z2255,Z2255⟩,⟨(R u126 Z3200 126),(R Z7190 u16 16),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4574 u106 106),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),Z5386,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2496,(R (R Z6346 u16 16) u64 64),Z2496,Z2496⟩,⟨Z3462,(R (R Z7445 u16 16) u30 30),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3718,(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1104,(R Z4993 u79 79),Z1104,Z1104⟩,⟨Z1945,Z5567,Z1945,Z1945⟩,⟨(R u53 Z2760 53),(R Z6787 u16 16),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4056 u79 79),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R Z1234 u96 96),Z5127,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2082,(R Z5751 u124 124),Z2082,Z2082⟩,⟨(R u121 Z2930 121),(R Z7070 u16 16),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z517,(R Z4301 u124 124),Z517,Z517⟩,⟨Z1473,Z5297,Z1473,Z1473⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6022,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨(R u111 Z3245 111),(R Z7264 u64 64),(R u111 Z3245 111),(R u111 Z3245 111)⟩⟩,⟨⟨Z908,Z4671,Z908,Z908⟩,⟨Z1736,(R Z5416 u124 124),Z1736,Z1736⟩,⟨Z2585,Z6430,Z2585,Z2585⟩,⟨Z3528,(R Z7468 u16 16),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3763,(R Z7736 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1127,(R Z5025 u79 79),Z1127,Z1127⟩,⟨Z1967,Z5656,Z1967,Z1967⟩,⟨(R u53 Z2810 53),(R Z6839 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z333 u79 79),(R Z4120 u79 79),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨(R Z1311 u30 30),Z5158,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2157,(R Z5779 u106 106),Z2157,Z2157⟩,⟨(R u57 Z2955 57),Z7095,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4354 u91 91),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u126 Z1544 126),(R Z5326 u91 91),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6142,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3337,(R Z7333 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R Z967 u91 91),(R Z4905 u79 79),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1788,(R (R Z5461 u91 91) u124 124),Z1788,Z1788⟩,⟨Z2646,Z6498,Z2646,Z2646⟩,⟨Z3575,Z7504,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3823,(R Z7796 u64 64),(R u68 Z167 68)⟩,⟨Z1163,Z5059,Z1163,Z1163⟩,⟨(R u111 Z2005 111),Z5688,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2848 117),Z6905,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4178 u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,(R Z5187 u124 124),Z1338,Z1338⟩,⟨Z2224,Z5838,Z2224,Z2224⟩,⟨(R u121 Z3036 121),(R Z7133 u30 30),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z4476 u106 106),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1567,(R Z5360 u124 124),Z1567,Z1567⟩,⟨(R (R (R Z2478 u16 16) u47 47) u64 64),(R Z6234 u16 16),(R (R (R Z2478 u16 16) u47 47) u64 64),(R (R (R Z2478 u16 16) u47 47) u64 64)⟩,⟨Z3413,(R Z7418 u16 16),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z1004 68),(R (R Z4934 u79 79) u124 124),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1834 4),(R Z5494 u91 91),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2692,Z6602,Z2692,Z2692⟩,⟨Z3632,(R Z7622 u64 64),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,Z7662,(R u65 Z23 65)⟩,⟨(R u117 Z1069 117),(R (R Z4965 u79 79) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1909 117),Z5537,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2742 117),(R Z6747 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z225,Z3868,Z225,Z225⟩,⟨(R u32 Z1197 32),(R Z5097 u91 91),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2059,Z5720,Z2059,Z2059⟩,⟨Z2907,(R (R Z7000 u30 30) u64 64),Z2907,Z2907⟩⟩,⟨⟨Z469,Z4258,Z469,Z469⟩,⟨(R u32 Z1413 32),(R Z5232 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2264,Z5966,Z2264,Z2264⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z7195 u16 16),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4586 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5398,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2506,(R Z6362 u30 30),Z2506,Z2506⟩,⟨Z3488,(R (R (R Z7452 u16 16) u30 30) u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3724,(R Z7704 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1113,(R Z5001 u79 79),Z1113,Z1113⟩,⟨Z1949,Z5572,Z1949,Z1949⟩,⟨(R u117 Z2782 117),(R (R Z6792 u16 16) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z291,(R Z4066 u79 79),Z291,Z291⟩,⟨(R u57 Z1248 57),Z5132,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2123 121),(R Z5757 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2936 121),(R Z7074 u16 16),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4310,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1479,Z5309,Z1479,Z1479⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6054,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨(R u111 Z3256 111),(R Z7292 u64 64),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z915,Z4680,Z915,Z915⟩,⟨(R Z1760 u106 106),(R Z5427 u91 91),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2601,(R Z6454 u30 30),Z2601,Z2601⟩,⟨Z3534,(R Z7474 u16 16),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3780,(R Z7744 u30 30),(R u4 Z154 4)⟩,⟨Z1135,(R (R Z5039 u79 79) u124 124),Z1135,Z1135⟩,⟨Z1971,(R Z5665 u106 106),Z1971,Z1971⟩,⟨(R u53 Z2820 53),(R Z6855 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4129 u91 91),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1317,Z5164,Z1317,Z1317⟩,⟨Z2189,(R Z5785 u106 106),Z2189,Z2189⟩,⟨(R u121 Z2981 121),(R Z7117 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4368 u91 91),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 Z1555 32),Z5334,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u111 Z2433 111),Z6162,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3352,(R Z7369 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4911 u79 79) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1813,(R (R Z5469 u91 91) u106 106),Z1813,Z1813⟩,⟨Z2659,Z6514,Z2659,Z2659⟩,⟨Z3591,Z7514,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3829,Z7808,(R u68 Z171 68)⟩,⟨Z1169,Z5069,Z1169,Z1169⟩,⟨Z2010,Z5693,Z2010,Z2010⟩,⟨(R Z2881 u64 64),(R Z6934 u16 16),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4198,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1346,Z5194,Z1346,Z1346⟩,⟨Z2230,Z5843,Z2230,Z2230⟩,⟨Z3072,Z7140,Z3072,Z3072⟩⟩,⟨⟨Z716,(R Z4502 u124 124),Z716,Z716⟩,⟨Z1571,Z5369,Z1571,Z1571⟩,⟨(R u111 Z2482 111),(R Z6294 u16 16),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3420,(R Z7425 u16 16),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z1012 68),(R Z4940 u79 79),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1848 68),(R Z5499 u91 91),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2715,(R Z6626 u64 64),Z2715,Z2715⟩,⟨Z3641,Z7634,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3651,(R Z7643 u30 30),(R u1 Z7 1)⟩,⟨(R u53 Z1027 53),(R Z4948 u79 79),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1859 68),(R (R Z5507 u91 91) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2725 53),Z6666,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3840,(R Z7822 u64 64),(R u1 Z180 1)⟩,⟨Z1178,(R Z5078 u106 106),Z1178,Z1178⟩,⟨(R u111 Z2021 111),(R Z5699 u124 124),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z2893,(R Z6941 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z422 65),Z4230,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1364,Z5207,Z1364,Z1364⟩,⟨Z2239,(R Z5851 u124 124),Z2239,Z2239⟩,⟨(R Z3078 u64 64),(R Z7166 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R (R Z728 u16 16) u47 47),(R Z4544 u124 124),(R (R Z728 u16 16) u47 47),(R (R Z728 u16 16) u47 47)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5376 u106 106),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u111 Z2487 111),(R Z6314 u16 16),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3428,(R (R Z7434 u16 16) u30 30),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3707,(R Z7681 u64 64),(R u65 Z28 65)⟩,⟨Z1088,(R Z4973 u79 79),Z1088,Z1088⟩,⟨Z1924,(R Z5547 u106 106),Z1924,Z1924⟩,⟨(R u117 Z2751 117),(R Z6780 u16 16),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z251,Z3883,Z251,Z251⟩,⟨Z1221,(R Z5105 u106 106),Z1221,Z1221⟩,⟨Z2070,Z5734,Z2070,Z2070⟩,⟨(R u57 Z2918 57),(R Z7026 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4274 u106 106),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),Z5257,(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R Z2290 u106 106),Z5986,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7201 u16 16) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨Z864,(R Z4610 u124 124),Z864,Z864⟩,⟨(R u65 Z1698 65),(R Z5405 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6386,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3498,(R Z7457 u16 16),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3730,(R Z7722 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1118,(R (R Z5012 u79 79) u106 106),Z1118,Z1118⟩,⟨Z1957,(R Z5578 u124 124),Z1957,Z1957⟩,⟨(R u126 (R u117 Z2787 117) 126),Z6821,(R u126 (R u117 Z2787 117) 126),(R u126 (R u117 Z2787 117) 126)⟩⟩,⟨⟨Z303,(R Z4088 u79 79),Z303,Z303⟩,⟨(R u121 Z1271 121),(R Z5145 u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2138,(R Z5770 u106 106),Z2138,Z2138⟩,⟨(R u121 Z2944 121),(R Z7080 u16 16),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4328 u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u125 125),(R (R Z5317 u91 91) u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u14 Z2361 14),(R Z6098 u64 64),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R u126 Z3304 126),(R Z7299 u16 16),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z935,Z4694,Z935,Z935⟩,⟨Z1765,(R Z5447 u91 91),Z1765,Z1765⟩,⟨Z2611,Z6474,Z2611,Z2611⟩,⟨Z3563,(R (R Z7482 u16 16) u64 64),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3789,(R (R Z7762 u30 30) u64 64),(R u68 Z160 68)⟩,⟨Z1155,(R Z5046 u79 79),Z1155,Z1155⟩,⟨Z1976,(R Z5671 u106 106),Z1976,Z1976⟩,⟨(R u117 Z2835 117),(R Z6877 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4150 u106 106),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,Z5178,Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z5801,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3003 57),Z7124,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u109 Z645 109),Z4398,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u32 Z1560 32),Z5352,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 Z2444 111),Z6190,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3373,(R Z7400 u16 16),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z984 4),(R Z4920 u79 79),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1818,(R Z5477 u91 91),Z1818,Z1818⟩,⟨Z2665,(R Z6529 u64 64),Z2665,Z2665⟩,⟨Z3613,(R Z7568 u30 30),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3675,(R Z7647 u30 30),(R u1 Z15 1)⟩,⟨(R u117 Z1053 117),(R (R Z4954 u79 79) u91 91),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1864 68),Z5525,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2732 53),(R Z6686 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3859,Z7835,(R u65 Z207 65)⟩,⟨Z1182,(R Z5085 u124 124),Z1182,Z1182⟩,⟨Z2032,(R Z5706 u124 124),Z2032,Z2032⟩,⟨Z2899,(R Z6958 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z430 65),Z4240,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1396,(R Z5218 u91 91),Z1396,Z1396⟩,⟨Z2248,(R Z5863 u124 124),Z2248,Z2248⟩,⟨(R u126 Z3197 126),Z7183,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4564 u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1605 u79 79) u91 91),(R Z5381 u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨Z2493,(R Z6330 u16 16),Z2493,Z2493⟩,⟨Z3455,(R Z7440 u16 16),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7689 u30 30),(R u65 Z32 65)⟩,⟨(R Z1101 u30 30),(R Z4978 u79 79),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1937,Z5554,Z1937,Z1937⟩,⟨(R u53 Z2756 53),(R Z6784 u16 16),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3970,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1231,Z5111,Z1231,Z1231⟩,⟨Z2079,(R Z5744 u124 124),Z2079,Z2079⟩,⟨(R u57 Z2927 57),Z7048,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z512,Z4288,Z512,Z512⟩,⟨(R Z1470 u30 30),Z5278,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2294 u106 106) u124 124),Z6006,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R Z3237 u47 47),Z7259,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨Z888,(R Z4662 u124 124),Z888,Z888⟩,⟨Z1729,Z5411,Z1729,Z1729⟩,⟨Z2579,Z6414,Z2579,Z2579⟩,⟨Z3505,(R Z7463 u16 16),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3759,(R Z7729 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1124,(R (R (R Z5018 u79 79) u106 106) u124 124),Z1124,Z1124⟩,⟨Z1963,(R Z5585 u124 124),Z1963,Z1963⟩,⟨(R u53 Z2807 53),Z6831,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R Z329 u79 79),(R Z4108 u79 79),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1288,(R Z5153 u106 106),Z1288,Z1288⟩,⟨Z2149,(R Z5775 u106 106),Z2149,Z2149⟩,⟨(R u57 Z2949 57),Z7086,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4342 u91 91),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1531,(R Z5322 u91 91),Z1531,Z1531⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6122,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3327,(R Z7305 u16 16),Z3327,Z3327⟩⟩,⟨⟨Z942,Z4720,Z942,Z942⟩,⟨Z1779,(R Z5453 u91 91),Z1779,Z1779⟩,⟨Z2635,(R Z6494 u30 30),Z2635,Z2635⟩,⟨Z3570,Z7496,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,Z7782,(R u68 Z164 68)⟩,⟨Z1160,(R Z5053 u79 79),Z1160,Z1160⟩,⟨(R Z2001 u47 47),Z5676,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2845 117),Z6889,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4170,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,Z5183,Z1335,Z1335⟩,⟨(R u111 Z2221 111),(R Z5811 u124 124),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z3013 57),(R Z7129 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4412 u124 124),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1564,Z5357,Z1564,Z1564⟩,⟨(R (R Z2475 u47 47) u64 64),Z6214,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3386,(R Z7412 u16 16),Z3386,Z3386⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z4927 u79 79) u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),(R Z5490 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,(R Z6549 u30 30),Z2670,Z2670⟩,⟨Z3617,(R (R Z7596 u30 30) u64 64),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z7655,(R u65 Z20 65)⟩,⟨(R u117 Z1064 117),(R (R Z4961 u79 79) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1903 117),(R Z5529 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2738 117),(R Z6733 u16 16),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3863,(R Z7845 u64 64),(R u65 Z214 65)⟩,⟨(R u32 Z1190 32),(R (R Z5092 u91 91) u106 106),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2052,(R (R Z5714 u106 106) u124 124),Z2052,Z2052⟩,⟨Z2904,(R Z6981 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u14 Z453 14),(R Z4253 u91 91),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u32 Z1407 32),Z5226,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2256,Z5954,Z2256,Z2256⟩,⟨(R u126 Z3203 126),(R (R Z7192 u16 16) u30 30),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z4576 u106 106),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R Z5387 u124 124),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨Z2497,Z6350,Z2497,Z2497⟩,⟨Z3463,(R (R Z7447 u16 16) u30 30),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3719,Z7700,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1105,(R Z4995 u79 79),Z1105,Z1105⟩,⟨Z1946,Z5568,Z1946,Z1946⟩,⟨(R u53 Z2763 53),(R Z6788 u16 16),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z281,(R Z4060 u79 79),Z281,Z281⟩,⟨Z1235,(R Z5128 u106 106),Z1235,Z1235⟩,⟨Z2083,(R Z5754 u106 106),Z2083,Z2083⟩,⟨(R u121 Z2932 121),(R Z7071 u16 16),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R Z4302 u124 124),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1474,Z5302,Z1474,Z1474⟩,⟨(R u109 Z2328 109),(R Z6026 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3246,Z7279,Z3246,Z3246⟩⟩,⟨⟨Z911,Z4672,Z911,Z911⟩,⟨Z1738,(R Z5419 u91 91),Z1738,Z1738⟩,⟨Z2598,Z6442,Z2598,Z2598⟩,⟨Z3530,(R Z7470 u16 16),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3775,(R (R Z7740 u30 30) u64 64),(R u4 Z144 4)⟩,⟨Z1128,(R (R Z5026 u79 79) u124 124),Z1128,Z1128⟩,⟨Z1968,(R Z5660 u124 124),Z1968,Z1968⟩,⟨(R u53 Z2817 53),(R Z6844 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z334,Z4122,Z334,Z334⟩,⟨(R Z1313 u30 30),Z5159,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2159,(R (R Z5780 u106 106) u124 124),Z2159,Z2159⟩,⟨(R u57 Z2956 57),Z7107,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4356 u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5328,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6146,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨Z3339,(R Z7342 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R Z968 u91 91),(R (R Z4906 u79 79) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1789,(R (R Z5466 u91 91) u106 106),Z1789,Z1789⟩,⟨Z2647,Z6502,Z2647,Z2647⟩,⟨Z3577,Z7508,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3826,Z7803,(R u68 Z168 68)⟩,⟨Z1164,Z5061,Z1164,Z1164⟩,⟨Z2007,Z5689,Z2007,Z2007⟩,⟨Z2859,(R Z6916 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z379 68),Z4186,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,Z5189,Z1339,Z1339⟩,⟨Z2225,Z5839,Z2225,Z2225⟩,⟨(R u121 Z3037 121),(R Z7135 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),Z4480,(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1568,Z5362,Z1568,Z1568⟩,⟨(R (R (R Z2479 u16 16) u47 47) u64 64),Z6246,(R (R (R Z2479 u16 16) u47 47) u64 64),(R (R (R Z2479 u16 16) u47 47) u64 64)⟩,⟨Z3415,(R Z7419 u16 16),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z1006 68),(R Z4936 u79 79),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1836 4),(R Z5495 u91 91),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,Z6610,Z2693,Z2693⟩,⟨Z3633,(R Z7626 u64 64),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7666 u64 64),(R u65 Z24 65)⟩,⟨Z1070,(R Z4967 u79 79),Z1070,Z1070⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5538,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨(R u117 Z2744 117),(R Z6749 u16 16),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z228,Z3875,Z228,Z228⟩,⟨(R u32 Z1200 32),(R Z5098 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2062,Z5721,Z2062,Z2062⟩,⟨Z2908,(R Z7008 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R Z487 u78 78),Z4266,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1418,Z5234,Z1418,Z1418⟩,⟨Z2266,(R Z5970 u16 16),Z2266,Z2266⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z7196 u16 16),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R u65 Z843 65),Z4594,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,Z5399,Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6370,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3489,(R Z7453 u16 16),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3725,Z7707,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R Z5005 u79 79),Z1114,Z1114⟩,⟨Z1950,Z5573,Z1950,Z1950⟩,⟨(R u117 Z2783 117),Z6795,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z295,(R Z4068 u79 79),Z295,Z295⟩,⟨(R u57 Z1253 57),Z5134,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 Z2125 121),(R (R Z5758 u106 106) u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2937 121),(R Z7075 u16 16),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z546,(R Z4314 u91 91),Z546,Z546⟩,⟨Z1481,(R Z5311 u124 124),Z1481,Z1481⟩,⟨(R u109 Z2339 109),Z6058,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨(R u111 Z3257 111),(R Z7295 u16 16),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z916,(R Z4682 u124 124),Z916,Z916⟩,⟨Z1761,(R (R Z5428 u91 91) u124 124),Z1761,Z1761⟩,⟨Z2602,Z6458,Z2602,Z2602⟩,⟨Z3538,(R Z7475 u16 16),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3782,(R (R Z7747 u30 30) u64 64),(R u4 Z155 4)⟩,⟨Z1137,(R Z5041 u79 79),Z1137,Z1137⟩,⟨Z1972,(R Z5666 u106 106),Z1972,Z1972⟩,⟨(R u53 Z2821 53),Z6859,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4130 u91 91),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1320,Z5172,Z1320,Z1320⟩,⟨Z2193,(R (R Z5787 u106 106) u124 124),Z2193,Z2193⟩,⟨Z2999,(R Z7118 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4374,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1556 32),Z5335,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u111 Z2435 111),(R Z6166 u64 64),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3353,Z7384,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z976 4),(R Z4914 u79 79),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1814,(R (R (R Z5470 u91 91) u106 106) u124 124),Z1814,Z1814⟩,⟨Z2660,Z6515,Z2660,Z2660⟩,⟨Z3593,Z7518,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3830,Z7810,(R u68 Z172 68)⟩,⟨Z1172,(R Z5070 u124 124),Z1172,Z1172⟩,⟨(R u111 Z2011 111),Z5694,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2882,(R (R Z6936 u16 16) u30 30),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z398 1),Z4210,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1347,Z5196,Z1347,Z1347⟩,⟨(R u111 Z2232 111),(R Z5844 u124 124),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3073 u64 64),Z7143,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z717,Z4512,Z717,Z717⟩,⟨Z1572,(R Z5370 u124 124),Z1572,Z1572⟩,⟨(R u111 Z2483 111),(R Z6298 u16 16),(R u111 Z2483 111),(R u111 Z2483 111)⟩,⟨Z3422,(R Z7428 u16 16),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z4942 u79 79) u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1851 68),(R (R Z5500 u91 91) u124 124),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R Z2716 u124 124),Z6630,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3642,Z7635,Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3671,(R Z7644 u30 30),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),(R (R Z4949 u79 79) u124 124),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5521,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2726 53),(R Z6670 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3841,(R Z7826 u64 64),(R u1 Z186 1)⟩,⟨Z1179,Z5081,Z1179,Z1179⟩,⟨(R u111 Z2023 111),Z5701,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z2894,(R Z6942 u16 16),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z424 65),Z4234,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1367,(R Z5208 u91 91),Z1367,Z1367⟩,⟨Z2242,Z5856,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7169 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R (R Z729 u16 16) u47 47),Z4552,(R (R Z729 u16 16) u47 47),(R (R Z729 u16 16) u47 47)⟩,⟨(R (R (R Z1602 u79 79) u91 91) u96 96),(R Z5377 u106 106),(R (R (R Z1602 u79 79) u91 91) u96 96),(R (R (R Z1602 u79 79) u91 91) u96 96)⟩,⟨(R u111 Z2488 111),(R Z6318 u16 16),(R u111 Z2488 111),(R u111 Z2488 111)⟩,⟨Z3430,(R Z7435 u16 16),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3708,(R Z7684 u64 64),(R u65 Z29 65)⟩,⟨(R Z1097 u30 30),(R Z4974 u79 79),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1928,(R (R Z5548 u106 106) u124 124),Z1928,Z1928⟩,⟨(R (R u117 Z2752 117) u125 125),(R Z6781 u16 16),(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z264,Z3884,Z264,Z264⟩,⟨Z1224,Z5108,Z1224,Z1224⟩,⟨Z2071,(R Z5735 u124 124),Z2071,Z2071⟩,⟨(R u57 Z2920 57),(R Z7030 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,(R Z4275 u106 106),Z493,Z493⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5270 u106 106),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2291 u106 106) u124 124),Z5994,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3233 u64 64),(R Z7228 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z879,Z4620,Z879,Z879⟩,⟨(R u65 Z1703 65),Z5407,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6394,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3500,(R Z7459 u16 16),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3732,Z7723,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1119,(R (R Z5014 u79 79) u106 106),Z1119,Z1119⟩,⟨Z1959,Z5580,Z1959,Z1959⟩,⟨(R u126 (R u117 Z2788 117) 126),(R Z6828 u64 64),(R u126 (R u117 Z2788 117) 126),(R u126 (R u117 Z2788 117) 126)⟩⟩,⟨⟨Z304,(R Z4096 u79 79),Z304,Z304⟩,⟨(R u121 Z1279 121),(R Z5148 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2140,(R (R Z5771 u106 106) u124 124),Z2140,Z2140⟩,⟨(R (R u121 Z2945 121) u125 125),(R (R Z7081 u16 16) u64 64),(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4330 u91 91) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u125 125),(R Z5318 u91 91),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u14 Z2363 14),Z6102,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R Z3315 u96 96) u124 124),(R Z7301 u16 16),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨Z938,(R Z4698 u124 124),Z938,Z938⟩,⟨Z1770,(R Z5448 u91 91),Z1770,Z1770⟩,⟨Z2613,Z6486,Z2613,Z2613⟩,⟨Z3564,(R Z7484 u16 16),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3791,(R (R Z7765 u30 30) u64 64),(R u68 Z161 68)⟩,⟨Z1156,(R Z5047 u79 79),Z1156,Z1156⟩,⟨Z1977,Z5673,Z1977,Z1977⟩,⟨(R u117 Z2836 117),(R Z6880 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z366 68),Z4164,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,Z5179,Z1329,Z1329⟩,⟨(R Z2214 u47 47),Z5802,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u57 Z3010 57),Z7126,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4406,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1561 32),(R Z5353 u106 106),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u111 (R Z2452 u79 79) 111),(R Z6194 u30 30),(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3375,(R (R Z7401 u16 16) u30 30),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z986 4),(R Z4921 u79 79),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1822 4),(R (R Z5478 u91 91) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2666,(R Z6530 u64 64),Z2666,Z2666⟩,⟨Z3614,(R Z7577 u64 64),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3677,(R Z7648 u30 30),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),(R (R (R Z4956 u79 79) u91 91) u106 106),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z6694,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3860,(R Z7836 u64 64),(R u65 Z208 65)⟩,⟨Z1183,Z5087,Z1183,Z1183⟩,⟨Z2033,(R Z5708 u106 106),Z2033,Z2033⟩,⟨Z2900,(R Z6970 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z431 65),(R Z4242 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1398,(R Z5221 u91 91),Z1398,Z1398⟩,⟨Z2253,Z5865,Z2253,Z2253⟩,⟨(R u126 Z3198 126),(R Z7187 u64 64),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4566 u106 106),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1611 32),Z5383,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2494,(R Z6334 u16 16),Z2494,Z2494⟩,⟨Z3456,(R (R Z7443 u16 16) u64 64),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3715,(R Z7692 u30 30),(R u65 Z33 65)⟩,⟨(R Z1102 u30 30),(R Z4991 u79 79),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1939,Z5558,Z1939,Z1939⟩,⟨(R u53 Z2757 53),(R Z6785 u16 16),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z277,(R Z4052 u79 79),Z277,Z277⟩,⟨(R Z1232 u96 96),(R Z5112 u124 124),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2080,(R Z5747 u124 124),Z2080,Z2080⟩,⟨(R u57 Z2928 57),(R Z7053 u16 16),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z514,Z4290,Z514,Z514⟩,⟨(R Z1471 u30 30),Z5294,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6010,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R u111 Z3243 111),Z7260,(R u111 Z3243 111),(R u111 Z3243 111)⟩⟩,⟨⟨Z894,(R Z4664 u124 124),Z894,Z894⟩,⟨Z1734,(R Z5412 u124 124),Z1734,Z1734⟩,⟨Z2581,Z6418,Z2581,Z2581⟩,⟨Z3506,(R Z7464 u16 16),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3760,(R Z7732 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1125,(R (R Z5020 u79 79) u106 106),Z1125,Z1125⟩,⟨Z1965,(R Z5653 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2808 53),Z6835,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z330,(R (R Z4112 u79 79) u124 124),Z330,Z330⟩,⟨Z1302,(R (R Z5154 u106 106) u124 124),Z1302,Z1302⟩,⟨Z2151,(R (R Z5776 u106 106) u124 124),Z2151,Z2151⟩,⟨(R u57 Z2950 57),Z7091,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4344 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u126 Z1533 126),(R Z5323 u91 91),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6126,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3331,(R (R Z7306 u16 16) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z964 u91 91),(R Z4726 u124 124),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1782,(R Z5457 u91 91),Z1782,Z1782⟩,⟨Z2639,(R Z6495 u30 30),Z2639,Z2639⟩,⟨Z3572,(R Z7502 u30 30),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,Z7787,(R u68 Z165 68)⟩,⟨Z1161,(R (R Z5055 u79 79) u124 124),Z1161,Z1161⟩,⟨(R Z2003 u47 47),(R Z5677 u124 124),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2846 117),(R Z6900 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4174,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R Z5184 u124 124),Z1336,Z1336⟩,⟨(R u111 Z2222 111),Z5813,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z3014 57),(R Z7131 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4418,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1565,Z5358,Z1565,Z1565⟩,⟨(R (R Z2476 u16 16) u47 47),Z6226,(R (R Z2476 u16 16) u47 47),(R (R Z2476 u16 16) u47 47)⟩,⟨Z3390,(R Z7414 u16 16),Z3390,Z3390⟩⟩,⟨⟨(R u68 Z999 68),(R Z4930 u79 79),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),(R (R Z5491 u91 91) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2671,(R Z6562 u30 30),Z2671,Z2671⟩,⟨Z3619,(R Z7604 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z7656,(R u65 Z21 65)⟩,⟨(R u117 Z1065 117),(R (R Z4962 u79 79) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5531,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u117 Z2740 117),Z6737,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3864,(R Z7848 u64 64),(R u65 Z218 65)⟩,⟨(R u32 Z1191 32),(R Z5095 u91 91),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2053,(R Z5716 u106 106),Z2053,Z2053⟩,⟨Z2905,Z6983,Z2905,Z2905⟩⟩,⟨⟨(R u14 Z459 14),(R Z4254 u91 91),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1409,Z5228,Z1409,Z1409⟩,⟨Z2258,Z5958,Z2258,Z2258⟩,⟨(R u126 Z3204 126),(R Z7193 u16 16),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z4578 u106 106) u124 124),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z5389,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2499,Z6354,Z2499,Z2499⟩,⟨Z3465,(R (R Z7448 u16 16) u30 30),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3721,Z7701,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1108,(R Z4998 u79 79),Z1108,Z1108⟩,⟨Z1947,(R Z5569 u124 124),Z1947,Z1947⟩,⟨(R u117 Z2780 117),(R Z6789 u16 16),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z289,(R (R Z4061 u79 79) u91 91),Z289,Z289⟩,⟨(R u57 Z1239 57),Z5129,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2086 57),(R Z5755 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2933 121),(R (R Z7072 u16 16) u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4303 u124 124),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1475,Z5306,Z1475,Z1475⟩,⟨(R u109 Z2330 109),Z6034,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨(R u111 Z3247 111),(R Z7282 u64 64),(R u111 Z3247 111),(R u111 Z3247 111)⟩⟩,⟨⟨Z913,Z4674,Z913,Z913⟩,⟨Z1744,(R (R Z5421 u91 91) u106 106),Z1744,Z1744⟩,⟨Z2599,(R Z6446 u64 64),Z2599,Z2599⟩,⟨Z3531,(R Z7472 u16 16),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3776,(R Z7742 u30 30),(R u4 Z152 4)⟩,⟨Z1129,(R Z5028 u79 79),Z1129,Z1129⟩,⟨Z1969,Z5662,Z1969,Z1969⟩,⟨(R u53 Z2818 53),(R (R Z6847 u30 30) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4124,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1314 u30 30),Z5161,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2160,(R Z5782 u106 106),Z2160,Z2160⟩,⟨(R u126 (R u121 Z2977 121) 126),(R Z7108 u30 30),(R u126 (R u121 Z2977 121) 126),(R u126 (R u121 Z2977 121) 126)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4358 u91 91) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1553,(R Z5330 u106 106),Z1553,Z1553⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6150,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨Z3341,Z7344,Z3341,Z3341⟩⟩,⟨⟨(R Z969 u91 91),(R Z4907 u79 79),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1790,(R (R Z5467 u91 91) u106 106),Z1790,Z1790⟩,⟨Z2648,Z6510,Z2648,Z2648⟩,⟨Z3586,(R Z7511 u64 64),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3827,Z7806,(R u68 Z169 68)⟩,⟨Z1165,Z5066,Z1165,Z1165⟩,⟨(R u111 Z2008 111),(R Z5690 u124 124),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2878,(R Z6917 u16 16),Z2878,Z2878⟩⟩,⟨⟨Z387,Z4190,Z387,Z387⟩,⟨Z1340,(R Z5191 u124 124),Z1340,Z1340⟩,⟨(R u111 Z2226 111),(R Z5840 u124 124),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u121 Z3039 121),(R (R Z7136 u30 30) u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4490,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1569,(R Z5363 u106 106),Z1569,Z1569⟩,⟨(R (R Z2480 u16 16) u64 64),Z6250,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3417,(R Z7423 u16 16),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z1008 68),(R (R Z4937 u79 79) u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1837 4),(R (R Z5496 u91 91) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2713 u124 124),Z6614,(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3635,(R Z7632 u64 64),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R Z7672 u64 64),(R u65 Z25 65)⟩,⟨Z1076,(R (R Z4969 u79 79) u106 106),Z1076,Z1076⟩,⟨(R u117 Z1913 117),Z5541,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2745 117),Z6759,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z242 14),Z3880,(R u14 Z242 14),(R u14 Z242 14)⟩,⟨(R u32 Z1202 32),(R (R Z5099 u91 91) u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2065,(R Z5722 u124 124),Z2065,Z2065⟩,⟨Z2909,(R Z7015 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4270,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5248 u106 106),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2267,Z5974,Z2267,Z2267⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z7197 u16 16),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R u65 Z849 65),Z4596,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5400 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6374,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3491,(R Z7454 u16 16),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3726,Z7708,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1115,(R Z5008 u79 79),Z1115,Z1115⟩,⟨Z1952,(R Z5574 u124 124),Z1952,Z1952⟩,⟨(R u126 (R u117 Z2784 117) 126),Z6798,(R u126 (R u117 Z2784 117) 126),(R u126 (R u117 Z2784 117) 126)⟩⟩,⟨⟨Z296,(R Z4076 u79 79),Z296,Z296⟩,⟨(R u57 Z1254 57),(R Z5135 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5760 u106 106),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2938 121),(R Z7076 u16 16),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4316 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1485,(R Z5313 u91 91),Z1485,Z1485⟩,⟨(R (R u109 Z2346 109) u125 125),Z6066,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨(R Z3259 u125 125),(R Z7296 u16 16),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨Z917,Z4690,Z917,Z917⟩,⟨(R Z1762 u106 106),(R Z5430 u91 91),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2606,Z6462,Z2606,Z2606⟩,⟨Z3540,(R (R Z7478 u16 16) u64 64),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3783,(R (R Z7753 u30 30) u64 64),(R u4 Z156 4)⟩,⟨Z1146,(R Z5042 u79 79),Z1146,Z1146⟩,⟨Z1973,(R Z5667 u106 106),Z1973,Z1973⟩,⟨(R u53 Z2822 53),(R Z6862 u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4131 u91 91),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1322,Z5174,Z1322,Z1322⟩,⟨Z2198,Z5796,Z2198,Z2198⟩,⟨(R u57 Z3000 57),Z7119,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z599,(R Z4382 u106 106),Z599,Z599⟩,⟨(R u32 Z1557 32),Z5336,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R Z6174 u16 16),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3355,(R Z7387 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z978 4),(R Z4915 u79 79),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1815,(R (R Z5472 u91 91) u106 106),Z1815,Z1815⟩,⟨Z2661,Z6517,Z2661,Z2661⟩,⟨Z3594,(R Z7521 u64 64),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3833,(R Z7811 u64 64),(R u68 Z173 68)⟩,⟨Z1175,Z5072,Z1175,Z1175⟩,⟨(R u111 Z2012 111),(R Z5695 u124 124),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2883 u64 64),(R Z6937 u16 16),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4214 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,(R Z5198 u106 106),Z1349,Z1349⟩,⟨(R u111 Z2233 111),Z5846,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3074 u64 64),(R Z7144 u64 64),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z719,(R Z4516 u106 106),Z719,Z719⟩,⟨Z1573,Z5372,Z1573,Z1573⟩,⟨(R u111 Z2484 111),(R Z6302 u16 16),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3424,(R Z7429 u16 16),Z3424,Z3424⟩⟩,⟨⟨(R u68 Z1015 68),(R Z4943 u79 79),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1853 68),(R Z5502 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R Z2717 u124 124),Z6634,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3644,Z7639,Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3672,(R Z7645 u30 30),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),(R Z4951 u79 79),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1862 68),(R Z5522 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2728 53),Z6674,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3854,(R Z7832 u64 64),(R u65 Z202 65)⟩,⟨Z1180,Z5082,Z1180,Z1180⟩,⟨Z2026,(R Z5702 u124 124),Z2026,Z2026⟩,⟨Z2895,(R Z6944 u16 16),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),Z4236,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1394,(R (R Z5212 u91 91) u106 106),Z1394,Z1394⟩,⟨Z2243,Z5859,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R (R Z730 u16 16) u47 47),(R Z4554 u106 106),(R (R Z730 u16 16) u47 47),(R (R Z730 u16 16) u47 47)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5378 u106 106),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u111 Z2489 111),(R Z6322 u16 16),(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3451,(R Z7436 u16 16),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7687 u64 64),(R u65 Z30 65)⟩,⟨(R Z1098 u30 30),(R Z4975 u79 79),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,(R Z5550 u106 106),Z1931,Z1931⟩,⟨Z2753,(R Z6782 u16 16),Z2753,Z2753⟩⟩,⟨⟨Z270,Z3885,Z270,Z270⟩,⟨(R Z1229 u96 96),Z5109,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2077,Z5737,Z2077,Z2077⟩,⟨(R u57 Z2921 57),(R Z7036 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z500,(R Z4276 u106 106),Z500,Z500⟩,⟨Z1447,(R Z5273 u106 106),Z1447,Z1447⟩,⟨(R (R Z2292 u106 106) u124 124),Z5998,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z7237 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨Z882,Z4652,Z882,Z882⟩,⟨Z1706,Z5408,Z1706,Z1706⟩,⟨Z2560,(R Z6398 u64 64),Z2560,Z2560⟩,⟨Z3501,(R (R Z7460 u16 16) u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,(R Z7726 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1122,(R (R Z5015 u79 79) u106 106),Z1122,Z1122⟩,⟨Z1961,(R Z5581 u124 124),Z1961,Z1961⟩,⟨(R u117 Z2789 117),(R Z6829 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z306,(R Z4104 u79 79),Z306,Z306⟩,⟨(R u121 Z1280 121),(R Z5150 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2145,(R Z5773 u106 106),Z2145,Z2145⟩,⟨Z2946,Z7083,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4332 u91 91) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1498 u125 125),(R Z5320 u91 91),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u14 Z2366 14),(R Z6110 u16 16),(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨Z3317,(R Z7302 u16 16),Z3317,Z3317⟩⟩,⟨⟨Z940,Z4708,Z940,Z940⟩,⟨Z1773,(R Z5450 u91 91),Z1773,Z1773⟩,⟨Z2623,(R Z6490 u64 64),Z2623,Z2623⟩,⟨Z3566,(R (R Z7485 u16 16) u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3792,(R (R Z7768 u30 30) u64 64),(R u68 Z162 68)⟩,⟨Z1157,(R (R Z5048 u79 79) u124 124),Z1157,Z1157⟩,⟨Z1984,Z5674,Z1984,Z1984⟩,⟨(R u117 Z2843 117),(R Z6883 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z367 68),Z4166,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1331,(R Z5180 u124 124),Z1331,Z1331⟩,⟨(R u111 Z2216 111),(R Z5804 u124 124),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u57 Z3011 57),(R Z7127 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u14 Z657 14),Z4408,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u32 Z1562 32),Z5354,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2454,Z6198,Z2454,Z2454⟩,⟨Z3382,(R Z7407 u16 16),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z987 4),(R (R Z4922 u79 79) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),(R Z5480 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2667,(R Z6531 u64 64),Z2667,Z2667⟩,⟨Z3615,Z7579,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3680,(R Z7650 u30 30),(R u1 Z17 1)⟩,⟨(R u117 Z1059 117),(R (R Z4959 u79 79) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),Z5527,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),(R Z6710 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3861,(R Z7839 u64 64),(R u65 Z212 65)⟩,⟨(R u32 Z1184 32),(R Z5088 u91 91),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2038,(R Z5710 u106 106),Z2038,Z2038⟩,⟨Z2902,(R Z6972 u30 30),Z2902,Z2902⟩⟩,⟨⟨Z436,Z4250,Z436,Z436⟩,⟨(R u32 Z1401 32),Z5224,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2254,(R Z5867 u124 124),Z2254,Z2254⟩,⟨(R u126 Z3199 126),(R Z7189 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4567 u106 106),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),Z5384,(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨Z2495,(R Z6342 u16 16),Z2495,Z2495⟩,⟨Z3458,(R (R Z7444 u16 16) u30 30),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,(R Z7693 u30 30),(R u65 Z34 65)⟩,⟨Z1103,(R (R Z4992 u79 79) u106 106),Z1103,Z1103⟩,⟨Z1942,Z5566,Z1942,Z1942⟩,⟨(R u53 Z2759 53),(R Z6786 u16 16),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4054 u79 79),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R Z1233 u96 96),Z5114,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2081,Z5749,Z2081,Z2081⟩,⟨(R u57 Z2929 57),(R Z7068 u16 16),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z515,Z4298,Z515,Z515⟩,⟨(R Z1472 u30 30),(R Z5295 u124 124),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6014,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨Z3244,Z7261,Z3244,Z3244⟩⟩,⟨⟨Z895,Z4669,Z895,Z895⟩,⟨Z1735,Z5414,Z1735,Z1735⟩,⟨Z2582,Z6426,Z2582,Z2582⟩,⟨Z3527,(R (R Z7467 u16 16) u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3762,(R Z7733 u30 30),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1126,(R Z5022 u79 79),Z1126,Z1126⟩,⟨Z1966,Z5654,Z1966,Z1966⟩,⟨(R u53 Z2809 53),(R Z6838 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4118 u79 79),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨(R Z1310 u30 30),(R Z5156 u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2154,(R Z5778 u106 106),Z2154,Z2154⟩,⟨(R u57 Z2954 57),(R Z7094 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4346 u91 91),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u126 Z1535 126),(R (R Z5324 u91 91) u124 124),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2388 126),Z6138,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3333,Z7332,Z3333,Z3333⟩⟩,⟨⟨Z966,(R Z4728 u124 124),Z966,Z966⟩,⟨Z1787,(R Z5460 u91 91),Z1787,Z1787⟩,⟨Z2645,Z6497,Z2645,Z2645⟩,⟨Z3574,Z7503,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R Z7793 u64 64),(R u68 Z166 68)⟩,⟨Z1162,(R Z5058 u91 91),Z1162,Z1162⟩,⟨Z2004,Z5679,Z2004,Z2004⟩,⟨(R u117 Z2847 117),(R Z6902 u16 16),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4176,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,Z5186,Z1337,Z1337⟩,⟨Z2223,(R Z5815 u124 124),Z2223,Z2223⟩,⟨(R u57 Z3015 57),(R Z7132 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),Z4472,(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨Z1566,Z5359,Z1566,Z1566⟩,⟨(R (R (R Z2477 u16 16) u47 47) u64 64),(R Z6230 u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64),(R (R (R Z2477 u16 16) u47 47) u64 64)⟩,⟨Z3412,(R Z7417 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R u68 Z1002 68),(R Z4933 u79 79),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),(R Z5493 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,Z6594,Z2677,Z2677⟩,⟨Z3620,Z7619,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R Z7659 u64 64),(R u65 Z22 65)⟩,⟨(R u117 Z1067 117),(R (R (R Z4963 u79 79) u91 91) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1907 117),Z5535,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2741 117),Z6740,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R Z7851 u64 64),(R u65 Z219 65)⟩,⟨(R u32 Z1196 32),(R Z5096 u91 91),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2056,Z5719,Z2056,Z2056⟩,⟨Z2906,(R Z6991 u64 64),Z2906,Z2906⟩⟩,⟨⟨Z464,(R Z4255 u91 91),Z464,Z464⟩,⟨Z1410,Z5231,Z1410,Z1410⟩,⟨Z2259,Z5962,Z2259,Z2259⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z7194 u16 16),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4579 u106 106) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5397,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2500,Z6358,Z2500,Z2500⟩,⟨Z3467,(R (R Z7449 u16 16) u30 30),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,Z7703,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1110,(R (R Z4999 u79 79) u124 124),Z1110,Z1110⟩,⟨Z1948,Z5571,Z1948,Z1948⟩,⟨(R u126 (R u117 Z2781 117) 126),(R Z6791 u16 16),(R u126 (R u117 Z2781 117) 126),(R u126 (R u117 Z2781 117) 126)⟩⟩,⟨⟨Z290,(R (R Z4064 u79 79) u91 91),Z290,Z290⟩,⟨(R u57 Z1242 57),Z5131,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5756 u106 106),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2934 121),(R Z7073 u16 16),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),(R Z4304 u124 124),(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1476,(R Z5307 u124 124),Z1476,Z1476⟩,⟨(R u111 (R u109 Z2334 109) 111),(R Z6042 u16 16),(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨(R u111 Z3254 111),(R Z7286 u64 64),(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z914,Z4676,Z914,Z914⟩,⟨Z1750,(R Z5424 u91 91),Z1750,Z1750⟩,⟨Z2600,Z6450,Z2600,Z2600⟩,⟨Z3533,(R (R Z7473 u16 16) u64 64),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3778,(R Z7743 u30 30),(R u4 Z153 4)⟩,⟨Z1134,(R Z5038 u79 79),Z1134,Z1134⟩,⟨Z1970,(R Z5663 u106 106),Z1970,Z1970⟩,⟨(R u53 Z2819 53),Z6848,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4126,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1316,(R Z5162 u124 124),Z1316,Z1316⟩,⟨Z2162,(R (R Z5783 u106 106) u124 124),Z2162,Z2162⟩,⟨(R u126 (R u121 Z2979 121) 126),Z7109,(R u126 (R u121 Z2979 121) 126),(R u126 (R u121 Z2979 121) 126)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4366 u91 91),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1554 32),Z5333,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u111 Z2432 111),Z6154,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3351,(R (R Z7361 u30 30) u64 64),Z3351,Z3351⟩⟩,⟨⟨Z970,(R Z4909 u79 79),Z970,Z970⟩,⟨Z1808,(R (R Z5468 u91 91) u106 106),Z1808,Z1808⟩,⟨Z2649,Z6513,Z2649,Z2649⟩,⟨Z3589,(R Z7512 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3828,(R Z7807 u64 64),(R u68 Z170 68)⟩,⟨Z1166,Z5067,Z1166,Z1166⟩,⟨Z2009,Z5692,Z2009,Z2009⟩,⟨(R Z2880 u64 64),(R Z6931 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4194 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1343,(R Z5193 u91 91),Z1343,Z1343⟩,⟨(R u111 Z2228 111),Z5842,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7139,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4496,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1570,Z5366,Z1570,Z1570⟩,⟨(R u111 Z2481 111),Z6286,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3418,(R (R Z7424 u16 16) u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u68 Z1010 68),(R Z4938 u79 79),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1838 4),(R Z5498 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R Z2714 u124 124),Z6622,(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3637,(R Z7633 u30 30),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7677 u64 64),(R u65 Z26 65)⟩,⟨Z1077,(R Z4970 u79 79),Z1077,Z1077⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5544 u106 106),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u117 Z2747 117),(R Z6764 u16 16),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u14 Z243 14),Z3881,(R u14 Z243 14),(R u14 Z243 14)⟩,⟨Z1205,(R Z5101 u91 91),Z1205,Z1205⟩,⟨Z2066,Z5724,Z2066,Z2066⟩,⟨Z2910,(R Z7021 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R Z490 u106 106),Z4272,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5249,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2268,Z5978,Z2268,Z2268⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z7198 u16 16),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R u65 Z854 65),Z4604,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1689 65),Z5402,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6378,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3493,(R Z7455 u16 16),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3727,(R Z7711 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1116,(R (R Z5009 u79 79) u124 124),Z1116,Z1116⟩,⟨Z1954,Z5576,Z1954,Z1954⟩,⟨(R u117 Z2785 117),Z6818,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z301,(R Z4080 u79 79),Z301,Z301⟩,⟨(R u121 Z1268 121),Z5137,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5768 u106 106),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2942 121),(R Z7077 u16 16),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4322 u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1487,(R Z5315 u91 91),Z1487,Z1487⟩,⟨Z2348,Z6078,Z2348,Z2348⟩,⟨(R u126 Z3292 126),(R (R Z7297 u16 16) u30 30),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z924,Z4691,Z924,Z924⟩,⟨(R Z1763 u106 106),(R (R Z5444 u91 91) u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2607,Z6466,Z2607,Z2607⟩,⟨Z3543,(R Z7479 u16 16),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3784,(R (R Z7758 u30 30) u64 64),(R u4 Z157 4)⟩,⟨Z1151,(R Z5043 u79 79),Z1151,Z1151⟩,⟨Z1974,(R Z5668 u106 106),Z1974,Z1974⟩,⟨(R u117 Z2833 117),(R Z6873 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4134,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1325,(R Z5175 u124 124),Z1325,Z1325⟩,⟨Z2199,Z5798,Z2199,Z2199⟩,⟨(R u57 Z3001 57),Z7120,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u14 Z602 14),Z4386,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u32 Z1558 32),(R Z5337 u124 124),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6178,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨Z3357,(R Z7391 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z980 4),(R Z4917 u79 79),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1816,(R Z5474 u91 91),Z1816,Z1816⟩,⟨Z2662,Z6518,Z2662,Z2662⟩,⟨Z3595,(R (R Z7530 u30 30) u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3835,(R Z7814 u64 64),(R u68 Z174 68)⟩,⟨Z1176,(R Z5073 u91 91),Z1176,Z1176⟩,⟨(R u111 Z2014 111),Z5697,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2885 u64 64),(R Z6938 u16 16),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4226,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,Z5201,Z1358,Z1358⟩,⟨(R u111 Z2234 111),(R Z5847 u124 124),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3075 u64 64),(R Z7151 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z722,Z4520,Z722,Z722⟩,⟨Z1594,(R Z5373 u106 106),Z1594,Z1594⟩,⟨(R u111 Z2485 111),(R Z6306 u16 16),(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3425,(R Z7430 u16 16),Z3425,Z3425⟩⟩,⟨⟨(R u68 Z1016 68),(R Z4945 u79 79),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1854 68),(R (R Z5503 u91 91) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2718 u124 124),Z6654,(R Z2718 u124 124),(R Z2718 u124 124)⟩,⟨Z3647,Z7641,Z3647,Z3647⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30155 ok30155)
