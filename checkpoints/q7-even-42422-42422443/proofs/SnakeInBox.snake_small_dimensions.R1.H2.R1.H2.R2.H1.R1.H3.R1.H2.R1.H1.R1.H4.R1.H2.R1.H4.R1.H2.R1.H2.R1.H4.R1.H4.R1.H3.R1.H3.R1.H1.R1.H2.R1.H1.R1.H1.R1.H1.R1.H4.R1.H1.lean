import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33993 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 16845946950) (lf 90117)) (node (lf 56628540203047) (lf 954876376337989637) (lf 990899680899006496) (lf 56628540203047)) (node (lf 1712209) (lf 1035926877187244078) (lf 1712209) (lf 1712209)) (node (lf 892971) (lf 8486529207877977800782) (lf 892971) (lf 892971))) (node (node (lf 1253521) (lf 3285391) (lf 999895883695128588) (lf 1253521)) (node (lf 3959873587) (lf 1135032459349426276) (lf 999900284157624368) (lf 3959873587)) (node (lf 119311307415701) (lf 1035926877187260468) (lf 119311307415701) (lf 119311307415701)) (node (lf 132506789224625) (lf 8486529217773582450784) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3422724115) (lf 98965106622508) (lf 999881590580625428) (lf 3422724115)) (node (lf 1515697) (lf 954876376337989660) (lf 14899937368) (lf 1515697)) (node (lf 136904298930389) (lf 123151745237046) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986798647) (lf 1022418280415428628) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270030489893355530) (lf 1116991672560844852) (lf 12617695254) (lf 1270030489893355530)) (node (lf 15638012103) (lf 963869282075574316) (lf 15638012103) (lf 15638012103)) (node (lf 134705812644005) (lf 1135023662652096570) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244301) (lf 138001327095844) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3391821) (lf 16846094424) (lf 1204359)) (node (lf 7046766629) (lf 1026937269984591877) (lf 1044957170078908448) (lf 7046766629)) (node (lf 123709085573325) (lf 123151745237038) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859787) (lf 8855446078252865290324) (lf 1859787) (lf 1859787))) (node (node (lf 11476787339) (lf 3424633) (lf 999917873928011788) (lf 11476787339)) (node (lf 103915996995749) (lf 3624239132) (lf 118759067680816) (lf 103915996995749)) (node (lf 47834326425623) (lf 8486421107193269551156) (lf 47834326425623) (lf 47834326425623)) (node (lf 679987) (lf 1080990362862747750) (lf 679987) (lf 679987))) (node (node (lf 29139004497941) (lf 126452763508780) (lf 87970862596116) (lf 29139004497941)) (node (lf 8338874188302428700867) (lf 14362001436) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1135030266232471756) (lf 116556688949302) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 136905641238745) (lf 1022408384944848918) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1826977) (lf 1105974) (lf 999889287564787738) (lf 1826977)) (node (lf 44535388872717) (lf 123151745237036) (lf 44535388872717) (lf 44535388872717)) (node (lf 135805324288167) (lf 1080989262411497530) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277079) (lf 1044959919260631078) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1351813) (lf 3473751) (lf 5903624713299868942348) (lf 1351813)) (node (lf 3959791659) (lf 1117010364392734806) (lf 8560118002699601379364) (lf 3959791659)) (node (lf 8265082710607389065360) (lf 116556688949294) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7315497005) (lf 131955757547606) (lf 7315497005) (lf 7315497005))) (node (node (lf 112159850864772) (lf 3473791) (lf 6493974567954688507918) (lf 112159850864772)) (node (lf 30239992635415) (lf 126450682675228) (lf 14899675192) (lf 30239992635415)) (node (lf 122609976533143) (lf 8855392017465150701620) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 1022425976460066828) (lf 1728691) (lf 1728691))) (node (node (lf 10256777027746147745798) (lf 1089582) (lf 120958896734228) (lf 10256777027746147745798)) (node (lf 8412670172896167501956) (lf 1080987063388209180) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1585320401054597152) (lf 1035951066443415606) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 1711436586065756268) (lf 138001327013914) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10625756950164750401552) (lf 112159112134714) (lf 118757591285786) (lf 10625756950164750401552)) (node (lf 130306155323533) (lf 1035944469373550636) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129454243881) (lf 8486466156383682871372) (lf 62129454243881) (lf 62129454243881)) (node (lf 3260711) (lf 124807187726392) (lf 3260711) (lf 3260711)))) (node (node (node (lf 335877) (lf 3457381) (lf 990876589812301836) (lf 335877)) (node (lf 1450033) (lf 16912539772) (lf 8560081975002093977638) (lf 1450033)) (node (lf 48933972369429) (lf 1135032458745249838) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735087) (lf 15033417824) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 117656804573212) (lf 101164599672846) (lf 3288604689)) (node (lf 12416622745) (lf 126450682740764) (lf 114362363281476) (lf 12416622745)) (node (lf 66526963769417) (lf 8855464075059188760628) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712114357) (lf 1022413881966198798) (lf 16712114357) (lf 16712114357))) (node (node (lf 5972959257) (lf 918833289090400308) (lf 6493947550754970746902) (lf 5972959257)) (node (lf 8486466157489772093574) (lf 138546921832476) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1013430876934635680) (lf 927853678659469370) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 1720444884832141422) (lf 138001327063072) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 12013854883) (lf 136348368306234) (lf 6789194540624220913696) (lf 12013854883)) (node (lf 114912858300559) (lf 1080989262411497516) (lf 114912858300559) (lf 114912858300559)) (node (lf 136905372803301) (lf 1117004866230616140) (lf 136905372803301) (lf 136905372803301)) (node (lf 3391797) (lf 127558584074344) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 1044959922079203408) (lf 548871)) (node (lf 92370185240710) (lf 1008919575289135182) (lf 7674737335355692335136) (lf 92370185240710)) (node (lf 62127843434569) (lf 112155286749230) (lf 62127843434569) (lf 62127843434569)) (node (lf 811051) (lf 1080977168723214414) (lf 811051) (lf 811051))) (node (node (lf 1646745) (lf 3457393) (lf 882808890453426188) (lf 1646745)) (node (lf 12148170899) (lf 1135033558861054054) (lf 122058408591408) (lf 12148170899)) (node (lf 134704470204565) (lf 918833285130829876) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919390896) (lf 1035951068054077536) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 112155286667269) (lf 846761402273316884) (lf 10134659219)) (node (lf 12685090977) (lf 1026933971449659420) (lf 15571058792) (lf 12685090977)) (node (lf 136904298930377) (lf 13690830902) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577781975) (lf 1022431474555158548) (lf 16577781975) (lf 16577781975))) (node (node (lf 15944730714125) (lf 98964502642695) (lf 108861718052886) (lf 15944730714125)) (node (lf 14564335817) (lf 1116991671687872556) (lf 14564335817) (lf 14564335817)) (node (lf 9003074085041039229092) (lf 1117010363385823290) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244303) (lf 124809469263908) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3359055) (lf 2056412) (lf 1335435)) (node (lf 11342766245) (lf 1080980467727859796) (lf 846768000416923684) (lf 11342766245)) (node (lf 132505178595529) (lf 13690830894) (lf 132505178595529) (lf 132505178595529)) (node (lf 1663147) (lf 9298185950421209350228) (lf 1663147) (lf 1663147))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 1044957168736731148) (lf 7453250302387237781643)) (node (lf 101716973625493) (lf 116553870049308) (lf 127555160834096) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 7822347327737772490804) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2007267) (lf 9298276037806919712880) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 9060728876) (lf 6789149498030877360148) (lf 83418980732527781374738436)) (node (lf 55531042086981) (lf 1117010363385823260) (lf 55531042086981) (lf 55531042086981)) (node (lf 138553297895628) (lf 1035945568885194806) (lf 138553297895628) (lf 138553297895628)) (node (lf 1121531563521933528) (lf 1022431474689376278) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269903) (lf 126452897726518) (lf 91269800181786) (lf 1269903)) (node (lf 12249124497688531386380) (lf 8456192044) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 131407143297191) (lf 131949851967546) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195163) (lf 124807187660848) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3277145) (lf 7231790286609372577804) (lf 319495)) (node (lf 11476942986) (lf 15301640199) (lf 7674728330355460833316) (lf 11476942986)) (node (lf 8855446076609772716176) (lf 15301640238) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16980484325) (lf 8486511197877514797142) (lf 16980484325) (lf 16980484325))) (node (node (lf 81605370723237347941498886) (lf 138547525812229) (lf 990879888481452046) (lf 81605370723237347941498886)) (node (lf 1515577) (lf 918833285130780700) (lf 13960183888) (lf 1515577)) (node (lf 9076798002144061571222) (lf 123157382692916) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131109) (lf 124809469067276) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429659287) (lf 125353251864622) (lf 107762072190996) (lf 14429659287)) (node (lf 56630687948871) (lf 1035953265466703900) (lf 56630687948871) (lf 56630687948871)) (node (lf 123710025179345) (lf 1035953265466703926) (lf 123710025179345) (lf 123710025179345)) (node (lf 1711436586065756268) (lf 124809334964250) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1319065) (lf 475141) (lf 127553684439066) (lf 1319065)) (node (lf 8117504253868195217548) (lf 14362001452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66527500738633) (lf 131955086458956) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457325) (lf 1022435875017654328) (lf 3457325) (lf 3457325)))) (node (node (node (lf 335897) (lf 3408231) (lf 7674566187574735667212) (lf 335897)) (node (lf 62125695688745) (lf 1106046) (lf 101166210285606) (lf 62125695688745)) (node (lf 12544308436063486623764) (lf 126452293746734) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 16040911055) (lf 138553766936676) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879456911) (lf 125353251864604) (lf 107761669537806) (lf 11879456911)) (node (lf 16711622825) (lf 116553870163996) (lf 8560226107782356140102) (lf 16711622825)) (node (lf 103972048137830297584074776) (lf 9150620987438333214772) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16443547861) (lf 1022435872199081998) (lf 16443547861) (lf 16443547861))) (node (node (lf 12416393367) (lf 954862082686615557) (lf 999887088273063958) (lf 12416393367)) (node (lf 5436416071) (lf 116553870065708) (lf 5436416071) (lf 5436416071)) (node (lf 811043) (lf 1026932871938015290) (lf 811043) (lf 811043)) (node (lf 3416479) (lf 1022431475360464928) (lf 3416479) (lf 3416479))) (node (node (lf 55528357437477) (lf 954875280114745420) (lf 999895885037305888) (lf 55528357437477)) (node (lf 131406606508239) (lf 1135033558256893996) (lf 131406606508239) (lf 131406606508239)) (node (lf 136904835899561) (lf 9298113889528636407886) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522869) (lf 2056380) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3260741) (lf 16846028880) (lf 286739)) (node (lf 126455045701766) (lf 113258154016773) (lf 108862389141536) (lf 126455045701766)) (node (lf 62128917192781) (lf 126450682740782) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941731) (lf 963886876946251860) (lf 1941731) (lf 1941731))) (node (node (lf 1006739467) (lf 3391859) (lf 7674728317161321299980) (lf 1006739467)) (node (lf 11363446580124630417428) (lf 1135039056419192944) (lf 8560172052492199690288) (lf 11363446580124630417428)) (node (lf 9002984002601856041108) (lf 1008905279020417076) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 958563) (lf 9298194966416557129828) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 116557292929068) (lf 84672327663636) (lf 10403111059)) (node (lf 1597507) (lf 1135020364117164060) (lf 1597507) (lf 1597507)) (node (lf 9150593986187843240088) (lf 112158642372662) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 66527500640313) (lf 138003608666132) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 10805797007) (lf 112159246352438) (lf 14765178902) (lf 10805797007)) (node (lf 5302231115) (lf 117653515976748) (lf 5302231115) (lf 5302231115)) (node (lf 1892455) (lf 16107044922) (lf 1892455) (lf 1892455)) (node (lf 3178773) (lf 1022413883576811558) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597603) (lf 3244369) (lf 15571116136) (lf 1597603)) (node (lf 11879653541) (lf 14362001413) (lf 6789194542823244169252) (lf 11879653541)) (node (lf 123709085556937) (lf 1008919572671741998) (lf 123709085556937) (lf 123709085556937)) (node (lf 8389533805) (lf 9298194957620464107604) (lf 8389533805) (lf 8389533805))) (node (node (lf 80999653353768227677749252) (lf 3441021) (lf 999880490666328078) (lf 80999653353768227677749252)) (node (lf 134702322458773) (lf 136347495268380) (lf 999907981276004408) (lf 134702322458773)) (node (lf 135804653084887) (lf 8855364995867386429492) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023651) (lf 1022399588180606988) (lf 2023651) (lf 2023651))) (node (node (lf 117110136316053) (lf 3892690949) (lf 6789194534027151147028) (lf 117110136316053)) (node (lf 97926681115943860034904068) (lf 15301640220) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15101321423) (lf 117656200593462) (lf 15101321423) (lf 15101321423)) (node (lf 1121531562716496056) (lf 124809469149206) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14966513807) (lf 136348368306230) (lf 999900282681229338) (lf 14966513807)) (node (lf 114912724082829) (lf 13690830892) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076843046387410583718) (lf 7896134317226884448332) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3178785) (lf 138003474677808) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1368199) (lf 3408225) (lf 81373255860236) (lf 1368199)) (node (lf 11068532859376786292772) (lf 16107044869) (lf 999907979933827108) (lf 11068532859376786292772)) (node (lf 5704933395) (lf 16912449582) (lf 5704933395) (lf 5704933395)) (node (lf 7584211047) (lf 9150621006130030886998) (lf 7584211047) (lf 7584211047))) (node (node (lf 1187857) (lf 98965106622492) (lf 90169483231246) (lf 1187857)) (node (lf 66524279136297) (lf 1008905279020367900) (lf 1802428) (lf 66524279136297)) (node (lf 1777753) (lf 136351522422836) (lf 1777753) (lf 1777753)) (node (lf 8389566549) (lf 16845471756) (lf 8389566549) (lf 8389566549))) (node (node (lf 1677910037) (lf 136348368306222) (lf 114359142055956) (lf 1677910037)) (node (lf 98531217821735768226848774) (lf 1080990361923141660) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 125352782102582) (lf 123709890961569) (lf 123709890961569)) (node (lf 1139548161054703836) (lf 16845586458) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1843361) (lf 123151745236997) (lf 846766900636844064) (lf 1843361)) (node (lf 8707854109071898083468) (lf 15301640236) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 108807751488355205353373736) (lf 8412724216084984234060) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3440943) (lf 138003608961080) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187975) (lf 3178857) (lf 846766899294666764) (lf 1187975)) (node (lf 11216124826914795094032) (lf 1117015860944044039) (lf 114360350015526) (lf 11216124826914795094032)) (node (lf 119311307530437) (lf 136347898544174) (lf 119311307530437) (lf 119311307530437)) (node (lf 62129454063665) (lf 138553901154406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940557) (lf 136347495137287) (lf 114358739402766) (lf 14026940557)) (node (lf 1414197357163462682) (lf 138546787074076) (lf 14899789894) (lf 1414197357163462682)) (node (lf 136903762043093) (lf 9298239976024551850036) (lf 136903762043093) (lf 136903762043093)) (node (lf 8523817079) (lf 1044959917650018318) (lf 8523817079) (lf 8523817079))) (node (node (lf 14563877013) (lf 12080021511) (lf 7305658333195195957270) (lf 14563877013)) (node (lf 5973286981) (lf 126450682675244) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 963883575726948410) (lf 1859747) (lf 1859747)) (node (lf 3383707) (lf 138003608764448) (lf 3383707) (lf 3383707))) (node (node (lf 88255274414891845003001860) (lf 13690830855) (lf 999900283083882528) (lf 88255274414891845003001860)) (node (lf 131406606491847) (lf 138546921832492) (lf 131406606491847) (lf 131406606491847)) (node (lf 9150666052579048063144) (lf 9150548944137946316878) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3522871) (lf 15235317828) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 122060287205464) (lf 1204357)) (node (lf 3825541159) (lf 14227767303) (lf 114359947362336) (lf 3825541159)) (node (lf 101553310987325458780586000) (lf 8456159278) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958115) (lf 131955623329876) (lf 1958115) (lf 1958115))) (node (node (lf 10403029131) (lf 3539315) (lf 999907978323214348) (lf 10403029131)) (node (lf 11363716796102272647188) (lf 1135043454599921784) (lf 108863462883376) (lf 11363716796102272647188)) (node (lf 48934106587207) (lf 7600977391653600460852) (lf 48934106587207) (lf 48934106587207)) (node (lf 974931) (lf 9298276031209849946212) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 1105964) (lf 846764700808249364) (lf 14161240211)) (node (lf 13624713411) (lf 1008922871206674460) (lf 13624713411) (lf 13624713411)) (node (lf 123709890928845) (lf 113258154016822) (lf 123709890928845) (lf 123709890928845)) (node (lf 113643491687329514818043960) (lf 16845537300) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1319063) (lf 117656670355510) (lf 846764701210902554) (lf 1319063)) (node (lf 927853687049044106) (lf 8456159276) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 108203214782563297027211302) (lf 1026943867054456890) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3326229) (lf 1022431475763118118) (lf 3326229) (lf 3326229)))) (node (node (node (lf 303109) (lf 3391829) (lf 7674485122781442850828) (lf 303109)) (node (lf 15637815465) (lf 1026938371845161046) (lf 8560081973902582349860) (lf 15637815465)) (node (lf 132505178579089) (lf 1008922871206674478) (lf 132505178579089) (lf 132505178579089)) (node (lf 7315693645) (lf 1117009264277127252) (lf 7315693645) (lf 7315693645))) (node (node (lf 112709673787531) (lf 3359103) (lf 82472901722126) (lf 112709673787531)) (node (lf 9002839869819446395028) (lf 116553870065692) (lf 118759604551736) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 116560312827956) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056403) (lf 1022408384273760268) (lf 2056403) (lf 2056403))) (node (node (lf 954862087049461892) (lf 116557158711342) (lf 990893083023835156) (lf 954862087049461892)) (node (lf 7822338331541218279556) (lf 16912449564) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332287299617) (lf 16643981366) (lf 53332287299617) (lf 53332287299617)) (node (lf 1040507) (lf 16845553686) (lf 1040507) (lf 1040507))) (node (node (lf 1318945) (lf 8926511158) (lf 12617728026) (lf 1318945)) (node (lf 130306155323589) (lf 13825065004) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500755045) (lf 7896161338824648720460) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326241) (lf 11811971120) (lf 3326241) (lf 3326241)))) (node (node (node (lf 204807) (lf 3514795) (lf 6493947545257412608012) (lf 204807)) (node (lf 26941189316623) (lf 16643981317) (lf 118758262374436) (lf 26941189316623)) (node (lf 14430134467) (lf 1080987063388209198) (lf 14430134467) (lf 14430134467)) (node (lf 8523735143) (lf 126458870415456) (lf 8523735143) (lf 8523735143))) (node (node (lf 5435957263) (lf 112155286536197) (lf 7969786151448175050766) (lf 5435957263)) (node (lf 94300641405253634983526424) (lf 3892756508) (lf 8560181070686570725444) (lf 94300641405253634983526424)) (node (lf 66526963769431) (lf 8855446060660679245876) (lf 66526963769431) (lf 66526963769431)) (node (lf 7852433461) (lf 1022405085873045518) (lf 7852433461) (lf 7852433461))) (node (node (lf 2214797333) (lf 98959939239941) (lf 1044957169273602068) (lf 2214797333)) (node (lf 127008023109831) (lf 1117024657037197340) (lf 127008023109831) (lf 127008023109831)) (node (lf 8302034753247350751392) (lf 131949851967542) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1720444884832141422) (lf 1022413883174158368) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11208532131) (lf 126452763508794) (lf 6789149504627947126816) (lf 11208532131)) (node (lf 12322920481182758551622) (lf 16912449580) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132506789404873) (lf 8855473095452583051340) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244337) (lf 138002669469776) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1187973) (lf 3359083) (lf 990883186882166796) (lf 1187973)) (node (lf 131953274978448) (lf 1080989262411497479) (lf 14899527718) (lf 131953274978448)) (node (lf 121510599237829) (lf 954862082686631988) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192074449) (lf 16107159664) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7674638256168252850316) (lf 9060728860) (lf 14899331086) (lf 7674638256168252850316)) (node (lf 16912982196) (lf 1008918473160097820) (lf 14765654096) (lf 16912982196)) (node (lf 123709622509721) (lf 1135006070600597556) (lf 123709622509721) (lf 123709622509721)) (node (lf 8523800679) (lf 1022401787740766228) (lf 8523800679) (lf 8523800679))) (node (node (lf 7969822190145161576596) (lf 1026919677798285319) (lf 96767089967126) (lf 7969822190145161576596)) (node (lf 7047159881) (lf 8456093740) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 113258154016826) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260681) (lf 1022408385884373028) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 1035940073407561804) (lf 12617777184) (lf 8412526037914533249156)) (node (lf 8781587041621250719886) (lf 963869282075574318) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9150666052578913616040) (lf 136353267253326) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3277113) (lf 124809335324742) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 548869) (lf 3473723) (lf 1022435876628267088) (lf 548869)) (node (lf 88858040197222780681601030) (lf 963883579015348302) (lf 999906880153747488) (lf 88858040197222780681601030)) (node (lf 53331750412365) (lf 1080962874132037678) (lf 53331750412365) (lf 53331750412365)) (node (lf 909411) (lf 9150611994532729618510) (lf 909411) (lf 909411))) (node (node (lf 1384593) (lf 3375473) (lf 96766418878476) (lf 1384593)) (node (lf 3691405347) (lf 125352782102535) (lf 8560118009296671146032) (lf 3691405347)) (node (lf 134704738771093) (lf 1080962874132054068) (lf 134704738771093) (lf 134704738771093)) (node (lf 1085498367919587536) (lf 8855464099248444571744) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5570207763) (lf 8925921324) (lf 82473304375316) (lf 5570207763)) (node (lf 1515681) (lf 963883575726948380) (lf 127557845188696) (lf 1515681)) (node (lf 123709622493337) (lf 138546787074102) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986667575) (lf 124807187431444) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403070090) (lf 1116991671687872519) (lf 999906879482658838) (lf 10403070090)) (node (lf 14027399365) (lf 12080021548) (lf 14027399365) (lf 14027399365)) (node (lf 128108474179749) (lf 116556688949306) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260685) (lf 1022425978070679588) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3440973) (lf 127558584336488) (lf 1335431)) (node (lf 3825606697) (lf 1026937272199315540) (lf 14899478560) (lf 3825606697)) (node (lf 132505178595533) (lf 138546787074094) (lf 132505178595533) (lf 132505178595533)) (node (lf 1859755) (lf 8486529211176512684116) (lf 1859755) (lf 1859755))) (node (node (lf 13624270987) (lf 3449251) (lf 118756651761676) (lf 13624270987)) (node (lf 103915996995733) (lf 3892674588) (lf 122060556075056) (lf 103915996995733)) (node (lf 12618104419557713788998) (lf 8855355988668131672116) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 111830139851395718072385586) (lf 9298276032309361573990) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46731190542357) (lf 136348368306220) (lf 6125057704176870785044) (lf 46731190542357)) (node (lf 1613893) (lf 1008923970718318620) (lf 1613893) (lf 1613893)) (node (lf 123160135106764) (lf 14362001462) (lf 123160135106764) (lf 123160135106764)) (node (lf 136905641238713) (lf 1022418280549646358) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403111055) (lf 123154362794038) (lf 90170288537626) (lf 10403111055)) (node (lf 59928820162573) (lf 131948912001068) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608413863) (lf 1135032458745249850) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293463) (lf 15235072038) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1613957) (lf 3178841) (lf 6051198665889813790732) (lf 1613957)) (node (lf 3959808043) (lf 15033171973) (lf 120958896865316) (lf 3959808043)) (node (lf 8855378520966094717072) (lf 14362001454) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175177957) (lf 136353804124246) (lf 16175177957) (lf 16175177957))) (node (node (lf 1171471) (lf 3539327) (lf 6789122473134578204686) (lf 1171471)) (node (lf 11437512781245968695334) (lf 8456093724) (lf 13154877508) (lf 11437512781245968695334)) (node (lf 135804116066455) (lf 954862085505450036) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056518695862450) (lf 1022431474018287628) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517546404981246148614) (lf 376839) (lf 122058408362004) (lf 84023517546404981246148614)) (node (lf 1630279) (lf 1117015860944044060) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 1080987063388209206) (lf 123710025212121) (lf 123710025212121)) (node (lf 1711436586065756268) (lf 1022425977399590938) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1297089471455658008) (lf 112155286781959) (lf 122060555894810) (lf 1297089471455658008)) (node (lf 121509793800333) (lf 1080980466318344236) (lf 121509793800333) (lf 121509793800333)) (node (lf 66527500754985) (lf 8855401037858544992332) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309863) (lf 1022424879901212728) (lf 3309863) (lf 3309863)))) (node (node (node (lf 598021) (lf 3506533) (lf 84671790792716) (lf 598021)) (node (lf 26941189365801) (lf 1032197) (lf 96768163708966) (lf 26941189365801)) (node (lf 48933972254741) (lf 125352782102574) (lf 48933972254741) (lf 48933972254741)) (node (lf 7449731119) (lf 126459138850916) (lf 7449731119) (lf 7449731119))) (node (node (lf 5436088337) (lf 229381) (lf 12617629710) (lf 5436088337)) (node (lf 16711622837) (lf 138546787041308) (lf 14765555780) (lf 16711622837)) (node (lf 66526963769369) (lf 9150611980239078457396) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980549861) (lf 1022418280012775438) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155865) (lf 927840484519739397) (lf 84672461881366) (lf 5973155865)) (node (lf 8486466157489704943750) (lf 98959536537644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 827491) (lf 954875276826345530) (lf 827491) (lf 827491)) (node (lf 3162371) (lf 1022424878290599968) (lf 3162371) (lf 3162371))) (node (node (lf 8338730055520019054755) (lf 138547391594554) (lf 7674638256163890004000) (lf 8338730055520019054755)) (node (lf 122609573945543) (lf 125352782102572) (lf 122609573945543) (lf 122609573945543)) (node (lf 132506789388489) (lf 1135019264740130892) (lf 132506789388489) (lf 132506789388489)) (node (lf 3424565) (lf 1540195) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 13959454800) (lf 155659)) (node (lf 1035920284480454790) (lf 1026933971449659397) (lf 990900780410650656) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 116553870131246) (lf 62128917192783) (lf 62128917192783)) (node (lf 614443) (lf 1117005965742243918) (lf 614443) (lf 614443))) (node (node (lf 1646761) (lf 3482023) (lf 120958896668684) (lf 1646761)) (node (lf 98968060313746) (lf 1135033558995271782) (lf 12617908272) (lf 98968060313746)) (node (lf 9003002018649834406084) (lf 927840484519788596) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367650955440) (lf 1080987064327864416) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10403094675) (lf 112159112134700) (lf 7674539170375017906196) (lf 10403094675)) (node (lf 12685025441) (lf 1035941170838618140) (lf 15571075176) (lf 12685025441)) (node (lf 136904298930329) (lf 1008918473160097846) (lf 136904298930329) (lf 136904298930329)) (node (lf 136356019618006) (lf 1022435872601735188) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 18143888187405) (lf 8925954102) (lf 114359276273686) (lf 18143888187405)) (node (lf 15638077641) (lf 98964502642732) (lf 15638077641) (lf 15638077641)) (node (lf 8707908163813707907236) (lf 15033172026) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3260687) (lf 1044959919126413348) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3440975) (lf 127558584352872) (lf 1597579)) (node (lf 11879653543) (lf 1117009264746889300) (lf 7305658340891777351716) (lf 11879653543)) (node (lf 132506252353743) (lf 1008918473160097838) (lf 132506252353743) (lf 132506252353743)) (node (lf 9224444023323630321834) (lf 1026937271729553492) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155085) (lf 3375485) (lf 14899314700) (lf 1155085)) (node (lf 134702591025317) (lf 360476) (lf 120958897029176) (lf 134702591025317)) (node (lf 122610110882003) (lf 113261777895476) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 1135039055949430896) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 98964972404782) (lf 990883187419037716) (lf 83418980840614172431630340)) (node (lf 97926090784102505085681668) (lf 1135024762163740700) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1135030266232471756) (lf 1080981565829988406) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 1121531563521933496) (lf 1022435872735952918) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14966546575) (lf 131948911968261) (lf 7674638252865355120666) (lf 14966546575)) (node (lf 12249124496039062568972) (lf 927853678659469356) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 135805189808295) (lf 1135043453861691450) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375389) (lf 1022425978875985968) (lf 3375389) (lf 3375389)))) (node (node (node (lf 581639) (lf 3342681) (lf 7674512144379207122956) (lf 581639)) (node (lf 26941055131661) (lf 15301927012) (lf 7969876235535350530084) (lf 26941055131661)) (node (lf 1728595) (lf 15435874350) (lf 1728595) (lf 1728595)) (node (lf 15906676941) (lf 8486529212276024311894) (lf 15906676941) (lf 15906676941))) (node (node (lf 13892722831) (lf 2953019397) (lf 999887087736193038) (lf 13892722831)) (node (lf 31339772813353) (lf 927840484519739420) (lf 120960776110168) (lf 31339772813353)) (node (lf 9076770979996205891734) (lf 125356405981236) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121131093) (lf 138003608600588) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642899) (lf 131948911902725) (lf 990900779605344276) (lf 14429642899)) (node (lf 98530627489893313900199942) (lf 1080989262411497500) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179297) (lf 1080989262411497526) (lf 123710025179297) (lf 123710025179297)) (node (lf 208915598835820) (lf 138003608715290) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 15100813465) (lf 1089594) (lf 6125057710773940551712) (lf 15100813465)) (node (lf 8707800064226900869260) (lf 1035945568885194796) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66527500738601) (lf 136353133035596) (lf 66527500738601) (lf 66527500738601)) (node (lf 3506477) (lf 124809335210040) (lf 3506477) (lf 3506477)))) (node (node (node (lf 598057) (lf 3424615) (lf 999887087601975308) (lf 598057)) (node (lf 62125695672361) (lf 1026943867054456837) (lf 12617826342) (lf 62125695672361)) (node (lf 12544308434414017740820) (lf 1135039055815114798) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 131957436235982) (lf 15301853284) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 14026940559) (lf 125353386082332) (lf 990900779202691086) (lf 14026940559)) (node (lf 16711622809) (lf 475164) (lf 114362497499206) (lf 16711622809)) (node (lf 103972048137830297449857048) (lf 9298194940028278063156) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 16443547829) (lf 124809334865934) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563877015) (lf 954862085975212084) (lf 87970996813846) (lf 14563877015)) (node (lf 5973286983) (lf 117653515911212) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 1080976068271767610) (lf 1876195) (lf 1876195)) (node (lf 3449251) (lf 1022435873407041568) (lf 3449251) (lf 3449251))) (node (node (lf 55528894341157) (lf 963882476215304197) (lf 96767761055776) (lf 55528894341157)) (node (lf 122609573945487) (lf 126452293746732) (lf 122609573945487) (lf 122609573945487)) (node (lf 136905372803273) (lf 954876379156611150) (lf 136905372803273) (lf 136905372803273)) (node (lf 3408183) (lf 1022425980218163268) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 124809335472216) (lf 548883)) (node (lf 1384489) (lf 113258154016775) (lf 7969930276531855818784) (lf 1384489)) (node (lf 53331750395921) (lf 131948911968302) (lf 53331750395921) (lf 53331750395921)) (node (lf 2056429) (lf 123159530176596) (lf 2056429) (lf 2056429))) (node (node (lf 1812045835) (lf 3424627) (lf 999906878811570188) (lf 1812045835)) (node (lf 11363716797751741530148) (lf 131949851967493) (lf 107763951239216) (lf 11363716797751741530148)) (node (lf 9003002017000365523092) (lf 1026919677798334516) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958547) (lf 1035953267077333092) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 117653515894791) (lf 6051252713483388846100) (lf 12013723795)) (node (lf 4765294659) (lf 113258154016796) (lf 4765294659) (lf 4765294659)) (node (lf 9150562459341049888920) (lf 963883575726948406) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 13872496543863466164312) (lf 1044959918052671508) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1319067) (lf 113258623778870) (lf 14899396630) (lf 1319067)) (node (lf 13893214411) (lf 442412) (lf 13893214411) (lf 13893214411)) (node (lf 57731273252903) (lf 16643981370) (lf 57731273252903) (lf 57731273252903)) (node (lf 3195157) (lf 1022418281623388198) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 5903597691702104670220) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1008923970718318599) (lf 7674638258362913259556) (lf 12416524453)) (node (lf 132505178579145) (lf 1135020364117164078) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584194637) (lf 1035944470984310868) (lf 7584194637) (lf 7584194637))) (node (node (lf 81000833945388945089052676) (lf 3473789) (lf 81373390077966) (lf 81000833945388945089052676)) (node (lf 6936804533563976614036) (lf 8456077340) (lf 108863999754296) (lf 6936804533563976614036)) (node (lf 122610110881943) (lf 9150512901047276126260) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023635) (lf 1022401787203895308) (lf 2023635) (lf 2023635))) (node (node (lf 810731505810817156) (lf 8925954094) (lf 7674638249566820237332) (lf 810731505810817156)) (node (lf 117111747289283) (lf 15435874332) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 15033172022) (lf 14967038159) (lf 14967038159)) (node (lf 1121530463204868280) (lf 138003608682518) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1826967) (lf 138547391594550) (lf 101165404979226) (lf 1826967)) (node (lf 121509793849541) (lf 1035940071326973996) (lf 121509793849541) (lf 121509793849541)) (node (lf 9076870067985174806694) (lf 113263388508236) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211553) (lf 124809469362224) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1630343) (lf 3440993) (lf 5903633720499123699724) (lf 1630343)) (node (lf 11068532859376786292748) (lf 16107217008) (lf 108862657576996) (lf 11068532859376786292748)) (node (lf 14430150867) (lf 1032238) (lf 14430150867) (lf 14430150867)) (node (lf 8523751535) (lf 1080981566769725526) (lf 8523751535) (lf 8523751535))) (node (node (lf 1140973581) (lf 9060139036) (lf 7305658328797149446158) (lf 1140973581)) (node (lf 66524279136281) (lf 1035926877187244060) (lf 1818812) (lf 66524279136281)) (node (lf 53332287348821) (lf 138550545711156) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389566517) (lf 1022398488803180558) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214797335) (lf 138547525812270) (lf 118757188632596) (lf 2214797335)) (node (lf 118211393167559) (lf 1117019159478976540) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890896033) (lf 1117019159478976566) (lf 123709890896033) (lf 123709890896033)) (node (lf 1139548161054703804) (lf 1022407286104293408) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 15100813465) (lf 123154362794042) (lf 7231862355198526914592) (lf 15100813465)) (node (lf 1695823) (lf 15435874348) (lf 1695823) (lf 1695823)) (node (lf 132506789404901) (lf 1008918475173527628) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457327) (lf 1044959920468590648) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3228009) (lf 7231862344203410636812) (lf 1253511)) (node (lf 11216124826914660876304) (lf 123154363039840) (lf 118758396592166) (lf 11216124826914660876304)) (node (lf 119311307530389) (lf 138546921832494) (lf 119311307530389) (lf 119311307530389)) (node (lf 13577312605488510992464) (lf 15436071014) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 11879587985) (lf 136348502523932) (lf 118756785979406) (lf 11879587985)) (node (lf 1414197357163397146) (lf 8456192028) (lf 127556637229126) (lf 1414197357163397146)) (node (lf 119311441764505) (lf 1080962875072053300) (lf 119311441764505) (lf 119311441764505)) (node (lf 8121147495) (lf 15234875406) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 12080701492) (lf 7231916392896497319958) (lf 12416458905)) (node (lf 7047028805) (lf 131948911902764) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 13825065018) (lf 1876069) (lf 1876069)) (node (lf 3178761) (lf 1044959918857977888) (lf 3178761) (lf 3178761))) (node (node (lf 125906229436579) (lf 13691314252) (lf 101165807632416) (lf 125906229436579)) (node (lf 122609439662223) (lf 918833285130780718) (lf 122609439662223) (lf 122609439662223)) (node (lf 8855486620552901755048) (lf 125358150811726) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3178809) (lf 16845930564) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1044959922616074328) (lf 1335429)) (node (lf 7046766631) (lf 14228185172) (lf 118757993938976) (lf 7046766631)) (node (lf 101553901283135817486237712) (lf 113254932627502) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2056431) (lf 136353669906516) (lf 2056431) (lf 2056431))) (node (node (lf 11476770955) (lf 3252619) (lf 108861046964236) (lf 11476770955)) (node (lf 103916265447603) (lf 138547525828732) (lf 990906279042613296) (lf 103916265447603)) (node (lf 48934106587159) (lf 112162266251316) (lf 48934106587159) (lf 48934106587159)) (node (lf 974899) (lf 1117018060370149476) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 123151745122309) (lf 7674566191972782178324) (lf 7748434236364146507923)) (node (lf 14161584323) (lf 1080980466318344220) (lf 14161584323) (lf 14161584323)) (node (lf 139103322218709) (lf 963886874261880886) (lf 139103322218709) (lf 139103322218709)) (node (lf 136905775456473) (lf 1022405086409916438) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966595735) (lf 117653515976711) (lf 7674566195271317061658) (lf 14966595735)) (node (lf 1679437) (lf 116553870164012) (lf 1679437) (lf 1679437)) (node (lf 135805726957799) (lf 1080987063388209210) (lf 135805726957799) (lf 135805726957799)) (node (lf 3162391) (lf 124809335062566) (lf 3162391) (lf 3162391)))) (node (node (node (lf 565253) (lf 3424597) (lf 990869992742436876) (lf 565253)) (node (lf 15637881001) (lf 1035945571099918422) (lf 96768029491236) (lf 15637881001)) (node (lf 132506252353737) (lf 1026937269984591918) (lf 132506252353737) (lf 132506252353737)) (node (lf 7315693613) (lf 1135023662786642004) (lf 7315693613) (lf 7315693613))) (node (node (lf 79174300680324) (lf 3383707) (lf 6789095451536813932558) (lf 79174300680324)) (node (lf 9002857884217955877012) (lf 376860) (lf 122060556140600) (lf 9002857884217955877012)) (node (lf 122609976631495) (lf 8265096207105371308084) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056371) (lf 1022418279878557708) (lf 2056371) (lf 2056371))) (node (node (lf 954862087250813060) (lf 117656670355502) (lf 999900282278576148) (lf 954862087250813060)) (node (lf 8412634141899923931268) (lf 1032220) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 193520556769360) (lf 16912449590) (lf 193520556769360) (lf 193520556769360)) (node (lf 1007675) (lf 1022405086678351898) (lf 1007675) (lf 1007675))) (node (node (lf 53328528777241) (lf 8456159239) (lf 108861986488346) (lf 53328528777241)) (node (lf 114912724033677) (lf 14227767340) (lf 114912724033677) (lf 114912724033677)) (node (lf 57731273498665) (lf 116561923440716) (lf 57731273498665) (lf 57731273498665)) (node (lf 3195173) (lf 15235153968) (lf 3195173) (lf 3195173)))) (node (node (node (lf 335879) (lf 3375461) (lf 6789095450437302304780) (lf 335879)) (node (lf 11142328842871013457958) (lf 16644087928) (lf 14765293604) (lf 11142328842871013457958)) (node (lf 14430134419) (lf 1135030259721961518) (lf 14430134419) (lf 14430134419)) (node (lf 7449927759) (lf 131956428636256) (lf 7449927759) (lf 7449927759))) (node (node (lf 2214731789) (lf 113258757996572) (lf 990888684574605326) (lf 2214731789)) (node (lf 11511308765289750265880) (lf 113254932594716) (lf 108864805060676) (lf 11511308765289750265880)) (node (lf 66526426882073) (lf 9298167918430513791028) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980582645) (lf 1130491476929937422) (lf 16980582645) (lf 16980582645))) (node (node (lf 3825410069) (lf 98964972453940) (lf 14899380244) (lf 3825410069)) (node (lf 7896134315035445444742) (lf 131949851967516) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1013431976714764448) (lf 1135043453861691446) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1720444884832141422) (lf 1022418281220735008) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 11476967587) (lf 131948912001029) (lf 7969741125347505913888) (lf 11476967587)) (node (lf 12322920481182758551566) (lf 1032236) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132506789404841) (lf 9150621000632472748108) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260721) (lf 138003206340696) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1253509) (lf 3391851) (lf 999890386136907788) (lf 1253509)) (node (lf 1466419) (lf 1117018059967332357) (lf 127554489745446) (lf 1466419)) (node (lf 134705007239381) (lf 12080037940) (lf 134705007239381) (lf 134705007239381)) (node (lf 132507192074417) (lf 138555109113976) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1204243) (lf 8925855788) (lf 127552879132686) (lf 1204243)) (node (lf 1548473) (lf 1026932871938015260) (lf 14899871824) (lf 1548473)) (node (lf 136903762043081) (lf 116553870164022) (lf 136903762043081) (lf 136903762043081)) (node (lf 8523800663) (lf 1022405086275698708) (lf 8523800663) (lf 8523800663))) (node (node (lf 1269787) (lf 1035926879268028468) (lf 7969822184643240591382) (lf 1269787)) (node (lf 13490512069) (lf 918833285130780716) (lf 13490512069) (lf 13490512069)) (node (lf 107598382910851810972958756) (lf 963886874261880890) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3293449) (lf 1022413883442593828) (lf 3293449) (lf 3293449))) (node (node (lf 1026919682161262724) (lf 1080976069681348684) (lf 7305793446681575456800) (lf 1026919682161262724)) (node (lf 8781650092566125297806) (lf 12080021550) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 909421) (lf 138552290541646) (lf 909421) (lf 909421)) (node (lf 3309881) (lf 124809469542470) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90119) (lf 3522875) (lf 124809335406672) (lf 90119)) (node (lf 88859811084653856798556166) (lf 13825064965) (lf 8560172043696106668064) (lf 88859811084653856798556166)) (node (lf 62127843434573) (lf 1116991671687872558) (lf 62127843434573) (lf 62127843434573)) (node (lf 909387) (lf 9150621001731984375886) (lf 909387) (lf 909387))) (node (node (lf 1646737) (lf 3408241) (lf 999900281741705228) (lf 1646737)) (node (lf 3959840803) (lf 1117019159478976517) (lf 101166881374256) (lf 3959840803)) (node (lf 121510330671253) (lf 1135006070465806388) (lf 121510330671253) (lf 121510330671253)) (node (lf 1085498367919587504) (lf 1026943868799320160) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1812127763) (lf 3892674565) (lf 5903651739295679725588) (lf 1812127763)) (node (lf 1450145) (lf 13825064988) (lf 127558248792168) (lf 1450145)) (node (lf 136903762026697) (lf 8456192054) (lf 136903762026697) (lf 136903762026697)) (node (lf 16712130791) (lf 1130511268542185492) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143888236565) (lf 1135006071070359604) (lf 107762206408726) (lf 18143888236565)) (node (lf 14564270277) (lf 1008905279020367916) (lf 14564270277) (lf 14564270277)) (node (lf 134705543946405) (lf 14362001466) (lf 134705543946405) (lf 134705543946405)) (node (lf 3162383) (lf 1022431475628900388) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3457357) (lf 1802339) (lf 1597575)) (node (lf 7046832169) (lf 1026937269984591879) (lf 127554087092256) (lf 7046832169)) (node (lf 114912858316945) (lf 8456192046) (lf 114912858316945) (lf 114912858316945)) (node (lf 2056395) (lf 8855464092651374805076) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3539321) (lf 122060555780108) (lf 11476885643)) (node (lf 103916265447589) (lf 112155286667292) (lf 14765391920) (lf 103916265447589)) (node (lf 12618104419557713788950) (lf 9150503893848021368884) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023669) (lf 1117019159881777254) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 138547525812268) (lf 846766899831537684) (lf 46732801187861)) (node (lf 55530505183301) (lf 1035945568885194780) (lf 55530505183301) (lf 55530505183301)) (node (lf 138553499295956) (lf 1008923970718318646) (lf 138553499295956) (lf 138553499295956)) (node (lf 136905641107641) (lf 138001326981142) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1269911) (lf 125353251864630) (lf 6789149501329412243482) (lf 1269911)) (node (lf 12249124497688531386436) (lf 136347495383084) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 135805726941383) (lf 125352782102586) (lf 135805726941383) (lf 135805726941383)) (node (lf 3326231) (lf 16845684774) (lf 3326231) (lf 3326231)))) (node (node (node (lf 122887) (lf 3211609) (lf 6493920523659648335884) (lf 122887)) (node (lf 3959775267) (lf 15033491552) (lf 122058408493092) (lf 3959775267)) (node (lf 8855446076609906966672) (lf 117656200593454) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16980517101) (lf 138552827412566) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961448974183116652550) (lf 9060139013) (lf 7674566188674247294990) (lf 9961448974183116652550)) (node (lf 11437512781245968695318) (lf 98959670804508) (lf 13289095238) (lf 11437512781245968695318)) (node (lf 9076798002144061571270) (lf 117659824472116) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1022435872064864268) (lf 2007157) (lf 2007157))) (node (node (lf 10256777044238889312262) (lf 1105966) (lf 12617678868) (lf 10256777044238889312262)) (node (lf 56630687899719) (lf 1135030259721961500) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212113) (lf 1135030259721961526) (lf 123710025212113) (lf 123710025212113)) (node (lf 208915598884980) (lf 1022431474957811738) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1297089471455625232) (lf 116553870163973) (lf 14765211674) (lf 1297089471455625232)) (node (lf 130306960629901) (lf 1135023662652096556) (lf 130306960629901) (lf 130306960629901)) (node (lf 66528037642341) (lf 123158993305676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375405) (lf 1022425979412856888) (lf 3375405) (lf 3375405)))) (node (node (node (lf 204817) (lf 3539301) (lf 6493974566855176880140) (lf 204817)) (node (lf 26941189365777) (lf 1089662) (lf 999900283486535718) (lf 26941189365777)) (node (lf 12544308436063486623812) (lf 1080990361923141678) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16175194343) (lf 131956697071716) (lf 16175194343) (lf 16175194343))) (node (node (lf 5436219409) (lf 1105948) (lf 7305793436785970806798) (lf 5436219409)) (node (lf 136901614280873) (lf 8456159260) (lf 14899773508) (lf 136901614280873)) (node (lf 103971162662587912732344344) (lf 1026919679543509044) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549845) (lf 1022425976594284558) (lf 16980549845) (lf 16980549845))) (node (node (lf 10268893333) (lf 927840488210939956) (lf 6789122477532624715798) (lf 10268893333)) (node (lf 1646665) (lf 3624255532) (lf 1646665) (lf 1646665)) (node (lf 843875) (lf 13690830906) (lf 843875) (lf 843875)) (node (lf 3260675) (lf 1130511269347491872) (lf 3260675) (lf 3260675))) (node (node (lf 1351717) (lf 138547525812282) (lf 7969786161343779700768) (lf 1351717)) (node (lf 131405666967751) (lf 1080990361923141676) (lf 131405666967751) (lf 131405666967751)) (node (lf 132506789388457) (lf 7896161339924160348238) (lf 132506789388457) (lf 132506789388457)) (node (lf 3473717) (lf 1859772) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 286731) (lf 3195205) (lf 15235416144) (lf 286731)) (node (lf 1035920284480454790) (lf 1026933973664432206) (lf 999907979665391648) (lf 1035920284480454790)) (node (lf 53331750412305) (lf 442414) (lf 53331750412305) (lf 53331750412305)) (node (lf 109412288176133264657432618) (lf 117661971955796) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7379454317793767374980) (lf 3539313) (lf 122058408296460) (lf 7379454317793767374980)) (node (lf 1482805) (lf 126452763705446) (lf 7305793455477668479024) (lf 1482805)) (node (lf 8117540287063797563540) (lf 954862082686664756) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085497268139327664) (lf 1135030259856408672) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 12013707411) (lf 112159246352428) (lf 990876590349172756) (lf 12013707411)) (node (lf 12416589985) (lf 1080977167783411740) (lf 12416589985) (lf 12416589985)) (node (lf 9150593986187843240136) (lf 1035940071326974006) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 2039929) (lf 124809334915092) (lf 2039929) (lf 2039929))) (node (node (lf 1279039888305586188) (lf 112155286749189) (lf 118757322850326) (lf 1279039888305586188)) (node (lf 15638143177) (lf 112155286749228) (lf 15638143177) (lf 15638143177)) (node (lf 9003056068993060733092) (lf 15301640250) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3293455) (lf 15235055652) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3457359) (lf 1859806) (lf 1335443)) (node (lf 12416524455) (lf 1117009263874179079) (lf 999890387747520548) (lf 12416524455)) (node (lf 123709085573265) (lf 1026932871938015278) (lf 123709085573265) (lf 123709085573265)) (node (lf 1941613) (lf 8855473099850629562452) (lf 1941613) (lf 1941613))) (node (node (lf 42333143965709) (lf 3391869) (lf 127552744914956) (lf 42333143965709)) (node (lf 134702591025301) (lf 123151745122332) (lf 12617973816) (lf 134702591025301)) (node (lf 119311441748119) (lf 8265069185507607035956) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007219) (lf 1022395190134030348) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371656237060) (lf 8925921326) (lf 999890386673778708) (lf 83418980840616371656237060)) (node (lf 97926681079912863791333380) (lf 117656200593436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123710025162959) (lf 1117010363385823286) (lf 123710025162959) (lf 123710025162959)) (node (lf 1121531563521802424) (lf 124809334931478) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1826971) (lf 131950321729590) (lf 999895884634652698) (lf 1826971)) (node (lf 12249124497688531337228) (lf 954875276826345516) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9076870068535266394310) (lf 136347898544186) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3440925) (lf 1022431476434206768) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1171591) (lf 3318163) (lf 990873291277369356) (lf 1171591)) (node (lf 26941055082509) (lf 15435874309) (lf 990899681167441956) (lf 26941055082509)) (node (lf 5839167571) (lf 16107044910) (lf 5839167571) (lf 5839167571)) (node (lf 16980484301) (lf 8855464093750886432854) (lf 16980484301) (lf 16980484301))) (node (node (lf 13892706443) (lf 98959536390149) (lf 87970459942926) (lf 13892706443)) (node (lf 31339772813337) (lf 954862082686615580) (lf 14497054808) (lf 31339772813337)) (node (lf 9076798002144061472918) (lf 126455917625396) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121131061) (lf 1044959917515800588) (lf 8121131061) (lf 8121131061))) (node (node (lf 963853893275631750) (lf 131950321729582) (lf 108861583835156) (lf 963853893275631750)) (node (lf 98531217785703672605851654) (lf 1117018059967332380) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025113761) (lf 1117018059967332406) (lf 123710025113761) (lf 123710025113761)) (node (lf 139104664395965) (lf 1044959918455324698) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1319057) (lf 475143) (lf 6493992592248802672672) (lf 1319057)) (node (lf 8707854109071898132620) (lf 1080981565829988396) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 108807456308923179341512744) (lf 138552156323916) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3522861) (lf 138003474743352) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 87970325725196) (lf 79791760605869320014184452)) (node (lf 62125695672337) (lf 1026943869403299936) (lf 999907980068044838) (lf 62125695672337)) (node (lf 12544308436063486509076) (lf 131949851967534) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1974385) (lf 131956831289446) (lf 1974385) (lf 1974385))) (node (node (lf 10805715085) (lf 126452897726492) (lf 8560181040999756775438) (lf 10805715085)) (node (lf 1116994424494424216) (lf 123151745237020) (lf 122060556255302) (lf 1116994424494424216)) (node (lf 123709622509781) (lf 1035926878798266420) (lf 123709622509781) (lf 123709622509781)) (node (lf 16443416757) (lf 124809469083662) (lf 16443416757) (lf 16443416757))) (node (node (lf 10805780629) (lf 12080021509) (lf 6125057705276382412822) (lf 10805780629)) (node (lf 7047028807) (lf 376876) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 1117004865827602490) (lf 1892579) (lf 1892579)) (node (lf 3482023) (lf 124809335013408) (lf 3482023) (lf 3482023))) (node (node (lf 88253503491431971867082756) (lf 963882479369502796) (lf 7969822190140798730272) (lf 88253503491431971867082756)) (node (lf 131405666967695) (lf 131949851967532) (lf 131405666967695) (lf 131405666967695)) (node (lf 136905372803241) (lf 117661569302606) (lf 136905372803241) (lf 136905372803241)) (node (lf 3424567) (lf 1022431477776384068) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162439) (lf 122060287008856) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 963886874261880839) (lf 990906277968871456) (lf 2751782949)) (node (lf 62128917192777) (lf 136347495350318) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941707) (lf 125358553464916) (lf 1941707) (lf 1941707))) (node (node (lf 1812062219) (lf 3473779) (lf 107761535320076) (lf 1812062219)) (node (lf 11363716797751741530132) (lf 131950456062064) (lf 999907980739133488) (lf 11363716797751741530132)) (node (lf 9003002018649834291348) (lf 1080962874132086836) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958515) (lf 9298240002412830916708) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 360453) (lf 6493974571253223391252) (lf 14161207443)) (node (lf 5570601027) (lf 963886874261880860) (lf 5570601027) (lf 5570601027)) (node (lf 9150593986187843141784) (lf 13825065014) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 13872496543863466164280) (lf 9932922900) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14966595739) (lf 113258757996598) (lf 127553416003606) (lf 14966595739)) (node (lf 13758980291) (lf 123151745204268) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798918) (lf 16912449594) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227925) (lf 1022424878693253158) (lf 3227925) (lf 3227925)))) (node (node (node (lf 106501) (lf 3342673) (lf 6493893502061884063756) (lf 106501)) (node (lf 15637749925) (lf 1008923973335646294) (lf 990888686051000356) (lf 15637749925)) (node (lf 132506252353741) (lf 113258154016814) (lf 132506252353741) (lf 132506252353741)) (node (lf 7584194605) (lf 9150666041026793046100) (lf 7584194605) (lf 7584194605))) (node (node (lf 81000834017446539126980612) (lf 3506557) (lf 6124994650483552600078) (lf 81000834017446539126980612)) (node (lf 9002857885867424759972) (lf 98959536537628) (lf 999913478834225208) (lf 9002857885867424759972)) (node (lf 135804250415303) (lf 927840487741177908) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023603) (lf 1022405085738827788) (lf 2023603) (lf 2023603))) (node (node (lf 954846693886673028) (lf 112159112134702) (lf 999895884231999508) (lf 954846693886673028)) (node (lf 125907840344261) (lf 16107044892) (lf 125907840344261) (lf 125907840344261)) (node (lf 123160269340878) (lf 15301640246) (lf 123160269340878) (lf 123160269340878)) (node (lf 2056315) (lf 1044959918186889238) (lf 2056315) (lf 2056315))) (node (node (lf 1826959) (lf 138547525812278) (lf 120958896783386) (lf 1826959)) (node (lf 121509793849485) (lf 112158642372652) (lf 121509793849485) (lf 121509793849485)) (node (lf 1908841) (lf 9150512914241415659596) (lf 1908841) (lf 1908841)) (node (lf 3244321) (lf 138003608895536) (lf 3244321) (lf 3244321)))) (node (node (node (lf 57349) (lf 3473761) (lf 6493929530858903093260) (lf 57349)) (node (lf 11068532857727317475340) (lf 16107044871) (lf 999913477492047908) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 1026943867054456878) (lf 14295916739) (lf 14295916739)) (node (lf 7584211023) (lf 1135024762298269782) (lf 7584211023) (lf 7584211023))) (node (node (lf 2214731791) (lf 3892543493) (lf 91268994875406) (lf 2214731791)) (node (lf 66524279119913) (lf 1080962874132037660) (lf 15570796648) (lf 66524279119913)) (node (lf 66526426882133) (lf 12080627764) (lf 66526426882133) (lf 66526426882133)) (node (lf 7852564565) (lf 1022399588314824718) (lf 7852564565) (lf 7852564565))) (node (node (lf 3825410071) (lf 9060728878) (lf 122060555845652) (lf 3825410071)) (node (lf 127008023060679) (lf 1135033558256893980) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709622460577) (lf 1135033558256894006) (lf 123709622460577) (lf 123709622460577)) (node (lf 1139548161054572732) (lf 1022408385615937568) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 15100813457) (lf 125351036928005) (lf 999889287967440928) (lf 15100813457)) (node (lf 44535523106831) (lf 16107044908) (lf 44535523106831) (lf 44535523106831)) (node (lf 136904835916005) (lf 8486529206778466173004) (lf 136904835916005) (lf 136904835916005)) (node (lf 3178801) (lf 15235219512) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1384583) (lf 3260777) (lf 999889286625263628) (lf 1384583)) (node (lf 16174686377) (lf 1035953267547095140) (lf 122060555993126) (lf 16174686377)) (node (lf 121510330785989) (lf 918833285130797108) (lf 121510330785989) (lf 121510330785989)) (node (lf 13577312605488510992432) (lf 136355548954736) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14027071633) (lf 138547525812252) (lf 122060555796494) (lf 14027071633)) (node (lf 11585104749883086422042) (lf 927853678659469340) (lf 118761215164496) (lf 11585104749883086422042)) (node (lf 123709622509769) (lf 9298276004821570879540) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121147479) (lf 16845488142) (lf 8121147479) (lf 8121147479))) (node (node (lf 14563942553) (lf 1008905279020367877) (lf 7674638250666331865110) (lf 14563942553)) (node (lf 5973352521) (lf 136347495284780) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 1008919572671742010) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211529) (lf 15235022880) (lf 3211529) (lf 3211529))) (node (node (lf 810740302977712260) (lf 1026932871938015237) (lf 120958896832544) (lf 810740302977712260)) (node (lf 8781650092566125297862) (lf 927840484519739438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9150634525732254580904) (lf 126457662455886) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3211577) (lf 1022431477910601798) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 14496325720) (lf 1597573)) (node (lf 3288670245) (lf 1008922871206674437) (lf 122060555943968) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 116553870164014) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1958091) (lf 138552693194836) (lf 1958091) (lf 1958091))) (node (node (lf 13624254603) (lf 3375481) (lf 999913475881435148) (lf 13624254603)) (node (lf 101716973740197) (lf 3087368220) (lf 999913478297354288) (lf 101716973740197)) (node (lf 65426915254343) (lf 8265060178308352278580) (lf 65426915254343) (lf 65426915254343)) (node (lf 811091) (lf 1135032458879664228) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 125351036813317) (lf 990879888884105236) (lf 1220629)) (node (lf 13624729795) (lf 1117009263874179100) (lf 13624729795) (lf 13624729795)) (node (lf 139103322218701) (lf 14227767350) (lf 139103322218701) (lf 139103322218701)) (node (lf 136905775456441) (lf 1130491477466808342) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1319055) (lf 442373) (lf 87971265249306) (lf 1319055)) (node (lf 44535388921869) (lf 117653516009516) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407277777095) (lf 1135030259721961530) (lf 131407277777095) (lf 131407277777095)) (node (lf 3211543) (lf 124809469280294) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1155205) (lf 3490133) (lf 78074720927756) (lf 1155205)) (node (lf 8560118009301034123428) (lf 1117010363385823237) (lf 990893084097576996) (lf 8560118009301034123428)) (node (lf 132506252353681) (lf 1080980466318344238) (lf 132506252353681) (lf 132506252353681)) (node (lf 8389501005) (lf 123159664394326) (lf 8389501005) (lf 8389501005))) (node (node (lf 918813498284261508) (lf 3408255) (lf 84671925010446) (lf 918813498284261508)) (node (lf 9002857885867424645268) (lf 123151745138716) (lf 14765457464) (lf 9002857885867424645268)) (node (lf 118211661586583) (lf 8412670159695316156468) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 124807187365900) (lf 1859795) (lf 1859795))) (node (node (lf 1237015) (lf 117656804573230) (lf 101165002326036) (lf 1237015)) (node (lf 8412670170696942895236) (lf 1026943867054456860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 193520556769312) (lf 1032246) (lf 193520556769312) (lf 193520556769312)) (node (lf 2072827) (lf 1022418280818081818) (lf 2072827) (lf 2072827))) (node (node (lf 53328528777233) (lf 9060728886) (lf 114359544709146) (lf 53328528777233)) (node (lf 130306960662733) (lf 1008922871206674476) (lf 130306960662733) (lf 130306960662733)) (node (lf 66528037642343) (lf 954875279644983372) (lf 66528037642343) (lf 66528037642343)) (node (lf 3309861) (lf 11812167728) (lf 3309861) (lf 3309861)))) (node (node (node (lf 598023) (lf 3391845) (lf 846761401736445964) (lf 598023)) (node (lf 11142328842871013457934) (lf 16912449541) (lf 14899511332) (lf 11142328842871013457934)) (node (lf 1744981) (lf 123153758814254) (lf 1744981) (lf 1744981)) (node (lf 7449927727) (lf 136354475212896) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288473613) (lf 116553869918213) (lf 96766553096206) (lf 3288473613)) (node (lf 11511308765289616048152) (lf 442396) (lf 990906280384790596) (lf 11511308765289616048152)) (node (lf 66526963769429) (lf 1008905281033994292) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712114405) (lf 1022407284896333838) (lf 16712114405) (lf 16712114405))) (node (node (lf 5972893717) (lf 918833285130780677) (lf 127553281785876) (lf 5972893717)) (node (lf 8486430125394151096454) (lf 1135043453861691420) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1013431976714698912) (lf 136347898544182) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 210015244730486) (lf 1130504672277626912) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 12013838499) (lf 131950321729594) (lf 990883188224344096) (lf 12013838499)) (node (lf 114912858300615) (lf 1080987063388209196) (lf 114912858300615) (lf 114912858300615)) (node (lf 136904835915977) (lf 1035940072937799756) (lf 136904835915977) (lf 136904835915977)) (node (lf 3309873) (lf 15235514556) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1384581) (lf 3457387) (lf 91268860657676) (lf 1384581)) (node (lf 3691421747) (lf 1117018060839911524) (lf 7674674293757002055728) (lf 3691421747)) (node (lf 121510599237781) (lf 1008905279020384308) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507191877809) (lf 16644030584) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1543675923) (lf 98959536521221) (lf 5903633724897170210836) (lf 1543675923)) (node (lf 1548465) (lf 1080976068271767580) (lf 127557308317776) (lf 1548465)) (node (lf 136903762043033) (lf 117653516009526) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800631) (lf 1130491477332590612) (lf 8523800631) (lf 8523800631))) (node (node (lf 32437539397651) (lf 1080962874132037637) (lf 101165136543766) (lf 32437539397651)) (node (lf 14027399367) (lf 927840484519739436) (lf 14027399367) (lf 14027399367)) (node (lf 107598678076771388835266596) (lf 14227767354) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3326217) (lf 1022418281489170468) (lf 3326217) (lf 3326217))) (node (node (lf 1026919682362613892) (lf 1117004866700378188) (lf 7674728328156437577760) (lf 1026919682362613892)) (node (lf 8781650092566125265038) (lf 1008905279020367918) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 893027) (lf 13825458254) (lf 893027) (lf 893027)) (node (lf 3359035) (lf 1044959921408114758) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155655) (lf 3350935) (lf 124809469624400) (lf 155655)) (node (lf 127004935774371) (lf 13825531982) (lf 107762877497376) (lf 127004935774371)) (node (lf 53331750412361) (lf 98964502642734) (lf 53331750412361) (lf 53331750412361)) (node (lf 909355) (lf 1035941172449427534) (lf 909355) (lf 909355))) (node (node (lf 1384601) (lf 3441009) (lf 101164465455116) (lf 1384601)) (node (lf 12148170915) (lf 1117019159478976519) (lf 120958896963632) (lf 12148170915)) (node (lf 134705007206549) (lf 98964502659124) (lf 134705007206549) (lf 134705007206549)) (node (lf 8892402629997261095088) (lf 9298194964217533874272) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5570224147) (lf 8925954092) (lf 6493947549655459119124) (lf 5570224147)) (node (lf 12685090993) (lf 1008919572671741980) (lf 1818844) (lf 12685090993)) (node (lf 136903762026649) (lf 963882476215304246) (lf 136903762026649) (lf 136903762026649)) (node (lf 16712130775) (lf 1022425976996937748) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236557) (lf 1135006071204577332) (lf 999907978994302998) (lf 18143888236557)) (node (lf 15638012101) (lf 1035926877187244076) (lf 15638012101) (lf 15638012101)) (node (lf 9003074085041039229124) (lf 1080981565829988410) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3211535) (lf 1022435873675477028) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3490125) (lf 1859804) (lf 1204363)) (node (lf 7046897705) (lf 1080980466318344197) (lf 6789149506826970382372) (lf 7046897705)) (node (lf 123709085573321) (lf 927853678659469358) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056363) (lf 9150611997831264501844) (lf 2056363) (lf 2056363))) (node (node (lf 13624369291) (lf 3187075) (lf 14765096972) (lf 13624369291)) (node (lf 103916265447573) (lf 113254932512796) (lf 14899609648) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 918833288486420532) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2056437) (lf 1135033558391292006) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 8456077319) (lf 90169885884436) (lf 83417800140907063963435012)) (node (lf 55531042054213) (lf 1080981565829988380) (lf 55531042054213) (lf 55531042054213)) (node (lf 138553499295948) (lf 1026938369496236086) (lf 138553499295948) (lf 138553499295948)) (node (lf 136904835801273) (lf 1022425977131155478) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966546583) (lf 126452763508790) (lf 990883187821690906) (lf 14966546583)) (node (lf 12248998395249496195084) (lf 138546787074092) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 135805726941351) (lf 1135039055815114810) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162395) (lf 1022418282294476848) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3227993) (lf 846758103201513484) (lf 188423)) (node (lf 3959775243) (lf 15301640197) (lf 12617809956) (lf 3959775243)) (node (lf 8855446076609906933904) (lf 15033172014) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175177933) (lf 14362329174) (lf 16175177933) (lf 16175177933))) (node (node (lf 9961593089371192508422) (lf 136348368306183) (lf 7969714093854136991758) (lf 9961593089371192508422)) (node (lf 11437512780695877238806) (lf 98959939239964) (lf 122059750867024) (lf 11437512780695877238806)) (node (lf 8191327264458147414166) (lf 963869284760207412) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389599349) (lf 124809334849548) (lf 8389599349) (lf 8389599349))) (node (node (lf 118207768879251) (lf 123154362794030) (lf 999906879348441108) (lf 118207768879251)) (node (lf 47834057990211) (lf 123153758814236) (lf 47834057990211) (lf 47834057990211)) (node (lf 123710025212065) (lf 123153758814262) (lf 123710025212065) (lf 123710025212065)) (node (lf 208915598884972) (lf 1022435873004388378) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 10625756950164750401552) (lf 116557158711354) (lf 14899429402) (lf 10625756950164750401552)) (node (lf 8707854109071898132676) (lf 116556688949292) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129454227497) (lf 126457528238156) (lf 62129454227497) (lf 62129454227497)) (node (lf 3440941) (lf 1022431476971077688) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598033) (lf 3359079) (lf 846764700271378444) (lf 598033)) (node (lf 62125695688749) (lf 1032199) (lf 8560118003799113007142) (lf 62125695688749)) (node (lf 12544182333624451366932) (lf 1135033558256893998) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 16175194319) (lf 136354743648356) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956877) (lf 123151744991239) (lf 8560172033800502018062) (lf 9731956877)) (node (lf 136901614280857) (lf 113254932627484) (lf 127556503011396) (lf 136901614280857)) (node (lf 103972048106303450790821912) (lf 8855473082258443518004) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 16980549813) (lf 1022431474152505358) (lf 16980549813) (lf 16980549813))) (node (node (lf 10805780631) (lf 927840484519739399) (lf 7969714098252183502870) (lf 10805780631)) (node (lf 4899528773) (lf 112155286683692) (lf 4899528773) (lf 4899528773)) (node (lf 811075) (lf 1008918473160097850) (lf 811075) (lf 811075)) (node (lf 3293443) (lf 1022425977802244128) (lf 3293443) (lf 3293443))) (node (node (lf 29140078370853) (lf 954875276826345477) (lf 990888685782564896) (lf 29140078370853)) (node (lf 114912858267791) (lf 1117019159478976556) (lf 114912858267791) (lf 114912858267791)) (node (lf 136904835899593) (lf 116562057658446) (lf 136904835899593) (lf 136904835899593)) (node (lf 3506485) (lf 1540219) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 548875) (lf 3227973) (lf 13959651408) (lf 548875)) (node (lf 126455112851590) (lf 1080977169327194190) (lf 8560181050895361425440) (lf 126455112851590)) (node (lf 62127843418185) (lf 123151745204270) (lf 62127843418185) (lf 62127843418185)) (node (lf 1958125) (lf 9150548947436481200212) (lf 1958125) (lf 1958125))) (node (node (lf 1138699) (lf 3359091) (lf 12617613324) (lf 1138699)) (node (lf 31339638464533) (lf 126452897923174) (lf 7969876242132420296752) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 12080070708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 974965) (lf 9150621013826612281444) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 116553870049285) (lf 999883789603913748) (lf 14161191059)) (node (lf 103366442483872) (lf 1117005965339246620) (lf 103366442483872) (lf 103366442483872)) (node (lf 8265118743802991411352) (lf 1080976068271767606) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 66528306077785) (lf 124809469132820) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10805797015) (lf 112159112134710) (lf 122060555862038) (lf 10805797015)) (node (lf 1663051) (lf 116553870131244) (lf 1663051) (lf 1663051)) (node (lf 9003074083391570215076) (lf 15435874362) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3326223) (lf 16845668388) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3178833) (lf 2056414) (lf 1597587)) (node (lf 15637749927) (lf 116556688949255) (lf 91270471270436) (lf 15637749927)) (node (lf 132505178595473) (lf 13825065006) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584194661) (lf 9150621005030519259220) (lf 7584194661) (lf 7584194661))) (node (node (lf 42334217805837) (lf 3416479) (lf 6789068429939049660430) (lf 42334217805837)) (node (lf 103915996881045) (lf 126450682658844) (lf 999906881764360248) (lf 103915996881045)) (node (lf 122610110881991) (lf 8486430114392524308532) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056439) (lf 1022398488668962828) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283283) (lf 9060139054) (lf 91269397528596) (lf 117110136283283)) (node (lf 97926681115941660810297348) (lf 15033171996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15101321431) (lf 1135024762163740726) (lf 15101321431) (lf 15101321431)) (node (lf 9187586568371679461560) (lf 138003474464790) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1237135) (lf 131950455947318) (lf 96767358402586) (lf 1237135)) (node (lf 121510062301387) (lf 963882476215304236) (lf 121510062301387) (lf 121510062301387)) (node (lf 9076870068535266394278) (lf 138546921832506) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490077) (lf 124809335144496) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1237127) (lf 3375457) (lf 999880490532110348) (lf 1237127)) (node (lf 59926672416781) (lf 15436144742) (lf 107763145932836) (lf 59926672416781)) (node (lf 5704933443) (lf 16643981358) (lf 5704933443) (lf 5704933443)) (node (lf 1957999) (lf 8855473100950141190230) (lf 1957999) (lf 1957999))) (node (node (lf 927820697673220230) (lf 98964972404764) (lf 999889286759481358) (lf 927820697673220230)) (node (lf 66524279136309) (lf 12080021532) (lf 14899970236) (lf 66524279136309)) (node (lf 9076798001593970114710) (lf 131953475846196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389566565) (lf 15234859020) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 131950455947310) (lf 999913476418306068) (lf 1253401)) (node (lf 98531217821732469624815622) (lf 125352782102556) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 1135032458745249846) (lf 123709890961617) (lf 123709890961617)) (node (lf 139104127525053) (lf 15234973722) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 15100813457) (lf 1105978) (lf 6789140497428692369440) (lf 15100813457)) (node (lf 8707854107422429315212) (lf 15033172012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 108807751456828358694338600) (lf 13691240524) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408175) (lf 124809469427768) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1106053) (lf 3539303) (lf 6125057699778824273932) (lf 1106053)) (node (lf 11215841098488869093392) (lf 1035951068658057312) (lf 108862791794726) (lf 11215841098488869093392)) (node (lf 121510599237843) (lf 1135043453861691438) (lf 121510599237843) (lf 121510599237843)) (node (lf 62129722499121) (lf 136354877866086) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 11879456909) (lf 136348368306204) (lf 108861181181966) (lf 11879456909)) (node (lf 1414197357163462698) (lf 131948912001052) (lf 14765572166) (lf 1414197357163462698)) (node (lf 119311441764553) (lf 9150666023434607001652) (lf 119311441764553) (lf 119311441764553)) (node (lf 2023543) (lf 138003608616974) (lf 2023543) (lf 2023543))) (node (node (lf 12416393365) (lf 12080685108) (lf 90170020102166) (lf 12416393365)) (node (lf 5436416069) (lf 123151745138732) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 954876376337989690) (lf 1859779) (lf 1859779)) (node (lf 3514795) (lf 124809469231136) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 13690830853) (lf 990893083829141536) (lf 88255274378863047984037892)) (node (lf 122609439695047) (lf 136347898544172) (lf 122609439695047) (lf 122609439695047)) (node (lf 9150666052579048063176) (lf 8855401038958056620110) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473719) (lf 1044959921273897028) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 124809469689944) (lf 1138821)) (node (lf 3288670247) (lf 14227767301) (lf 999913477223612448) (lf 3288670247)) (node (lf 62128917192721) (lf 138546787041326) (lf 62128917192721) (lf 62128917192721)) (node (lf 1941675) (lf 126458065109076) (lf 1941675) (lf 1941675))) (node (node (lf 9597722763) (lf 3506547) (lf 990900779068473356) (lf 9597722763)) (node (lf 93091568007182266614972436) (lf 1135043454465704056) (lf 8560181059691454447664) (lf 93091568007182266614972436)) (node (lf 1761367) (lf 1135006070465839156) (lf 1761367) (lf 1761367)) (node (lf 974947) (lf 1080989263351119972) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1089580) (lf 6789122476433113088020) (lf 12013756563)) (node (lf 13356277955) (lf 14227767324) (lf 13356277955) (lf 13356277955)) (node (lf 9150593986187708924056) (lf 1135020364117164086) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 13872496543863466033208) (lf 15234924564) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805764239) (lf 116553870131205) (lf 6493974574551758274586) (lf 10805764239)) (node (lf 13758980235) (lf 138546787041324) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118798886) (lf 1032250) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277077) (lf 1022425978204897318) (lf 3277077) (lf 3277077)))) (node (node (node (lf 172037) (lf 3375445) (lf 6789041407241773760524) (lf 172037)) (node (lf 12416589993) (lf 1026938369496236039) (lf 999895885305741348) (lf 12416589993)) (node (lf 123709085556881) (lf 14227767342) (lf 123709085556881) (lf 123709085556881)) (node (lf 8389501029) (lf 1080980467258097748) (lf 8389501029) (lf 8389501029))) (node (node (lf 81000834017453136398098436) (lf 3539325) (lf 7305586271203111387150) (lf 81000834017453136398098436)) (node (lf 9002857885867424759956) (lf 113254932529180) (lf 114361557975096) (lf 9002857885867424759956)) (node (lf 119311441649815) (lf 7896161325630509187124) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056419) (lf 1022407284762116108) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 116553870065669) (lf 96766955749396) (lf 7822230218758660702340)) (node (lf 125908377247941) (lf 16643981340) (lf 125908377247941) (lf 125908377247941)) (node (lf 1843297) (lf 16107044918) (lf 1843297) (lf 1843297)) (node (lf 1024123) (lf 15234940950) (lf 1024123) (lf 1024123))) (node (node (lf 999887088542466190) (lf 8456159237) (lf 122058408411162) (lf 999887088542466190)) (node (lf 121510062301381) (lf 954876376337989676) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454243941) (lf 927853681880711244) (lf 62129454243941) (lf 62129454243941)) (node (lf 3277089) (lf 1044959919931719728) (lf 3277089) (lf 3277089)))) (node (node (node (lf 139271) (lf 3490145) (lf 82472767504396) (lf 139271)) (node (lf 26941189349391) (lf 16107233392) (lf 114360215797796) (lf 26941189349391)) (node (lf 14295916691) (lf 1035951066443415598) (lf 14295916691) (lf 14295916691)) (node (lf 7584210991) (lf 125359358771296) (lf 7584210991) (lf 7584210991))) (node (node (lf 3288473615) (lf 8925954076) (lf 7674638246268285353998) (lf 3288473615)) (node (lf 11511025036863824265240) (lf 98964502642716) (lf 7674737355146901635140) (lf 11511025036863824265240)) (node (lf 53332287348809) (lf 8486511179185817124916) (lf 53332287348809) (lf 53332287348809)) (node (lf 7852564533) (lf 1022401787338113038) (lf 7852564533) (lf 7852564533))) (node (node (lf 5972893719) (lf 98964972421172) (lf 14765162516) (lf 5972893719)) (node (lf 118211393151171) (lf 126452293746716) (lf 118211393151171) (lf 118211393151171)) (node (lf 1013431976714764496) (lf 126452293746742) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 9335178535360133824700) (lf 1130494776672829472) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2617548835) (lf 125353251864634) (lf 90170691190816) (lf 2617548835)) (node (lf 43435743043599) (lf 16643981356) (lf 43435743043599) (lf 43435743043599)) (node (lf 136905372803303) (lf 1026932873683042380) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 16845832248) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646727) (lf 3309929) (lf 90169349013516) (lf 1646727)) (node (lf 16174686353) (lf 1080989263820882020) (lf 14765309990) (lf 16174686353)) (node (lf 121510330785941) (lf 927840484519755828) (lf 121510330785941) (lf 121510330785941)) (node (lf 13577312605488510795824) (lf 138554572243056) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14027202705) (lf 8455946247) (lf 14765113358) (lf 14027202705)) (node (lf 16980091061) (lf 13690830876) (lf 122060556337232) (lf 16980091061)) (node (lf 136904298930391) (lf 1116991672091082804) (lf 136904298930391) (lf 136904298930391)) (node (lf 8121147447) (lf 1022399588717477908) (lf 8121147447) (lf 8121147447))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 999895884366217238) (lf 14564139161)) (node (lf 7047094345) (lf 138546786975788) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 1080977167783411770) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227913) (lf 16845635616) (lf 3227913) (lf 3227913))) (node (node (lf 1026913085091496068) (lf 1026932874152804428) (lf 122058408460320) (lf 1026913085091496068)) (node (lf 8191291231262545068174) (lf 954862082686615598) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9150666052579047833768) (lf 131955220676686) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3227961) (lf 1022435875957178438) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1138823) (lf 3375437) (lf 15235481688) (lf 1138823)) (node (lf 3825541157) (lf 1008922871206674439) (lf 14765260832) (lf 3825541157)) (node (lf 101553901350691461164236816) (lf 475182) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958059) (lf 14228111444) (lf 1958059) (lf 1958059))) (node (node (lf 10403045515) (lf 3408249) (lf 114358605185036) (lf 10403045515)) (node (lf 101716973740181) (lf 98959536521244) (lf 114361021104176) (lf 101716973740181)) (node (lf 48934106488855) (lf 8412634130898297126964) (lf 48934106488855) (lf 48934106488855)) (node (lf 811059) (lf 9298240003512342544486) (lf 811059) (lf 811059))) (node (node (lf 46731190509587) (lf 125353251864620) (lf 999887088138846228) (lf 46731190509587)) (node (lf 14161600707) (lf 116556688949276) (lf 14161600707) (lf 14161600707)) (node (lf 139103053717709) (lf 1135023662652096566) (lf 139103053717709) (lf 139103053717709)) (node (lf 136905775325369) (lf 1022407285433204758) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966595727) (lf 1089590) (lf 846766900234190874) (lf 14966595727)) (node (lf 42336231399437) (lf 475180) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407277777063) (lf 123153758814266) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227927) (lf 138003608813606) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1220741) (lf 3424599) (lf 5682263784414951669772) (lf 1220741)) (node (lf 3154485291) (lf 1117010363385823239) (lf 999900283352317988) (lf 3154485291)) (node (lf 8855446076609906966728) (lf 1135023662652096558) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 8389500973) (lf 125358687682646) (lf 8389500973) (lf 8389500973))) (node (node (lf 112159649513604) (lf 3441023) (lf 6125039686479826386958) (lf 112159649513604)) (node (lf 31339772698647) (lf 125351036829724) (lf 1044957171689521208) (lf 31339772698647)) (node (lf 135804653068487) (lf 8486457135990288580660) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 138001326899212) (lf 1859763) (lf 1859763))) (node (node (lf 10256632912558071889926) (lf 376837) (lf 882808890990297108) (lf 10256632912558071889926)) (node (lf 8412670172895966150788) (lf 1035951066443415580) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 193520556703776) (lf 1026943867054456886) (lf 193520556703776) (lf 193520556703776)) (node (lf 2072701) (lf 124807187480602) (lf 2072701) (lf 2072701))) (node (node (lf 1297054836503805968) (lf 112155286781957) (lf 999917874867535898) (lf 1297054836503805968)) (node (lf 121510062301325) (lf 1026937269984591916) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454243913) (lf 117661435084876) (lf 62129454243913) (lf 62129454243913)) (node (lf 3227943) (lf 16845766704) (lf 3227943) (lf 3227943)))) (node (node (node (lf 139269) (lf 3424613) (lf 7674539165976971395084) (lf 139269)) (node (lf 11142328842320922066958) (lf 16912523388) (lf 6789194543922755797030) (lf 11142328842320922066958)) (node (lf 48933972369477) (lf 1080989262411497518) (lf 48933972369477) (lf 48933972369477)) (node (lf 8523735119) (lf 138553498501216) (lf 8523735119) (lf 8523735119))) (node (node (lf 5435957261) (lf 116557292929052) (lf 7305739393590442262542) (lf 5435957261)) (node (lf 12416622761) (lf 123151745204252) (lf 8560226106682844512324) (lf 12416622761)) (node (lf 66526426865737) (lf 8486529193584326639668) (lf 66526426865737) (lf 66526426865737)) (node (lf 16712114389) (lf 1022408384407977998) (lf 16712114389) (lf 16712114389))) (node (node (lf 3825475609) (lf 918833288956182580) (lf 5903651740395191353366) (lf 3825475609)) (node (lf 8486466154191170060422) (lf 136347898544156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013431976446263456) (lf 138546921832502) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 210015244730478) (lf 124807187529760) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 11476983971) (lf 131950455947322) (lf 91270202834976) (lf 11476983971)) (node (lf 122609573945547) (lf 123153758814252) (lf 122609573945547) (lf 122609573945547)) (node (lf 136904835915945) (lf 1080976069211586636) (lf 136904835915945) (lf 136904835915945)) (node (lf 3375413) (lf 16846127292) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1646725) (lf 3506539) (lf 7674638245168773726220) (lf 1646725)) (node (lf 3959857203) (lf 1117018059967332359) (lf 990893084902883376) (lf 3959857203)) (node (lf 134704738771141) (lf 1026919677798301748) (lf 134704738771141) (lf 134704738771141)) (node (lf 132507057660081) (lf 16912466044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812111379) (lf 98964972404780) (lf 6789077440436839301140) (lf 1812111379)) (node (lf 1548449) (lf 1135019264605519900) (lf 14765719640) (lf 1548449)) (node (lf 123709622493385) (lf 475190) (lf 123709622493385) (lf 123709622493385)) (node (lf 7986798679) (lf 1022407285298987028) (lf 7986798679) (lf 7986798679))) (node (node (lf 32437539397643) (lf 1080962875541815348) (lf 120958896750614) (lf 32437539397643)) (node (lf 14564270279) (lf 954862082686615596) (lf 14564270279) (lf 14564270279)) (node (lf 130307766132933) (lf 1080980466318344250) (lf 130307766132933) (lf 130307766132933)) (node (lf 3195149) (lf 124807187562532) (lf 3195149) (lf 3195149))) (node (node (lf 1368103) (lf 112159112544332) (lf 7969876233336327274528) (lf 1368103)) (node (lf 8781650092016033906830) (lf 1026919677798285358) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 893003) (lf 1008919574685155406) (lf 893003) (lf 893003)) (node (lf 3391803) (lf 15235334214) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p33993 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1abc046843d085e1ffc1b082c5027a50447c08cf91eba33aaa08cbe91eba2fc23ffd411027a0b161648735282a1ffc7c08cf919d61be41624f8183d60bec7c047ff992e07ac7c747eb8df21c046af42c5a82e090439a8d3b058a1fac45787ff05dd505e13f8281190950565d38be9172e2fc437e82810cb21d8416288bf0fdb228c3f654118d721abca0854138dae224e45188930d45504626594048fc322bc3f0540d9136211aa03c7b126db229c3c24f5791361ed276dcedb1ead3d7637c86591eba132a7b2d3af0ec13d761a18761275e16527abc6af0d4e0c043964f1da7ca200a420c6ff094621042ca4edba82a3b6a77ec8a90efd3b6e53093ff27ea40bc2eb93f30ae64d642f694090e4e1a042eb870d281a14d4a0383f303660d7c0188317092a053c0b886bb05fa4db47ec8edb01c63f5c7d28f8f1fe63ce410c804900720dbc15f93869db73d7476d8f1d1eae3bf47b28219008a036415f803706de4e1aa06c4fd092950260ba80f381e60232a03c6250c360fd40da83f8a7ff186c34286a70d5e0c0439553f58d5e186c35385eb0d060e2439453f39fd21a9c35793ff0e5617ac39693f30c365024a06868927ea5044a09941709ee501aa0bc50f282b40a42a1902ea8271abc353872d0a02395aa08c6a70d5e1cac2f585ed0e5a189430d8537205240bc29284f10a6a09dc046935f009a0fe2a07c77f11521e72a06d0290a9e1494814854f09e240a481785350846149aa04c6a70d5e4ffca04872ca817148481454098a16141ca03c5252051501629a902ea80720dc2345401a6421faa9ffc2e305f14ff6275877980da1de442453f7a7ee1dda9fdc37502c214e4275841f27f3211c9fbc89b10614fd68088625008600f41e58ff31da20e844fb53f38d5e186c35385e10d0a0c1c39553f181d602329f7c17701194fb62788524892b09dc13a808c891b12343558494a7d71cec42b538f8e7a4e3a41fc8a3107d4fa60bb823701ee02329f3c80910094f96445886ca72718349c98802a7231cec9c853e391721ff43adc7390eb61a6c17753e1a67622aa410c82127bf22bc42853dd915620a645d8828a72b15949ca47418d9e18dc3a053db869216523a9c6450ea54ce632080af26714f66057832907554f5e21183f8a7ab0e1c04647a7914e1e9a9e9c7b727a31de403653cf8f6a1fde44d87f6a79b22f43ac47fb909a1fea9e1c4ed27851dc63b887c4a797191c341487d90fa18329e4c0af21551da63b488aca78f101433b53c5866e0f1a9e1c45309911d7e39c875ea783199c34148578dfa1d723b7c76f10ad4e0e036938305b94e76329934c8a2318fc9ce450d8a1a022428844cd88aa115c01944c7899a1acc26353bf8cc24d323a0c7390e821db49dec7390df219643ad45998aca16623a5c6d10e954eee11782290b114ee62b68571041521e63b888790c194ede297855e8e931d249dac60d115622ec43c53b3904e21643e553b1872e0e5401953afa72e22fa9d6c56f0ae200ca9d5c6fb0eb120964458824a75318d42028391015e0ea29d3c6cf0e854e9645688af11094e8e9888882a743194c3ac539f8ad61b8c3248588a73b1d1c9cdc8ab0f9f1dc445c87588edb4e3445c43d78aca1ffc40187690eda1f3c434887d04be16641eb860ca7331f449cbc8a310d521ee43d860ca72b0d242cc484190da222c42053898ec24e2412d5393911621f29c8c28105dd1d6639c8758a71f146c3728750a71b22ec455538b91161f4a9c4c7d3111623029c3c2db270b01b49c1c7f90ef322043bc5381862e0d729bfc0510b3e082a15ec041045207640fc42b385661ab415e537d80a208ac10441c382b203fc09381c326f71e4c9bcc8a90f65043e06d81be821b043c08686c2a6ef00fc36f86e102754dd625584b10d8548261b5837524114dce01f816f01194dc62d1838126c9483e0ec81f6a40b014c18e839306b547ee8fd920f06ce48128fdc36d06e647ea1f7c3ef063a0d6a986d30d26e20d841af83e3062e0f1a9b8c37b06fa0f1a986c3ef26194dbe33483930c554db62fa81f90e420ada9b2c05126c94dae028822d01194da60858132a6cf042c0b78132a6cb0834018835ea6c712fc25d86c2a6c30df41f18446a6bf014c1c0808ca6bb48943389218817700f405d47bb91521eea9adc22900a20764106535980a208ac1075357801e0014000806d06961dcc40ac8a710294d563b888ab0e914d4e0f5876aa6a31cf432486e30ea54d3e17482eb01194d3639c86fd0ec14d2e1c5808ca6931b4439c86fb089a4d1e9a3874911561dc43fe888f05de182435153478bfa180435182ef268b224c45188008ed70ca436a80af0ac615f442f876b26871f1c4119341a63e182c1d5533f8102143a99ec8270c1a1dbc43f533b91761ff2222d32b0a7510fe21f808508894ce6201839107514cde1ab8032a63f190498f53198ac61b5c31d9318a66b193429153338ad6161a998c79f11361e22997c2e3056d4cb61c28728a6574c4442753298db61d5639e8754a64f15ac19b858ea64b1b4c31f8742a64722f4990c8af0ffd4c7e0578254a63b09fc177531b8e7a1d4a98cc1eb0af94c5e201853aa62b0e1c2fb487b915e21ea989c31706f61b7436f833ca62322ec45c530f8dca1d5a986c31d06c52dd61c8834907b117c6121824116e917be2f7808b0be1) (ReplayFast.packedGroup 6 0x1d8613e87390dae07ac14987610fd150de36e85e10e5150d631d81eb04a150ce39c8e7ea863014c263542d8dbe141c396542b833a06d42af45878dba4cb42c35425a35e061c8415419a27a06148d954178e0e1b7c278872ca82b052427e941498cf198432c8c66a82b1c1c26384c906fa0c7c1ae54058a4a280e22984908e671b7c50147318e621a943994f338a123cca830c185031641829fbc50b0abd11d636f84750d854fce333839307f54f7e8aa818b21494e9e8ea911f051e47c29aac075004607e27c7c66708461a2252fc6df0a0a1ca2506c667085e1a22214c6670bd610a4341496585c60aca490c80510125012436c73728291ff6988885a8fa7297c021873500de006c03e87d30dc20b8c7c7827b0d6a0824395886b0b6a1cdc490863f12ca090417787fd100622ec44588ab10da28349d38948941b28344d28a7513b315944ec4a0d8e6e4e9a4ecc65d0e0250c24b2c63f0e6e275c499898b13b2158c36782010cba1c042cb935510cd2486490890311f6241c2b2865d0e02080412193f28a831504456d3df11591f4e52f873700861cd4037801b00fa50b4104886b141a24ac4bb895b12f6158c31b824305020bbc10087010cba200c1eb888b0fa62592506c06f00fa006c52f942d041221ac39b80430e6a50ac31f93f71292275c53a823f263a159410087010cba200c1eb888b141a1f4e3e9886d0cce096ca128596a7ef297ca16942b0c7e09f4369873727ee24cc1209416a7ef297ca16942b003618fc369806f00fa082439b941903d621ac02093f713b150c61008596a85f19849c6c73727191dc63b887fca8571b4c39b80430e6a23ec483942b123d22e645d88b9277950b64ab873700861cd4369898b134a24b4a15d31d0c6e50529ccd39904b550a62b1885b0fbe15e414985b505921caaa13c6cf0c6e1d0e39b874290d715b443554258b6a098434254238fca1f2644587c8a32f491c8a2828f25593cee0c48f3aa22b465c88a818920c9508632e870104020f5a3a2c7370e894c76121931c87330ebc1cc51a5a2420624836486b8bae1c144355129a34a44a40c291d8a83f4484a0ed06d03124672a0dc66708561a229f1c5d727bb1994342538d8e8646669c693e2a0cf4f741ec482d911620b282ed05d20ce06248cc505d830a062c82e5419848609fca0bc2ef282b4d543fe4f1188c63c427c7c03f00823e3a3b0c80911861d82a08c28b0d85502e39d824305dd501646193bca7ff0a4c430c86111161f929fbc201245d4fd642f88a30f8d4fce2cb8f1d05dd4de630f8688a68b4e2c4015001a68a1a8a7e8c1eb1efd3e9610a8fa09db73b6c0364f9f8cce10ac341486b8cca16ba417c70709ee1ca239ac56b0e6920ae43588a310551cd636e85e10b0d078e0f193ff105e1cd27c7c2e3057120be340882e93ff13c4262482f922e00f4020882e9217222c430482f9f7e3e3c1268ed08e6b078c01e804327fe175c39a86250796297c41789ff13f2242c37c86590a2120be01e8043105d280e2808490905f40447f983a11da11ffe298855e8f7319642ca477791361ddc0364785906a070440387b8858b1074105d3f700d9078e7cf86a70d5e4fd49ff85ed0c361ffc34493f3058a280c7c085d70b6a15cc39a86bb0d6e189c336870d20223ddc07187850e4e09dc04684fd02d605c478c8037105e40041b48fa503fa082c9ac81e29f4b1b3c31b8563057207942bc8743108f217c45188b0905f3c6401b80e306be00c418b8ff306de082e79c80471fae057c1058fa5057e08649c34785a0221a9c3578f811eee038c386872d20420dd40b08539083a20c4417889b114e211c3c284eb09d2117424b8fd106be00bc18b8ff308c63c640b781349fa34004025849f1e7205a404680ef01d23b4477a8091018d3ed60b4808c9f3f0f4c9ff87ff1406186c34493f50d5e1a9c13b8495269e1cb427e850b28093e06a0480f30e593dc6421879b914e1e6a799c50b011903ce0b980f29407186c312804d00a60fe479987271ee23e045014891915e22443514f81a02240041ea8ef494071ae402780530d5e132c5019021093e40027b8c04f1e713cce02789a11e723ccc15f8fd69e6701447d247ffa7fe4fd479986af0d4e1ffc3968681127a4d3a7aec1c11eaf3d5c3cf493da0423efc35c86af009e013402880531e723bd47d290010996096424f893c9e233c440948f4b908a1e4e45487929e6710f421c8eee9e230dc42754eef8a4e40a276dcefd0ee924be3da81c68fff1ffc21e842f08725014278940a8f1b09c406287dd109a1e323ffc7270d0217b43ff854919d6013c799804d1dde3b6c7e8892f1f693b6e0288f9e8fff1ffc2838edb01191ffea0584230ffe3b6e0268051009e3f5c7df8f391dea3e94497c2bf04b224ba765c0fd02811ffe04684fd28090b169ff85d70bda16d49f993f50c363b6c34482c50d5e1a9c39687350ffe33ac6288f5d01d602340a784fd02ea05c476583eb205d3b2e07580cf088214d40478097013e0e6c7da8f4b1ee23c4476580e1030a00dc0598f65837e1dfe9bc877e9ebb1cd43ff820f1f4a3bd412c8fbe99d7142c4c3c43d01191ffe2b18a9b1516196437c8953136a08047b28596858b4ffc393861b1db61a242eb85ed0b6a4fcc9fa82e305d615cc0fe82c5124a3e044c342c58ae607f42b187350d72)) (q (ReplayFast.packedGroup 6 0x1bac999549b8dba526aa6dc097006531963308c64a9b31c14a6754d78e0e533aa6ac6d30e85534e32f934c894b135425254bb850252eaa68c4d508c9533e37082e30e5953369d789d8a9971c242d754c98aca1c0444948af8cc622baa63c5b50b5d53163698744a98709049c854c18ef622aa9e9d3d3037d52fe04580870a2d52f63639450a97709f464a532f8dc24cbaa5cc22d041d52de042833aa96b020422444a3889a128aa59c7930ee552c60408516a95f196428854ad86ee089c105c20b083552ae3b48742a953026c05d549b8e0a526aa53c35907e951362ea944ca94b0c6c19c54a385c61caa428c851109e52863b493110e8617ec3ac549f8b6a1ca2a4ec0290515526e2ea9490a5674acc24f917ca92316b42d8860f27765242a4cc76d0e85525e36d87050baa19249a8931d0b120bdc174949583ba07d2a49c83d1169524610481d90b11523e18b835aa7135144201938911690bc63a193e105e1515e28e9456a91b14242ee8728a91708bc1045489821a0a7c09954878da25142a42c32b100e01b2251c4d50945520e32486e30ea1179e17187308b0f179c2c343358c960cd4999545b8c92516aa40c6db263a0e34396547f8ed2227a3a4c3910e9151f6216855ea8f700bc1ae5479847617caa3bc6c90b721c52a3ac51b091d1f763ee8774a8e705bc099547183d62282a26c64b289951be0868132a8db489490d871123e551ae3ba87dd04e12dd631c8b74a8d3108428e855ca8cf14642b054658c7e1d0aa31c22704320f72a30c14328bf1e6c3b2545d8dd24ccaa2dc6e32665516628c833708a613b4374848aa78b192c9e254578c9a1d42a2ac5510e611ee637f88c1117e4f9441f87b9094616d42688730a8a715dc232883d10c5514631e8742a89f192c374944d866e4cca440c403110151261219448a89719249c754498e864f8417954298c9a4c6aa0ac4d926014fee326851f0ea14f6e2578514a7131dbc29d47498e6e090c3a453478a3e0cf298ec6db0e554c3611c85f29d971b2c26e871299d71dd43ee827296eb0ca42bb48bb84860bd2457c23f10f90fde30e83f691530c5c1af48a782be4e1a451c4d50e251d8637d876091431b5ca1443d78cc60f5a3c6c0d70f19226e39c938891331cdc9a3489780e65052420c5651081144639b8510912b10ec67541c3830a070a2c3c56b0b0d223e07193fa91171bfc9ed488980a64c323b5c6410ed5220632d8b7487bf0ebc1ef43dd8aca0f7243ac73b263921ce0238eca8f7315943dc40f3846e03ca42bc73910ad0bce39d82f28aef158c2bb4127806e049a2cac5650b2907be01c81ee83e300e40f841ed807207b2196c03b06590cae01d832a865f00ec19740b5806a02d2058c035016102ce01a80b2816f00d405b4143808e050a0a0c047028105160238144827f011c09f412b806e04aa062c0450189032602280c8818f0114063420580920812101c049040504b601b812c866300ec1984129806e04a21a6c04b06990d3e025834e8697012c1a5435180960d423aec7390eb9165e2b28596907322bc41c485d915e21723bdc8bb0ef5219e45d8866802b220400a4811910220423e0c8810f811e0e440878290b3220443a47db91021f6a3c5c8810f1520ce44088329037220440d4819913621ca407c89b101d1efe44d87be8f3f226c3cf479591361e52404c89b10311fc640487f08fd320243f447cd90121f3241ec8591079209e42c88268f5f21643d7487d911621f243bc88b1111217e45188a08fc7228c3f1483b914620ea409c8a310bd201e40388129097201c4254835900e20d240ec8071039213642688768fbb21343ee47c3909a1f0a3dec84d0f792036454880c8f5322a43d44763914e1d8a351c8990d4521fe44b86a28efb2254351477b911e1a8a306c87f0c1901b63be806c8eeb1dec03647738eea01b23b2c77300d900563b280148ecf1d9c00a4805900a2024a23c8c30eb10bbe39d82ee85e31cec17842f58e760bd23a3c7370e8d15e62b185788af7158c2bd457d8ac615f29a9c64126a50c76029831ca7e7108c9f94f8f8c8e3e3a0f1c73d03c51d4e39e8752a6ff08ac9bf544581de02ea987c73d261d4eee2b593baa703014c9c054438cbe4eaa1f7c05307dd483e114920ea6cf00fc9b35371845e4dc29b4c03f26d1510604c80ba84130144104420d80a20832108c05104210d7e029835e86c7014c1b1435d80a60d721adc05306b50d860298360841f014410741f7808207da05fc03d017d0c862b78320827300fc09c4135807e04d2099c03f0265033e02680ce8b6715b42d9414d809e053205ec03d0179030601e80c0826f00fc09b413b807e04ea2c4c56b0b1116362b5858c8b6315b42d845af8ada16ba2d6c56d0b5907d602081f483fb01040fe41f9808207e20fdc04103f50cee021833a8673010c19c433f80860cfa19ec04306790d060218340a64b1cdc992458b8ad6162a2c7c56b0b1d1d5e39e87568ea31cf43a854338e6e50ca9aac04126a91cd63218734a77301449dc531380864c4a3b1c763002950fe23c92a4a2bf0d7c2b7831f0d85414e82990fd0312457a22dc6c3023650ea22cc45908b600caa1ed1f9259214e4966543b8c4650ea788c15d00763c42a1dc62101524eb21efc3df0a8a11021eec6590b2d0c761ee831d06b950e635486b10e51) (ReplayFast.packedGroup 6 0x1b0a02bc057009643bc51bc4c121f1015e879804921aa012c8778a370b22168c2d5963300ae43ea08ac7b50389015e7798ef52b72556402490d5009643bc02b805900ba016c08a90e10e2228b40a6808902ca42cc0e284630f6a43a440c83170b9e15cc19e411582d2569c0a68289022a1b0a51bd0f30092435402590ef115243a4b1c935b26e243442c690fb0aea289451b84d514fd4d96044808726c958e69b8963902d21cc2b1cc14d26e200b43989637845a0832519d0f30092435402590ef1466287c26a8a712c6622a48748463216658d60848165029958ce2d185ab0e51556602490d5009643bc29c90f121f20df4aac84c1005e00c40a68087041158c60b2816921660a3c870562f83b207d29fdc6e527f558b60fc82bd046a16bab15c16d026558a62d9948b0b59589e2c782352665309e208840b184d41c68cf907103124492ae9c17126d14a2636495d2a48b4234922824d251130ee07780f707952fde5b48c3b03d62fdab12c4dd2b931bc4ae4853c8cff19fc33e862aac47219c3a156218d160c34398561fa69e02342f68730ac3b133c0b58516ac3719942eb8682ac3315b438494ff88a653fab0bd4990eb15856b0a87310a12142c346c4950d171a34307868aac2b10f42a4843b269e1cc2b09c647086a1a0a445c5651115584636d8752a8ff51fc389486790ce22aab07c8b310ee19cab06c3590e121312497c777125d582ea4c9442ac1310042da8672ac0f171438956058dca4c6a987c51f261d4dbe2b6936eac071b7c9fd53278dd24c9ab00d5d10e251f863f0889eabff1d6430382eeabfb1f8c42f8893052a118438b55fb8e2a221e42f8886abf3174c3328682abef072c27c855ea8fb073ca3e55f58aee0e94af9c82710c54cb61a08387265957c611a81fc891b09f43bd448b89161234359845728e61cb222ac6b308aa1ca4af7c387067557b61a49443118220b41ec55eb8592134439655e986922102af3c2f70ea957963298633082219caaf1c24105dd578632694ecabbf090454e4337866e1cd2437c6530de2171443755dd8dca1d52437c86f0eb1576e298855cabb31ad415a55d78c621d1aae6d5cd1181217642e8884aa83550445f55d58b8a15e4ae88714aba717142bb55d190ba227a446c7cd1119573e2db8576ab9b21dc33a55cb8c621d0aae4d32b0eb1571e31894d4ab8b104429d486fa74619ca3f8c9d9040221bc3f882c6ab8717b43e9808cab8310fc22480eb07fd56fe22385d706c1044e08981152a531c8438d86c2828f00b401381472a5156f60b487250e3e56ee0a695b9822a044c36155b7812e039c05d55b58026002c1ea80c7069656ce40e878eab5311f4ad455b188c656be07e812a87a3183c30e83ca87930f4430a83c8ab5b0f141da862a8f0b038c3c28418ab570d9c18981292b0e0caaad4c16d0269569e0b4822d05d956963cd813e8aff00d406f8764877315fc1dc833aab47036c01a804701fa1dcc3c9959eab4300b40148182ab3f062c094559d81fe06140944137855204daabfc727071a17d42c787272afe190c2fa559b8c96191cabc55998dd6163a3d2c81d0f490ff6231831306550fde1fb83fcab2f14e49805595810e1452ac9c0810a2956461df8448ab1f03c4223558d827e0044101558b87020d82ac4c60f0c3a0f32ac3c8070f3156160ba8514a61719c498555838116020c22355818b6e0cb2abfc7270bed55f61b687768eaf1b9c3ab43b187620f04315557b843e00e4023815527a155e611d838d0e4e17e2abbc15d01fa127c0a155758a2a143c36f87050d8511fe238847f0d8555ce1f380ceaae300ac05e4117822e02640c1556fa7ca1df2ab6c1170d8555ae07e8128aad307740fc55678a9e143a158c235005a0434158858103f155961148208aac7120409a5561896e0532aafc4970a1d55760858134aab71c9c176555987c613041ad5557813202f2aaac091018e02cc3c3cefd0f0d554e09395130281032604880c8aaa311f409a475ba6224cec3ad554f8e76552caa6c87d100623043ad554b8d2e1a7caa4c7592a8f4c8c177533788b254a4262814b266d551611881f8aa87054ca9a81050f121e7c0a053d580864f52782c03700763c12aa0c85f0e2954fe37684cd092154f639c8e7caa771dec44e5539908e15daa9bc0d701aa478aa9ac095018d54ce07180d921814a3e1ba836f251d54c61ba9008909b1dd442685d0aa5f113470f552daa5a33dc36c8e38aa5b1b2c3668cc2aa5751fc3a2552988b2132212ec24304b922a61bd88a8aa4f217c45f55258ebe4cac29f55238c7e1d1aa90c1710275547e3b68746aa3b1db43a2551b89a60494a8cc44d08d1545e07680c0aa2b0c0c95655138f261e72a88c0e70181543e3308758aa1b1d3c315550b824a0a526e1c4031b85542611093d0aa0f1b1c3a255058da25192a74c63929d11e0e3c1879697bb336474181eb17b91d76378875c9aef18f43a34d6b9aee100c6b5549f89a2527aa81c1e50646163aa80c6f129c953fe37686c2a9fb020409a54fb90ae34da44dc661113553e605783aaa9ef19a438483590b5953d61c685f8a9e707ac36b8578a9e31b443a254ef8de6224aa76c6e705ee4c6aa75c5010e5153a6194857ca9cf328c2018cb0a9cb1d0ca71c76d0eb920e641c88bca9c313dca6b54a78cd2529aa6fc64b29bb))) (q (q (ReplayFast.packedGroup 6 0x124b47c7752d1b1fec16b568b8056033aaa8c1712aa14cfe042933e83af08540eb81f0ad13114c27886df09215a1e40d93d100060d2a08ac0e102295a1622384412d07191c1e7568183824dec094567f86f60fcca47534b81ee4d2ab3ec03b06e24f42b3dc095018959e624f8f34acef027c9d65675893e550e06a9542ace73d1c29c8f44ace314e47e44fc1acc63f02b37c0d51dcd597623e81649fdf3bec0ae8f6a9c4716f47114fed8742037c05b4ce382a203f409f4cdf8ad615b466f8ce30b7a33827d2cfed1fde0dbc8044f8bacba3e947c5566d82c20564785566ba7a21e5c09456699e7e061c75e5667a7a21c443fc82dcaa8b15ac2b89544accb05c423e8516a68f039406b8ee699df4d1c19d416582ca042409a4ce999de33a2b31cf03051e3dfab30c0eb012e597e1df80bcacbb088410d8f789fdb0ddc1b98fecacb73c0c0c28f3e9687036c0718ec2967f2cfc5a15659890a0f0c19f5657803e01c405e56558552173ab29c6a926355946804853920353ede04b80ce9f233e447db82171f413e46112821b1f212d661bf8b58ac9f401c29c9016ac9b3c2c29c8f08ac973da40c28f449def3c1c24f8ef69e23061407f8f10ac932894818486f8c5e21ba512c56b0ada2892717c16d0275389e71385b71c5d591e0a08f7109c955860858138944b2894ab096458b7a17145a44cef8b6e33ba0b4c16502d1590e9b680c4ac831dfc0e055a5ab4a1ec22e7c56b0ae2173a59fc56b0ada2cfc2dc8b3cac7f009c05e478d809209643c64f638aea3d8ab1ec153028158ee40887a0ac73012c0238f26ac6703846755631804e04cab16c6b10d7a15b42b784cb09920f8c1ae55bda062564680f87111fa955862b5856d16a216e45a5555981960feaa29c56b0ae208d40fc53658c720ca4a2953139fe2118c80f4fc38ad615bc23c833c96b315b42b784af06bd2d4e77e80b0969b233c468808c94e3407c80685391ee928fe1db8a3787060cea519c2bf1e3528b67c58f13051e3f4a512c56b0ada287e5a68b590b6e2d4a50ac16f0275260e1c180f1077611224bcc92110e9231e763818b1e1921667be85751f8521160789590822b1ddc08a47dd8fba09ba3bcc0f10881173e11981f88b571b5c2ba829289133fec80b849f1e610d5604480870be50a7e23e952082cf0e2c34080f7088d0176329805b8de21d6202ac04700aa42e202cc77909c9015677a8ef30096012487790d5053e168c2d5805500b21ca439584b72b7901667798ef50092435402590ef053e16ac02a95b900b2130c8794059891215cc02c804921aa569c8708ef31dea012c877829f0b560154adc85a321f6164402e805b0e22173c42c884906aa059c0a6448980b2012486a95a721c23bcc77a804b21de0a7c2d580552b72168c87d82bd21a212248798711130658c42d4c28f0b0b04cc85944bd83c20a2a244c04921aa3bcc77a804b21de0a7c2d580552b72130a02ac04b21de012486a829f0b4643ec2d5805900aa3bd477986ad0dbe1ba4ad382bd21c2434424490f308fe120c874897921650a7e02490d5009643bc77a8ef3053e083401681e10b0a12f49b2814c8b0b012c877804921aa0a7c106802d098643cc9ad90d100b2015436f86e92b4e438424490fb070217d2244c6e90dbe161438890e91306122414790b2898705acab0429f809243549ad90d1009643bc0458087053e43cc25b835f005e053214fc04921aa08b4870822f21f6021c02c84d10e221cc44c1828f216605a6084813280b3012c8778a370092435402590ef00b20a7c0b4816b26ca438487985a30e2243ea02cc055051a11740038059053e04c40b390b3108a1e4c095429f853e0154376804921aa012c8778ef51de6231a0b3c05508ba016402e816702d64334879955909d50d5602a845d009643bc02c805d092e12dc27390f2853f0a7c02590ef06fe0dec04480550dda1244229845702990a7e04480550dda012c8778ef51de604241aa90e1053e130a1aac055009643bc1bf808b0112021437683548b0b1c442ba8a7e83870c5c19e4055809643bc51b805480af2044424405580ae012486a804b21de01549b890fb146643cc2c2808901160dec0a690e9005a0444084820d217a42cc2d48463145a285438884d921c2287cad381d1051a070c8664585946643cc02590ef009243549b890fb0b0a05340b3816502d242cc87087310e2228b451f846309a643a487b8a71062e523c19c8531076e157a2c2c057009643bc017802d02120d7c85985a90b0a1bac19e90e908c628b451287110aea438415590d08b0b015c02490d52b4e43843888a2d1306118c14790e921a2161419e45a9809643bc02490d50b521a9437093130dba58b487490d108c615d45124a33809643bc02490d526e243ec02b816b06fe053428981090dc24c4c39286dd216643a487082bd21a225e6147857512f1015e02490d5009643bc77a8ef300ae05ac25b837f118f053401795b90b560d7a02bc04b21de28dc02490d5118e08b4117873121c243cc87d8711145a015c8668a3f03a2134c51948c780ae433446390e10612438a463c057219a073402b90cd02ce0d5602490d5009643bc77a8ef306aa083401681e1098712f40a64355a1e6012486a804b21de013c77a8ef30b4616acb1990fb2b721c440a688c706aa023225ec4bd0986) (ReplayFast.packedGroup 6 0x1bd42524339870e0ce2bd7c3930799094e057864104a50eae1c883aaa78f190443e4ea982de557274fc655278d3a567548e950b723a7a751c5c51d455eb643b8676abab18bcaea57abad6202f2bd4c77b10b55e9e07780c0af4b183c30e83c6af47195c33a41f383e600cabcbd7932f2e0ce2bd0d6b128895e7e036883508315e7636e85d5293616242c6837b062e192c19c4b5f96be2cb437a84d50e2d5e6e0789440af3316f47495627ac4e17dc9995797af26022c1c381f50b114eee31a8252a62b4eec2c493150b1d5e56043822d026a0ae2bc9c58f2c4e07d2707c6f10df6383abc8c6470cce0e4c9f983f52b6e070c1e5578f813202fa3f7c2010586096c9c587eeabb31a94aec578d81960fdabc5c2610d155e2609e81b6aefb1d0c9f09390aa831714aa0805ca73308049cc977cab9b194c317805d0b8a5732bc3c23f28695e1631c856303d608fc43c87c5263d5e0e36b85c52e5557eeafd8674af031f3445b49878876261abbfd4d527c221d2bbec5b713b1578e13f95e29c471714711572b859e1bdc38a56af82b25abaae1c5eb2b8555d62b69574a66f14cc99b46018c621802adfc5492b7d5c161b89704ad030564b404f4b82ba3d2ab5ec3672d795a1e0aa972a88e3012cb43445588e211528afc05322bd5dee37e880480af0dac02b4f5d820a3d72abbc36b2aed5cc63789730ab6b0364ada414780f6051aad1c1532b4557b632f95ecaaff08ecabf47f18e021fc2aa5c6032a955d961bc9764aeb3056cbac569582b65a52b8ec0d92e395a4e06e9692ad530364b5456a586e65a92b4bc1572d2d567e0ac959eaaab034caaa43fd86d60ff2ad8c1572b6157de29795f6a8fb14c4a3e548d8e0a5232a3bc6f328ed5dd60b5977487730e2c1dc575187025d42b6bc1752dad54fe097953eaac705c4ab1555b8476556ab56c3872d595c0e1179702ad830e14b6056cb8aaa5b2a944c62f251104de0b781369117196c44555f98c8657e2064c0d301915d3e11881f6aa6f0364a9b553381ca54caa31c6f928c5513636e944c87bb1be41ee487382a221cab21c22b0419526606b82712c861f5202ac04500a9070e1bd81c29f6f039c7db4fc3870a3f0a987c64d261d523e1bd948e863b0df418e41e38c26078a9c0c37b2701483e020920e900b20149c84601a9324d32144c2892e9d0cd62f183348bf717ec3009548aef30e3428b53ef846e4fbaab8d57106755dde1c58681047217e202bc1570626127c197805709cd5dd625c814c855b05bc09d82ad2d9d5c9e19c972706795dce07880c0aee31ba42c6576f86fa0f8c1b045b18e1216c2bb6c04702ae1ddaa6ec1f529ba07dabb5c6dd0b115da60b18776aecf5c1c09a576582c61c4427557638076203c3bb976180120caabafc0ef28815d7630f862907fd5d6e3bf810eaeb30a3c096575781e20efcaab55bf87c612bcadf8514aeab1ecc0df534b8fb61eda053c2392695029605380a50c555d4e07a8448aea316741f2835cae9f0a1c019574d806207daab2c1d92ac95d2e1f5974981d61102a00c6670726191c31542c785020b1ca0082eeae0b5c14195574787220e92ba2c69908c95d0e9d28676ae831b6ca2b573fa9aa09f4a60573d8d561acc396573b86fa0d72b9cc645271d58eea9a81052c75564e0429592ae6f1b4cb0b57358bae1cc2b99c56f0ad60cf2ae7c62f2b9d4f5632382390d024f541e357318d8e585a420c3490b722102ab5c1512ad55cbe09a961902655cb69e8884909d10c6619c96f106320fd2b95c2d92dc604faab6c35b2d6e0d7a08cc1192ad95ca60489728a64f192c993572981a602cab93c64b0b115c9618996e6ae470dcc9e8572180760dbc9e85641ac8202cab8fc37f01195c7604a96a8ae37061c01a80e32d9b054cb66471f8e3e1c940865719809624bab8bc37d07ce0d6a7a5c1291e96139ab8ac351103a01b2b89c7b70381597e078965eae23062404980df1db65baab87d57d0f1254d2b86c55102ea145aa9fc02700420064016953eae171e941a75709851a04aab1dd331027d55de23183132aee58ec1975707804e02eab82c05709c9556e0bb955aae07168c106570183125ba2b7fc38706795bf61c0835eadf70f0c05e56f982ee1c9c1c68512ab4b56940df56f7824e5bd69bd81beade703b405d56f1862e0dec19c56ef87761102b76c3850a1d5bae06f83a101655ba604980b2adcf0da41a54f5d82a63d740a056e584760232b71c7fb0f455b8604880d3018d5b7e2f096dd8c861a12b6dc11102995b6608484c2adaf0e242aa8514adab042caa8557d809655f2b69c01900420232b68c017003e0232b61d6c302695b3e086813485570aac14e86c2ad9b011c9e956cb871203d422056c986320ceab63c00b01655b1609996c3a6ee0432b60c3c308f20ce2b5fc7070e0a0d7ab5ec04b06265212b5dc23b0be95ae62168f32ad6f19a42d7559d82b25672b5ac11903055ace1539366ad63026c04e862aad5f00dc0e387b30f6a1e4c3bb800702515ab62c1833aad5708a4b1756a987aa031ab35c0372cd55a9e01b815d06ea59aab52c3130b260d32ab1c10b2ac55a8e28d95dcad43114c267569f807a03b4046481786ce0c4c1a5832b101a205ab4ec6c70e855a6e18d833ead33190c7cf5697893e0502b4ac0ff051e049ab49c24d016916062c082bcad23)) (q (ReplayFast.packedGroup 6 0x606442f87e30d46112c23086e5177e0b3cb95829505261c5c2da811d03ca134424784910e9e147c191982f050217ecaa48b6d0482530c0f5977b100630b455f8605104a53e25dfcbf71705118617b8461177e2dfc5fbd3cb29852efe17b82810dee606442f87e32a921184167972b052616d40f28bf7273e57f45df9783178557f6afe81eb1c492fde0f28645305e2fda9e5d3e711864faa402c359099d1186230880497f3199c9e5446188c261dc37b86cb09ba0a04c0c885f0e2616d4351844d2a96552417b8bf8b133102c29d4c018cbe32c25fccb6317f20904bbd86590cbe3004a7b8bf4b1070904c4c446188c2201637b86cb31060a04aa48c5088c30bdc2308805313622f402e8b34b1374c84a618aaa900b201440093e70fc6230cc3c805d199d2016a61954b17051186322846105fa506a38cc2431009118632282f70d961bdc140873b31362aaca6188010fc6217c56782cf052a0a4c0f281eb16621b8c2c485b50ba61c6423094ef1665626e17b989b29864e441218b6cb1371bdc40093e70fc6230cc3c98331955620e37b9880b0f31b2c1409878986719846195881850217ec3a1988131056266329977ab12f185430e8684b12b020c04082ec9867197c6195893a6fa0c3ac48c4350d15623e29795f70abe13d424a588d886a1572c45c8bd2642530c5ec57c58ac60ca4be245699f6e06da141c56905061dea5afc6cb0e1a2b5c1678b5eb1135ef4ae89782afeb1b2cbfa5887847e099c1295885b0ee34cac1fc6cb0ac660fa0f9c6430dd607ca9ddc243015e099c17787712775620e2fd9616b10322ac303933b2721612e1c9984ab0ef61dc730533585ee1b9ca7693350ea961b6365986cb0ff090c436587d8e125242c3dc2812a9161de37b98619b166184c3b58758bf661d2c3cc2cf2a1561deaa48c46b0eb585c303886d90da0bbab00c6cb06525802c39c7e305255ec636597b0a6e708dc9b95871810209e2c37c5632982509ac36c2cf04fa542ac35c35706415fce26a86cb2fe5524699996f1292160febd497bcabfb60fc02e554b859e0a04378873b3032552cafe445f88be01723f6c2412ef50b0e10088010fda0b0ac34c1e504a94f2e21193cab0cf3c744ec586587161102300c6530c0160f6121983cb0c71134a6388beb0c3362c1408d32b0bf0904a8293e105dd58062e2960125114f1e1c893c6b0bb08bc107585b84025f52c2cc83d08d1615e32993aab0ab18ec3065853814a060abc8c4232f212236365844d111961462b685ef20614fd6317826729e64fd4a1a57f5889a5fd2c27c27f05315fce3bd8837113a5fcac26c1eb29e621864308298b097199c21197f103860f1abc5c0af065218ec48588250f922dd41d682530b6a1004bc5512583d64492c24d82d2145500e37a9402b08f09fc3789548b08b06148a955498cc2090caa454038d96113426a877b2805610e13395cc88bf17142b186f10e721b2c46088bf1216217c22f8892b0834cec42d583f917a4c84af1583d8cc60e4443c583b844e4f4ac1cc6612e6160de3219332b06b22c441d8468b067197c3ac57bf8aca5efac18c6590b3150be120863f285d3a062e28e80995b32b464e582f8dc6162266cc83d0f9532b666c8405195960b6bb997a70d1160ae3228750aefb0904bbe41f3867207cac14c2a10d85609e98887c4aa9f197c1c8954eb04b1a8417758238cc2585ac10d3531cad1ff602e87fd2f79607e1008598b03b199c21186868d471ce435158098e764c84c0457f188465fc4bd758178cc2605ac0dc6530c62585a9cdc6612735606640098188d47552c351889327ce606645f95feaa971824aa558178cbe30c2a8ed51d0eb1605696692c308c64512c09c09101a602d2c08c3850a2d603e35584ceb01b04948a2580ba43e455c0c590a6b0135fac44858078ba61a1abd7c64708465ebac02c31f06b5600e211839307950d061c183409ba318f46e85801876618aabffd45f02815ff605297ba97c32f842dc8be4af735de41c697b8891b1bdc246488d8dea54ec4465747870a0d0299ed33d2e8d215643b8854aff719242c757f9a6ea143219cc0430082163a0f9c1f306715fde0b584ceaf631134bd844a5889a1292a77c56529dd5fd626a97f3911a5f86bf08464afe356dc1fc57efad6202fabebc2810da25f5abf6c6d10e6e1134a6357eb8c121a7c17757d7889a5f5abf4c57506595f9e36e9792afcb0ddc3bb57e386525d1abf0c5b506464ccabefcbe30b6e2faabeec7050b595f6e1c8887cafb31f6c3d047498c7a198c3a457d78e06226222fc71308be4a223e0c05100a616ca101c2030f821e82afec6f704fa57f2beac6510b7a1bcc2cb56418126036c0c39640afa7192c99957d1806e00ec23547158b7a1bcc38a57cf8caa19d2a63c565298d5f360868138a82300bc0189410af974e5c4ec57c9a7ca222abe3c63b0aed005600a87a0af8b1194be1c83d10fd5f062b2865b10f95efe32d8878911b1b2c44654d1889a5342bdec3292511228e99d8836911b1bd44514677911a19dabddc11903055ee604385f8af6f18d40f585c52baa15e434d93feaf6b19542e2862f06521014944885d90ba19ca8a0d2ab142a4502bd9c32308d5531e37f88928f7b4e2c43b825b0cea07fca6347678f7a1d9abd8c4d508d157f636595fc8673566419c8588894b) (q (ReplayFast.packedGroup 6 0x13649c447638c8e1d8aaa5c0fd2cd554ee2b59850aa570dccbf454f386d256d20a3c073028d18162968604a9d3190caa554c98daa53a2a3bc6f930614ffe323980296eb1b545ba53df8c7653ca9c9c64529d93c769af808d009a0fda755c6d32e7d3a7601c96909bc716e4ae894769baf18eca7981eb27fd33663238684998f16e474b4b5fa7be4872541d8a71e3a616a161c2810586629a4c4d393314d22361c484408fd30bf434447e18486577a1cac435079a0f24ac483952dfe584a3b1c4350d11182610083d68b9b108c1fa458d83be08422c4c18b2aa9159e118830e85071b9ca2b411f8fd20b4cc5b858d0cda1b2c16986f705021cec6eb858930de54ac3a288b1115620ec42f889329924cec14197d108d2119438b87130c12159c191837305a216d42e688710ec6190c99986eb15ae262408f4763969e2a0c08fc11f05ea05fc3b145899bae3aac2c686cb05a61bdc140873b198e22345b08de32a761f84be286090aca33e474e8ea70dd6190c2e9858926662fc40f28323263e3364232488d9bae16343f4845d05a61c3444685630aca4074812850d0a9e39acafc8e72911b163432294ed1bae3aac3f486cb05a61bdc140873b11221dec446889f0fbe16d45af9879316262d4c514cc78fd20b4c5968e550fc21914663553b8b1a0b4c36586f70e7613541408eab1bc65f1474e864311225fcc44f86eb31513aae755858d05a660fc140985f15653aae75582d31cfd3aae6eb858d0c8e1fa4365845d05a61bdc38682810e7653b4755850d203a224444f972b16bd3aae2c6864729da1fa436582d30dee0a0439d851d204a224c448877b1002227c3ef98a716be61e46034dd78fd20b4c26a8e468b1b1fa416998b70b191d5e32687568b1b1b2c37b82810e76375c449858d11621d126ebd78330ee137438687e908ba143480e458db0d25e0cc3b84dd0d960b4c37b82810e76224c448877b111a1f1c44f88370b6a1c5c23282cf0646375c7558cf92a763a742c6864b0dd65f826ebd78330ee137436586f70e760a04449885330d2223416997f53142375c37186492fc1375e6eb95c51d2d5fd614086cb0e761bdc3bd88371122227cc34978330ee1934c5286e32fe9629626e86cb0dee0b4c140873b314a54ec73558a585a639e2c34c7e905a6391abf0c4dd0d962244bf0458d9d562d846f18e9d19f218cc3758bf10b1a09040579868abcf1b9caf344a78096011c25357838fd21b2c22e82d30dee0a0439d98b72f061cfcc5c98a50a5222c48128892b1731b2c37b82d30fd262dc39d828130de391c59d8e6b09aa1d143f0864b11623354375883b10be5fd2bc1c2d32f0639fc3f482d30dee391c73c8dcf16761354b0087e11cd662bc66a4cc7a9da331abc1c2d31cfe0b4c3f498b70d961bdc140873b0a3a1934a418757204a22443bd889f0fbe2d7cc3c8cc709aa5e0ac5bc44d1c8d0ce632483389043208429d458b8ba6162ac5ac64529da2e2c120982f180e0794c5387718ee24c7ac59c081088162c632294ed194d52c604294b08eaf0bdc3ab533d87224cf2443c5c52c0e221c4525889a7c2629ac3ec63110d91fa61698b3b0fd260fe16986cb307e5cae169864529da3354c3c972b0fbd1fa616986cb0fd260fe73f87452f6f22acb95d33b2c1b629c62947e98fd211741698b3b30ee13743f0933519a91f8636586f7059e61e43f08716914b195420586728fd30b4c73c86cb0dee1c34140873b2f6e373c3f486491cd660fcc4496010b8a5ed42258cd509a237f417b852d25aa58342f747e985a61b2cbdb8dcf16761174a768cd530f262243f48e6b114a1b8cc3e972aaf6f193428e94ed290633547358bdb059e5edac57c64929d93b2e32486e309ba1b2c41d885f1d9562b619185b528b554ae37b82cf2a561c5ac55d88f0d1562a638b82cf19f1629e140940ab14b1d0ca2886311bbd5f863bd889f106e3b2ebf08ecab1473394be28ca6b0fb16d42de987d1ce5628636585c52f8a377abc1ccf319ca54ee2b1953b2c0d554e07e95529d3f18cc74f48058e122012ae8d5d12f0561ce70984d91c19601e18b833a985b1e54ab542d3a7d630b4169988aafb7199c1fc56478712564c22055cd8ca619ca9e3c65f278d552e332980695f718f431b8afaaa8318dca7254a1913e528444e534ba69606fa944c1572c8d2fde363860090fb18f4bed486f8c3a0f3a230c73b0cc2090c43e445f8d920a0416781eb2bc661cc40043158d9a5caa169c31500ba2304485846108be4c3c22e8bf72a9655044379289082200ec4f882d2aa9711849a85541b1460c525fbc31500ba22f499094c308c2117cb518bce862b118422f86e50ea62fdc5ea42d380ba230448588bf0dee0a0439d85630d925734aa0886f2512224c07282d305a2105418a948488bf552c22f98a11775117e23093510502117cc51cbd13143017445e93212985552eaa586f70502627eaa48c4caa97552c37b8281313b552461b554baa961914a7686f730f62feab03c6c92c0d576e2088c988ecf10acaed41ef8ece07bac4dc04f0292261ac0cc32309255e0e36486390af157f6372875288c330b4230988b27d553e69c084caa837136429d4c2d8dee30b29e5d4b3025530b63639880977f16f4445460588a6181255fc64528351816276960c88c30bdc23086cd177d118617b82810dee) (ReplayFast.packedGroup 6 0x3ea413397de98c715ac2b68c6918da16dc6314ea59d4a35741008c70b2ab3e647fa4e9bb2aa3d9a663ce9b0ad615b473a8cc71d4154c6a98837906ee400aa98d531203528fe2b5856f147d3e6680485931f3165567aa85931ee56546ca890309fd715b42b896369f073fac2ba8f82b2a715ac2b68e391c5565467d185931ffd2a3e4de8a8f04022552ca7c2a7142965368188ff10aea3e32b1fc13b28e61464b1f4bed9d2e2fb4679594b9c660804690590d9b3e61045ef4c07b2960b8ca29990d32960b8ca29856d0ae208ec106856b329a3e8c7c68201180e318aca6c56b1aa2652c1719453190e3e340f58b98b21b15ac2b68e9319da64345f54f8184761ac42b5856d0d5251e47c0993c980f301c0f58b78b29715b42b585ef047663f430c861106021a22ca4d937114d61069ef98412bc5651e0779945ada202ea79dcf3b3287062c0c38ef8b28308ecc7e592584724f3a5f1c56b0ada64945f1593f8c4215ac308856f19de0f3419d593d8c3218443445313a6263c5a7a9ceb51eb209347a9593b845e083279dcf3b1df551263679448b2733e9c7be824d1d7564de10f82231ef564ce2b68571326564d61918490b26709d410659318c321844342592f8d621aa4396592d9f26164c7e2592b87760ceac94c56d0ade12dc1af4f959ef215d47ca592789025e62c92cbef0b722faac91c519067538e671985b91c713d8e7b18f52b2430a3c7c3591f8ca21954703591d84fe0a4ac8dcf8d1f76093476759199f1a3f541478f16b22f08bc9dc59158d621af435f86b70d5206640c9845ab227021404185f2b17715b42b798ba9d3715b474d57df8ad615b4bef5799870a5cca74dce9b0b8a16dc7524e9b8ad615b4bcc8e9ab22319c47dd590f8ad615c4ba74bed83d62fb2c86c1eb1f19642e005959eb21316e4a9d59078e5a0e349865677822259dac82c6b10ad615b435485ef045e1cb4c81c38d0be56406a5898ff8712111a9fac23f27e963f61c593cea8eb114c27686e528e963ee67b8ce50b7233b2c7cccf916c2049471d58f79c6e38e42e28e2ab1eb036c0ac818b037d63ce29784c6a7e30e249f858f1a77a4ebca3b58efa3ae41b412691eab10b621472e58eda43e4bfc29c92f8b1d700fc01e8041224e41dc0c591d6b1d30dcca2f4319870e0c62c73c4f10e5120ae440882b1115639631e86c70b7a583ca2858e38bd617b404658e18d4a1aacc6a58df88420fda978d2fb25e20f5487c53d78cce014c026839327ad57b61c895ecb1bb427c8de818922a1016e32f805ab1b70dfc1c483f4afbb175cbee58d986fe130c25b802f06b5635e0ad82dd0fea1e4c3dd812b002207c2c6ac04f00a6133ac69c9d91b1d6346278852aae3f014cb8f5633844658cac67c2f72d4563369c084c69f3b15c41088f9ca68b19749a258cb84826156330868eb05f08fc98f554790061a54a0546778c66195c133867704a54ed64139854a72b174cc17489986fa0d7a351c6ff27291a7e99d98a68d3b113437d86a285871c0416145b3abc64c8ca2143598ada1c241ac8669100a1b0c2d995b909791a462b18637276a509a2ffc8ab0e8d0eb634e86910d2e1a7c44c42f384860bca1d3c3ad0bfe0e9a9e7c56d0ad617d29c6d3cf038d1a3e9c6868f0d2a551a347c7590d1e4e32affc6fd2bfd61562b1873b04826152306c5630c720e443065345b14e08049a2825ab19308d40fb53958cb64e52b0bc6f92c2d631e36c81250531631631e94d4b187026401958c18dc2010401f82b8884b1094aac45f9a41e16cc2fc85aeaf2b08a4bca48418cb6210299ec563267917361c985cc8b93047c6914327864e17242bb58bfa7c2509ac5ec6652c5162ee1c0835cb07b1cecc1e553983b60922376c6372a72509a373c525260d1b8637086e70dda62946cb58b9823e3462376c6e70dda387ac5ac6830d0a03dc22058b1a52615d491d58a9ad6202ea251c6f50945629608f8d3cb147047c68858a1823e3422c40c2d31a2561e668a82d31ae51bae12a80dd04a11b9e37086eb0dc21b9cc3bcd3b05a63652c34c2d3181961461698d3a89bb1374c424c1b8cbe198460d554185a62b8aa93c6530cc230f2375c6f10dd61b14aa04e358de20174a9396068dc361443758e3530d21b84a1388ab26224fac69c586f8eda1d7aa8cc4d32a3161a63708d92a67b0ca431c933caa9b1ce432f83912a994cf6201933ca0031ce414090012721616e329875eb0b316dc44558518dc21b9c73d583f81ee110ac18cb75108e1d0ac01c4d325415bde0ac96f69c6b1b8473e46eb8dd638d43708e66afeb1bf4c404e358dda1bac70a86eb189238d445593112fea1bc4a874e358dd638d4a828bd08bf30e0411a85f8858b0dbc16251998cc2090c8cc94f0afeb1bac7354e358dce1bac7344c358caa195c61a4e279c4a38d42dc8e2c9c47388c7134e998b7a16dc74c57f38a021b7c39657e98bc21a2abf0c05d08221112be2c3f527d30dfc1af45878c861784b6f94370b0e1a0c9f4872aadcb0e2cb725783a67e2232b9fc40b0c6214ec4568742ae574c449d0489184fa1b64448569187120fdab09c45309e21322ac6c22b0f7f077c104479f8f3e1efcac655df81220312ae8c6db0ea14f2e903921b08c644820aec15d01fe4f2aae2c79702554d0e0578641268556d6c2c87e6ab13009c0408132a713))))) (q (q (q (ReplayFast.packedGroup 6 0x15ac308856d161616ec58444c58c321884308856d27020fec5ac8683287259220f4c20b1fe207a4262900c9d7b15ac2b7845d067e40141cd83c32e523b0a262cebd0ad615bc1c184c506753e260a8954a9d7b52cc76743438ad615b41a1468186d65da2262c39b2aa90d0e340930c83d30d0c10580c30c32188420083f903d23fc47b683430ad615bc58484c50b6a0e1c6778aa78dda2c42262c56d161615ac58486190c223dcc74d85b7161a3c9c34341e99fe256447f8820b0c420d0c30c80c308020fe40f48aa71f86065435886bd098a063c2448b02954f15b4585856b1612186431086110ade0f3419d83870b76408a0f4c62106861864061840107f23fc446d80430c2250ec90481e9079a3af20f4cff10686188430c80c308020fe446d804328764824b2186b10d7a1aa435f86b708b603ec06c80451f8607a40cd901683d311740cd8aa70ad62c242b88f0f2d4e084c0f481f71f11590e35880c30d7a1aa446d86bf00861adc22d856b0ade5bfcbcc8b0103361314581901709aa1ca4587520986861ac435e856b0ade649c08484cb1606122490484850a8e0cfc5808b070736134caaa8ec4a413404c24f8f2c88d711342354ebd8d7a15ac2b786a9067e0cec1c2848e8b7716dc3418b0c84173fc42dd8ebd04163db42b5856f07860cec04280c08417011406186b10c3218842b5856f0d523ad401a8f3b01a6649c7b68f5f1ed628fcb298485329e48247b483f91ece0cfcb7f8f5b0e5e0f541cd8f7302c61c441054ebd8b763fc42b5856f2c86409c7e18a3f1d7a1214b7f93371fca1ac4354994f06161cb479fd5bd1cea3c0e818991120193af679f82ff1e06062475e5653947e010c30c86210d7a1afc2b5856d00a64e0445481c328760fec24284c102353cfe17f8f3ea66f186430886828297188c31080a900861ac435e86bf0d6e15b42b886a900a622a4a1d814b266e649c22d56439fe256460769591204d588e24f8f36ab230f0c06054db8e5a52de30c856b0c2215b42f799250d1152ce2b5856f070664aa2ddc5bb2059381680383d51ff51bb636786ec9c0715ac2b78099078652dcb7d4103809e044408145bb832a3dd2105c56b0ada381470185b70b76082a9d6d733274b022409a47878f0e02c29c3c37f32514d2e35886bd1fa3013c02984ca9f530134a6d4f7987125992750c1711d3b0e2428a4d5db29e4c6a6acc1092759321e3088c869a3311f42924d1188fa653a643c6a90ea1226607883bf01810c9e0268ea085af15b42b7889883e30efc29141ed89ca137427441038ae215bc01e98c28203024c06e80b0800f1ed43fb87b30f761e4c0ad8037043e0a3cbac812705ba0b5c00380110206040437b86cb0eee07b40f8877b0c76216c1934bed8ad615c4c644be5812e5112137c0e1269609ba5ccc6190c2264ccc8b8684937b194c32c8be4937708bcc7e49b98d621aa4c82872a936f16e42db8e74916f19d49d295ca912b1ac4354872b0e5a05c4c7146f38ad622dc6a88bed0d621aa47d486f30e5616d46ae889505ee2e6464398411a09225645b8fa90de62fb435886a90e5a1cac2b68d570ad6354430c86111abe18dc36789b70d12225468896231375225635886a917da1cac2f6872d137226f430c86110d1222546a3856b1aa2357c36786370b6a15b46ab98311a42505ca168d312b8620ac5068d18937716d44de842308723464ae1888b09fa34c24dbc56b116e354436786371f521bcc35886a917da1cac396838d0b6a1c342b68d57136e26ec30c86210c2215bc6ac85f304263a747bc8fd11a8e5fcc27b8d212dfe34c4b7e98311a220f1c2a1874307ea22ccbe48d189fa33eec7ea8f75201a03840af8415270d3de62b68d570ca215ac6a886370b6a1004b0794269d3b22dc7d486f305fe357635886a917da1cac396838d137a15ac6a886bf0c2215b498d830f02ea3a746ae85f29d3b1864308868901ea570a379cfa90ad622dc6a88bed0c321afc30886a90de63de4342868931fa357611a82b517323f4464346f38ada22dc6ab856b1aa235742dc953b05fe22dc6ae8fa90c32184433699310d12645cc7e8213046a1bcc2b58d510d9215b46ab85b9136e26ec5f68fbb1faa3e347d18f75203e03840af94b31abe18dca1388b3121615dc1b88e9d03d633aaa59c56b29663542379c56d116e355c379856b1aa21b242dc84d11f1a1c4c44f8769284e357ca59c2f7173207ac6434fa985fa3f927bcc56d1aae15ac6a899091ab93d56358856b0ada1aa4c83872a9e4f15b42b89642946728cc7ad4f21825a012c1b694b29d4b11f42874ea1807e15c42b7809f021600ca663c6310c6e3a5a634c24110d922de45b8c5298c71ec40df4c078d7e2f8e2b585710d525d3c15a4a8f9e423cd42c98f26946728cc7aa4a8d8c22594a45bc8b70ada15c41088c071f4522de54682810ada15aca05880327ce4f9445b89d91d262a3c30894ed0ad615b47498beb308233b2547d4271d4d2a362b6857104223e8c35886a917da16d43958cc70c2218643428be3321e1a0c35f856b0ada2a3c1008ea51d262a34ac8811f08be0e24ca998fb092a04c415c4c079b1e08046124bed980e40c47f58c070c3215ac308856d18c631a41808685198e3a846ac82e30402173c5f68f7898d30c046318611180e18643428c6c98c719b463182fb0602) (ReplayFast.packedGroup 6 0x26dc47883270d621aa439780691c0a54c40f490271fe2121422e8a3f00d229ec8018f0b1d8a038c7018a850ee659cc3c9959c94f7409c7f8848508ba28fc03481b90e2229ec29c964d1d860f0c70195112c9659cc6ec8a7f81fe59aa53dd0271fe2121422e8a3f00d22a1472e80e31bb21464a888ec2936f1ac4354872f0c3215ac308856d006e3754785990f0e221a1c53d41e99fe2409c47883270d621aa43978a3f0c3215ac308856d008a07a43888a7f150e1a0c4db41e99d8a07a47744a85a04e01a47f8877300da1e4c42597651e163b14ace8e031e8d28f67f8902711e20c9c35886a90e5e01a47028a3f2a6215ac2b7833f03860e6c1e18ec11d8a3b0c75d804b0e2214e40718a3d02ca3abc01b8e6e947b3b040258ec50d621af42658eb1093e28f4b9648f18ad615c410988f1044e08840fb8f7c91e3084c2b685711fa608641068fa0864f2a1403480db1c0a3fc48138a3f2a620c9c2dd88f108ba1214b578f1291e301a406d80351fe215ac0e197191ff916ee0348ff10316061c78988f11e990c9e81380691fe20c9c2dd818b030e3c0479e88f1890a042c9d645bb9fe2409c51f8327150a01a406d80350d621aa43978e052a622cfcb8c8fc4864f2a1403480db006a1ac4354872f1c0a3fc48138a3f2a6215ac2b78e510b763c2c2429733067e070c044839b1fee5574abe8f470f02061c19345bb80d2036c01a8ff10ad615bc3888e5d11e2061c2dd8f8708ba12149fe804b1e0d3e1e51f856b0ade5ccc19f808907363af4737804b2c7205947834e6f8ad615b40368835083e39bc2db8e669d7b3c24aae8f4491e31c4447880689ca32a1403480db006a1ac4354872f1c0a3fc48138a3f2a62062c59f8e510e2223c6478892e9ca33af47fb4b3f8ad615bc1bd81c30676146459f4a8580d238147f89027147e54c42b5856d2c9e5944542964d1ca23f241138ebd1fee22a40e184c108ba568c7954ebd844e01a40c580db006a3fc42b58571009655f43b987810f263af422e812d2eb20a340fd8f869d7b00d43b987930ad615c42b79733067e022c1cd80b30016049c0fb99209ca301a47f89027147e5944542964d0316593c06d80350d621aa43978e052a62010c35e856d0a723f1c388822719b23e147fa804b2afa1dcc3c087931ff611742698ebd2e663b9c03b808b2cee4ee426599551ca13feeab581a71e513e160348ff10ad615b445481c309821174ad18f2899b301a40c58ff1204e28fcb2780db015615b4b398cd91fea4e041f9965299b303fc04980350ad615bc025957d2cd61e0422e8cd901652a1603480db006a38147f89027147e15ac2b784852e660cfc0e1808907365574b398093030e02cc3c08a852afa3fdc29c8ff4950b3e14113967094f72a144db8a7a864f02ccb9480931dd20c9c7a34fab9d6e595475d4f85844e08847e396551f093e5e24f8f290362401a786cf49030a3c326acc04f1ab13e0636b984c9dff0dd420c93f909c9223e2b5856d279e17cc386866d111d3bee02580491f2d38160b08ddb82be3f226ecc0e32cdd375601b80391dfd339e80d96791ff9337e2b5856d1bb2376c2e28dd491a315b466f88d1136e17146734ce9820a4a2266cc39b067d07a61e1951080d301a40f48f74985b0abca294b098a8e40b255bc56b0ade0e1cc9196fe954f6444818411b8ae215bc026809700661af435f81970322046a468c56d19d2337a2ddc37b3246070a105c04d092907a60ce8ef282971a0cb2440699fe2082c0a581e91fe201a4b9983830ada0f4c9c0856f0ad65bfc0c797990d621aa499b8729144901a67f880690b751e5699b8a248b7715b41e99381034238120c7d00907aa3ff2034cff100d228fc1c1856b0ade0ceca5985bb031d170e0a895528b7703d41e986bd0d52123c2aa84470c321afc2b585710d520bfc181830519b20adcc6484c59f8223420c7c04301866452034cff12966030c0218069009e04240c7943a80d33fc4c93856b0ade0e0c19d839b296615b41e993810d621af426580690f025ca42628ec880d33fc4c93856d07a64e041c194b3008616ec7fd8ec900d2405a2ddd9270ada4e0435e86b1099613162a6853480d3034c01a940d008a0dac034976d0d020c0c791406982da03d422e856b0ae2084c046805100d207dc7c5406980d2084c1b5856b0ada17d4386962309cd07a62b683d32702010c35886bd0ad615bc7b383d51ed23dbc1c194b32e660cec75a845d073600d406997290f021e54a0681e9324e3dac1b584c51e36132c24f976d02ae2c9410984e70b861c349e78f72898b030c0278109034e50ea0f4c45d1df655ac0d98f1a8297082c7f881e902963d9c262856b0ade0dec19d81c30ada22a49c080c30c3218841fd84c11e3616ec1e18f6c8b770e6c22e86210c223ad41e69729090a1e046168efa898b3d9c2b6938107c63dba0a5cff10ad615bc262838329660cec1cd814b2aaa3b020a5c56b0ade0e0c19d856d2702108c454839b2e6652cc061814b031e5554b1684f10bde289476644c581863fc430c86210ada13149c088a90a660fea262c0c30c3218842b583f91612188430c80c307f215ac2b78ff1098a0e1cb7f80430d6215b446d85bb0bea3e04a168ff1070e236c2da969f327e2a9a2ddc239045e3eac7cb8259156d131606186190c4213141fc8ffd0c32)) (q (ReplayFast.packedGroup 6 0x37c1938f69200a151c80343639d9e034c06f856d0ade0b5c1b18ee707e6401a1a1c37d2c590c9e03380d10006036c06a832706862d0c756833f1e4e3b3475c84711d820c4c2c9849d1d621c3c759810509d61bb41a787a52c791bb62388ec100060c8c3108497093e3b2476283eb0a920e240b88ea52d0913ae1a180db093a3ac40338b4301aa3ab41938f271d720cfc76684711d82164c27580030626013406886bf0ada1aa475786ed093e3b141c493ef321e3aec15c8eb7051e0afc640470f83563b22376d70b10e513ae001856b0ada010453a85751d6d12761a180db01aa3ab40d88ec8868703541a18ef288e30f9c20c441d80060c8c7c185931f2910662b6856f2e750d0e5f28326867f0e2c1a1433b86260d2a101c203027d0c9e0708fba812f084c1128221012d000e7f880031f86409a0f4cefd0f26642c05941c781b656743c189b6825b0da49e8406986da4f42001c0691fe215ac2b79027147e000c1c396ff06761174242839b078604b411c81e9038e223c785818b1d8907a67f89027147e000c1c3856b00d206e4538856f19de2adc2da81e8825b3fc40018387204e28fc2b5856d025a64f4a3c41e9967a1bb45a2412d9fe2409c51f8003070e04b20e3cec303163c22096c6b10d52536a081c56b0ae23e44ba78f8a812f15ac2b881f71ef5000e001821303d215ac2b881f71fd63e2a001c1e91fe2409c51f953100d215ac2b780032006025c242965902de3b14aae8f472e36059479540978006040c7fb809700d23fc48138a3f2006038c80d856b0ade59b478580372afa1ed4096845d067e0f0c51e8ec4825b000c78580692cda07a408183511fe2409c51f900301c654c42dd8f47025a380c762412d800601a47f89027147e59b4785900301c6040c01b901b1fee55f43da8097038d040e04b80691fe2409c51f80032006038c0f482c92a6215ac2b6856f27020dec0e183d30676121428c839b078659b478584191d8a11c40c5883111ce1dda04bcff1204e28fc03481b914e1000e7f89027147e01a404b8069000614e40f48ff1204e28fca98832706a2040c0b0856b0ade107401b877300da3bf43c9881d1096127419f833b08ba021447885bb09ce59cc386812d2aae3b0a096cff50316567cad1812d00263ca4146834f2b4e655224ecff1204e28fc03485392c9e05841cd83c31d86062c66c972903563b9a20ec069000614e40f48ff1204e28fca98832706a20584164856b0ade5934242965902de0cfc75e84711d860e6c02cc7731dfa26da001c1e91fe2409c51f9531064e0d44081806902c20b242b5856f00060e6c19f845d090a29ec20e84710eee01643da849d1d5e3bdc78781a73286070224ec35102c21174164847127fa01642dd8f4f093a062c760849f1d62069c764449d8e1a1e5220ed0271fe228fca9881e9064e15bc2b5800307360cfc22e848514f62a1419d808506a2040c0348161059218643108e032a2202f41fc808f083a00dc2dd87771e863b5c3c496a8883b05842b58f071df23b4c1ea971d0f121e3ca068777106a139427580391416107424e870f2ba92a161a8806902c23fc451f88f11e1200dc02c4a7b9fe228fc0348dd92a222d0a001cff1204e28fc0348097204e3fc451f953103d2040c193800306a201a40b082c914f62a142388ecf0ee63bf44db8a871e0e3d0c2428ea8950f28fc543848502de55747a74a879e123be41ea8ed303563c3a542cff1147e15ac2b7965907863c2478383d52a223b4a53dd0271fe228fca9881e902060c9c1a8806902c215ac2b7803700da1ddc41a87b5147a3b3c1e1833f08ba01649fe88f10e1a107c33685bd19bd28f603481c78316071a001c35100d205841648ff1147e010c2b5856f00061174b99833f00ee02241e18b4308e21dcc0368efd106a10647fa8ec3136e3af47a2818b01665ca49ab8ee7093e59dc79449b7830e5ba2238c037007200d47d58eae86a33fac77d400380d205847f88a3f0ad60d4423888f1083220c4a0684eb1ffe2024abe8003069a16e45358a210a3227d2478c06902c23fc451f80430c42188c2b5856f1fea012c24f90071e52069c7a285bb1e1259646ac8f97015116ee0c28a7e88e33fc451f8069012f03446ec8b43012e5bea1a8c16109ca210c40a847101c603847fa8fad06a23c9c7cc447189ca212477f84711fe90c9e7f89027147e01a42b5856d0ade4e041bd88a903860f4c19d849708ba12141cd83c30a3216ec5a183268b77409c7f8856b0ade0dec19d83c30386121451f80692c9e14e4b268f851d850c9e0b084e51dfe212c7618f09006a062c473806c820701a40b08ff1204e28fc2b5856d0ade4024b2880e302064e041bd88a903860f4c19d849708ba0e6c77f410380d23fc48138a3f2012038cb2881612a623ff402581031d9a00d42dd892e82073ff402580691fe2409c51f900901c659440b095310ad615bcb2c83c31e260cfc01b845d020507a67f89027147e54c4034856b0ade3814478832703d2406c8048ecd2ca2038cb2c83c31e260cfc19d803708ba0dec7fe804b020701643b98ce70f26040cace8f4c83d33fc481388f1064e01a47028a3f2a6215ac2b78a3d08ba12140f48fc91f8e3aec780853901c60f0c01b833b06f63f1402580590ee6127c3c98f232b3a040c79e41e99fe2409c51f8a3d090a) (q (ReplayFast.packedGroup 6 0x1914124873d12de18ec01e8041008607ac42c923b1f1a0e3c33f83ca8dd3250411f866112be2704a1a86918eb61f12300d3930527250448b823f0cc200744d9977b13c501fe4a086610ebe22f4990887512dd01be48382432ef6240a00ec06f00fe1a4400e82930c0224b2348c6c50da21b3c5a18a2280ff01bc00e8293126a24e4a4388ab262201fa149c06f003a0a4c4e381f313150a4e00e86310ec107ce368860080ff4e74496406f80fe01bc4559311003a23ec9d0407f80de22ac988801d30ae4efc4cc806f11564c4400e803f00865a2402e89b080f722cc3a3406fabae007652982930c7a267c021801d126601bc39a86e9145624e4378982280df2504037891f284e22ac98893bf120501be00e899f00de25ac99288ab26224efc4d2406f847e1984149873900f601e403e807f284e1a44459890b00de02bc1cf9319169901bea1388ab26224efc45987c9052608fc31e825503d6255a00ec2930736007449582930736007431e866100de247c4eb823f0d1d01be149839b003a1f4c367942f284e22ac98893bf131500760378019002e007437481f292671b3c369896a91f700fc02186f10df62544b44893a85270a4c48b48d18cca5f723e9c90711a223ec3b0c24330a90a4e4cf804105261d84514894d13f64c9c53b86cf285e27723b0c7610dd21f4c495c949126624b436797f48fa718fc330823f0d1e272a3b0c6e1127227a45a18a230d9e50bc4e342938c7e267c4c086fd052625344bf86612e6d0a4e03e801b04121cfc03d803f007a006400e8041008601fc149886b0e6a1f4c32389e9126a257c4fb89f92d1219840f58201029a27b41af906f22da448c914876124560bfc16583452b46472a149c0410086337c52d892b264a09f416788b111561f8c42f931105260c549df81eb0b6a24e4bb889489303263c4d6892b0c7e26044fe98391269260699288ab262200f402193ff14b6016c4c9492b8c7e24acc1c898099bf1b1c369898092d725ac3748976931f26b439f87d30c8e263a4cfccdf133d162e32180410086162a66fc9170da218fcbbe89ca99b31db4ae54c698fda255a5f2c8772b992d7620892e096870104021864b0b1d2cfe32295d0967b19049ec4965807e01044b241ff83fe21aa548c04315021cd45484b25808e3e2255bc7050bae1ca2547c187030a4142543c2fb0e592a1636f94ea94f71bf48004a3f865207ac9264a3d808e5182519d317145b4cac02d45ab8b564c62374c04100861ba4505c6430b1d269e4d383ce92cb0bdc4b249a98ac6504a4d3c393088d25ee8239119030e4422478c9d70672278a473c9a5067226ca468c6370c7e247a447c9b3130a0b3c54b48798c7e31a23c3c09101a61e1caef48598ac621e43e2943490871b549b243398dc60ce23cac9212bc51e3e189806d2d7a207422e955f0695110e075844286f70decc03444386fa0f9c221478381d60df41f3968b06b91cbe04180872c6202ea387c0d92e411bb6a9086e12d9d164e0a995a4893b3d5c0df441d88e6120c3614363aa822d7208dd7a10ec5019608d80652b6e5dcc1df841d060a0d8a238c3bf0a4d10767d780d71dd5046e1b18065083a0c0c08d441d80060c8c3108611078e544480280d91dd5046e20e836300ca00f400183230c321af435f856b0c2215c4354849d092205d408d84712e9e0c2c15c8fc10b2609d4341838d328d164e238856b0ada1bb224ec41d06c6000c19186bf0ad615c4354849d2e9e0ae42c9855106163f049898cb88b2712741b185930a491bb67aa85ef11a23bc406c90088b271844354830b2635127603295b708e110761b1806501a21074b83816d0d7e15ac2b886a900ce04cc238974f06160ad220ec36300ca1074033830d08e34d1c77080d91f59107603280d12e0d0d0e1f1841880cf00f42b8856f1f510196767806501ba034c77083271eb2067c7d9406580ce019410582d71d9e034c1938003064615ac2b6833f06863c9c1868f1b1db23dac7b98e9b1ece127c7258f630352595479d8b248687019c032832706863c9c358833f0d521cbc10582d7321e56f42b5856d1a9a354c696841d19cd0d0e79383051465082e35886bd0686132a033c0671d9d019676780df201a019476780dd01a603441c4836302ea082c770804d08e21274223859309d6005c06745938d621af4ac2819f099d13ae30c861131c61a1224ec20b1d9e03740698ee107d63eca105c36300ca3b3c069820b08e23bca105c30d093a0cfc7938a8f09d6082c7788ee50b263b7a275cf270d7e15ac020803f318213ac20e992d12ee0c2cb3144eb8d7e630401f80411f4228b47e982bf12ad127619f83890d7e15ac2b68f27061a12741058041007e29d4c6089a712f628b400183230aea3e5442c82bf1e3d082e026833f02ea0e2435886bd0d5250243959585099e082c1f59582893b000c2b5856d1daa3bc476f8ee3057e26a46a489a70aea50241188edc86c70c9c7ba40659d9e0c9c03280670aaa153c7b6406781be4032032cecf01be1ac435e806509961324296841920190196767832706c6127403384eb00ca3c6c2a98f2c89d73dac2a9901280cf000c19186210c220f3c2a98f7480cb14dc06e832700ca019c001856b0ada13ac7ac8f67067e3c9c189849f1d360d3c6e08e4b102a0ca442184e489d7154c813449d9d9e) (ReplayFast.packedGroup 6 0x16dc2bd4cdf88220e9a2bec03900761b5c2be4c69b04e1d6261ac299284609525a1c83b0fc65f443508298908f18dca13884716852d361758730968700e401d86cf0af901ee03d82548203037410b8edb020113ae1078211011600c41ae4017802e13aa44ac01711292a5e00b93f09523005cb3b4a89802e638a540c0172e3d29fe00b98aa8b0f005c2c3468d802e1a3253ec0171e3929de00b989a94eb005cc474987802e261a144c0170511299600b96b894b7005cb0f4a53802e585222cc01708b1116e00b845a945f005ca1d4a2b802e3cca514c017281103ce00b80f2892b005c24a4a23802e4ec2266c017099927fe00b936a93fb005c9af4033802e00ca046c017011927ee10089e893f30d9c3c749f782aa25ba4f6d56524d5123635e981900050c5618a848d113927a635189e3a75e510a4f0c20f297208bc39849dd83964fda096c04b025923a60af88e883d3036c0f44593820a164a00ec24100391bb60b886ec8d03012c34049d78c725f8a4e5c6d71bad271e31d8f809333199c4cc49c18dc25e52375c6b90dd50f6620283d88e1f011438749b78ada3e724d9c6cb29a110961c9842493031b644c0445588aa5a6a093c151024d0cee1b3833a8c030dfc30049b18ca630d24d6c0d32bbd0ad637082b485771b8415d42b78dc20ada4a6c453129926a60239192934b1b54bc5499f8e6e3aaa1cac647072926661c997f09327191cc25498f8ca24e624c5c4dd30e521f639b887c930b1ce49e3498184fe542a4bfc6d92a151236366848c92ef0e2cadf496f80765af222ac6ab08a925ae00b838d04725022093c0fd024d00161d097630f0202cc002800f071d25962c085a322bd16063708580825b038c096495f8db2546a4adc45309e223fa4abc60f0c2a0fe24a8c32925b92536029804f09e21c1c265494982c2057c38b494191524ffa49dc76d30ad24e6a2294e885731b8415c467f830a5a522c5c64711a221ac2b681e327c6586c2c5958d240a19fa49ac5db27b924ce00b934e925b005cb72441d82e210743764059806a016240dc15b01b6062c003810e86971e2c40d80c7001e0d2a495c31306ce0cba491c36f0076038c0af8772923f00d40698764922f114c38389fe920f021404185f692071b1c3688e1a91ff1b7c247488781b626da432c36f06ee4b623e6c037006a4102375c17108e61bb234fc62f0dea136444344a18dea1364b0343d9872219541ec42db84320afc16d96e302890bd638386df31cd094671581eb0dae18ec13f824104a24f7cc26885b10ca4cec3e682f504aa062458f4251894238ac31d8e3b145e5354120827f03d61b5c31d88b3116222ac48587c90fc64cec98c82510dd60954c8e829905ea0dcc111818902b629fa250c5b5048209fc71581eb0dae0a34379873d094263dc71c86450cca1a141308275286a07f43e387c50fc64cecbd0829905ea2c7c0c490768943090413f873b1c5607ac31d86db1a421a7c37787070e0a38447198c41314e652c32e880310020b1c9f289a90942166234fc27f0d3d2286c538c408d3f228434f8c4091f74cecaf148f1a28a062c84748ef805600bc0c148e9830e043a473c0eb2ae5235e1b8832a919f035c06e903a911f027c0c14859802e1ad436098d530d600ca3f7c0392a110e7e0c3839e8fa7055c0a04693882210146ba446d8db616d42db87290e0a363a233c46d0d26119a3b8d0c323b209648f0475f802e02349f782390e55029e00b80f7014e4fbc39546e98c861784bb54691802e013c7da4601896e130c017835e8bb31b8418082b3056e08c40ee81f68b17191c33284330bb21a0a1cfc03501b65b321c7c03b07420dbca424339b17e629a03dc7c900f50a4e31483ca849f099cbc3407f8c625dfa03ed5e303d64cec4504079af024c7a037c4af0a1d010e0c5818520b101061219344807f17149fa4017802e299201ec2010d4500760f587712bc5006614093ba802f2504330806f1282006400e803f00820a4c01e823f0c7607ac00b404192fe099c47f403f803a00fc03f895a807f01e400c807d04f200fc020923b226e0a3c94282fb251500f603c807d04f20ce401f803d008229dc48f897704ce48ec89b9083051e4a2c942830911d2062c8f5401d852600644a08661003a00fc02082f705660b2402186f1049e26b447389030d9218bc2e282672bf5093e00c8941003a0b4c4ee8907308623c2021c29312ca2504330892313621fb44f0401980320a4a00dc12520a1006600d8917007e00f49c98019049a423c828804303ff0a3c17d9086808725043308c6912b5006648b801b2726250411f803d008241dc923824f002e233c17f98ea802f0ce44a08661002e23a446b804304fe1d6c12d86db0dde228200bc03d008241dc01f91270032005c0c481832345010e4a088d7308e23ba00dc941122e08fc336801d0c02006c0218a911502162c0ff8a8884b709fcaa441ff803a2a5c37889850cc226cc447827d0fdd010e00e801b0c02261448b804103d6010c17e923a80870104923401b9282198448b823f0c020ce400e801b12ee23c4af1827f100655249c586f10df2096c53e81ff14e9006e39c89410cc2245c11f8601007a0104021863b00361ba41c781eb10b241dc1cf924e871f250411f8661119e256c34882528037006c00b89170e722504330823f0c02)))) (q (q (ReplayFast.packedGroup 6 0x39ac4388e632726226c5e887951995226e4e485e11b1a4e4c6478cff11362e7a45ccb751172216a44dc27d139216d444d89c7024a2baa4e4cd97113621c46c7939319fe272464786d904fa2bac092829911721f7a4e4c1e5273e36349c98c8f03d62e7a4dfc57506e621324d5c68b0d0a199c446489b90e2363c59f86450db626ac2f0945b1b2e1be44df8cfb1736307411f820111363e7c4178d6f13d235ea44dc523076e226c4e2c2612fd126fe4d585e128b6584459f847905f61cc24d5cd971afa21c46c7939327f64ef446087c9191e2bac60f8b9f1b1a35940f5982e933b33fc13e8c8e932f16d44e344518e1215b4a7f82872c51113eaf093fb16fd091e21a9466848b07240e68a8883ab455ca9092fe83a707540e98245151214242aa868c848b07540e98a5b151210ecb1041ef84fa1bf439c88bf117a1f8c4499321052a0a64227845127220b2c122824703dd22b629f88ad0e8d263674285b5321925f62db93de89331bd49cb885f29de165424c87128acf07dc16f856692eb1974c0f4969859e1bdc38b422d841208b4117872a92bb5eb446049598c9a423cbb992c88d3b1b6413f869c92970224a5a4949846a08ec15c49318cb2194c632431b870e0c6c19e491d806a03749e844e982ae13a47b887d29237135471a491581c61c5c389894929591e7e0828180840700dc0ac80e10ec9003610b879f0f120314005800d0405243e0b884812dd9242638285d50dba1caa482c37d07ce5d2247ec4af0a69238e62f93bf1a95237664a8ba327be368246cd3510db61cf417194cf263a11bc23e88d90d85177638285dd14bd23661598287319121c6b08864510e1235617b8c94919b0bdc56a48cb88ba1492438c7050bae4f8c183931c90c320dc3ef86d9024a2604af5846890ab199c3228682908f1cf433286450c55209e32286888fcf10bcaac47cba6625b823e3c6e509211f161c584488f5b16849ad476b8a76215433945938c821f2441280af268115f613397a28af70afc2c943ab817e030401394fc80f7000403d8a4c84ab257c36c894a80f7095452e807b12290cd6318951f30ad01ee03d8241047e24c203dc63f006a00e403d42918da6247212ac03500720bdc1d5857b05222cfcae894830c5a218419a824104aa1f1c3e58813104e1dac2be89ee8ed700ec4ba931914d515f64388a50866b26fc4e889db066a2752148c74f0afa2724471896d122a00e401d8291268627ba148c24104fe00d401c803b006e204c3f1931905220b2452189ef148e505c98f8a310f8a1f2c4148827110221c41d38a05108e29422bec035007200ec50e89e711ba243c4b489c52686190412088130afa4c7c51087cb104e21c41d39339144e10043b58a008af700e401d87ad137e23544ac89050db215ec9a147ad806a00e401d8037119a1b6413f857b05321f1c3f287e7121620f4233846b0f5a23644658641048209523d6c8230f5a00d401d8037031a23f448d897d121123f601a84d1117e1f1c01c803b2686090498c89eb131a09544fa870727d618d4a1b8a92919b00d401c803b006e257446688fd12ea4d0c120883b263e119c3e587af104e06344bec539074d0eaeb01896d075624de01a8039122a272450b8a510c6a090436c82550af61f1a1d5ca430aca24dc47189c9142e0eac518873b04fe1b64377895f12971134be149378e0e0eae01c803b006e24544e48a1704fe1b6414c87e50fce242c41e931908ce0eac5234335866a57cc438c0350076337a423c4010ed717849e0462f8e0e13dca1b457b807200dc5a143ab89a250da19ac62f0af5073e36a95ce8397072c0e7808c8583278c44542978cb257a2000ca4d0ed6000452e406183a214c4a3e80610abd00060008a6280c3109c49940018002018450240638dba1784c488335092a142c5a6406194b2211c523806100c6294452686f9274222fc45e883b0ed218c43688d4c80c329645268847148e01842808a1680c3285c0318061007200ec518852d05ea49742c192e480c326745289857118222fc9f287e300c21cc42da89d9127d018601c803705920b8c030896c80c71784b4c4001908e291c52686590df2296401a803b12fa0d24a2188c1104a4f942ca85b50002018c4cb944f131a18f41d54063917e20ec6a94001949a29644be83490cb21be4a2188c127ca16542da88bf0fc620b4c78829713f600044a583d900be24dc01c80370a02513c39882c905c62574030c6d31a91017e41f844d05825fb2000ca59149a0d2432c86f9288623049f2859507a6211c000805f00c6018401a866d0e6a1744454887121364db47db80c521dd12a626882c90e610b0616084a892fb28c414bc4f70e0e5384a1b86dd0e5a0b2439485b5052e18c432c93bd1182336443b86d10da619cc4b4840528b2257214bc039006e26ac4be86d304fa0a5c3ef931129a5354e368803b006e11aa423ca4d0ed6211c52e4d4d807600dca6a846b146253844b64d4984fa0a5a696c68d19df1c9c187491d807200dcc27476b94b200e401d80370ed624744718915148e1924c57938f12da285c9a189c90db21f8cc27476b922a247401c80371a5a0bdc471876b142e25b44e4973904fe33bc5284d2d923a5a8c47180390ed6285a48ed74113dd218601c803711fa247448286d704fe21842be4cef8b6e271a2bdc0390076) (ReplayFast.packedGroup 6 0x584417f82fd0e1e1c6c1668573272657c42f585b510e2191459f810105f6166444d873b0e1a01ec36d873d103618e412088431056505c2378361195623dc40182ef04f60a04361861900062e6477d982d064a3d4cca4993891ef18ec2b18391130a5f04676484382024e4c64d482b848213444158acb195226944218803304920ae1c8882b197e2b4c5ba95f3167920ae1c8863b0482158c39d865b2f7e21ec42d881f10d22dd44458acd196e4ce427b8cc88c731c3c2da88712c224e4c166810105f616642b1889b16f62df45c3863910562dfc5ba885b307a2d8a415d739282e2e144158b809037584438782cd0b6a21c408082fb0b32226cc20881b10d223dca0b87e91006240431c8bb907222f4c39d888b2f82090c5b5490197562ecc4458bae91ef1fa4401881b10d221c444d82cd0202166438785b5308221345d98b6713b22e32426c90b0e7618e45ba8bb716d22f041c882432f81206e99087e9913621d438785b5059a61045b647d9857e5182387d61105fa21c4b08864527262cfc166810105f64c7438385990ae6182c14f889b0e7619b434597732d96153c4d5808301d607f41078535103648dc9169075219e48fc11180910f19166632296110cce166417e86848c1711e4ba345998c8a10a459f85b50bda1c6c2cc8401085e153c2c9860b0e1e1f5e9c989731511182e2da82cd11366104305870f151219fc488470f82021c3c59f460b8dae09fc31c8b750652216cafa933b0c160bba2c9c101059a158c44d873b272621c436d85930fae09fcc2086d7121a2ecc046850709fa2eb45d7844d0dfe1dec43047d782022cfc9c98961011a1c3e28385228cff141c48c8a888b331914b0886670fd1164e564984115490406b08810105fa3e3a080d61105f604021d9c02f00620a2a080c6452e82164c08086db076658442f685eb0e7a21c49c9889b059a0bfc17e867f0b6a14d4383872d0e1e10e4344861926ea09ec3eb824130820bbc9f388c30b324ef466647d797a62db41618b928e1f23dc046467f82021c3c10f96112e822cfc36d83b30fb20a3c9c9851f02761f5c38682dd0fea1e4c3f9879b036606b429a849710e645ac33f91628fef5b44b6981828fb35844ba08b3f0b264e4c28f86db076604ec3eb870d10e206cc29a8945092e44bc16d91028faf056c0aa815f05fe06cc87e470fac224e4c59f851f0db65d041d9813b059a15cc2c995f10e1e056c0af82ff22251c3e9c986db2e820b342b985932be21c344388535092e1c1c39684b3128a48bc16d916e876714d438384fd0e59040616685732726164caf885eb167e147c1cd870d2c2221c403d86450cda1cf438796ff03860edc1e183b32e6600ac017803111de092409c993b0c56271433d81010fae494492a9075234248b417f804b06d2037c10c805923a91f5e10f87d7252a42048d6929d05fe012c1b480df00b247a23ebc21f0fae413c84e9099051e0394025836927051f5e10f824d01ba09cc3ec87d70fee3bf416e9693051e024c8874101a47e44ec95892b5210a46c4932928100960da4126818902011c3e960961105fe164c36d884d0e0e1cb4b088b3f27260a7c4e289c909fa125c16685732be217ac2f6866d0e1a248490193a723aa087c17e82dd23d21fe43ed8901049a41ac1df95b7242e1c3c8654901920209cc068808c92430b342b993930b2657c42f5925d0e1a5844438807b043e0a3c16e87f30fea1e6c3c9867f238e23bc0d2835d10e624824e4cb3f27260a7c8ad49c5938a056c0af82ff223d271689d82ff02b247c24a2c5ed041d033e06781b6909b5d0459f851f0b264e4c43882cd0b6a226c4268bdb30823352490c21f1352461c880916923060bf41b3828f22ee0b7407093848b272cfc28f9741059a226c39d96112726164c17d931d0e621c1c14f85351242249e04580870a1d24862b981fd05fa0bfc34583bf24ba206e2b189210aea480c8a392af1036424a490d22122b24afc40d90a891ef25144d082c3149d213642693bd0f2a37d2426c8bf117a20ec99087e1179e2eec5c18aab12be2f223f0c2412bc64e4463d47958cbe1d64a2193bd0dfa34a22ccc73b17b6314c66a8e731a7a37f4120863b2842578a2c9cb3f2c220edc17e868a859b226c386961110e201ec9c987950fc20b2c2f0945b06461ba40f28b3f059a31ec13f95e3100620042c987e31a12631c28f8d1c859b09042f0945b06461ba40f28b3f0cda1c3414082ef100620049f285930fc60b345fd8ccd193601041db89c4859b0a04c6382cd186e4fec61442cd859a4fec6e789f1109a371a166ce1f1c2e286442642cb91364e4c5b68b83172621d444d93e711860b2c3038243269a2de2165c80327ca4e2c44d870d2c2221c403d93930cda24845c58beb124e2de4380865d04020b0c02089d904be166416582cd11ed24869f388c310e227249de8b7091ef035c1b68cea8fc3226c43887e115422a745598aaf1242629a3f0c89b0fc24e4c47b82ef2bc60a0456248f78e1a19b443893932c2201ec44d880327ca23dc9f388c313aa27449de8ae093ab4ef456049d18e1a19b443893932c2201ec44d880327ca23dc4e4c6fd27ce230ca87484d84020b0c02089d928ee518c1668265109923de5728b5711ee2b0c56b87010cba0804161804104ca27642cc82cb059a21361b6884c8f2b)) (q (ReplayFast.packedGroup 6 0x323c66a86530fda31ea083c6db04f20bdc383845d0c9a5744083829f329e1cb20f3d503318d041e13c8125109a041c13f86390e0e04040f382fb263a16d44e38e650baa39b432c87ed1a6d079e092884d020e18e438382790db618d40f387290e5a454c2da82c90612260489087e50a722f920f3c27905f6134431c884d024a193408386530fda09fc120845d0db6040449b87070e1a4c7489e85b50bd21a64b958125138e194c31a87ab0fbe20dc44198c708ce19d4ae681e503ce0934191836f04da06342c78a49114d17a6329875b10c1041e22e82790db6040449b86d90c721c1c17b8d9112b24c74a40872d2a4244f44ce8f1509fa13442da86530c6a273c4e68739092e271c6c685d50bd2363c04686f901a2456c9d0876b0966230445f841522064f94449810702aa0f74a3187d892b30b2467f899d0dfa0a54b9587de909b365c69e86db0c9a18e4629870704fe0494c538801267620ec3f185ab1302631c16481e50e5a134423383230b1e39aa31cc639173e2e4c5ed827f0dfa55245b647bd89ee2a1a31cc27905ee2e0a236cca70ca61fb463a4341a5860d0496443258e0a4c7213cc6db26a24c6c08089c5131e0c9413c8e571cca104459880af12b109e64c787bd138a213413c81010c7200742368d908c73263c3de86db263618b40808b3515d618e403e870516650c964c787bd138a09e436d931b0c224d4439e96a3137a1c1c27b97cd139226ac1928aea93932cc4c068e14937b1b6cb51898f0f7a4d444de8b311c7e385422686d91b1a1cec13f95e310024ceca6388610e0a398a4ded6a3131e1ef44e281eb13562c5ca64885b2676578c57549ab803a4d4c6be498f8f7a271413c86db263618449a8942902021cf45e886d713562f3cb518bbb15560ca4092898f0dde1c1c3828bdb17922f4c4de89850e72618c3ac49aba6a22f440808bd5138a1b6c98d862d08222f6cc2d89ab1182134443b95cd0b6a16dc394870517a511ae22697c308d5263e99697cd227d1d56329866116e516bec4386fd18d111b60f5935108da4b54af8924688db1b6c98d860f26a250a43aa85b508da16dc14f8d8f13921c1490785ae8f7b09e45c189d104f24d4466581010db64c6c316860f18f61bf46678653191e09045fd8267131e333438293a10f7a23024e8c27919a927260f59125233e41c40c2951723a1271613c86db285225861668c9a909b09e436d875526a250a4bc7884d0c1625844e296a319362e0c6658cb9159e0ca40579088938b258442684d104f21b6ca1481011992326c667841119aa26ae222985a92c31b6c3aa884d2daa50a4bc7931b0c2a183c08089610aa2153c2a192c710562bdc0d483fb160a101459a496192c21b6ca149351059a2f3c72b8b2f003a362a4b0c84d04f21b6c98d861128521d5439e853713560464291846f12c126ae0d686db285214dc1668755109a5b54bc7931b0c2a183c080852311de1414b5f95c107ea064c963882b11ed26965e88d8d1a6a620c732498584fe267203ec27f00f925ce08c89618d8652740c149458eaa2486a14852292332f5473298411b2121360d689190db609e4426936728525e3c181882b1555246636d935104f2213417481fd28525e3c18092448033314c73c8dcf17b6006469e4911991e2e0c64d8c7b17f60064667490d96762c845678aab160a16cc5754901ab2e4bea46ccc59080a30c2426c1ad02021b6c3aa872d0e0a1cc4426838b285209e49a8835526d25cf41c384910a4607442af484d82024d4439886db0e5a1c149868193061d09e6171884d0db61d5498d861111b21ad415b847d0e621c149a881012bb208d42f9838b3192505c01896fd319e09e49698535033e255a47bc41108062c3213cc2e3109a1b6c3aa931b0c22236435a82b708fa1cc438293510202576411a85f304f20c3a44dcb4115f210145834871844e057c9c682dc909b0b8c36d931b0c224d443aa81010e7a210c43882b7109a536439898c9046a17cc01693a490e31ad414398c92639213642195510dda05c4016870703ee159c04585510a1d210e17195d905661bb4a67482ba11a450c0c591f69037151c9694279810a022c13c47e98e0e584a349c6931ad6366a349c6931ace102c6b047d7a35e46f433891c884a3330c5e382511b051c3e01d8039006a41ca33fc56b2906077429142cd859a22f49908d652bc62ec223ac7050ada1b6c39e864929061754a4b945b08ea5242166c2cd1b9d18e62db984083bb520c32486db0e7a1cb498e846f08f254a4bf381dd0b1d16ae31d9470859b040416686fd30b6343a166c10127423722165c2c903ca1cb42c784d10646119a080c101113658449c988710db60b3416582fb0e5a1bbc31c867f190219642d587588cff530c9f388c3277a4e4c6664639a72633522d5d393117a4c843f0459985f6505a166d61105f6166408087310b6a226c166832510e22f4c5c993bd11824f944ec8b6c8b33226c1668101064a2f6a2c9c28118f50c9613f98412bc616d440188010e62242c3f182c90b55040608082cd11361c3c2da85ed0bd61c6c19280d10c72610433f8599121a28ac2c945998e1e16d4166889b0c7261042cc88710fd22134401467f8e1e16d4166889b0c72610419280d10cfd18e62cc832501a21c3c2da887127260b3444d8639108620ac28387d6864b) (q (ReplayFast.packedGroup 6 0x2e8c39c86fd024a1b6422684751b1e15943bd87df106e631c0f281eb1b421924bd9858e88eb1c14484931d132e3682236c27905ee0404667827905ee0404a5d848b003201f423a8599179a2c9c729846d10024f9c3f188c3318e07ac7268909277a393a2ccc1011cf21c0c08082790032122c17b94bb08ea113436c9809117a16649de8e6c8b331c14484931d0b6a246223ac6db178638dca6193e72676230c9de8e2d0e0a24242d58e2488db530c5e642cb8ac60b2a22ac2f713090ece78a877a85971deca38428b80520a2a083c1e10419006613c82f727f60064a25851b0a020b2c08384550e6223fc18494730ac200bc51b42cd830a456a0eec15b02be43f200cd3fb07660064236810103ba30845768d011b362e8432b85ae83bb4fec1d9801908da09e417b82cd179e090417793e71186077455e93bf15bd077613c824105de4f9c46188030f920bdc080931f03ca07745ee8475277607ac5fe41dd8db619242c781dd273d11d647193bb18a911b613c82f70ed63a1466e8d9f168e00745ef4019a7f6040400c8bdb0eaa2e7c5b6846d172500661d98101003211d460f8d9115d608fe11f84110ced11d61d9827905ee04043f093e711864ef4c2d8e6d199e2cd423a801d134900660808d9700322cea2c9c02d0265123e37e86f90df634a2245c2fb04f10d5629c91bc853309fc14c42cd84fe164a165c6db0a3614042454107a7f609e417b81010db61cf40ee95ef08aa00bc08382cb0a361404bf9848f0e0a0d5409941078e3a041a165c73d0db609e417b81dd27f6115408381010e0a0e1c2f9808308921bbcb64837b0b6a01f41d982cd0a6a06d41fc864f0d320b2c31c8759118222f44858877264257942cc88dc8c7318e45618ab316b64fd45a746398032365a165c27905ee040416543b384f20bdc4b042cd84f24fec0ee95ef005e0bdc080873d0db61154083870506aa04cc1c385f3010611241918003076654a43ad82ff0dde0b349d389010f7a2632166d3fb0597244431c41dd84f20bec165944b27f611d413c82f70646000c08081dd0dde0b343b587bd92621a623b5d44b1cc11a66730875911821f2434c8aed1b362e84c438c208d331d6445e93210b321a6463e4599abc61662166c27905ee0b3464e42cba90611e413c93fb08ea01f44548485289615cc16582f70eb60e1c22e81010f7a0bec29a83d3035a0bf4386881301a2030422488230ed6038c06f80d901ca41940cf90348ed72134919876b24f9213606e80e101ae41a40cf90389047208c82580dd2265208e06f80e52089204e17f870d036a278442697730fca208c3b591211026454a441c2bf2c7521362bd88230ed645f48f992b921c246cc9599542904745bc86891d72346494cb3a92588af744f4890911120a244bc88181870af5204e29c8161253e462c8de925725d6454410e804706d616ea3dec70d05f61ef2165c1b305951f968f992b90a724ada3ecc7d92096038c82047d981be036c88d42cb84f20bdc3ad832300064fec03e81010db61cf416587e504f20bdc0b487d88fcb57bc22a802f020e053438283548fb3117438685730f7b4b0492e915b0ed7087c14798d68eb7160caf846998dfa1d6445e932129862e0a33fc653180118e656288cd158e2b5cc418a9e8b332e0c227c25b16d90b2e175871d2b7501f613c859900f9073e27884530e0e05a4b629613099614ccc5d4107864657bc001941080fb1c1c13c86db0f7a09e417d8107073601f4383827905ee073c33f8250839f1c1c98e85b5039e041c03e827905ee0404a9382cb1c32579444193110eb64e741208b8e85972c645de8cbb1c4230e413f93ba839f01f46be870704f20bdc229941709e20bac165938f039d0b2e36d873d0c221d3cb62848e839f362c17a85b51b2e041c0808d9119fe57949d1939c820f041c0e782cc8517009c14541cf82020b2c9fd807d089e073a2f4cb8f08db090cbbd444f9c320e9e5dd98831a390b2e03e93fb1c3d073e9fd807d1af9041e03e827905ee041c64693fb1911041e13c82f70202041c5bd846d1945041e03e827905ee04049fd844f1982330cc418c7880fb09e417b807d0d32041c0808ca3191211b431c41078d3209e417b8101199e040413c82f70c7201f408386990e0e1b6c22e82cb265a1dac3ec83290daa10442f480af074e208c40997c7039e16d4a7b8ced1b1e620c64045e984f20bdc31c869915ae17a456347d9865214dc21f8b5d0a6e10fc19480030e7a2b5446a8cb1015e1cec1208403267a42444a8864f017e1d3cb58476b8d3218e413c82f7020233846498ce5310631fa34cc10700fa18e422e87070db60b2c996876b0d321f6429b845d0a4628fc59847d980fa0b323d5c8fb0fbd1dae13c82f703fa57c4174931c8d33041c29b807d08ba1c1c13c82f70db61cf409285230ea21844be691568597041c29b807d08ba148ca4141078e0e09e436d87bd04f20bdc6648b2f00fa18e422e8523290660846e2407d82025d040838e5b020e5d0403e8d8a853309f4680407d8c7218d434c81070c9a1b6cba0870704f20bdc664827f024a1b64af1807d1002395c41d87e313020b2c14c4699820e5d0459741078202041c59a810715d618e40838b3b31062b7233ac051045e02322f4d8831589119e8ad81852445041e083826d84f20bdc31c8101199e) (ReplayFast.packedGroup 6 0x297e974836725bd265e025899693df27bc87e8155222d29763368cad0816576a52dc213041e204a48fca31123d272607089c894b3272407280dd20d1293601b8039006a410a524c37f27b50fe61c983f8891b1aa42464a4794860d724c2c0951309290e2b79410947f038c02381532e425c4a500c047140121962fb85ef046a5fea3dac0e303821ed43db8777025a2192502c0471409273e07089ce933b26744e749d582b227524e2c21d0446473a4cec0e51389203e1b98575101e2672518c225043a088c50b9240945b07d401881d92ad90316048810f018a1ecc1338b52944f446c23e92148193024401a877701921e0413380b0944328849488367252d28861b9836d2519287606884491391247e50b891e943315c43614a17842658bc409491f843e089c91c40c9923e4db40644a05809601248b84a018092011485a49f580a208ac04649f1a2e60e848ba480f8f02203c1984961844e25824e6c9cd1cb927be0ad815902a245924f5cfbf1f761b0a4f4c2bf05b1279e4f392fd06da4baa4f3c37706d24bca4f1c0d301be435a4e4c9c901b6038c83f49c9a0ca037c8f146579392430406990648c73195c31c49dba2c6462c85c971d231127560af815321fd27460fb82b881cf0134073808c939f54dca9990d6939b16f474049c981b6035481a48b78c621b1c45b4387891e1d621bdc387062e0dec2ea835c934f269c22449c78eaa4bea0eec15503b923663368c2711b230aa4e2c0d7218926f60ac81be935700dc11280e102b23c824d2c5c50b6e2f9a4cec24d016d265e02290b6931f035c06e9032931b03f40a1431f863e124a4c2c0c726da318a4bed15d12624652034c04b00d125ee01d82dd0fea1fe4406976127a125861bc966692b303c4224492382d605322ddc793124500260ac959d0b761e5c0048811065525460ac81852dea567249bc047006e2c943b2845d0f36143c24b88729263145428b849712331174489c8732a2655aa488c37f096e23fe0b5851491f700eca4248e3893e28ea46ed8791bf1235602380e528c123361b797109127184431083ca91070a8c20e486187aa5c74ad9833a909b037c3b2877726da1e04b708403016520e60248045217d208e411927f043a48f2411c21f044648d2409c8131046089410b92669047204c92f821b2505204e10c8227044649823f0d269042e4a12062c1bf280e03123efd58712551ef608598528f575e9c05d864b2d610d8e1b18af08ed7089cbf247559cea10442058db48d331c24265468fa0ba25ea006c25900190b6e0aa82da8cef43741ea92988caf42cc1ea914c8c93087c111923a800b0dbc0024639a27a42cc8889103225e055444145f385c65fca199c333006516be29392d08b5713dc9db45878dba161a2ccc8c1074b18cc43b8825074a62b4339458382e603d4496448b84821a3a23bd33b26220a04aff44758dc260a2236c63f319511aea6693be88ab013454b434d8626202440795810699076e0ed81f4888b04141ba8ce909ba13a220dc6210c320fe21d3c4770a490c962c1974d2d590b2e1dd977284f303c41c196ee84db0ddc20d41ef8b06483a0f3c1750a1d04fe51698988203021cc38407d84fe0494ada98c68033040409f865300fa006445f93aa80331ce41d3807d089a00641368445024a1b6424582790db620ec23484d10e5a1c146c78455298d04fe00c8d9680fb006403e8d8480331b6c13c83a704da11140f794570596079c12086d90916006417b8325089a04fc382846d1a1211ac6e3446d8db609e417b801909160e9c13684450596079c192813f0e0a0404226824104fe1b649dd8c4b181a11ae2b28a7a827f1cb4a90813e864b0404136844503ce09fc19293bb00fa310a192c6db00fa07bca2b8dbe83cf01f45e482cb04da09fc39d83a7088a049436c848b0db6113437d832517a219244848bd30aca1dec23587df03cd0c961d3826d0db21114092873b04fe0b2c37d83250db607bca2b8bb0864b158c194846a85972f6c36d81ef28ae09b422283a70202122c16583251cd61924484827f0e76049436c87ab1ce6631c2b286ff08e90c96226827f024a1b649a989c708da16d41928ddc859701f472341ef80fa07bc72381ef1cc20b2c1d3826d088a049436c951911f620da165cbdb03df09b41d38445024a1b6408081ef0b320b2c5e74599b0ae20e4a8c42cb820207bc31a86fb074e113413686d909161b6c2cc870512120b2c72b45998db604041d3826d088a07bc2cc86530fda35022ccc2410df6113413f873b024a1b642b2846d0ef629ec3ef8d3f318e192423ac1e50b1e0c8c23541ef83de040403e98831a4507be386827908ea122c484807b0ae609b41d38445024a1b64080807d12262f2c2b28b9103de4e7223ac07d179209b413f83a7088a0494080848b00fa11d40f589c7318e16d42db87df263a4cec38294c31a5111d6080807d3106349a236c56304fe1cec37f97a912f911165758aab00fa2c841d3826d0db2090459d844d088a2ccc2b28a7b15b911162458101074e09b436c86db0c6a2cec37d844d0e0a242459882cb84fe1cec16543b389a61114c2b43a7803235f400c8e1f00320e9c080c10108da34da09fc1250db209fc39d844d0df60ecc4304015802a04fa236c48b003201f413c82f702021b6ca5d846d1b522bbc6bf88d51b0e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x454480592b7201e495c00389bc8a430384071929a879305c4bb341098efe04242419029204e2b1c0cbc4b1260d04260cb81090efe05c41e485212ef21336383902916cd0f263bf82f72a41065e084877f02e2125c1e4838509025ccc28b8707110504263bf8d4d0cda0e240cb975316ba10fc03880eb0a6606dc25c8109096e28bc0b28483158e0f3e30d862507fd065e1c484010efe353433684d115622a8c22984f109020f3c67080cb0a66269c32584cd0372065c40285ef0a824c22266c53308a619b461081af100a17bc4ea9308879f0bfc3bf8aa309020f3c6a684cd090630ac25c8ac69857308424084cd090630ac0db84b1158d2a8e3bf838902e2125c28b87071546220a615c6571e723f5c7df81551a95220e386817102ca548409a937718fe0a3407d8c2b11063cbc7e681550282088cb7182dc9a931d1c3689834879f184c31283ce95630e249fd873d02e2145c38386ed15475e64266497d93aa25f2474d1eb210644dc0e391ae91372ac455182d315411dfe6a4877f036a4c1a3bfc8e91a9a226c6a6839b05fe1dfa44dd2f908fe226a474cd4d1a9219b46b08ce1087e0e6c3bfc657238a487c8ab92bd214e5c043bf88e89acf5294b7884ce9ac30e246acc0f5088d354e352980e9a9b06b49834d4b9da23ddc0628ef49a9314cc98341498a66052425b96910a2d3506c808b6a9a5305d4bbc8b5884df06fc13787b104464db484389ad21c1343e8bc85c3226d33b62d184ea99c303acc7f49738e7a0bdc4b94a178c4218641fd491f942e247a66fc53307ed33364de81bf02be44e23c5c78b10e53326439879b0f6226f23c5c79d0f423bf43c58cbfb026099c4d64cbba3d6433406b800c97774b9c5dd92928f3f02543cf4c0b981631043f68c1c9947555487d4acda27a4524566914c993b1b7c3954c93a1ce0db487249f7a3e647ac8b59211240e088c4fb4c8da2ae487c5a18a972389144e1c6871b0a25320697d930b254d31fe35d86bf158d217606a80e121b515e642e8578938b27148e6821f23c1287e50f914a98f30b4c69a4c698ade15b431086192f8931968f8920322d227dc9064c63ac6a06da62fcadd05a62baa62cd1c322aa061490e4c4ba14a470c0c3921c850f55941088287056930e61c98957078d30c637d825a96b7478c5ad913298573ec47d7841c984f00a405d4c21a43e429c0c391c4980b0e34b1385ee98030b8c1874bff8db64c6a5f3c0b905120be25e0c0d901ca43725c7cbc1171d2f9628c855c934b26945e84b7587122dd25eec0dd01be4a7a4f1c0dd13c523c647891f8977b2ef459e4b9ba83e2a3e5478b9b22212f4e82b818b22052bfe318863315fd21be437926e931f006417c4657931e195a5e7c54f087d2f360ac815322052f2e1b9836d25b52f1e294855c978705640af913c88ff47148ab8189214d11be30c847f08dd2f068c59271057e4ada0edc1db0c552ef65c0818b16e521be15f918888df1b0c237886e94bf062c841400da3d643345de916b001a477a3dad219213e062c8a842578f6a24bc12b8a5e977b47cc8b582bf23bd2eee33892e09773001c92d4bb7830a46e2021c04322292d662928b6a96832cf43eb8b41030a2d62466c8cd24c5116e35486bf0d7a116a5d9c2f9061d2ec6080830e975f15ec5a6898f81c2263a2bdc57b175650725d6c189211d2eae2bd8ba3830a2e6e0c59062972342b48ae9225038e47224e7d19522f219c48c5486f8c1e21ba4cec9cf13392e3e94f9271256e462c8788b8d81ae05540064b89807600e492445218a422daa3afc0ef0ebd2e1e01593e8970b120c5634b81a10642b4338909e96ff01dc039851496e72dcc89b4b75929614525b9d15d0ce245425b8c6e1054e1caa5b5d2f9254a19c49844b6782e2409c4414b63b1624aa25aec389089123360248a5921064a4c9429137235e08644664b5b952e46aa074c0e90ebd2d6689b867122b92d4e90c9151030a46f25a6cb3f23d52b5e56b921e9687455c90f818523892d063eb8b3d030a454259fd137030a46ba59ed35d23d50a861509494966352a4ad64b2782665b1401380bb09992c961c993c49247009c4914b0d82aa2bc2149c61705252be6bcc8a229247248c0db4ad5a3ea422c0c391b480872b5402181872089289e5138af92096061c8854af9830a062c82f4a27a33641a40c48a269447184431083c6899b184431083ce8667288c19984cc95eb01dc039850e95e30afc0064aef82e255724cbc047132d095e3da8257125d28c614382b8940b021404085129027204c5028776923f247c518923104424a0a23ac47514312b5e830910d030e41320c7c18f1de12b560219106959b088c4b74a4394860d6a4e6c08b2b29150653d89cd0c6215043a34acb9e763ad4564d9431d5e06147594ac7883a0a8c5604ac396b2106a50fc18b212d27be113815f2705220e44196c493ab19b450f48f793aa27ba44dc66d113623dc2058af4943f591450f4ac182e251ba557c0992d692a7e98a85a103c21b0a54ec653323d1d563aa8e5c8f0f05649e944cd80661334190425786e60db496b424b8496095c3c34a97937a4decace4a9382d65b6a543c6312c1e571a53dce991d463a42535ca6b04ce2f442e28b8894d72ffc2e28c0494c7012c024804521a5296601b803b006a412250cc1f52ad228624e4c9c914b1) (ReplayFast.packedGroup 6 0x125c1cd944f0a3e0044223958301a202dc3848109021e002c82b919522f2461479c8bd3101e11d48b7400b8cda0e24422800a82131c2448885ad0b62186c25e846e816f19b40c880e71856052422e84f308f2513c28f839b07125994422840109a2125c05b81a507125994336884509de043a05bcb91096a1502008c39b0712599433688450802134424b83d329ee02dc32b81090792150406384b7002102de1cd83892cca19b442283e7016e12d40d184ef92fa00465e9800b8016004225acb91151e27521a6c47928b6149a0a4cc2b01ce06441c496650cda211424b94b132025c3428b844907a605ac1de83b7069a052432b810f0a4a1cf43a680c707cb12d41f297fc869b30ac0c8866d320214cc0738389296211241db851702d653dcb869665108a125c1f38d532fa60d340d484ee821f043c8b544ef951e043c829434d93aa0d321e4c58924490d369549195244a45740708cc8832328bc073867108fa13cc27783c918562dcc4e789310322545cbc78b4083231174073847d16e6054407e849710e61e743c9812b051a1e6c3d084f309de24c4023803708f22e045de81890fae06444f18781069a2eea338c3c90a46039a1e4ca2f073630ac0738497139e3204257891f07860f2422e847d16e621cc4f38bbb0f3a2034195831325d64bcc33892988793273c02394b1079251045b9815110e61e843cd81a116e62cf45a087b1006e34a407081be923f32044e78c2b01ce2e0448f84ef09e611f45b98c7f126206540c487d6923f32045c0803501ce12c44e780471856125c5ac873d0dda2dcc0a888730f4231fcb868309033e0d9417b891f13c64f4263fc497139e2dcc439879b0f622e04c7a8b3c93f3149407347818612247a1a6cc7f0ec90d2e23c9810832f21cc1a587a081930c2439540b7967a1154109866d19c20f4c8fd87cd20da448491291eb2422481c0cb80dd069a03243c0815b024647cc05b823331dd24de0ac815f2261032602589f8818f0cec064908325324a4c06390dc867742b497992e7018e43ea064ca591796089406487ef02b241448a490b3018f0cec04895b3018d1fbe02a877726ae1d943c48815018e0cec87440c980aa453484d820521de05640644589a15a45742c490fa857b2f2c11280e1009629643b28773102a203415e92e48f873bf42e3c7b331e90af61899581069d08168a6818b2135043e3e6804720da448491291eb240e0544439822501ba63a205ac5c7065900460a98047226e420c954929310e6036c0c583730f42343c3f78937051a48ec10d82bd24c5002e0708153073619b4422800b215a45740c58cda801703840a980470cda21141db8a59073608940878d4120a245241b987750ee61d943e18efd101a1e6c0a0800b0022004c05a9693065a099c89385b7241e08148974d4182a6011c439818b0f425c8c84a410f81c2054c336884507360edc0878cdb20a1043e11280e102a621cc49b879b06e61ec408790949a534a7c95480e306ee1d943f7821b044e48ec9319285054a5aaa66dc1bf199b1ec43d9879b1dfa5b1c0a04ca396ba10fc0758533036d32360a981be98ff5c841b992fc96e32dc414f4c2b81ce2ee627880190a492dae0a98b67820a12740a04ac790e6503cb804ac3820a58f2558c267175125e67468d9d19b625e474344bd83c20822086c10d09792a8ea5894409523103c9e94a2f896632024d3d15710e6464220ec9a70839001606f80048bb30bf42ec4a1782de58fa4d3c6ad18fd0a1ea5c82868fcf199c3f3407b8e1a01ea2bec6350af9263631888a483d3062c0f4488382a256ba42ecac3142d211e0a8898c902f19149ca4325846a0c92402c56d108d173633385cc8dd71acc375477f809a2a42053c389014d0d66299835882bb00dc0ae438f81be0e3a02cc0db00b1194632898e48ea337fc2028dd28a4312cc98344cda156093492e4409830e3b1a0cbd211102e481a084c3d329ee275465190ac81cf0bec0cb80e70212120c8149027158d0f0625884b9036d042617f8108872f4fec06041098212039c22e8d4d243e148464641c3a7f65442084c2ff01ce19b408484ef12b2353427980f12b1e14cc229898309266384046821307a60e6cadb81b7096e455c01b839681cf039c0b881c32ef2145c1c48b6a83871334073c0e72b6e0422073c0e7038604246a6866d081234a43368d4d0212039c1e084098712563c28b81750291039e17f80e6872f1dfc8ab92bd254a43dc977875125c5039e0e181091a9a0e5c20484fb09fa039c5a19433243e2dac8ab92bd204a14845e18235177206fa204cd4d072e0f065a1899d243e33343d8936d00aa4be48ab92bd254a2f0c4028037044610249e94397821256dc33684fb0212563c29983d312b20f041cd898301e21c1c27e81c31a9a06dc02784b7011a5d741e7936f072d20168e2953521ed0e5ea19870d00f60e5c39586e105f11dfe025804521d50e5e1098675046a298c1cb911d23de43248f3920124161d460ad80d713f10e5e42e8b43199a455c95e90251771070e643873d02120064a5881c302ea145c1c48385295202eca8b97a5072e193431541c38032520c084866d0efe544432687510d4a1aac4028fb70a660e4c1e3838503865872402c3892b1e0f9c28b85332fed1dfe336948300325ee46a68d41029314cc0a481b6800f)) (q (ReplayFast.packedGroup 6 0x25c1b981090a8203247ba41099e6e3c5c46595a2818b19b47818389108a3f0c30c8621092e12cc9c3877f2b820ffc1cd8d611f7640c47ba8f171ffe056415e40b796e25992021c66d000e0044781838901ce2114553856b0ada13444fc84f108fa010c56485412a75010e2b5856d0cda2754a9d40118cda039c0038fc30d5218442b68bb91809001e17f8006801710443a84007800e30ac00580e70cda0044551847b08f25e3c05b8709008502de073866d001630ac003801115465e3c229838d108a599424b847b08f2117404c839b022e060cbdd89eb01f604447828f3920223ddc7f980e12c7a011c0a9836f0f3a1e8440693d10662084c2b994f4802302dc005838d01ce30ac008847908f619b406288650a4d031605b80e70022114c00387090a4e11ec4b940b781ce004423c84f308a611ec003800b071a30acb32866d092e0e6c0218709034a03141e8810f02325ff4447864b2b3603e405b85f911ee19d40a48bd308de06b45c7810905b5043e309862507950426337932708f6147c0bd84d10d8609ec2668bd11c6a1b245f882f11751031633680e7001630ac008847b08f2010c1de80070e1206940d696a10b3a40bcbfe401181ce148c0738c2b00160e34b3280070cda5de404385f702ee5ee4325839b0e1216440b5814f092e06b40d4865700aa149439e874d05ee5ff4ad0859d0cd2167c0fa9901171e0034526801125e24a9c10284b506d25c52021c5ef0c963012003c10901ce19b40058c2b000e010c23c847b08ba0e344229665092e031429382fb11ee043c8b591eb224247cc9039219008e0cec01b822306de0394a2f410f979a19b424b839b078a0ed4602810f095e06d44cb899d03861ec40df81c5167e2d4c5668415030a080c11191b283872f349b6879b13b605044398191820a4442087c1b7294e3eda062c45308f6070c1e080c4821319b4073800b1856001c0218479071a21144888109092e06bc1f241098cda002c0738c2b000e2444259838d108a59940d783f725e20b345898b0f15ce0b4c56d40c58e7a147c17b86c3051602fa021c38d29625de4bdc8523010e05ac1e183c50bee149439e874d3152163c33482a11f6e4dd40db400780160e340738c2b2cca001c02184f3018a4674890916b234a24c2062c0e7008611e4003800b185619b408484b104d2002c61580070086042433680e708f213cc1c69665036a195c0c88ca301f2031433a8baa82130e34073966508f219b427982fb04de03840c88ca3059a031647b8497018a06fc08487b10f36043c1d09185126245220c8c66d073603145d5822f2aca4c9ca7a4043800e002c1c680e718565994bbc804302ee053c3368497233a47ac89091f320da45ac8d288730446011c06287a1073624744a5840f0211010e0058c2b2ef205dc043866d2f72001c1c680e72cca010c25581b50a46192c0c88baf0a4a5594104873d0e9a2a7a021c00b18565de4336838d010e17dc384800701ce599402180e10a46002c615977902ee19b41c680870bee5ee400380e72cca192c0c885250e7a1d3417b857b2d561efc2cf98010b1d010e0bb814f0cda125c02181911296359c50e81bf0f621ecc3cd8efd0792458482a834d110d001e005838d01ce30acb32866d097205ac488977906961174134800723d64674908912123e641b490391a501fe012c0ad822301ba0d9cb3540078cda002c25c8c2b02d65de4073834b04d2001a137d66508ba19b402184b7235e44dc50e8a9684d355e4aad82a50536566430994fe800f0e34073966502d60d2c52c866d2ef211ec48884b3095a013c24b81af0cae0f3c134835901f219d40468a63042608d45e192f1000e08141378a2684d311741cd8bc3159a2e8c13443cf835e195c0b5977908f611741a58911096612b41c696650cda010c49b84b706b203e45ad867511990d665ae843f120e0f3c1ac866908a112de22e839b11d10b3616691c688eb03ac5ae426f86d21fba003cbc3149a195c0038a9104d109ae1898367069d09a65e192a708ea09ac134826e88eb296402a81bf27a61ecc77e84b706ce43a423a9094897b0da49e944b7a3764534b80909a896b088c3f044758f621ecc9b68efd197d0b6e07082db0316421c83e8af12079052647b81a90cae05240df42dba27a0b6c897446f94be44da008c497002247ac890906d22d61e2c0d490cc802323dc0d48010845b078411643e5a19a48648ce920710c24842150c235054106461cd80c591ee125c0c891eb20da03740624191832245e484191af01b62daa0c8c0e107ca06440df43e581c2440c8b190570f865c021e4c87302820414883434d93e2415219dc8730282041488241918f621e6c4398141199a041481f41498f621ecc3cd8efd021e5ca466690b8821f41444399056821327248c5921916d646f2063c639030a458c8d990bd15e246a2062d12120da4674563916a816f47ac890906d22d61e2c86640118cae4a9c85580c521f1002e17f80e7185606440a4800b0cda0d34293873d087e53dc1e98b5d01d60344041847908a611ec1c49665108a125c00884b9122211d4063833b31de2692008c0e7185606440a4800b0cda149c3a7873d087e0f4c5ae80eb01a211e423d83892cca211424b8ca307ca031c087400b81ce052423c84f308a611ec22e8c2b03220e24b32866d108a) (q (ReplayFast.packedGroup 6 0xb8c0d48a9303c60064ad088ef1202203c5af8aaf2f36045c49b480f80e2020c23c85270e6a03e45f389d08f171e2c407889318b9203ec0b8759117a4c843b48743284e1a546cc88bb18a908b636f850703c621ac382822d2ae90ba628381a90fae0cec47495d3131e0c3c39382e90d16625cbcd880f040a20ac5a38b2315da2ab456885b3160d203e4ff886b101d24dea94868a901f023454083b5101d24c68fc8bb7228a247e23e92d08faf396c00c87d6923b396c3ebce5f0c621d1c73088ab26224e849ce86fb1a491abe3eb8b3d030e2e02353c6a70d5e1caa483c52515ad24067e78eed1f663cc406b89b691d30bfc466c1a125a5035e06b8b0c85af186416b83fe9197199c15e861531b61a3230ac6150c3a1a0a449cd9f28923a12447c6e1056e222635a872a90cb1aac359872a90c7397c430d3a110b718c4a8f431fa7d222a418f480f94de28d44d18a73141227ec4a347f38d521af4c9a80028fdf000c19188928fcf08cc0fa47e199a2136466247c581120204223435586aa46722f2c9012445178e2f285e301191c8e21186672dba28da38ec7230e3a1b0a3e1c3d30a691e2e31b8dd08f030b4c699477f89a62ca2364c77f1639055e0ab86c88eff136458a467181e219c23a8c98b1c351b56ad081f68d93058c8b2469b807600e48e9466f8cde479486391ed22ce2c348ed469782be054c8bd4671aee652a41d84197893e065a1eac5a70cd5002e00583d48cdf19bc07080d521b119be8f280d7218d19060b189608c7303c4aab462582aa459a1e4ca2104b20f222fcc6d10d9e1b4c65e45e993f6363a2d6c6470cce264c4cc96b1127222222cfc0bb077600a4a6e41d58c7e07522cec62b2d6254e22c7c6c72a01162637d86fd1a4915eec8987c485cf002c745415b85ce056a2bbc439086602322a0c0893165148611089be89e708949e844ef81aa2612266c53526010bbe1778d9c897303ac44644b798ea096c60444b585a6047c71b43fb8c2a1874344409dab6e02fcbb9809d07f51206293845f2b6e4fca23fcb5f2882316223dcb9f015e359207cc43901f1117e292852708f24ffa228d1350316420220ad1c7215606248ad440f9aca0b4c68443f998be2cda1f2d0792256062c8ee42f19b3e33746a38e8905e23172177c2ef1d190f5e5c2952087833a2c6cd82d31a8500761e082d31a162e5463e801d1a7d0b3e6488ba11b32340414c82cf13950f566ef84031c11044688090b1022244ea1e7c6190c2252dc34143c999260dcc1b390ec878b0e341c486868783367c66e8bdf1a8e117c74243b58cce0ffa1acc0e101b642021abce7b30ee39fa1a6c171070a120428b433b871a0e24345433180060dcc1b38ffc85e30b3c16142ef85a63512172cda719e2096c63541c58c8e071216dc36707aa1fba074c01901d1032606484550d1103a607484f10a4a409a166c86b008229ba15ec04d00a60fda150c66707f103a617e80e885370e44bc2426f875e1a22134c647303908163f38615141907161e8868882b70b94046411195e244b2087d505284e2f42074c4f10e0e043c0f186ed003203a4295898f05c60a343868497254a455c95e822302b60b743f9879b0a42269a074c1c50e0e043c08880e9131e1b84171872b0b6a191c9f184f103c61bb427e84fb040a09a4344864f04de0a6c6058b68853711b42f4426f9b1e30742358cfa840b2ba455c846d155107160878707022203a44c786e105c61cac2f0864727c63e3c39c801909e22f146c08de91c6238a412086f90c7630fc0e28d1e81d303a4102810f0e0e263c37082e30e56191c08884f103c61bb427e84fb04d21a24327864727c653c44559311277a1d646c7869b0dfa4664c2f8b6484d317b432381e3087219e454499452da2008c124862b075e5ff423f4205821e1c1c4c786e105c61cac2f080e90da2191c9f18f8f022213f41028a8908721a24327986f29e1081646d88eb11da197c31b9616840725e462d40e9821e191c9f18111003203a45d38be90df22ddcc3d8b9681d3043c383801905f21b84171872b0bc216d432393e3022203a41018da31d22353c63098672985080e383872b09e2134436a863b0c8e10e4344864f003216d429297a5064615dc42d8863262220f4ba2875881d313f407441c584020f5ca61411189e2043c3838111131e1b84171872b0bc2175c2da81c51c6638aca1388b327ca31044ec8d20838b043c088898f0e0e1b84171872b038a1b445ed8d3d050221e20eac63717a107162eb85b51752363c682950511664f944ec8c248223043c00c8daf02222fc412080190e0e1b84171872b0bae3a9c2da8d5f05020bbcc338c728223006427884d131f2044208cc533087d043e2788007021e046470c94f1038722ac98894fa837f09f44bf4149afea34da08cc019000e39da088c52503a9043e0038e788213197c32082412bc655349f38697288d03a65308a8881cf000c1918fa51ee640247668f4d2e363cd204bc0972445032602680e8818b149c610403386ae00ca005c00b0ea2102c6db40b7859a507a04bd15b031642aa021c6312e86575a008c6db0dca145a003c2fd000e010c33680111e060e2407388450ad615b42b8801905ee07ec818991b1349010e07380070d6200447818389016e19b44228aa7000615ac2b686a909a2010c06290311d9e) (ReplayFast.packedGroup 6 0x230445e93210ed2629cbf589a110fa3424a1380631a69048668a97d71bcd017e2808247024237b42ca85e7188636fc02f8e3e8b2b310c6df8cc50da611ca090c6df0a022adc2ca81210b7e179c6148c49288618f444988bc8b7f2fec61494430eda63122cacdb30c7a16542f38c2f048634546f982810d9e21b22cacc2f2efe32aa26dcc8505a633d2254c3290c1a20f44d94499982e0b4c63744699bc2628c6de446180b60f663b69506868b090c1a283d90c7a0e4423983ad08c2551a1eccdb91a0e1b44bfa43459a2637946d882810da2247214ac27f12c107ce70598b91bd506fe04684951269048637d944304b622f499098a728165fac35086950e92343463a834905c61ee202fc6cf08e500060008e47000239142ea800180be000473f407f9c7633e4c7c81bf095211a2000c05f03e6026473c8d97000201fc739863110ce39f203fc631153a1cdc7038a131422382c37f86c70b7a22dc3a188b311624f9443b885f09325f542ca86730e2a1c4c13f828104320d1407284db2d1d000638680011bfa39cc37f856500fe387c3eb80ad850234f203fc5011a7a01fc66a82e30e6216d444588692642583203fc28114ce1b4c03f95c7116622c441293e510ee1f8cc2c888b1cd616d42e085bf289e1cc46e782c9015a048414a405f80be39dc0f9805f1b2a2a7469d87ed17b1017e0f985fb1b1e364432c86fb2756230445f882d27ca35cc1a482c107b261643518cff0b6a35946c6805f289e35f22fdc5fb1bee34dca2188bd2642530c5ea45fb8bf6216ca2145fb8ace34520f9c1f31c8e39142eac5d51b0917e672185f385a6348a2eacd230ac71bf42fd449bafea344a0f9c09903e639fc0f98d9703e634f424d97d70ac6175473e456385c617cc4848c41067238aa24dc1f31a7a126c2b185d5af6e541a2b1ccf718e201fc73a449b85021c0c24d86dd0bf2251cae588ab26765fac3eb88a089371c142b686df0a025fcc39482eb05f617547f492cd0ac656ec24d918083e717fc0f98d9518661becc45875892f3334c3eec25b18a107ce3ee8c1b12f21f746c887dd03e635f43ee85f317ee364a4bcc6fb12f21d623eec6fb05a60a049a487dd10c2552473a8c3d0be71c142f947dd85021bec43098752a921b4c60145ff9a761bec4308d368bf70a0423b85fb0bfd02b63188391080a3a7c9d483a9015a1f724bed3a917b525e645e87691b22571c6474973824a13546a44961824a500a4a5d7d71c3d158e3818cd51cd6158c31b899e91435fd445049479c6e251c74b45ad995637f42d68d72928f158c3eb46dd8e0a1b74a4d85d52f3a2424a4682331459219e5df88672d3924e672c8d3313b2311a49bd3ff1152173248ec63d10d9107699d841d188d162635a872c8133362c7308589003202646c545e78bc2179a04cce5f013239822c4c7811cb9026648e80990b1224dc49c8e5d05a6303c2368b949273536449c8c0f18ae19643f68b6e92731d84aa491990c7a18dc70982811a160cdc69f4937926e09fc1408c7c926f5524c3a86d317f9248e1e08e5c920f1b1c66c805c91271b3ca554863889a55ba3ebc7370da21134a6094f08b5b1b4cbfa456788ee22acaeb4481943e482a04cc099310911ce1d68748859f1b1ca3f9506803b007416743b582e2292218fc7811cc10ba6a20811681330264597422d9f1e14d204cce610032026429a82e90fae08b40f1831f2f5e108c57c85ac863f23a41da933f01822b5c56a81710a1e0bf419d422d81320ba429a87d70a0e08b47c793d72f5e0e4c5fc80ef27a908b647483b505d2026429a87d70a0a141c18f8ad5045a5dcc240431f85d223a41da80990a6a1f5c0f182f9063e2b5c282850708e60a8caba856730c11076c538d32863f078c36f85050a0e199c1169773305a56dc346861112ae1c6c2eb841d063d203e7868f6c88133db42048f488faf149429385070a0a3e3c9eb84948f17363c62b825b19ad1d2eb2d8f5e8ad345145db91f88acf1bec37c8e4889035e9c69642e980320ba2233c2f925a1031e063800c88a350948f543b5835a0262179c6310e950ba61748e5a81f303e4a2142e99c7a1bec43142cd9ede3c3c0c58ec8845b4f5cb2b40b7989611f405b411788ce471a08ad09d229e062c90b4111aa1e03e699182f2813323a400c87d703c6026418082fd04ee03e457a8111022a045c347890f02e2548409a88950e6a210c0168566822f56dc4919444822b03e4577827728820bf441540f984ee09842838505092a27d44d18947059a274a04cc7d7003223a419d809901f2143c0b58171022a044400c8906822b06dc2b48f8f2a2103e607c8b47157a2bb456f81138dfa61ea07cc0990fae23a408980f90cce3e3c04e8c4a822723a43eb80990a0e078c00c847d0a4e120432380b70ad20efc0a6868b0d12186408940f998b2312cb1a85688133006404c80f902232d145918aed15be5f5c58c40f991d2026499f8aef0032149423f4099965e23a43eb82e918020b8c283845d03522a4c19d80992882195cad088ef0fee084c2f68865193a1a2cc4b822d2d7e08444cb83b5188e08f422082af073611fc47b847900f63194228811502220f240c5907a813323a43eb82e918020b8c0d48a9302f6078c00c8205022e558c08587351cbe060c4808099170a03e4377878a822f1f5c47482e91802)))) (q (q (ReplayFast.packedGroup 6 0x42608480190246172472141098a620744a3480190246044417b98af023e117410280c103a219b429888f1023a05f463180c30ca61bec0848759118222fc9c5883b04ba5ec41338bd682fb3aa45d8955c8223048c22e8019040a14c40e894690222156c060803e8223048c22e8019040a14c40e894690cda0a14ad088ef04be04443a7874d1cfa373cbcb817c850b14c40e8946900320814060873d173654840b2813902762854631855f005a009c08083ed07ce0f84124830f09125432088c6fb08ba0064102853103a251a40bd95a111de097c3a7874d2f2e0444084cc4f18520424624417d82fa39aa12fd5612aae23c2102ca0528f905fe2ad855d2ee600fa091c11b0032048c70f411b8a62146c9fd938f0c1e0274c67853103a2156c01fd80b2ba6308200ac0151b2e00fc0bf80150002026400c8d851ae6165439e8d7d089a364432282050a3a520c6438d93072a363426a88411b1e199408d4205889a364c6b286cb09aa510c45f883b10be11943898323065216d4a2d8d8c807f00546cb8015013200040bf8205007e361428e8d7d1b26135471a94831b1900fe04c8001002a05fc1028d731b0a194ca2188c1121635941c88d7d1b265ef401f8d8c840b365c6b98d850ca65d04a2188c1104a35f46b28391080a00fc4eb8d8c82ff005400080992e72364400c98cf27f6512c9c7862d1ae619546b28d931b1a323c5cf84050dae07ac2e2857882fb135437a96008247386c1698d1c823f629473e410989aa5802055c2d31a6d005604c8015000100fe20283a4802b0054629801930d2313a00ac03f0212005470f811f0a3a5d043ab94832a5a090c73c8cd51cd62f6c1ca827f024a07ac31d80ab1869047e70f82431bfa198c00c98b70e7639e47238dcf1cfa4e4c26a84a90d963354735829500fa15940f288171ce50056084803f002903e672093931989005608f82d30de2081412f8d230d961bc4169844d01f21354a21817f02fa22fc45e883b107e6024bd897d109461294253828502460d1c00a425f9bda37dc9c98cab024a21d445197b0840b38649c9825b1971047e00c8e752726390c6188cd0807f0424102803f18a65d0428e8c37189e310c26a8e352906312201fc11f2e8214743268e7d29da520c5ed8cd5007e39aa08fc25f2e821934a76829b023e1bc412d8c7a8537390c6fc8bd70b66334212fd7410a3a383c12d8757197108160848019040a314c4d88c29186e313c61797b50722101402d85991891081610284691bfa2f6cc4393b327510816121825f0c66553c14d8df90ffa0814c578df2853718ccaa78de684bf36ecc508dca840b379c655869d1bd90426b9c8019319e4feca2581091cea08147048c6d1bbe198c12f42058de2313412d8cce821326c40848dcf04be314a084c20505a61bc425b8d1518f604245c94205840a1bec721425f8e7637f466a8bdb053639aa103cdb3288622f49908c2910ea326a102ccd10293096c6274001829200046ca40cda3f2423c0c391b881971b8423b400180020524179407f94f63a52000c0990002052412f853100fe032c21684210a5234ec6288e7104861fac10080cd13c249da066c5550a1603341028135005a009c10891a723ba061c05e9078840b2b5ca889789058d0336ad086392aba08441f240cb813200040a481d100fe34ec628825f0a62157429482050abe142463489dd057a081c065893314560d14066835f0b6a629c40193e513b239c21afc6a706be56dc1fa823105fa210a1fac6af1ced0d7e09d835f05fa5114347435f968239da1a2c34507ed032e065978d068b18040db42078a62157c47793e90352637a03fc6690e0a1f0412f853103a2081c2168421084e24cc2948d3b0ab6314453285df0e561b1437098a7100220ec3f181131caa54bc03f42078a62074433487050f8215742af85290a1210944998a2b0bbe5adc39582070dc20be4c49425f84be0bce73d98511cfd097e28085bf1a7631441218e7f14c239c41798c6700c20804061873104be16d4be587d085e70a040e8853114c239c403087310b6a27643f88869027a4c840db817b11750a4e2e693f3280222a4adb8292840b199c29884250c8e10ac15e89dd2b862fe20a4c00102920264215853103a21d9c10285290b9a5e449f995f92b6e2502102c09903a21d9c21585310abe199c15e834509fe140c23e809d092a232c10283fb14fa0fd42ed835f11de2e6a0a4c14905e639e223bc15b0e590bce0a480990002365c23b85c11a62384417988ab2676629c62245c188ee252c69e44779a7a07442988477068a373a23bd7b71aed052623b8d911c821bec0a48695313d11de23b83351b0916fe28087050cd25fcc3e0806088ef0cd4aeb88ab08ee348a2cac6f10df636221a2c42117c904864a4990280c762046f8405f98f2399a000c0011b2a000473f8e4518a21beca8788bd2642090c9c88d3a8003000402f8d971ae611846c9405f80be39f4a8397b71a79017e46e85f900be1184627405f8df6543c45e9321314e118469c40018132000402f8d9700be361402f8d7319fe307c4fd8d8f2886175c38288bd150a1da45cf95051af9017e02f8e471bfa34f4629894b314e1b7c2808803156e4f9401e8e7280bf074402f81211bda310c1a2858b091e018a090c6fb0242018c60697d7186d018e32f82432a1e) (ReplayFast.packedGroup 6 0x510c2d68d1480fb391c73f801b000214dc29a810f1bfa07fc03e8d97029e0cdc7358251284d01f66cb807d1c3d07fe6fe823f049e39e432a840b150e16d4739944f0b6e39aa087c5370a6a094c468810f03c61774c0281fe84a71b4c11f824f289a331c3a1825191564cec1e6424f8a6e149417c92ce847f14dc00581ea829f09fc369828511662094416814f10f22ed20ffc6df0e0a23442ee8a4280fb09fc369873709a611344af807d107620f40f288b104be1ba4a1386ff1d25043e38286650f82161c1288469021d048e36f812283d710fc29392f6829f220499c8bea824b22cc412933882472294a4f973e823704948a94109992a300c64198a727c2541a03cc6cd12d1006e03c801b1c8e390c2f98d848037046c00080790212006c37d81230cce33443f081eb27f632e45fd86cb0cc21f3c0a741eb8c8a10a4c1690a32156423c85384a5053e05fe0d68b9a8247046c00080790212006c37d8b8319a21f84667865330ae38d4bf08635118222fc6658c9b10ee0a4c28f84768237000403c810900361bec39c853702921364366811b0cce053c98887590c06198460f8123052a4fec0bf414f909e227429d8713080216d442a41238c8a60b4091814f2906148c0f5845f08f602bc21641eba9064d443718645094a0a7c23c8b9b2b425e4a0a7c12303d6096c6148c49015e053a0f5c47b1b1a053e85181eb139a07f483b4123889e2e7a08dc0790212052408d800101561b3426c86fb30ae38d445f883b10be257c38989690b6a017ca278d1c80bf017c6c6411b800201e40848149023602ae0558d9082371364bf0840e8037006c03c810900020f4c66882f9023619b409184db192d048e26c86fb0a6e0f4c363950712e225b442888b10b5e14f429d885f0736245208dc2f919a214dc96885270736334c363811a80370be403c8109029200041e9801b02460e6c1ab866d0d9a136437d94c510a222c4455853d0a76217c98881bd03761c4c38b875904da1984418893f12861daa091c4d90a6e149c96595930182422c213866d09b21bec36694c510a222cc45888ab0a7a14ec3e4885f262206f40dd87130e2e1d641bb82d50c0e19845b68c29127e250ca3582528237136437d811b066a21444588a5114aa14f429d885f1229042603c81ff021233540008e7d09b214dc6cb93fb0e7614340a78e1e82133354000807903fe0fb42da83e504d2098473e8bdb1cfe365c09182410c7e22cc08487c9289e50d473541ff80f200041f08cd51cfa136429b82c503fe093c3728753047e314a0ffc53709321434372959301822734250866730560a7c82884a5173656840fa81ff20ed129618596d7104d128629b959301822dd484f8dcf082239e224cce7d09b20b14851978f2a2e0d148e0984524350f8603c80010a6e149c73e84d905f24b2cac980c107c1117e32298488847126461143ed87da33e467b95070dea1364363947e87db39f437a84d90d9a1c4c44f87690e8a39fa172cd851886611c721429390be20ec1498cb9084633420bfc17f1af90a4e29b829312be332c2508cd085271d4470d96071c29006e37d801b07da0b9200dc6fb30ae22f43b4801b052510b612d8c2882931bec0a48d9287db0fb46674423889a3b2a127c50d0a464b2a0a7d01d052901e6000842d00f2191c21193d70cce0e4c29b801905f2078c7c78bf91fca09dc122862b287a52a422f803e80f3053c720814f00f2194c5e48d850fda348a0a7c42d00f2000400c86fb029e313473b8bd50cc214420a7c019049e053a251c8bd0ed2048c669424fb0ae22f43b488bf1076230443b87c90032571c4af8bd918a238742be824f0b6a513c7344477a89e58245924469a926257a216c019000214dc29384668853326c0578b82884f37340578bd8884b4a9c1fad279258243e406b919287db1beca6288ab2622543c626429392f236520a7ccd3029e615a03cc0010a6e1bcc00c83ed03c601e41c993d70846191c7c78bf9280210a4b0d8277092a0914499829329524ffcbd788a90a4a117cbed8485036205e203cccd51b2e39fc5ed8dcf04820a1403c81e503d61ba473543ed80320f966cb8e7f17b6335473c827f04821b4cc3e43e1a1160b161628bda847f2f6c73c823f1b9d0f366cb960d1a790d7e6298e73040234f21a3c0bf01825dccbd3982d005600a404280830d161994bcb85f4868b02fcac480c0813b14c404e86690a62545cadb97732f1e0d142af43198cce56dc9f9809c858b02bc6e7429b8d8e572a142d325318a2ed212fc8b50da653542fe887e84bb10d432383cc840b510c02d8e42829f22f43b48123a98a548c5c1411baa46575c5ea41099cfe387ca9789728037194c31895c72e623342000c1091b2e04246c2809900020054084853107a6074400c9469023619b421586450cce5ce455f93931f3e157cc16820504ea0c641c696f92a4229f40a78123173e02bc647801b1af9048e52c8d63138635b46448125227604548a387d905aa0b1208dc53103a251a400c811b040a36440608019173e048c17b98af04ba02bc847425d9ac635b448d8d6882472e7c9e48d631ada322426a812522b654849804109802a000404c81230212117400c82050a620744a3480c104ba10ac55f93930abe548417e88f084bb006422e8e75096a34da0bfc25b186d044628d98cf02fd)) (q (ReplayFast.packedGroup 6 0x9b465d8b8f0a72108a15ec74d057a0edc2428522857b0e2c10586450e7a0af42a08441058a04cc0418709005a5e4c2fa42bd871619e439e93fb075e04ecbe68063010e1c2415e41fd9766191408d86850cca07f41078211010e00b40998b9a83fb0054297988502362e6c0d981b504da2ecc32286850cca296c345830f0e9a1cf408d80150a6614bc24b81fd0a460b142a08485097e04cca2e802d01f607ec21641fd836606d41368bb30c8a1a143328a5b0c321a2c187874d0e7a046c00a849727f60edc09d81392f9a60dc04380fb097e07f4216c70f1402195c65d841d2c7a1e849e88bcb084e4c0a20ed163030e415a14ace5d052a22ac988841d0eba367a214cf51030e3b42213c36b06e24b6a211d1c1068b061c851411b836a06cc00a8533061e0d145d9873d0c8a1d3444c86890d161994c2e80c7097e12ec08d40c7933a23dc5a680c716a50d165d982e5868a4fec1f0412585ca04921f6cf411e4a3f6c2228fd884e75f6413943e5a1ea4a8c8c780d724e90f8609d813901025c1a1d9c4b115810cde2118c7285df1c1c0b487e902450b9e2f1944e85cb114c09142d582d20a7cb15947b098d0b162a0820b28dd04fe09f913a857b282c2fa42959cba541c177429386966332148d31130650a1610e8223042e489a13fcc27291509b60ab81bb0cdd08fe111823e8317424c0c5914684d305a4347426182d255840db4033857a00cc1fb425f8d4a1aac26442558c9a5e3a129c37711a9093e72e83c10b7a396211fc2172251081e103921306e247f2103c37506de47fa0f9d037215e062c861415782c2055a07cc1f31af1002e00580f8840b13f427d808c83d762140f58205081614fc427931119aa0174668420599e639d4660867f2c4907fe72e8cdd18fa0b4c64841ebb10a32d46598ca90cfe1374ae441db9e823d840c38ebe831359a47af400b8eaa002c34986f104b60b4c46c8c12829f0064b448524829314e4222400b80160b9a0a3c3c30a4d042667881091ce904fe8f8818b210904960b4829f0991048e09d81392a42051a08dc381148d03e607c8cac822b32c46598c8b17ea31dc5418cae821f0df422340f98a6e2974a7340af81de2cc203ec5252282422c0c491b480b7016c8dc407982da51ba031d5f1046a192c0ed405b975a4512021c1770a1d006e1be9752802b010c02d8015003219b407c82e51c8d0056031801b0029018e021801900b6390c031804300b6006c6f68e41003214dc28680790f8a04ec6628e0d1316046a03cc40b003214dc286898b25e9018e02193fb0036016c0318537087e4bec03c807d16a6545cc6e407d832a5e3c3da40798a6e006c21f805b00c60d1484f8bc9015e36fa031c0631b6210446f740638816370a02dc05b00f2010c00c8cd080b7000402d8043003214dc28684d90036133202dc05b00861b949fd801b0002018c00c80790c8a5814c1585370a6a505403e8403194e081c644407dab260a7c060888d022a5614185833a80b7000403c804300c6043c091805b00fa333a091d3fb0085043e09f8cd480b71bd4429884f2622016c6618cf3089a3b2c34f8ce480f3010c00c80630002006c091810f00f239d473e840b0766386a03cc5370a6a006428684d90dea406403c8d9704fe049470f407989b2016c45f883b10be257c03c8d1c821f048c02180190002018c29b801b0a6a4fec21f89c709b204fc5ed810f1b9d04fe26c8a33027e3722091c043003200040318537003614d4091850d282a54f46c9827f1cfa1bec70d812589a6405412a4123803214dc9fd81490246049473e865f1b96364c1c88bd71cce4ed499c4125a7f605242b686450e7a1994bf785370a6a006426c81251466100c16290a12c8e42720a4c019029e052473e414f89b204945198bdb2672207c41488811ce504969fd8dcf27f6081c6b241238cca19142e995f90dc662d41c1933280fb102ca0d4063803632ac021801b00c61bd46fe8d7304b630ba031c0191bf1010e0218cc50086334c021801b0002018c03e81230946510a091c04319a901f61cd8cb512c6259c37d8335196201f465986c709b2214429d853d2942245203ec58b16fa52bc657406380360004021806300fa048ca2188bd0ed235dc65286c728ca2dea091cca719ee1b1c9c4407d996a3264659863d0b1d018e655807d288622f43b494271aee327c0318735291e31d44688bf313f63282031c001195614dc667840b00c501f66538cab00022e2c092952280c714d40f5404380fa391400d804300fa391ca6288ab262208140318d7080fb006c000812300fa010c6fd8e7b0d9a510c45f885f09b225a469d412380fa39fa087c40310424ce203ec07d0df6538ca62407d8002010c36994c51162217c73e84d912d234f2021c10f1c8a043c03e801b298a22ac988814f0cbe1d6437786fd00860e1c43585d711a21994028948f0b0e0be4b5592c3248e4b542ba8d268087006c000807d298a043c0ff88ab2622053c32f87590dfa1bbc45986d3008634ac43b86310245010ea6288ab2622197c3ac86fd0e1a34aca6288b10fc60a4445593110cbe1d6437e88b50ede22cc43b863108162634c4c88ad00860de40de82251a36266c453898083ff006ca6288ab2622053c32f87590dfa33f20a7c6d3093635c2087c07d00361bec08787dd1b29043ea6288ab2622) (q (ReplayFast.packedGroup 6 0x131a03cc00b05fa002c18281ad0ad2005429780790032621400583050a66028417882db287904260d680cc80f301e4182800a80f30054297800b00f2149417e92d080f30054a0b800b002a14bc17e81ad25a20a5403c8471019901e6498943c803b50f41e0400b80f200740e481d1002a066417f81a10016251412f8d5306fe0042005c079003a06840c9800b27f6545c20a4079803a074400a82ff00f207f49684079803a09dc0e886e7003a0bfc968801d03a2028417f8199033a064c13b800b039a10942939565264e4a2c02d919704fe042453592d4803701549e880a50f4221ca005c277002a0074127873d1c5e1b9403c81c902664fec016941702d207340e880a1033a0bfc9a895dd068e07ec2f7829f047a131cb69801b06a6002c5c742778342007203cc56d0e1201e2127c24f002a007471781c9026603ec0b4849705f2423c9459181255a0374023822302aa4b440a0829f090a1e84966967d2585093e00e81c90266009cb7941bf97ae099c62741119562309204ec5e511324c1a00ec111003a025c088801d061e2ecc00c80a1002a06fc127809d2f36045644c8b42813b51d4adb873d0aba1d343a7851d01825e3c05f809d010606dc0158029004e0a2c25684c32eea5e5c0fa82090d864bc4a7a85b132320452127c0071cea0f0408b978f27f609da0dfc1bf03d7157c44c855a837f00640df979b073106fe00c8b4311320e62088c1ad036a06cc00a85330a5e00745d9801901422e6c5a1889916a6002c9fd811111fa52fca5880c7184e0822088c0150a5e2ecc00c80a10a6606b400e8b9b168622645a9800b27f662140d988f7036a1f941499565021a44848eb828f03d5043629c9845238100765d980a1021a0b9400a81bf02d20064162956126d2574c9fd8089010e020426495a10222112438481f50bca093c2fb939f00390b160b48015036e3084092829f0e12131c3c1942b0731043600a83b1097e06b42998bb3061e0b940df873d18420b143a684eb0ada043436143b1802a2ecc17881bf02d21a641a382c5802a2ecc17880a10a5e14cc16d81ad036a0b940b48019058a62121a3c20f0422021c2c942f18e7a5484241829f190e0eca16dc43f0f8a4fec09d41859e323d440c28f7685ab13b49e184c70abe080e384878283ff132437787090f06179472e81ff04060f0417886cd30350a662148f7685271f94139ccbb171e076e29c90f32542463406b9272837f1aac35c86b30d7a114cbe640cf87ca4aea052d189230a42e416d918a814302840ed80a504e619140df40a5802a02840d681a503b602940c980cf05fa5d7c4154277a8825e6ca5885e4814b191439e956126d2042cae984530112131c26488ef03061ac438480a50cce0d72139d5a126f9076e0ed80a105fa07860d692d283b702840c98bb2837f568409e40cf814206a40d281ad0849028605080cf2b6e067417e80cc819f028418280a104ea0054067852f036e013c53b8a74819f02840678b99002a0bf49ac98930e1200a401681e1288a2b54347813908a6121c0ed86c2819f028406797a705fa2b5429395fd0a45033e05082fd019e00649fd93510ea6621435286ab0ad200540b495210276098409c84cb011214cc017835d0cca532cbbb943c819f028417e8569019e0a7c23340cf81420bf413b80cd02d20054a5483e1282e0a54a1e867d08e2082c7ef83b08143005405081bf019d096e322868b0d0a199c446844107061f1a0dfc1c903a206840cc82ff0ea6097c19d8010827b10b4104411b8c2e4de2067c0cf002a02843368497033a066417f811b255604f4ab28823250e46d48bf92432116233c0aa810502820934139413d819e04f4050411b8142545c08d80a1019e07340e48647086604f402881bf184e084209ec199033a0af208dc0a10332067406781cd0d1609fc15e40cf819e02840e880150a4e14940fe81c9033a066417f811b053e04f4238805a827b191c05192ad21c6460493580d72515046e22984c90e12097c2638f8f0526124416a843307021a2a067c1a10143028408d930681471a24345866530b9007600e8e5c8143028414f811b022d028608d830f002a2ecc32280190e9a04f49c79457157e157c1a3843d014205a45cd40a1836e131c06787830146028209ecbb3023600541eb813d02d22e6c44c80190c8a1794344868b1cba07fc33285b505e2311c37882990f16096c3f88d0087af06dc26383d7120a239c3c183af0143028440243d780320e662f2988482370c3c00a811b088a12c41cc8b9920520f5c5a14445823606cc00a853307322ecc322982b0d4a1aac2658ced27ba13aa216c93504210e6608d81b503660af68c89277257a4a9406b90f682370054299852f061e07f408d84b111fa12ac15e8b9905f21cf43a686c303c262f410842bd802a14bc0fe811b095612c414f833b061e0af43a68b9b0e7a22641e786c3051602fc05d93fb29610af600a852f03fa046c14f8b9b002a14bc29381fd023606d40d9853311fa0a7c1df80c683fb0064a0b8524823700542998bb30e7a19140fe811b1732522cc2e80310052077c332862b0732209a08dc1fd1766046c0d980150a6614bc187842d1736397400a85b50c8a0af4344864f0cca0bc4378875911824f9449c442d83fa2ecc08d81b503660054299852f061e0b1415e8b9a858b) (ReplayFast.packedGroup 6 0x1e40978213010601d45cc866d0c42188c2b8853308321104199808f035a06d405488991f5e3e6c3c68eea80f3059428b820a807f14d400686190c220bf47c7982d035a07aa006c2ff0019006ead8958707f9003600d81ad001a40a400a82f70a4a11f414c889920423ddc80885390529003606381ad002a006c15782a3054e003417b86e1051a0bf401f83a704fe1b0c0d981b5052a021403c8899078656b43f2810d0c92028c38585330cd5028e3f281cf02d2267402a85a50b36169c4f38cbb171e204cb4785390f1221bcb8e90f280f3035c051816900f21684c2e407983fe1abc03c825f1ce9028e1d783bd0c560fa41ea4085802a1b841d386c304fe0a3432380850cca1c2c24b852526c6117424280a511321f940518100814b265c332861d0c8e0e6c32b83cb0e1e19e452d81ff13ee01e420e8bcb0c8206f408291c0807f031c00a801b05460bdc052817f2b6e0a540c298ed01e219c401f87c5017619ac013972f0a69061600a86e1069a081c9ba83b5187214d20bfc1ad1841029617e80c7035a005400d82a3054e0bdc3708647014a3084adb81b3052a63b407880bb005204f415e410d807600e45c4869b0a72492a063c01505ee3bbc0d6801505ee031cbd380c4818f06b400a801b05460a9c17b81b3036a149c0634101839e09ca063c01518420af406080bf2ee60eac04181db0052586410640a582e20cec9ba851480370bf400a82f704d206b45a6818502fe56dc02a8899133a003437081b305f623dc08082230a4e0e6c1e195ad047a043424b85330a4a501447e829508ba031c4fb80a502ba279c0de801b032104365a68101044606ccadb8055133a00541468099021a2734ac980bb005214d410483f1018d09a60d68b4283b709a404c415daaca28c4a4540858c8e09bc315400d8c2e189c30f815d2f4219c414582e529520214b328015054e020cadb899d05ee06cc3df8b8f052a09b43f281db00190b9600a828b054e0574a5480830c3e189c30b95b72f4206cc3df82bc8517057400a861f0c2e189cb58862905f60a2a0aec2fd02b90b6e85d90c3030e40da16ac577023505760ae8627002a0bdc370828d036606d40d682fb02fe0a8c15783a704fe1b0c16a87090b1a035c14a42d58cae026402a81ff01ae077c3df948b0492021c03c8027026a12143878641058b108c90d415d82ba3082103d3751d410576c05861f0c4e185c3de410d96a605a408691212796081c0ae921a851716741454293aa720a2e518824884ff11f4bfc41cf82be073a092c4b3024909de3fc87db04e109a6ac998ec84c34dd4501425fa8da1c441a2424f80060c8cbc7979b144507ae7678f75030e3d3a06bc45103fe035c1368cba839f05540b19166824b0f1447f40d7883a049406b91a9030e41f20e6c8c71ed9068e07a936082d30d548e04157870611020a7c3bf0ef1051e1b383711fed049685e8187207902760ab86970c4a47b203cd0ad244a061c8e4403f87d219c200ec7e905ea245c1c08690802b002c1818015039a002a00ac00b003a01e400a803f0a3a027414f8096813b0064130403f802a01e414f800b003a025c00c827e802b005401f807909ee03a4968803f002a01e427b93ec807f00fc0b48125013a068c5cd409d824a02740d2803e824b002c01f989502d20074174403f80f204940a7803e824b049403c829f0352051a0a7d5b70249051e00e8116824b002c00e989505f606dc9b3944111e1047eb44837b122d01f608f8d9680f3002c00e807d00f24d9c04b4079802a01f409280791735049603e8015003a051c3838124828f01f45cd807d013a005400e800b02d251cc0b784c7004e0bb4180823b11ce1abc34585e51245027600e800b036e0bec134407d803a07ac00a807d0016073404e8019028e053a04ec01d013a62120e6c2fb25a101f600e800b02d24d9cadb81b6803b06b40e7801d04be0054299852f00160b2400c82f90d1e066c0e6824f00f9073e00a801d001628540b782f5039e1cf417c8fe8803b068400e825f1736097c00a82f1053e0be456a401d8342097c00e8b9a84b7114c9fd986504b500760058a1504ee4fec00a816f04be14cc29782ed0116020c11d823708821abc3458e7505f6007213bc25f05f2033212fc1a104ee006412f4277802a14bc005825f04ee09fe0bb82ed01060e5ca5f427780160bec00a852f25a22264a1e988484c36254060425f84be0be42b4425f802a14bc005849702d251cc50a816f05ca1cbc01396f3017603c417684f105ea073c17c943d07d9093e4a6824f0bba24ca127c70708a65a2427894f8837b06f40dd97fe824b00546108125173508f601b803b2291080e38386db17fe03a439641ffa3e646cc0c3908683931a2c34483810cca0d72091c0e32e4101e6297816900f20b540db4101a83247ca050d75711e101e60b4813b04c2548409195f70406131a005c00b060a002c03c80a10392040404b80a1001601e40e481012ebe045a080c1010275072603c800b002a07240e884ed0ab614640ff97a7012d07fe0e481d100f20054276855b0a32002c2af80a102d2131c1be983f07ce07fc0db41c980160c1403c800b05fa072408b800b2ebe23c20e4c00b002a505c03c80a1039207fe0809368839305a417e801508a606dc0e493fb2a2203320e4c01502d206dc968829f03fe))))) (q (q (q (ReplayFast.packedGroup 6 0x3f040ff8ab483fb035c0d3820b02ea154c10180f50d62188435480a7002e06840ce98ff03fa0b5a105d92f0407035c0d380f504060e24499420381ae05cc0d380f5125a50e20d3d027037a035c35886a90406069c4b5872a834f076c0de820300ce1ac435f856d0d521cac0d385b5056a0a7c7e08ac515a62ad423586f28407035c1868202840f0c0c06b42058d621adc0cf819b08b507fe7d78f9b04b23baa0e6c0031efe15d47f041338266089c10d8f9282673f4c10c8fa081af076c0ff820b0d7e2f8c06b8073004204cc0ff95450416035c0ed80670989035e0ff820b03b6301c81381ff0d621aa4105872b04720cfc7aa8611037a019c00183230c4215b42b7954501ae30ec1e58895040a4fa40e6975f040d035e10a86a903b6184498d81bd01ae141c29540d783fe1ac4354820b0e5606f41c680d6842b07fc35886a904161cac0de838d1eaa142c24a420dae9e0aea105c30103ff076c7ee81db061e07fc10583bf037a1c9c106420b837a085410586bf03b60ad40d3c6b10c3215ac308856d0d521a240d3872a842b06f4101c727327a3c0c0b182028417076c18785cf037a1c9c781993d0407019c00183230ad665345a541ffa04e080c30881db03fe1aa498d81bd08fa14aa101c1ff0d621aa4105872b037a019c001803b0ada15bc29b84f727d20cc41a88feb1f223dd4193892f02a658d479b41ffa04e082c0de86b10d521cac0ff83890c221864342854f12b208320ffc1ff00ce1864308868904163c0c2468202841b058c04241ff841a06f4354861103b64c6cc68856d0ade06f49f4820b0d621aa40ff872a841b082c78186190c221a240de80670a02080a105c1db19de06f20edc1db204d080e001856b16362d2c1948afc83b706f407486b10d52080c0b88d1108fa076c10540e989ee03a2105c50f071a1caa101c6b10d52080c3958bed0406006435f82b905f101064a98a8b008226d2103c0031eea40347c68f171e9e3f5410f85bb2d29021600183230ad60212101c1db0ada15bc0de80e927d21c9c0c8806700060c8c2b58feb32a265345a441ff837a1c9c30c86110d06019c2b68f0316a23facca841db837a073e2a1902c837b06f4c9741cd9e4e3bea0dec2fb1fc9064635886bd0d6e15ac3548233054a28620c2c7f30a4905fe1938f5901ba3ad20b1c003064618442b8823329b9051e1938f6901ca3d62097c147000504867c682151f4504260849937043a3df2086c10d1bb63daa064c00306de0dc480140c7acda3fba03fc00306464c4cc8d8aa880cf05fc033817500fe005417183890d62186430886a9018e1cac12285ed01920cfc02781a1120101fe03f80670d621afc2b585710d52048418680150e56632415a41218c221864344801505c6031e03f817f0d621afc2b5856d0d5206f4395407f82fe019c06380e900fe04841c4819103cd048600181630c2201fc2b6856f02fe031c07493e900ce0c2c0ba86b10c3215ac3548689030a26e439580151df60e34c8181e70426117423e812f029a3cb47fc8ec7200a3f2c0aa8313071d01fe033817f06161ac435f856b0ada1aa418480150e5601fc09041858c32019c308817f018e0c2c34480e90ada15bc9f485710e4e58dc78199511cd9058e033817f018e0c2c07481750d621afc35480ed06121cac00a838d0cea2fb40f382b92b6e11f4b1a82bc80cf05fc0b18185039e019c0c288991fb906160b1817f02e2019c1c480c701d207320b1c16303b60b340c281db9132019a0e7c1892daa3f72033c01500ce1ac435494a2839b143c0c8c47d204d019e816817f071a031c0c88171039a143c033847d035a10220e6c17f0e4e031c3088203282e03a42928fdc80cf031c00a817f032205c41c6850f025e019c42e8534837b0ad40d3c235320506460bf87270c321afc2b586110ada00544a482b93206643c3444185835a2b2a0bfc6b1299e00520b4c4630255058e0e6824f101d049630886a90a363572086c16302c23d6a084d9371f4d035e24a8f54818f40b4057c5370a5e0002054c07700e21122052c0a5001a0054054873d0d763f7c06b8527015e511400f830101de0ad415b8131288a0b9c014974e815f00347ef873d0a4e0efc30d86130d1102a6052800d002a1b8406380a9015e183c33e867b26361494293944f02d21762054c0c70152003400a86e10ea61492054c0a50212191c006930f018e0efc00a810d01520f0c344868b0cca04940b4c47d287a0a52092c6e104c2280c14e957e821b08b4084c0c7001a005437087530a4d040601080730269035e39e85251fbd02be07780af0181031e00692d08153003418740a5801a0422051ce5d14da16e4537400d85fe0032042d94d32362f4203fc6190d7e184418482b917da1a1203cc6190c220492032c6190c2201e4342403f80ee01d49e7400d85fa019401f801505ee003403f90271132069c0f5406585fa00fc00a82f7001a019403fc56b0ada17bc3798f032a7639d4736807f17c21bc4a574065801a15ac2b6803f002a0bdc2b880652b0610640fb820d0ad615b42f7800306461bcca9d994d32a201fc70084611d1d019601f800d07c60fac1e98065000600ec79b8f752a763eec7ff8ef3204e054c112957d11321e24b708ece80f36504344403f802a003435f86110c320bf4342868931fa25241c58087007e) (ReplayFast.packedGroup 6 0xab2101c003280107fe00182aa83fb000c38f41fb80065b0a0f5c0032b71076e0019528839f000c15841cd800618aa0e1c0030d85058e38380ca824b056c39881251511031e06381631672146458b8aeb16761b44bfa8adc837b1d14455931110ae34dc02e8d38834f191cb0d419186260d3a0c7c8b10fc661b469e4185a9be39aa0bfd5cb2b8e1b4465c40c78a52031c0b18b3b030a0d8a063d3b70abe031c0b1848502fe14c448641898ed22cdca5e8af6819335dc0644121824239d2086c10d1b9105fe1718731299e0b8c35a83250571031e2af81631672031c0b1852902fe061659d81850b1e2cda0c2c63f0c7a2a920bfc6df03c605fc22987072d12505c08182f482ff2ce4298873515f62cec36f8ab72a3e05e63ca93bd1615058e29b93b70001052ebd380cc824b04c40bc40c7818e04940a3ce75015702ac73c4125824a031c1ab413d966e241c59d4125818e04bc0924133b0f237f2097c6c72b9622ac99d931100ba0f32092ce7d024334e42b38d92821b39d436381c328a10426329986f2bad031e06381091669031e0638109021a14bca7082ee821b2bfca19855f0a622cec3298b2115ee2c14c2b8391080a230445e900b104a20b443b887b07520f6c1258e9e821314dc00a94e10001040e001816f29121c72063c5290e661acc29b97f30abe06b438682fb018d039e29b800081af572c36886c716390326aeb8afc818f451496691f923723c4496140a78d5a162200ec01d282d028e9be813c810b1c8c345407f830e5552002c155000901e601d878e80cf011442640658072148201fc38112c9005e0e88a7e801718fc2454005843227a2001d027002e1ac435e800300ee001401f85512b0a0684c6a4005800601cc038801f00ee005c002807f0016019c28a85170a3e02ec03c8533111a0192033c003000a01fc038801f017601e4033400b80060014005807e807f000c9a58017007e014c028804f0ada407c79b995111c63ffa03fc017007e014c02786b10d7a15ac2b698d516fe12245208a39147616e4815400b80fe000c00f800b2cbe01e203fc0d7000501e6002800300e601c403a8077002e00343fb818880cf4d2c00b803f00a6013c2b5856d11c223cc47588ed0b72339a032c04d00a6106c00b803f0ad615b447988eb11da019446d400b800a005c001803f00ee032400680672cca002c0924067802e00fc029804f0ad615b49a58a71146a028c67340658b72063a001d02d00063f92005c6bf0ad615c4106801480070bf403380050c221aa400180e72635000e033800b000a005c2b5856d0d5217bc3a9856b002e15b42f786190c221a247bc889905fe1bcc0bf80170ada15ac2f78065021a18643088689068604bc4dd8efb0ae26324084800d000600ec44d93d31ea5019e0d080670016001468c8079061e595403f8899010901fe30886190d0a15ac7818a71039a3a0a03cc0170ad615b42f78065061d019e002800b00ce005c00686190c22031c3448c2d11321bcc00b991b1135019e00b800d0265002e0058a8d0016001400b80670d62186435b861100fe0f1403c8685079e4f3c44c8083139a52fc12d83eb035a116a03fc017001a051a005c07f00ce048400280170c32184405383c52b0a002c3438533032a053c102400b802e1afc2b5856d279e5aec4a482351f82002c56740a780fe005c2b5856d0bde029c08141338ad615b42f780c6814f1afc2b58571014e07ea090c12100fe0492081c0170d7e0aec00a8102824b031c0d6874a824301fc03380170ad615b41c696bb061d01fe03f800501cf005c00680c7802e186430886852c9101fe00b8067071a4f3c35f894905f1019e03380050c221aa498d818480cf1fcc30c861100fe1a14033407f800a005c00686190ad618442b685ef0d12226430c8611002e15b42b585ef0d1263f411a87f300fd00160028545205900160e7800480cf005c0018323262654ec00b856b0ada388c03340a782c60ada002c6110d52001405381212635029e00281330a3618440538125018e53b4ab040c782ca031c79386110d524c6c00b82f702760224c9281eb01cd029e002855f026606b405341478ad615b42f79648814f1844354931b15960bf405341338a3a5e9c06386110d520bec98d400596120012090c3090616031a073c0170c3218443418133144a039a002c0051fc9040e5128fe08193005c30c86110295029e3f98017000618642b586110ada1a242f78a251e06406c78984631635019e00b856b0ada389a002c55f035a019c05383070fde14a422e8f27321e04340f58003201a3b3c0908004814f0bec063406780ce029c28c994f05fa031e00b86190ad618442b686890bde3cfa053c0170c3215ac308856d2f4e1a242f78f031cea56f41539895142d019e03382fd0736031c0648537002e000c19186190ad618442b686890bde3c0c73a95bd03223fac08180a7009229e47ca8fa0814f005c2b6856b0c32184434485ef1e06051c001803b00da20d420f900c80cf1fcc2944017814e1844ae8801700ce035e2b5856d11d623b447a86cf0c6e234c379870129c9029e0ed80d7037a005c01095a900ce1afc2b58207265e4d542624017834e035c105855502ea080c07a8389011a076c0fe806700060c8c35886bf0d6e15ac2b686a9014e1cac00b822f046a15ec0ce82b5164e)) (q (ReplayFast.packedGroup 6 0x20c045808713fe498c024823b2552420c09392a7036606b40da9179235e43740c4837706f20dcc1b6929f25424a4c94c84af0235062606d82130106022c00787652e3601649b6929f07365b841e98440824f47ac0a9816102b245e49508127226d05e60d592a6824f597495240b585fe4a2a058c19b254d003e00792a48123036c06a815b2105003e0de800f22f2013c26881890039003e952800f253e1514953400f81624a841ba809121ba003c0bc92a50a6e007402981012532117424f94f3251102c60d392a4812305e4952804d034e0072007c17923d6038c95281530a6e3ef47dc913701fa063c841846f03825a043d887b30f6e4db43cd8efd0f262034419963d19c6049c226870304fa224436c877b0efa221441b809121ba013400e84d108ca0dbc1d08a3f2dd63fb43c2841f001e18d405a97ce81235ca44d696e101220e741d188af0161063e952818f037b4a840d3c543254d063e89b817923d6038c95284d106ea56dc00e90dd00a64a6433b81968317022c109835b062223ea0c4c547254d05e695385472549056ea8890dc82370f8ca4740c786ea0da41b792a125324a4c1f984af291d02ae10a86432ae1028607e957b051e571201ec23b13f900ae27b8707005620bc3558fd10e6200f4345843b087a24ca01ec03d09ee00ac39882370e0e20bc3558fd105d600744c3815a807b13dc0158731061a13dc015868b0a9a046a015c52f005617ac2f685d709ee072c055855f112e261a015c02513e618bc2da894d14d2175c5258a4f1172286a012c435005617b42f5802509ee16ac297812503950096012802b0bd617b42f085b5086a069cba081e301ce031c268850b0a021c6c39081850312072c3af876301422aecbd2831b03b609ec575940b10064f9c9f288c302f200f2063c435030a06240e580c6831323b446d88f9058223820c2c6470cce081c7c7411b824a074a012c435004a146428085570342091a012d741023606140e9802b0bc25d0421a811b030a0094b7f83050389061621a80c682ff02bc472411b805617841ca8435034e134427b85510a8624dc07380a1ae8250cc01585e10b6a10d40d38abb02fa028408d88e111da236c47c86a1052d05f65718b6116562c444fd8b54823723d447088ed11d6237c46d86cf0235031e0638560805700ac0e99891086a18540be825d00e601d403b99468057624421a861502fa09742b0850b0a1200ac03a99468057624421a817d0ac2142430a825d0c8e0f1c28080ef145608c4bb5833d005651120bec17f086a05f20bfc519086a191c34198910a161424346827502fe00940118101328e0f4419e86e903ea0bf4447417f8a12142cc4886470d06146411b8725328e0f4434682e3004a008c3f3972682fb62440be9741018d05f6186945482b71cc4186856080cf076410440458122011406d803500ce24ba0a5d0d5057e42e209ec0191a7504be00e855a824b013ca1841218a5e0c7a08fc01d0ab1046e2b286ff10c6222a086c2e3282d035e0d080af0006005417181ad02960c3a065c5430039028605085d7003a153c284850b0d19028600e854f09ee1404284850b092a1a342da97e90236078c050820301ce032c06b810d1641028600e85010e7e14a200ec01d0142032659d8add15d60b4c00c8b36815710ac3ff40a1802a00749c9801d0a3a146c0578537000200542af977305ee02843478165036e110c26340a1802a0bdca76817d0ad20954478407d80fa387a030c0a10ad1007600e8b39003a031c29b8001002a018421b843102c60d5a030c5290a6e000400e80c70a8a01841ab401d8192031c0558435023e04842948545087a00741fc41219676047e06380ab0856032421a801529c2047ca7088dd0cbe048437886c72a39048639b8dcb1a72364c627863d072217c41d68988823f39f436381331b2e314c2398dce8193032406380ab086a10ac29b800116422cec58286fb0cbe06249e6403d965a2b94589803d16ad0436a2188c1117a4f943b4888b284e2d2206bcb0316022b6cbeb8ae681972cb458f8ae52fae2bca064c0c7015610d421584010a521b7c55b80c90196039c5908af7160a57b459940cb9c8e37f466a8dcf1ce60e44c62865b0692419a064c43b087a10d409280cb02b658d435a86b30e620ae419287328157031c064810d0a32108408f80ab166a2cec5828b3701ae1bc414888aa8157031c064810d0a32047c1db80ab0242240c0de41219cf2335473e8e1f031e05fa055c4210802240c0978745116621dc09080ab0c6257342da85c529be017a097ce791bfa39f431886552b9622cc43b86730b6a17140c2411f886210dc2008163023e2cd459d863102fe22cc43b95cd0b6a24cc398411f886e10c40b18014821b14a408680c9018e1514030811e821b14a409e80c70a8a0324030810d027a031c2a280c900c204bc090413d8a52032406385450802373c73c813d00c239f209ec6c70ca2514473988b30c0a20944be8dfc8193031c29b80c90a3210840008b3516422c5c59d8b050c621b44b0540c9827a039c5908b351276032209ec0e71675047e09e8b34814b062c901401d85ea505c11d801c80c3535ca0b82f505de018408f400380060292031c00300c508e600195ba845b000c3d5421580065eaa106c0030dd5082e00186ec840f000cbd042058006) (q (ReplayFast.packedGroup 6 0x104034c07300e201d403b87f680832394020873f009e01340db80af003e01c403480bd018901a69eb806908ba2394027804d036e02bc001801500821cfc29a85250e0e4b4407494ce80d32394027804d036e02bc00193d711ca02bc08d8a1a8083014c091870d0032234446489e512a62a2c1218925024e0a344da80c30fd6010454d94c3021e0b1c13282631006055416e93e50ff225d403483dc824704b40918a9a825b4e4c093c01511c9048e4da89e505a62a62090c95d00b9046e4a68534821f27941618a8a81ff0144027918124d60afc956404b82aa012a069c2590011030e0618952818f099c49440c3951608044da40c1948a102c52b40b18242274a04ac02d138102463708289038501e6c44874680df13743bf406d8a8e032a032c37f0a8601ba02cc7df0251015602a90e105f6438a02ac05500a2013c0a590b902aa01643d1814480b30164028804f0296435410c90b902aa5a3202cc02300ea0a34032828d00b10156039802100aa0a342c28055051a008c03a828f00cb07d48684055809e42e402990ef21f2127c879849700a24354039807700ca01543fc80050e1a14542a190f680ab014c87790f106d20144027814b118a42e487c849f21e6435410c815500aa04b49e890cd0a96268c2068417082626544d782a113210196028804f2172014c87790f9093e43cc24b90d500e601dc2a4850f1d3a117438680050fea1e4c44190b308fa43da02cc073004216a2025c219057e28f2024c9830cce1de2022c2a92d5500e629b83130076012c2ba822100da2074403952b12561044201845d00ca5b9c38684970a19003e24e96968013002408d90dc801300e406180b50012003c0bd8079009245e40db810501220a343708095254a011402c928b24764a14006821f0e1a5a1c15f92630412083c01687052aa21cb204ac04922f202d48f5815301aa02543d49754812b01243cf9178812302d4024817b018606dc00780910f8602d48f5804922f200540a984ee8123005405a804922f247ac0a980d5010f125c5b3407f8f261ecc4de4079816a47ac89b817b169a03544de9137016a05ec5a680ff012a1ec43d3818080b30054153928a809306cc953404582f602d48f58015167e0abc9454009801200e604891ae801302c402c804500120efc952400980fe437406a80550072057c02c804502f601241098083001e4a7c0048099092e021c05d92a5167e009c1e180792aa20302004d29f0736084c0078539254e4a9495083c3095e4a4c493836f08ba11f4004913681832124950928f03d9021e24b80d51eba049a03fd5b700b101e61df83c3253e048c9494059808a0e6c0bd8039210601648f5845102be5d6c443405980f202c486e8055210601141cd80490072084c0438083001e057c03f964100b20f4c203929f021e191c49a938125260dcc1b892a9254225dc9534045809200e4041808b001e031c86e80b5008a11041f192a6808b47ac0af817b0426020c94f80d3018247ac84184510089049e8bc84c1254d034e1b7837525264a84a1f96f0818f031c0ce91ea818f01240078905253e54448418213254e06c48bc80c72e35012602480b1816a47aa024c0912532012c01c821302be02c48419425006a036c02484bd253d012604580750106021c10980392532012404891af0162420ca1292a501a64374007974b254d034e06d803502be003c093929f0882034c1e9970f2551049e1b4804481a7012c007844108920f4c54495350f121ddc340836725420d2c94940b18092020c0604091835a4a9a024d2a52532012c01c82130092420c01a809123d602c48bc815501a64a7c5ee83690eca049c9b691af2e3a0562069c039012247ac058917902aa0124841803507364a641db9293024e46bc082814f01a6056603c90dc829f0d9c0258213001e25bc9e8845d0f425a5c0a092a1092e249a093c195254d02460249083006a0e6c94c804b0072084c043815f01b6024494f83b725260d9c4b7805908ba46bcaae913708de1e1a048d29900960da402c857f235e4db404896e102f24372048c1790ced01261cd929900720efc1e1929f252602448f5815f01c6012433b811b836a4a9a048d299007202c48bc81550122012403c8bc0812319dc03cc19f254d0126025836f0076084c3b2881512de021c045800f2e4a5e7c03c98028073021c041808b250a27fc119823b24c64aa418191eb0236049c048929f029e4a6401c839b254a0f0c9498b6306260cb440588152d4a0f4c7db867680734a7c11d8127046648ec041808b010e27fc93192a50426020caab91af0072054c0b0815922f24a84b2e91368073038c01c80490eca4db4b8e815a829f046c04180c1250a08cc11d811b254a4aa40a783c33161053e942823b0236049c119923b0072020c045808713fe498c024830323d6024494f80e30426053c3b987bb03ae0a3400a93d2829f054c0b0815922f24a84b6c91368123046c045800f0122053c9524091a50a046c165808b001e0c0c8f58091108a4a92048c3d3046608ec5b19293024e48ec01c80830116021c4ff926300924aa4109800f0cda3e3caab80912a2246bc86e95350f12202440c87772d4a17440a9816125321c348bc89112541049e954800f06ee0dcc1b6929f25264a6413c8983062e021208dd285060647ac119923b0072) (ReplayFast.packedGroup 6 0x3c8a280fd02a247e4038804308ba0112021d1f900e20e240218051a55a04b48c0800f228a03f4b7b8c8d232e1ec43cd8ce3057e27b201fd2d3032a47e401f92d0808b01fc094403f801e4514bab85250a4e423c22e839b03d2171a01ed2d526e249aa013c47d02da154408f400fa5a6068400740138eca1e6c3e9400f804e003c48f92cc801f009c00792c3090a4b42007c4d123f24b4c038800f004e1174096918102a60dc4009928b01de00fc03792ad02de011401e8051258a50f424f831319d25c148dc839b2aad011696a82210436491c022926a80e3038c06a92c921c60fac097406f801e03bc7f48227043e086496a924724d607649bf822d241d004e8fc80e1007e088c00992ac807f1344007806f004e1174091812d230247e40a980472cfa21241b8810e8027089410e8217248e49ac154803f28e5003e01392d3025a46048fc8153211e036c968847d090a4b349618371002650f40f091b9019a041404380710162003c96240b180125dbc0588225042e4b542d1926a816304b41cf918080e3021c01392d108fa004ca1e92cd090a4b0c1b891f9211e036c037845d25a604b48c08153008e03dc058849f258a0f8c1be816706b601c422092d506224ab41cd822711f502c604381e1019a2c82043d08f03c246e48fc812d2302033406d8153010d004e01392d1090a4b0c847806f25a6004c1cd83a125922cbc06b81190131004e968802708fa4b3424292c306e201bc22e812d230247e40a98099092e004cb82406f81624b4a009c0132511009e9698027007701b4968402783c246e401d8027259a4b4c8fc812d23023fa49688b2f287a22648478101092e127c03792c52ede0f8c1be870506b60814396802f0dc204e2080cac30f3a3bf4443839b0a4500ee969803b016302c4968403b8076558437092d100cb2484292403b804e46e406692d1113247e4968801d025a460496692c9287a04240a44027a5a647e40969181008e3fa40b88101027604d4577820b25a20a340178027019a12c4289854300ca5b04b2f850d25aa279c961870d03fa046c01d89ef2559040696981010a864b42080cb2f25a247e408d817125a604b48c08153008e3fa403292c5028a143c487850d02020d941c692c325924b5401d8039248e04dcc1d92ac828b4b4c7f484b10415047e08f820a826f07f409b411b81b6046c847412f81b603548478fb721c504b60d992d2824f22645d64107a55a087c0839246824b4b4400e8b2e824750f444c92d082434d44295411b81c6035496892c92cc2438a083d2ad0432089c93581ef25a903ee8a29197056600542e1404b842600cc11982350452002495692d524d60dcc15f804b04a6037496483bf211d015eb7090e280830dac1b892c5062e4b0a01fd2d50f5a07642c0822f1fd203ec0f59181024200fc0e181072ab65c0c2c892cd02364b1201fc1d925aa08bc09081f90ae61eb47f4858103d646040e79145004e0c8c7f38fe308961b0422b80412df200fc9669815258a55dc24f8057062a32da090cfe90f5a073c8a2858103d646040a880fb004e07640f282c906460a3414e81ff08ae0104b7c803f259a6054962842702d2006c189849f0f221e5c3cc88151022212c0c8832f1bc6139a055cae115ca2a8432c800a806708c4019404987760e0c07880490156260a08dd6970f4a046a08fc50f0e0e145a08dc49f04d5043e2728109892e0262081c3172ea20ee4b8185a303be0c740e641018712559a07fc22b006503ce38285d71939032e1338120818f154c00e40c591820172061c52f015101bec42806f0d9102f66be80bd1c3d03061468014817b347414086fd3139008627c84f5004213b4296842b1f1e2f1c0108abe816b0d648f480dd20d5024638382f508a61b7ca0b810312b5001e003809080db001c03640b1800e032a054c007025d0236003811e803b001c00e4077800e058a03ac00705a901ce003858280e3001c9b94069800e15da030c00703a5014e003824480a3001c496404f800e2a2200bc007002d01360038a528083001c22c4033800e28a2011c00701e500860038494803f0234003c04d00a6014400383f700c1001e4d0800705fa0c0407f400780122394003817f002a014402680530a6a255ca768a61008202d408489df00822a544d78113129d001e00381d1009a001c297804f00d206da003c007129a02a40288053009a337c5038021003e23940c1810100a201040608b52800f014402088e500a6008400f8023009a01c40068033024a001c9788a0e80e302a4472807300e201d403b80b1017a1fdc2b440b180a201340298cdf1cba282405892f0817b008405e955125a102f6028943d01530684028804d00a6337c030d2f1140d015603092d080a301a402a81b90802010447280530042007c011804d00ee02a46ac9753060600540d08393060a0bfc1ff80090c9e01441db80b5017a049442c9551056d02f6a928098816b01044aa80c715290146028804d009e0af2054c05511ca014c02785370a9a1554263800080ab2394038801f01762e6c4728071003e02ec610805505fa0084aa8804111ca01c400f8023009a013c03b81b7015e0f7c1248447015224f41f483bd039901564728071003e02ec066404180820bfc020830300820144026804f060a015405a80ff2a2a46045c6926a8083)))) (q (q (ReplayFast.packedGroup 6 0x2cea018c02305c60bfc021868b0dc21cc43958705001e0a340f1801900621cd4b6f890f11520124333803b08ba11e429a930525464bb490e915516be26aa01dc8a9121e5e0c1db803b3016044c59085e915cd00ee022980b007501160be8d551a5e345c1a4848080630b8c02186e10e561bbc00c80311a76044c6ca403183aa4e6c3a3401baaca141c3828a5b0e1a006c034845503ee034421780f110721dc4018802d06c21f3451b977523f623dc9c140438bae003c00c8043008a355c69886ff008d010e007804b0bae123c33080510e32010a028c661272e22fc1c3404b8bae178409e81d50ec21d1c6c788ab0df24c44a8740478bc216d400c80451abe355c6a894270cba22cc9f2835f0b2d01162f085b5008a21a44ec80431d260ce47534045a6421da4c538daf284e3692021c5b50bae634a020c2810d9e61fa01fc2f9000900f63568888807702ac56c403980da0e9a01bc54f018d00ce078859e80470bf4002401f83664c1a00dc5050a0e007a009c165282e58d2008d5b7033a3082007c0e929ad001600288cd023647e2002c023000a006ca1e9515001e0014008981500464b34269801b25920dd40969181228a03f40a88037008e0b240838012802304b48c0800f228a03f40a88033000a4b3409691810022127c962801b25920dd4007914502a200dc023879727a200e495680a10432089c923926b25aa0764b814039825a4604023800f228a00dc0a88005259a006c96483750f2e4f44008849f258a125c011943d061a002411282170079004600292cd0046006c9648375287a04b48c0800f228a03f40a88047002200e43c887990f36212c42384e705a2545201cc12d2302003c8a2815101fa00ce09480c10255006e96980230a6e04b48c0800f228a03f40a8803b003647e402a80448037008c29b80330076006c962837d000a4b340969181001e451407e8151008e3fa407a81a308820e6c01c849709ae523c1ad976f07de4b0c1888665031623ec195801f100e05cc3cc92ad0256089c146919700c64b5201cc0230a6e00ec0969181001e451448981950085006e01980230a6e0014966812d2302003c8a280fd02a2011c1b5849f25a600ec008803f01ea00e4961804100960e6c060801a8097035c21f4041800a4b340969181093e0dac007914501fa05447a595ab00b20e6c2e5986525a900fe0079145025a460402a89128077100400292cd001e451422e981508c64b441db8121068100ce01990e3000a4b340969181001e45141e9803f0076065c962403f800a4b341b592c500770f8c969403380664b4a01cc383007d00ce011800500664b1401d8038807f084c0838173003d00ee00292cd025a460424f80eb07d6067c29b8005001e4514096918100aa4b444899815076e055a019c0230a6e00140079145025a46041f980330076067ca1e80eb06fa110496883b7302a244a01dc03307e614dc00292cd025a4604007914501fa054424b84d32cfe4b0c0948797102200e4075837d2e2e1104188839b11ad00ce00280330073067ca1e40338356010a011c023092e4b4c01d8098804700cc00292cd025a4604007914501fa00e4944803300720014966812d2302003c8a280fd25a213a401184dc80730014966812d2302003c8a280fd02a201ac1ba837106f20dac02092c925864b54962805500e64ab401c81430f461e743fd8793007e465c44184df05b100feb5683b725a100e609691811fd20afc081926a80674b44019881b165d00ce0928005800a4b44011c06d25a5001696981ad000a00fc964800f228a46e40d091f901c62542008c0372cd64f4400a87972e11001622e803f259200140458365070a0dfc1c692d10022233401f91f900964b5496292c3259204b48c0800f228a054401b8047004649ac0339247044200e412b4023806e011c10d87868023037c06c908f2b6e438a002c45d007e4b240969181001e451407e8151002205d40f38517092e1c340a087a30f421fec01192ad0066001493580ff0012088c16e4023825a4604007914502a200dc02380230e4e002496a80e506ee13ca019c28d025a4604007914502a200dc02392ad232e00cc00480e504464f44b90837725861d6c96a401188ba0044968804b80ca1b8400a401188ba00fc96491f901c64b440328525002205dc028403f807e23348fc403f807e46e49688899211e010c0969181001e451407e81510096117409481c70f220e6c9b680572bfa149a025c03f0086046c8dc812d23024b4444c908f0126003c8a281510202125c99f850d1eca02cc1cd852b2c222d72021d1b9001e451409392d0807f003c037803f092e003c8a2812d2302010c02592c325a20edc038404b808600fc24b800f228a04b48c0804b25a201c648c852a809700fc24b8071071203d40ba801f025a4604007914501fa054401b92d100960c0c07d4071807e125c0969181001e451407e815102821e6c3d891f900e263d48474071aeae4b4202bc38912b210fc23a908f07a6015a021c03f092e04b48c0800f228a03f40a880430db64ca4b0894292eae2f3c23a908f07a6438c3e58140808700fc24b804326a20e240079145025a460428b94bf02ee170c8cb828d2b4207e2021c00f228a04b448c9180807f003c037803f00e2010c969407187120064ac2406f83260152021c12d2302) (ReplayFast.packedGroup 6 0xd40118089237e46848d684e1049a024a013c0032155007e008870d00e5004600080610026000c00a800100e204c400f80270072004400a800b021a00cc01e40118022307a013c00b0036009a01cc00b00de015c01f80338e6203ac027401f802a002c00f80590036017a00fc001090a0054038801f0016305460c80c1017a30443a08d34803f002c00d8d388027000c00a81b718c605940868013003e34e4013c027006636b49df88bd0ed2548c5d2403380f2158c31f8bee804f01ac032401f8006318c0db8165003e00540868072803f000c63181b702ca004c00f86f7004e0f64a87402784a2541a00fcd3d002a0434378950f117a1da4a83806b00cd004e00a810d00de307c0088c0d05a6314a008cc710ac63052001c0150dc20a34000800b0072068401d870d00460b8c046801b055e0a8c02880b5002606d40e180990e0a000c098847d013a1cc44f08011009e2264068801e8007000400581a1007600e405a80150dc2023415181c30e0a014404c82e3036a004c157801b00461c34001802702e2020a013c00b00460054146809d0022028432b801f80fe0054146800b050a011c13887d526da0b6c4d6967b20b500463f28009133a011a001c20f012a0842000c033000602bc0548003015e14dc00084ed02ca0172001c0870016007cb1a8003002206dc29a8027003e0044b1a81b7010e000c29a80992f4e002c058804d018a5dcc05f8957170e63b2001c00b0006017200fc00b00ee000c008801f036d01de00a800b0e0e02d4047807703f5023e00580b50121021e0198c2081070334287405d802206da005c00b0029011635a86bb01d2011202ad8f3041a133a01fc03f0bc9014e2008023133a265c03180bb011e01fc11f8047293251ac1b490de809b02cc06383e30155011e111804680970374070906c8017008c0268009037e014c329805d117a1da402582d31726099c005806e8097307c133829b00950136011800900a2014c329804d04ce307cc41800b00bd01365c986fd273a22f4990805510c2629c0264055973a0cd402540538222021c02995d711564cec02a808316f10156133824127223062029c05304ce0152028c8e9014900960128050805700ac028403b80760142013c02700a1036607980508037006c02840218042014203ac07500a1000e001805081af072402840a38146014206ac31900a1034e1fd805080d301a402840cd86760142065d7e900a10326c468050809f013c02840c791a2014200bc01700a10316c1680508187080c02840c1ae6a014205ec73500a102de9f98050816b078c02840b38bae0142058c66700a102b6323805081571a2c02840a5801e0232050c03703e1024e0af963280a3364469b80510ac639e2046c0231801022e011830e811306bc4d440878c6218d4029408589da030a031cb3b15d62aec031846d155501de044808109fa01da041c079172501fe17e8008807f01c49834019803200fa039c01906ad00e600c803880e3006468c406f80320cda035c01905e5019e00c8d0280cb00646d5406380322ce2030c0190a49017e00c8c1680b300646ad40578032316a02ac01918e5014e00c8bf080a3006473b404d80322dda025c019174d012600c852680870064293852909da007200cc0190085011e13b82dc808b05ac11c4019808e012caf3851b017a00dc0368283009a0064024939311d2023437884d100be051cb008044809b4d4417b804a804b009400e40438086012e00a80c88087011c00c82f7266a4c3c021804b008a0134024804705a64e4c69b404d8092011c16986330822194c5c980cb1819012e02180470f020122021cd8b27260bdc99a930f008601240238019028e359420880c50c66011c3298049003221dcae685b50b8a16f402f8d8f074a53dc1c8813280870bdc9878047272600640248d85028e010c6b24047808e2cea024c019166e011e00a82f7000901162078dca80871364bf0404189da2bba01ec0a90bca026201dc06d000500ce17f92d0805700ac0734025803214040128528806300742b0402783c6061200dc01b05c6008c18781990dc2078c02981a1033a1cc4395888f06761c140138287019d006e171828d00461c3400780430d16006c29b806101ce009402680372ee602d490e930510e24aea00dc0190062006c15786e91cfe07546cb80330d9e39aa019c243015a21b200dc03100460b8c17f80430d161b84398800f0e561c14432803d051a006438682b900761cd401997730036199c342862d008a2bcc5b08ae500822d3a022c52709262b5c49386d4803700ec01180430d161c3400c828d0dc20b8c00787310e56219438282ff006200f415c873500665dccab2809914b61bbc19d83612f06223425c80450106298c00d81bb009100ceab28a5b0dde0cec3458f8f0c8e0d840228047113200cc2498926808f3e3c1cd9897008e5a0a024c65714b201241e487750ff60b7406981f2809349a416e87f927a22f2c93d40478a4a14d422e80b5014a02dc09f81a5035207744bd896f079249b201dc03100460b8c17f80430d161b8439587050dde003c0f18019009200ec7c78439076e011456b81ad08fd01165798b6115ca2acc5ab8b130e76090cc53863f0c1100ee0f180230d16012417187310076199c04296df0c1623bc56b8b3a80775e0c23c853516be)) (q (ReplayFast.packedGroup 4 0xac0248013001a002c0118899015602cc03d801505c6000417f815d00a202d4069801b0dc20a34adb870d00060f0c061958b002e1ad436080a7008a0c8400388f70172014c5a9401780160034015801500a2008c44c80ab01960b8c000801305fe56dc15c98c9005200b405d8081029a14d40db400d801a0bfc009400d803a003400b80af0ab9005e00e800d001600c400b95b7007603540db80e731b20214008d2f1002100360098001001a045a00ec01700020452009c00100b6004c0d096f30052002ca8b80ad2b6e066401183030146109200bc0011735000e00b81a1002e000c0008414802f002c011861f0c2e000400a801705c20b7c5cd80750189005e00a80011736026c1494013800215a2001c0ed2951000600080030026074400e401380060004057855101ce59740058043015a5544017847d09a200dc0158023002e00842da80d700aa1bbc03e8073059e34e46c989032fe9004646e80f88007004418180150022000c1719885007e0054008800b05be00040b780690091004647480132b6e007c008811d004e541c45a87af031a000403882c5006a000c00880150e1a6214013808b055e004c00584e109c6008c4e28009009663bc0d789a919d5009e00a80110e1a62140098001000601c40138187236246dc0c3800b055e) (q (ReplayFast.packedGroup 3 0x6400880031526005c750980a802f004c005802300020b8c06c81a90422033a00ac00d00025e6c57780113015003600c80110026000c000800d013e060c085801501d611fc0248061076e54fa006c00505f6000400880130006001400581a5260e0124056800d00fd005600880130bca003e0088003000a0064c42800f0131004e0d680008023064c000400d8002002cad080a307e9000e000800301ce010c005806d000e02dc0568037010a0094477802301ae0042003c1a90001000e05780030002039c02080a88007000400580af0aba032431c980a8003004c17f80011736004c17f800300022d0a001c00b001a) (ReplayFast.packedGroup 2 0x63000a0bec0088003000e0064009800f0016008c000803f015600240d281a902ba0fd2003c00d0022001c000979b2daa004c04b4007800a0004bcd8011002a005c00d81a5000d006e00096b33015001e008800500320004ad08023000e602c81482bd054658641084017802a0034000979b2b42)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33993 : (runProg 6 (evenMask 217) (s33993,get4 s33993 0) p33993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4223 := (m.poolC true [22, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 38] [2] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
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
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h109 h128
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u79 Z1582 79) 95) 96)
  have u87 := (R u96 (R u95 (R u79 Z1587 79) 95) 96)
  have u127 := (R u96 (R u95 (R u79 Z1589 79) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s33993 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R (R Z6652 u64 64) u128 128),(R u1 Z4 1)⟩,⟨Z935,Z4513,(R Z7464 u46 46),Z935⟩,⟨Z2030,(R Z5203 u87 87),Z2030,Z2030⟩,⟨(R u53 Z2725 53),Z5738,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z168 68),Z3823,(R Z6826 u47 47),(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),Z4686,(R Z7640 u47 47),(R u57 Z1248 57)⟩,⟨Z2177,(R Z5322 u91 91),Z2177,Z2177⟩,⟨Z2904,Z5838,Z2904,Z2904⟩⟩,⟨⟨(R u1 Z395 1),(R Z4128 u86 86),(R Z7050 u47 47),(R u1 Z395 1)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z4849 u78 78),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2280,(R (R Z5424 u91 91) u93 93),Z2280,Z2280⟩,⟨(R u57 Z3014 57),Z6126,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z4302,(R (R (R Z7256 u30 30) u64 64) u128 128),(R (R Z621 u15 15) u45 45)⟩,⟨(R u68 Z1854 68),(R Z5079 u86 86),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2601,(R Z5549 u93 93),Z2601,Z2601⟩,⟨Z3375,(R Z6364 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3672,(R (R Z6688 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4565,(R Z7486 u47 47),(R u4 Z986 4)⟩,⟨Z2058,(R (R Z5228 u87 87) u93 93),Z2058,Z2058⟩,⟨(R u117 Z2747 117),Z5770,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3860,(R Z6875 u47 47),(R u65 Z213 65)⟩,⟨Z1319,(R (R (R Z4753 u78 78) u86 86) u91 91),(R (R Z7681 u64 64) u128 128),Z1319⟩,⟨Z2204,Z5358,Z2204,Z2204⟩,⟨(R u57 Z2928 57),(R Z5865 u127 127),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z452,(R Z4170 u86 86),(R (R Z7081 u64 64) u128 128),Z452⟩,⟨Z1706,(R (R (R Z4868 u45 45) u78 78) u109 109),Z1706,Z1706⟩,⟨(R Z2395 u109 109),(R (R Z5472 u91 91) u127 127),(R Z2395 u109 109),(R Z2395 u109 109)⟩,⟨Z3092,Z6182,Z3092,Z3092⟩⟩,⟨⟨(R u95 (R u79 Z741 79) 95),(R (R (R Z4340 u45 45) u91 91) u109 109),(R Z7317 u47 47),(R u95 (R u79 Z741 79) 95)⟩,⟨Z1937,(R (R Z5108 u86 86) u93 93),Z1937,Z1937⟩,⟨Z2648,(R Z5573 u93 93),Z2648,Z2648⟩,⟨Z3427,Z6442,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3721,Z6733,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1032 53),Z4612,Z7520,(R u53 Z1032 53)⟩,⟨Z2078,(R (R Z5276 u87 87) u127 127),Z2078,Z2078⟩,⟨(R u53 Z2763 53),(R (R Z5792 u45 45) u109 109),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),Z3884,Z6934,(R (R Z280 u78 78) u86 86)⟩,⟨Z1355,(R (R Z4779 u78 78) u87 87),(R (R (R Z7731 u47 47) u64 64) u128 128),Z1355⟩,⟨Z2233,Z5378,Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z6002,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z515 u15 15),(R (R (R Z4222 u45 45) u87 87) u109 109),(R (R Z7133 u30 30) u46 46),(R Z515 u15 15)⟩,⟨Z1764,(R Z4885 u78 78),Z1764,Z1764⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5489 u91 91),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6256 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z780 u15 15),(R Z4374 u93 93),(R (R Z7391 u64 64) u128 128),(R Z780 u15 15)⟩,⟨Z1966,(R Z5152 u86 86),Z1966,Z1966⟩,⟨Z2673,Z5675,Z2673,Z2673⟩,⟨Z3503,(R Z6494 u30 30),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3780,(R Z6775 u46 46),(R u4 Z150 4)⟩,⟨Z1182,(R (R Z4644 u45 45) u109 109),Z7576,Z1182⟩,⟨Z2140,(R Z5301 u87 87),Z2140,Z2140⟩,⟨(R u53 Z2821 53),(R (R (R Z5822 u45 45) u109 109) u127 127),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4016 u78 78),(R (R Z6991 u64 64) u128 128),(R u4 Z351 4)⟩,⟨(R u96 Z1432 96),(R (R Z4808 u78 78) u91 91),(R (R Z7807 u64 64) u128 128),(R u96 Z1432 96)⟩,⟨Z2259,Z5404,Z2259,Z2259⟩,⟨(R u121 Z2976 121),Z6054,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u4 Z564 4),Z4268,Z7176,(R u4 Z564 4)⟩,⟨Z1816,(R (R Z4903 u78 78) u127 127),Z1816,Z1816⟩,⟨(R Z2506 u128 128),(R Z5521 u93 93),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨(R (R Z3237 u31 31) u47 47),(R Z6312 u30 30),(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4410 u93 93),Z7423,(R u65 Z851 65)⟩,⟨Z2007,(R Z5179 u86 86),Z2007,Z2007⟩,⟨Z2703,(R Z5706 u127 127),Z2703,Z2703⟩,⟨Z3564,(R Z6562 u30 30),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3620,Z6666,(R u1 Z11 1)⟩,⟨(R (R Z964 u87 87) u91 91),Z4528,Z7468,(R (R Z964 u87 87) u91 91)⟩,⟨Z2036,(R (R Z5210 u87 87) u91 91),Z2036,Z2036⟩,⟨(R u53 Z2732 53),(R Z5749 u127 127),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3829,(R Z6840 u30 30),(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),Z4702,(R (R Z7649 u30 30) u47 47),(R u121 Z1271 121)⟩,⟨Z2182,(R Z5328 u93 93),Z2182,Z2182⟩,⟨(R Z2909 u128 128),(R Z5846 u127 127),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4141 u86 86),(R Z7058 u30 30),(R u65 Z415 65)⟩,⟨(R u96 Z1644 96),(R Z4853 u78 78),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u96 Z1644 96)⟩,⟨Z2285,(R (R (R Z5446 u45 45) u91 91) u109 109),Z2285,Z2285⟩,⟨(R u121 Z3039 121),Z6146,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z657,(R Z4311 u127 127),(R (R Z7277 u64 64) u128 128),Z657⟩,⟨(R u68 Z1862 68),(R Z5085 u86 86),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2608,(R Z5556 u93 93),Z2608,Z2608⟩,⟨Z3385,(R Z6390 u47 47),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R (R (R Z6700 u46 46) u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4574,(R Z7491 u30 30),(R u68 Z999 68)⟩,⟨Z2062,(R (R (R Z5250 u45 45) u87 87) u109 109),Z2062,Z2062⟩,⟨(R u117 Z2751 117),Z5777,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z225,Z3868,(R Z6881 u47 47),Z225⟩,⟨Z1328,(R (R Z4758 u78 78) u86 86),(R (R Z7687 u64 64) u128 128),Z1328⟩,⟨(R Z2215 u47 47),Z5363,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2932 121),Z5869,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z462,(R (R Z4188 u86 86) u127 127),Z7096,Z462⟩,⟨Z1729,(R Z4873 u78 78),Z1729,Z1729⟩,⟨(R (R Z2399 u78 78) u109 109),(R Z5476 u91 91),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨(R Z3099 u128 128),Z6210,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z745 79) 95),(R Z4352 u91 91),(R (R Z7331 u64 64) u128 128),(R u95 (R u79 Z745 79) 95)⟩,⟨(R Z1948 u46 46),(R (R (R Z5114 u86 86) u93 93) u127 127),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2658,(R (R Z5583 u93 93) u127 127),Z2658,Z2658⟩,⟨Z3443,(R Z6454 u30 30),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3729,Z6740,(R u4 (R u1 Z91 1) 4)⟩,⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R Z4627 u45 45) u109 109),Z7540,(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨Z2082,(R (R (R Z5286 u45 45) u87 87) u109 109),Z2082,Z2082⟩,⟨(R u117 Z2784 117),Z5797,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z304,Z3966,(R Z6942 u46 46),Z304⟩,⟨Z1394,(R Z4787 u78 78),(R (R (R Z7758 u30 30) u64 64) u128 128),Z1394⟩,⟨Z2238,(R (R Z5390 u45 45) u109 109),Z2238,Z2238⟩,⟨(R u57 Z2948 57),(R Z6018 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4230 u87 87),(R (R Z7151 u64 64) u128 128),(R u79 Z526 79)⟩,⟨Z1782,(R Z4889 u78 78),Z1782,Z1782⟩,⟨Z2485,(R Z5494 u91 91),Z2485,Z2485⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6278 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R (R (R Z4389 u45 45) u93 93) u109 109),(R (R Z7397 u64 64) u128 128),(R u96 (R u79 Z790 79) 96)⟩,⟨Z1972,(R (R (R Z5157 u45 45) u86 86) u109 109),Z1972,Z1972⟩,⟨Z2680,(R (R Z5683 u45 45) u109 109),Z2680,Z2680⟩,⟨Z3531,Z6514,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3786,Z6787,(R u4 Z155 4)⟩,⟨Z1189,(R (R (R Z4648 u45 45) u109 109) u127 127),(R (R Z7587 u64 64) u128 128),Z1189⟩,⟨(R Z2159 u46 46),(R (R Z5306 u87 87) u127 127),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u117 Z2844 117),(R (R Z5826 u45 45) u109 109),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4026 u78 78),(R (R Z7015 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u96 Z1438 96),(R (R Z4816 u78 78) u93 93),Z7821,(R u96 Z1438 96)⟩,⟨Z2267,Z5409,Z2267,Z2267⟩,⟨(R u121 Z2980 121),Z6082,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4273,(R Z7199 u47 47),(R u68 Z580 68)⟩,⟨(R u4 Z1825 4),(R (R Z5063 u86 86) u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5526 u93 93),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3331,Z6326,Z3331,Z3331⟩⟩,⟨⟨Z877,Z4474,(R Z7431 u47 47),Z877⟩,⟨Z2011,(R Z5185 u86 86),Z2011,Z2011⟩,⟨Z2707,Z5715,Z2707,Z2707⟩,⟨Z3570,(R (R (R Z6568 u30 30) u64 64) u128 128),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3637,(R (R Z6672 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4549 u127 127),(R (R Z7473 u64 64) u128 128),(R (R Z969 u87 87) u91 91)⟩,⟨Z2044,(R (R Z5217 u87 87) u91 91),Z2044,Z2044⟩,⟨(R u117 Z2738 117),(R Z5760 u127 127),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3835,Z6857,(R u1 Z176 1)⟩,⟨(R Z1309 u30 30),Z4714,Z7665,(R Z1309 u30 30)⟩,⟨Z2186,(R Z5333 u93 93),Z2186,Z2186⟩,⟨(R u57 Z2916 57),Z5855,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4152 u86 86),(R (R Z7067 u64 64) u128 128),(R u65 Z424 65)⟩,⟨Z1659,(R Z4857 u78 78),Z1659,Z1659⟩,⟨Z2291,(R (R Z5453 u91 91) u127 127),Z2291,Z2291⟩,⟨Z3072,(R Z6160 u47 47),Z3072,Z3072⟩⟩,⟨⟨(R u79 Z733 79),(R Z4324 u91 91),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u79 Z733 79)⟩,⟨(R u53 Z1874 53),(R (R Z5093 u86 86) u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2613,(R (R (R Z5562 u45 45) u93 93) u109 109),Z2613,Z2613⟩,⟨Z3412,Z6402,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R (R Z6710 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),(R (R Z4589 u45 45) u109 109),Z7501,(R u68 Z1008 68)⟩,⟨Z2067,(R Z5261 u87 87),Z2067,Z2067⟩,⟨(R u53 Z2755 53),Z5781,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z249,Z3876,(R Z6898 u47 47),Z249⟩,⟨Z1334,(R (R Z4765 u78 78) u86 86),(R Z7715 u47 47),Z1334⟩,⟨Z2221,Z5369,Z2221,Z2221⟩,⟨(R u121 Z2936 121),Z5962,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z482,(R (R Z4197 u87 87) u93 93),Z7107,Z482⟩,⟨Z1738,(R (R (R Z4877 u45 45) u78 78) u109 109),Z1738,Z1738⟩,⟨(R u79 Z2436 79),(R (R Z5480 u91 91) u127 127),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨(R Z3103 u128 128),(R Z6222 u47 47),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4358 u91 91),(R Z7350 u47 47),(R u79 Z749 79)⟩,⟨Z1954,(R (R (R Z5130 u45 45) u86 86) u109 109),Z1954,Z1954⟩,⟨Z2663,Z5654,Z2663,Z2663⟩,⟨Z3469,(R Z6480 u46 46),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3759,(R (R Z6747 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1098 u30 30),(R (R Z4633 u45 45) u109 109),(R Z7549 u47 47),(R Z1098 u30 30)⟩,⟨(R u57 Z2093 57),(R (R (R Z5290 u45 45) u87 87) u109 109),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u53 Z2807 53),Z5808,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z334,(R Z3988 u78 78),(R (R Z6958 u64 64) u128 128),Z334⟩,⟨Z1403,(R Z4792 u78 78),(R (R (R (R Z7765 u30 30) u46 46) u64 64) u128 128),Z1403⟩,⟨Z2242,(R (R Z5394 u45 45) u109 109),Z2242,Z2242⟩,⟨(R u57 Z2952 57),(R (R Z6028 u64 64) u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4242 u87 87),(R (R Z7162 u64 64) u128 128),(R u4 Z548 4)⟩,⟨Z1790,(R Z4894 u78 78),Z1790,Z1790⟩,⟨Z2493,(R (R Z5498 u91 91) u127 127),Z2493,Z2493⟩,⟨(R Z3205 u128 128),(R (R Z6292 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),(R Z4393 u93 93),(R Z7401 u30 30),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1976,(R (R (R Z5166 u45 45) u86 86) u109 109),Z1976,Z1976⟩,⟨Z2692,Z5687,Z2692,Z2692⟩,⟨Z3539,(R Z6524 u47 47),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3793,(R Z6796 u30 30),(R u68 Z160 68)⟩,⟨(R Z1207 u32 32),Z4663,(R (R Z7622 u64 64) u128 128),(R Z1207 u32 32)⟩,⟨Z2164,(R (R Z5311 u87 87) u127 127),Z2164,Z2164⟩,⟨Z2878,(R (R Z5830 u45 45) u109 109),Z2878,Z2878⟩⟩,⟨⟨(R u68 Z373 68),(R Z4039 u78 78),(R (R Z7026 u64 64) u128 128),(R u68 Z373 68)⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z4824 u78 78) u93 93),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2271,Z5413,Z2271,Z2271⟩,⟨(R u57 Z3000 57),Z6094,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4283 u45 45) u109 109),Z7220,(R u68 Z587 68)⟩,⟨(R u4 Z1833 4),(R (R Z5068 u86 86) u87 87),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5533 u93 93),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3341,(R Z6340 u47 47),Z3341,Z3341⟩⟩,⟨⟨Z888,(R (R Z4483 u45 45) u109 109),(R Z7441 u47 47),Z888⟩,⟨Z2020,(R (R Z5192 u86 86) u127 127),Z2020,Z2020⟩,⟨Z2714,Z5722,Z2714,Z2714⟩,⟨Z3579,(R (R Z6626 u64 64) u128 128),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R Z6679 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z4559 u45 45) u109 109),(R (R Z7478 u64 64) u128 128),(R u4 Z978 4)⟩,⟨Z2052,(R (R (R Z5221 u87 87) u91 91) u127 127),Z2052,Z2052⟩,⟨(R u117 Z2742 117),(R (R Z5764 u45 45) u109 109),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3841,(R Z6866 u47 47),(R u65 Z206 65)⟩,⟨(R Z1313 u30 30),Z4724,(R (R Z7672 u64 64) u128 128),(R Z1313 u30 30)⟩,⟨Z2191,Z5352,Z2191,Z2191⟩,⟨(R u57 Z2921 57),Z5860,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4160 u45 45) u86 86) u109 109),(R Z7072 u30 30),(R u65 Z431 65)⟩,⟨(R u65 Z1692 65),(R Z4861 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2385,(R (R Z5463 u91 91) u127 127),Z2385,Z2385⟩,⟨Z3076,(R (R Z6168 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u95 (R u79 Z737 79) 95),(R Z4334 u91 91),(R Z7297 u30 30),(R u95 (R u79 Z737 79) 95)⟩,⟨(R Z1919 u109 109),(R (R (R Z5101 u86 86) u91 91) u127 127),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2639,(R Z5566 u93 93),Z2639,Z2639⟩,⟨Z3420,Z6426,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3708,Z6725,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1015 68),Z4600,Z7510,(R u68 Z1015 68)⟩,⟨Z2072,(R Z5270 u87 87),Z2072,Z2072⟩,⟨(R u53 Z2759 53),(R Z5787 u127 127),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z258,Z3880,(R (R Z6916 u64 64) u128 128),Z258⟩,⟨Z1338,(R (R Z4774 u78 78) u87 87),(R (R Z7726 u64 64) u128 128),Z1338⟩,⟨Z2225,(R (R Z5374 u45 45) u109 109),Z2225,Z2225⟩,⟨(R u121 Z2940 121),Z5978,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4214 u87 87),(R Z7124 u46 46),(R Z491 u78 78)⟩,⟨Z1760,(R (R (R Z4881 u45 45) u78 78) u109 109),Z1760,Z1760⟩,⟨Z2472,(R (R (R Z5485 u45 45) u91 91) u109 109),Z2472,Z2472⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6232 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z758,(R (R Z4366 u91 91) u127 127),(R (R (R Z7361 u30 30) u64 64) u128 128),Z758⟩,⟨Z1962,(R (R (R Z5140 u45 45) u86 86) u109 109),Z1962,Z1962⟩,⟨Z2668,Z5663,Z2668,Z2668⟩,⟨Z3475,(R (R Z6489 u64 64) u128 128),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3763,Z6767,(R u4 Z145 4)⟩,⟨Z1135,(R (R Z4637 u45 45) u109 109),(R (R Z7560 u64 64) u128 128),Z1135⟩,⟨(R u121 Z2123 121),(R Z5294 u87 87),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2817 53),(R (R Z5818 u45 45) u109 109),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4001 u78 78),Z6977,(R u4 Z341 4)⟩,⟨Z1418,(R (R (R Z4799 u78 78) u91 91) u93 93),Z7801,Z1418⟩,⟨Z2248,Z5399,Z2248,Z2248⟩,⟨(R u57 Z2956 57),Z6042,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4257 u93 93),(R Z7170 u47 47),(R u4 Z557 4)⟩,⟨Z1808,(R Z4898 u78 78),Z1808,Z1808⟩,⟨Z2502,(R (R Z5505 u91 91) u127 127),Z2502,Z2502⟩,⟨(R (R Z3232 u47 47) u64 64),Z6302,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4402 u93 93),Z7412,(R u65 Z840 65)⟩,⟨(R Z1998 u47 47),(R (R (R Z5170 u45 45) u86 86) u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2698,Z5698,Z2698,Z2698⟩,⟨Z3547,(R Z6548 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3801,(R Z6814 u46 46),(R u68 Z164 68)⟩,⟨(R (R Z1231 u86 86) u87 87),Z4679,(R (R (R Z7631 u47 47) u64 64) u128 128),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2173,(R Z5317 u91 91),Z2173,Z2173⟩,⟨Z2891,(R (R (R Z5834 u45 45) u109 109) u127 127),Z2891,Z2891⟩⟩,⟨⟨Z384,(R (R Z4048 u78 78) u127 127),(R (R (R Z7035 u47 47) u64 64) u128 128),Z384⟩,⟨(R (R (R Z1551 u78 78) u86 86) u93 93),(R Z4842 u78 78),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R (R Z1551 u78 78) u86 86) u93 93)⟩,⟨Z2275,(R Z5417 u127 127),Z2275,Z2275⟩,⟨(R u57 Z3010 57),Z6106,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z595,Z4291,(R (R Z7237 u64 64) u128 128),Z595⟩,⟨(R u4 Z1838 4),(R (R (R Z5072 u86 86) u87 87) u127 127),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,(R (R Z5541 u93 93) u127 127),Z2582,Z2582⟩,⟨Z3355,Z6350,Z3355,Z3355⟩⟩,⟨⟨Z914,Z4494,(R (R (R Z7452 u30 30) u64 64) u128 128),Z914⟩,⟨Z2026,(R Z5199 u87 87),Z2026,Z2026⟩,⟨Z2718,(R (R Z5729 u45 45) u109 109),Z2718,Z2718⟩,⟨Z3585,(R Z6638 u46 46),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3594,Z6654,(R u1 Z7 1)⟩,⟨Z938,Z4520,(R Z7465 u47 47),Z938⟩,⟨Z2032,(R Z5204 u87 87),Z2032,Z2032⟩,⟨(R u53 Z2726 53),Z5740,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3826,(R (R Z6828 u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u57 Z1250 57),(R Z4691 u127 127),Z7641,(R u57 Z1250 57)⟩,⟨Z2178,(R Z5323 u91 91),Z2178,Z2178⟩,⟨(R Z2906 u128 128),Z5839,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4130 u86 86) u91 91),(R (R Z7052 u64 64) u128 128),(R u1 Z396 1)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z4850 u78 78),(R (R Z7848 u64 64) u128 128),(R u96 (R u95 Z1638 95) 96)⟩,⟨Z2281,(R (R Z5429 u91 91) u93 93),Z2281,Z2281⟩,⟨(R u57 Z3015 57),(R Z6130 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),Z4303,(R Z7269 u47 47),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,⟨(R u68 Z1857 68),(R (R (R Z5080 u45 45) u86 86) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2602,(R (R Z5550 u93 93) u127 127),Z2602,Z2602⟩,⟨Z3376,Z6374,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3674,(R Z6694 u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4566,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z2059,(R (R Z5233 u87 87) u93 93),Z2059,Z2059⟩,⟨(R u117 Z2748 117),Z5774,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R (R Z6877 u64 64) u128 128),(R u65 Z214 65)⟩,⟨Z1320,(R (R (R Z4754 u78 78) u86 86) u93 93),(R (R Z7682 u46 46) u47 47),Z1320⟩,⟨(R Z2210 u47 47),Z5359,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z2929 57),Z5866,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z453,(R Z4178 u86 86),Z7082,Z453⟩,⟨Z1712,(R Z4869 u78 78),Z1712,Z1712⟩,⟨(R (R Z2396 u78 78) u109 109),(R (R (R Z5473 u45 45) u91 91) u109 109),(R (R Z2396 u78 78) u109 109),(R (R Z2396 u78 78) u109 109)⟩,⟨Z3093,Z6190,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z742 79),(R Z4344 u91 91),(R (R Z7319 u64 64) u128 128),(R u79 Z742 79)⟩,⟨Z1940,(R (R Z5111 u86 86) u93 93),Z1940,Z1940⟩,⟨Z2649,(R Z5575 u93 93),Z2649,Z2649⟩,⟨Z3428,(R (R Z6446 u64 64) u128 128),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3725,Z6734,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1038 53),(R (R Z4621 u45 45) u109 109),(R (R Z7527 u30 30) u46 46),(R u53 Z1038 53)⟩,⟨Z2079,(R (R (R Z5277 u45 45) u87 87) u109 109),Z2079,Z2079⟩,⟨(R u117 Z2780 117),(R (R Z5793 u45 45) u109 109),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z281,Z3886,Z6935,Z281⟩,⟨(R Z1363 u31 31),(R (R (R Z4783 u78 78) u87 87) u127 127),(R (R (R Z7747 u30 30) u64 64) u128 128),(R Z1363 u31 31)⟩,⟨Z2235,(R Z5381 u127 127),Z2235,Z2235⟩,⟨(R u121 Z2945 121),Z6006,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z517,(R (R (R Z4223 u45 45) u87 87) u109 109),(R (R Z7134 u30 30) u47 47),Z517⟩,⟨Z1765,(R Z4886 u78 78),Z1765,Z1765⟩,⟨Z2481,(R Z5490 u91 91),Z2481,Z2481⟩,⟨(R (R Z3180 u30 30) u64 64),Z6266,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4375 u93 93),(R (R Z7392 u46 46) u47 47),(R (R Z781 u15 15) u32 32)⟩,⟨Z1968,(R Z5153 u86 86),Z1968,Z1968⟩,⟨Z2675,Z5676,Z2675,Z2675⟩,⟨Z3505,Z6502,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3782,(R (R Z6778 u64 64) u128 128),(R u4 Z151 4)⟩,⟨Z1183,(R (R (R Z4645 u45 45) u109 109) u127 127),(R (R Z7577 u64 64) u128 128),Z1183⟩,⟨Z2151,(R (R Z5302 u87 87) u127 127),Z2151,Z2151⟩,⟨(R u53 Z2822 53),(R (R Z5823 u45 45) u109 109),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4017 u45 45) u78 78) u109 109),(R (R (R Z7000 u30 30) u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1433 96),(R (R Z4811 u78 78) u91 91),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u96 Z1433 96)⟩,⟨Z2261,Z5405,Z2261,Z2261⟩,⟨(R u121 Z2977 121),Z6058,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z566 4),Z4269,(R (R Z7187 u64 64) u128 128),(R u4 Z566 4)⟩,⟨Z1817,(R (R Z5057 u86 86) u87 87),Z1817,Z1817⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5522 u93 93),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3317,Z6318,Z3317,Z3317⟩⟩,⟨⟨Z859,(R Z4414 u93 93),Z7428,Z859⟩,⟨Z2008,(R (R Z5182 u86 86) u127 127),Z2008,Z2008⟩,⟨Z2704,(R Z5707 u127 127),Z2704,Z2704⟩,⟨Z3566,(R (R (R Z6565 u30 30) u64 64) u128 128),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,(R (R Z6669 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R Z966 u87 87),Z4529,(R Z7470 u46 46),(R Z966 u87 87)⟩,⟨Z2038,(R (R Z5212 u87 87) u91 91),Z2038,Z2038⟩,⟨(R u53 Z2735 53),(R Z5751 u127 127),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3830,(R (R Z6844 u30 30) u46 46),(R u68 Z173 68)⟩,⟨(R (R Z1282 u91 91) u93 93),Z4704,(R (R (R Z7651 u30 30) u64 64) u128 128),(R (R Z1282 u91 91) u93 93)⟩,⟨Z2183,(R Z5329 u93 93),Z2183,Z2183⟩,⟨(R Z2910 u128 128),(R Z5849 u127 127),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4142 u86 86),Z7062,(R u65 Z418 65)⟩,⟨(R u96 Z1646 96),(R Z4854 u78 78),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u96 Z1646 96)⟩,⟨Z2287,(R Z5447 u91 91),Z2287,Z2287⟩,⟨(R (R Z3050 u91 91) u127 127),Z6150,(R (R Z3050 u91 91) u127 127),(R (R Z3050 u91 91) u127 127)⟩⟩,⟨⟨Z663,(R (R Z4314 u91 91) u93 93),(R (R Z7282 u64 64) u128 128),Z663⟩,⟨(R u68 Z1863 68),(R (R Z5087 u86 86) u127 127),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2609,(R (R (R Z5559 u45 45) u93 93) u109 109),Z2609,Z2609⟩,⟨Z3386,Z6394,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R Z6702 u47 47),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),Z4578,Z7494,(R u68 Z1002 68)⟩,⟨Z2064,(R Z5251 u87 87),Z2064,Z2064⟩,⟨(R u117 Z2752 117),(R Z5778 u127 127),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z228,Z3873,(R (R (R Z6882 u47 47) u64 64) u128 128),Z228⟩,⟨Z1329,(R (R (R (R Z4760 u45 45) u78 78) u86 86) u109 109),(R (R Z7693 u30 30) u46 46),Z1329⟩,⟨Z2216,(R (R Z5365 u45 45) u109 109),Z2216,Z2216⟩,⟨(R u121 Z2933 121),(R Z5871 u127 127),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z464,(R Z4190 u87 87),(R Z7103 u46 46),Z464⟩,⟨Z1734,(R Z4874 u78 78),Z1734,Z1734⟩,⟨(R Z2400 u78 78),(R Z5477 u91 91),(R Z2400 u78 78),(R Z2400 u78 78)⟩,⟨(R Z3100 u128 128),Z6214,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4353 u91 91),Z7337,(R u79 Z746 79)⟩,⟨(R Z1949 u46 46),(R Z5127 u86 86),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2659,(R Z5584 u93 93),Z2659,Z2659⟩,⟨Z3451,Z6466,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,Z6742,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1079,(R (R Z4628 u45 45) u109 109),Z7541,Z1079⟩,⟨Z2083,(R (R (R Z5287 u45 45) u87 87) u109 109),Z2083,Z2083⟩,⟨(R u117 Z2785 117),Z5802,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z3977 u78 78) u86 86),(R Z6943 u47 47),(R u79 Z316 79)⟩,⟨Z1396,(R Z4788 u78 78),(R (R Z7759 u30 30) u46 46),Z1396⟩,⟨Z2239,(R (R Z5391 u45 45) u109 109),Z2239,Z2239⟩,⟨(R u57 Z2949 57),(R Z6020 u47 47),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4237 u87 87),(R Z7154 u46 46),(R u79 Z532 79)⟩,⟨Z1787,(R Z4890 u78 78),Z1787,Z1787⟩,⟨Z2487,(R Z5495 u91 91),Z2487,Z2487⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z6284 u47 47),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u79 Z791 79),(R (R (R Z4390 u45 45) u93 93) u109 109),Z7398,(R u79 Z791 79)⟩,⟨Z1973,(R Z5160 u86 86),Z1973,Z1973⟩,⟨Z2681,(R (R Z5684 u45 45) u109 109),Z2681,Z2681⟩,⟨Z3533,(R Z6518 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,(R Z6790 u47 47),(R u4 Z157 4)⟩,⟨Z1195,Z4649,(R (R (R Z7596 u30 30) u64 64) u128 128),Z1195⟩,⟨(R Z2161 u46 46),(R Z5308 u87 87),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z2857 u87 87) u127 127),(R (R (R Z5827 u45 45) u109 109) u127 127),(R (R Z2857 u87 87) u127 127),(R (R Z2857 u87 87) u127 127)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4028 u78 78),(R Z7018 u46 46),(R u68 Z367 68)⟩,⟨(R u96 Z1439 96),(R (R (R (R Z4818 u45 45) u78 78) u93 93) u109 109),(R (R Z7822 u64 64) u128 128),(R u96 Z1439 96)⟩,⟨Z2268,Z5410,Z2268,Z2268⟩,⟨(R u121 Z2981 121),(R Z6086 u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4274,(R (R Z7201 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u4 Z1827 4),(R (R Z5064 u86 86) u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5528 u93 93),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3333,Z6330,Z3333,Z3333⟩⟩,⟨⟨Z882,Z4477,(R (R Z7433 u64 64) u128 128),Z882⟩,⟨Z2012,(R (R Z5186 u86 86) u127 127),Z2012,Z2012⟩,⟨Z2709,(R Z5716 u127 127),Z2709,Z2709⟩,⟨Z3574,Z6602,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R Z6674 u46 46),(R u1 Z16 1)⟩,⟨Z970,(R Z4551 u127 127),Z7474,Z970⟩,⟨Z2045,(R (R Z5218 u87 87) u91 91),Z2045,Z2045⟩,⟨(R u117 Z2739 117),(R (R Z5761 u45 45) u109 109),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3837,(R Z6860 u47 47),(R u1 Z180 1)⟩,⟨(R Z1310 u30 30),(R Z4717 u127 127),(R (R Z7666 u64 64) u128 128),(R Z1310 u30 30)⟩,⟨Z2187,(R Z5334 u93 93),Z2187,Z2187⟩,⟨(R u57 Z2917 57),(R Z5856 u127 127),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4155 u86 86),Z7068,(R u65 Z427 65)⟩,⟨(R u1 Z1663 1),(R (R Z4858 u78 78) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2292,(R Z5455 u91 91),Z2292,Z2292⟩,⟨(R Z3073 u64 64),Z6162,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u95 (R u79 Z734 79) 95),(R Z4326 u91 91),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u95 (R u79 Z734 79) 95)⟩,⟨(R u117 Z1900 117),(R (R (R (R Z5094 u45 45) u86 86) u91 91) u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2623,(R (R (R Z5563 u45 45) u93 93) u109 109),Z2623,Z2623⟩,⟨Z3413,Z6406,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,Z6716,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4595,Z7506,(R u68 Z1010 68)⟩,⟨Z2068,(R Z5266 u87 87),Z2068,Z2068⟩,⟨(R u53 Z2756 53),(R Z5782 u127 127),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z250,Z3877,(R (R Z6900 u64 64) u128 128),Z250⟩,⟨Z1335,(R (R (R Z4767 u78 78) u86 86) u127 127),(R (R Z7717 u64 64) u128 128),Z1335⟩,⟨Z2222,Z5370,Z2222,Z2222⟩,⟨(R u121 Z2937 121),Z5966,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4198 u87 87) u93 93),Z7112,(R Z487 u78 78)⟩,⟨Z1743,(R (R (R Z4878 u45 45) u78 78) u109 109),Z1743,Z1743⟩,⟨(R u79 Z2445 79),(R (R (R Z5481 u45 45) u91 91) u109 109),(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨(R Z3104 u128 128),(R Z6224 u47 47),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z750 79) 95),(R Z4362 u91 91),(R (R Z7352 u64 64) u128 128),(R u95 (R u79 Z750 79) 95)⟩,⟨Z1955,(R Z5133 u86 86),Z1955,Z1955⟩,⟨Z2665,(R (R Z5655 u45 45) u109 109),Z2665,Z2665⟩,⟨Z3470,(R Z6482 u47 47),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3760,Z6749,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z1100 u30 30),(R (R Z4634 u45 45) u109 109),(R (R Z7551 u64 64) u128 128),(R Z1100 u30 30)⟩,⟨(R u121 Z2112 121),(R (R (R (R Z5291 u45 45) u87 87) u109 109) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u53 Z2808 53),(R Z5813 u127 127),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3992 u78 78) u91 91),Z6964,(R u4 Z335 4)⟩,⟨Z1404,(R Z4794 u78 78),(R (R (R (R Z7767 u30 30) u47 47) u64 64) u128 128),Z1404⟩,⟨Z2243,(R (R Z5395 u45 45) u109 109),Z2243,Z2243⟩,⟨(R u57 Z2953 57),Z6030,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4248 u87 87),(R (R Z7166 u64 64) u128 128),(R u4 Z551 4)⟩,⟨Z1796,(R Z4895 u78 78),Z1796,Z1796⟩,⟨Z2495,(R Z5500 u91 91),Z2495,Z2495⟩,⟨(R Z3206 u128 128),Z6294,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4396 u93 93),Z7403,(R u96 Z803 96)⟩,⟨Z1977,(R (R (R Z5167 u45 45) u86 86) u109 109),Z1977,Z1977⟩,⟨Z2693,(R Z5692 u127 127),Z2693,Z2693⟩,⟨Z3540,Z6526,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3795,Z6798,(R u68 Z161 68)⟩,⟨(R Z1208 u32 32),(R Z4672 u127 127),(R (R Z7626 u64 64) u128 128),(R Z1208 u32 32)⟩,⟨Z2166,(R (R Z5312 u87 87) u127 127),Z2166,Z2166⟩,⟨(R Z2880 u64 64),(R (R (R Z5831 u45 45) u109 109) u127 127),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4040 u78 78),(R (R Z7030 u64 64) u128 128),(R u68 Z377 68)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R (R Z4825 u78 78) u93 93) u127 127),(R (R Z7832 u64 64) u128 128),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2272,(R Z5414 u127 127),Z2272,Z2272⟩,⟨(R u57 Z3001 57),(R (R Z6098 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4284 u45 45) u109 109),Z7230,(R u68 Z589 68)⟩,⟨(R u4 Z1834 4),(R (R Z5069 u86 86) u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,(R (R (R Z5534 u45 45) u93 93) u109 109),Z2560,Z2560⟩,⟨Z3351,Z6342,Z3351,Z3351⟩⟩,⟨⟨Z899,(R (R Z4484 u45 45) u109 109),(R (R Z7443 u64 64) u128 128),Z899⟩,⟨Z2021,(R Z5196 u87 87),Z2021,Z2021⟩,⟨Z2715,(R (R Z5726 u45 45) u109 109),Z2715,Z2715⟩,⟨Z3581,(R (R Z6628 u64 64) u128 128),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,Z6682,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R Z4560 u45 45) u109 109),(R (R Z7482 u64 64) u128 128),(R u4 Z980 4)⟩,⟨Z2053,(R (R Z5224 u87 87) u93 93),Z2053,Z2053⟩,⟨(R u117 Z2743 117),(R (R Z5765 u45 45) u109 109),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R (R Z6868 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1315,(R Z4732 u127 127),(R Z7674 u46 46),Z1315⟩,⟨Z2193,(R (R Z5355 u45 45) u109 109),Z2193,Z2193⟩,⟨(R u57 Z2922 57),(R Z5861 u127 127),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z436,(R Z4161 u86 86),Z7076,Z436⟩,⟨(R u65 Z1694 65),(R Z4864 u78 78),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2386,(R Z5464 u91 91),Z2386,Z2386⟩,⟨Z3086,Z6174,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z738 79),(R Z4335 u91 91),Z7301,(R u79 Z738 79)⟩,⟨Z1924,(R (R Z5105 u86 86) u93 93),Z1924,Z1924⟩,⟨Z2644,(R Z5568 u93 93),Z2644,Z2644⟩,⟨Z3422,(R Z6434 u46 46),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3710,(R Z6727 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1016 68),Z4604,(R (R Z7511 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z2073,(R Z5271 u87 87),Z2073,Z2073⟩,⟨(R u53 Z2760 53),(R Z5788 u127 127),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z3881,Z6921,(R (R Z275 u78 78) u86 86)⟩,⟨Z1339,(R (R (R (R Z4776 u45 45) u78 78) u87 87) u109 109),(R (R Z7727 u46 46) u47 47),Z1339⟩,⟨Z2226,Z5375,Z2226,Z2226⟩,⟨(R u121 Z2941 121),Z5986,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4218 u87 87),(R Z7125 u47 47),(R Z492 u78 78)⟩,⟨Z1761,(R (R (R (R Z4882 u45 45) u78 78) u109 109) u127 127),Z1761,Z1761⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z5486 u45 45) u91 91) u109 109),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6234,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z771,(R (R Z4367 u91 91) u127 127),(R (R Z7382 u64 64) u128 128),Z771⟩,⟨Z1963,(R (R (R Z5149 u45 45) u86 86) u109 109),Z1963,Z1963⟩,⟨Z2670,(R (R Z5664 u45 45) u109 109),Z2670,Z2670⟩,⟨Z3489,(R (R Z6490 u64 64) u128 128),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3775,Z6768,(R u4 Z146 4)⟩,⟨(R Z1151 u31 31),(R (R Z4638 u45 45) u109 109),(R (R (R Z7563 u46 46) u64 64) u128 128),(R Z1151 u31 31)⟩,⟨(R u121 Z2125 121),(R Z5296 u87 87),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2818 53),(R (R Z5819 u45 45) u109 109),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4008 u78 78),(R Z6978 u46 46),(R u4 Z345 4)⟩,⟨(R Z1419 u32 32),(R (R Z4802 u78 78) u91 91),(R (R Z7802 u64 64) u128 128),(R Z1419 u32 32)⟩,⟨Z2252,Z5401,Z2252,Z2252⟩,⟨(R u121 Z2973 121),Z6044,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4258 u93 93),(R (R (R Z7171 u47 47) u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1813,(R (R Z4900 u78 78) u127 127),Z1813,Z1813⟩,⟨(R Z2503 u128 128),(R Z5506 u91 91),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨(R (R Z3233 u31 31) u64 64),Z6306,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4405 u93 93),Z7418,(R u65 Z843 65)⟩,⟨(R Z2001 u47 47),(R (R (R (R Z5171 u45 45) u86 86) u109 109) u127 127),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2699,Z5699,Z2699,Z2699⟩,⟨Z3548,(R Z6552 u30 30),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3803,(R Z6815 u47 47),(R u68 Z165 68)⟩,⟨Z1235,Z4681,(R (R Z7632 u64 64) u128 128),Z1235⟩,⟨Z2174,(R (R (R Z5319 u45 45) u91 91) u109 109),Z2174,Z2174⟩,⟨Z2892,(R (R Z5835 u45 45) u109 109),Z2892,Z2892⟩⟩,⟨⟨Z387,(R (R Z4122 u86 86) u87 87),(R (R Z7036 u64 64) u128 128),Z387⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z4843 u78 78),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u96 (R u95 Z1633 95) 96)⟩,⟨Z2276,(R (R Z5421 u91 91) u93 93),Z2276,Z2276⟩,⟨(R u57 Z3011 57),Z6110,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z599,Z4294,Z7243,Z599⟩,⟨(R u68 Z1848 68),(R Z5076 u86 86),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2583,(R Z5542 u93 93),Z2583,Z2583⟩,⟨Z3357,Z6354,Z3357,Z3357⟩⟩,⟨⟨(R Z915 u86 86),Z4498,Z7461,(R Z915 u86 86)⟩,⟨Z2027,(R (R (R Z5200 u45 45) u87 87) u109 109),Z2027,Z2027⟩,⟨(R u53 Z2721 53),(R (R Z5730 u45 45) u109 109),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3586,(R Z6642 u47 47),Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3596,(R Z6658 u46 46),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4521 u45 45) u109 109),Z7466,Z940⟩,⟨Z2033,(R Z5205 u87 87),Z2033,Z2033⟩,⟨(R u53 Z2728 53),Z5744,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3827,(R Z6836 u47 47),(R u68 Z170 68)⟩,⟨(R u57 Z1253 57),Z4697,(R (R Z7642 u64 64) u128 128),(R u57 Z1253 57)⟩,⟨Z2180,(R Z5325 u91 91),Z2180,Z2180⟩,⟨(R Z2907 u128 128),(R Z5842 u127 127),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4133 u86 86) u93 93),Z7053,(R u1 Z398 1)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R (R Z4851 u45 45) u78 78) u109 109),(R (R Z7849 u46 46) u47 47),(R u96 (R u95 Z1640 95) 96)⟩,⟨Z2282,(R (R (R Z5430 u91 91) u93 93) u127 127),Z2282,Z2282⟩,⟨(R u121 Z3027 121),Z6140,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z653,Z4306,(R (R Z7271 u64 64) u128 128),Z653⟩,⟨(R u68 Z1859 68),(R Z5081 u86 86),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2606,(R (R (R Z5551 u45 45) u93 93) u109 109),Z2606,Z2606⟩,⟨Z3382,Z6378,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3675,(R (R (R Z6697 u46 46) u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4567,(R (R Z7488 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z2060,(R (R (R Z5234 u87 87) u93 93) u127 127),Z2060,Z2060⟩,⟨(R u117 Z2749 117),Z5775,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3864,(R (R Z6878 u46 46) u47 47),(R u65 Z218 65)⟩,⟨Z1325,(R (R Z4756 u78 78) u86 86),(R (R (R Z7684 u46 46) u64 64) u128 128),Z1325⟩,⟨(R Z2212 u47 47),Z5360,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2930 121),(R Z5867 u127 127),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z459,(R Z4184 u86 86),(R Z7085 u30 30),Z459⟩,⟨Z1724,(R Z4871 u78 78),Z1724,Z1724⟩,⟨(R (R Z2397 u78 78) u109 109),(R Z5474 u91 91),(R (R Z2397 u78 78) u109 109),(R (R Z2397 u78 78) u109 109)⟩,⟨Z3094,(R Z6196 u30 30),Z3094,Z3094⟩⟩,⟨⟨(R u95 (R u79 Z743 79) 95),(R Z4346 u91 91),Z7321,(R u95 (R u79 Z743 79) 95)⟩,⟨(R Z1945 u46 46),(R (R Z5112 u86 86) u93 93),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2656,(R (R Z5576 u93 93) u127 127),Z2656,Z2656⟩,⟨Z3430,(R (R Z6448 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3726,Z6736,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1041 53),(R (R Z4624 u45 45) u109 109),(R (R Z7528 u30 30) u47 47),(R u53 Z1041 53)⟩,⟨Z2080,(R (R Z5284 u87 87) u127 127),Z2080,Z2080⟩,⟨(R u117 Z2781 117),(R (R Z5794 u45 45) u109 109),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z302 u15 15),(R Z3914 u91 91),Z6940,(R Z302 u15 15)⟩,⟨(R Z1364 u31 31),(R (R Z4784 u78 78) u91 91),(R (R (R Z7753 u30 30) u64 64) u128 128),(R Z1364 u31 31)⟩,⟨Z2236,(R (R Z5382 u45 45) u109 109),Z2236,Z2236⟩,⟨Z2946,Z6010,Z2946,Z2946⟩⟩,⟨⟨(R Z518 u15 15),(R (R (R Z4224 u45 45) u87 87) u109 109),(R (R (R Z7136 u30 30) u64 64) u128 128),(R Z518 u15 15)⟩,⟨Z1773,(R Z4887 u78 78),Z1773,Z1773⟩,⟨Z2482,(R Z5492 u91 91),Z2482,Z2482⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z6270,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4381 u93 93),(R (R (R Z7394 u46 46) u64 64) u128 128),(R (R Z783 u15 15) u32 32)⟩,⟨Z1970,(R Z5155 u86 86),Z1970,Z1970⟩,⟨Z2677,(R (R Z5680 u45 45) u109 109),Z2677,Z2677⟩,⟨Z3527,Z6506,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3783,Z6781,(R u4 Z152 4)⟩,⟨Z1185,(R (R (R Z4646 u45 45) u109 109) u127 127),(R Z7585 u47 47),Z1185⟩,⟨(R Z2157 u46 46),(R Z5303 u87 87),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u117 Z2833 117),(R (R Z5824 u45 45) u109 109),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4020 u45 45) u78 78) u109 109),Z7009,(R u4 Z353 4)⟩,⟨Z1435,(R (R (R Z4812 u78 78) u91 91) u127 127),(R (R (R Z7816 u47 47) u64 64) u128 128),Z1435⟩,⟨Z2264,(R Z5407 u127 127),Z2264,Z2264⟩,⟨(R u121 Z2978 121),Z6074,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4270,Z7191,(R u68 Z574 68)⟩,⟨Z1818,(R (R (R Z5058 u86 86) u87 87) u91 91),Z1818,Z1818⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R (R Z5524 u45 45) u93 93) u109 109),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3323,Z6320,Z3323,Z3323⟩⟩,⟨⟨Z864,(R Z4416 u93 93),Z7429,Z864⟩,⟨Z2009,(R Z5183 u86 86),Z2009,Z2009⟩,⟨Z2705,Z5708,Z2705,Z2705⟩,⟨Z3568,(R (R (R Z6566 u30 30) u64 64) u128 128),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3633,(R (R Z6670 u64 64) u128 128),(R u1 Z13 1)⟩,⟨(R Z967 u91 91),Z4530,(R Z7471 u47 47),(R Z967 u91 91)⟩,⟨Z2039,(R (R (R (R Z5214 u45 45) u87 87) u91 91) u109 109),Z2039,Z2039⟩,⟨(R u53 Z2736 53),(R (R Z5753 u45 45) u109 109),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3832,(R (R Z6845 u30 30) u47 47),(R u68 Z174 68)⟩,⟨Z1288,(R Z4706 u127 127),Z7660,Z1288⟩,⟨Z2184,(R Z5330 u93 93),Z2184,Z2184⟩,⟨(R Z2911 u128 128),(R Z5852 u127 127),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4144 u86 86),(R Z7064 u46 46),(R u65 Z421 65)⟩,⟨(R u96 Z1649 96),(R Z4855 u78 78),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2289,(R Z5449 u91 91),Z2289,Z2289⟩,⟨Z3052,(R Z6154 u46 46),Z3052,Z3052⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4321 u91 91),(R (R Z7286 u64 64) u128 128),(R (R Z678 u30 30) u46 46)⟩,⟨(R u68 Z1864 68),(R (R Z5090 u86 86) u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2610,(R (R (R Z5560 u45 45) u93 93) u109 109),Z2610,Z2610⟩,⟨Z3388,(R (R Z6398 u64 64) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R (R (R Z6706 u47 47) u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),Z4579,(R Z7498 u47 47),(R u68 Z1004 68)⟩,⟨Z2065,(R Z5252 u87 87),Z2065,Z2065⟩,⟨Z2753,Z5779,Z2753,Z2753⟩⟩,⟨⟨Z243,Z3874,(R (R Z6883 u64 64) u128 128),Z243⟩,⟨Z1330,(R (R Z4761 u78 78) u86 86),(R (R (R Z7696 u30 30) u64 64) u128 128),Z1330⟩,⟨Z2219,Z5366,Z2219,Z2219⟩,⟨(R u121 Z2934 121),Z5954,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z466,(R (R Z4194 u87 87) u91 91),(R Z7104 u47 47),Z466⟩,⟨Z1735,(R (R Z4875 u78 78) u127 127),Z1735,Z1735⟩,⟨Z2432,(R Z5478 u91 91),Z2432,Z2432⟩,⟨(R Z3101 u128 128),(R Z6218 u46 46),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u95 (R u79 Z747 79) 95),(R Z4354 u91 91),(R Z7340 u47 47),(R u95 (R u79 Z747 79) 95)⟩,⟨(R Z1950 u46 46),(R Z5128 u86 86),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2660,(R (R Z5585 u93 93) u127 127),Z2660,Z2660⟩,⟨Z3454,Z6470,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3756,(R Z6744 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1088,(R (R Z4629 u45 45) u109 109),(R Z7542 u46 46),Z1088⟩,⟨(R u57 Z2086 57),(R (R (R Z5288 u45 45) u87 87) u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2787 117),Z5803,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u79 Z322 79),(R Z3985 u78 78),(R (R Z6945 u64 64) u128 128),(R u79 Z322 79)⟩,⟨Z1397,(R Z4789 u78 78),(R (R (R Z7762 u30 30) u64 64) u128 128),Z1397⟩,⟨Z2240,(R (R Z5392 u45 45) u109 109),Z2240,Z2240⟩,⟨(R u57 Z2950 57),Z6022,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z543 u91 91),(R Z4238 u87 87),(R (R Z7157 u64 64) u128 128),(R Z543 u91 91)⟩,⟨Z1788,(R Z4891 u78 78),Z1788,Z1788⟩,⟨Z2489,(R Z5496 u91 91),Z2489,Z2489⟩,⟨Z3203,Z6286,Z3203,Z3203⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R (R (R Z4391 u45 45) u93 93) u109 109),Z7399,(R u96 (R u79 Z792 79) 96)⟩,⟨Z1974,(R Z5161 u86 86),Z1974,Z1974⟩,⟨Z2689,(R (R Z5685 u45 45) u109 109),Z2689,Z2689⟩,⟨Z3534,(R Z6520 u46 46),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R (R Z6792 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1198,Z4652,(R Z7615 u47 47),Z1198⟩,⟨(R Z2162 u46 46),(R (R Z5309 u87 87) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2859,(R (R Z5828 u45 45) u109 109),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z371 68),(R Z4032 u78 78),Z7020,(R u68 Z371 68)⟩,⟨(R Z1444 u91 91),(R (R Z4819 u78 78) u93 93),(R (R Z7827 u46 46) u47 47),(R Z1444 u91 91)⟩,⟨Z2269,(R Z5411 u127 127),Z2269,Z2269⟩,⟨(R u121 Z2982 121),(R Z6090 u47 47),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4281 u45 45) u109 109),Z7202,(R u68 Z583 68)⟩,⟨(R u4 Z1828 4),(R (R (R (R Z5065 u45 45) u86 86) u87 87) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5529 u93 93),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3335,(R Z6334 u46 46),Z3335,Z3335⟩⟩,⟨⟨Z885,Z4478,Z7439,Z885⟩,⟨Z2013,(R (R Z5189 u86 86) u127 127),Z2013,Z2013⟩,⟨Z2710,(R (R Z5717 u45 45) u109 109),Z2710,Z2710⟩,⟨Z3575,Z6606,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3642,(R Z6677 u47 47),(R u1 Z18 1)⟩,⟨(R u4 Z973 4),Z4555,(R Z7475 u46 46),(R u4 Z973 4)⟩,⟨Z2047,(R (R Z5219 u87 87) u91 91),Z2047,Z2047⟩,⟨(R u117 Z2740 117),(R (R Z5762 u45 45) u109 109),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z186 1),Z3839,(R (R Z6862 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R Z1311 u30 30),(R Z4720 u127 127),(R Z7670 u47 47),(R Z1311 u30 30)⟩,⟨Z2188,(R Z5336 u93 93),Z2188,Z2188⟩,⟨(R u57 Z2918 57),Z5858,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4157 u45 45) u86 86) u109 109),Z7070,(R u65 Z428 65)⟩,⟨(R u1 Z1668 1),(R Z4859 u78 78),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2293,(R (R (R Z5456 u45 45) u91 91) u109 109),Z2293,Z2293⟩,⟨(R Z3074 u64 64),(R (R Z6165 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u79 Z735 79),(R Z4328 u91 91),(R (R Z7292 u64 64) u128 128),(R u79 Z735 79)⟩,⟨(R u117 Z1903 117),(R (R Z5095 u86 86) u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2634,(R (R (R Z5564 u45 45) u93 93) u109 109),Z2634,Z2634⟩,⟨Z3415,Z6418,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3696,Z6719,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1012 68),Z4596,(R Z7508 u46 46),(R u68 Z1012 68)⟩,⟨Z2070,(R (R Z5267 u87 87) u127 127),Z2070,Z2070⟩,⟨(R u53 Z2757 53),Z5783,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z251,Z3878,Z6904,Z251⟩,⟨Z1336,(R (R Z4768 u78 78) u87 87),(R Z7720 u47 47),Z1336⟩,⟨Z2223,(R Z5372 u127 127),Z2223,Z2223⟩,⟨(R u121 Z2938 121),Z5970,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4206 u87 87),(R Z7115 u47 47),(R Z488 u78 78)⟩,⟨Z1750,(R (R (R Z4879 u45 45) u78 78) u109 109),Z1750,Z1750⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R (R Z5482 u45 45) u91 91) u109 109),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3105,Z6226,Z3105,Z3105⟩⟩,⟨⟨(R u95 (R u79 Z751 79) 95),(R Z4364 u91 91),(R (R Z7358 u30 30) u46 46),(R u95 (R u79 Z751 79) 95)⟩,⟨Z1959,(R (R Z5137 u86 86) u127 127),Z1959,Z1959⟩,⟨Z2666,Z5660,Z2666,Z2666⟩,⟨Z3471,(R Z6484 u47 47),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3761,Z6752,(R u4 Z143 4)⟩,⟨(R Z1101 u30 30),(R (R Z4635 u45 45) u109 109),(R Z7554 u47 47),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5292 u87 87),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u53 Z2809 53),(R Z5816 u127 127),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z3993 u78 78) u93 93),(R (R Z6970 u64 64) u128 128),(R u4 Z339 4)⟩,⟨Z1409,(R Z4795 u78 78),(R (R (R Z7768 u30 30) u64 64) u128 128),Z1409⟩,⟨Z2245,(R (R (R Z5396 u45 45) u109 109) u127 127),Z2245,Z2245⟩,⟨(R u57 Z2954 57),Z6034,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4252 u87 87) u127 127),(R (R Z7167 u46 46) u47 47),(R u4 Z554 4)⟩,⟨Z1799,(R Z4896 u78 78),Z1799,Z1799⟩,⟨Z2498,(R Z5501 u91 91),Z2498,Z2498⟩,⟨(R Z3207 u128 128),Z6298,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4397 u93 93),(R Z7408 u47 47),(R u96 Z804 96)⟩,⟨Z1984,(R (R (R Z5168 u45 45) u86 86) u109 109),Z1984,Z1984⟩,⟨Z2694,Z5693,Z2694,Z2694⟩,⟨Z3545,(R (R Z6530 u64 64) u128 128),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3797,(R Z6803 u47 47),(R u68 Z162 68)⟩,⟨(R u96 Z1226 96),Z4674,(R (R Z7627 u46 46) u47 47),(R u96 Z1226 96)⟩,⟨Z2167,(R Z5315 u91 91),Z2167,Z2167⟩,⟨(R Z2881 u64 64),(R (R Z5832 u45 45) u109 109),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4044 u78 78),(R (R Z7031 u46 46) u47 47),(R u68 Z378 68)⟩,⟨(R Z1472 u30 30),(R Z4838 u78 78),(R (R Z7836 u64 64) u128 128),(R Z1472 u30 30)⟩,⟨Z2273,Z5415,Z2273,Z2273⟩,⟨(R u57 Z3002 57),(R (R Z6100 u64 64) u128 128),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z590 68),Z4285,Z7232,(R u68 Z590 68)⟩,⟨(R u4 Z1836 4),(R (R Z5070 u86 86) u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,(R Z5535 u93 93),Z2576,Z2576⟩,⟨Z3352,(R (R Z6346 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R Z911 u86 86),Z4489,(R (R Z7449 u30 30) u46 46),(R Z911 u86 86)⟩,⟨Z2024,(R Z5197 u87 87),Z2024,Z2024⟩,⟨Z2716,(R (R Z5727 u45 45) u109 109),Z2716,Z2716⟩,⟨Z3582,Z6630,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R (R Z6685 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),Z4561,(R (R Z7483 u46 46) u47 47),(R u4 Z982 4)⟩,⟨Z2055,(R (R Z5225 u87 87) u93 93),Z2055,Z2055⟩,⟨(R u117 Z2744 117),(R (R Z5766 u45 45) u109 109),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R Z6871 u47 47),(R u65 Z208 65)⟩,⟨Z1316,(R (R (R Z4751 u78 78) u86 86) u87 87),(R Z7675 u47 47),Z1316⟩,⟨Z2197,Z5356,Z2197,Z2197⟩,⟨(R u57 Z2926 57),(R Z5862 u127 127),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z440,(R Z4165 u86 86),(R Z7078 u46 46),Z440⟩,⟨(R u65 Z1698 65),(R Z4865 u78 78),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2388,(R (R (R Z5465 u45 45) u91 91) u109 109),Z2388,Z2388⟩,⟨Z3087,Z6176,Z3087,Z3087⟩⟩,⟨⟨(R u95 (R u79 Z739 79) 95),(R (R (R Z4337 u45 45) u91 91) u109 109),(R (R Z7306 u64 64) u128 128),(R u95 (R u79 Z739 79) 95)⟩,⟨Z1928,(R (R Z5106 u86 86) u93 93),Z1928,Z1928⟩,⟨Z2645,(R Z5570 u93 93),Z2645,Z2645⟩,⟨Z3424,(R Z6438 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3713,(R (R Z6730 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1018,Z4609,(R Z7518 u46 46),Z1018⟩,⟨Z2076,(R Z5273 u87 87),Z2076,Z2076⟩,⟨(R u53 Z2761 53),(R (R Z5789 u45 45) u109 109),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z277 u86 86),Z3882,(R (R Z6931 u64 64) u128 128),(R Z277 u86 86)⟩,⟨Z1340,(R (R Z4777 u78 78) u87 87),(R (R (R Z7729 u46 46) u64 64) u128 128),Z1340⟩,⟨Z2230,Z5376,Z2230,Z2230⟩,⟨(R u121 Z2942 121),(R Z5990 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z493,(R Z4220 u87 87),(R (R Z7127 u64 64) u128 128),Z493⟩,⟨Z1762,(R Z4883 u78 78),Z1762,Z1762⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R (R Z5487 u45 45) u91 91) u109 109) u127 127),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6250,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z773,(R (R Z4368 u91 91) u127 127),(R (R Z7387 u64 64) u128 128),Z773⟩,⟨Z1964,(R Z5150 u86 86),Z1964,Z1964⟩,⟨Z2671,(R Z5671 u127 127),Z2671,Z2671⟩,⟨Z3495,(R (R Z6491 u64 64) u128 128),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3776,(R Z6769 u30 30),(R u4 Z147 4)⟩,⟨(R Z1153 u31 31),(R (R Z4641 u45 45) u109 109),(R (R (R Z7565 u47 47) u64 64) u128 128),(R Z1153 u31 31)⟩,⟨Z2136,(R (R Z5297 u87 87) u127 127),Z2136,Z2136⟩,⟨(R u53 Z2819 53),(R (R Z5820 u45 45) u109 109),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4009 u78 78),(R (R Z6981 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R Z1420 u32 32),(R (R (R (R Z4805 u45 45) u78 78) u91 91) u109 109),(R Z7804 u46 46),(R Z1420 u32 32)⟩,⟨Z2254,(R Z5402 u127 127),Z2254,Z2254⟩,⟨(R u121 Z2974 121),Z6046,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4265,(R (R Z7172 u64 64) u128 128),(R u4 Z561 4)⟩,⟨Z1814,(R Z4901 u78 78),Z1814,Z1814⟩,⟨(R Z2504 u128 128),(R (R Z5507 u91 91) u127 127),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),Z6308,(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4406 u93 93),(R Z7419 u46 46),(R u65 Z845 65)⟩,⟨Z2004,(R Z5174 u86 86),Z2004,Z2004⟩,⟨Z2700,(R Z5701 u127 127),Z2700,Z2700⟩,⟨Z3550,(R (R Z6554 u30 30) u46 46),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3806,(R (R Z6817 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u57 Z1239 57),Z4682,Z7637,(R u57 Z1239 57)⟩,⟨Z2175,(R Z5320 u91 91),Z2175,Z2175⟩,⟨Z2895,(R (R (R Z5836 u45 45) u109 109) u127 127),Z2895,Z2895⟩⟩,⟨⟨(R u1 Z389 1),(R Z4125 u86 86),Z7038,(R u1 Z389 1)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z4845 u78 78),(R (R Z7842 u64 64) u128 128),(R u96 (R u95 Z1634 95) 96)⟩,⟨Z2278,(R (R Z5422 u91 91) u93 93),Z2278,Z2278⟩,⟨(R u57 Z3012 57),Z6112,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z605,Z4297,(R (R Z7247 u64 64) u128 128),Z605⟩,⟨(R u68 Z1851 68),(R Z5077 u86 86),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2585,(R (R (R Z5543 u45 45) u93 93) u109 109),Z2585,Z2585⟩,⟨Z3359,Z6358,Z3359,Z3359⟩⟩,⟨⟨(R Z916 u86 86),Z4502,Z7462,(R Z916 u86 86)⟩,⟨Z2028,(R Z5201 u87 87),Z2028,Z2028⟩,⟨(R u53 Z2722 53),(R (R (R Z5731 u45 45) u109 109) u127 127),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3589,Z6646,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R Z6662 u47 47),(R u1 Z9 1)⟩,⟨Z947,(R (R Z4524 u45 45) u109 109),(R (R Z7467 u64 64) u128 128),Z947⟩,⟨Z2035,(R (R Z5207 u87 87) u127 127),Z2035,Z2035⟩,⟨(R u53 Z2729 53),(R Z5746 u127 127),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3828,(R (R Z6838 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),Z4699,(R (R Z7648 u30 30) u46 46),(R u121 Z1270 121)⟩,⟨Z2181,(R (R Z5326 u91 91) u127 127),Z2181,Z2181⟩,⟨Z2908,Z5845,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4134 u86 86) u93 93),Z7056,(R u1 Z402 1)⟩,⟨(R u96 Z1643 96),(R Z4852 u78 78),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u96 Z1643 96)⟩,⟨Z2284,(R Z5445 u91 91),Z2284,Z2284⟩,⟨(R u121 Z3028 121),Z6142,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨Z654,Z4308,(R Z7275 u47 47),Z654⟩,⟨(R u68 Z1860 68),(R Z5083 u86 86),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2607,(R Z5555 u93 93),Z2607,Z2607⟩,⟨Z3384,Z6382,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3677,(R (R (R Z6698 u46 46) u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4573,Z7490,(R u4 Z990 4)⟩,⟨Z2061,(R Z5247 u87 87),Z2061,Z2061⟩,⟨(R u117 Z2750 117),Z5776,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3866,(R (R (R Z6880 u46 46) u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1326,(R (R Z4757 u78 78) u86 86),(R (R (R Z7686 u47 47) u64 64) u128 128),Z1326⟩,⟨Z2213,(R Z5362 u127 127),Z2213,Z2213⟩,⟨(R u121 Z2931 121),(R Z5868 u127 127),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z461,(R (R Z4187 u86 86) u127 127),(R (R Z7094 u64 64) u128 128),Z461⟩,⟨Z1726,(R Z4872 u78 78),Z1726,Z1726⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z5475 u91 91),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3098,Z6206,Z3098,Z3098⟩⟩,⟨⟨(R u79 Z744 79),(R Z4350 u91 91),(R Z7328 u46 46),(R u79 Z744 79)⟩,⟨(R Z1946 u46 46),(R (R Z5113 u86 86) u93 93),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2657,(R Z5582 u93 93),Z2657,Z2657⟩,⟨Z3441,Z6450,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3727,(R Z6738 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z4625 u45 45) u109 109),(R (R (R Z7530 u30 30) u64 64) u128 128),(R u53 Z1043 53)⟩,⟨Z2081,(R (R (R Z5285 u45 45) u87 87) u109 109),Z2081,Z2081⟩,⟨(R u117 Z2782 117),(R (R (R Z5795 u45 45) u109 109) u127 127),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3963,Z6941,(R Z303 u15 15)⟩,⟨(R Z1367 u31 31),(R (R Z4785 u78 78) u93 93),(R (R Z7756 u30 30) u47 47),(R Z1367 u31 31)⟩,⟨Z2237,(R Z5389 u127 127),Z2237,Z2237⟩,⟨(R u57 Z2947 57),(R Z6014 u46 46),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z523,(R Z4228 u87 87),(R Z7149 u47 47),Z523⟩,⟨Z1776,(R (R Z4888 u78 78) u127 127),Z1776,Z1776⟩,⟨Z2484,(R (R Z5493 u91 91) u127 127),Z2484,Z2484⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z6274,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4382 u93 93),(R (R (R Z7396 u47 47) u64 64) u128 128),(R Z784 u32 32)⟩,⟨Z1971,(R (R Z5156 u86 86) u127 127),Z1971,Z1971⟩,⟨Z2679,(R (R Z5682 u45 45) u109 109),Z2679,Z2679⟩,⟨Z3530,Z6510,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3784,(R Z6783 u30 30),(R u4 Z154 4)⟩,⟨Z1186,(R (R (R Z4647 u45 45) u109 109) u127 127),Z7586,Z1186⟩,⟨(R Z2158 u46 46),(R Z5305 u87 87),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R u117 Z2835 117),(R (R Z5825 u45 45) u109 109),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4023 u78 78),Z7014,(R u68 Z361 68)⟩,⟨Z1436,(R (R Z4815 u78 78) u93 93),(R (R Z7817 u64 64) u128 128),Z1436⟩,⟨Z2266,Z5408,Z2266,Z2266⟩,⟨(R u121 Z2979 121),Z6078,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4271,Z7197,(R u68 Z577 68)⟩,⟨(R u4 Z1822 4),(R (R Z5061 u86 86) u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5525 u93 93),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3325,Z6322,Z3325,Z3325⟩⟩,⟨⟨Z875,Z4473,(R Z7430 u46 46),Z875⟩,⟨Z2010,(R Z5184 u86 86),Z2010,Z2010⟩,⟨Z2706,(R (R Z5709 u45 45) u109 109),Z2706,Z2706⟩,⟨Z3569,(R (R (R Z6567 u30 30) u64 64) u128 128),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3635,(R (R Z6671 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R (R Z968 u87 87) u91 91),Z4540,Z7472,(R (R Z968 u87 87) u91 91)⟩,⟨Z2042,(R (R Z5215 u87 87) u91 91),Z2042,Z2042⟩,⟨(R u117 Z2737 117),Z5758,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z175,Z3833,(R (R (R Z6847 u30 30) u64 64) u128 128),Z175⟩,⟨Z1302,(R Z4708 u127 127),Z7662,Z1302⟩,⟨Z2185,(R (R (R Z5332 u45 45) u93 93) u109 109),Z2185,Z2185⟩,⟨(R u57 Z2914 57),Z5854,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4149 u86 86),(R Z7065 u47 47),(R u65 Z422 65)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z4856 u78 78),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2290,(R Z5450 u91 91),Z2290,Z2290⟩,⟨Z3066,(R Z6158 u47 47),Z3066,Z3066⟩⟩,⟨⟨(R u79 Z732 79),(R Z4322 u91 91),(R (R Z7287 u46 46) u47 47),(R u79 Z732 79)⟩,⟨Z1871,(R (R Z5092 u86 86) u91 91),Z1871,Z1871⟩,⟨Z2611,(R (R (R Z5561 u45 45) u93 93) u109 109),Z2611,Z2611⟩,⟨Z3390,(R (R Z6400 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3689,(R (R (R Z6708 u47 47) u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4587 u127 127),(R (R Z7500 u64 64) u128 128),(R u68 Z1006 68)⟩,⟨Z2066,(R (R (R Z5260 u45 45) u87 87) u109 109),Z2066,Z2066⟩,⟨(R u53 Z2754 53),Z5780,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z248,Z3875,Z6890,Z248⟩,⟨Z1331,(R (R Z4763 u78 78) u86 86),(R Z7709 u47 47),Z1331⟩,⟨Z2220,Z5368,Z2220,Z2220⟩,⟨(R u121 Z2935 121),Z5958,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z476,(R (R Z4196 u87 87) u91 91),(R (R Z7106 u64 64) u128 128),Z476⟩,⟨Z1736,(R (R (R Z4876 u45 45) u78 78) u109 109),Z1736,Z1736⟩,⟨(R u79 Z2434 79),(R Z5479 u91 91),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3102,(R Z6220 u46 46),Z3102,Z3102⟩⟩,⟨⟨(R u95 (R u79 Z748 79) 95),(R Z4356 u91 91),(R (R Z7342 u64 64) u128 128),(R u95 (R u79 Z748 79) 95)⟩,⟨Z1952,(R Z5129 u86 86),Z1952,Z1952⟩,⟨Z2661,(R (R Z5586 u93 93) u127 127),Z2661,Z2661⟩,⟨Z3456,(R Z6478 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3758,(R Z6745 u47 47),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1092,(R (R Z4632 u45 45) u109 109),(R (R Z7545 u64 64) u128 128),Z1092⟩,⟨(R u57 Z2091 57),(R (R (R Z5289 u45 45) u87 87) u109 109),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2806,Z5807,Z2806,Z2806⟩⟩,⟨⟨(R Z330 u87 87),(R Z3986 u78 78),(R Z6956 u47 47),(R Z330 u87 87)⟩,⟨Z1398,(R (R (R Z4791 u45 45) u78 78) u109 109),(R (R (R Z7763 u30 30) u46 46) u47 47),Z1398⟩,⟨Z2241,(R (R Z5393 u45 45) u109 109),Z2241,Z2241⟩,⟨(R u57 Z2951 57),(R (R Z6026 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z546,(R Z4240 u87 87),(R Z7160 u47 47),Z546⟩,⟨Z1789,(R (R Z4893 u78 78) u127 127),Z1789,Z1789⟩,⟨Z2491,(R Z5497 u91 91),Z2491,Z2491⟩,⟨Z3204,(R (R Z6290 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u79 Z793 79),(R (R (R Z4392 u45 45) u93 93) u109 109),Z7400,(R u79 Z793 79)⟩,⟨Z1975,(R (R (R Z5165 u45 45) u86 86) u109 109),Z1975,Z1975⟩,⟨Z2690,(R (R (R Z5686 u45 45) u109 109) u127 127),Z2690,Z2690⟩,⟨Z3538,(R Z6522 u47 47),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3792,Z6793,(R u68 Z159 68)⟩,⟨(R Z1203 u32 32),Z4656,(R (R Z7617 u64 64) u128 128),(R Z1203 u32 32)⟩,⟨Z2163,(R Z5310 u87 87),Z2163,Z2163⟩,⟨Z2875,(R (R Z5829 u45 45) u109 109),Z2875,Z2875⟩⟩,⟨⟨(R u68 Z372 68),(R Z4038 u78 78),(R (R Z7021 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z4822 u78 78) u93 93),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2270,Z5412,Z2270,Z2270⟩,⟨Z2999,(R Z6092 u47 47),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4282 u45 45) u109 109),(R (R Z7214 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u4 Z1831 4),(R (R Z5066 u86 86) u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5532 u93 93),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3337,(R Z6338 u47 47),Z3337,Z3337⟩⟩,⟨⟨Z887,(R (R Z4481 u45 45) u109 109),(R Z7440 u46 46),Z887⟩,⟨Z2014,(R (R Z5191 u86 86) u127 127),Z2014,Z2014⟩,⟨Z2713,Z5721,Z2713,Z2713⟩,⟨Z3577,Z6622,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R Z6678 u47 47),(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z4557 u45 45) u109 109),(R Z7476 u47 47),(R u4 Z976 4)⟩,⟨Z2050,(R (R Z5220 u87 87) u91 91),Z2050,Z2050⟩,⟨(R u117 Z2741 117),(R (R Z5763 u45 45) u109 109),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z202 65),Z3840,(R Z6865 u46 46),(R u65 Z202 65)⟩,⟨Z1312,Z4722,Z7671,Z1312⟩,⟨Z2189,(R Z5338 u93 93),Z2189,Z2189⟩,⟨(R u57 Z2920 57),(R Z5859 u127 127),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4158 u45 45) u86 86) u109 109),Z7071,(R u65 Z430 65)⟩,⟨(R u65 Z1689 65),(R (R (R Z4860 u45 45) u78 78) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2294,(R Z5462 u91 91),Z2294,Z2294⟩,⟨(R Z3075 u64 64),(R (R Z6166 u64 64) u128 128),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u79 Z736 79),(R Z4329 u91 91),Z7295,(R u79 Z736 79)⟩,⟨(R u117 Z1907 117),(R (R Z5100 u86 86) u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2635,(R (R (R (R Z5565 u45 45) u93 93) u109 109) u127 127),Z2635,Z2635⟩,⟨Z3417,Z6422,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3707,Z6720,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1013 68),Z4599,(R Z7509 u47 47),(R u68 Z1013 68)⟩,⟨Z2071,(R (R (R Z5269 u45 45) u87 87) u109 109),Z2071,Z2071⟩,⟨(R u53 Z2758 53),(R Z5785 u127 127),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z254,Z3879,Z6910,Z254⟩,⟨Z1337,(R (R Z4773 u78 78) u87 87),(R (R Z7722 u64 64) u128 128),Z1337⟩,⟨Z2224,Z5373,Z2224,Z2224⟩,⟨(R u121 Z2939 121),Z5974,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z490,(R Z4213 u87 87),(R (R Z7117 u64 64) u128 128),Z490⟩,⟨Z1755,(R (R (R Z4880 u45 45) u78 78) u109 109),Z1755,Z1755⟩,⟨Z2454,(R (R (R Z5484 u45 45) u91 91) u109 109),Z2454,Z2454⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6230 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4365 u91 91) u127 127),(R (R Z7359 u30 30) u47 47),(R u79 Z753 79)⟩,⟨Z1961,(R Z5138 u86 86),Z1961,Z1961⟩,⟨Z2667,(R Z5662 u127 127),Z2667,Z2667⟩,⟨Z3472,Z6486,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3762,(R (R Z6763 u64 64) u128 128),(R u4 Z144 4)⟩,⟨Z1132,(R (R Z4636 u45 45) u109 109),(R (R Z7556 u64 64) u128 128),Z1132⟩,⟨(R u121 Z2119 121),(R Z5293 u87 87),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u53 Z2810 53),(R (R Z5817 u45 45) u109 109),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z3994 u78 78) u93 93),Z6976,(R u4 Z340 4)⟩,⟨(R Z1415 u32 32),(R (R Z4798 u78 78) u127 127),Z7797,(R Z1415 u32 32)⟩,⟨Z2247,Z5398,Z2247,Z2247⟩,⟨(R u57 Z2955 57),Z6038,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4254 u91 91),(R (R (R Z7169 u46 46) u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1802,(R (R Z4897 u78 78) u127 127),Z1802,Z1802⟩,⟨(R Z2501 u128 128),(R (R Z5502 u91 91) u127 127),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3209,Z6300,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z814 1),(R Z4398 u93 93),(R (R Z7410 u64 64) u128 128),(R u1 Z814 1)⟩,⟨Z1990,(R (R (R Z5169 u45 45) u86 86) u109 109),Z1990,Z1990⟩,⟨Z2697,(R Z5697 u127 127),Z2697,Z2697⟩,⟨Z3546,(R (R Z6532 u64 64) u128 128),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,(R (R Z6805 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u96 Z1228 96),Z4678,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u96 Z1228 96)⟩,⟨Z2169,(R Z5316 u91 91),Z2169,Z2169⟩,⟨(R Z2883 u64 64),(R (R Z5833 u45 45) u109 109),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4047 u78 78) u127 127),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨(R u96 Z1539 96),(R (R (R Z4841 u45 45) u78 78) u109 109),(R (R Z7837 u46 46) u47 47),(R u96 Z1539 96)⟩,⟨Z2274,(R Z5416 u127 127),Z2274,Z2274⟩,⟨(R u57 Z3003 57),Z6102,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z592 68),Z4290,(R Z7235 u47 47),(R u68 Z592 68)⟩,⟨(R u4 Z1837 4),(R (R Z5071 u86 86) u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,(R Z5538 u93 93),Z2581,Z2581⟩,⟨Z3353,(R (R Z6348 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R Z913 u86 86),Z4490,(R (R Z7450 u30 30) u47 47),(R Z913 u86 86)⟩,⟨Z2025,(R Z5198 u87 87),Z2025,Z2025⟩,⟨Z2717,(R (R Z5728 u45 45) u109 109),Z2717,Z2717⟩,⟨Z3583,Z6634,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3671,(R (R Z6686 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R u4 Z984 4),Z4563,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u4 Z984 4)⟩,⟨Z2056,(R (R (R (R Z5227 u45 45) u87 87) u93 93) u109 109),Z2056,Z2056⟩,⟨(R u117 Z2745 117),(R (R (R Z5767 u45 45) u109 109) u127 127),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3859,(R (R Z6873 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1317,(R (R Z4752 u78 78) u86 86),(R (R Z7677 u64 64) u128 128),Z1317⟩,⟨Z2198,Z5357,Z2198,Z2198⟩,⟨(R u57 Z2927 57),Z5864,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z447,(R Z4166 u86 86),(R Z7079 u47 47),Z447⟩,⟨(R u65 Z1700 65),(R (R Z4867 u78 78) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2391,(R Z5471 u91 91),Z2391,Z2391⟩,⟨Z3088,Z6178,Z3088,Z3088⟩⟩,⟨⟨(R u79 Z740 79),(R (R (R Z4338 u45 45) u91 91) u109 109),(R Z7310 u30 30),(R u79 Z740 79)⟩,⟨Z1931,(R (R (R (R Z5107 u45 45) u86 86) u93 93) u109 109),Z1931,Z1931⟩,⟨Z2646,(R (R Z5571 u93 93) u127 127),Z2646,Z2646⟩,⟨Z3425,(R Z6440 u47 47),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3719,Z6732,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1027 53),Z4611,(R Z7519 u47 47),(R u53 Z1027 53)⟩,⟨Z2077,(R Z5275 u87 87),Z2077,Z2077⟩,⟨(R u53 Z2762 53),(R (R Z5790 u45 45) u109 109),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z3883,Z6933,(R (R Z279 u78 78) u86 86)⟩,⟨Z1349,(R (R Z4778 u78 78) u87 87),(R Z7730 u47 47),Z1349⟩,⟨Z2232,Z5377,Z2232,Z2232⟩,⟨(R u121 Z2943 121),(R Z5992 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4221 u45 45) u87 87) u109 109),(R Z7129 u30 30),(R Z514 u15 15)⟩,⟨Z1763,(R Z4884 u78 78),Z1763,Z1763⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z5488 u91 91),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3158,(R Z6254 u30 30),Z3158,Z3158⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4373 u93 93),(R Z7389 u47 47),(R (R Z779 u15 15) u32 32)⟩,⟨Z1965,(R Z5151 u86 86),Z1965,Z1965⟩,⟨Z2672,(R (R Z5672 u45 45) u109 109),Z2672,Z2672⟩,⟨Z3501,(R (R Z6492 u64 64) u128 128),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3778,Z6773,(R u4 Z148 4)⟩,⟨(R Z1155 u31 31),(R (R Z4642 u45 45) u109 109),Z7567,(R Z1155 u31 31)⟩,⟨Z2138,(R Z5299 u87 87),Z2138,Z2138⟩,⟨(R u53 Z2820 53),(R (R Z5821 u45 45) u109 109),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4012 u78 78),Z6985,(R u4 Z347 4)⟩,⟨(R u96 Z1431 96),(R (R Z4806 u78 78) u91 91),Z7806,(R u96 Z1431 96)⟩,⟨Z2256,Z5403,Z2256,Z2256⟩,⟨(R u121 Z2975 121),Z6050,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u4 Z563 4),Z4266,Z7173,(R u4 Z563 4)⟩,⟨Z1815,(R (R Z4902 u78 78) u127 127),Z1815,Z1815⟩,⟨(R Z2505 u128 128),(R (R Z5508 u91 91) u127 127),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R Z6310 u30 30),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4408 u93 93),(R (R Z7422 u64 64) u128 128),(R u65 Z849 65)⟩,⟨Z2005,(R (R Z5177 u86 86) u127 127),Z2005,Z2005⟩,⟨Z2701,(R Z5704 u127 127),Z2701,Z2701⟩,⟨Z3563,(R (R Z6556 u30 30) u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3808,Z6823,(R u68 Z167 68)⟩,⟨(R u57 Z1242 57),Z4683,(R Z7639 u46 46),(R u57 Z1242 57)⟩,⟨Z2176,(R Z5321 u91 91),Z2176,Z2176⟩,⟨Z2901,(R (R (R Z5837 u45 45) u109 109) u127 127),Z2901,Z2901⟩⟩,⟨⟨(R u1 Z392 1),(R Z4126 u86 86),Z7042,(R u1 Z392 1)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z4847 u78 78),(R (R (R Z7845 u46 46) u64 64) u128 128),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2279,(R (R (R (R Z5423 u45 45) u91 91) u93 93) u109 109),Z2279,Z2279⟩,⟨(R u57 Z3013 57),Z6114,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z607,Z4298,(R (R Z7253 u30 30) u46 46),Z607⟩,⟨(R u68 Z1853 68),(R Z5078 u86 86),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2598,(R Z5547 u93 93),Z2598,Z2598⟩,⟨Z3373,(R Z6362 u30 30),Z3373,Z3373⟩⟩,⟨⟨Z917,(R Z4510 u127 127),Z7463,Z917⟩,⟨Z2029,(R Z5202 u87 87),Z2029,Z2029⟩,⟨(R u53 Z2724 53),(R Z5737 u127 127),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3591,(R (R Z6650 u64 64) u128 128),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33993 ok33993)
